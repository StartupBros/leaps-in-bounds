"""Decide what happens to each open pull request, and do it.

Usage, from a checkout of the main branch with its full history:
    PYTHONPATH=scripts python -m pipeline.act plan --todo TODO.json
    PYTHONPATH=scripts python -m pipeline.act run --verdicts DIR [--dry-run]

`plan` lists the pull requests ready to be reviewed. `run` records the new
verdicts and then goes through every open pull request in the order they were
pushed. It keeps nothing between runs but what's on GitHub (statuses, labels,
comments and workflow artifacts), so a run that fails partway is made up for
by the next.

The AUTOMERGE environment variable, from the repository variable of the same
name, lists the kinds of change to handle, out of witness, generator, lean and
literature. A pull request with any other kind is only reported on, and with
AUTOMERGE empty, all are: that's test mode.
"""

import argparse
import datetime
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import time
from typing import Any, Mapping

from certificates import (
    certificate_status, evidence_hash, lean_version, load_certificates, load_manifest, load_submitted, write_manifest,
    write_submitted,
)

from . import queue
from .check import clean_environment, structure_errors, to_verify
from .decide import Conversation, Decision, ask, decide
from .github import (
    BOT, MAINTAINER, REPO, api, api_list, conflict_message, gh, git, merge_commit, run_url, set_status, statuses,
)
from .rules import KINDS, check_rules, listing, shorten
from .submissions import evidence_commits, merged_pull, update_submitted

CHECKED = "contribution/checked"
REVIEWED = "contribution/reviewed"

HELD_LABEL = "needs maintainer"
ASKED_LABEL = "awaiting contributor"
APPROVED_LABEL = "approved"
LABELS = {
    HELD_LABEL: ("d93f0b", "The automatic review left this for the maintainer"),
    ASKED_LABEL: ("fbca04", "Something needs fixing or answering by the contributor"),
    APPROVED_LABEL: ("0e8a16", "The maintainer accepts this version: merge it if its evidence passes"),
}

# Files that can change whether evidence passes. If one has changed since a pull
# request was checked, it's checked again before it's merged. The rest of
# what's in scripts isn't here, since merging applies the rules, the structure
# checks and the site's checks again anyway (see Actor.check_merged).
LEAN_PATHS = [
    "scripts/certificates/lean.py",
    "scripts/check_lean.lean",
    "formal/LeapsInBounds/Statements",
    "formal/lakefile.toml",
    "formal/lean-toolchain",
    "formal/lake-manifest.json",
]
EVIDENCE_PATHS = [
    "scripts/certificates",
    "scripts/verify_certificates.py",
    "scripts/pipeline/check.py",
    ":(exclude)scripts/certificates/tests.py",
    ":(exclude)scripts/certificates/submissions.py",
]

# Most to start or review in one run, to spread the work out
MAX_CHECKS = 10
MAX_REVIEWS = 10
# Branches of the pull requests that record verifications
RECORD_BRANCH = "verified/"
# How long to wait for one to build
BUILD_MINUTES = 20
# A check that has been running longer than this must have been lost
CHECK_HOURS = 7


def footer(reviewed: bool) -> str:
    """The end of each comment, which mentions AI only if it had a part."""
    how = "after a review by Claude, an AI" if reviewed else "by programs"
    return (f"\n\n<sub>This was handled automatically, {how}. If something looks wrong, say so here and it will be "
            f"looked at again. [How this works](https://github.com/{REPO}/blob/main/.github/PIPELINE.md)</sub>")


def now() -> datetime.datetime:
    return datetime.datetime.now(datetime.timezone.utc)


def allowed_kinds() -> set[str]:
    kinds = set(os.environ.get("AUTOMERGE", "").replace(",", " ").split())
    if kinds - set(KINDS):
        sys.exit(f"AUTOMERGE has unknown kinds: {sorted(kinds - set(KINDS))}")
    return kinds | {"notes"} if kinds else set()


class State:
    """What's known about one open pull request."""

    def __init__(self, data: dict[str, Any], artifacts: pathlib.Path):
        self.data = data
        self.pr = queue.PullRequest(
            number=data["number"], author=data["user"]["login"], head=data["head"]["sha"], title=data["title"],
            created=queue.parse_time(data["created_at"]), labels=[label["name"] for label in data["labels"]],
        )
        self.artifacts = artifacts
        self.statuses = statuses(self.pr.head)
        self.checks: dict[str, Any] | None = None
        self.checking = False
        self.failures = sum(s["context"] == CHECKED and s["state"] == "error" for s in self.statuses)
        self.verdict: dict[str, Any] | None = None
        self.load()

    def latest(self, context: str) -> dict[str, Any] | None:
        return next((s for s in self.statuses if s["context"] == context), None)

    def load(self) -> None:
        checked = self.latest(CHECKED)
        if checked and checked["state"] == "pending":
            age = now() - queue.parse_time(checked["created_at"])
            self.checking = age < datetime.timedelta(hours=CHECK_HOURS)
        elif checked and checked["state"] == "success":
            self.checks = load_artifact(checked["target_url"], f"contribution-{self.pr.number}", "checks.json", self.artifacts)
            # One without "attested" is from before attested certificates were reviewed
            if self.checks and (self.checks["head"] != self.pr.head or "attested" not in self.checks):
                self.checks = None
        reviewed = self.latest(REVIEWED)
        if reviewed:
            self.verdict = load_artifact(reviewed["target_url"], "verdicts", f"{self.pr.number}.json", self.artifacts)
            if self.verdict and self.verdict["head"] != self.pr.head:
                self.verdict = None

    def conversation(self) -> Conversation:
        result = Conversation(held=HELD_LABEL in self.pr.labels)
        asked, held = (f"<!-- contribution:{kind}:{self.pr.head} -->" for kind in ("ask", "hold"))
        self.comments = api_list(f"issues/{self.pr.number}/comments")
        for comment in self.comments:
            time_ = queue.parse_time(comment["created_at"])
            login = comment["user"]["login"] if comment["user"] else ""
            if login == BOT and asked in comment["body"]:
                result.asked = time_
                result.asks += 1
            elif login == BOT and held in comment["body"]:
                result.holds.append(time_)
            elif login == self.pr.author:
                result.replied = time_
        reviewed = self.latest(REVIEWED)
        if reviewed:
            result.reviewed = queue.parse_time(reviewed["created_at"])
        result.approved = approved_at(self.pr.number, self.pr.labels, queue.received_at(self.pr.head))
        return result


def approved_at(number: int, labels: list[str], received: datetime.datetime | None) -> datetime.datetime | None:
    """When the maintainer approved this version, if they have: added the
    label themselves, after it was pushed."""
    if APPROVED_LABEL not in labels or received is None:
        return None
    events = [e for e in api_list(f"issues/{number}/events")
              if e["event"] == "labeled" and e["label"]["name"] == APPROVED_LABEL]
    if not events or events[-1]["actor"]["login"] != MAINTAINER:
        return None
    time_ = queue.parse_time(events[-1]["created_at"])
    return time_ if time_ > received else None


def checkers_changed(before: str, after: str, lean: bool) -> bool:
    """Whether anything that decides if evidence passes differs between two
    commits. What's only for Lean proofs counts only if there are some."""
    paths = EVIDENCE_PATHS + (LEAN_PATHS if lean else [f":(exclude){LEAN_PATHS[0]}"])
    return bool(git("diff", "--name-only", before, after, "--", *paths).strip())


def load_artifact(url: str | None, name: str, file: str, folder: pathlib.Path) -> dict[str, Any] | None:
    """Read a file from an artifact of a workflow run, given the run's URL."""
    if not url:
        return None
    run = url.rstrip("/").rsplit("/", 1)[-1]
    target = folder / run / name
    if not target.exists():
        try:
            gh("run", "download", run, "--repo", REPO, "--name", name, "--dir", str(target))
        except RuntimeError as e:
            print(f"::warning::{e}")
            return None
    path = target / file
    return json.loads(path.read_text()) if path.is_file() else None


def open_pull_requests(artifacts: pathlib.Path) -> list[State]:
    result = []
    for data in api_list("pulls?state=open&base=main"):
        user = data["user"]
        if data["draft"] or user["type"] == "Bot" or user["login"] == MAINTAINER:
            continue
        git("fetch", "--quiet", "origin", f"pull/{data['number']}/head")
        result.append(State(data, artifacts))
    return result


def find_queue(states: list[State]) -> None:
    """Find when competing certificates were pushed. The others don't need
    looking up."""
    bounds = {s.pr.number: queue.bounds_of(s.pr.head, "HEAD") for s in states}
    for state in states:
        rivals = {b for s in states if s.pr.author.lower() != state.pr.author.lower() for b in bounds[s.pr.number]}
        contested = {b: files for b, files in bounds[state.pr.number].items() if b in rivals}
        queue.find_push_times(state.pr, contested, "HEAD")


def decisions(states: list[State]) -> list[tuple[State, Decision]]:
    find_queue(states)
    # One that needs something fixed doesn't hold up others, unless it's only
    # a conflict
    waiting = [
        s.pr for s in states
        if ASKED_LABEL not in s.pr.labels or (s.checks and "conflicts with `main`" in s.checks["problems"][0]["text"]
                                              if s.checks and s.checks["problems"] else False)
    ]
    result = []
    for state in sorted(states, key=lambda s: queue.received_at(s.pr.head) or s.pr.created):
        decision = decide(state.checks, state.verdict, state.conversation(), queue.waits_for(state.pr, waiting), now())
        if decision.action == "check" and state.checking:
            decision = Decision("none", "being checked")
        elif decision.action == "check" and state.failures >= 2:
            decision = Decision("hold", "Its evidence couldn't be checked automatically: the check ran out of time or "
                                        "memory, or failed for another reason. See the workflow run.")
        result.append((state, decision))
    return result


def plan(todo: pathlib.Path) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        items = []
        for state, decision in decisions(open_pull_requests(pathlib.Path(tmp))):
            if decision.action != "review" or len(items) >= MAX_REVIEWS:
                continue
            items.append({
                "number": state.pr.number,
                "checks": state.checks,
                "pull_request": {
                    "title": state.pr.title, "author": state.pr.author, "description": state.data["body"] or "",
                    "comments": [
                        {"author": c["user"]["login"] if c["user"] else None, "date": c["created_at"], "text": c["body"]}
                        for c in state.comments if not c["body"].startswith("<!-- certificate-check -->")
                    ][-20:],
                },
            })
    todo.write_text(json.dumps(items))
    print(f"{len(items)} to review: {[i['number'] for i in items]}")
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as file:
            file.write(f"count={len(items)}\n")


def plain(text: str) -> str:
    """Text for a comment, limited in length, that can't mention anyone."""
    return shorten(text, 6000).replace("@", "@\u200b")


class Actor:
    """Carries out decisions, or with dry_run only says what they are."""

    def __init__(self, allowed: set[str], dry_run: bool):
        self.allowed = allowed
        self.dry_run = dry_run
        self.log: list[str] = []
        self.merged = 0
        self.started = 0

    def handles(self, state: State) -> bool:
        """Whether to act on a pull request, rather than only report on it."""
        if self.dry_run or not self.allowed:
            return False
        return state.checks is None or set(state.checks["kinds"]) <= self.allowed

    def report(self, state: State, decision: Decision, done: bool) -> None:
        text = " ".join(plain(decision.text).split())
        text = (text[:300] + " …" if len(text) > 300 else text).replace("|", "\\|")
        line = f"| #{state.pr.number} | {decision.action if done else f'({decision.action})'} | {text} |"
        self.log.append(line)
        print(line, flush=True)

    def comment(self, state: State, kind: str, text: str, mention: bool = False,
                reviewed: bool = False) -> None:
        body = f"<!-- contribution:{kind}:{state.pr.head} -->\n{plain(text)}"
        if mention:
            body = body.replace("\n", f"\n@{MAINTAINER} ", 1)
        api(f"issues/{state.pr.number}/comments", "POST", body=body + footer(reviewed))

    def label(self, state: State, label: str | None) -> None:
        """Set which of the pipeline's labels a pull request has."""
        for other in (HELD_LABEL, ASKED_LABEL):
            if other != label and other in state.pr.labels:
                api(f"issues/{state.pr.number}/labels/{other.replace(' ', '%20')}", "DELETE")
        if label and label not in state.pr.labels:
            api(f"issues/{state.pr.number}/labels", "POST", labels=[label])

    def act(self, state: State, decision: Decision) -> None:
        if decision.action == "check":
            # Checking has no effect that anyone sees, so do it in test mode too
            if not self.dry_run and self.started < MAX_CHECKS:
                gh("workflow", "run", "verify-pr.yml", "--repo", REPO, "-f", f"number={state.pr.number}")
                self.started += 1
            return self.report(state, decision, not self.dry_run)
        done = self.handles(state)
        if done and decision.action == "merge":
            decision = self.merge(state, decision)
            # The same thing can stop it on every run, so only ask once
            if decision.action == "ask":
                decision = ask(decision.text, state.conversation(), now())
        if done and decision.action == "ask":
            self.comment(state, "ask", decision.text, reviewed=decision.reviewed)
            self.label(state, ASKED_LABEL)
        elif done and decision.action == "hold":
            self.comment(state, "hold", f"This one is for you to look at.\n\n{decision.text}", mention=True,
                         reviewed=decision.reviewed)
            self.label(state, HELD_LABEL)
            # An approval doesn't cover what the maintainer hadn't been told
            if decision.reviewed and APPROVED_LABEL in state.pr.labels:
                api(f"issues/{state.pr.number}/labels/{APPROVED_LABEL}", "DELETE")
        elif done and decision.action == "close":
            self.comment(state, "close", f"Thanks for this. {decision.text}")
            api(f"pulls/{state.pr.number}", "PATCH", state="closed")
        elif done and decision.action in ("review", "wait") and ASKED_LABEL in state.pr.labels:
            self.label(state, None)
        self.report(state, decision, done)

    def merge(self, state: State, decision: Decision) -> Decision:
        """Merge a pull request, after checking it again as merged into main
        as it is now. Returns what was done instead, if it can't be."""
        assert state.checks is not None
        build = self.build_status(state)
        if build == "failure":
            return Decision("ask", "The site's `build` check failed on this pull request. Its log says why: see the "
                                   "checks below. It may help to merge `main` into your branch first.")
        if build != "success":
            return Decision("wait", f"for the build check ({build})")

        git("fetch", "--quiet", "origin", "main")
        main = git("rev-parse", "origin/main").strip()
        if checkers_changed(state.checks["checker"], main, "lean" in state.checks["kinds"]):
            return self.check_again(state, "the checkers have changed")
        here = pathlib.Path.cwd()
        with tempfile.TemporaryDirectory() as tmp:
            base, merged = (pathlib.Path(tmp).resolve() / name for name in ("base", "merged"))
            try:
                git("worktree", "add", "--detach", str(base), main)
                conflicts = merge_commit(here, merged, main, state.pr.head)
                if conflicts:
                    return Decision("ask", conflict_message(conflicts))
                problem = self.check_merged(state, base, merged)
                if problem:
                    return problem
            finally:
                os.chdir(here)
                for tree in (base, merged):
                    git("worktree", "remove", "--force", str(tree), check=False)
        try:
            api(f"pulls/{state.pr.number}/merge", "PUT", sha=state.pr.head, merge_method="squash",
                commit_title=f"{state.pr.title} (#{state.pr.number})")
        except RuntimeError as e:
            if "Resource not accessible by integration" not in str(e):
                raise
            # Seen for branches made before the pipeline's workflows were added
            return Decision("hold", "It passed its checks and Claude's review, so it's ready to merge, but GitHub "
                                    "doesn't let the pipeline do it, probably because the branch is older than some of "
                                    "the workflows on `main`. Please merge it yourself. Its verification will still be "
                                    "recorded automatically.")
        self.merged += 1
        # Its own comment only if there's something to say: GitHub already
        # tells the contributor that it was merged
        if decision.comment:
            self.comment(state, "merge", f"Thanks, merged. {decision.comment}", reviewed=True)
        self.label(state, None)
        return decision

    def check_merged(self, state: State, base: pathlib.Path, merged: pathlib.Path) -> Decision | None:
        assert state.checks is not None
        facts = check_rules(base, merged, state.pr.author, approved=state.checks["approved"])
        for problem in facts.problems:
            return Decision(problem.action, problem.text)
        if facts.attested and not state.checks["approved"]:
            return Decision("hold", f"It has attested certificates ({listing(facts.attested)}), which a maintainer has to "
                                    "accept.")
        errors = structure_errors(merged, [c["path"] for c in facts.certificates.values()])
        if errors:
            return Decision("ask", "The certificate check fails now that other pull requests have been merged:\n\n"
                                   f"```\n{shorten(errors)}\n```\n\nIf a certificate has been overtaken by a stronger "
                                   "one, please leave it out.")
        for cert_id, cert in to_verify(base, merged).items():
            if state.checks["verified"].get(cert_id) != evidence_hash(cert):
                return self.check_again(state, f"the evidence of {cert_id} isn't what was checked")
        build = subprocess.run(
            ["sh", "scripts/build.sh", "check"], cwd=merged, env=clean_environment(), capture_output=True, text=True
        )
        if build.returncode != 0:
            return Decision("ask", "The data doesn't pass the site's checks once this is merged into `main`:\n\n"
                                   f"```\n{(build.stdout + build.stderr).strip()[-1500:]}\n```")
        return None

    def check_again(self, state: State, why: str) -> Decision:
        gh("workflow", "run", "verify-pr.yml", "--repo", REPO, "-f", f"number={state.pr.number}")
        return Decision("wait", f"to be checked again: {why}")

    def build_status(self, state: State) -> str:
        """How the required `build` check went. If it's waiting for approval
        to run, as for a first-time contributor, approve it. That's safe: the
        rules have passed, so the pull request doesn't change what runs."""
        build = build_conclusion(state.pr.head)
        if build:
            return build
        waiting = api(f"actions/runs?head_sha={state.pr.head}&status=action_required")["workflow_runs"]
        for run in waiting:
            api(f"actions/runs/{run['id']}/approve", "POST")
        return "started" if waiting else "not run"


def record_verdicts(folder: pathlib.Path, states: list[State]) -> None:
    """Note the new verdicts on the commits they're about."""
    for state in states:
        path = folder / f"{state.pr.number}.json"
        if not path.is_file():
            continue
        verdict = json.loads(path.read_text())
        if verdict["head"] == state.pr.head and verdict["decision"] in ("merge", "ask", "hold"):
            set_status(state.pr.head, REVIEWED, "success", "Reviewed", run_url())
            state.verdict = verdict
            state.statuses = statuses(state.pr.head)


def record_merged(artifacts: pathlib.Path, token: str) -> bool:
    """Record newly merged certificates, in a pull request of its own: when
    each was submitted, and the verification of those that passed their check.
    Finds them from what's on main, so that it makes up for a run that was cut
    off, and covers those merged by hand. Finishes one that's already open
    first, rather than opening another for the same certificates."""
    finished = open_records()
    for data in finished:
        merge_record(data)
    git("fetch", "--quiet", "origin", "main")
    git("switch", "--quiet", "--detach", "origin/main")
    certificates = load_certificates()
    before = load_submitted()
    submitted = update_submitted(before, certificates)
    dated = sum(before.get(cert_id) != time_ for cert_id, time_ in submitted.items())
    if submitted != before:
        write_submitted(submitted)
    added, numbers = record_verifications(certificates, artifacts)
    if not added and submitted == before:
        return bool(finished)
    if added:
        title = f"Record the verification of {added} certificate{'s' if added != 1 else ''}"
        body = "The certificates from " + ", ".join(f"#{n}" for n in numbers) + " passed their checks."
    else:
        title = "Record when certificates were submitted"
        body = ""
    if dated:
        body += f"\n\nIt also records when {dated} certificate{'s were' if dated != 1 else ' was'} submitted." if added \
            else f"For {dated} certificate{'s' if dated != 1 else ''} merged since the last record."
    branch = f"{RECORD_BRANCH}{os.environ.get('GITHUB_RUN_ID', int(time.time()))}"
    git("switch", "--quiet", "-c", branch)
    git("-c", f"user.name={BOT}", "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
        "commit", "--quiet", "-am", title)
    subprocess.run(["gh", "auth", "setup-git"], check=True)
    git("push", "--quiet", "origin", branch)
    # GitHub holds the builds of a pull request opened with the workflow's own
    # token until someone approves them, so open it with another
    data = api("pulls", "POST", token=token, base="main", head=branch, title=title,
               body=body.strip() or "Removes the times of certificates that are no longer here.")
    merge_record(data)
    return True


def record_verifications(certificates: Mapping[str, Mapping[str, Any]], artifacts: pathlib.Path) -> tuple[int, list[int]]:
    """Add merged certificates that passed their check to the manifest.
    Returns how many, and the pull requests they're from. Starts from the
    certificates that aren't verified, and looks for a check in each pull
    request that added or changed their evidence, however long ago."""
    manifest = load_manifest()
    pending = {
        cert_id: evidence_hash(cert) for cert_id, cert in certificates.items()
        if certificate_status(cert, manifest) in ("pending", "stale")
    }
    passed: dict[int, tuple[dict[str, Any], str] | None] = {}
    added, numbers = 0, set()
    for cert_id, digest in list(pending.items()):
        for commit in evidence_commits(certificates[cert_id]):
            pr = merged_pull(commit)
            if pr is None:
                continue
            number = pr["number"]
            if number not in passed:
                passed[number] = passed_checks(number, pr["head"]["sha"], artifacts)
            if passed[number] is None:
                continue
            checks, url = passed[number]
            if checks["verified"].get(cert_id) != digest:
                continue
            lean = {}
            if certificates[cert_id]["kind"] == "lean":
                lean["lean"] = lean_version(git("show", f"{checks['checker']}:formal/lean-toolchain"))
            manifest[cert_id] = {
                "sha256": pending.pop(cert_id), "checker": checks["checker"], "verified_by": BOT,
                "date": checks["date"], **lean, "run": url,
            }
            added += 1
            numbers.add(number)
            break
    if pending:
        print(f"::warning::{len(pending)} certificates on main await verification: {sorted(pending)[:20]}")
    if added:
        write_manifest(manifest)
    return added, sorted(numbers)


def passed_checks(number: int, head: str, artifacts: pathlib.Path) -> tuple[dict[str, Any], str] | None:
    """The result of the check of a pull request's last version, and its
    run's URL, if it finished."""
    checked = next((s for s in statuses(head) if s["context"] == CHECKED and s["state"] == "success"), None)
    if checked is None:
        return None
    checks = load_artifact(checked["target_url"], f"contribution-{number}", "checks.json", artifacts)
    return (checks, checked["target_url"]) if checks else None


def open_records() -> list[dict[str, Any]]:
    """The open pull requests that record merged certificates, oldest first."""
    return [
        data for data in api_list("pulls?state=open&base=main&sort=created&direction=asc")
        if data["head"]["ref"].startswith(RECORD_BRANCH) and data["head"]["repo"]
        and data["head"]["repo"]["full_name"] == REPO
    ]


def merge_record(data: dict[str, Any]) -> None:
    """Merge a pull request that records merged certificates, once it builds."""
    number, sha = data["number"], data["head"]["sha"]
    deadline = time.monotonic() + BUILD_MINUTES * 60
    while (build := build_conclusion(sha)) in (None, "running"):
        if time.monotonic() > deadline:
            raise RuntimeError(f"#{number}, which records verifications, is still waiting for its build check. It may "
                               "need approval to run. No other is opened until it's merged or closed.")
        time.sleep(15)
    if build != "success":
        raise RuntimeError(f"the build check of #{number}, which records verifications, ended with {build}")
    gh("pr", "merge", str(number), "--repo", REPO, "--squash", "--delete-branch", "--match-head-commit", sha)


def build_conclusion(sha: str) -> str | None:
    """How the required `build` check of a commit went: its conclusion,
    "running", or None if it hasn't started."""
    runs = api(f"commits/{sha}/check-runs?check_name=build&filter=latest")["check_runs"]
    runs = [r for r in runs if r["app"]["slug"] == "github-actions"]
    return max(runs, key=lambda r: r["id"])["conclusion"] or "running" if runs else None


def run(verdicts: pathlib.Path, dry_run: bool) -> None:
    actor = Actor(allowed_kinds(), dry_run)
    # Not left where anything else that's run could read it
    token = os.environ.pop("RECORD_TOKEN", "")
    if actor.allowed and not dry_run and not token:
        sys.exit("AUTOMERGE is set, but not the secret RECORD_TOKEN: see .github/PIPELINE.md")
    failed = False
    with tempfile.TemporaryDirectory() as tmp:
        artifacts = pathlib.Path(tmp).resolve()
        states = open_pull_requests(artifacts)
        if not dry_run:
            record_verdicts(verdicts, states)
        if actor.allowed and not dry_run:
            for name, (color, description) in LABELS.items():
                gh("label", "create", name, "--repo", REPO, "--force", "--color", color, "--description", description)
        for state, decision in decisions(states):
            try:
                actor.act(state, decision)
            except (RuntimeError, subprocess.SubprocessError, OSError) as e:
                failed = True
                print(f"::error::#{state.pr.number}: {e}")
                actor.report(state, Decision("error", str(e)), True)
        if actor.allowed and not dry_run:
            recorded = record_merged(artifacts, token)
            if actor.merged or recorded:
                # A merge by a workflow doesn't start this, so start it to
                # publish the site
                gh("workflow", "run", "site.yml", "--repo", REPO, "--ref", "main")
    summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if summary:
        mode = f"handling {', '.join(sorted(actor.allowed))}" if actor.allowed else "test mode, so nothing was done"
        with open(summary, "a") as file:
            file.write(f"### Pull requests ({mode})\n\nIn brackets: what would have been done.\n\n"
                       "| Pull request | Action | Why |\n| --- | --- | --- |\n" + "\n".join(actor.log) + "\n")
    if failed:
        sys.exit(1)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    plan_parser = commands.add_parser("plan")
    plan_parser.add_argument("--todo", type=pathlib.Path, required=True)
    run_parser = commands.add_parser("run")
    run_parser.add_argument("--verdicts", type=pathlib.Path, required=True)
    run_parser.add_argument("--dry-run", action="store_true", help="only say what would be done")
    args = parser.parse_args()
    if args.command == "plan":
        plan(args.todo)
    else:
        run(args.verdicts, args.dry_run)


if __name__ == "__main__":
    main()
