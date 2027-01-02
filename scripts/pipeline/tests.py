"""Tests of the pull request pipeline that need no network.

Usage: PYTHONPATH=scripts python -m unittest pipeline.tests
"""

import datetime
import os
import pathlib
import subprocess
import tempfile
import unittest
from unittest import mock

from certificates import evidence_hash, lean

from . import act, check, queue, submissions
from .decide import MAX_ASKS, Conversation, Decision, decide
from .github import git, merge_commit
from .queue import PullRequest, waits_for
from .review import shorten_diff
from .rules import Facts, check_rules, shorten_output
from .sources import Page, Unreadable, added_lines, check_public, cited_links, fetch_all, links_in

UTC = datetime.timezone.utc
NOW = datetime.datetime(2026, 12, 23, 12, tzinfo=UTC)
DAY = datetime.timedelta(days=1)
CERT = """\
constant: {constant}
bound: lower
value: {value}
kind: witness
witness: {{format: graph6, data: 'A_'}}
submitted_by: {by}
{extra}"""


def checks(outcome="pass", text="", kinds=("witness",), approved=False, attested=()):
    problems = [] if outcome == "pass" else [{"action": outcome, "text": text}]
    return {"outcome": outcome, "problems": problems, "kinds": list(kinds), "approved": approved,
            "attested": list(attested)}


def verdict(decision):
    return {"decision": decision, "summary": "s", "comment": "c", "maintainer_note": "n"}


class Decide(unittest.TestCase):
    def action(self, checks, verdict=None, waiting=(), **conversation):
        return decide(checks, verdict, Conversation(**conversation), list(waiting), NOW).action

    def test_steps(self):
        self.assertEqual(self.action(None), "check")
        self.assertEqual(self.action(checks()), "review")
        self.assertEqual(self.action(checks(), verdict("merge")), "merge")
        self.assertEqual(self.action(checks(), verdict("merge"), waiting=[3]), "wait")
        self.assertEqual(self.action(checks(kinds=()), verdict("merge")), "hold")

    def test_failed_checks_never_merge(self):
        for outcome in ("ask", "hold", "close"):
            self.assertEqual(self.action(checks(outcome), verdict("merge")), outcome)
            self.assertEqual(self.action(checks(outcome, approved=True), verdict("merge"), approved=NOW), outcome)

    def test_held(self):
        self.assertEqual(self.action(checks(), verdict("merge"), held=True), "none")
        self.assertEqual(self.action(checks(), verdict("hold")), "hold")
        self.assertEqual(self.action(checks("hold"), held=True, approved=NOW), "check")

    def test_approval_covers_what_was_known(self):
        """A review's hold is settled by an approval given after it was
        reported, but not by an earlier one."""
        hour = datetime.timedelta(hours=1)
        for decision in ("hold", "merge"):
            known = dict(held=True, reviewed=NOW - 3 * hour, holds=[NOW - 2 * hour], approved=NOW - hour)
            self.assertEqual(self.action(checks(approved=True), verdict(decision), **known), "merge")
        # Told of something else since, such as that GitHub refused the merge
        known["holds"].append(NOW)
        self.assertEqual(self.action(checks(approved=True), verdict("hold"), **known), "merge")
        early = dict(held=True, holds=[NOW - 3 * hour], approved=NOW - 2 * hour, reviewed=NOW - hour)
        self.assertEqual(self.action(checks(approved=True), None, **{**early, "reviewed": None}), "review")
        self.assertEqual(self.action(checks(approved=True), verdict("merge"), **early), "merge")
        self.assertEqual(self.action(checks(approved=True), verdict("hold"), **early), "hold")
        never_told = dict(approved=NOW, reviewed=NOW - hour)
        self.assertEqual(self.action(checks(approved=True), verdict("hold"), **never_told), "hold")

    def test_attested(self):
        """Attested certificates are reviewed, then always left to the
        maintainer, with what the review found."""
        attested = checks(attested=["a"])
        self.assertEqual(self.action(attested), "review")
        self.assertEqual(self.action(attested, verdict("ask")), "ask")
        for decision in ("merge", "hold"):
            result = decide(attested, verdict(decision), Conversation(), [], NOW)
            self.assertEqual((result.action, result.reviewed), ("hold", True))
            self.assertIn("`a`", result.text)
            self.assertTrue(result.text.endswith("\n\nn"))
            self.assertEqual("ready to accept" in result.text, decision == "hold")
        approved = checks(attested=["a"], approved=True)
        self.assertEqual(self.action(approved, verdict("merge"), approved=NOW), "merge")
        # Checked while approved, but the approval has been taken back
        self.assertEqual(self.action(approved, verdict("merge")), "hold")

    def test_asking(self):
        self.assertEqual(self.action(checks("ask"), asked=NOW - DAY), "none")
        self.assertEqual(self.action(checks("ask"), asked=NOW - 15 * DAY), "close")
        self.assertEqual(self.action(checks("ask"), asked=NOW - 2 * DAY, replied=NOW - DAY), "hold")
        # A reply to the reviewer gets another review, up to a point
        reply = dict(asked=NOW - 2 * DAY, replied=NOW - DAY, reviewed=NOW - 2 * DAY)
        self.assertEqual(self.action(checks(), verdict("ask"), **reply), "review")
        self.assertEqual(self.action(checks(), verdict("ask"), asks=3, **reply), "hold")
        self.assertEqual(self.action(checks(), verdict("ask"), **{**reply, "reviewed": NOW}), "ask")


class Act(unittest.TestCase):
    def test_asks_once_when_merging(self):
        """Something that stops a merge is asked about once, not on every run."""
        def outcome(**conversation):
            state = mock.Mock(checks={"kinds": ["witness"]})
            state.pr = PullRequest(number=1, author="a", head="h", title="t", created=NOW, labels=[])
            state.conversation.return_value = Conversation(**conversation)
            actor = act.Actor({"witness"}, dry_run=False)
            with mock.patch.object(actor, "merge", return_value=Decision("ask", "It conflicts")), \
                    mock.patch.object(actor, "comment") as comment, mock.patch.object(actor, "label"), \
                    mock.patch.object(act, "now", return_value=NOW):
                actor.act(state, Decision("merge"))
            return [call.args[1] for call in comment.call_args_list]

        hour = datetime.timedelta(hours=1)
        self.assertEqual(outcome(), ["ask"])
        self.assertEqual(outcome(asked=NOW - hour, asks=1), [])
        self.assertEqual(outcome(asked=NOW - 2 * hour, asks=1, replied=NOW - hour), ["ask"])
        self.assertEqual(outcome(asked=NOW - 2 * hour, asks=MAX_ASKS, replied=NOW - hour), ["hold"])


    def test_hold_withdraws_approval(self):
        """The label is taken off when a review finds something new, so that
        adding it again counts, and the footer says whether AI was involved."""
        for reviewed in (True, False):
            state = mock.Mock(checks={"kinds": ["witness"]})
            state.pr = PullRequest(1, "a", "h", "t", NOW, labels=[act.HELD_LABEL, act.APPROVED_LABEL])
            with mock.patch.object(act, "api") as api:
                act.Actor({"witness"}, dry_run=False).act(state, Decision("hold", "why", reviewed=reviewed))
            calls = [call.args for call in api.call_args_list]
            self.assertEqual(calls[0], ("issues/1/comments", "POST"))
            self.assertEqual(calls[1:], [("issues/1/labels/approved", "DELETE")] if reviewed else [])
            self.assertEqual("Claude" in api.call_args_list[0].kwargs["body"], reviewed)

    def test_label_removed_once(self):
        """GitHub gives an error for removing a label that's already gone."""
        state = mock.Mock(checks={"kinds": ["witness"], "checker": "c"})
        state.pr = PullRequest(number=1, author="a", head="h", title="t", created=NOW, labels=[act.ASKED_LABEL])
        actor = act.Actor({"witness"}, dry_run=False)
        with mock.patch.object(actor, "build_status", return_value="success"), \
                mock.patch.object(actor, "check_merged", return_value=None), \
                mock.patch.object(act, "git", return_value=""), \
                mock.patch.object(act, "merge_commit", return_value=[]), \
                mock.patch.object(act, "api") as api:
            actor.act(state, Decision("merge"))
        self.assertEqual([call.args[1] for call in api.call_args_list], ["PUT", "DELETE"])

    def test_checkers_changed(self):
        """Only a change that could affect the evidence needs another check."""
        cases = [  # path, whether it matters to witnesses, and to Lean proofs
            ("scripts/certificates/graphs.py", True, True),
            ("scripts/certificates/families/schur.py", True, True),
            ("scripts/verify_certificates.py", True, True),
            ("scripts/pipeline/check.py", True, True),
            ("scripts/certificates/lean.py", False, True),
            ("scripts/check_lean.lean", False, True),
            ("formal/lean-toolchain", False, True),
            ("formal/LeapsInBounds/Statements/Schur.lean", False, True),
            ("scripts/certificates/tests.py", False, False),
            ("scripts/process_data.py", False, False),
            ("scripts/pipeline/act.py", False, False),
            ("certificates/schur/a.yml", False, False),
        ]
        here = os.getcwd()
        with tempfile.TemporaryDirectory() as tmp:
            try:
                os.chdir(tmp)
                git("init", "--quiet")
                identity = ("-c", "user.name=t", "-c", "user.email=t@example.com")
                git(*identity, "commit", "--quiet", "--allow-empty", "-m", "start")
                for path, witness, proof in cases:
                    with self.subTest(path):
                        pathlib.Path(path).parent.mkdir(parents=True, exist_ok=True)
                        pathlib.Path(path).write_text("changed")
                        git("add", path)
                        git(*identity, "commit", "--quiet", "-m", path)
                        self.assertEqual(act.checkers_changed("HEAD~1", "HEAD", lean=False), witness)
                        self.assertEqual(act.checkers_changed("HEAD~1", "HEAD", lean=True), proof)
            finally:
                os.chdir(here)

    def test_merge_not_allowed(self):
        """If GitHub refuses a merge for want of permission, it's left to the
        maintainer, but other failures aren't hidden."""
        def merge(error):
            state = mock.Mock(checks={"kinds": ["witness"], "checker": "c"})
            state.pr = PullRequest(number=1, author="a", head="h", title="t", created=NOW, labels=[])
            actor = act.Actor({"witness"}, dry_run=False)
            with mock.patch.object(actor, "build_status", return_value="success"), \
                    mock.patch.object(actor, "check_merged", return_value=None), \
                    mock.patch.object(act, "git", return_value=""), \
                    mock.patch.object(act, "merge_commit", return_value=[]), \
                    mock.patch.object(act, "api", side_effect=RuntimeError(error)):
                return actor.merge(state, Decision("merge")).action

        self.assertEqual(merge("gh: Resource not accessible by integration (HTTP 403)"), "hold")
        with self.assertRaises(RuntimeError):
            merge("gh: Head branch was modified (HTTP 409)")

    def test_unfinished_record_first(self):
        """A pull request that records verifications is finished before
        another is opened, and stops that if it can't be."""
        def data(ref, repo=act.REPO):
            return {"number": 5, "head": {"ref": ref, "sha": "s", "repo": {"full_name": repo}}}

        listed = [data("verified/1"), data("verified/2", "someone/fork"), data("other")]
        with mock.patch.object(act, "api_list", return_value=listed):
            self.assertEqual(act.open_records(), listed[:1])
        with mock.patch.object(act, "open_records", return_value=listed[:1]), \
                mock.patch.object(act, "build_conclusion", return_value="failure"), \
                mock.patch.object(act, "git") as git_, mock.patch.object(act, "gh") as gh:
            with self.assertRaises(RuntimeError):
                act.record_merged(pathlib.Path("."), "token")
            git_.assert_not_called()
            gh.assert_not_called()

    def test_needs_token(self):
        with mock.patch.dict(os.environ, {"AUTOMERGE": "witness"}), mock.patch.object(act, "open_pull_requests") as opened:
            os.environ.pop("RECORD_TOKEN", None)
            with self.assertRaises(SystemExit):
                act.run(pathlib.Path("."), dry_run=False)
            opened.assert_not_called()


class Queue(unittest.TestCase):
    def test_received(self):
        """The earliest record of a version counts, whichever kind it is."""
        def received(builds, noted):
            queue.received_at.cache_clear()
            runs = {"workflow_runs": [{"created_at": t} for t in builds]}
            marks = [{"context": c, "created_at": t} for c, t in noted]
            with mock.patch.object(queue, "api", return_value=runs), \
                    mock.patch.object(queue, "statuses", return_value=marks):
                result = queue.received_at("sha")
            queue.received_at.cache_clear()
            return result and result.strftime("%H:%M")

        noted = [("contribution/received", "2026-12-01T10:30:00Z"), ("contribution/checked", "2026-12-01T08:00:00Z")]
        self.assertEqual(received(["2026-12-01T10:05:00Z", "2026-12-01T10:00:00Z"], noted), "10:00")
        self.assertEqual(received([], noted), "10:30")
        self.assertIsNone(received([], []))

    def test_order(self):
        bound = ("ramsey-4-6", "lower")
        first = PullRequest(9, "ann", "a", "", NOW, pushed={bound: NOW - DAY})
        second = PullRequest(8, "bob", "b", "", NOW - DAY, pushed={bound: NOW})
        same_author = PullRequest(7, "Bob", "c", "", NOW, pushed={bound: NOW - 2 * DAY})
        other_side = PullRequest(6, "cat", "d", "", NOW, pushed={("ramsey-4-6", "upper"): NOW - 3 * DAY})
        everyone = [first, second, same_author, other_side]
        self.assertEqual(waits_for(second, everyone), [9])
        self.assertEqual(waits_for(first, everyone), [7])
        self.assertEqual(waits_for(other_side, everyone), [])


class Submissions(unittest.TestCase):
    """Each test commits to a small repository, as main, with each commit
    taken to be merged from a pull request pushed an hour earlier."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, os.getcwd())
        os.chdir(tmp.name)
        self.hour = 0
        self.pushed = {}
        git("init", "-q", "-b", "main")
        self.commit({"certificates/verified.yml": ""})

    def commit(self, files):
        """Commit files, removing those given as None. Returns the time it
        was pushed, as text."""
        for path, text in files.items():
            file = pathlib.Path(path)
            if text is None:
                file.unlink()
            else:
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(text)
        self.hour += 2
        # Recent, since only recent commits are searched for replacements
        merged = datetime.datetime.now(UTC).replace(microsecond=0) - datetime.timedelta(hours=48 - self.hour)
        git("add", "-A")
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "x"], check=True,
                       env={**os.environ, "GIT_COMMITTER_DATE": merged.isoformat()})
        time = merged - datetime.timedelta(hours=1)
        self.pushed[git("rev-parse", "HEAD").strip()] = time
        return submissions.format_time(time)

    def update(self, submitted):
        certificates = {p.stem: {"path": str(p)} for p in pathlib.Path("certificates").glob("*/*.yml")}
        with mock.patch.object(submissions, "submission_time", lambda commit, path: self.pushed[commit]):
            return submissions.update_submitted(submitted, certificates)

    def cert(self, value, by="ann", data="'A_'", constant="ramsey-3-4"):
        return CERT.format(constant=constant, value=value, by=by, extra="").replace("'A_'", data)

    def test_added(self):
        first = self.commit({"certificates/ramsey/a.yml": self.cert(8)})
        second = self.commit({"certificates/ramsey/b.yml": self.cert(9)})
        self.assertEqual(self.update({}), {"a": first, "b": second})
        # Those recorded are left alone, and those no longer here are removed
        self.assertEqual(self.update({"a": "by hand", "gone": "x"}), {"a": "by hand", "b": second})

    def test_renamed(self):
        old, new = "certificates/ramsey/a.yml", "certificates/ramsey/b.yml"
        first = self.commit({old: self.cert(8)})
        self.commit({old: None, new: self.cert(8, constant="ramsey-3-4-2")})
        self.assertEqual(self.update({"a": first}), {"b": first})

    def test_better_is_not_renamed(self):
        """A better bound in place of a similar file is a new certificate, and
        so is the same bound from someone else."""
        old, new = "certificates/ramsey/a.yml", "certificates/ramsey/b.yml"
        for changed in (dict(value=9), dict(value=8, by="bob")):
            with self.subTest(changed):
                first = self.commit({old: self.cert(8)})
                second = self.commit({old: None, new: self.cert(**changed)})
                self.assertEqual(self.update({"a": first}), {"b": second})
                self.commit({new: None})

    def test_replaced(self):
        path = "certificates/ramsey/a.yml"
        first = self.commit({path: self.cert(8)})
        # A new name, a new credit, or the same person's own new evidence
        self.commit({path: self.cert(8, by="{github: Ann, name: Ann A}")})
        self.commit({path: self.cert(8, by="{github: Ann, name: Ann A}", data="'B_'")})
        self.commit({path: self.cert(8, by="cat", data="'B_'")})
        self.assertEqual(self.update({"a": first}), {"a": first})
        second = self.commit({path: self.cert(8, by="bob", data="'C_'")})
        self.assertEqual(self.update({"a": first}), {"a": second})

    def test_edited(self):
        """Its notes and credit can be edited without changing when it was
        pushed, but not its value or evidence."""
        path, first = "certificates/ramsey/a.yml", NOW - DAY
        cert = self.cert(8).replace("{format: graph6, data: 'A_'}", "{format: graph6, file: a.g6}")
        self.commit({path: cert, "certificates/ramsey/a.g6": "A_"})
        old = git("rev-parse", "HEAD").strip()
        for files, expected in (({path: cert.replace("by: ann", "by: {github: ann, name: A}") + "notes: x\n"}, first),
                                ({path: cert.replace("value: 8", "value: 9")}, NOW),
                                ({path: cert, "certificates/ramsey/a.g6": "B_"}, NOW)):
            self.commit(files)
            head = git("rev-parse", "HEAD").strip()
            pr = PullRequest(1, "ann", head, "", first)
            self.assertEqual(queue.push_time(pr, path, {old: first, head: NOW}), expected)

    def test_submission_time(self):
        """When it was pushed, but no later than it was merged."""
        self.commit({"certificates/ramsey/a.yml": self.cert(8)})
        commit = git("rev-parse", "HEAD").strip()
        merged = self.pushed[commit] + datetime.timedelta(hours=1)
        pr = PullRequest(1, "ann", commit, "", merged - DAY)
        for received, expected in ((merged - 3 * DAY, merged - 3 * DAY), (merged + DAY, merged)):
            with mock.patch.object(submissions, "merged_from", return_value=(pr, {commit: received})):
                self.assertEqual(submissions.submission_time(commit, "certificates/ramsey/a.yml"), expected)
        with mock.patch.object(submissions, "merged_from", return_value=None):
            self.assertEqual(submissions.submission_time(commit, "certificates/ramsey/a.yml"), merged)

    def test_record(self):
        """A check is found from the commits that added or changed the
        certificate's evidence, whatever else has been merged since, and only
        counts for the evidence it checked."""
        path, witness = "certificates/ramsey/a.yml", "certificates/ramsey/a.g6"
        text = self.cert(8).replace("data: 'A_'", "file: a.g6")
        cert = {"id": "a", "path": path, "constant": "ramsey-3-4", "bound": "lower", "value": 8, "kind": "witness",
                "witness": {"format": "graph6", "file": "a.g6"}}
        commits, results = [], {}

        def merge(files, verified):
            self.commit(files)
            commits.append(git("rev-parse", "HEAD").strip())
            results[len(commits)] = {"checker": "c", "date": "2026-12-31", "verified": {"a": evidence_hash(cert)} if verified else {}}

        def record():
            with mock.patch.object(act, "merged_pull", lambda c: {"number": commits.index(c) + 1, "head": {"sha": c}}), \
                    mock.patch.object(act, "passed_checks", lambda n, head, _: (results[n], f"run/{n}")), \
                    mock.patch.object(act, "write_manifest") as write:
                added = act.record_verifications({"a": cert}, pathlib.Path("."))
            return added, write.call_args and write.call_args.args[0]["a"]["run"]

        merge({path: text, witness: "A_"}, verified=True)
        merge({"certificates/ramsey/b.yml": self.cert(9)}, verified=False)
        merge({path: text + "notes: x\n"}, verified=False)
        self.assertEqual(record(), ((1, [1]), "run/1"))
        merge({witness: "B_"}, verified=False)
        self.assertEqual(record(), ((0, []), None))
        merge({witness: "C_"}, verified=True)
        self.assertEqual(record(), ((1, [5]), "run/5"))


class Rules(unittest.TestCase):
    """Each test commits a change on top of a small repository, merges it, and
    applies the rules."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = pathlib.Path(tmp.name).resolve()
        self.repo = self.tmp / "repo"
        root = pathlib.Path(__file__).resolve().parents[2]
        self.write("constants/families.yml", (root / "constants/families.yml").read_text())
        self.write("certificates/ramsey/ramsey-3-3-lower-6.yml", self.cert("ramsey-3-3", 6, by="someone"))
        self.write("certificates/verified.yml", "")
        self.write("certificates/submitted.yml", "")
        self.write("literature/sources.yml", "")
        self.write("scripts/x.py", "")
        self.git("init", "-q", "-b", "main")
        self.commit()

    def git(self, *args):
        subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args], cwd=self.repo, check=True,
                       capture_output=True)

    def write(self, path, text):
        file = self.repo / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "x")

    def cert(self, constant, value, by="Ann", extra=""):
        return CERT.format(constant=constant, value=value, by=by, extra=extra)

    def apply(self, files, approved=False):
        self.git("switch", "-q", "-C", "change", "main")
        for path, text in files.items():
            if text is None:
                (self.repo / path).unlink()
            elif isinstance(text, pathlib.Path):
                (self.repo / path).symlink_to(text)
            else:
                self.write(path, text)
        self.commit()
        head = git("rev-parse", "HEAD", cwd=self.repo).strip()
        self.git("switch", "-q", "main")
        merged = self.tmp / "merged"
        self.assertEqual(merge_commit(self.repo, merged, "main", head), [])
        facts = check_rules(self.repo, merged, "ann", approved)
        return sorted({p.action for p in facts.problems}), facts

    def test_good_certificate(self):
        actions, facts = self.apply({"certificates/ramsey/ramsey-3-4-lower-9.yml": self.cert("ramsey-3-4", 9),
                                     "notes/ramsey.md": "x"})
        self.assertEqual((actions, facts.kinds), ([], ["notes", "witness"]))

    def test_first_in_family(self):
        # The family has no certificates yet, so it has no directory
        actions, facts = self.apply({"certificates/schur/schur-4-lower-44.yml": self.cert("schur-4", 44)})
        self.assertEqual((actions, facts.kinds, list(facts.certificates)), ([], ["witness"], ["schur-4-lower-44"]))

    def test_other_files(self):
        for path in ["scripts/x.py", "scripts/certificates/families/ramsey.py", ".github/workflows/a.yml", "AGENTS.md",
                     ".gitattributes", "certificates/.gitattributes", "certificates/new-family/a.yml", "CLAUDE.md",
                     ".claude/settings.json", "certificates/ramsey/sub/a.yml", "constants/families.yml", "notes/a/b.md",
                     "formal/LeapsInBounds/Statements/Ramsey.lean", "formal/lakefile.toml", "literature/README.md"]:
            with self.subTest(path):
                self.assertEqual(self.apply({path: "changed"}, approved=True)[0], ["hold"])

    def test_link(self):
        path = "certificates/ramsey/a.g6"
        self.assertEqual(self.apply({path: pathlib.Path("/etc/passwd")}, approved=True)[0], ["hold"])

    def test_manifest_and_research(self):
        self.assertEqual(self.apply({"certificates/verified.yml": "a: 1"})[0], ["ask"])
        self.assertEqual(self.apply({"certificates/submitted.yml": "a: 1"})[0], ["ask"])
        self.assertEqual(self.apply({"scripts/research/a.py": "x"})[0], ["ask"])

    def test_wrong_details(self):
        path = "certificates/ramsey/ramsey-3-4-lower-9.yml"
        self.assertEqual(self.apply({path: self.cert("ramsey-3-4", 9, by="bob")})[0], ["ask"])
        self.assertEqual(self.apply({path: "- not\n- a certificate\n"})[0], ["ask"])
        outside = self.cert("ramsey-3-4", 9).replace("data: 'A_'", "file: ../../../etc/passwd")
        self.assertEqual(self.apply({path: outside})[0], ["ask"])

    def test_out_of_range(self):
        outside = {"certificates/ramsey/ramsey-90-91-lower-9.yml": self.cert("ramsey-90-91", 9)}
        inside = {"certificates/ramsey/ramsey-3-4-lower-9.yml": self.cert("ramsey-3-4", 9)}
        self.assertEqual(self.apply(outside)[0], ["close"])
        self.assertEqual(self.apply({**outside, **inside})[0], ["ask"])

    def test_needs_approval(self):
        removal = {"certificates/ramsey/ramsey-3-3-lower-6.yml": None, "notes/ramsey.md": "x"}
        self.assertEqual(self.apply(removal)[0], ["hold"])
        self.assertEqual(self.apply(removal, approved=True)[0], [])

    def test_attested(self):
        path = "certificates/ramsey/ramsey-3-4-lower-9.yml"
        for extra, attested in (("attestation: {}\n", ["ramsey-3-4-lower-9"]), ("", [])):
            for approved in (False, True):
                actions, facts = self.apply({path: self.cert("ramsey-3-4", 9, extra=extra)}, approved)
                self.assertEqual((actions, facts.attested), ([], attested))

    def test_conflict(self):
        self.git("switch", "-q", "-c", "other")
        self.write("scripts/x.py", "one")
        self.commit()
        self.git("switch", "-q", "main")
        self.write("scripts/x.py", "two")
        self.commit()
        self.assertEqual(merge_commit(self.repo, self.tmp / "merged", "main", "other"), ["scripts/x.py"])


class Verify(unittest.TestCase):
    def test_uncached_imports(self):
        with tempfile.TemporaryDirectory() as tmp:
            proofs = pathlib.Path(tmp) / "LeapsInBounds/Proofs"
            proofs.mkdir(parents=True)
            (proofs / "A.lean").write_text(
                "module\n\npublic import Mathlib.Tactic\nimport Archive.Sensitivity\n"
                "public import Counterexamples.Phillips\n-- import Archive.Comment\n"
            )
            (proofs / "B.lean").write_text("import Archive.Sensitivity\nimport LeapsInBounds.Proofs.Archive.C\n")
            with mock.patch.object(lean, "FORMAL_DIR", pathlib.Path(tmp)):
                self.assertEqual(lean.uncached_imports(), ["Archive.Sensitivity", "Counterexamples.Phillips"])

    def test_lean_version(self):
        self.assertEqual(lean.lean_version("leanprover/lean4:v4.37.1\n"), "v4.37.1")

    def test_shorten_output(self):
        def built(n, *messages):
            return "\n".join([f"⚠ [{n}/200] Built LeapsInBounds.Proofs.M{n} (1.8s)", *messages, ""])

        noise = [
            f"warning: LeapsInBounds/Proofs/M.lean: imports `Mathlib.M{i}` from package `mathlib`, which is designed "
            "for use with the module system; consider adding `module` to the start of this file" for i in range(6)
        ]
        failure = "✖ [150/200] Building Mathlib.X (14ms)\nerror: read-only file system (error code: 30)\n"
        summary = "Some required targets logged failures:\n- Mathlib.X\nerror: build failed\n"
        other = built(100, "warning: A.lean:1:0: unused variable `x`")
        output = (
            "lake build failed:\n" + "".join(built(n, *noise) for n in range(50)) + other + failure
            + "".join(built(n, *noise) for n in range(151, 199)) + summary
        )
        self.assertEqual(shorten_output(output), "lake build failed:\n" + other + failure + summary)
        shown = shorten_output("first\n" + "x" * 50_000 + "\nlast")
        self.assertLess(len(shown), 3100)
        self.assertTrue(shown.startswith("first\n") and shown.endswith("\nlast"))

    def test_whose_failure(self):
        for error, action in [
            ("lake build failed:\nerror: read-only file system (error code: 30)", "hold"),
            ("lake build failed:\nerror: unsolved goals", "ask"),
        ]:
            with (
                mock.patch.object(check, "check_rules", return_value=Facts()),
                mock.patch.object(check, "structure_errors", return_value=""),
                mock.patch.object(check, "to_verify", return_value={}),
                mock.patch.object(check, "verify", return_value=({}, {"a": error}, [])),
            ):
                facts, _, _ = check.check(pathlib.Path(), pathlib.Path(), "someone", None, 1)
            self.assertEqual(check.outcome(facts), action)


class Review(unittest.TestCase):
    def test_shorten_diff(self):
        diff = "diff --git a/w b/w\n+" + "x" * 50_000 + "\ndiff --git a/n b/n\n+short\n"
        shown = shorten_diff(diff)
        self.assertLess(len(shown), 3000)
        self.assertIn("+short", shown)


class Sources(unittest.TestCase):
    def test_links(self):
        text = ("See [a](https://a.org/x_(y).pdf#page=9), (https://b.org/c). <https://d.org/e>; https://b.org/c, "
                "[https://f.org/g](https://f.org/h)")
        self.assertEqual(links_in(text), ["https://a.org/x_(y).pdf", "https://b.org/c", "https://d.org/e",
                                          "https://b.org/c", "https://f.org/g", "https://f.org/h"])

    def test_cited(self):
        """The sources of added bounds come first, including ones that are here
        already, and links that are only in removed lines are left out."""
        diff = ("diff --git a/notes/a.md b/notes/a.md\n--- a/notes/a.md\n+++ b/notes/a.md\n@@ -1 +1 @@\n"
                "-https://old.org\n+https://note.org\n"
                "diff --git a/literature/bounds/a.csv b/literature/bounds/a.csv\n--- a/literature/bounds/a.csv\n"
                "+++ b/literature/bounds/a.csv\n@@ -1,0 +2 @@\n+ramsey-3-3,6,,first,survey\n")
        sources = {"first": {"url": "https://first.org", "notes": "Also https://copy.org."},
                   "survey": {"doi": "https://doi.org/10.1/x"}, "other": {"url": "https://other.org"}}
        request = {"description": "https://said.org", "comments": [{"text": "https://note.org"}]}
        links = cited_links(added_lines(diff), sources, request)
        self.assertEqual(set(links[:3]), {"https://first.org", "https://copy.org", "https://doi.org/10.1/x"})
        self.assertEqual(links[3:], ["https://note.org", "https://said.org"])

    def test_private_addresses(self):
        for url in ("http://127.0.0.1/", "http://169.254.169.254/latest", "http://[::1]/", "http://10.0.0.1:80/",
                    "file:///etc/passwd", "ftp://1.1.1.1/"):
            with self.assertRaises(Unreadable):
                check_public(url)
        check_public("https://1.1.1.1/")

    def test_page(self):
        page = Page('<head><meta name="citation_pdf_url" content="/p.pdf"><style>x</style></head>'
                    "<p>R(3,3) &ge; <b>6</b></p><script>hidden()</script><p>End")
        self.assertEqual(page.text(), "R(3,3) ≥ 6\nEnd")
        self.assertEqual(page.paper, "/p.pdf")

    def test_unreadable(self):
        """One source that can't be read doesn't stop the others."""
        def download(url):
            if "bad" in url:
                raise Unreadable("the site bad.org answered with status 403")
            return url, "text/plain", b"R(3,3) >= 6"

        with tempfile.TemporaryDirectory() as tmp, mock.patch("pipeline.sources.download", download):
            folder = pathlib.Path(tmp) / "1"
            bad, good = fetch_all(["https://bad.org/", "https://good.org/"], folder)
            self.assertIn("403", bad["error"])
            self.assertEqual((folder / good["files"][0]).read_text(), "R(3,3) >= 6")
            self.assertTrue((folder / "index.json").is_file())


if __name__ == "__main__":
    unittest.main()
