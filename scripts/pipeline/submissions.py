"""Record when the certificates on main were submitted.

A certificate's time is when it was pushed in the form that was merged, which
is also what decides the order that competing pull requests are merged in (see
queue.py). It's added to certificates/submitted.yml after merging, for any
certificate on main without one, however it was merged. An entry that's there
already is left alone, so it can be corrected by hand, unless the certificate
has since been replaced by someone else's.
"""

import datetime
import functools
import pathlib
from typing import Any, Mapping

from certificates import CertificateError, format_time
from certificates.loading import submitter
from certificates.manifest import evidence_files

from . import queue
from .github import api, git
from .queue import certificate_at

# How far back to look for certificates replaced under the same ID
REPLACED_DAYS = 7


def update_submitted(submitted: Mapping[str, str], certificates: Mapping[str, Mapping[str, Any]]) -> dict[str, str]:
    """The times that certificates were submitted, brought up to date with
    those at HEAD, which is main."""
    result = {cert_id: time for cert_id, time in submitted.items() if cert_id in certificates}
    for cert_id, cert in certificates.items():
        if cert_id in result:
            continue
        commit = git("log", "-1", "--first-parent", "--no-renames", "--diff-filter=A", "--format=%H", "HEAD", "--",
                     cert["path"]).strip()
        if not commit:
            print(f"::warning::{cert_id} isn't in the history of main")
            continue
        old_id = renamed_from(commit, cert["path"])
        result[cert_id] = submitted.get(old_id) or format_time(submission_time(commit, cert["path"]))
    for commit, path in replacements():
        cert_id = pathlib.Path(path).stem
        if cert_id in submitted and cert_id in certificates:
            result[cert_id] = format_time(submission_time(commit, path))
    return result


def account(cert: Mapping[str, Any]) -> str:
    """Who submitted a certificate: their username, or else their name."""
    try:
        name, github = submitter(cert["submitted_by"], cert["path"])
    except CertificateError:
        return ""
    return (github or name).lower()


def renamed_from(commit: str, path: str) -> str | None:
    """The previous ID of a certificate that a commit adds, if it's one that
    the commit renames, as when a family is extended. One that takes the place
    of a different bound, or of someone else's, isn't the same certificate."""
    for line in git("show", "--first-parent", "--format=", "--name-status", "-M", "--diff-filter=R", commit, "--",
                    "certificates").splitlines():
        _, old, new = line.split("\t")
        if new != path:
            continue
        before, after = certificate_at(f"{commit}^", old), certificate_at(commit, new)
        if before and after and account(before) == account(after) \
                and all(before[field] == after[field] for field in ("bound", "value", "kind")):
            return pathlib.Path(old).stem
    return None


def replacements() -> list[tuple[str, str]]:
    """Recent commits that replaced a certificate with someone else's under
    the same ID, such as an attested one with one that can be checked here,
    and the certificates' paths, oldest first."""
    result = []
    commit = ""
    for line in git("log", "--first-parent", "--reverse", "--no-renames", "--diff-filter=M", "--name-only",
                    f"--since={REPLACED_DAYS} days ago", "--format=@%H", "HEAD", "--", "certificates").splitlines():
        if line.startswith("@"):
            commit = line[1:]
        elif line.count("/") == 2 and line.endswith(".yml"):
            before, after = certificate_at(f"{commit}^", line), certificate_at(commit, line)
            if before and after and account(before) != account(after) \
                    and queue.evidence_at(f"{commit}^", line) != queue.evidence_at(commit, line):
                result.append((commit, line))
    return result


@functools.cache
def merged_pull(commit: str) -> dict[str, Any] | None:
    """GitHub's data on the pull request that a commit on main was merged
    from, if any."""
    return next((p for p in api(f"commits/{commit}/pulls") if p["merged_at"] and p["base"]["ref"] == "main"), None)


def evidence_commits(cert: Mapping[str, Any]) -> list[str]:
    """The commits on main that added a certificate or have since changed it
    or its evidence files, newest first."""
    history = ["log", "--first-parent", "--no-renames", "--format=%H"]
    added = git(*history, "-1", "--diff-filter=A", "HEAD", "--", cert["path"]).strip()
    if not added:
        return []
    files = [cert["path"], *map(str, evidence_files(cert))]
    return [*git(*history, f"{added}..HEAD", "--", *files).split(), added]


@functools.cache
def merged_from(commit: str) -> tuple[queue.PullRequest, dict[str, datetime.datetime]] | None:
    """The pull request that a commit on main was merged from, if any, and
    when its commits were received."""
    data = merged_pull(commit)
    if data is None:
        return None
    git("fetch", "--quiet", "origin", f"pull/{data['number']}/head")
    pr = queue.PullRequest(number=data["number"], author=data["user"]["login"] if data["user"] else "",
                           head=data["head"]["sha"], title=data["title"], created=queue.parse_time(data["created_at"]))
    return pr, queue.receive_times(pr, f"{commit}^")


def submission_time(commit: str, path: str) -> datetime.datetime:
    """When the certificate that a commit on main added or replaced was
    submitted: when it was pushed to its pull request, or when it reached
    main if there wasn't one."""
    merged = queue.parse_time(git("log", "-1", "--format=%cI", commit).strip())
    source = merged_from(commit)
    if source is None:
        return merged
    pr, received = source
    return min(queue.push_time(pr, path, received), merged)
