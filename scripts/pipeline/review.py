"""Have Claude review pull requests that passed their checks.

Usage, from a checkout of the main branch:
    PYTHONPATH=scripts python -m pipeline.review --todo TODO.json --sources DIR --output DIR

TODO.json, written by `act.py plan`, lists the pull requests to review, with
what the checks found. The sources they cite, from any site, have been
downloaded by sources.py. Writes a verdict for each to <number>.json in the
output directory.

This runs in a job with no GitHub token. Claude can read the repository and
the downloaded sources, and fetch pages from the sites below. It can't run
anything or change anything: its verdict is only a recommendation, which act.py acts on if the checks
passed for the same commit.
"""

import argparse
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
from typing import Any

from .github import git, merge_commit

MODEL = os.environ.get("REVIEW_MODEL") or "sonnet"
MAX_TURNS = 60
MINUTES = 20
PROMPT = pathlib.Path(__file__).with_name("review.md")

# Where Claude can look further than the sources a pull request cites, which
# sources.py has downloaded from whatever site they're on. Limited to these so
# that text in a pull request, or in a source, can't get Claude to send anything
# to a site of its author's.
SITES = [
    "arxiv.org", "export.arxiv.org", "doi.org", "api.crossref.org", "zenodo.org", "github.com",
    "raw.githubusercontent.com", "oeis.org", "combinatorics.org", "www.combinatorics.org", "ajc.maths.uq.edu.au",
    "link.springer.com", "www.sciencedirect.com", "onlinelibrary.wiley.com", "www.cambridge.org", "www.ams.org",
    "epubs.siam.org", "dl.acm.org", "ieeexplore.ieee.org", "academic.oup.com", "www.tandfonline.com", "www.mdpi.com",
    "projecteuclid.org", "eudml.org", "hal.science", "drops.dagstuhl.de", "mathworld.wolfram.com", "en.wikipedia.org",
    "ljcr.dmgordon.org", "www.packomania.com", "erich-friedman.github.io", "cohn.mit.edu",
    "palomar-registry.org", "www.combinatoricswiki.org", "combinatoricswiki.org",
]

SCHEMA = {
    "type": "object",
    "properties": {
        "decision": {"type": "string", "enum": ["merge", "ask", "hold"]},
        "summary": {"type": "string"},
        "comment": {"type": "string"},
        "maintainer_note": {"type": "string"},
    },
    "required": ["decision", "summary", "comment", "maintainer_note"],
    "additionalProperties": False,
}

# How much of each file's diff to show, and of the whole
FILE_CHARS = 20_000
DIFF_CHARS = 300_000


class OutOfUsage(Exception):
    """Claude couldn't be reached, as when the plan's usage has run out."""


def shorten_diff(diff: str) -> str:
    """Cut long files short, such as witnesses."""
    parts = ("\n" + diff).split("\ndiff --git ")
    shown = []
    for part in parts[1:]:
        lines = [line if len(line) <= 2000 else line[:2000] + " [line cut short]" for line in part.splitlines()]
        text = "\n".join(lines)
        if len(text) > FILE_CHARS:
            text = text[:FILE_CHARS] + "\n[file cut short]"
        shown.append("diff --git " + text)
    result = "\n".join(shown)
    return result if len(result) <= DIFF_CHARS else result[:DIFF_CHARS] + "\n[the rest is left out]"


def ask_claude(folder: pathlib.Path) -> dict[str, Any]:
    settings = {
        "permissions": {
            "blockReadsOutsideWorkingDirectories": True,
            "deny": ["Read(//proc/**)", "Read(//home/**/.claude/**)", "Bash", "Write", "Edit"],
        }
    }
    allowed = ["Read", "Grep", "Glob", *(f"WebFetch(domain:{site})" for site in SITES)]
    command = [
        "claude", "-p", "Review the pull request in this directory.",
        "--append-system-prompt", PROMPT.read_text(),
        "--model", MODEL, "--max-turns", str(MAX_TURNS),
        "--tools", "Read,Grep,Glob,WebFetch", "--allowedTools", ",".join(allowed),
        "--permission-mode", "dontAsk", "--setting-sources", "user", "--settings", json.dumps(settings),
        "--strict-mcp-config", "--output-format", "json", "--json-schema", json.dumps(SCHEMA),
    ]
    try:
        result = subprocess.run(command, cwd=folder, capture_output=True, text=True, timeout=MINUTES * 60)
    except subprocess.TimeoutExpired:
        # It would probably run out of time again, so don't leave it unseen
        return {"decision": "hold", "summary": "The review took too long.", "comment": "",
                "maintainer_note": "The automatic review ran out of time, so this needs a look."}
    try:
        answer = json.loads(result.stdout)
    except json.JSONDecodeError:
        raise OutOfUsage(f"exit status {result.returncode}: {(result.stderr or result.stdout)[-500:]}")
    if answer.get("subtype") == "error_max_turns":
        return {"decision": "hold", "summary": "The review took too many steps.", "comment": "",
                "maintainer_note": "The automatic review ran out of steps, so this needs a look."}
    verdict = answer.get("structured_output")
    if answer.get("is_error") or not isinstance(verdict, dict):
        raise OutOfUsage(str(answer.get("result") or answer)[:500])
    print(f"  {answer.get('num_turns')} turns, {answer.get('usage', {}).get('output_tokens')} output tokens")
    return verdict


def review(item: dict[str, Any], sources: pathlib.Path) -> dict[str, Any]:
    head = item["checks"]["head"]
    git("fetch", "--quiet", "origin", f"pull/{item['number']}/head")
    with tempfile.TemporaryDirectory() as tmp:
        folder = pathlib.Path(tmp).resolve() / "repository"
        main = git("rev-parse", "HEAD").strip()
        if merge_commit(pathlib.Path.cwd(), folder, main, head):
            raise RuntimeError("it conflicts with main")
        inputs = folder / ".review"
        inputs.mkdir()
        (inputs / "pull_request.json").write_text(json.dumps(item["pull_request"], indent=1))
        (inputs / "checks.json").write_text(json.dumps(item["checks"], indent=1))
        (inputs / "changes.diff").write_text(shorten_diff(git("diff", "--no-renames", main, "HEAD", cwd=folder)))
        if (sources / str(item["number"])).is_dir():
            shutil.copytree(sources / str(item["number"]), inputs / "sources")
        try:
            verdict = ask_claude(folder)
        finally:
            git("worktree", "remove", "--force", str(folder), check=False)
    return {"head": head, **{key: str(verdict[key]) for key in SCHEMA["required"]}}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--todo", type=pathlib.Path, required=True)
    parser.add_argument("--sources", type=pathlib.Path, required=True, help="what sources.py downloaded")
    parser.add_argument("--output", type=pathlib.Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for item in json.loads(args.todo.read_text()):
        print(f"Reviewing {item['number']}", flush=True)
        try:
            verdict = review(item, args.sources)
        except OutOfUsage as e:
            # The rest are reviewed in a later run
            print(f"::warning::Claude is unavailable, perhaps out of usage: {e}")
            return
        except (RuntimeError, subprocess.SubprocessError, KeyError) as e:
            print(f"::warning::Couldn't review {item['number']}: {e}", file=sys.stderr)
            continue
        (args.output / f"{item['number']}.json").write_text(json.dumps(verdict, indent=1))
        print(f"  {verdict['decision']}: {verdict['summary']}", flush=True)


if __name__ == "__main__":
    main()
