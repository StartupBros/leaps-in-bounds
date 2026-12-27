"""What a pull request may change to be handled automatically.

The rules compare the main branch with the result of merging the pull request
into it, in two separate checkouts, and never run anything from the latter.
Each problem comes with what to do about it:

- ask: the contributor can fix it
- hold: a maintainer has to decide
- close: it's outside what the site covers
"""

import datetime
import pathlib
import re
from dataclasses import asdict, dataclass, field
from typing import Any

import yaml

from certificates import CertificateError
from certificates.loading import submitter
from process_data import constant_filter, get_constants

from .github import git

# More than this is unusual enough for a maintainer to look at
MAX_FILES = 400
MAX_BYTES = 10_000_000

README = "https://github.com/daniel-munro/leaps-in-bounds/blob/main"
CERTIFICATE_FILE = re.compile(r"certificates/([a-z0-9-]+)/[A-Za-z0-9][\w.+-]*\.(yml|txt|g6|s6|h4l|json|csv|py|xz|gz)")
PROOF_FILE = re.compile(r"formal/LeapsInBounds/Proofs/(?:\w+/)*(?:\w+\.lean|LICENSE[\w.-]*)")
LITERATURE_FILE = re.compile(r"literature/(?:bounds/[a-z0-9-]+\.csv|sources\.yml|coverage\.yml)")
NOTES_FILE = re.compile(r"notes/[a-z0-9-]+\.md")
FAMILY_FILES = re.compile(r"constants/")
MANIFEST = "certificates/verified.yml"

# In the order they'd be trusted to merge without a maintainer
KINDS = ["notes", "witness", "generator", "lean", "literature"]


@dataclass
class Problem:
    action: str
    text: str
    # Whether a maintainer's approval settles it. Otherwise they have to
    # handle the pull request themselves.
    waivable: bool = False


@dataclass
class Facts:
    """What the rules found out about a pull request."""
    kinds: list[str] = field(default_factory=list)
    problems: list[Problem] = field(default_factory=list)
    # The certificates it adds or changes, by ID
    certificates: dict[str, dict[str, Any]] = field(default_factory=dict)
    files: list[str] = field(default_factory=list)
    # Which of those are attested, so their evidence isn't checked here. A
    # maintainer has to accept them, after the review (see decide.py).
    attested: list[str] = field(default_factory=list)
    # Whether a maintainer has approved this version
    approved: bool = False

    def add(self, action: str, text: str, waivable: bool = False) -> None:
        if not (waivable and self.approved):
            self.problems.append(Problem(action, text, waivable))

    def to_json(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class Change:
    path: str
    status: str  # A, M, D or T
    mode: str


def changes(base: pathlib.Path, merged: pathlib.Path) -> list[Change]:
    """The files that merging would change. Both are checkouts of the same
    repository, so the trees can be compared from either."""
    before, after = (git("rev-parse", "HEAD", cwd=tree).strip() for tree in (base, merged))
    fields = git("diff", "--raw", "--no-renames", "--no-abbrev", "-z", before, after, cwd=merged).split("\0")
    result = []
    for info, path in zip(fields[::2], fields[1::2]):
        _, mode, _, _, status = info.lstrip(":").split()
        result.append(Change(path, status[0], mode))
    return result


def check_rules(
    base: pathlib.Path, merged: pathlib.Path, author: str, received: datetime.datetime | None = None,
    approved: bool = False,
) -> Facts:
    """Apply the rules to a pull request by `author`, first received at a
    time (to compare the certificates' dates with)."""
    facts = Facts(approved=approved)
    changed = changes(base, merged)
    facts.files = [c.path for c in changed]
    if not changed:
        facts.add("ask", "It doesn't change anything on `main`, so what it adds may be there already.")
        return facts
    check_paths(facts, changed, base, merged)
    # Don't go on to read files that aren't of the expected kinds
    if any(p.action == "hold" and not p.waivable for p in facts.problems):
        return facts
    try:
        check_certificates(facts, changed, base, merged, author, received)
    except (CertificateError, yaml.YAMLError, KeyError, TypeError, ValueError, AttributeError) as e:
        facts.add("ask", f"A certificate couldn't be read: {shorten(str(e))}")
    return facts


def same_account(a: str | None, b: str | None) -> bool:
    """Whether two GitHub usernames are the same, which ignores case."""
    return a is not None and b is not None and a.lower() == b.lower()


def shorten(text: str, limit: int = 1500) -> str:
    return text if len(text) <= limit else text[:limit] + " …"


# Lake's warnings that a file doesn't use the module system, one for each of
# its imports from Mathlib
MODULE_WARNING = re.compile(r"^warning: .*designed for use with the module system.*\n?", re.MULTILINE)
# The heading of a module that built with warnings, if no message is left under it
EMPTY_HEADING = re.compile(
    r"^⚠ \[\d+/\d+\] .*(?:\n(?=\S \[\d+/\d+\] |Some required targets |error: build failed)|\n?\Z)", re.MULTILINE
)


def shorten_output(text: str, start: int = 1000, end: int = 2000) -> str:
    """Cut a checker's output short, keeping its end too, where the error often
    is, and leaving out warnings that would crowd it out."""
    text = EMPTY_HEADING.sub("", MODULE_WARNING.sub("", text))
    return text if len(text) <= start + end else f"{text[:start]}\n[…]\n{text[-end:]}"


def check_paths(facts: Facts, changed: list[Change], base: pathlib.Path, merged: pathlib.Path) -> None:
    kinds = set()
    other, families, scripts = [], [], []
    for change in changed:
        path = change.path
        if change.status != "D" and change.mode not in ("100644", "100755"):
            facts.add("hold", f"`{path}` is a link or a submodule, not an ordinary file.")
        elif path == MANIFEST:
            facts.add("ask", f"Please leave `{MANIFEST}` as it is on `main`: only a verification run writes it.")
        elif path == "certificates/blocked.yml":
            kinds.add("notes")
        elif (match := CERTIFICATE_FILE.fullmatch(path)) and (base / "certificates" / match[1]).is_dir():
            kinds.add("generator" if path.endswith(".py") else "witness")
        elif PROOF_FILE.fullmatch(path):
            kinds.add("lean")
        elif LITERATURE_FILE.fullmatch(path) and (base / path).is_file():
            kinds.add("literature")
        elif NOTES_FILE.fullmatch(path):
            kinds.add("notes")
        elif FAMILY_FILES.match(path):
            families.append(path)
        elif path.startswith("scripts/research/"):
            scripts.append(path)
        else:
            other.append(path)
    if families:
        facts.add("hold", f"It changes which families or constants the site covers ({listing(families)}).")
    if other:
        facts.add("hold", f"It changes files other than bounds and notes ({listing(other)}).")
    if scripts:
        facts.add("ask", "Please leave out the search scripts (`scripts/research/`), which this repository doesn't "
                         "keep. You're welcome to link to a copy elsewhere in the notes.")
    size = sum((merged / c.path).stat().st_size for c in changed if c.status != "D" and (merged / c.path).is_file())
    if len(changed) > MAX_FILES or size > MAX_BYTES:
        facts.add("hold", f"It's unusually large ({len(changed)} files, {size / 1e6:.1f} MB).", waivable=True)
    facts.kinds = [k for k in KINDS if k in kinds]


def listing(paths: list[str], limit: int = 5) -> str:
    shown = ", ".join(f"`{p}`" for p in paths[:limit])
    return shown + (f" and {len(paths) - limit} more" if len(paths) > limit else "")


def load_from(tree: pathlib.Path, paths: list[str]) -> dict[str, dict[str, Any]]:
    """Load the given certificate files, keyed by ID, without a check of their
    structure (check_certificates.py does that)."""
    result = {}
    for path in paths:
        with open(tree / path) as file:
            cert = yaml.safe_load(file)
        if not isinstance(cert, dict):
            raise CertificateError(f"{path} isn't a certificate")
        cert["path"] = path
        result[pathlib.Path(path).stem] = cert
    return result


def check_certificates(
    facts: Facts, changed: list[Change], base: pathlib.Path, merged: pathlib.Path, author: str,
    received: datetime.datetime | None,
) -> None:
    def is_certificate(path: str) -> bool:
        return path.startswith("certificates/") and path.count("/") == 2 and path.endswith(".yml")

    # Certificates here already, and what they depend on, belong to someone
    touched = [c.path for c in changed if c.status != "A" and is_certificate(c.path)]
    not_theirs = [path for path, cert in zip(touched, load_from(base, touched).values())
                  if not same_account(submitter(cert["submitted_by"], path)[1], author)]
    not_theirs += [c.path for c in changed if c.status != "A" and not is_certificate(c.path)
                   and c.path.startswith(("certificates/", "formal/"))
                   and c.path not in (MANIFEST, "certificates/blocked.yml")]
    if not_theirs:
        facts.add("hold", f"It changes or removes evidence that's here already ({listing(not_theirs)}).", waivable=True)

    paths = [c.path for c in changed if c.status != "D" and is_certificate(c.path)]
    certificates = load_from(merged, paths)
    if not certificates:
        return
    if "witness" in facts.kinds and all(c["kind"] == "lean" for c in certificates.values()):
        facts.kinds.remove("witness")
    if any(isinstance(c.get("lean"), dict) for c in certificates.values()) and "lean" not in facts.kinds:
        facts.kinds = [k for k in KINDS if k in {*facts.kinds, "lean"}]

    with open(base / "constants/families.yml") as file:
        families = yaml.load(file, Loader=yaml.CSafeLoader)
    in_range = constant_filter(get_constants(families), families)
    outside = []
    today = datetime.datetime.now(datetime.timezone.utc).date()
    for cert_id, cert in certificates.items():
        constant = str(cert["constant"])
        try:
            if not in_range(constant):
                outside.append(constant)
        except ValueError:
            facts.add("ask", f"`{cert_id}` is for `{shorten(constant, 80)}`, which isn't a constant here.")
        credited = submitter(cert["submitted_by"], cert_id)[1]
        if not same_account(credited, author):
            facts.add("ask", f"`{cert_id}` has `submitted_by: {credited}`, but it should be the account that opened "
                             f"this pull request, `{author}`.")
        try:
            date = datetime.date.fromisoformat(str(cert["date"]))
        except ValueError:
            facts.add("ask", f"`{cert_id}` has the date `{shorten(str(cert['date']), 40)}`, which should be YYYY-MM-DD.")
        else:
            if date > today:
                facts.add("ask", f"`{cert_id}` is dated {date}, which is in the future in UTC.")
            # A day's leeway, for work submitted around midnight
            elif received and date < received.date() - datetime.timedelta(days=1):
                facts.add("ask", f"`{cert_id}` is dated {date}, but was submitted on {received.date()}. The date should "
                                 "be the day it was submitted, in UTC.")
        evidence = cert.get(cert["kind"])
        if isinstance(evidence, dict) and "/" in str(evidence.get("file", "")):
            facts.add("ask", f"The witness file of `{cert_id}` should be in the same directory as the certificate.")
        if "attestation" in cert:
            facts.attested.append(cert_id)
        facts.certificates[cert_id] = {
            "constant": constant, "bound": cert["bound"], "value": str(cert["value"]), "kind": cert["kind"],
            "path": cert["path"],
        }
    if outside:
        names = listing(sorted(set(outside)))
        everything = len(outside) == len(certificates) and not {"literature"} & set(facts.kinds)
        facts.add("close" if everything else "ask",
                  f"{names} {'is' if len(set(outside)) == 1 else 'are'} outside the range of constants the site covers "
                  "for this family, and we aren't extending ranges for now."
                  + ("" if everything else " Please leave out the certificates for them."))
