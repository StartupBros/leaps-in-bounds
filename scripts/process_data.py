"""Read source data and use templates to generate the data files.

1. Generate list of constants from families. Bounds, certificates and other
   records for constants outside their family's parameter_values are left
   out, as if never added, until the family is extended to include them.
2. Use sources to assign dates to updates.
3. Check each constant's updates from the literature for consistency.
4. Attach certificates, then merge them with the updates into each
   constant's history: the bounds discovered over time, each with the record
   of its discovery (a source or a certificate) and its best evidence
   (a verified or attested certificate, or the literature). The current
   bounds are the latest in the history. List the current bounds that aren't
   verified yet, all certificates with their role in the history, and the
   whole history.
6. Process images for constants.
7. Add statistics to each family.
8. List who added sources and families, to credit them.
"""

import functools
import itertools
import pathlib
import re
import string
import yaml
import csv
from collections import Counter
from typing import Any, Callable, Mapping, Sequence
from certificates import (
    FAMILIES,
    GITHUB_USERNAME,
    certificate_status,
    is_better,
    load_certificates,
    load_manifest,
)
from utils import Value, QuotedString, process_constant_images


def quoted_string_representer(dumper: yaml.Dumper, data: QuotedString) -> Any:
    return dumper.represent_scalar('tag:yaml.org,2002:str', str(data), style="'")

# Register the representer
yaml.add_representer(QuotedString, quoted_string_representer, Dumper=yaml.CDumper)


def load_updates(
    updates_dir: str | pathlib.Path,
    sources: Mapping[str, Mapping[str, Any]],
) -> list[dict[str, Any]]:
    """Load updates from a directory of CSV files.

    Args:
        updates_dir: Directory containing CSV files with updates.
        sources: Dictionary of sources.

    Returns:
        List of updates sorted chronologically.
    """
    updates = []
    
    # Get all .csv files in updates directory
    updates_dir = pathlib.Path(updates_dir)
    csv_files = sorted(updates_dir.glob("*.csv"))
    
    for csv_file in csv_files:
        with open(csv_file, "r", newline='') as file:
            reader = csv.DictReader(file)
            for row in reader:
                update = {
                    k: v if v != '' else None 
                    for k, v in row.items()
                }
                
                # Validate and convert bounds to type and value
                has_lower = update.get('lower_bound') is not None
                has_upper = update.get('upper_bound') is not None
                
                if has_lower == has_upper:
                    raise ValueError(f"Update must have exactly one bound set: {update}")
                
                if has_lower:
                    update['type'] = 'lower_bound'
                    update['value'] = Value(update['lower_bound'])
                else:
                    update['type'] = 'upper_bound'
                    update['value'] = Value(update['upper_bound'])
                
                del update['lower_bound']
                del update['upper_bound']
                
                if update.get('source'):
                    source = sources[update["source"]]
                    update["date"] = source.get("date")
                else:
                    update["date"] = None
                    
                field_order = [
                    "constant",
                    "type",
                    "value",
                    "date",
                    "source",
                    "via"
                ]
                update = {k: update.get(k) for k in field_order}
                updates.append(update)
                
    # List non-dated updates first, as it seems more likely for more recent updates to have known dates
    # (Multiple updates for the same bound ought to always be dated though.)
    updates.sort(key=lambda x: (x["date"] is not None, x["date"]))
    return updates


def short_name(name_template: str, params: Mapping[str, Any]) -> str:
    """A constant's name without its family's, for lists grouped by family:
    the notation that ends its name, such as $R(5,5)$, or else its
    parameters, such as $n = 10$."""
    if match := re.search(r"\$[^$]*\$$", name_template):
        return match.group().format(**params)
    return "$" + ", ".join(f"{p} = {v}" for p, v in params.items()) + "$"


def order_families(
    families: Mapping[str, dict[str, Any]],
    categories: Sequence[Mapping[str, Any]],
) -> dict[str, dict[str, Any]]:
    """Put families in the order of categories.yml, which every list of
    families and constants on the site and in the data follows, and give each
    its category."""
    ordered = {}
    for category in categories:
        for family_id in category["families"]:
            if family_id not in families or family_id in ordered:
                raise ValueError(f"Family {family_id} in categories.yml is unknown or listed twice")
            ordered[family_id] = families[family_id] | {"category": f"{category['msc']} {category['name']}"}
    if missing := [f for f in families if f not in ordered]:
        raise ValueError(f"Families without a category in categories.yml: {', '.join(missing)}")
    return ordered


def get_constants(families: Mapping[str, Mapping[str, Any]]) -> dict[str, dict[str, Any]]:
    """Generate constants from families.

    Args:
        families: Dictionary of families.

    Returns:
        Dictionary of constants.
    """
    constants = {}
    for family_id, family in families.items():
        # Handle single-constant families (empty parameters list)
        if not family.get("parameters"):
            constant = {
                "name": family["name"],
                "description": family["description"],
                "family": family_id,
            }
            constants[family_id] = constant
            continue

        param_values = []
        for values in family["parameter_values"]:
            # Some items in values list are numbers, others are length-2 lists
            # giving inclusive ranges. Iterate through all combinations.
            if any(isinstance(v, list) for v in values):
                value_ranges = []
                for v in values:
                    if isinstance(v, list):
                        value_ranges.append(range(v[0], v[1] + 1))
                    else:
                        value_ranges.append([v])
                for values in itertools.product(*value_ranges):
                    param_values.append(values)
            else:
                param_values.append(values)
        for values in param_values:
            params = {p: v for p, v in zip(family["parameters"], values)}
            constant = {}
            id = family["id_template"].format(**params)
            constant["name"] = family["name_template"].format(**params)
            constant["short_name"] = short_name(family["name_template"], params)
            constant["description"] = family["description_template"].format(**params)
            constant["family"] = family_id
            constants[id] = constant
    return constants


@functools.cache
def id_pattern(id_template: str) -> re.Pattern[str]:
    """A regular expression for the IDs an id_template can produce, with any
    integers for its parameters."""
    pattern = ""
    for literal, field, _, _ in string.Formatter().parse(id_template):
        pattern += re.escape(literal)
        if field is not None:
            pattern += r"-?\d+"
    return re.compile(pattern)


def constant_filter(
    constants: Mapping[str, Any],
    families: Mapping[str, Mapping[str, Any]],
) -> Callable[[str], bool]:
    """A function that says whether a constant ID in the data is one of the
    constants. An ID that fits a family's id_template but is outside its
    parameter_values is out of range: its records are kept in their files but
    left out of the site, so a family can be narrowed without deleting data.
    Any other ID, such as a typo, raises ValueError."""
    templates = [f["id_template"] for f in families.values() if f.get("id_template")]

    def in_range(constant_id: str) -> bool:
        if constant_id in constants:
            return True
        if any(id_pattern(t).fullmatch(constant_id) for t in templates):
            return False
        raise ValueError(f"Unknown constant {constant_id}")

    return in_range


def assign_updates_and_values(
    constants: dict[str, dict[str, Any]],
    updates: list[dict[str, Any]],
) -> None:
    """Assign updates and values to constants.

    Args:
        constants: Dictionary of constants.
        updates: List of updates in chronological order to process.
    """
    for constant in constants.values():
        constant["exact_value"] = None
        constant["lower_bound"] = None
        constant["upper_bound"] = None
        constant["updates"] = []
        constant["update_records"] = []
        
    for update in updates:
        constant = constants[update["constant"]]
        if constant["exact_value"] is not None:
            print(f"Invalid update for constant with exact value: {update}")
            raise AssertionError("Constant already has an exact value")
            
        update_copy = update.copy()
        del update_copy["constant"]
        update_copy["value"] = update_copy["value"].to_dict()
        constant["updates"].append(update_copy)
        constant["update_records"].append(update)
        
        bound_type = update["type"]
        bound_value = update["value"]
        
        # Create or update the bound and check if it's an improvement
        # Allow equal decimal approximations in case improvement is beyond the precision limit
        # (or an update like <=0.5 -> <0.5)
        if bound_type == "lower_bound":
            if constant["lower_bound"] is not None:
                if bound_value.less_than(constant["lower_bound"]):
                    raise AssertionError(f"Lower bound is not an improvement")
            constant["lower_bound"] = bound_value
        else:  # upper_bound
            if constant["upper_bound"] is not None:
                if constant["upper_bound"].less_than(bound_value):
                    raise AssertionError(f"Upper bound is not an improvement")
            constant["upper_bound"] = bound_value
        
        # Check if bounds are now equal, indicating an exact value
        if (constant["lower_bound"] and constant["upper_bound"] and 
            constant["lower_bound"].key == constant["upper_bound"].key):
            constant["exact_value"] = constant["lower_bound"]
            
        # Check if bounds are inconsistent
        if (constant["lower_bound"] and constant["upper_bound"] and 
            constant["upper_bound"].less_than(constant["lower_bound"])):
            raise AssertionError(f"Lower bound exceeds upper bound")


def attach_certificates(
    constants: dict[str, dict[str, Any]],
    certificates: Mapping[str, Mapping[str, Any]],
    manifest: Mapping[str, Mapping[str, Any]],
) -> None:
    """Attach certificates to constants, with their status.

    A certificate is verified if the manifest records that a trusted verifier
    checked its evidence, and attested if it cites someone else's published
    checker instead (see scripts/check_certificates.py, which runs in CI).
    Certificates that are neither, awaiting verification, are left out.

    Each constant's are in the order they were submitted, which decides which
    were an improvement when several were submitted on the same day.

    Args:
        constants: Dictionary of constants.
        certificates: Dictionary of certificates.
        manifest: Manifest of verified certificates.
    """
    for constant in constants.values():
        constant["certifiable"] = constant["family"] in FAMILIES
        constant["certificates"] = []

    left_out = 0
    for cert in sorted(certificates.values(), key=lambda c: (c["submitted"], c["id"])):
        if cert["constant"] not in constants:
            raise ValueError(f"Certificate {cert['id']} is for unknown constant {cert['constant']}")
        status = certificate_status(cert, manifest)
        if status not in ("verified", "attested"):
            left_out += 1
            continue
        fields = ["id", "bound", "value", "kind", "submitted_by", "submitted_by_github", "date", "submitted", "source", "notes", "path", "attestation"]
        summary = {k: cert[k] for k in fields if k in cert}
        summary["status"] = status
        summary["approx"] = cert["approx"]
        if cert["kind"] == "lean":
            summary["theorem"] = cert["lean"]["theorem"]
            if "url" in cert["lean"]:
                summary["lean_url"] = cert["lean"]["url"]
        constants[cert["constant"]]["certificates"].append(summary)

    if left_out:
        print(f"Leaving out {left_out} certificates awaiting verification")


# How strong each kind of evidence is: checked here, checked elsewhere with a
# published checker, or a source's word for it.
EVIDENCE_RANK = {"verified": 3, "attested": 2, "literature": 1}


def cert_approx(cert: Mapping[str, Any]) -> int | float:
    """A certificate's value, rounded like literature values: integers
    exactly, other values to 7 significant digits. Integer values are taken
    from the certificate, not its float approx, which can't hold an integer as
    large as (mn)! exactly."""
    value = cert["value"]
    if isinstance(value, int) and not isinstance(value, bool):
        return value
    approx = cert["approx"]
    if float(approx).is_integer():
        return int(approx)
    return float(f"{approx:.7g}")


def at_least_as_strong(side: str, a: float | None, b: float | None) -> bool:
    """Whether bound value a is at least as strong as b (False if either is unknown)."""
    if a is None or b is None:
        return False
    return a >= b if side == "lower" else a <= b


def comparison_value(value: Value, other: int | float) -> int | float | None:
    """A value for comparison with one number only, never for display.

    The parser leaves deep powers unevaluated. For a tower of integers
    >= 2 we can stop at an integer strictly greater than the other value:
    no remaining power can bring the result below that cap. Keep treating
    unfamiliar expressions as incomparable.
    """
    if value.decimal_approx is not None:
        return value.decimal_approx
    expr = value.key
    if re.search(r"[0-9]{100,}", expr):
        return None  # Only parse small literal bases and heights.
    tetration = re.fullmatch(r"([0-9]+)\\uparrow\\uparrow\s+([0-9]+)", expr)
    if tetration:
        base, height = map(int, tetration.groups())
        if base < 2 or height < 1:
            return None
        bases = (base for _ in range(height))
    else:
        parts = expr.split("^{")
        closing = "}" * (len(parts) - 1)
        if not closing or not parts[-1].endswith(closing):
            return None
        parts[-1] = parts[-1][:-len(closing)]
        if not all(re.fullmatch(r"[0-9]+", p) and int(p) >= 2 for p in parts):
            return None
        bases = map(int, reversed(parts))

    cap = max(2, int(other) + 1)
    result = 1
    for base in bases:
        if (base.bit_length() - 1) * result >= cap.bit_length():
            return cap
        result = base ** result
        if result >= cap:
            return cap
    return result


def supports(side: str, cert: Mapping[str, Any], value: Value) -> bool:
    approx = cert_approx(cert)
    return at_least_as_strong(side, approx, comparison_value(value, approx))


def bound_events(
    side: str,
    updates: list[Mapping[str, Any]],
    certificates: list[Mapping[str, Any]],
) -> list[dict[str, Any]]:
    """Merge one side's literature updates and certificates into the bounds
    discovered over time, each with its discovery and best evidence.

    A record (an update citing a source, or a certificate) is a discovery when
    it improves on every earlier record. Ties in date go to the certificate,
    since a certificate checked here is the more direct record, and undated
    updates come first. Certificates with the same date stay in the order
    given, by the time they were submitted. A literature update that doesn't improve on an
    earlier certificate isn't a discovery, but is listed in the also_in of
    the bound it states, such as a paper written up after its certificate.
    Updates that only match an earlier literature bound to the precision of
    the decimal approximation still count, as before, since the literature
    was checked on its own.

    The best evidence for a bound comes from the strongest record at that
    value or a stronger one, since evidence for a stronger bound proves the
    weaker one too: a verified certificate, then an attested one, then the
    literature. Among certificates of the same status, the strongest bound
    wins, then the earliest, so that one certificate per status is the
    evidence for every bound it proves, rather than older bounds each
    keeping a weaker certificate of their own.
    """
    records = [("source", u, u["value"].decimal_approx, u["date"]) for u in updates]
    records += [("certificate", c, cert_approx(c), c["date"]) for c in certificates]
    records.sort(key=lambda r: (r[3] is not None, r[3] or "", r[0] == "source"))

    events = []
    best_approx, best_kind = None, None
    for kind, record, approx, date in records:
        candidate, previous = approx, best_approx
        if events and kind != best_kind:
            if kind == "certificate" and previous is None:
                previous = comparison_value(events[-1]["value"], approx)
            elif kind == "source" and candidate is None:
                candidate = comparison_value(record["value"], best_approx)
        if events and previous is not None and candidate is not None:
            if kind == "source" and best_kind == "source":
                improves = at_least_as_strong(side, candidate, previous)
            else:
                improves = is_better(side, candidate, previous)
        else:
            # Incomparable values: trust the literature's order
            improves = kind == "source" or not events
        if not improves:
            if kind == "source":
                same = [e for e in events if e["value"].key == record["value"].key
                        or e["value"].decimal_approx is not None
                        and comparison_value(record["value"], e["value"].decimal_approx) == e["value"].decimal_approx]
                if same:
                    same[-1]["also_in"].append({"source": record["source"], "via": record["via"], "date": date})
            continue
        if kind == "source":
            value = record["value"]
            discovery = {
                "kind": "source",
                "id": record["source"],
                "via": record["via"],
                "date": date,
            }
        else:
            value = Value(str(record["value"]))
            discovery = {
                "kind": "certificate",
                "id": record["id"],
                "via": None,
                "date": date,
                "submitted_by": record["submitted_by"],
                "submitted_by_github": record["submitted_by_github"],
            }
        events.append({"type": f"{side}_bound", "value": value, "date": date, "discovery": discovery,
                       "also_in": []})
        best_approx, best_kind = approx, kind

    for event in events:
        candidates = [c for c in certificates if supports(side, c, event["value"])]
        candidates.sort(key=lambda c: (
            -EVIDENCE_RANK[c["status"]],
            -cert_approx(c) if side == "lower" else cert_approx(c),
            -c["approx"] if side == "lower" else c["approx"],  # To full precision
            c["submitted"],
            c["id"],
        ))
        if candidates:
            cert = candidates[0]
            evidence = {
                "tier": cert["status"],
                "kind": cert["kind"],
                "certificate": cert["id"],
                "source": None,
                "value": Value(str(cert["value"])) if str(cert["value"]) != event["value"].key else None,
                "date": cert["date"],
            }
        else:
            discovery = event["discovery"]
            evidence = {
                "tier": "literature",
                "kind": None,
                "certificate": None,
                "source": discovery["id"] or discovery["via"],
                "value": None,
                "date": discovery["date"],
            }
        event["evidence"] = evidence
    return events


def build_histories(constants: dict[str, dict[str, Any]]) -> None:
    """Give each constant its history of bounds, merging the literature and
    certificates, and set its current bounds, their evidence, and its exact
    value from it.

    Call after assign_updates_and_values and attach_certificates. Sets, for
    each side, {side}_bound (the latest bound), {side}_bound_evidence (its
    best evidence) and verified_{side}_bound with verified_{side}_certificate
    (the strongest verified certificate, which may be weaker).
    """
    for constant in constants.values():
        history = []
        for side in ["lower", "upper"]:
            updates = [u for u in constant["update_records"] if u["type"] == f"{side}_bound"]
            certs = [c for c in constant["certificates"] if c["bound"] == side]
            events = bound_events(side, updates, certs)
            history += events
            last = events[-1] if events else None
            constant[f"{side}_bound"] = last["value"] if last else None
            constant[f"{side}_bound_evidence"] = last["evidence"]["tier"] if last else None
            cert = None
            for c in certs:  # In the order submitted, so ties go to the earliest
                if c["status"] == "verified" and (cert is None or is_better(side, cert_approx(c), cert_approx(cert))):
                    cert = c
            constant[f"verified_{side}_bound"] = Value(str(cert["value"])) if cert else None
            constant[f"verified_{side}_certificate"] = cert["id"] if cert else None
        history.sort(key=lambda e: (e["date"] is not None, e["date"] or ""))
        constant["history"] = history
        lower, upper = constant["lower_bound"], constant["upper_bound"]
        constant["exact_value"] = lower if lower is not None and upper is not None and (
            lower.key == upper.key
            or lower.decimal_approx is not None and lower.decimal_approx == upper.decimal_approx
        ) else None
        del constant["update_records"]


def find_unverified_bounds(constants: Mapping[str, Mapping[str, Any]]) -> list[dict[str, Any]]:
    """List the current bounds whose best evidence isn't verified yet, for
    constants in families that accept certificates.

    Each entry gives the bound, its discovery and best evidence, the
    strongest verified bound if any, and whether a witness can certify it or
    it needs a Lean proof. Call after build_histories, before the values are
    written out.
    """
    unverified = []
    for constant_id, constant in constants.items():
        if not constant["certifiable"]:
            continue
        family = FAMILIES[constant["family"]]
        for side in ["lower", "upper"]:
            events = [e for e in constant["history"] if e["type"] == f"{side}_bound"]
            if not events or events[-1]["evidence"]["tier"] == "verified":
                continue
            event = events[-1]
            if event["value"].decimal_approx is None:
                continue
            verified = constant[f"verified_{side}_bound"]
            unverified.append({
                "constant": constant_id,
                "family": constant["family"],
                "bound": side,
                "value": event["value"].to_dict(),
                "date": event["date"],
                "discovery_kind": event["discovery"]["kind"],
                "discovery": event["discovery"]["id"],
                "via": event["discovery"]["via"],
                "evidence": event["evidence"]["tier"],
                "evidence_certificate": event["evidence"]["certificate"],
                "verified": verified.to_dict() if verified is not None else None,
                "verified_certificate": constant[f"verified_{side}_certificate"],
                "certify_with": "witness" if family.witness_bound == side else "lean",
            })
    return unverified


def check_gaps(families: Mapping[str, Any]) -> None:
    """Check literature/gaps.yml: known families, each with a list of texts."""
    path = pathlib.Path("literature/gaps.yml")
    data = yaml.load(path.read_text(), Loader=yaml.CSafeLoader) or {}
    if not isinstance(data, dict):
        raise ValueError(f"{path}: must map family IDs to lists of gaps")
    for family, gaps in data.items():
        if family not in families:
            raise ValueError(f"{path}: unknown family {family}")
        if not isinstance(gaps, list) or not gaps or not all(isinstance(g, str) and g.strip() for g in gaps):
            raise ValueError(f"{path}: {family}: must be a list of texts (put quotes around each one)")


def find_open_targets(constants: Mapping[str, Mapping[str, Any]]) -> list[dict[str, Any]]:
    """List the constants whose value isn't known exactly, in families that
    accept certificates: the places where a new bound can be submitted.

    Each entry gives the current bounds and their best evidence, the gap
    between them, what kind of certificate could improve each side, and
    where to find the family's formal statement and search notes. Call after
    build_histories, before the values are written out.
    """
    targets = []
    for constant_id, constant in constants.items():
        if not constant["certifiable"] or constant["exact_value"] is not None:
            continue
        family = FAMILIES[constant["family"]]
        lower, upper = constant["lower_bound"], constant["upper_bound"]
        gap = relative_gap = None
        if lower is not None and upper is not None \
                and lower.decimal_approx is not None and upper.decimal_approx is not None:
            gap = upper.decimal_approx - lower.decimal_approx
            if lower.decimal_approx > 0:
                relative_gap = round(gap / lower.decimal_approx, 6)
        dates = [e["date"] for e in constant["history"] if e["date"] is not None]
        notes = pathlib.Path("notes") / f"{constant['family']}.md"
        targets.append({
            "constant": constant_id,
            "family": constant["family"],
            "name": constant["name"],
            "lower_bound": lower.to_dict() if lower is not None else None,
            "lower_evidence": constant["lower_bound_evidence"],
            "upper_bound": upper.to_dict() if upper is not None else None,
            "upper_evidence": constant["upper_bound_evidence"],
            "gap": gap,
            "relative_gap": relative_gap,
            "last_improvement": max(dates) if dates else None,
            "improve_lower_with": "witness" if family.witness_bound == "lower" else "lean",
            "improve_upper_with": "witness" if family.witness_bound == "upper" else "lean",
            "statement": "formal/" + family.lean_module.replace(".", "/") + ".lean",
            "notes": str(notes) if notes.exists() else None,
            "page": f"/constants/{constant_id}/",
        })
    return targets


def list_certificates(constants: Mapping[str, Mapping[str, Any]]) -> list[dict[str, Any]]:
    """List all certificates, newest first, with the role each plays in its
    constant's history: "discovery" when it established a new bound,
    "evidence" when it's the best evidence for a bound discovered earlier,
    "superseded" when other certificates are better evidence for every bound
    it proves, or "weaker" when it's weaker than every recorded bound.
    "current" says whether it's the best evidence for the current bound.
    Call after build_histories, before the values are written out.
    """
    rows = []
    for constant_id, constant in constants.items():
        for cert in constant["certificates"]:
            side = cert["bound"]
            events = [e for e in constant["history"] if e["type"] == f"{side}_bound"]
            discovered = next((e for e in events if e["discovery"]["kind"] == "certificate"
                               and e["discovery"]["id"] == cert["id"]), None)
            supported = [e for e in events if e["evidence"]["certificate"] == cert["id"]]
            if discovered is not None:
                role, event = "discovery", discovered
            elif supported:
                role, event = "evidence", supported[-1]
            elif any(supports(side, cert, e["value"]) for e in events):
                role, event = "superseded", None
            else:
                role, event = "weaker", None
            cert["role"] = role
            current = bool(events) and events[-1]["evidence"]["certificate"] == cert["id"]
            rows.append({
                "id": cert["id"],
                "constant": constant_id,
                "family": constant["family"],
                "bound": side,
                "value": Value(str(cert["value"])).to_dict(),
                "kind": cert["kind"],
                "submitted_by": cert["submitted_by"],
                "submitted_by_github": cert["submitted_by_github"],
                "date": cert["date"],
                "submitted": cert["submitted"],
                "status": cert["status"],
                "role": role,
                "current": current,
                "event_date": event["date"] if event else None,
                "event_discovery": event["discovery"]["id"] if event else None,
                "attested_by": cert["attestation"]["by"] if "attestation" in cert else None,
                "checker": cert["attestation"]["checker"] if "attestation" in cert else None,
                "source": cert.get("source"),
                "path": cert["path"],
            })
    # Those with the same date stay in the order of the constants
    rows.sort(key=lambda row: row["date"], reverse=True)
    return rows


def list_history(constants: Mapping[str, Mapping[str, Any]]) -> list[dict[str, Any]]:
    """Flatten every constant's history into one list of bounds in
    chronological order, for download and the visualizations. Call after
    build_histories, before the values are written out."""
    rows = []
    for constant_id, constant in constants.items():
        for event in constant["history"]:
            discovery, evidence = event["discovery"], event["evidence"]
            rows.append({
                "constant": constant_id,
                "type": event["type"],
                "value": event["value"].to_dict(),
                "date": event["date"],
                "discovery_kind": discovery["kind"],
                "discovery": discovery["id"],
                "via": discovery["via"],
                "evidence": evidence["tier"],
                "evidence_kind": evidence["kind"],
                "evidence_certificate": evidence["certificate"],
                "evidence_source": evidence["source"],
                "also_in": [record["source"] for record in event["also_in"]],
            })
    rows.sort(key=lambda row: (row["date"] is not None, row["date"] or ""))
    return rows


def evidence_level(event: Mapping[str, Any]) -> str:
    """How a bound is supported, from strongest to weakest: "verified" or
    "attested" (a certificate), "source" (the literature, citing where the
    bound first appeared), "via" (the literature, citing only a survey or
    database that collects it), or "unsourced"."""
    tier = event["evidence"]["tier"]
    if tier != "literature":
        return tier
    discovery = event["discovery"]
    if discovery["id"]:
        return "source"
    return "via" if discovery["via"] else "unsourced"


def certificate_format(family_id: str, readme: str) -> str | None:
    """The link, within the repository, to a family's section of
    certificates/README.md, whose heading gives its ID, or None if it has none."""
    for heading in re.findall(r"^### (.+)$", readme, re.MULTILINE):
        if re.search(rf"`{re.escape(family_id)}[-`]", heading):
            # As GitHub makes headings' anchors
            anchor = re.sub(r"[^\w\- ]", "", heading.lower()).replace(" ", "-")
            return f"certificates/README.md#{anchor}"
    return None


def calculate_family_stats(
    family_id: str,
    constants: Mapping[str, Mapping[str, Any]],
) -> dict[str, Any]:
    """Calculate statistics for a family: how many of its constants have
    exact values, how its current bounds are supported (see evidence_level),
    and the date of the latest improvement to any of its bounds.

    Args:
        family_id: ID of the family.
        constants: Dictionary of all constants, after build_histories.

    Returns:
        Dictionary containing family statistics.
    """
    stats = {
        "total_constants": 0,
        "exact_values": 0,
        "bounded": 0,
        "half_bounded": 0,
        "unbounded": 0,
        "current_bounds": 0,
        "verified_bounds": 0,
        "attested_bounds": 0,
        "source_bounds": 0,
        "via_bounds": 0,
        "unsourced_bounds": 0,
        "last_improvement": None,
    }

    family_constants = [const for const in constants.values() if const["family"] == family_id]
    stats["total_constants"] = len(family_constants)

    for const in family_constants:
        if const["exact_value"] is not None:
            stats["exact_values"] += 1
        elif const["lower_bound"] is not None and const["upper_bound"] is not None:
            stats["bounded"] += 1
        elif const["lower_bound"] is not None or const["upper_bound"] is not None:
            stats["half_bounded"] += 1
        else:
            stats["unbounded"] += 1

        # Count current bounds by how they're supported
        for side in ["lower", "upper"]:
            events = [e for e in const["history"] if e["type"] == f"{side}_bound"]
            if events:
                stats["current_bounds"] += 1
                stats[f"{evidence_level(events[-1])}_bounds"] += 1

        # Dates can be YYYY, YYYY-MM or YYYY-MM-DD, which sort as strings
        for event in const["history"]:
            if event["date"] is not None:
                date = str(event["date"])
                if stats["last_improvement"] is None or date > stats["last_improvement"]:
                    stats["last_improvement"] = date

    return stats


def in_literature(constant: Mapping[str, Any]) -> bool:
    """Whether the literature gives any bound for a constant, on either side,
    other than a trivial one. Discoveries for constants it doesn't are left
    out of the contributions page's summaries, since a constant no one has
    published on is easy to be first at."""
    return any(u["source"] != "trivial" for u in constant["updates"])


def group_discoveries(rows: list[dict[str, Any]], shown: int = 3) -> list[dict[str, Any]]:
    """Group discoveries with the same date, family and contributor (for
    certificates) or source, so that many added together take one row of the
    contributions page. The groups are in the order of their first rows. Each
    gives its size, the number with each kind of best evidence, and the first
    `shown` of its rows, with current bounds first, and among those,
    improvements before the first bounds recorded for a constant.
    """
    groups: dict[tuple, list[dict[str, Any]]] = {}
    for row in rows:
        if row["discovery_kind"] == "certificate":
            record = row["submitted_by_github"] or row["submitted_by"]
        else:
            record = row["discovery"] or row["via"]
        groups.setdefault((row["date"], row["family"], row["discovery_kind"], record), []).append(row)
    result = []
    for group in groups.values():
        # The kind is only shown for verified evidence (see evidence_badge.html)
        evidence = Counter((row["evidence"]["tier"], row["evidence"]["kind"] if row["evidence"]["tier"] == "verified" else None)
                           for row in group)
        first = group[0]
        result.append({
            **{key: first[key] for key in ["date", "family", "discovery_kind", "discovery",
                                           "submitted_by", "submitted_by_github"]},
            "size": len(group),
            "evidence": [{"tier": tier, "kind": kind, "count": n} for (tier, kind), n in evidence.most_common()],
            "rows": sorted(group, key=lambda row: (not row["current"], row["previous"] is None))[:shown],
        })
    return result


def list_discoveries(constants: Mapping[str, Mapping[str, Any]], latest: int = 50) -> dict[str, Any]:
    """List discoveries for the contributions page: the `latest` groups of
    dated ones (see group_discoveries), newest first, and all those made by
    certificates, under "certificate".
    Each gives the bound it improved on, if any. Discoveries for constants
    with no bound in the literature (see in_literature) are left out of both
    and counted under "certificate_unstudied". Discoveries by certificates
    that have since been improved on are left out of "certificate", which
    lists only current bounds, in the order of the constants within each
    family, and counted under "certificate_improved". Call after
    build_histories, before the values are written out.
    """
    rows = []
    unstudied = 0
    for constant_id, constant in constants.items():
        if not in_literature(constant):
            unstudied += sum(e["discovery"]["kind"] == "certificate" for e in constant["history"])
            continue
        for side in ["lower", "upper"]:
            events = [e for e in constant["history"] if e["type"] == f"{side}_bound"]
            for i, event in enumerate(events):
                discovery = event["discovery"]
                previous = events[i - 1]["value"] if i > 0 else None
                cert = next((c for c in constant["certificates"] if c["id"] == discovery["id"]), None) \
                    if discovery["kind"] == "certificate" else None
                rows.append({
                    "constant": constant_id,
                    "family": constant["family"],
                    "bound": side,
                    "value": event["value"].to_dict(),
                    "previous": previous.to_dict() if previous is not None else None,
                    "date": event["date"],
                    "discovery_kind": discovery["kind"],
                    "discovery": discovery["id"],
                    "via": discovery["via"],
                    "submitted_by": discovery.get("submitted_by"),
                    "submitted_by_github": discovery.get("submitted_by_github"),
                    "certificate_status": cert["status"] if cert else None,
                    "certificate_path": cert["path"] if cert else None,
                    "evidence": {"tier": event["evidence"]["tier"], "kind": event["evidence"]["kind"]},
                    "current": i == len(events) - 1,
                })
    # Those with the same date stay in the order of the constants
    rows.sort(key=lambda row: row["date"] or "", reverse=True)
    certificate = [row for row in rows if row["discovery_kind"] == "certificate"]
    improved = [row for row in certificate if not row["current"]]
    order = {constant_id: i for i, constant_id in enumerate(constants)}
    current = sorted((row for row in certificate if row["current"]),
                     key=lambda row: (order[row["constant"]], row["bound"]))
    return {
        "latest": group_discoveries([row for row in rows if row["date"] is not None])[:latest],
        "certificate": current,
        "certificate_improved": len(improved),
        "certificate_unstudied": unstudied,
    }


def list_contributors(
    constants: Mapping[str, Mapping[str, Any]],
    families: Mapping[str, Mapping[str, Any]],
    sources: Mapping[str, Mapping[str, Any]],
    updates: list[Mapping[str, Any]],
    certificates: list[Mapping[str, Any]],
) -> list[dict[str, Any]]:
    """List the contributors credited with sources (by `added_by`) or
    certificates (by `submitted_by`), each by GitHub username, or by name for
    a certificate received another way: the sources each added, the bounds
    from the literature citing them, and the certificates that were the
    discovery of a new bound or verified a bound discovered earlier. Each
    counts whether or not it has since been improved on or superseded, since
    it was an improvement when it was submitted. New bounds for constants
    with no bound in the literature (see in_literature) aren't counted.
    Families are credited too but not counted here. Most new bounds first.

    Each also has a slug, for the URL of its page, and the items counted, for
    that page: certificate IDs, source IDs and indices into `updates`, with
    the families added and the new bounds for constants with no bound in the
    literature, which aren't counted.
    """
    contributors: dict[str, dict[str, Any]] = {}

    def credit(name: str, github: str | None) -> dict[str, Any]:
        """A contributor's counts, by GitHub username, or by the name and
        affiliation credited for a certificate received another way, with no
        GitHub account. A contributor with a username is shown by the name a
        certificate of theirs gives, if any, and otherwise by the username."""
        entry = contributors.setdefault(github or name, {
            "contributor": name, "github": github, "slug": contributor_slug(name, github),
            "sources": 0, "bounds_sourced": 0, "bounds_verified": 0, "new_bounds": 0,
            "items": {"new_bounds": [], "unstudied": [], "bounds_verified": [],
                      "bounds_sourced": [], "sources": [], "families": []},
        })
        if name != github:
            entry["contributor"] = name
        return entry

    def check(kind: str, item_id: str, username: Any) -> None:
        if not isinstance(username, str) or not GITHUB_USERNAME.fullmatch(username):
            raise ValueError(f"{kind} {item_id}: added_by must be a GitHub username")

    for family_id, family in families.items():
        if family.get("added_by") is not None:
            check("Family", family_id, family["added_by"])
    for source_id, source in sources.items():
        if source.get("added_by") is not None:
            check("Source", source_id, source["added_by"])
            entry = credit(source["added_by"], source["added_by"])
            entry["sources"] += 1
            entry["items"]["sources"].append(source_id)
    for index, update in enumerate(updates):
        source = sources.get(update["source"]) if update["source"] else None
        if source is not None and source.get("added_by") is not None:
            entry = credit(source["added_by"], source["added_by"])
            entry["bounds_sourced"] += 1
            entry["items"]["bounds_sourced"].append(index)
    for cert in certificates:
        entry = credit(cert["submitted_by"], cert["submitted_by_github"])
        if cert["role"] != "discovery":
            entry["bounds_verified"] += 1
            entry["items"]["bounds_verified"].append(cert["id"])
        elif in_literature(constants[cert["constant"]]):
            entry["new_bounds"] += 1
            entry["items"]["new_bounds"].append(cert["id"])
        else:
            entry["items"]["unstudied"].append(cert["id"])
    for family_id, family in families.items():
        github = family.get("added_by")
        if github is not None and github in contributors:
            contributors[github]["items"]["families"].append(family_id)
    return sorted(
        contributors.values(),
        key=lambda c: (-c["new_bounds"], -(c["bounds_sourced"] + c["bounds_verified"]),
                       -c["sources"], c["contributor"].lower()),
    )


def contributor_slug(name: str, github: str | None) -> str:
    """The slug in the URL of a contributor's page: their GitHub username, or
    for one without, the name they're credited by, as Jekyll's slugify filter
    gives it (which _includes/contributor_link.html uses): lowercase, with
    each run of characters other than letters and digits a hyphen."""
    return re.sub(r"[\W_]+", "-", github or name).strip("-").lower()


def write_constants(constants: dict[str, dict[str, Any]], filename: str) -> None:
    """Write processed constants info to a YAML file."""
    value_fields = ["exact_value", "lower_bound", "upper_bound", "verified_lower_bound", "verified_upper_bound"]
    for constant in constants.values():
        for field in value_fields:
            if constant[field] is not None:
                constant[field] = constant[field].to_dict()
        for cert in constant["certificates"]:
            del cert["approx"]
        for event in constant["history"]:
            event["value"] = event["value"].to_dict()
            if event["evidence"]["value"] is not None:
                event["evidence"]["value"] = event["evidence"]["value"].to_dict()
    with open(filename, "w") as file:
        yaml.dump(constants, file, sort_keys=False, Dumper=yaml.CDumper)


def write_families(families: dict[str, dict[str, Any]], filename: str) -> None:
    """Write processed families info to a YAML file, with compact lists."""
    # Set compact list representer
    def compact_lists_representer(dumper, data):
        return dumper.represent_sequence('tag:yaml.org,2002:seq', data, flow_style=True)
    yaml.add_representer(list, compact_lists_representer, Dumper=yaml.CDumper)
    # Write families with compact lists
    with open(filename, "w") as file:
        yaml.dump(families, file, sort_keys=False, Dumper=yaml.CDumper)
    # Restore default list representer
    default_representer = yaml.representer.SafeRepresenter.represent_list
    yaml.add_representer(list, default_representer, Dumper=yaml.CDumper)


def main() -> None:
    with open("constants/families.yml", "r") as file:
        families = yaml.load(file, Loader=yaml.CSafeLoader)
    with open("constants/categories.yml", "r") as file:
        families = order_families(families, yaml.load(file, Loader=yaml.CSafeLoader))

    with open("_data/sources.yml", "r") as file:
        sources = yaml.load(file, Loader=yaml.CSafeLoader)

    # Load source data for constants (for image metadata)
    with open('constants/constants.yml', 'r') as file:
        constants_metadata = yaml.load(file, Loader=yaml.CSafeLoader) or {}

    constants = get_constants(families)
    in_range = constant_filter(constants, families)
    updates = load_updates("literature/bounds", sources)
    out_of_range = [u for u in updates if not in_range(u["constant"])]
    if out_of_range:
        print(f"Leaving out {len(out_of_range)} literature bounds for constants outside their family's range")
    updates = [u for u in updates if in_range(u["constant"])]
    # List those with the same date in the order of the families
    family_order = {family_id: i for i, family_id in enumerate(families)}
    updates.sort(key=lambda u: (u["date"] is not None, u["date"], family_order[constants[u["constant"]]["family"]]))
    assign_updates_and_values(constants, updates)

    # Cache images and update constants with image metadata
    constants_metadata = {k: v for k, v in constants_metadata.items() if in_range(k)}
    process_constant_images(constants_metadata)
    for constant_id, data in constants_metadata.items():
        if data:
            for field in data:
                constants[constant_id][field] = data[field]

    check_gaps(families)

    certificates = load_certificates()
    out_of_range = [c for c in certificates.values() if not in_range(c["constant"])]
    if out_of_range:
        print(f"Leaving out {len(out_of_range)} certificates for constants outside their family's range")
    certificates = {k: c for k, c in certificates.items() if in_range(c["constant"])}
    attach_certificates(constants, certificates, load_manifest())
    build_histories(constants)
    with open("_data/unverified_bounds.yml", "w") as file:
        yaml.dump(find_unverified_bounds(constants), file, sort_keys=False, Dumper=yaml.CDumper)
    with open("_data/open_targets.yml", "w") as file:
        yaml.dump(find_open_targets(constants), file, sort_keys=False, Dumper=yaml.CDumper)
    certificate_rows = list_certificates(constants)
    with open("_data/certificates.yml", "w") as file:
        yaml.dump(certificate_rows, file, sort_keys=False, Dumper=yaml.CDumper)
    with open("_data/history.yml", "w") as file:
        yaml.dump(list_history(constants), file, sort_keys=False, Dumper=yaml.CDumper)
    with open("_data/discoveries.yml", "w") as file:
        yaml.dump(list_discoveries(constants), file, sort_keys=False, Dumper=yaml.CDumper)

    contributors = list_contributors(constants, families, sources, updates, certificate_rows)
    # The items go to the contributors' pages, made by generate_pages.py
    with open("_data/contributor_items.yml", "w") as file:
        yaml.dump({c["slug"]: c.pop("items") for c in contributors}, file, sort_keys=False, Dumper=yaml.CDumper)
    with open("_data/contributors.yml", "w") as file:
        yaml.dump(contributors, file, sort_keys=False, Dumper=yaml.CDumper)

    # Save combined updates for download
    for update in updates:
        update["value"] = update["value"].to_dict()
    with open("_data/updates.yml", "w") as file:
        yaml.dump(updates, file, sort_keys=False, Dumper=yaml.CDumper)

    # Save constants for download
    write_constants(constants, "_data/constants.yml")

    # Add statistics to each family, whether it accepts certificates, and where
    # to find its page and its files in the repository
    readme = pathlib.Path("certificates/README.md").read_text()
    for family_id, family in families.items():
        # A family of one constant has no page of its own: the constant's serves
        family["page"] = f"/{'families' if family.get('parameters') else 'constants'}/{family_id}/"
        family["certifiable"] = family_id in FAMILIES
        family["stats"] = calculate_family_stats(family_id, constants)
        notes = pathlib.Path("notes") / f"{family_id}.md"
        family["notes"] = str(notes) if notes.exists() else None
        family["certificate_format"] = certificate_format(family_id, readme) if family["certifiable"] else None
        family["statement"] = (
            "formal/" + FAMILIES[family_id].lean_module.replace(".", "/") + ".lean" if family["certifiable"] else None
        )

    write_families(families, "_data/families.yml")


if __name__ == "__main__":
    main()
