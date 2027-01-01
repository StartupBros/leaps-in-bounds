"""Check Lean proofs against the families' formal statements."""

import json
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
from typing import Any, Mapping

from .errors import CertificateError
from .families import get_family
from .sandbox import sandbox_command


FORMAL_DIR = pathlib.Path("formal")
CHECK_LEAN_SCRIPT = pathlib.Path("scripts/check_lean.lean")

# Imports of the libraries that come with Mathlib but aren't in its cache
UNCACHED_IMPORT = re.compile(
    r"^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?((?:Archive|Counterexamples)(?:\.\w+)+)", re.MULTILINE
)


def check_lean(certs: list[Mapping[str, Any]], build: bool = True) -> dict[str, str]:
    """Check that each certificate's named theorem proves the expected
    statement using only allowed axioms. Returns an error message for each
    certificate that fails.

    Builds the proof modules first unless build is False, in which case they
    must already be compiled. Building runs the submission's code, so it's
    done in a sandbox: see build_proofs.

    The comparison is done by scripts/check_lean.lean, which builds the
    expected statement directly rather than elaborating it alongside the
    submitted proof, and replays the proofs through the kernel.
    """
    errors = {}
    entries = []
    for cert in certs:
        if "url" in cert["lean"]:
            errors[cert["id"]] = "the Lean proof is linked from elsewhere, so it can't be checked here"
            continue
        module = cert["lean"]["module"]
        if not module.startswith("LeapsInBounds.Proofs."):
            errors[cert["id"]] = "Lean proofs must live under LeapsInBounds.Proofs"
            continue
        family, params = get_family(cert["constant"])
        statement, args = family.lean_statement(params, cert["bound"], cert["value"])
        entries.append({
            "id": cert["id"],
            "statementModule": family.lean_module,
            "statement": statement,
            "args": args,
            "proofModule": module,
            "theorem": cert["lean"]["theorem"],
        })
    modules = sorted({entry["proofModule"] for entry in entries})
    if not modules:
        return errors
    if build:
        failure = build_proofs(modules)
        if failure is not None:
            return errors | {entry["id"]: f"lake build failed:\n{failure}" for entry in entries}
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as file:
        json.dump(entries, file)
        input_path = pathlib.Path(file.name)
    try:
        result = subprocess.run(
            ["lake", "env", "lean", "--run", str(CHECK_LEAN_SCRIPT.resolve()), str(input_path)],
            cwd=FORMAL_DIR, capture_output=True, text=True,
        )
    finally:
        input_path.unlink()
    try:
        failures = json.loads(result.stdout) if result.returncode == 0 else None
    except json.JSONDecodeError:
        failures = None
    if failures is None:
        output = result.stdout + result.stderr
        return errors | {entry["id"]: f"Lean check failed:\n{output}" for entry in entries}
    for entry in entries:
        if entry["id"] in failures:
            statement = " ".join([entry["statement"], *map(lean_arg, entry["args"])])
            errors[entry["id"]] = f"Theorem {entry['theorem']} does not prove `{statement}`: {failures[entry['id']]}"
    return errors


def lean_arg(arg: int | list[list[int]]) -> str:
    """Write a statement argument as Lean source, for messages."""
    if isinstance(arg, int):
        return str(arg)
    return "[" + ", ".join(f"({c}, {m})" for c, m in arg) + "]"


def lean_version(toolchain: str | None = None) -> str:
    """The version of Lean, such as v4.37.1, named by the contents of a
    lean-toolchain file: by default the project's own. Mathlib's is the same."""
    if toolchain is None:
        toolchain = (FORMAL_DIR / "lean-toolchain").read_text()
    return toolchain.strip().rpartition(":")[2]


def uncached_imports() -> list[str]:
    """Modules the project imports from Mathlib's Archive and Counterexamples,
    which `lake exe cache get` doesn't fetch."""
    return sorted({
        module for path in (FORMAL_DIR / "LeapsInBounds").rglob("*.lean")
        for module in UNCACHED_IMPORT.findall(path.read_text(encoding="utf-8"))
    })


def build_proofs(modules: list[str]) -> str | None:
    """Compile proof modules, returning the output if that fails.

    Compiling a proof runs its code, so it runs in a sandbox that can write
    only to the project's build directory. That directory also holds the
    compiled statements, which say what the proofs have to prove, so they're
    built first, outside the sandbox, and put back afterwards along with
    everything else there that isn't a compiled proof.

    Modules that Mathlib's cache lacks are also built first, since they're
    compiled into Mathlib's directory, which the sandbox can't write to. They
    are Mathlib's own code, not the submission's. So is Mathlib itself, even
    though it's cached: if any of its `.hash` files are missing, Lake writes
    them when it first uses the module."""
    statements = sorted(
        f"LeapsInBounds.Statements.{path.stem}" for path in (FORMAL_DIR / "LeapsInBounds/Statements").glob("*.lean")
    )
    result = subprocess.run(
        ["lake", "build", "Mathlib", *statements, *uncached_imports()], cwd=FORMAL_DIR, capture_output=True, text=True
    )
    if result.returncode != 0:
        return result.stdout + result.stderr
    formal = FORMAL_DIR.resolve()
    library = formal / ".lake/build/lib/lean"
    proofs = library / "LeapsInBounds/Proofs"
    prefix = pathlib.Path(subprocess.run(
        ["lean", "--print-prefix"], cwd=FORMAL_DIR, capture_output=True, text=True, check=True
    ).stdout.strip()).resolve()
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryDirectory() as home:
        trusted = pathlib.Path(tmp) / "lean"
        shutil.copytree(library, trusted, ignore=lambda folder, _: ["Proofs"] if pathlib.Path(folder) == proofs.parent else [])
        work = pathlib.Path(home).resolve()
        command = sandbox_command(
            [str(prefix / "bin/lake"), "build", *modules],
            cwd=formal, writable=[formal / ".lake/build", work], readable=[prefix, formal],
        )
        env = {
            "PATH": f"{prefix / 'bin'}{os.pathsep}{os.defpath}", "HOME": str(work), "TMPDIR": str(work),
            "LC_ALL": "C.UTF-8",
        }
        result = subprocess.run(command, cwd=formal, env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True)
        restore_library(library, trusted)
    return None if result.returncode == 0 else result.stdout + result.stderr


def restore_library(library: pathlib.Path, trusted: pathlib.Path) -> None:
    """Replace everything in the compiled library but the proofs with the
    trusted copy made before the proofs were built."""
    parent = library / "LeapsInBounds"
    for path in [library.parent, library, parent, parent / "Proofs"]:
        if path.is_symlink():
            raise CertificateError(f"building the proofs replaced {path} with a link")
    for folder, kept in [(library, "LeapsInBounds"), (parent, "Proofs")]:
        for path in folder.iterdir():
            if path.name == kept:
                continue
            if path.is_dir() and not path.is_symlink():
                shutil.rmtree(path)
            else:
                path.unlink()
    shutil.copytree(trusted, library, dirs_exist_ok=True)
