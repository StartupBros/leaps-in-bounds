"""The compiled clique search, clique_search.cpp, for graphs that take too long
to search in Python. It needs a C++ compiler; without one, has_clique in
graphs.py searches in Python instead."""

import atexit
import functools
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile

SOURCE = pathlib.Path(__file__).with_name("clique_search.cpp")


@functools.cache
def clique_search_program() -> pathlib.Path | None:
    """Compile the search, once per process, or return None if that's not
    possible. The program goes in a new temporary directory, rather than one
    kept between runs, so it's always the one for the source here."""
    compiler = next(filter(None, map(shutil.which, ("c++", "g++", "clang++"))), None)
    if compiler is None:
        print("No C++ compiler, so searching for cliques in Python, which is much slower", file=sys.stderr)
        return None
    directory = pathlib.Path(tempfile.mkdtemp(prefix="clique-search-"))
    owner = os.getpid()

    def remove() -> None:
        if os.getpid() == owner:  # not in a process forked from this one
            shutil.rmtree(directory, ignore_errors=True)

    atexit.register(remove)
    program = directory / "clique_search"
    result = subprocess.run(
        [compiler, "-std=c++17", "-O3", "-pthread", "-o", str(program), str(SOURCE)], capture_output=True, text=True
    )
    if result.returncode:
        print(f"{SOURCE.name} didn't compile, so searching for cliques in Python, which is much slower:\n"
              f"{result.stderr}", file=sys.stderr)
        return None
    return program


def find_clique(program: pathlib.Path, searches: list[tuple[list[int], int]]) -> bool:
    """Check whether any graph has a clique of the size given with it, at
    least 1. A clique that's found is checked here."""
    lines = []
    for adj, needed in searches:
        words = (len(adj) + 63) // 64
        lines.append(f"{len(adj)} {needed}")
        for row in adj:
            digits = f"{row:0{16 * words}x}"
            lines.append(" ".join(digits[i:i + 16] for i in range(16 * (words - 1), -1, -16)))
    # A failure is the program's fault and not the certificate's, so it's not
    # a CertificateError
    output = subprocess.run(
        [str(program)], input="\n".join(lines) + "\n", stdout=subprocess.PIPE, text=True, check=True
    ).stdout.split()
    if output == ["none"]:
        return False
    if output[:1] != ["clique"]:
        raise RuntimeError(f"Unexpected output from {SOURCE.name}: {' '.join(output[:20])}")
    index, *clique = map(int, output[1:])
    adj, needed = searches[index]
    if len(set(clique)) != needed or any(not adj[u] >> v & 1 for u in clique for v in clique if u != v):
        raise RuntimeError(f"{SOURCE.name} found something that isn't a clique")
    return True
