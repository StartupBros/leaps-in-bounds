"""Cages: the fewest vertices of a k-regular graph of girth g."""

import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..graphs import (
    check_coset_graph_girth,
    girth,
    read_coset_graph,
    read_graph_edges,
    read_graph_with_automorphisms,
)


def cage_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.Cage.{name}", [params['k'], params['g'], value]


def cage_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """n(k,g) <= value is witnessed by a k-regular graph of girth g on value
    vertices. If the witness gives automorphisms of the graph, the girth is
    found by searching from one vertex in each orbit of the group they
    generate, rather than from every vertex."""
    with_automorphisms = cert["witness"].get("automorphisms", False)
    if not isinstance(with_automorphisms, bool):
        raise CertificateError("automorphisms must be true or false")
    if with_automorphisms:
        n, u, v, roots = read_graph_with_automorphisms(cert)
    elif cert["witness"].get("format") == "coset-pgl2":
        # The graph is given by its group, so its edges are never built, and
        # one search settles the girth, as it's vertex-transitive
        graph, cover = read_coset_graph(cert)
        n = graph.n * (2 if cover else 1)
        if n != value:
            raise CertificateError(f"Graph has {n} vertices, but n(k,g) <= {value} needs {value}")
        if graph.degree != params["k"]:
            raise CertificateError(f"Graph is {graph.degree}-regular, not {params['k']}-regular")
        check_coset_graph_girth(graph, params["g"], cover)
        return
    else:
        (n, u, v), roots = read_graph_edges(cert), None
    if n != value:
        raise CertificateError(f"Graph has {n} vertices, but n(k,g) <= {value} needs {value}")
    if np.any(np.bincount(np.concatenate([u, v]), minlength=n) != params["k"]):
        raise CertificateError(f"Graph is not {params['k']}-regular")
    # Cycles longer than g aren't looked for, so a girth above g isn't found exactly
    found = girth(n, u, v, limit=params["g"], roots=roots)
    if found < params["g"]:
        raise CertificateError(f"Graph has girth {found}, not {params['g']}")
    if found > params["g"]:
        raise CertificateError(f"Graph has girth more than {params['g']}")


FAMILIES = {
    "cage": Family(
        id_pattern=re.compile(r"cage-(?P<k>\d+)-(?P<g>\d+)"),
        lean_module="LeapsInBounds.Statements.Cage",
        lean_statement=cage_lean_statement,
        check_witness=cage_check_witness,
        witness_bound="upper",
    ),
}
