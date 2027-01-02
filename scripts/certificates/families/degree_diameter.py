"""The degree-diameter problem: the most vertices of a graph of maximum degree d and
diameter k.
"""

import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..graphs import (
    cayley_affine_ball_sizes,
    cayley_metacyclic_eccentricity_at_most,
    check_simple,
    decode_hamming_lines,
    diameter_at_most,
    read_cayley_affine,
    read_cayley_metacyclic,
    read_graph_edges,
    read_graph_with_automorphisms,
)
from ..witness import read_witness_file


def degree_diameter_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.DegreeDiameter.{name}", [params['d'], params['k'], value]


def degree_diameter_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """N(d,k) >= value is witnessed by a graph on value vertices with maximum
    degree at most d and diameter at most k. If the witness gives automorphisms
    of the graph, the searches run from one vertex in each orbit of the group
    they generate, rather than from every vertex."""
    with_automorphisms = cert["witness"].get("automorphisms", False)
    if not isinstance(with_automorphisms, bool):
        raise CertificateError("automorphisms must be true or false")
    roots = None
    if with_automorphisms:
        # Only for sparse6: the other formats below don't read automorphisms
        n, u, v, roots = read_graph_with_automorphisms(cert)
    elif cert["witness"].get("format") == "cayley-metacyclic":
        # The graph is given by its group and connection set, so its edges are
        # never built: read_cayley_metacyclic checks that this is a simple
        # undirected Cayley graph, whose degree is the size of the connection
        # set, and vertex-transitivity makes one search from the identity
        # settle the diameter.
        M, N, r, connection_set = read_cayley_metacyclic(cert)
        if M * N != value:
            raise CertificateError(f"Group has order {M * N}, but N(d,k) >= {value} needs {value}")
        if len(connection_set) > params["d"]:
            raise CertificateError(f"Cayley graph has degree {len(connection_set)}, more than {params['d']}")
        if not cayley_metacyclic_eccentricity_at_most(M, N, r, connection_set, params["k"]):
            raise CertificateError(f"Graph has diameter more than {params['k']}")
        return
    elif cert["witness"].get("format") == "cayley-affine":
        # As for cayley-metacyclic, for another kind of group
        group = read_cayley_affine(cert)
        if group.order != value:
            raise CertificateError(f"Group has order {group.order}, but N(d,k) >= {value} needs {value}")
        if len(group.connection_set) > params["d"]:
            raise CertificateError(f"Cayley graph has degree {len(group.connection_set)}, more than {params['d']}")
        if cayley_affine_ball_sizes(group, params["k"])[-1] != value:
            raise CertificateError(f"Graph has diameter more than {params['k']}")
        return
    elif cert["witness"].get("format") == "hamming-lines":
        n, u, v = decode_hamming_lines(read_witness_file(cert))
        check_simple(n, u, v)
    else:
        n, u, v = read_graph_edges(cert)
    if n != value:
        raise CertificateError(f"Graph has {n} vertices, but N(d,k) >= {value} needs {value}")
    if np.bincount(np.concatenate([u, v]), minlength=n).max(initial=0) > params["d"]:
        raise CertificateError(f"Graph has a vertex of degree more than {params['d']}")
    if not diameter_at_most(n, u, v, params["k"], roots):
        raise CertificateError(f"Graph has diameter more than {params['k']}")


FAMILIES = {
    "degree-diameter": Family(
        id_pattern=re.compile(r"degree-diameter-(?P<d>\d+)-(?P<k>\d+)"),
        lean_module="LeapsInBounds.Statements.DegreeDiameter",
        lean_statement=degree_diameter_lean_statement,
        check_witness=degree_diameter_check_witness,
        witness_bound="lower",
    ),
}
