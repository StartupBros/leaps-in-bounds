"""Graphs: witness formats, and the properties families check."""

import itertools
import os
from concurrent.futures import ThreadPoolExecutor
from typing import Any, Iterator, Mapping, NamedTuple

import numpy as np

from .compiled import clique_search_program, find_clique
from .errors import CertificateError
from .witness import read_witness_data, witness_lines


def decode_values(data: str, header: str) -> list[int]:
    """Convert graph6/sparse6 characters to 6-bit values, dropping the
    optional header."""
    data = data.strip()
    if data.startswith(header):
        data = data[len(header):]
    values = [ord(c) - 63 for c in data]
    if not values or any(v < 0 or v > 63 for v in values):
        raise CertificateError(f"Invalid {header.strip('<>')} data")
    return values


def decode_size(values: list[int]) -> tuple[int, list[int]]:
    """Read the number of vertices from the start of graph6/sparse6 values,
    returning it and the remaining values."""
    if values[0] < 63:
        return values[0], values[1:]
    if values[1] < 63:
        return (values[1] << 12) | (values[2] << 6) | values[3], values[4:]
    n = 0
    for v in values[2:8]:
        n = (n << 6) | v
    return n, values[8:]


def encode_size(n: int) -> list[int]:
    if n < 63:
        return [n]
    if n < 258048:
        return [63, (n >> 12) & 63, (n >> 6) & 63, n & 63]
    return [63, 63] + [(n >> (6 * k)) & 63 for k in range(5, -1, -1)]


def decode_graph6(data: str) -> list[int]:
    """Decode a graph6 string into a list of adjacency bitsets."""
    n, values = decode_size(decode_values(data, ">>graph6<<"))
    num_bits = n * (n - 1) // 2
    if len(values) != (num_bits + 5) // 6:
        raise CertificateError(f"graph6 data has wrong length for {n} vertices")
    bits = [(v >> (5 - k)) & 1 for v in values for k in range(6)]
    adj = [0] * n
    index = 0
    for j in range(1, n):
        for i in range(j):
            if bits[index]:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
            index += 1
    return adj


def encode_graph6(adj: list[int]) -> str:
    """Encode a list of adjacency bitsets as a graph6 string."""
    n = len(adj)
    values = encode_size(n)
    bits = [(adj[i] >> j) & 1 for j in range(1, n) for i in range(j)]
    bits += [0] * (-len(bits) % 6)
    for k in range(0, len(bits), 6):
        values.append(int("".join(map(str, bits[k:k + 6])), 2))
    return "".join(chr(v + 63) for v in values)


def decode_sparse6_edges(data: str) -> tuple[int, np.ndarray, np.ndarray]:
    """Decode a sparse6 string into its number of vertices and arrays of edge
    ends, u < v, with each edge once even if the data repeats it.

    The data is a sequence of (b, x) pairs, with b one bit and x enough bits
    for n - 1. Keeping a current vertex v: b = 1 increments v, then x > v
    moves v to x, and otherwise gives the edge {x, v}. Padding is ignored, as
    is everything from the first pair in which x or the incremented v isn't a
    vertex. Each pair sets v to max(v + b, x), so after a pair, v minus the
    sum of the b's so far is the running maximum, from 0, of x minus the sum
    of the b's up to its pair: all the v's are found at once, without
    stepping through the pairs, and with memory linear in the length of the
    data rather than quadratic in n.
    """
    data = data.strip()
    if data.startswith(">>sparse6<<"):
        data = data[len(">>sparse6<<"):]
    if not data.startswith(":"):
        raise CertificateError("sparse6 data must start with ':'")
    values = np.frombuffer(data[1:].strip().encode(), dtype=np.uint8).astype(np.int64) - 63
    if not len(values) or values.min() < 0 or values.max() > 63:
        raise CertificateError("Invalid sparse6 data")
    head = values[:8].tolist()
    n, rest = decode_size(head)
    values = values[len(head) - len(rest):]
    k = max(1, (n - 1).bit_length())
    # The 6 bits of each value, most significant first, in (k + 1)-bit pairs
    bits = np.unpackbits(values.astype(np.uint8)[:, None], axis=1)[:, 2:].ravel()
    pairs = len(bits) // (k + 1)
    chunks = bits[:pairs * (k + 1)].reshape(pairs, k + 1)
    b = chunks[:, 0].astype(np.int64)
    x = np.zeros(pairs, dtype=np.int64)
    for i in range(1, k + 1):
        x = (x << 1) | chunks[:, i]
    climbs = np.cumsum(b)
    after = climbs + np.maximum.accumulate(np.maximum(x - climbs, 0))
    # v incremented by b, before it's compared with x
    v = np.concatenate([[0], after[:-1]]) + b
    out_of_range = np.flatnonzero((x >= n) | (v >= n))
    end = out_of_range[0] if len(out_of_range) else pairs
    x, v = x[:end], v[:end]
    if np.any(x == v):
        raise CertificateError("sparse6 data contains a loop")
    edges = x < v
    ends = np.unique(np.stack([x[edges], v[edges]], axis=1), axis=0).reshape(-1, 2)
    return n, ends[:, 0], ends[:, 1]


def decode_sparse6(data: str) -> list[int]:
    """Decode a sparse6 string into a list of adjacency bitsets."""
    n, u, v = decode_sparse6_edges(data)
    adj = [0] * n
    for a, b in zip(u.tolist(), v.tolist()):
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def encode_sparse6(adj: list[int]) -> str:
    """Encode a list of adjacency bitsets as a sparse6 string."""
    n = len(adj)
    k = max(1, (n - 1).bit_length())
    edge_bits = []
    v = 0
    for high in range(n):
        for low in bits(adj[high] & ((1 << high) - 1)):
            if high == v:
                edge_bits.append([0, low])
            elif high == v + 1:
                edge_bits.append([1, low])
            else:
                edge_bits += [[1, high], [0, low]]
            v = high
    out = [b for flag, x in edge_bits for b in [flag] + [(x >> (k - 1 - i)) & 1 for i in range(k)]]
    padding = -len(out) % 6
    # Padding of 1s could otherwise decode as an extra edge {v + 1, n - 1}
    if k < 6 and n == 1 << k and padding >= k and v < n - 1:
        out.append(0)
    out += [1] * (-len(out) % 6)
    values = encode_size(n) + [int("".join(map(str, out[i:i + 6])), 2) for i in range(0, len(out), 6)]
    return ":" + "".join(chr(v + 63) for v in values)


def read_graph(cert: Mapping[str, Any]) -> list[int]:
    """Decode a graph witness in graph6 or sparse6 format."""
    decoders = {"graph6": decode_graph6, "sparse6": decode_sparse6}
    fmt = cert["witness"].get("format")
    if fmt not in decoders:
        raise CertificateError("Graph witnesses must use format: graph6 or sparse6")
    return decoders[fmt](read_witness_data(cert))


def read_graph_edges(cert: Mapping[str, Any]) -> tuple[int, np.ndarray, np.ndarray]:
    """Decode a graph witness in graph6 or sparse6 format into its number of
    vertices and arrays of edge ends, u < v. Unlike read_graph, this decodes
    sparse6 without adjacency bitsets, so large sparse graphs fit in memory."""
    if cert["witness"].get("format") == "sparse6":
        return decode_sparse6_edges(read_witness_data(cert))
    adj = read_graph(cert)
    return len(adj), *edge_arrays(adj)


def complement(adj: list[int]) -> list[int]:
    n = len(adj)
    full = (1 << n) - 1
    return [full & ~adj[v] & ~(1 << v) for v in range(n)]


def has_clique(adj: list[int], k: int) -> bool:
    """Check whether a graph has a clique with k vertices. Large graphs are
    searched by a compiled program if there's a C++ compiler (see
    compiled.py), which looks for the same cliques in the same way."""
    if k <= 0:
        return True
    searches = clique_searches(adj, k)
    if len(adj) >= MIN_COMPILED_VERTICES and (program := clique_search_program()):
        return find_clique(program, list(searches))
    return any(clique_search(graph, (1 << len(graph)) - 1, needed) for graph, needed in searches)


# Smaller graphs mostly take less time in Python than compiling the program
MIN_COMPILED_VERTICES = 100


def clique_searches(adj: list[int], k: int) -> Iterator[tuple[list[int], int]]:
    """Graphs, each with a size of clique to look for, one of which has such a
    clique exactly when the graph has a k-clique, for k at least 1."""
    for candidates, needed in clique_roots(adj, k):
        if needed == 0:
            # A single vertex is a clique, whether or not it has neighbours
            yield [0], 1
        elif candidates.bit_count() >= needed:
            # Renumbering the vertices gives an isomorphic graph, with the same
            # cliques, in which the colouring bound prunes more of the search
            graph = induced_subgraph(adj, candidates)
            yield relabel(graph, degeneracy_order(graph)), needed


def degeneracy_order(adj: list[int]) -> list[int]:
    """The vertices, most connected first: the reverse of the order in which
    repeatedly removing a vertex of least degree among those left removes
    them. Colouring in this order tends to use few colours, and the clique
    search tries the last-coloured vertices, of least degree, first."""
    left = (1 << len(adj)) - 1
    removed = []
    while left:
        v = min(bits(left), key=lambda u: (adj[u] & left).bit_count())
        removed.append(v)
        left &= ~(1 << v)
    return removed[::-1]


def relabel(adj: list[int], order: list[int]) -> list[int]:
    """The graph with order[i] renumbered as vertex i."""
    position = {v: i for i, v in enumerate(order)}
    return [sum(1 << position[u] for u in bits(adj[v])) for v in order]


def induced_subgraph(adj: list[int], vertices: int) -> list[int]:
    """The subgraph on a set of vertices, renumbered from 0 in order."""
    kept = bits(vertices)
    position = {v: i for i, v in enumerate(kept)}
    return [sum(1 << position[u] for u in bits(adj[v] & vertices)) for v in kept]


def clique_roots(adj: list[int], k: int) -> list[tuple[int, int]]:
    """Searches, as (candidates, needed) pairs, that between them find a
    k-clique, for k at least 1, if the graph has one: either one search of the
    whole graph, or several that use a rotation of its first vertices (see
    find_rotation), whichever looks faster.

    With a rotation, take a clique within the rotated vertices, and the first
    block it meets. Rotating moves it to one that contains that block's first
    vertex, with its other vertices still in that block or later ones. So a
    search among the later rotated neighbours of each block's first vertex
    finds it. Any other clique is found from its last vertex, among that
    vertex's earlier neighbours.
    """
    n = len(adj)
    size, rotated = find_rotation(adj)
    roots = [adj[v] & ((1 << rotated) - (1 << v)) for v in range(0, rotated, size)]
    roots += [adj[v] & ((1 << v) - 1) for v in range(rotated, n)]
    # The search of the whole graph amounts to a search from each vertex among
    # its neighbours that come before it in degeneracy order
    whole = []
    before = 0
    for v in degeneracy_order(adj):
        whole.append(adj[v] & before)
        before |= 1 << v
    if search_estimate(roots, k) < search_estimate(whole, k):
        return [(candidates, k - 1) for candidates in roots]
    return [((1 << n) - 1, k)]


def search_estimate(roots: list[int], k: int) -> float:
    """A rough measure of how long it takes to search for a (k - 1)-clique
    among each of some sets of candidates, for comparing ways to split up one
    search. The power was chosen to fit the work counted on Ramsey witnesses
    (see notes/ramsey.md). It affects only the speed, not the result."""
    return sum(candidates.bit_count() ** ((k - 1) / 2) for candidates in roots)


def clique_search(adj: list[int], candidates: int, needed: int) -> bool:
    """Check whether some `needed` vertices among `candidates` form a clique."""
    if needed <= 1:
        return needed <= 0 or candidates != 0
    if candidates.bit_count() < needed:
        return False
    return any(clique_search(adj, sub, needed - 1) for sub in clique_branches(adj, candidates, needed))


def clique_branches(adj: list[int], candidates: int, needed: int) -> Iterator[int]:
    """Split the search for a clique of `needed` vertices (at least 2) among
    `candidates` into searches for `needed - 1` vertices among each yielded set.

    Branch and bound with a greedy colouring bound (Tomita and Seki's MCQ):
    the candidates are split into colour classes, sets of pairwise
    non-adjacent vertices, so a clique among them has at most one vertex per
    class. Vertices are tried in reverse colouring order, each with its
    neighbours among the candidates not yet tried, and once those (coloured
    before the current vertex, plus it) use fewer colours than the clique
    needs, no clique can be completed.
    """
    order = []
    colors = []
    uncolored = candidates
    color = 0
    while uncolored:
        color += 1
        available = uncolored
        while available:
            low = available & -available
            v = low.bit_length() - 1
            available &= ~adj[v] & ~low
            uncolored &= ~low
            order.append(v)
            colors.append(color)
    for i in range(len(order) - 1, -1, -1):
        if colors[i] < needed:
            return
        v = order[i]
        yield candidates & adj[v]
        candidates &= ~(1 << v)


def find_rotation(adj: list[int]) -> tuple[int, int]:
    """Look for a symmetry of the graph on its first vertices: a block size
    and a number of vertices, a multiple of it, such that rotating every block
    of that many consecutive vertices by one place at once, i -> i + 1 within
    the block and its last vertex to its first, is an automorphism of the
    subgraph on those vertices. The remaining vertices can be joined in any
    way. A circulant graph is a single block.

    Of all such symmetries, this returns one that leaves the fewest vertices
    to search from: one per block, and each remaining vertex. Every edge is
    compared with its image, so the symmetry returned is exact. With a block
    size of 1, the rotation is the identity, which always works.
    """
    n = len(adj)
    best = (1, n)
    fewest = n
    for size in range(n, 1, -1):
        if n // size + n % size >= fewest:
            continue  # even if every whole block rotates
        rotated = 0
        lasts = 0  # the last vertex of each block
        while rotated + size <= n:
            end = rotated + size
            block_lasts = lasts | 1 << (end - 1)
            within = (1 << end) - 1
            # The rows of the new block, up to its end. The graph is
            # undirected, so these cover its edges to the earlier blocks
            for v in range(rotated, end):
                row = adj[v] & within
                image = (row & ~block_lasts) << 1 | (row & block_lasts) >> (size - 1)
                if image != adj[v + 1 if v + 1 < end else rotated] & within:
                    break
            else:
                rotated, lasts = end, block_lasts
                continue
            break
        searches = rotated // size + n - rotated
        if searches < fewest:
            best, fewest = (size, rotated), searches
    return best


def bits(mask: int) -> list[int]:
    """List the positions of the set bits in mask."""
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask ^= low
    return out


def girth(
    n: int, u: np.ndarray, v: np.ndarray, limit: float = float("inf"), roots: np.ndarray | None = None
) -> float:
    """Length of the shortest cycle of a simple graph given by arrays of edge
    ends, or infinity if it is acyclic. Cycles longer than limit aren't looked
    for: the result is exact if it is at most limit, and otherwise only known
    to be more than limit.

    Breadth-first search from each vertex: an edge within layer i closes a
    walk of length 2i + 1, and a vertex in layer i + 1 with two neighbors in
    layer i closes one of length 2i + 2. Each such walk contains a cycle at
    most that long, and every shortest cycle is found this way from one of
    its vertices. The searches run from 64 * words vertices at a time, as bits
    of a row of words per vertex, and the neighbors of a layer are found
    neighbor slot by slot, keeping the bits reached once (ones) and those
    reached at least twice (twos).

    The searches can be limited to some roots, such as one vertex in each
    orbit of a group of automorphisms (see automorphism_orbits). A search
    never finds less than the girth, and finds it from any vertex on a
    shortest cycle, which an automorphism moves to a shortest cycle through
    any other vertex of its orbit: so the result is the same.
    """
    if not len(u):
        return float("inf")
    ends = np.concatenate([u, v])
    degrees = np.bincount(ends, minlength=n)
    order = np.argsort(ends, kind="stable")
    slots = np.arange(len(ends)) - np.concatenate([[0], np.cumsum(degrees)[:-1]])[ends[order]]
    # Row j of the table holds each vertex's jth neighbor, or n, a vertex with
    # no bits, for vertices with fewer than j + 1 neighbors
    table = np.full((int(degrees.max()), n), n, dtype=np.int64)
    table[slots, ends[order]] = np.concatenate([v, u])[order]
    roots = np.arange(n) if roots is None else np.asarray(roots, dtype=np.int64)
    words = max(1, min(8, -(-len(roots) // 64)))
    reached, layer = (np.zeros((n + 1, words), dtype=np.uint64) for _ in range(2))
    ones, twos, both, neighbor = (np.empty((n, words), dtype=np.uint64) for _ in range(4))
    best = float("inf")
    for first in range(0, len(roots), 64 * words):
        batch = roots[first:first + 64 * words]
        positions = np.arange(len(batch))
        reached.fill(0)
        reached[batch, positions // 64] = np.left_shift(np.uint64(1), (positions % 64).astype(np.uint64))
        layer[:] = reached
        depth = 0
        while 2 * depth + 1 < best and 2 * depth + 1 <= limit:
            ones.fill(0)
            twos.fill(0)
            for row in table:
                np.take(layer, row, axis=0, out=neighbor)
                np.bitwise_and(ones, neighbor, out=both)
                twos |= both
                ones |= neighbor
            if np.any(np.bitwise_and(layer[:n], ones, out=both)):
                best = 2 * depth + 1
                break
            # The new layer, in place of ones
            new = np.bitwise_and(ones, np.bitwise_not(reached[:n], out=both), out=ones)
            if np.any(np.bitwise_and(twos, new, out=both)):
                best = 2 * depth + 2
            if not new.any():
                break
            reached[:n] |= new
            layer[:n] = new
            depth += 1
    return best


def read_permutation(line: str, n: int) -> np.ndarray:
    """A permutation of the vertices 0 to n - 1, written as the images of 0,
    1, ..., n - 1 in decimal, separated by whitespace."""
    words = line.split()
    if len(words) != n:
        raise CertificateError(f"An automorphism must give the images of all {n} vertices, not {len(words)}")
    try:
        images = np.array(words, dtype=np.int64)
    except (ValueError, OverflowError):
        raise CertificateError("An automorphism must be written as numbers in decimal")
    if images.min() < 0 or images.max() >= n or np.any(np.bincount(images, minlength=n) != 1):
        raise CertificateError("An automorphism must map the vertices one to one onto themselves")
    return images


def edge_keys(n: int, u: np.ndarray, v: np.ndarray) -> np.ndarray:
    """The edges given by arrays of ends as numbers min * n + max, sorted."""
    if n > 3_000_000_000:
        raise CertificateError(f"Automorphisms of graphs with {n} vertices can't be checked here")
    return np.sort(np.minimum(u, v) * n + np.maximum(u, v))


def is_automorphism(images: np.ndarray, n: int, u: np.ndarray, v: np.ndarray, keys: np.ndarray) -> bool:
    """Check whether a permutation of the vertices maps the edges, given by
    arrays of ends and their sorted edge_keys, onto themselves. A permutation
    maps distinct edges to distinct edges, so it's enough that the images, as
    a sorted list, are the edges."""
    return bool(np.array_equal(edge_keys(n, images[u], images[v]), keys))


def automorphism_orbits(n: int, generators: Iterator[np.ndarray]) -> np.ndarray:
    """One vertex, the least, in each orbit of the group generated by the
    given permutations of the vertices 0 to n - 1.

    The orbits are the connected components of the graph joining each vertex
    to its images. Union-find in rounds: join the roots of the two ends of
    each pair, the larger to the smaller, then point every vertex straight at
    its root by pointer jumping, until no pair joins two roots."""
    parent = np.arange(n)
    for images in generators:
        while True:
            a, b = parent, parent[images]
            joins = a != b
            if not joins.any():
                break
            np.minimum.at(parent, np.maximum(a[joins], b[joins]), np.minimum(a[joins], b[joins]))
            while True:
                jumped = parent[parent]
                if np.array_equal(jumped, parent):
                    break
                parent = jumped
    return np.flatnonzero(parent == np.arange(n))


def read_graph_with_automorphisms(cert: Mapping[str, Any]) -> tuple[int, np.ndarray, np.ndarray, np.ndarray]:
    """Read a sparse6 witness with automorphisms (see certificates/README.md):
    the graph on its first line, then one automorphism per line. Returns the
    number of vertices, arrays of edge ends, and one vertex in each orbit of
    the group the automorphisms generate. The lines are read as a stream, so
    the automorphisms needn't all fit in memory at once as text."""
    if cert["witness"].get("format") != "sparse6":
        raise CertificateError("A graph witness with automorphisms must use format: sparse6")
    lines = witness_lines(cert)
    n, u, v = decode_sparse6_edges(next(lines, ""))
    keys = edge_keys(n, u, v)
    count = 0

    def automorphisms():
        nonlocal count
        for line in lines:
            if not line.strip():
                continue
            count += 1
            images = read_permutation(line, n)
            if not is_automorphism(images, n, u, v, keys):
                raise CertificateError(f"Automorphism {count} doesn't map the edges of the graph onto themselves")
            yield images

    roots = automorphism_orbits(n, automorphisms())
    if not count:
        raise CertificateError("The witness says it gives automorphisms, but gives none")
    return n, u, v, roots


def edge_arrays(adj: list[int]) -> tuple[np.ndarray, np.ndarray]:
    """The edges of a graph given by adjacency bitsets, as arrays of ends."""
    edges = [(u, v) for u in range(len(adj)) for v in bits(adj[u]) if u < v]
    ends = np.array(edges, dtype=np.int64).reshape(-1, 2)
    return ends[:, 0], ends[:, 1]


def check_simple(n: int, u: np.ndarray, v: np.ndarray) -> None:
    """Check that edges given by arrays of ends form a simple graph on n vertices."""
    if len(u) and (min(u.min(), v.min()) < 0 or max(u.max(), v.max()) >= n):
        raise CertificateError("Graph has an edge with an end that isn't a vertex")
    if np.any(u == v):
        raise CertificateError("Graph has a loop")
    keys = np.minimum(u, v) * n + np.maximum(u, v)
    if len(np.unique(keys)) != len(keys):
        raise CertificateError("Graph has a repeated edge")


def diameter_at_most(n: int, u: np.ndarray, v: np.ndarray, k: int, roots: np.ndarray | None = None) -> bool:
    """Check whether every two vertices of a simple graph, given by arrays of
    edge ends, are within distance k. Runs a breadth-first search from 512
    vertices at a time, as bits of a row of words per vertex, and takes the
    neighbors slot by slot, as girth does.

    The searches can be limited to some roots, such as one vertex in each
    orbit of a group of automorphisms (see automorphism_orbits). An
    automorphism that maps x to y maps the vertices at each distance from x to
    those at the same distance from y, so if every vertex is within distance k
    of x, the same holds for every vertex of x's orbit."""
    if n <= 1:
        return True
    ends = np.concatenate([u, v])
    degrees = np.bincount(ends, minlength=n)
    if not degrees.all():
        return False
    order = np.argsort(ends, kind="stable")
    slots = np.arange(len(ends)) - np.concatenate([[0], np.cumsum(degrees)[:-1]])[ends[order]]
    # Row j of the table holds each vertex's jth neighbor, or the vertex
    # itself, which adds nothing, if it has fewer than j + 1 neighbors
    table = np.tile(np.arange(n), (int(degrees.max()), 1))
    table[slots, ends[order]] = np.concatenate([v, u])[order]
    del ends, order, slots
    roots = np.arange(n) if roots is None else np.asarray(roots, dtype=np.int64)
    words = 8
    batch = 64 * words
    reached, wider, neighbor = (np.empty((n, words), dtype=np.uint64) for _ in range(3))
    for first in range(0, len(roots), batch):
        starts = roots[first:first + batch]
        positions = np.arange(len(starts))
        reached.fill(0)
        reached[starts, positions // 64] = np.left_shift(np.uint64(1), (positions % 64).astype(np.uint64))
        for _ in range(k):
            wider[:] = reached
            for row in table:
                np.take(reached, row, axis=0, out=neighbor, mode="clip")
                wider |= neighbor
            reached, wider = wider, reached
        # Bits of the roots in this batch, which every vertex must have reached
        expected = np.zeros(batch, dtype=np.uint8)
        expected[:len(starts)] = 1
        expected = np.packbits(expected, bitorder="little").view(np.uint64)
        if np.any((reached & expected) != expected):
            return False
    return True


# Lines of the Hamming graph H(4,4), with vertices (x0, x1, x2, x3) numbered
# x0 + 4 x1 + 16 x2 + 64 x3: line 64 a + i varies coordinate a over 0 to 3,
# with the other coordinates, in increasing order, the base-4 digits of i.
HAMMING_LINES = np.array([
    [sum(((i >> 2 * j) & 3) << 2 * c for j, c in enumerate(c for c in range(4) if c != a)) + (t << 2 * a)
     for t in range(4)]
    for a in range(4) for i in range(64)
], dtype=np.int64)
HAMMING_LINES_MAGIC = b"H4LINE01"


def decode_hamming_lines(data: bytes) -> tuple[int, np.ndarray, np.ndarray]:
    """Decode a graph in hamming-lines format (see certificates/README.md),
    returning its number of vertices and arrays of edge ends."""
    if len(data) < 16 or data[:8] != HAMMING_LINES_MAGIC:
        raise CertificateError(f"hamming-lines witness must start with {HAMMING_LINES_MAGIC.decode()}")
    fibers = int.from_bytes(data[8:12], "little")
    clones = int.from_bytes(data[12:16], "little")
    lines = 256 * fibers
    if not 1 <= fibers <= 4096 or clones > lines:
        raise CertificateError(f"hamming-lines witness has {fibers} fibers and {clones} clones")
    width = (lines - 1).bit_length()
    count = lines + clones
    if len(data) != 16 + (count * width + 7) // 8:
        raise CertificateError(f"hamming-lines witness should have {16 + (count * width + 7) // 8} bytes, not {len(data)}")
    stream = np.unpackbits(np.frombuffer(data, dtype=np.uint8, offset=16), bitorder="little")
    if stream[count * width:].any():
        raise CertificateError("hamming-lines witness has padding bits that aren't 0")
    values = stream[:count * width].reshape(count, width).astype(np.int64) @ (np.int64(1) << np.arange(width))
    partners, sources = values[:lines], values[lines:]
    ids = np.arange(lines)
    if np.any(partners >= lines) or np.any(partners[np.minimum(partners, lines - 1)] != ids):
        raise CertificateError("hamming-lines partners must pair up the lines")
    if np.any(sources >= lines):
        raise CertificateError("hamming-lines clone source isn't a vertex of the base graph")
    vertices = 256 * (ids // 256)[:, None] + HAMMING_LINES[ids % 256]
    first = ids[ids < partners]
    u = np.repeat(vertices[first], 4, axis=1).ravel()
    v = np.tile(vertices[partners[first]], 4).ravel()
    # Each clone is joined to the neighbors of its source in the base graph
    base_degrees = np.bincount(np.concatenate([u, v]), minlength=lines)
    order = np.argsort(np.concatenate([u, v]), kind="stable")
    base_neighbors = np.concatenate([v, u])[order]
    base_starts = np.concatenate([[0], np.cumsum(base_degrees)])
    clone_u = np.repeat(lines + np.arange(clones), base_degrees[sources])
    clone_v = np.concatenate([base_neighbors[base_starts[s]:base_starts[s + 1]] for s in sources] or [np.zeros(0, np.int64)])
    return count, np.concatenate([u, clone_u]), np.concatenate([v, clone_v])


# Cayley graphs of metacyclic groups, given by the group and connection set
# rather than by their edges: the most vertices the eccentricity scan below
# will hold a byte of state for, so about this many bytes of memory.
MAX_CAYLEY_VERTICES = 4_000_000_000
# Elements scanned at a time. The scan's temporaries are proportional to this
# rather than to the group, so it sets what the search costs beyond the byte
# per element: about 300 MB at a group of four billion. Larger chunks only
# save numpy calls, and buy little: 1 << 22 checked that group 13% faster but
# 1.2 GB larger. Memory is the scarcer of the two, since a witness has about
# an hour to be checked, so this errs towards the smaller working set.
CAYLEY_CHUNK = 1 << 19


def is_integer(value: Any) -> bool:
    """Whether a value read from YAML is an integer, not a bool, which Python
    counts as an int."""
    return isinstance(value, int) and not isinstance(value, bool)


def read_cayley_metacyclic(cert: Mapping[str, Any]) -> tuple[int, int, int, list[tuple[int, int]]]:
    """Read a cayley-metacyclic witness (see certificates/README.md) and check
    that it gives a group and a connection set for a simple undirected Cayley
    graph: returning M, N, r and the connection set.

    The group is Z_M (x)_r Z_N with [x, y] * [u, v] = [(x + u) mod M,
    (y r^u + v) mod N], which this requires r^M = 1 (mod N) for: nothing
    weaker makes the product associative once M is at least 2."""
    data = cert["witness"].get("data")
    if not isinstance(data, dict):
        raise CertificateError("cayley-metacyclic witness needs data: a mapping with M, N, r and connection_set")
    missing = [key for key in ["M", "N", "r", "connection_set"] if key not in data]
    if missing:
        raise CertificateError(f"cayley-metacyclic witness is missing {', '.join(missing)}")
    if not all(is_integer(data[key]) and data[key] >= 1 for key in ["M", "N"]):
        raise CertificateError("cayley-metacyclic M and N must be positive integers")
    M, N = data["M"], data["N"]
    if not is_integer(data["r"]) or not 0 <= data["r"] < N:
        raise CertificateError(f"cayley-metacyclic r must be an integer with 0 <= r < N = {N}")
    r = data["r"]
    # 1 % N rather than 1, so that the trivial N = 1 isn't rejected
    if pow(r, M, N) != 1 % N:
        raise CertificateError(f"cayley-metacyclic needs r^M = 1 (mod N) for a group, but {r}^{M} = {pow(r, M, N)} (mod {N})")
    elements = data["connection_set"]
    if not isinstance(elements, list) or not all(
        isinstance(s, list) and len(s) == 2 and all(is_integer(c) for c in s) for s in elements
    ):
        raise CertificateError("cayley-metacyclic connection_set must be a list of [x, y] pairs of integers")
    S = [(u, v) for u, v in elements]
    if any(not 0 <= u < M or not 0 <= v < N for u, v in S):
        raise CertificateError(f"cayley-metacyclic connection_set has an element outside Z_{M} x Z_{N}")
    if len(set(S)) != len(S):
        raise CertificateError("cayley-metacyclic connection_set repeats an element")
    if (0, 0) in S:
        raise CertificateError("cayley-metacyclic connection_set must not contain the identity, which would be a loop")
    # [u, v]^-1 = [-u, -v r^-u], so that [u, v] * [u, v]^-1 = [0, 0]
    inverses = {((-u) % M, (-v * pow(r, (-u) % M, N)) % N) for u, v in S}
    if inverses != set(S):
        raise CertificateError("cayley-metacyclic connection_set must be closed under inverses, so that the graph is undirected")
    return M, N, r, S


def cayley_metacyclic_eccentricity_at_most(M: int, N: int, r: int, S: list[tuple[int, int]], k: int) -> bool:
    """Check whether every element of Z_M (x)_r Z_N is within distance k of the
    identity in the Cayley graph on the connection set S.

    A Cayley graph is vertex-transitive, since left multiplication by any group
    element is an automorphism, so every vertex has the same eccentricity and
    the diameter is the eccentricity of the identity. One search therefore
    settles the diameter, and the edges are never needed: element [x, y] is
    numbered x N + y, and its neighbor along [u, v] is [(x + u) mod M,
    (y r^u + v) mod N], where r^u mod N is a constant of the generator.

    Breadth-first search by levels, scanning the elements a chunk at a time, so
    that the memory is one byte per element and a bounded working set rather
    than a frontier that can hold a large share of the group."""
    n = M * N
    if n > MAX_CAYLEY_VERTICES:
        raise CertificateError(
            f"cayley-metacyclic witness has {n} elements, more than the {MAX_CAYLEY_VERTICES} that can be searched here"
        )
    if k >= np.iinfo(np.uint8).max:
        raise CertificateError(f"cayley-metacyclic witness needs a diameter below {np.iinfo(np.uint8).max}")
    # The step below multiplies two residues mod N in int64, so refuse an N
    # whose square could overflow rather than search the wrong graph
    if N * N > np.iinfo(np.int64).max:
        raise CertificateError(f"cayley-metacyclic witness has N = {N}, too large to multiply residues in 64 bits")
    # Distance from the identity plus one, so that 0 means not yet reached
    seen = np.zeros(n, dtype=np.uint8)
    seen[0] = 1
    reached = 1
    steps = [(u, pow(r, u, N), v) for u, v in S]
    for level in range(1, k + 1):
        if reached == n:
            break
        for start in range(0, n, CAYLEY_CHUNK):
            front = np.flatnonzero(seen[start:min(start + CAYLEY_CHUNK, n)] == level)
            if not front.size:
                continue
            x, y = np.divmod(front.astype(np.int64) + start, N)
            for u, power, v in steps:
                # x + u is below 2M, so one conditional subtraction reduces it.
                # out is the same array as the input, so the elements the
                # condition skips keep x + u; a separate output would leave
                # them uninitialised.
                shifted = x + u
                np.subtract(shifted, M, out=shifted, where=shifted >= M)
                image = shifted * N + (y * power + v) % N
                # Only elements not yet reached: writing over an earlier level
                # would expand them again and overstate their distance.
                seen[image[seen[image] == 0]] = level + 1
        before, reached = reached, int(np.count_nonzero(seen))
        if reached == before:
            break
    return reached == n


# Cayley graphs of (Z_m x Z_p^D) : (Z_c x Z_n), given by the group and
# connection set. The search holds two bits per element, so this is about 8 GB
# of memory.
MAX_CAYLEY_AFFINE_VERTICES = 32_000_000_000
# The largest c n: the search takes Python-level steps for each element of
# Z_c x Z_n
MAX_CAYLEY_AFFINE_ACTIONS = 100_000
# The largest p, so that products of matrices mod p fit in 64 bits
MAX_CAYLEY_AFFINE_MODULUS = 1 << 20


class CayleyAffine(NamedTuple):
    """The group and connection set of a cayley-affine witness: see
    read_cayley_affine."""
    m: int
    r: int
    p: int
    D: int
    c: int
    n: int
    # actions[s][b] is the matrix M^s Z^b mod p
    actions: list[list[np.ndarray]]
    connection_set: list[tuple[int, tuple[int, ...], int, int]]

    @property
    def order(self) -> int:
        return self.m * self.p**self.D * self.c * self.n


def read_cayley_affine(cert: Mapping[str, Any]) -> CayleyAffine:
    """Read a cayley-affine witness (see certificates/README.md) and check that
    it gives a group and a connection set for a simple undirected Cayley graph.

    The elements are (x, f, s, b) in Z_m x Z_p^D x Z_c x Z_n, with
    (x, f, s, b) (X, F, S, B) = (x + r^b X, f + M^s Z^b F, s + S, b + B).
    With r^n = 1 (mod m), M^c = Z^n = I and M Z = Z M, this is the semidirect
    product for the action of Z_c x Z_n in which (s, b) multiplies Z_m by r^b
    and Z_p^D by M^s Z^b. p needn't be prime."""
    data = cert["witness"].get("data")
    keys = ["m", "r", "p", "c", "n", "M", "Z", "connection_set"]
    if not isinstance(data, dict):
        raise CertificateError(f"cayley-affine witness needs data: a mapping with {', '.join(keys)}")
    missing = [key for key in keys if key not in data]
    if missing:
        raise CertificateError(f"cayley-affine witness is missing {', '.join(missing)}")
    if not all(is_integer(data[key]) and data[key] >= 1 for key in ["m", "p", "c", "n"]):
        raise CertificateError("cayley-affine m, p, c and n must be positive integers")
    m, p, c, n = (data[key] for key in ["m", "p", "c", "n"])
    r = data["r"]
    if not is_integer(r) or not 0 <= r < m:
        raise CertificateError(f"cayley-affine r must be an integer with 0 <= r < m = {m}")
    if not 2 <= p <= MAX_CAYLEY_AFFINE_MODULUS:
        raise CertificateError(f"cayley-affine p must be from 2 to {MAX_CAYLEY_AFFINE_MODULUS}")
    if c * n > MAX_CAYLEY_AFFINE_ACTIONS:
        raise CertificateError(f"cayley-affine c n must be at most {MAX_CAYLEY_AFFINE_ACTIONS}")
    if not isinstance(data["M"], list) or not data["M"]:
        raise CertificateError("cayley-affine M must be a list of rows")
    D = len(data["M"])
    for key in ["M", "Z"]:
        rows = data[key]
        if not isinstance(rows, list) or len(rows) != D or not all(
            isinstance(row, list) and len(row) == D and all(is_integer(a) and 0 <= a < p for a in row) for row in rows
        ):
            raise CertificateError(f"cayley-affine {key} must be {D} rows of {D} integers from 0 to p - 1 = {p - 1}")
    order = m * p**D * c * n
    if order > MAX_CAYLEY_AFFINE_VERTICES:
        raise CertificateError(
            f"cayley-affine witness has {order} elements, more than the {MAX_CAYLEY_AFFINE_VERTICES} that can be searched here"
        )
    identity = np.eye(D, dtype=np.int64)
    M, Z = (np.array(data[key], dtype=np.int64) for key in ["M", "Z"])

    def powers(A: np.ndarray, count: int, name: str) -> list[np.ndarray]:
        """A^0 to A^(count-1), checking that A^count = I."""
        result = [identity]
        for _ in range(count):
            result.append(result[-1] @ A % p)
        if not np.array_equal(result.pop(), identity):
            raise CertificateError(f"cayley-affine needs {name} = I (mod p)")
        return result

    M_powers, Z_powers = powers(M, c, "M^c"), powers(Z, n, "Z^n")
    if not np.array_equal(M @ Z % p, Z @ M % p):
        raise CertificateError("cayley-affine needs M Z = Z M (mod p)")
    # 1 % m rather than 1, so that the trivial m = 1 isn't rejected
    if pow(r, n, m) != 1 % m:
        raise CertificateError(f"cayley-affine needs r^n = 1 (mod m), but {r}^{n} = {pow(r, n, m)} (mod {m})")
    actions = [[Ms @ Zb % p for Zb in Z_powers] for Ms in M_powers]

    elements = data["connection_set"]
    moduli = [m, *[p] * D, c, n]
    if not isinstance(elements, list) or not all(
        isinstance(g, list) and len(g) == D + 3 and all(is_integer(a) and 0 <= a < q for a, q in zip(g, moduli))
        for g in elements
    ):
        raise CertificateError(
            f"cayley-affine connection_set must be a list of [x, f_1, ..., f_{D}, s, b], each reduced modulo {moduli}"
        )
    S = [(g[0], tuple(g[1:-2]), g[-2], g[-1]) for g in elements]
    if len(set(S)) != len(S):
        raise CertificateError("cayley-affine connection_set repeats an element")
    if (0, (0,) * D, 0, 0) in S:
        raise CertificateError("cayley-affine connection_set must not contain the identity, which would be a loop")
    inverses = set()
    for x, f, s, b in S:
        s, b = -s % c, -b % n
        inverses.add((-x * pow(r, b, m) % m, tuple((-actions[s][b] @ np.array(f) % p).tolist()), s, b))
    if inverses != set(S):
        raise CertificateError("cayley-affine connection_set must be closed under inverses, so that the graph is undirected")
    return CayleyAffine(m, r, p, D, c, n, actions, S)


def or_rotated(out: np.ndarray, rows: np.ndarray, t: int, m: int) -> None:
    """For each row, a set of residues mod m as a bitmap in 64-bit words, OR
    the set {x : x + t in the row} into the same row of out. This can set bits
    from m on in the last word, which the caller has to clear."""
    words = rows.shape[1]

    def split(shift: int) -> tuple[int, np.uint64, np.uint64]:
        return shift // 64, np.uint64(shift % 64), np.uint64(64 - shift % 64)

    # Bits t to m - 1 move down to 0
    skip, low, high = split(t)
    out[:, :words - skip] |= rows[:, skip:] >> low
    if low:
        out[:, :words - skip - 1] |= rows[:, skip + 1:] << high
    # Bits 0 to t - 1 move up to m - t. At t = 0 there are none
    if t:
        skip, low, high = split(m - t)
        out[:, skip:] |= rows[:, :words - skip] << low
        if low:
            out[:, skip + 1:] |= rows[:, :words - skip - 1] >> high


def cayley_affine_ball_sizes(group: CayleyAffine, k: int) -> list[int]:
    """The number of elements within distance 0, 1, 2, ... of the identity, up
    to distance k or until that is the whole group or stops growing. The graph
    has diameter at most k exactly when the last is the order of the group,
    since a Cayley graph is vertex-transitive.

    The ball of radius j + 1 is the ball of radius j along with every g that
    has g h in it for some h in the connection set, which is closed under
    inverses. For g = (x, f, s, b) and h = (X, F, S, B), g h is
    (x + r^b X, f + M^s Z^b F, s + S, b + B). So with s, b and h fixed, x is
    shifted by a constant and f by a constant, and if each ball is kept as one
    bitmap of Z_m for each f, s and b, this is a cyclic shift of whole bitmaps,
    64 elements at a time."""
    m, r, p, D, c, n, actions, S = group
    # The vectors f, in the order of their rows
    f_moduli = p ** np.arange(D, dtype=np.int64)
    vectors = np.arange(p**D, dtype=np.int64)[:, None] // f_moduli % p
    ball = np.zeros((c, n, p**D, (m + 63) // 64), dtype=np.uint64)
    ball[0, 0, 0, 0] = 1
    larger = np.empty_like(ball)
    last_word = np.uint64((1 << ((m - 1) % 64 + 1)) - 1)

    def fill(block: tuple[int, int]) -> int:
        """Fill in larger[s, b] from ball, returning its size."""
        s, b = block
        out = larger[s, b]
        out[:] = ball[s, b]
        for X, F, S_, B in S:
            rows = ball[(s + S_) % c, (b + B) % n]
            shift = actions[s][b] @ np.array(F, dtype=np.int64) % p
            if shift.any():
                rows = rows[(vectors + shift) % p @ f_moduli]
            or_rotated(out, rows, pow(r, b, m) * X % m, m)
        out[:, -1] &= last_word
        return int(np.bitwise_count(out).sum())

    sizes = [1]
    # Each block is written by one thread, and ball only read, so the blocks
    # can be filled in any order. numpy releases the GIL for most of the work.
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        while len(sizes) <= k and sizes[-1] < group.order:
            size = sum(pool.map(fill, itertools.product(range(c), range(n))))
            ball, larger = larger, ball
            if size == sizes[-1]:
                break
            sizes.append(size)
    return sizes


# Coset graphs of PSL(2,p) and PGL(2,p), given by a small subgroup and an
# involution rather than by their edges.
# The largest prime: matrix entries are multiplied in int64, and a normalized
# matrix is packed into one int64 below p^3 + p^2.
MAX_COSET_PRIME = 1 << 20
# The largest subgroup listed
MAX_COSET_SUBGROUP = 1000
# The most neighbors, counted from each vertex at one distance, that the search
# holds at a time. They take 8 bytes each, twice while they are put together,
# so this keeps it to about 4 GB.
MAX_COSET_LAYER = 150_000_000
# The most passes over the last distance. A graph that needs more is refused if
# these find no cycle. With that many vertices, a graph of the given girth is
# expected to have one in the first pass, though that isn't certain.
MAX_COSET_PASSES = 4
# Vertices expanded at a time
COSET_CHUNK = 1 << 18


class CosetGraph:
    """The coset graph of a coset-pgl2 witness (see certificates/README.md).

    Matrices are 2x2 over F_p up to scalars, and [a, b, c, d] acts on the
    projective line by z -> (a z + b)/(c z + d), with infinity written p. A is
    a finite group of them and T an involution outside A. The group G is
    PSL(2,p) if all of these have square determinants, and PGL(2,p) otherwise.
    The vertices are the cosets g A of A in G, and g A is joined to g a T A for
    a in A.

    This is a simple undirected graph: T is outside A, so there are no loops,
    and T^2 = 1 makes the relation symmetric. Its degree is the number of
    cosets of A in A T A. Left multiplication by G is transitive on the
    vertices and preserves the edges, so every vertex sees the same
    distances. None of this needs A and T to generate G: if they don't, the
    graph is a union of copies of a smaller one, with the same degree and
    girth and still |G|/|A| vertices."""

    def __init__(self, p: int, generators: list[tuple[int, ...]], T: tuple[int, ...]) -> None:
        self.p = p
        self.T = self.normalize(T)
        one = (1, 0, 0, 1)
        if self.multiply(self.T, self.T) != one or self.T == one:
            raise CertificateError("coset-pgl2 T must be an involution, up to scalars")
        gens = sorted({self.normalize(g) for g in generators})
        elements, members = [one], {one}
        for x in elements:
            for g in gens:
                y = self.multiply(x, g)
                if y not in members:
                    if len(elements) >= MAX_COSET_SUBGROUP:
                        raise CertificateError(f"coset-pgl2 A has more than {MAX_COSET_SUBGROUP} elements")
                    members.add(y)
                    elements.append(y)
        if self.T in members:
            raise CertificateError("coset-pgl2 T must not be in A, which would be a loop")
        self.order_A = len(elements)
        squares = all(self.is_square(m[0] * m[3] - m[1] * m[2]) for m in [*gens, self.T])
        self.n = p * (p * p - 1) // (2 if squares else 1) // self.order_A

        # For the name of a coset: for each point w, an element of A taking the
        # least point r of w's orbit to w, and the stabilizer of r in A.
        self.inverse = np.array([0] + [pow(x, -1, p) for x in range(1, p)], dtype=np.int64)
        self.to_point = np.zeros((p + 1, 4), dtype=np.int64)
        self.orbit = np.full(p + 1, -1, dtype=np.int64)
        self.stabilizers: dict[int, list[tuple[int, ...]]] = {}
        for r in range(p + 1):
            if self.orbit[r] >= 0:
                continue
            for a in elements:
                w = self.act(a, r)
                if self.orbit[w] < 0:
                    self.orbit[w] = r
                    self.to_point[w] = a
            stabilizer = [a for a in elements if self.act(a, r) == r]
            if len(stabilizer) > 1:
                self.stabilizers[r] = stabilizer

        # The neighbors of g A are g s A, for one s in each coset in A T A
        steps = [self.multiply(a, self.T) for a in elements]
        _, first = np.unique(self.name(np.array(steps, dtype=np.int64)), return_index=True)
        self.steps = np.array(steps, dtype=np.int64)[first]
        self.degree = len(first)

    def normalize(self, m: tuple[int, ...]) -> tuple[int, ...]:
        """The multiple of a matrix whose first nonzero entry is 1."""
        m = tuple(x % self.p for x in m)
        if (m[0] * m[3] - m[1] * m[2]) % self.p == 0:
            raise CertificateError(f"coset-pgl2 matrix {list(m)} is singular mod {self.p}")
        scale = pow(m[0] or m[1], -1, self.p)
        return tuple(x * scale % self.p for x in m)

    def multiply(self, m: tuple[int, ...], n: tuple[int, ...]) -> tuple[int, ...]:
        (a, b, c, d), (e, f, g, h) = m, n
        return self.normalize((a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h))

    def act(self, m: tuple[int, ...], z: int) -> int:
        a, b, c, d = m
        top, bottom = (a, c) if z == self.p else (a * z + b, c * z + d)
        return top * pow(bottom, -1, self.p) % self.p if bottom % self.p else self.p

    def is_square(self, x: int) -> bool:
        return pow(x, (self.p - 1) // 2, self.p) == 1

    def products(self, m: np.ndarray, n: np.ndarray) -> np.ndarray:
        """Products of two arrays of matrices (broadcast), as entries mod p."""
        a, b, c, d = np.moveaxis(m, -1, 0)
        e, f, g, h = np.moveaxis(n, -1, 0)
        return np.stack([a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h], axis=-1) % self.p

    def pack(self, m: np.ndarray) -> np.ndarray:
        """One integer for each matrix up to scalars: with the first nonzero
        entry scaled to 1, b p^2 + c p + d if a = 1, and p^3 + c p + d if a = 0
        and b = 1."""
        p = self.p
        scale = self.inverse[np.where(m[..., 0] != 0, m[..., 0], m[..., 1])]
        b, c, d = (m[..., i] * scale % p for i in (1, 2, 3))
        return np.where(m[..., 0] != 0, b * p, p * p) * p + c * p + d

    def unpack(self, names: np.ndarray) -> np.ndarray:
        p = self.p
        high, d = np.divmod(names, p)
        b, c = np.divmod(high, p)
        zero = b == p  # a = 0 and b = 1
        return np.stack([np.where(zero, 0, 1), np.where(zero, 1, b), c, d], axis=-1)

    def name(self, g: np.ndarray) -> np.ndarray:
        """The same integer for two matrices g exactly when they are in the same
        coset g A.

        Let w = g^-1(infinity). The elements h of g A with h(r) = infinity, for
        r the least point of the orbit of w, are g a s with a the element of A
        chosen to take r to w, and s in the stabilizer of r. They depend only on
        the coset, so the least of their packed matrices names it."""
        c, d = g[..., 2], g[..., 3]
        w = np.where(c != 0, (self.p - d) * self.inverse[c] % self.p, self.p)
        h = self.products(g, self.to_point[w])
        names = self.pack(h)
        for r, stabilizer in self.stabilizers.items():
            where = np.nonzero(self.orbit[w] == r)
            if where[0].size:
                least, special = names[where], h[where]
                for s in stabilizer:
                    least = np.minimum(least, self.pack(self.products(special, np.array(s, dtype=np.int64))))
                names[where] = least
        return names


def is_prime(p: int) -> bool:
    return p > 1 and all(p % q for q in range(2, int(p**0.5) + 1))


def read_coset_graph(cert: Mapping[str, Any]) -> tuple[CosetGraph, bool]:
    """Read a coset-pgl2 witness: the graph, and whether the witness is its
    bipartite double cover."""
    data = cert["witness"].get("data")
    if not isinstance(data, dict):
        raise CertificateError("coset-pgl2 witness needs data: a mapping with p, A and T")
    if not {"p", "A", "T"} <= set(data) <= {"p", "A", "T", "double_cover"}:
        raise CertificateError("coset-pgl2 data must have p, A and T, and can have double_cover")
    p, A, T, cover = data["p"], data["A"], data["T"], data.get("double_cover", False)
    if not is_integer(p) or not 3 <= p <= MAX_COSET_PRIME or not is_prime(p):
        raise CertificateError(f"coset-pgl2 p must be an odd prime up to {MAX_COSET_PRIME}")
    if not isinstance(A, list) or not A or not all(
        isinstance(m, list) and len(m) == 4 and all(is_integer(x) and 0 <= x < p for x in m) for m in [*A, T]
    ):
        raise CertificateError("coset-pgl2 needs A, a list of matrices, and T, a matrix: each [a, b, c, d] with entries from 0 to p - 1")
    if not isinstance(cover, bool):
        raise CertificateError("coset-pgl2 double_cover must be true or false")
    return CosetGraph(p, [tuple(m) for m in A], tuple(T)), cover


def check_coset_graph_girth(graph: CosetGraph, g: int, cover: bool = False) -> None:
    """Check that a coset graph, or its bipartite double cover, has girth
    exactly g. Raises an error that says what was found otherwise.

    One breadth-first search is enough, as the graph is vertex-transitive. (So
    is its double cover: the exchange of the two copies is an automorphism.) As
    long as no cycle has been found, each vertex at distance d has one neighbor
    at distance d - 1. A neighbor at distance d closes a cycle of length
    2d + 1, and a vertex at distance d + 1 with two neighbors at distance d one
    of length 2d + 2. In the double cover, a vertex is a vertex of the graph
    and a side, which is the parity of its distance, so there are no neighbors
    at the same distance.

    For even g, the vertices at the last distance are only compared with each
    other, so if there are too many to hold, they are taken in several passes,
    each for the names with one remainder. The first pass to find two the same
    ends the search. For odd g, they aren't needed."""
    before, layer = np.zeros(0, dtype=np.int64), graph.name(np.array([[1, 0, 0, 1]], dtype=np.int64))
    for d in range((g + 1) // 2):
        last = 2 * d + 1 == g
        passes = 1 if last else -(-layer.size * graph.degree // MAX_COSET_LAYER)
        if passes > 1 and 2 * d + 2 < g:
            raise CertificateError(f"coset-pgl2 witness has too many vertices at distance {d + 1} to search here")
        for remainder in range(min(passes, MAX_COSET_PASSES)):
            pieces, following, parents = [], None, 0
            for start in range(0, layer.size, COSET_CHUNK):
                matrices = graph.unpack(layer[start:start + COSET_CHUNK])
                names = graph.name(graph.products(matrices[:, None], graph.steps[None])).ravel()
                names.sort()
                if not cover and remainder == 0 and contains_any(layer, names).any():
                    return check_exact_girth(2 * d + 1, g)
                back = contains_any(before, names)
                parents += int(np.count_nonzero(back))
                if not last:
                    pieces.append(names[~back & (names % passes == remainder)])
            if d and parents != layer.size:
                raise CertificateError("coset-pgl2 search went wrong: a vertex doesn't have one neighbor nearer the start")
            if last:
                break
            following = np.concatenate(pieces)
            following.sort()
            if np.any(following[1:] == following[:-1]):
                return check_exact_girth(2 * d + 2, g)
        if passes > MAX_COSET_PASSES:
            raise CertificateError(f"coset-pgl2 search found no cycle of length {g} in {MAX_COSET_PASSES} of {passes} passes")
        before, layer = layer, following
    raise CertificateError(f"Graph has girth more than {g}")


def contains_any(sorted_values: np.ndarray, values: np.ndarray) -> np.ndarray:
    """For each of values, whether it's in the sorted array."""
    if not sorted_values.size:
        return np.zeros(values.shape, dtype=bool)
    at = np.searchsorted(sorted_values, values)
    at[at == sorted_values.size] = 0
    return sorted_values[at] == values


def check_exact_girth(found: int, g: int) -> None:
    if found != g:
        raise CertificateError(f"Graph has girth {found}, not {g}")
