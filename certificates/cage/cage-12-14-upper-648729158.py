#!/usr/bin/env python3
"""A 12-regular graph of girth 14 on 648729158 vertices: an arc-transitive coset graph of PGL(2,3389).

The construction (Cos(G; A, A T A) for PSL and PGL(2,p)), the way the cosets are numbered and most of this program are
calderaprime's, from cage-10-13-upper-91298647.py in this folder.  New here: the group A, the matrices, 64-bit vertex
numbers, and the use of every processor.

Matrices are 2x2 over F_3389 up to scalars; [a,b;c,d] acts on the projective line (the points 0..p-1 and infinity,
written p = 3389) by z -> (az+b)/(cz+d), and the product M N means N first, then M.  X = [1,2749;3335,1601] and
Y = [1,1979;3187,3388] generate a subgroup A isomorphic to the alternating group A5.  T = [1,1522;3266,3388] is an
involution outside A, and A meets T A T in a subgroup of order 5.  G = <X, Y, T> is PGL(2,3389), of order
38923749480.  The graph is bipartite: T is not in PSL(2,3389), A is.

Vertices: the 648729158 = |G| / 60 cosets g A.  Edges: g A is joined to g a T A for a in A, which gives
60 / 5 = 12 neighbours.  Automorphisms: left multiplication by U = [1,88;2930,617], an element of A of
order 5, and by T.  U and T generate G by Dickson's list of the subgroups of PGL(2,p): <U, T> is not in a Borel
subgroup (U and T have no common fixed point on the line), nor in the normaliser of a torus (T does not normalise <U>),
nor in A4, S4 or A5, whose elements have order at most 5 (U T has order 3388).  So G is transitive on the vertices.

How the cosets are numbered (no table of cosets is kept).  B is the stabiliser of the point infinity in G: the maps
z -> alpha z + beta with alpha in F_p^* for PGL(2,p), or a nonzero square for PSL(2,p).  For each orbit O_i of A on the
projective line, with least point r_i, s_i is a fixed element of PSL(2,p) with s_i(r_i) = infinity.  For a coset g A, let
w = g^-1(infinity), i the orbit of w and a an element of A with a(r_i) = w; then b = g a s_i^-1 fixes infinity, so
g A = b s_i A, and b is determined up to right multiplication by C_i = B meet s_i A s_i^-1, the conjugate of the
stabiliser of r_i in A (trivial on the orbits of size |A|).  The coset's number is OFF[i] + p * (rank of the class of
alpha) + beta', with (alpha', beta') the representative of b C_i whose alpha' is least.  Only tables of size about p are
kept.  The generator checks that the numbering takes n values, that it gives back each vertex from its representative
b s_i, and that each vertex has K distinct neighbours, none itself.

Output: the sparse6 line, then two automorphisms (left multiplication by U and by T) as vertex permutations, one per
line, in decimal.  Uses numpy only, and works in chunks of vertices, on every processor."""
import mmap
import multiprocessing
import os
import sys
from functools import partial
from math import gcd

import numpy as np

P = 3389
GROUP = "PGL"
X = (1, 2749, 3335, 1601)
Y = (1, 1979, 3187, 3388)
T = (1, 1522, 3266, 3388)
U = (1, 88, 2930, 617)
ORDER_A = 60
K = 12
N_EXPECTED = 648729158
AUTS = (U, T)
INF = P
CHUNK = 1 << 13
WORKERS = os.cpu_count() or 1  # the output is the same for any number
FORK = multiprocessing.get_context("fork")
TB = STEPS = SEEN = None  # the tables, the K steps and the images seen, for the worker processes
INV = np.zeros(P, dtype=np.int32)
INV[1:] = [pow(i, P - 2, P) for i in range(1, P)]


def norm(m):
    """The representative of a matrix (a tuple) whose first nonzero entry is 1."""
    v = pow(next(e for e in m if e % P), P - 2, P)
    return tuple(e * v % P for e in m)


def mul1(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return norm(((a * e + b * g) % P, (a * f + b * h) % P, (c * e + d * g) % P, (c * f + d * h) % P))


def inv1(m):
    a, b, c, d = m
    return norm((d, -b % P, -c % P, a))


def act1(m, z):
    a, b, c, d = m
    num, den = (a, c) if z == INF else ((a * z + b) % P, (c * z + d) % P)
    return INF if den == 0 else num * pow(den, P - 2, P) % P


def is_square(x):
    return pow(x % P, (P - 1) // 2, P) == 1


def det(m):
    a, b, c, d = m
    return (a * d - b * c) % P


def setup():
    """The tables of the numbering, the K steps (the cosets a T A, a in A, as matrices) and the representatives s_i."""
    one = (1, 0, 0, 1)
    group = [one]
    for g in group:
        for s in (X, Y):
            h = mul1(g, norm(s))
            if h not in group:
                group.append(h)
    assert len(group) == ORDER_A, "A has the wrong order"
    assert norm(U) in group, "U is not in A"
    in_psl = [is_square(det(m)) for m in (X, Y, T)]
    assert in_psl[0] and in_psl[1], "A is not in PSL(2,p)"
    assert in_psl[2] == (GROUP == "PSL"), "T is not where GROUP says"
    alphas = [a for a in range(1, P) if GROUP == "PGL" or is_square(a)]
    orbit_of = [-1] * (P + 1)
    reps = []
    for z in range(P + 1):
        if orbit_of[z] < 0:
            for g in group:
                orbit_of[act1(g, z)] = len(reps)
            reps.append(z)
    s = [one if r == INF else norm((0, P - 1, 1, -r % P)) for r in reps]
    m_table = np.zeros((P + 1, 4), dtype=np.int64)
    for w in range(P + 1):
        i = orbit_of[w]
        a = next(g for g in group if act1(g, reps[i]) == w)
        m_table[w] = mul1(a, inv1(s[i]))
    off, canon, coff = [0], [], [0]
    rank = np.full((len(reps), P), -1, dtype=np.int64)
    shift = np.zeros((len(reps), P), dtype=np.int64)
    for i, r in enumerate(reps):
        cs = []
        for g in group:
            if act1(g, r) == r:
                c = mul1(mul1(s[i], g), inv1(s[i]))
                assert c[2] == 0, "a stabiliser does not fix infinity after conjugation"
                cs.append((c[0] * INV[c[3]] % P, c[1] * INV[c[3]] % P))
        best = {}
        for a in alphas:
            best[a] = min((a * z % P, a * c % P) for z, c in cs)
        classes = sorted({b[0] for b in best.values()})
        where = {a: j for j, a in enumerate(classes)}
        for a in alphas:
            rank[i, a] = where[best[a][0]]
            shift[i, a] = best[a][1]
        canon.extend(classes)
        coff.append(len(canon))
        off.append(off[-1] + len(classes) * P)
    assert off[-1] == N_EXPECTED, f"the numbering has {off[-1]} values"
    # Matrix entries and their products are less than 2 p^2, so int32 holds them; vertex numbers need int64.
    i32 = np.int32
    tables = {
        "M0": m_table[:, 0].astype(i32), "M1": m_table[:, 1].astype(i32),
        "M2": m_table[:, 2].astype(i32), "M3": m_table[:, 3].astype(i32),
        "ORBP": np.array(orbit_of, dtype=np.int64) * P,
        "OFFW": np.array([off[i] for i in orbit_of], dtype=np.int64),
        "RANK": rank.ravel(),
        "SHIFT": shift.ravel().astype(i32),
        "OFF": np.array(off, dtype=np.int64),
        "COFF": np.array(coff, dtype=np.int64),
        "CANON": np.array(canon, dtype=i32),
        "S": np.array(s, dtype=i32),
    }
    steps, seen = [], set()
    for g in group:
        st = mul1(g, norm(T))
        v = int(index(tables, *(np.array([e], dtype=i32) for e in st), check=True)[0])
        if v not in seen:
            seen.add(v)
            steps.append(st)
    assert len(steps) == K, f"{len(steps)} neighbours, not {K}"
    assert int(index(tables, *(np.array([e], dtype=i32) for e in one), check=True)[0]) not in seen, "a loop"
    return tables, np.array(steps, dtype=i32)


def index(tb, g0, g1, g2, g3, check=False):
    """The numbers of the cosets g A, for matrices g given by four int32 arrays of entries."""
    w = np.where(g2 == 0, INF, (P - g3) * INV[g2] % P)
    m0, m1, m2, m3 = tb["M0"][w], tb["M1"][w], tb["M2"][w], tb["M3"][w]
    if check:
        assert not np.any((g2 * m0 + g3 * m2) % P), "b does not fix infinity"
    b0 = (g0 * m0 + g1 * m2) % P
    b1 = (g0 * m1 + g1 * m3) % P
    iv = INV[(g2 * m1 + g3 * m3) % P]
    alpha = b0 * iv % P
    f = tb["ORBP"][w] + alpha
    r = tb["RANK"][f]
    assert np.all(r >= 0), "alpha not in B"
    return tb["OFFW"][w] + r * P + (b1 * iv + tb["SHIFT"][f]) % P


def representative(tb, v):
    """A matrix b s_i of the coset numbered v (an int64 array), as four int32 arrays."""
    i = np.searchsorted(tb["OFF"], v, side="right") - 1
    rest = v - tb["OFF"][i]
    alpha = tb["CANON"][tb["COFF"][i] + rest // P]
    beta = (rest % P).astype(np.int32)
    s = tb["S"][i]
    return ((alpha * s[:, 0] + beta * s[:, 2]) % P, (alpha * s[:, 1] + beta * s[:, 3]) % P, s[:, 2].copy(), s[:, 3].copy())


def left(m, g):
    """m g for a fixed matrix m (a tuple) and matrices g (four arrays)."""
    a, b, c, d = m
    return ((a * g[0] + b * g[2]) % P, (a * g[1] + b * g[3]) % P, (c * g[0] + d * g[2]) % P, (c * g[1] + d * g[3]) % P)


def neighbours(tb, g, steps):
    """The numbers of the cosets g s A for the K steps s, as an array (vertices, K)."""
    s0, s1, s2, s3 = (steps[None, :, j] for j in range(4))
    g0, g1, g2, g3 = (x[:, None] for x in g)
    prod = ((g0 * s0 + g1 * s2) % P, (g0 * s1 + g1 * s3) % P, (g2 * s0 + g3 * s2) % P, (g2 * s1 + g3 * s3) % P)
    return index(tb, *(x.ravel() for x in prod)).reshape(-1, K)


def encode_header(n):
    head = bytearray(b":")
    if n < 63:
        head.append(63 + n)
    elif n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    return bytes(head)


class Packer:
    """Writes sparse6 units, each of L = 1 + width bits, as characters: whole groups of G units (G L bits, a multiple
    of 6) at a time, keeping the rest for the next call."""

    def __init__(self, width, out):
        self.L = width + 1
        self.G = 6 // gcd(self.L, 6)
        self.C = self.G * self.L // 6
        self.out = out
        self.rest = np.zeros(0, dtype=np.int64)
        plan = []
        for c in range(self.C):
            q, o = divmod(6 * c, self.L)
            plan.append((q, o))
        self.plan = plan

    def write(self, units):
        units = np.concatenate([self.rest, units])
        whole = len(units) // self.G * self.G
        self.rest = units[whole:]
        u = units[:whole].reshape(-1, self.G)
        L = self.L
        chars = np.empty((len(u), self.C), dtype=np.uint8)
        for c, (q, o) in enumerate(self.plan):
            if o + 6 <= L:
                col = u[:, q] >> (L - o - 6)
            else:
                col = (u[:, q] << (o + 6 - L)) | (u[:, q + 1] >> (2 * L - o - 6))
            chars[:, c] = (col & 63) + 63
        self.out.write(chars.tobytes())

    def finish(self):
        bits = []
        for x in self.rest.tolist():
            bits.extend((x >> (self.L - 1 - j)) & 1 for j in range(self.L))
        bits.extend([1] * (-len(bits) % 6))
        self.out.write(bytes(63 + int("".join(map(str, bits[j:j + 6])), 2) for j in range(0, len(bits), 6)))
        self.out.write(b"\n")


def lower_edges(v0):
    """For the vertices from v0 on, CHUNK of them: the first one with a smaller neighbour, those neighbours, the sparse6
    units of the later ones, the last one, and the number of edges."""
    n, top = N_EXPECTED, 1 << max(1, (N_EXPECTED - 1).bit_length())
    v = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
    g = representative(TB, v)
    assert np.array_equal(index(TB, *g, check=True), v), "the numbering does not give back a vertex"
    nb = np.sort(neighbours(TB, g, STEPS), axis=1).astype(np.int64)
    assert np.all(nb[:, 1:] != nb[:, :-1]) and np.all(nb != v[:, None]), "not a simple graph"
    lower = nb < v[:, None]
    has = lower.any(axis=1)
    vs, nb, lower = v[has], nb[has], lower[has]
    if not len(vs):
        return None
    jump = vs[1:] > vs[:-1] + 1
    rec = np.full((len(vs) - 1, K + 1), -1, dtype=np.int64)
    rec[jump, 0] = top | vs[1:][jump]
    rec[:, 1:] = np.where(lower[1:], nb[1:], -1)
    rec[~jump, 1] |= top
    rec = rec.ravel()
    return int(vs[0]), nb[0][lower[0]], rec[rec >= 0], int(vs[-1]), int(lower.sum())


def in_order(pool, work):
    """work(v0) for each chunk, in order, a bounded number at a time."""
    starts = range(0, N_EXPECTED, CHUNK)
    step = 64 * WORKERS
    for i in range(0, len(starts), step):
        yield from pool.map(work, starts[i:i + step], chunksize=8)


def write_graph(pool, out):
    n = N_EXPECTED
    width = max(1, (n - 1).bit_length())
    top = 1 << width
    out.write(encode_header(n))
    packer = Packer(width, out)
    last = edges = 0
    for found in in_order(pool, lower_edges):
        if found is None:
            continue
        v, nb, units, end, count = found
        if v > last + 1:
            nb = np.concatenate([[top | v], nb])
        else:
            nb[0] |= top
        packer.write(np.concatenate([nb, units]))
        last = end
        edges += count
    packer.finish()
    assert 2 * edges == K * n, "not K-regular"


PAIRS = np.array([[48 + i // 10, 48 + i % 10] for i in range(100)], dtype=np.uint8)


def decimal(values, digits):
    """The numbers (nonnegative, fewer than 10**digits) in decimal, each followed by a space."""
    width = digits + digits % 2
    d = np.empty((len(values), width + 1), dtype=np.uint8)
    x = values.copy()
    for j in range(width - 2, -1, -2):
        d[:, j:j + 2] = PAIRS[x % 100]
        x //= 100
    d[:, width] = 32
    length = np.ones(len(values), dtype=np.int32)
    for e in range(1, digits):
        length += values >= 10 ** e
    keep = np.arange(width + 1)[None, :] >= (width - length)[:, None]
    return d[keep].tobytes()


def images(m, v0):
    """The images of the vertices from v0 on, CHUNK of them, in decimal; marks them in SEEN."""
    n = N_EXPECTED
    v = np.arange(v0, min(n, v0 + CHUNK), dtype=np.int64)
    image = index(TB, *left(m, representative(TB, v)))
    SEEN[image] = 1
    text = decimal(image, len(str(n - 1)))
    return text if v0 + CHUNK < n else text[:-1]


def main():
    global TB, STEPS, SEEN
    TB, STEPS = setup()
    out = sys.stdout.buffer
    with FORK.Pool(WORKERS) as pool:
        write_graph(pool, out)
    for m in AUTS:
        SEEN = np.frombuffer(mmap.mmap(-1, N_EXPECTED), dtype=np.uint8)  # shared with the workers
        with FORK.Pool(WORKERS) as pool:
            for text in in_order(pool, partial(images, norm(m))):
                out.write(text)
        out.write(b"\n")
        assert SEEN.all(), "not a permutation"
    out.flush()


if __name__ == "__main__":
    main()
