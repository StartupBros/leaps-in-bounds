"""Class-cycle graph of girth 9 on the part of the split Cayley hexagon H(q) opposite a
flag, q an odd prime (agent hexodd, 2026-12-19).

Coordinates (Van Maldeghem; De Kaey-Offer-Van Maldeghem, Innov. Incidence Geom. 4 (2006),
restricted to F_q): points (a,l,a1,l1,x), lines [k,b,k1,b1,y], all in F_q, incident iff
    x  = k a + b
    a1 = k a^2 + b1 + 2 a b
    l  = -k a^3 + y - 3 a^2 b - 3 a b1
    l1 = k^2 a^3 + k1 + 3 a b^2 + 3 k a^2 b - 3 a1 x - k l.
This is the incidence graph of H(q) on the points opposite a point p and the lines opposite
a line L through p: q-regular, girth 12, 2q^5 vertices.  Each point lost one line,
[a,l,a1,l1]; the q points sharing it (all x) form a point class.  Each line lost one point,
(k,b,k1,b1); the q lines sharing it (all y) form a line class.

Added: on the point class (a,l,a1,l1) the q-cycle x ~ x + CSHIFT[a]; on the line class
(k,b,k1,b1) the q-cycle y ~ y + DSHIFT[b].  Degree q + 2, girth 9 (proof in the notes).

Output: sparse6 on the first line, then automorphisms (one per line): the coordinate maps
T_k(1), T_l(1), T_l1(1), T_a1(1) (root elations of G_2(q) fixing the flag), which act on
the class coordinates x, y by translations and preserve CSHIFT[a] and DSHIFT[b].

CUT COVER: this file prints a 13-regular graph of girth 10 made from that graph (added 2026-12-30 by Claude Opus 5.6, an AI agent):
its bipartite double cover, on the vertices v and v + N, after one edge of the graph and all neighbours of its two ends have
been deleted, with the two copies of each vertex that lost a neighbour joined.  See cut_cover below.  Two automorphisms follow
the sparse6 line: T_k(1), of order 11, and the exchange of the two sides.
"""
import sys
import numpy as np

# ---- constants (filled per certificate) ----
Q = 11
CSHIFT = [10, 10, 5, 1, 10, 9, 6, 6, 5, 9, 5]
DSHIFT = [1, 7, 2, 5, 10, 4, 2, 8, 4, 9, 3]
DROP_A = ()
DROP_K = ()
# --------------------------------------------


def field_tables(order):
    prime, degree, low_terms = {
        5: (5, 1, 0), 7: (7, 1, 0), 8: (2, 3, 3), 9: (3, 2, 1), 11: (11, 1, 0),
        13: (13, 1, 0), 16: (2, 4, 3), 17: (17, 1, 0), 19: (19, 1, 0)}[order]
    digits = [[(x // prime**i) % prime for i in range(degree)] for x in range(order)]

    def encode(cs):
        return sum((c % prime) * prime**i for i, c in enumerate(cs))

    def multiply(left, right):
        cs = [0] * (2 * degree - 1)
        for i, x in enumerate(digits[left]):
            for j, y in enumerate(digits[right]):
                cs[i + j] += x * y
        for i in range(len(cs) - 1, degree - 1, -1):
            for j, c in enumerate(digits[low_terms]):
                cs[i - degree + j] -= cs[i] * c
        return encode(cs[:degree])
    add = np.array([[encode([u + v for u, v in zip(x, y)]) for y in digits] for x in digits], dtype=np.int64)
    mul = np.array([[multiply(x, y) for y in range(order)] for x in range(order)], dtype=np.int64)
    neg = np.array([list(row).index(0) for row in add], dtype=np.int64)
    inv = np.array([0] + [list(row).index(1) for row in mul[1:]], dtype=np.int64)
    return prime, add, mul, neg, inv


P, ADD, MUL, NEG, INV = field_tables(Q)


def A(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = ADD[r, x]
    return r


def M(*xs):
    r = xs[0]
    for x in xs[1:]:
        r = MUL[r, x]
    return r


def S(x, y):
    return ADD[x, NEG[y]]


def C(m):
    """the integer m as a field element"""
    return int(m % P)


def C_(m, x):
    return MUL[C(m), x]


KEEP_A = [v for v in range(Q) if v not in DROP_A]
KEEP_K = [v for v in range(Q) if v not in DROP_K]
RANK_A = -np.ones(Q, dtype=np.int64)
RANK_A[KEEP_A] = np.arange(len(KEEP_A))
RANK_K = -np.ones(Q, dtype=np.int64)
RANK_K[KEEP_K] = np.arange(len(KEEP_K))
NPTS = len(KEEP_A) * Q**4
NLNS = len(KEEP_K) * Q**4
N = NPTS + NLNS


def point_coords():
    i = np.arange(NPTS, dtype=np.int64)
    a = np.array(KEEP_A, dtype=np.int64)[i // Q**4]
    return [a, (i // Q**3) % Q, (i // Q**2) % Q, (i // Q) % Q, i % Q]


def line_coords():
    i = np.arange(NLNS, dtype=np.int64)
    k = np.array(KEEP_K, dtype=np.int64)[i // Q**4]
    return [k, (i // Q**3) % Q, (i // Q**2) % Q, (i // Q) % Q, i % Q]


def pid(a, l, a1, l1, x):
    return (((RANK_A[a] * Q + l) * Q + a1) * Q + l1) * Q + x


def lid(k, b, k1, b1, y):
    return NPTS + (((RANK_K[k] * Q + b) * Q + k1) * Q + b1) * Q + y


def line_through(a, l, a1, l1, x, k):
    b = S(x, M(k, a))
    b1 = S(S(a1, M(k, a, a)), C_(2, M(a, b)))
    y = A(l, M(k, a, a, a), C_(3, M(a, a, b)), C_(3, M(a, b1)))
    k1 = A(S(A(l1, M(k, l)), A(M(k, k, a, a, a), C_(3, M(a, b, b)), C_(3, M(k, a, a, b)))), C_(3, M(a1, x)))
    return k, b, k1, b1, y


def edges():
    """all edges as one sorted int64 array of keys hi * N + lo"""
    keys = []
    a, l, a1, l1, x = point_coords()
    p = np.arange(NPTS, dtype=np.int64)
    for k in KEEP_K:
        L = lid(*line_through(a, l, a1, l1, x, np.full(NPTS, k, dtype=np.int64)))
        keys.append(L * N + p)
    # point class cycles: x ~ x + CSHIFT[a]
    q2 = p - x + ADD[x, np.array(CSHIFT, dtype=np.int64)[a]]
    lo, hi = np.minimum(p, q2), np.maximum(p, q2)
    keys.append(hi * N + lo)
    del a, l, a1, l1, x, q2, lo, hi
    k, b, k1, b1, y = line_coords()
    w = NPTS + np.arange(NLNS, dtype=np.int64)
    w2 = w - y + ADD[y, np.array(DSHIFT, dtype=np.int64)[b]]
    lo, hi = np.minimum(w, w2), np.maximum(w, w2)
    keys.append(hi * N + lo)
    keys = np.concatenate(keys)
    keys.sort()
    return keys


def encode_sparse6(keys, out, n=None):
    n = N if n is None else n
    width = max(1, (n - 1).bit_length())
    buf = bytearray(b":")
    if n < 63:
        buf.append(63 + n)
    elif n < 258048:
        buf.append(126)
        buf.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        buf.extend((126, 126))
        buf.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    acc = size = last = 0
    top = 1 << width
    for start in range(0, len(keys), 1 << 20):
        chunk = keys[start:start + (1 << 20)]
        for v, u in zip((chunk // n).tolist(), (chunk % n).tolist()):
            if v > last + 1:
                acc = (acc << (width + 1)) | top | v
                size += width + 1
                last = v
            acc = (acc << (width + 1)) | ((top if v > last else 0) | u)
            size += width + 1
            last = v
            while size >= 6:
                size -= 6
                buf.append(63 + (acc >> size))
                acc &= (1 << size) - 1
        out.write(buf)
        buf = bytearray()
    if size:
        pad = 6 - size
        buf.append(63 + (acc << pad) + (1 << pad) - 1)
    buf.append(10)
    out.write(buf)


def perm(pmap, lmap):
    a, l, a1, l1, x = point_coords()
    img_p = pid(*pmap(a, l, a1, l1, x))
    k, b, k1, b1, y = line_coords()
    img_l = lid(*lmap(k, b, k1, b1, y))
    return np.concatenate([img_p, img_l])


def automorphisms():
    t = 1
    return [
        # T_k(t): (a, l - t a^3, a1 + t a^2, l1 - t^2 a^3 - 3 t a a1 - t l, x + t a) ; [k + t, b, k1, b1, y]
        perm(lambda a, l, a1, l1, x: (a, S(l, M(t, a, a, a)), A(a1, M(t, a, a)),
                                      S(l1, A(M(t, t, a, a, a), C_(3, M(t, a, a1)), M(t, l))), A(x, M(t, a))),
             lambda k, b, k1, b1, y: (A(k, t), b, k1, b1, y)),
        # T_l(t): l + t ; [k, b, k1 + k t, b1, y + t]
        perm(lambda a, l, a1, l1, x: (a, A(l, t), a1, l1, x),
             lambda k, b, k1, b1, y: (k, b, A(k1, M(k, t)), b1, A(y, t))),
        # T_l1(t): l1 + t ; k1 + t
        perm(lambda a, l, a1, l1, x: (a, l, a1, A(l1, t), x),
             lambda k, b, k1, b1, y: (k, b, A(k1, t), b1, y)),
        # T_a1(t): (a, l - 3at, a1 + t, l1, x) ; [k, b, k1 + 3tb, b1 + t, y]
        perm(lambda a, l, a1, l1, x: (a, S(l, C_(3, M(a, t))), A(a1, t), l1, x),
             lambda k, b, k1, b1, y: (k, b, A(k1, C_(3, M(t, b))), A(b1, t), y)),
    ]


def _powers(v):
    r, out = 1, []
    for _ in range(Q - 1):
        r = int(MUL[r, v])
        out.append(r)
    return out



def cut_cover(lo, hi, nb, v0, w0):
    """The bipartite double cover of the graph with edges lo-hi on nb vertices, cut around the edge v0 w0 as in the proof of
    Theorem 1.2 of Balbuena, Gonzalez-Moreno and Montellano-Ballesteros (Discrete Appl. Math. 161 (2013) 853-857).
    Delete v0, w0 and all their neighbours from the graph, take the double cover, and join (u, 0) to (u, 1) for every u that lost
    a neighbour.  Returns the order, the edges (lo, hi) sorted by (hi, lo), and the old numbers of the vertices that are left."""
    gone = np.zeros(nb, dtype=bool)
    gone[[v0, w0]] = True
    near = np.concatenate([hi[(lo == v0) | (lo == w0)], lo[(hi == v0) | (hi == w0)]])
    gone[near] = True
    degree = np.bincount(np.concatenate([lo, hi]), minlength=nb)
    assert degree.min() == degree.max() and gone.sum() == 2 * degree[0]
    keep = ~gone[lo] & ~gone[hi]
    left_over = np.bincount(np.concatenate([lo[keep], hi[keep]]), minlength=nb)
    lost = degree - left_over
    lost[gone] = 0
    assert lost.max() == 1                          # nobody lost two neighbours
    old = np.flatnonzero(~gone)
    new = np.full(nb, -1, dtype=np.int64)
    new[old] = np.arange(len(old))
    a, b, m = new[lo[keep]], new[hi[keep]], len(old)
    u = new[np.flatnonzero(lost)]
    lo2, hi2 = np.concatenate([a, b, u]), np.concatenate([b, a, u]) + m
    order = np.lexsort((lo2, hi2))
    return 2 * m, lo2[order], hi2[order], old, new


def lift(image, old, new):
    """a symmetry of the graph that fixes the deleted set, on both sides of the cut cover"""
    im = new[image[old]]
    assert im.min() >= 0
    return np.concatenate([im, im + len(old)])


def main():
    out = sys.stdout.buffer
    keys = edges()
    zero = np.zeros(1, dtype=np.int64)
    v0 = int(pid(zero, zero, zero, zero, zero)[0])
    w0 = int(pid(zero, zero, zero, zero, zero + CSHIFT[0])[0])      # its neighbour on the class cycle
    n, lo, hi, old, new = cut_cover(keys % N, keys // N, N, v0, w0)
    assert n == 2 * (N - 2 * (Q + 2))
    encode_sparse6(hi * n + lo, out, n)
    m = n // 2
    # T_k(1) fixes every point (0, 0, a1, l1, x), so it fixes the edge v0 w0
    fix = automorphisms()[0]
    assert fix[v0] == v0 and fix[w0] == w0
    for g in (lift(fix, old, new), np.concatenate([np.arange(m, n), np.arange(m)])):
        out.write((" ".join(map(str, g.tolist())) + "\n").encode("ascii"))
    out.flush()


if __name__ == "__main__":
    main()
