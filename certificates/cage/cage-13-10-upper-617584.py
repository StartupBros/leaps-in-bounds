"""A 13-regular bipartite graph of girth 10 on 617584 vertices.

Two layers (0 and 1) of a lift of K(q,q), q = 11: vertices L(a; x,y,z,w) and R(b; x,y,z,w) with coordinates in F_q,
L(a; v) ~ R(b; v + (t, at, bt, t^2)), t = ab, in each layer. Two matchings join the L of layer 0 to those of layer 1,
L(a; v) ~ L(a; v + (0,0,d,2ad+r)) for (d,r) in ML, and two the R, R(b; v) ~ R(b; v + (0,d,0,2bd+r)) for (d,r) in MR.
In each layer delete the 10q^3 vertices R(0; x,y,z,w) with z in THIRD. For each such z join every L(a; x,y,z,w)
in layer 0 to L(a; x,y,z+dz,w+dw) in layer 1, where (dz,dw) = THIRD[z][a].
Output: sparse6, then the translations of x, y and w, which are automorphisms.
"""
import sys
import numpy as np

q = 11
ML = ((1, 0), (9, 1))
MR = ((2, 2), (6, 8))
THIRD = {
    0: ((0, 10), (0, 10), (0, 10), (0, 10), (0, 10), (0, 10), (0, 10), (0, 10), (0, 10), (0, 10), (0, 10)),
    1: ((0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5), (0, 5)),
    2: ((0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)),
    3: ((0, 6), (0, 6), (0, 6), (0, 6), (0, 6), (0, 6), (0, 6), (0, 6), (0, 6), (0, 6), (0, 6)),
    4: ((0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)),
    5: ((0, 7), (0, 7), (0, 7), (0, 7), (0, 7), (0, 7), (0, 7), (0, 7), (0, 7), (0, 7), (0, 7)),
    6: ((0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2)),
    7: ((0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8), (0, 8)),
    8: ((0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3)),
    9: ((0, 9), (0, 9), (0, 9), (0, 9), (0, 9), (0, 9), (0, 9), (0, 9), (0, 9), (0, 9), (0, 9)),
}
N = 617584

Q3 = q ** 3
index, n = {}, 0                     # (layer, shore, class, z) -> first vertex of its q^3
for shore_layer in ((0, 0), (1, 1), (0, 1), (1, 0)):
    layer, shore = shore_layer
    for c in range(q):
        for z in range(q):
            if not (shore == 1 and c == 0 and z in THIRD):
                index[layer, shore, c, z] = n
                n += Q3
assert n == N
w0, y0, x0 = np.meshgrid(np.arange(q), np.arange(q), np.arange(q), indexing="ij")
x0, y0, w0 = x0.ravel(), y0.ravel(), w0.ravel()


def shift(dx, dy, dw):
    return (x0 + dx) % q + q * ((y0 + dy) % q) + q * q * ((w0 + dw) % q)


us, vs = [], []


def join(u, v, dx, dy, dw):
    """u(x,y,w) ~ v(x+dx, y+dy, w+dw) for the two blocks u, v."""
    us.append(index[u] + np.arange(Q3))
    vs.append(index[v] + shift(dx, dy, dw))


for z in range(q):
    for a in range(q):
        for layer in (0, 1):
            for b in range(q):
                t = a * b
                target = (layer, 1, b, (z + b * t) % q)
                if target in index:
                    join((layer, 0, a, z), target, t, a * t, t * t)
        for d, r in ML:
            join((0, 0, a, z), (1, 0, a, (z + d) % q), 0, 0, 2 * a * d + r)
        if z in THIRD:
            dz, dw = THIRD[z][a]
            join((0, 0, a, z), (1, 0, a, (z + dz) % q), 0, 0, dw)
        if (0, 1, a, z) in index:       # here a is the class b of R
            for d, r in MR:
                join((0, 1, a, z), (1, 1, a, z), 0, d, 2 * a * d + r)


def sparse6(n, u, v):
    hi, lo = np.maximum(u, v), np.minimum(u, v)
    order = np.lexsort((lo, hi))
    hi, lo = hi[order].tolist(), lo[order].tolist()
    k = (n - 1).bit_length()
    out = bytearray(b":~~" + bytes(63 + (n >> s & 63) for s in (30, 24, 18, 12, 6, 0)))
    acc = bits = cur = 0
    mask = (1 << k) - 1

    def put(value, width):
        nonlocal acc, bits
        acc = acc << width | value
        bits += width
        while bits >= 6:
            bits -= 6
            out.append(63 + (acc >> bits & 63))
        acc &= (1 << bits) - 1

    for h, l in zip(hi, lo):
        if h == cur:
            put(l, k + 1)
        elif h == cur + 1:
            put(1 << k | l, k + 1)
            cur = h
        else:
            put(1 << k | h, k + 1)
            put(l, k + 1)
            cur = h
    if bits:
        put((1 << 6 - bits) - 1, 6 - bits)
    return bytes(out)


sys.stdout.write(sparse6(N, np.concatenate(us), np.concatenate(vs)).decode() + "\n")
for step in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
    s = shift(*step)
    sys.stdout.write(" ".join(map(str, (np.arange(0, N, Q3)[:, None] + s).ravel().tolist())) + "\n")
