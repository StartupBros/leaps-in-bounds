"""A 17-regular graph of girth 9 on 1949696 vertices.

Points (a,l,a1,l1,x) and lines [k,b,k1,b1,y] of the split Cayley hexagon H(16) opposite a flag, coordinates in F_16 = F_2[t]/(t^4+t+1)
written as 4-bit numbers, a < 15, k < 15.  Point and line are incident when (signs do not matter, 2 = 0, 3 = 1)
  x = ka+b,  a1 = ka^2+b1,  y = l+ka^3+a^2b+ab1,  k1 = l1+kl+k^2a^3+ab^2+ka^2b+a1x.
The points with a = 0 and l in [7, 11, 12, 14] are deleted, for every x.
Extra edges between points that differ in x only: x ~ x' when a^2x, a^2x' are neighbours on the cycle SIGMA (a > 0); the cycle CYCLES[l] when a = 0.
Extra edges between lines that differ in y only: the graph TAU, which has degree 3 at y in [7, 11, 12, 14] (the lines that lost their point with a = 0), else 2.
Output: sparse6, then generators. The first type shifts l1 and k1 by c.
The second adds (ca,c) to (l,a1) and (cb,c) to (k1,b1); see the final loops for c.
"""
import sys
import numpy as np

q, NK = 16, 15
SIGMA = (10, 8, 11, 9, 5, 3, 15, 12, 0, 2, 14, 13, 1, 7, 4, 6)
TAU = ((12, 2), (2, 7), (11, 4), (4, 14), (12, 8), (8, 6), (6, 11), (7, 0), (0, 1), (1, 14), (12, 5), (5, 10), (10, 15), (15, 14), (7, 9), (9, 13), (13, 3), (3, 11))
CYCLES = (
    (1, 12, 13, 15, 2, 5, 11, 9, 4, 6, 7, 10, 8, 0, 3, 14),
    (0, 5, 1, 3, 6, 11, 7, 4, 12, 2, 10, 13, 14, 8, 9, 15),
    (13, 6, 2, 15, 10, 4, 14, 5, 7, 3, 12, 1, 11, 9, 0, 8),
    (8, 0, 1, 7, 13, 11, 6, 9, 15, 3, 10, 4, 14, 2, 12, 5),
    (13, 4, 15, 10, 8, 5, 14, 11, 12, 0, 3, 2, 1, 7, 6, 9),
    (8, 6, 11, 7, 13, 0, 3, 9, 4, 12, 2, 10, 5, 1, 15, 14),
    (4, 6, 5, 1, 3, 12, 2, 13, 14, 15, 0, 9, 10, 7, 11, 8),
    (),
    (7, 2, 11, 10, 3, 6, 14, 8, 15, 5, 0, 12, 13, 9, 1, 4),
    (7, 0, 15, 4, 3, 10, 13, 2, 12, 8, 11, 6, 9, 14, 5, 1),
    (5, 8, 12, 14, 11, 15, 7, 2, 4, 3, 10, 0, 6, 9, 1, 13),
    (),
    (),
    (11, 14, 7, 4, 5, 0, 3, 1, 6, 8, 13, 9, 12, 15, 10, 2),
    (),
    (8, 3, 9, 0, 12, 13, 15, 4, 11, 7, 14, 5, 2, 6, 1, 10),
)
N = 1949696
Q2 = q * q


def times(x, y):
    r = 0
    for i in range(4):
        if y >> i & 1:
            r ^= x << i
    for i in (6, 5, 4):
        if r >> i & 1:
            r ^= 19 << i - 4
    return r


TABLE = np.array([[times(x, y) for y in range(q)] for x in range(q)], dtype=np.int64)


def mul(*w):
    r = w[0]
    for s in w[1:]:
        r = TABLE[r, s]
    return r


kept = np.ones((NK, q, q, q, q), dtype=bool)         # a, l, x, a1, l1
for l in range(q):
    if not CYCLES[l]:
        kept[0, l] = False
number = np.full(kept.shape, -1, dtype=np.int64)
P = int(kept.sum())
number[kept] = np.arange(P)
assert P + NK * q ** 4 == N


def line(k, b, y, k1, b1):
    return P + (((k * q + b) * q + y) * q + k1) * q + b1


pa, pl, px, pa1, pl1 = np.nonzero(kept)              # the points, in order
us, vs = [], []
for k in range(NK):
    b = px ^ mul(k, pa)
    b1 = pa1 ^ mul(k, pa, pa)
    y = pl ^ mul(k, pa, pa, pa) ^ mul(pa, pa, b) ^ mul(pa, b1)
    k1 = pl1 ^ mul(k, pl) ^ mul(k, k, pa, pa, pa) ^ mul(pa, b, b) ^ mul(k, pa, pa, b) ^ mul(pa1, px)
    us.append(np.arange(P))
    vs.append(line(k, b, y, k1, b1))
block = np.arange(Q2)
for a in range(NK):
    for l in range(q):
        if a == 0:
            cycle = CYCLES[l]
        else:
            square = times(a, a)
            inverse = next(i for i in range(q) if times(i, square) == 1)
            cycle = tuple(times(inverse, s) for s in SIGMA)
        for i, x in enumerate(cycle):
            us.append(number[a, l, cycle[i - 1]].ravel())
            vs.append(number[a, l, x].ravel())
for k in range(NK):
    for b in range(q):
        for y, z in TAU:
            us.append(line(k, b, y, 0, 0) + block)
            vs.append(line(k, b, z, 0, 0) + block)
u, v = np.concatenate(us), np.concatenate(vs)
del us, vs
assert 2 * len(u) == 17 * N


def sparse6(n, u, v):
    hi, lo = np.maximum(u, v), np.minimum(u, v)
    order = np.lexsort((lo, hi))
    hi, lo = hi[order], lo[order]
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

    for at in range(0, len(hi), 1 << 20):
        for h, l in zip(hi[at:at + (1 << 20)].tolist(), lo[at:at + (1 << 20)].tolist()):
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


sys.stdout.write(sparse6(N, u, v).decode() + "\n")
del u, v
lk, lb, ly, lk1, lb1 = (w.ravel() for w in np.meshgrid(np.arange(NK), *[np.arange(q)] * 4, indexing="ij"))
for c in (1, 2, 4, 8):
    image = np.concatenate([number[pa, pl, px, pa1, pl1 ^ c], line(lk, lb, ly, lk1 ^ c, lb1)])
    sys.stdout.write(" ".join(map(str, image.tolist())) + "\n")
    image = np.concatenate([number[pa, pl ^ mul(c, pa), px, pa1 ^ c, pl1], line(lk, lb, ly, lk1 ^ mul(c, lb), lb1 ^ c)])
    sys.stdout.write(" ".join(map(str, image.tolist())) + "\n")
