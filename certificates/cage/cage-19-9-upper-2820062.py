"""A 19-regular graph of girth 9 on 2820062 vertices.

Points (a,l,a1,l1,x) and lines [k,b,k1,b1,y] of the split Cayley hexagon H(17) opposite a flag, coordinates in F_17, a < 17, k < 17.
Point and line are incident when  x = ka+b,  a1 = ka^2+b1+2ab,  y = l+ka^3+3a^2b+3ab1,
k1 = l1+kl-(k^2a^3+3ab^2+3ka^2b)+3a1x.  The points with a = 0 and x not in CYCLES[l] are deleted.
Extra edges between points that differ in x only: x ~ x+STEPS[a] when a > 0, the cycle CYCLES[l] when a = 0.
Extra edges between lines that differ in y only: the graph GRAPHS[b]; y has degree 3 there when the line lost its point with a = 0.
Output: sparse6, then automorphisms (root elations).
"""
import sys
import numpy as np

q, NA, NK = 17, 17, 17
STEPS = (0, 2, 1, 8, 8, 8, 1, 8, 5, 2, 5, 2, 1, 2, 2, 2, 8)
GRAPHS = (
    ((0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 11), (10, 12), (11, 13), (12, 14), (13, 15), (14, 16), (15, 0), (16, 1), (5, 4), (13, 12)),
    ((0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14), (9, 15), (10, 16), (11, 0), (12, 1), (13, 2), (14, 3), (15, 4), (16, 5), (0, 14), (10, 7)),
    ((0, 7), (1, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15), (9, 16), (10, 0), (11, 1), (12, 2), (13, 3), (14, 4), (15, 5), (16, 6), (5, 10), (16, 4)),
    ((0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 16), (9, 0), (10, 1), (11, 2), (12, 3), (13, 4), (14, 5), (15, 6), (16, 7), (8, 4), (10, 6)),
    ((0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14), (9, 15), (10, 16), (11, 0), (12, 1), (13, 2), (14, 3), (15, 4), (16, 5), (14, 11), (4, 1)),
    ((0, 7), (1, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15), (9, 16), (10, 0), (11, 1), (12, 2), (13, 3), (14, 4), (15, 5), (16, 6), (4, 9), (15, 3)),
    ((0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 16), (9, 0), (10, 1), (11, 2), (12, 3), (13, 4), (14, 5), (15, 6), (16, 7), (12, 8), (1, 14)),
    ((0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 11), (10, 12), (11, 13), (12, 14), (13, 15), (14, 16), (15, 0), (16, 1), (4, 3), (14, 13)),
    ((0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14), (9, 15), (10, 16), (11, 0), (12, 1), (13, 2), (14, 3), (15, 4), (16, 5), (15, 12), (5, 2)),
    ((0, 7), (1, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15), (9, 16), (10, 0), (11, 1), (12, 2), (13, 3), (14, 4), (15, 5), (16, 6), (0, 5), (1, 6)),
    ((0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 11), (10, 12), (11, 13), (12, 14), (13, 15), (14, 16), (15, 0), (16, 1), (6, 5), (14, 13)),
    ((0, 6), (1, 7), (2, 8), (3, 9), (4, 10), (5, 11), (6, 12), (7, 13), (8, 14), (9, 15), (10, 16), (11, 0), (12, 1), (13, 2), (14, 3), (15, 4), (16, 5), (3, 0), (10, 7)),
    ((0, 7), (1, 8), (2, 9), (3, 10), (4, 11), (5, 12), (6, 13), (7, 14), (8, 15), (9, 16), (10, 0), (11, 1), (12, 2), (13, 3), (14, 4), (15, 5), (16, 6), (15, 3), (16, 4)),
    ((0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 16), (9, 0), (10, 1), (11, 2), (12, 3), (13, 4), (14, 5), (15, 6), (16, 7), (7, 3), (1, 14)),
    ((0, 2), (1, 3), (2, 4), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (8, 10), (9, 11), (10, 12), (11, 13), (12, 14), (13, 15), (14, 16), (15, 0), (16, 1), (6, 5), (13, 12)),
    ((0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (9, 14), (10, 15), (11, 16), (12, 0), (13, 1), (14, 2), (15, 3), (16, 4), (0, 6), (14, 3)),
    ((0, 8), (1, 9), (2, 10), (3, 11), (4, 12), (5, 13), (6, 14), (7, 15), (8, 16), (9, 0), (10, 1), (11, 2), (12, 3), (13, 4), (14, 5), (15, 6), (16, 7), (8, 4), (10, 6)),
)
CYCLES = (
    (13, 8, 16, 5, 10, 4, 7, 14, 6, 2, 0, 12, 3),
    (12, 10, 3, 15, 1, 8, 11, 2, 16, 14, 5, 0, 7),
    (14, 4, 11, 16, 15, 3, 2, 9, 5, 10, 6, 12, 0, 1, 7, 13),
    (16, 10, 2, 0, 14, 4, 6, 8, 9, 3, 1),
    (11, 6, 10, 1, 8, 9, 13, 15, 14),
    (4, 3, 5, 13, 15, 7, 16, 11, 1, 12, 6),
    (6, 12, 13, 4, 1, 7, 2, 8, 11, 5, 0),
    (12, 2, 14, 8, 4, 10, 9, 0, 15, 16, 5, 6, 3, 7),
    (11, 15, 7, 9, 12, 10, 0, 8, 4, 13, 2, 5, 1, 14),
    (9, 16, 4, 10, 6, 2, 1, 15, 0, 3, 7, 14, 11, 13, 8, 12),
    (0, 6, 8, 12, 4, 13, 9, 5, 14, 10, 15, 7),
    (12, 2, 0, 1, 9, 14, 3, 11, 16, 7, 13, 6, 15, 10, 5, 8),
    (3, 2, 4, 5, 12, 1, 16, 10, 7, 13, 9, 11, 15),
    (5, 2, 9, 8, 15, 4, 13, 16, 12, 1, 11, 6, 3),
    (2, 5, 0, 11, 16, 12, 8, 14, 3, 9),
    (2, 15, 4, 16, 9, 6, 7, 11, 3, 14, 10, 1, 13, 0),
    (6, 11, 7, 14, 3, 8, 4, 9, 13, 10, 1, 16, 15, 5, 0),
)
N = 2820062
Q2 = q * q

kept = np.ones((NA, q, q, q, q), dtype=bool)        # a, l, x, a1, l1
for l in range(q):
    for x in range(q):
        kept[0, l, x] = x in CYCLES[l]
number = np.full(kept.shape, -1, dtype=np.int64)
P = int(kept.sum())
number[kept] = np.arange(P)
assert P + NK * q ** 4 == N


def line(k, b, y, k1, b1):
    return P + (((k * q + b) * q + y) * q + k1 % q) * q + b1 % q


def line_through(a, l, x, a1, l1, k):
    b = (x - k * a) % q
    b1 = (a1 - k * a * a - 2 * a * b) % q
    y = (l + k * a ** 3 + 3 * a * a * b + 3 * a * b1) % q
    k1 = (l1 + k * l - (k * k * a ** 3 + 3 * a * b * b + 3 * k * a * a * b) + 3 * a1 * x) % q
    return b, y, k1, b1


def point_on(k, b, y, k1, b1, a):
    x = (k * a + b) % q
    a1 = (k * a * a + b1 + 2 * a * b) % q
    l = (y - k * a ** 3 - 3 * a * a * b - 3 * a * b1) % q
    l1 = (k1 - k * l + (k * k * a ** 3 + 3 * a * b * b + 3 * k * a * a * b) - 3 * a1 * x) % q
    return l, x, a1, l1


pa, pl, px, pa1, pl1 = np.nonzero(kept)              # the points, in order
us, vs = [], []
for k in range(NK):
    b, y, k1, b1 = line_through(pa, pl, px, pa1, pl1, k)
    us.append(np.arange(P))
    vs.append(line(k, b, y, k1, b1))
block = np.arange(Q2)
for a in range(NA):
    for l in range(q):
        cycle = CYCLES[l] if a == 0 else tuple(STEPS[a] * i % q for i in range(q))
        for i, x in enumerate(cycle):
            us.append(number[a, l, cycle[i - 1]].ravel())
            vs.append(number[a, l, x].ravel())
for k in range(NK):
    for b in range(q):
        for y, z in GRAPHS[b]:
            us.append(line(k, b, y, 0, 0) + block)
            vs.append(line(k, b, z, 0, 0) + block)
u, v = np.concatenate(us), np.concatenate(vs)
del us, vs
assert 2 * len(u) == 19 * N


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
through = line_through(pa, pl, px, pa1, pl1, 0)      # the line with k = 0 on each point
elations = [lambda k, b, y, k1, b1: (k, b, y, k1 + 1, b1), lambda k, b, y, k1, b1: (k, b, y, k1 + 3 * b, b1 + 1)]
if NK == q:
    elations.append(lambda k, b, y, k1, b1: ((k + 1) % q, b, y, k1, b1))
for move in elations:
    l, x, a1, l1 = point_on(*move(0, *through), pa)
    image = np.concatenate([number[pa, l, x, a1, l1], line(*move(lk, lb, ly, lk1, lb1))])
    sys.stdout.write(" ".join(map(str, image.tolist())) + "\n")
