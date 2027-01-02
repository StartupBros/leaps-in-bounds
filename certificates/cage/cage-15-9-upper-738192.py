"""A 15-regular graph of girth 9 on 738192 vertices.

Points (a,l,a1,l1,x) and lines [k,b,k1,b1,y] of the split Cayley hexagon H(13) opposite a flag, coordinates in F_13, a < 13, k < 13.
Point and line are incident when  x = ka+b,  a1 = ka^2+b1+2ab,  y = l+ka^3+3a^2b+3ab1,
k1 = l1+kl-(k^2a^3+3ab^2+3ka^2b)+3a1x.  The points with a = 0 and x not in CYCLES[l] are deleted.
Extra edges between points that differ in x only: x ~ x' when a^2x, a^2x' are neighbours on the cycle SIGMA (a > 0), the cycle CYCLES[l] when a = 0.
Extra edges between lines that differ in y only: the graph GRAPHS[b]; y has degree 3 there when the line lost its point with a = 0.
Output: sparse6, then automorphisms (root elations).
"""
import sys
import numpy as np

q, NA, NK = 13, 13, 13
SIGMA = (0, 8, 3, 11, 6, 1, 9, 4, 12, 7, 2, 10, 5)
GRAPHS = (
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
    ((5, 12), (12, 0), (0, 4), (4, 8), (8, 1), (5, 10), (10, 2), (2, 7), (7, 3), (3, 1), (5, 6), (6, 11), (11, 9), (9, 1)),
)
CYCLES = (
    (12, 7, 6, 11, 1, 2, 0, 3, 9, 5, 10, 8, 4),
    (),
    (4, 10, 7, 12, 0, 2, 5, 11, 8, 9, 1, 6, 3),
    (8, 6, 9, 3, 7, 11, 10, 2, 12, 4, 0, 1, 5),
    (7, 11, 12, 0, 9, 6, 10, 1, 4, 3, 2, 5, 8),
    (),
    (4, 1, 5, 10, 12, 3, 7, 2, 11, 6, 8, 0, 9),
    (9, 0, 8, 10, 1, 3, 2, 7, 5, 12, 11, 6, 4),
    (0, 2, 10, 11, 5, 7, 12, 4, 9, 1, 3, 6, 8),
    (10, 9, 4, 0, 12, 3, 11, 8, 7, 6, 1, 5, 2),
    (10, 5, 0, 9, 6, 12, 8, 7, 3, 1, 2, 4, 11),
    (6, 0, 2, 12, 1, 10, 11, 7, 5, 3, 4, 8, 9),
    (9, 1, 12, 10, 7, 0, 4, 6, 5, 3, 2, 11, 8),
)
N = 738192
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
        cycle = CYCLES[l] if a == 0 else tuple(s * pow(a, q - 3, q) % q for s in SIGMA)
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
assert 2 * len(u) == 15 * N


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
for move in elations:
    l, x, a1, l1 = point_on(*move(0, *through), pa)
    image = np.concatenate([number[pa, l, x, a1, l1], line(*move(lk, lb, ly, lk1, lb1))])
    sys.stdout.write(" ".join(map(str, image.tolist())) + "\n")
