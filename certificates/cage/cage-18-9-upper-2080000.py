"""An 18-regular graph of girth 9 on 2080000 vertices.

Points (a,l,a1,l1,x) and lines [k,b,k1,b1,y] of the split Cayley hexagon H(16) opposite a flag, coordinates in F_16 = F_2[t]/(t^4+t+1)
written as 4-bit numbers, a < 16, k < 16.  Point and line are incident when (signs do not matter, 2 = 0, 3 = 1)
  x = ka+b,  a1 = ka^2+b1,  y = l+ka^3+a^2b+ab1,  k1 = l1+kl+k^2a^3+ab^2+ka^2b+a1x.
The points with a = 0 and l in [1, 11, 13, 15] are deleted, for every x.
Extra edges between points that differ in x only: x ~ x' when a^2x, a^2x' are neighbours on the cycle SIGMA (a > 0); the cycle CYCLES[l] when a = 0.
Extra edges between lines that differ in y only: the graph TAU, which has degree 3 at y in [1, 11, 13, 15] (the lines that lost their point with a = 0), else 2.
That graph has 2080768 vertices. Then 3 orbits of points with a = 0 under the printed automorphisms (group order 256) are deleted,
and the 18 neighbours of each deleted vertex are joined in pairs: each row of CUTS gives a vertex and pairs of neighbours in pre-cut numbering. The
automorphisms carry it round.  A later row may use an edge made by an earlier one.
Output: sparse6, then generators. The first type shifts l1 and k1 by c.
The second adds (ca,c) to (l,a1) and (cb,c) to (k1,b1); see the final loops for c.
"""
import sys
import numpy as np

q, NK = 16, 16
SIGMA = (4, 13, 9, 8, 6, 7, 3, 10, 14, 15, 11, 2, 12, 5, 1, 0)
TAU = ((1, 9), (9, 12), (12, 15), (11, 0), (0, 2), (2, 13), (1, 14), (14, 6), (6, 11), (15, 8), (8, 10), (10, 13), (1, 4), (4, 7), (7, 13), (15, 5), (5, 3), (3, 11))
CYCLES = (
    (11, 13, 6, 5, 3, 4, 15, 0, 1, 2, 7, 14, 10, 9, 8, 12),
    (),
    (12, 5, 0, 11, 10, 7, 13, 14, 8, 4, 2, 3, 6, 9, 1, 15),
    (10, 11, 0, 1, 3, 15, 12, 14, 5, 7, 9, 2, 6, 8, 4, 13),
    (6, 8, 11, 13, 2, 3, 0, 7, 12, 5, 9, 1, 10, 14, 4, 15),
    (13, 7, 4, 5, 3, 8, 10, 2, 12, 0, 6, 9, 1, 11, 15, 14),
    (4, 6, 5, 9, 2, 7, 3, 14, 12, 1, 8, 10, 15, 11, 13, 0),
    (1, 7, 5, 6, 11, 3, 9, 15, 12, 8, 13, 14, 0, 4, 10, 2),
    (9, 14, 5, 11, 3, 10, 13, 1, 12, 0, 6, 15, 8, 4, 2, 7),
    (4, 1, 6, 7, 10, 0, 14, 8, 12, 2, 3, 11, 15, 9, 13, 5),
    (9, 4, 13, 6, 7, 11, 10, 5, 8, 2, 15, 14, 1, 0, 3, 12),
    (),
    (5, 11, 1, 10, 8, 13, 7, 12, 9, 0, 2, 6, 14, 4, 3, 15),
    (),
    (0, 10, 4, 3, 6, 9, 11, 7, 13, 5, 1, 2, 8, 14, 15, 12),
    (),
)
N = 2080768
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
assert 2 * len(u) == 18 * N


CUTS = (
    (45312, 45568, 46336, 1039872, 1760896, 1105632, 1433120, 1171184, 1236496, 1302224, 1629808, 1367600, 1564304, 1498816, 1695328, 1826368, 2022992, 1892000, 1957552),
    (4096, 5376, 6912, 1032704, 1163840, 1098272, 1819312, 1229408, 1294976, 1360544, 1950448, 1426112, 1622544, 1491680, 1884816, 1557040, 2015952, 1688176, 1753680),
    (12288, 13056, 14080, 1033216, 1164416, 1098816, 1426608, 1230016, 1557600, 1295408, 1623072, 1361008, 1950928, 1492208, 1688800, 1754272, 1819728, 1885200, 2016400),
)
LEFT = N - len(CUTS) * Q2


def cut(u, v, moves):
    """Delete the orbits in CUTS, add the new edges, number the vertices that are left."""
    wanted = np.array(CUTS)
    images = wanted[None]
    while len(images) < Q2:
        for move in moves:
            more = [images]
            have = set(images[:, 0, 0].tolist())
            step = move[images]
            while step[0, 0, 0] not in have:
                more.append(step)
                step = move[step]
            images = np.concatenate(more)
    assert len(images) == Q2
    gone = np.zeros(N, dtype=bool)
    gone[images[:, :, 0]] = True
    assert gone.sum() == len(CUTS) * Q2
    a, b = images[:, :, 1::2].ravel(), images[:, :, 2::2].ravel()
    u, v = np.concatenate([u, a]), np.concatenate([v, b])
    stay = ~(gone[u] | gone[v])
    name = np.cumsum(~gone) - 1
    name[gone] = -1
    return name[u[stay]], name[v[stay]], [name[move[~gone]] for move in moves]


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


moves = []
lk, lb, ly, lk1, lb1 = (w.ravel() for w in np.meshgrid(np.arange(NK), *[np.arange(q)] * 4, indexing="ij"))
for c in (1, 2, 4, 8):
    image = np.concatenate([number[pa, pl, px, pa1, pl1 ^ c], line(lk, lb, ly, lk1 ^ c, lb1)])
    moves.append(image)
    image = np.concatenate([number[pa, pl ^ mul(c, pa), px, pa1 ^ c, pl1], line(lk, lb, ly, lk1 ^ mul(c, lb), lb1 ^ c)])
    moves.append(image)
u, v, moves = cut(u, v, moves)
assert 2 * len(u) == 18 * LEFT
sys.stdout.write(sparse6(LEFT, u, v).decode() + "\n")
for image in moves:
    sys.stdout.write(" ".join(map(str, image.tolist())) + "\n")
