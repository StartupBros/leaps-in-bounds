"""Generator witness: a 19-regular graph of girth 10 on 2(q^5 - 3q^3 - q^2) - (q^3 - q^2)(q + 1) = 4780362 vertices, q = 19.

Start from Hashimoto's q-regular subgraph H_1(q) of the incidence graph of the split Cayley hexagon H(q)
(doi:10.5281/zenodo.24858352), built in the trace-free split octonions x = (a, b, c, d, e, f, g).  The hyperplane
a + c + 7f = 0 meets the quadric in an elliptic quadric, whose points are partitioned by q^3 + 1 lines of H(q)
(a Hermitian spread); q^3 - q^2 of them are lines of H_1(q).  Delete those lines with their q points each.  Every
other line has one point in the section, so it loses at most one neighbour, and the q - 1 lines of H_1(q) left on
each deleted point are joined in pairs: the lines on the point form a projective line, and the pairs are swapped by
the involution that fixes the spread line and the line missing from H_1(q).

The field, hexagon and sparse6 routines are from calderaprime's cage-13-11-upper-727948.py, the two collineations
from BIOSxDELIRIUM's cage-19-12-upper-4910322.py.
Output: sparse6 on the first line, then the two collineations (a group of order 342), in the format of the cage checker.
"""
import sys
import numpy as np

Q = 19
DEGREE = 19
P, DEG, LOW = (19, 1, 0)
LAM = 2
MU = 7
SYMMETRIES = [
    [[1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 18, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 1]],
    [[1, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 10, 0, 0, 0], [0, 0, 0, 0, 10, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 2]],
]


def field():
    dig = [[(x // P**i) % P for i in range(DEG)] for x in range(Q)]
    enc = lambda cs: sum((c % P) * P**i for i, c in enumerate(cs))

    def mult(a, b):
        co = [0] * (2 * DEG - 1)
        for i, x in enumerate(dig[a]):
            for j, y in enumerate(dig[b]):
                co[i + j] += x * y
        for i in range(len(co) - 1, DEG - 1, -1):
            for j, c in enumerate(dig[LOW]):
                co[i - DEG + j] -= co[i] * c
        return enc(co[:DEG])

    add = np.array([[enc([u + v for u, v in zip(x, y)]) for y in dig] for x in dig], dtype=np.uint8)
    mul = np.array([[mult(x, y) for y in range(Q)] for x in range(Q)], dtype=np.uint8)
    neg = np.array([int(np.nonzero(add[x] == 0)[0][0]) for x in range(Q)], dtype=np.uint8)
    inv = np.array([0] + [int(np.nonzero(mul[x] == 1)[0][0]) for x in range(1, Q)], dtype=np.uint8)
    return add, mul, neg, inv


ADD, MUL, NEG, INV = field()


def normalize(V):
    lead = V[np.arange(len(V)), np.argmax(V != 0, axis=1)]
    return MUL[INV[lead][:, None], V]


def key(V):
    pv = np.argmax(V != 0, axis=1)
    k = np.zeros(len(V), dtype=np.int64)
    for i in range(1, 7):
        k = k * Q + np.where(i > pv, V[:, i], 0)
    return k + pv.astype(np.int64) * Q**6


def on_quadric(V):
    a, b, c, d, e, f, g = V.T
    return ADD[ADD[MUL[a, a], MUL[b, e]], ADD[MUL[c, f], MUL[d, g]]] == 0


def build_points():
    out = []
    for pv in range(7):
        free = 6 - pv
        head = min(2, free)
        rest = free - head
        tail = np.indices((Q,) * rest, dtype=np.uint8).reshape(rest, -1).T if rest else np.zeros((1, 0), np.uint8)
        for h in range(Q**head):
            block = np.zeros((len(tail), 7), dtype=np.uint8)
            block[:, pv] = 1
            x = h
            for i in range(head - 1, -1, -1):
                block[:, pv + 1 + i] = x % Q
                x //= Q
            if rest:
                block[:, pv + 1 + head:] = tail
            block = block[on_quadric(block)]
            if len(block):
                out.append(block)
    return np.concatenate(out)


def directions(points):
    """the Q+1 other-point directions of the lines on each of the given points"""
    n = len(points)
    a, b, c, d, e, f, g = points.T
    A, B, C, D, E, F, G = NEG[points].T
    z = np.zeros(n, dtype=np.uint8)
    unit = np.zeros((n, 7), dtype=np.uint8)
    unit[np.arange(n), np.argmax(points == 1, axis=1)] = 1
    rows = [[a, z, z, z, b, c, d], [B, a, z, z, z, g, F], [C, z, a, z, G, z, e], [D, z, z, a, f, E, z],
            [e, z, D, c, A, z, z], [f, d, z, B, z, A, z], [g, C, b, z, z, z, A], [a, e, f, g, z, z, z]]
    R = np.stack([np.stack(r, axis=1) for r in rows] + [unit], axis=1).copy()
    h = np.zeros(n, dtype=np.int64)
    pivot = np.full((n, 7), -1, dtype=np.int64)
    idx = np.arange(n)
    for j in range(7):
        cand = (R[:, :, j] != 0) & (np.arange(9)[None, :] >= h[:, None])
        w = idx[cand.any(axis=1)]
        if not len(w):
            continue
        src = np.argmax(cand[w], axis=1)
        hw = h[w]
        row = R[w, src].copy()
        R[w, src] = R[w, hw]
        row = MUL[INV[row[:, j]][:, None], row]
        R[w, hw] = row
        fac = NEG[R[w, :, j]]
        fac[np.arange(len(w)), hw] = 0
        R[w] = ADD[R[w], MUL[fac[:, :, None], row[:, None, :]]]
        pivot[w, j] = hw
        h[w] += 1
    assert np.all(h == 5)
    free = np.nonzero(pivot < 0)[1].reshape(n, 2)
    basis = []
    for s in range(2):
        fr = free[:, s]
        x = np.zeros((n, 7), dtype=np.uint8)
        x[idx, fr] = 1
        for j in range(7):
            w = idx[pivot[:, j] >= 0]
            x[w, j] = NEG[R[w, pivot[w, j], fr[w]]]
        basis.append(x)
    t = np.arange(Q, dtype=np.uint8)
    out = np.empty((n, Q + 1, 7), dtype=np.uint8)
    out[:, 0] = basis[1]
    out[:, 1:] = ADD[basis[0][:, None, :], MUL[t[None, :, None], basis[1][:, None, :]]]
    return out


class Hexagon:
    """points 0..m-1 (in lexicographic order by leading position), lines m..2m-1 (sorted by their points)"""

    def __init__(self):
        self.pts = build_points()
        m = self.m = len(self.pts)
        assert m == (Q**6 - 1) // (Q - 1)
        self.keys = key(self.pts)
        assert np.all(np.diff(self.keys) > 0)
        L = np.empty((m, Q + 1), dtype=np.int32)
        count = 0
        t = np.arange(Q, dtype=np.uint8)
        for lo in range(0, m, 20000):
            points = self.pts[lo:lo + 20000]
            d = directions(points)
            pv = np.argmax(points != 0, axis=1)
            pd = np.argmax(d != 0, axis=2)
            # record a line at its least point
            bi, di = np.nonzero((pd > pv[:, None]) & (np.take_along_axis(points, pd, axis=1) == 0))
            d = normalize(d[bi, di])
            p = points[bi]
            on = ADD[p[:, None, :], MUL[t[None, :, None], d[:, None, :]]]
            ids = np.empty((len(p), Q + 1), dtype=np.int32)
            ids[:, :Q] = self.index(on.reshape(-1, 7)).reshape(len(p), Q)
            ids[:, Q] = self.index(d)
            ids.sort(axis=1)
            assert np.all(ids[:, 0] == lo + bi)
            L[count:count + len(p)] = ids
            count += len(p)
        assert count == m
        lk = L[:, 0].astype(np.int64) * m + L[:, 1]
        order = np.argsort(lk)
        self.linekey = lk[order]
        assert np.all(np.diff(self.linekey) > 0)
        self.lines = L[order]
        del L, lk, order

    def neighbours(self):
        m = self.m
        N = np.empty((2 * m, Q + 1), dtype=np.int32)
        N[m:] = self.lines
        flat = self.lines.ravel()
        assert np.all(np.bincount(flat, minlength=m) == Q + 1)
        order = np.argsort(flat, kind="stable")
        order //= Q + 1
        N[:m] = order.reshape(m, Q + 1)
        N[:m] += m
        return N

    def index(self, V):
        k = key(V)
        i = np.searchsorted(self.keys, k)
        assert np.all(self.keys[i] == k)
        return i.astype(np.int32)

    def permutation(self, matrix):
        """the collineation given by a 7x7 matrix, on points and lines"""
        m = self.m
        img = np.empty(m, dtype=np.int32)
        M = np.array(matrix, dtype=np.uint8).reshape(7, 7)
        for lo in range(0, m, 100000):
            points = self.pts[lo:lo + 100000]
            V = np.zeros_like(points)
            for i in range(7):
                for j in range(7):
                    if M[i, j]:
                        V[:, i] = ADD[V[:, i], MUL[M[i, j], points[:, j]]]
            assert np.all(on_quadric(V))
            img[lo:lo + 100000] = self.index(normalize(V))
        out = np.empty(2 * m, dtype=np.int32)
        out[:m] = img
        for lo in range(0, m, 100000):
            W = np.sort(img[self.lines[lo:lo + 100000]], axis=1)
            k = W[:, 0].astype(np.int64) * m + W[:, 1]
            i = np.searchsorted(self.linekey, k)
            assert np.all(self.linekey[i] == k) and np.array_equal(self.lines[i], W)
            out[m + lo:m + lo + 100000] = m + i
        return out


def encode_sparse6(out, n, M):
    """M: (n, k) neighbour array with sorted rows"""
    w = max(1, (n - 1).bit_length())
    head = bytearray(b":")
    if n < 258048:
        head.append(126)
        head.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        head.extend((126, 126))
        head.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    out.write(bytes(head))
    carry = np.zeros(0, dtype=np.uint8)
    previous = 0
    powers = np.array([32, 16, 8, 4, 2, 1], dtype=np.uint8)
    for lo in range(0, n, 40000):
        rows = M[lo:lo + 40000]
        r, c = np.nonzero(rows < np.arange(lo, lo + len(rows))[:, None])
        if not len(r):
            continue
        v = r.astype(np.int64) + lo
        u = rows[r, c].astype(np.int64)
        before = np.concatenate([[previous], v[:-1]])
        previous = int(v[-1])
        jump = v - before
        size = 1 + (jump > 1)
        at = np.cumsum(size) - size
        items = np.zeros(int(size.sum()), dtype=np.int64)
        items[at + size - 1] = ((jump == 1).astype(np.int64) << w) | u
        far = jump > 1
        items[at[far]] = (1 << w) | v[far]
        bits = ((items[:, None] >> np.arange(w, -1, -1)) & 1).astype(np.uint8).ravel()
        bits = np.concatenate([carry, bits])
        whole = len(bits) // 6 * 6
        carry = bits[whole:].copy()
        out.write((bits[:whole].reshape(-1, 6) @ powers + 63).astype(np.uint8).tobytes())
    if len(carry):
        bits = np.concatenate([carry, np.ones(6 - len(carry), dtype=np.uint8)])
        out.write(bytes([int(bits @ powers) + 63]))
    out.write(b"\n")


def write(N, keep, partner, symmetries):
    """number the vertices in keep, drop the others, add the new edges and print graph and symmetries"""
    n, nn = len(N), len(keep)
    newid = np.full(n + 1, -1, dtype=np.int32)
    newid[keep] = np.arange(nn)
    rows = np.empty((nn, DEGREE), dtype=np.int32)
    for lo in range(0, nn, 200000):
        k = keep[lo:lo + 200000]
        r = np.concatenate([newid[N[k]], newid[partner[k]][:, None]], axis=1)
        r.sort(axis=1)
        assert np.all((r >= 0).sum(axis=1) == DEGREE)
        rows[lo:lo + len(k)] = r[:, -DEGREE:]
    out = sys.stdout.buffer
    encode_sparse6(out, nn, rows)
    for D in symmetries:
        perm = newid[D[keep]]
        assert perm.min() >= 0
        for lo in range(0, nn, 100000):
            out.write((" " if lo else "").encode() + " ".join(map(str, perm[lo:lo + 100000].tolist())).encode())
        out.write(b"\n")


def lines_on(H, points):
    """for each point, the numbers of its Q+1 lines, in the order of directions()"""
    p, d = H.pts[points], directions(H.pts[points])
    t = np.arange(Q, dtype=np.uint8)
    on = ADD[p[:, None, None, :], MUL[t[None, None, :, None], d[:, :, None, :]]]
    ids = np.concatenate([H.index(normalize(on.reshape(-1, 7))).reshape(len(p), Q + 1, Q),
                          H.index(normalize(d.reshape(-1, 7))).reshape(len(p), Q + 1, 1)], axis=2)
    ids.sort(axis=2)
    k = ids[:, :, 0].astype(np.int64) * H.m + ids[:, :, 1]
    i = np.searchsorted(H.linekey, k)
    assert np.all(H.linekey[i] == k)
    return i


def main():
    H = Hexagon()
    m, n = H.m, 2 * H.m
    N = H.neighbours()
    pts = H.pts
    # Hashimoto's subgraph H_1(Q)
    S = (pts[:, 4] == 0) & (pts[:, 5] == pts[:, 0])
    L1 = S[H.lines].any(axis=1)
    P1 = L1[N[:m] - m].all(axis=1)
    PH = ADD[ADD[pts[:, 0], pts[:, 2]], MUL[LAM, pts[:, 5]]] == 0
    base = np.concatenate([P1 | PH, L1 | PH[H.lines].all(axis=1)])
    assert np.all(base[N[~base]].sum(axis=1) == 1)                 # it is Q-regular
    # the lines of H_1(Q) inside the elliptic hyperplane section a + c + MU f = 0
    E = ADD[ADD[pts[:, 0], pts[:, 2]], MUL[MU, pts[:, 5]]] == 0
    inside = E[H.lines].all(axis=1)
    assert inside.sum() == Q**3 + 1 and E.sum() == (Q**3 + 1) * (Q + 1)
    spread = inside & ~base[m:]
    assert spread.sum() == Q**3 - Q**2
    points = np.unique(H.lines[spread])
    points = points[~base[points]]
    assert len(points) == Q * (Q**3 - Q**2)
    gone = base.copy()
    gone[points] = True
    gone[m:] |= spread
    # on a deleted point p write the direction of a line as x*u + y*v, where u is its spread line and v its line
    # outside H_1(Q); join the line (x, y) to the line (x, -y)
    partner = np.full(n, -1, dtype=np.int32)
    co = np.concatenate([[[0, 1]], [[1, t] for t in range(Q)]]).astype(np.int64)
    INVERSE = INV.astype(np.int64)
    for lo in range(0, len(points), 5000):
        L = lines_on(H, points[lo:lo + 5000])
        r = np.arange(len(L))
        assert np.all(spread[L].sum(axis=1) == 1) and np.all(base[m + L].sum(axis=1) == 1)
        iu, iv = np.argmax(spread[L], axis=1), np.argmax(base[m + L], axis=1)
        u, v = co[iu][:, None, :], co[iv][:, None, :]
        w = co[None, :, :]
        x = w[..., 0] * v[..., 1] - w[..., 1] * v[..., 0]
        y = u[..., 0] * w[..., 1] - u[..., 1] * w[..., 0]
        z = (x[..., None] * u - y[..., None] * v) % Q
        j = np.where(z[..., 0] == 0, 0, 1 + z[..., 1] * INVERSE[z[..., 0]] % Q)
        free = np.ones(L.shape, dtype=bool)
        free[r, iu] = free[r, iv] = False
        a, b = m + L[free], m + np.take_along_axis(L, j, axis=1)[free]
        assert np.all(a != b) and np.all(partner[a] == -1)
        partner[a] = b
    has = np.nonzero(partner >= 0)[0]
    assert np.array_equal(partner[partner[has]], has) and not gone[has].any()
    keep = np.nonzero(~gone)[0]
    write(N, keep, partner, [H.permutation(M) for M in SYMMETRIES])


if __name__ == "__main__":
    main()
