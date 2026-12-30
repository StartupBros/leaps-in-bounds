"""A 16-regular graph of girth 11 on 2,068,464 vertices, cut from Hashimoto's subgraph H_1(16) of the split Cayley hexagon.

H_1(16) (16-regular, girth 12, 2,072,064 vertices) is what is left of H(16) after deleting the lines that meet {e = 0, f = a},
the points then on no line, the points of a + c + f = 0 and the lines inside that hyperplane.  Let L be the line through
(0,0,1,0,0,0,0) and (0,0,1,0,0,0,1).  No vertex at distance 2 or less from L is in H_1(16).  The 16 long root elations with
centre L, E(0) to E(15), fix every vertex at distance at most 3 from L; the points of L are numbered so that point i is
(0,0,1,0,0,0,i).  For i = 1..15 delete the 240 points x of H_1(16) at distance 3 from L behind point i, and join each of the 16 lines
y on such an x to the line E(i) y.  3600 points go, and the 16 lines on each are joined in 8 pairs.
Output: sparse6, then three automorphisms (a torus element, a root element and the Frobenius map).  Needs numpy."""
import sys
import numpy as np

Q = 16
P, DEG, LOW = (2, 4, 3)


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


def elation(u, v, t):
    """matrix of x -> x + t (B(x,u) v + B(x,v) u), B the bilinear form of a^2 + be + cf + dg, characteristic 2"""
    other = [0, 4, 5, 6, 1, 2, 3]
    M = np.eye(7, dtype=np.uint8)
    for j in range(1, 7):
        for i in range(7):
            M[i, j] = ADD[M[i, j], MUL[t, ADD[MUL[u[other[j]], v[i]], MUL[v[other[j]], u[i]]]]]
    return M


def main():
    H = Hexagon()
    N = H.neighbours()
    m, n, pts, on = H.m, 2 * H.m, H.pts, H.lines
    a, c, e, f = pts[:, 0], pts[:, 2], pts[:, 4], pts[:, 5]
    line = ((e == 0) & (f == a))[on].any(axis=1)
    point = line[N[:m] - m].all(axis=1)
    plane = ADD[ADD[a, c], f] == 0
    gone = np.concatenate([point | plane, line | plane[on].all(axis=1)])
    assert np.all((~gone)[N[~gone]].sum(axis=1) == Q)                       # H_1(16)
    inside = ~gone
    u, v = [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1]
    number = H.index(np.array([[0, 0, 1, 0, 0, 0, i] for i in range(Q)], dtype=np.uint8))
    L = next(int(l) for l in N[number[0]] if l in N[number[1]])
    assert gone[N[L]].all() and gone[N[N[L]]].all()
    partner = np.full(n, -1, dtype=np.int32)
    for i in range(1, Q):
        E = H.permutation(elation(u, v, i))
        w = N[number[i]]
        x = np.unique(N[w[w != L]])
        x = x[inside[x]]
        assert len(x) == 240 and np.array_equal(E[x], x)
        y = N[x][inside[N[x]]]
        assert len(y) == 240 * Q and np.all(partner[y] == -1)
        partner[y] = E[y]
        gone[x] = True
    keep = np.nonzero(~gone)[0]
    has = np.nonzero(partner >= 0)[0]
    assert not gone[has].any() and np.array_equal(partner[partner[has]], has) and np.all(partner[has] != has)
    new = np.full(n + 1, -1, dtype=np.int32)
    new[keep] = np.arange(len(keep))
    rows = np.sort(np.concatenate([new[N[keep]], new[partner[keep]][:, None]], axis=1), axis=1)
    assert np.all((rows >= 0).sum(axis=1) == Q)
    out = sys.stdout.buffer
    encode_sparse6(out, len(keep), rows[:, 2:])
    t, s = 2, int(INV[2])
    torus = np.diag([1, s, 1, t, t, 1, s])                                  # (b,c,d,e,f,g) -> (b/t, c, td, te, f, g/t)
    root = np.eye(7, dtype=int)                                             # b -> b + d, g -> g + e
    root[1, 3] = root[6, 4] = 1
    square = H.index(MUL[np.arange(Q), np.arange(Q)][pts])                  # the Frobenius map, on points and then on lines
    image = np.sort(square[on], axis=1)
    k = np.searchsorted(H.linekey, image[:, 0].astype(np.int64) * m + image[:, 1])
    assert np.array_equal(on[k], image)
    for g in (H.permutation(torus), H.permutation(root), np.concatenate([square, m + k])):
        r = new[g[keep]]
        assert r.min() >= 0
        out.write((" ".join(map(str, r.tolist())) + "\n").encode())


if __name__ == "__main__":
    main()
