"""A 14-regular graph of girth 10 on 784018 vertices.

Start from the incidence graph of the split Cayley hexagon of order q=13 in its Hermitian
chart: a point is (a,b,c,d), a in F_q, b,c,d in F_q^2, up to scalars of F_q, with
Tr(b*conj(d)) + Norm(c) = 2*a^2. Points with a=0 are named (h,e), h one of q^3+1 lines at
infinity and e one of q+1 directions. Every other line passes through one point (h,e)
and has an intercept in F_q. Lines whose intercept times Re(z/kappa) is TARGET[e] are deleted
(z=C/B of the line at infinity h); they are pairwise disjoint. The q+1 points of each deleted line
are joined in pairs, by one matching PAIRS[e] for each direction. Directions with TARGET 0
keep all their lines. The lines of EXTRA are deleted and their points paired as well. The automorphisms printed after the sparse6 line are
(b,c,d) -> (alpha b, c+r b, (d-conj(r)c+(-Norm(r)/2+i s)b)/alpha).

The Hermitian chart, the classes of lines and one matching for each direction are yangyuwen-bri's, from
cage-12-10-upper-339792, leaps-in-bounds PR 1124. Deleting vertices of one side with disjoint neighbourhoods and
matching their neighbours is nbcctwya's, PR 1058.
"""
import sys
import numpy as np

q = 13
NU = 2            # i^2
KAPPA = (2, 1)     # norm 2
TARGET = [1, 0, 11, 12, 0, 7, 0, 0, 8, 11, 3, 4, 11, 12]
PAIRS = [
    [(0, 9), (1, 3), (2, 10), (4, 11), (5, 7), (6, 8), (12, 13)],
    [],
    [(0, 12), (1, 2), (3, 9), (4, 6), (5, 10), (7, 8), (11, 13)],
    [(0, 13), (1, 10), (2, 3), (4, 5), (6, 11), (7, 9), (8, 12)],
    [],
    [(0, 3), (1, 8), (2, 4), (5, 10), (6, 11), (7, 13), (9, 12)],
    [],
    [],
    [(0, 5), (1, 7), (2, 10), (3, 13), (4, 12), (6, 11), (8, 9)],
    [(0, 8), (1, 13), (2, 7), (3, 4), (5, 12), (6, 11), (9, 10)],
    [(0, 11), (1, 9), (2, 4), (3, 13), (5, 7), (6, 8), (10, 12)],
    [(0, 9), (1, 12), (2, 5), (3, 10), (4, 11), (6, 8), (7, 13)],
    [(0, 6), (1, 13), (2, 7), (3, 8), (4, 10), (5, 9), (11, 12)],
    [(0, 9), (1, 13), (2, 8), (3, 11), (4, 7), (5, 6), (10, 12)],
]
# further deleted lines, all of whose points are free: {pairs of positions: line numbers}; line INF*q+h is the line at infinity h
EXTRA = {
    ((0, 6), (1, 8), (2, 13), (3, 10), (4, 7), (5, 9), (11, 12)):
        [400036, 400037, 400038, 400039, 400040, 400041, 400042, 400043, 400044, 400045, 400046, 400047, 400048, 400218, 400219, 400220, 400221, 400222, 400223, 400224, 400225, 400226, 400227, 400228, 400229, 400230, 400400, 400401, 400402, 400403, 400404, 400405, 400406, 400407, 400408, 400409, 400410, 400411, 400412, 400582, 400583, 400584, 400585, 400586, 400587, 400588, 400589, 400590, 400591, 400592, 400593, 400594, 400764, 400765, 400766, 400767, 400768, 400769, 400770, 400771, 400772, 400773, 400774, 400775, 400776, 400946, 400947, 400948, 400949, 400950, 400951, 400952, 400953, 400954, 400955, 400956, 400957, 400958, 401128, 401129, 401130, 401131, 401132, 401133, 401134, 401135, 401136, 401137, 401138, 401139, 401140, 401310, 401311, 401312, 401313, 401314, 401315, 401316, 401317, 401318, 401319, 401320, 401321, 401322, 401492, 401493, 401494, 401495, 401496, 401497, 401498, 401499, 401500, 401501, 401502, 401503, 401504, 401674, 401675, 401676, 401677, 401678, 401679, 401680, 401681, 401682, 401683, 401684, 401685, 401686, 401856, 401857, 401858, 401859, 401860, 401861, 401862, 401863, 401864, 401865, 401866, 401867, 401868, 402038, 402039, 402040, 402041, 402042, 402043, 402044, 402045, 402046, 402047, 402048, 402049, 402050, 402220, 402221, 402222, 402223, 402224, 402225, 402226, 402227, 402228, 402229, 402230, 402231, 402232],
    ((0, 7), (1, 5), (2, 6), (3, 12), (4, 11), (8, 9), (10, 13)):
        [402233],
}
k, Q, H = q+1, q*q, q**3+1
INF = H*k
L = H*(Q+q+1)
AZ = INF+(Q-1)*Q*q
HALF = (q+1)//2
INV = [0]+[pow(x, q-2, q) for x in range(1, q)]
INVA = np.array(INV)


# elements of F_q^2 are pairs (x,y) of integers or arrays, meaning x+i*y
def mul(a, b):
    return (a[0]*b[0]+NU*a[1]*b[1]) % q, (a[0]*b[1]+a[1]*b[0]) % q


def add(a, b):
    return (a[0]+b[0]) % q, (a[1]+b[1]) % q


def neg(a):
    return -a[0] % q, -a[1] % q


def conj(a):
    return a[0], -a[1] % q


def norm(a):
    return (a[0]*a[0]-NU*a[1]*a[1]) % q


def inverse(a):
    m = INVA[norm(a)]
    return a[0]*m % q, -a[1]*m % q


def code(a):
    return a[0]+q*a[1]


def dec(x):
    return x % q, x//q


DIR = [(1, j) for j in range(q)]+[(0, 1)]
Z = [mul(KAPPA, mul(conj(b), inverse(b))) for b in DIR]
ZC = np.array([code(z) for z in Z])
WHICH = np.full(Q, -1)
WHICH[ZC] = np.arange(k)


def name(b, c, d):
    """Number of the point (1,b,c,d)."""
    cb, cc, cd = code(b), code(c), code(d)
    far = INF+((cb-1)*Q+cc)*q+mul(d, inverse(b))[1]
    return np.where(cb > 0, far, AZ+WHICH[cc]*Q+cd)


def lines():
    """The k points of every line with a finite point; line (h*k+e)*q+a is row (h*k+e)*q+a."""
    out = np.empty((INF*q, k), np.int32)
    h = np.arange(H-1)
    z, r = dec(h//q), h % q
    w = (-HALF*norm(z)) % q, r
    for e in range(k):
        f = mul(Z[e], conj(z))
        for a in range(q):
            row = (h*k+e)*q+a
            last = ((H-1)*k+e)*q+a
            for t in range(q):
                b = (a, t) if e == q else (t, (a+e*t) % q)
                c = add(mul(b, z), neg(Z[e]))
                out[row, t] = name((np.full(H-1, b[0]), np.full(H-1, b[1])), c, add(mul(b, w), f))
                out[last, t] = AZ+e*Q+code(b)
            out[row, q] = h*k+e
            out[last, q] = (H-1)*k+e
    return out


def point_map(alpha, r, s):
    """Images of all points."""
    img = np.empty(L, np.int64)
    ai = INV[alpha]
    a2 = ai*ai % q
    h = np.arange(H-1)
    z, t = dec(h//q), h % q
    zz = add(z, r)
    zz = zz[0]*ai % q, zz[1]*ai % q
    hh = code(zz)*q+(t+s-mul(conj(r), z)[1])*a2 % q
    hh = np.append(hh, H-1)
    for e in range(k):
        img[np.arange(H)*k+e] = hh*k+e
    x = np.arange(AZ-INF)
    b, c, t = dec(x//(Q*q)+1), dec(x//q % Q), x % q
    # d = b*w with Tr(b conj d) = 2-Norm(c), so Re w = (2-Norm(c))/(2 Norm(b))
    d = mul(b, ((2-norm(c))*HALF*INVA[norm(b)] % q, t))
    x = np.arange(L-AZ)
    c0 = dec(ZC[x//Q])
    zero = np.zeros(L-AZ, np.int64)
    b = np.concatenate([b[0], zero]), np.concatenate([b[1], zero])
    c = np.concatenate([c[0], c0[0]]), np.concatenate([c[1], c0[1]])
    d1 = dec(x % Q)
    d = np.concatenate([d[0], d1[0]]), np.concatenate([d[1], d1[1]])
    m = (-HALF*norm(r)) % q, s
    dd = add(add(d, neg(mul(conj(r), c))), mul(m, b))
    img[INF:] = name((alpha*b[0] % q, alpha*b[1] % q), add(c, mul(r, b)), (dd[0]*ai % q, dd[1]*ai % q))
    return img


def write_sparse6(n, blocks, out):
    """blocks: pairs (v, nb), v increasing vertices, nb their smaller neighbours, each row ascending."""
    w = (n-1).bit_length()
    head = [58, 126]+([] if n < 258048 else [126])
    head += [63+((n >> s) & 63) for s in ((12, 6, 0) if n < 258048 else (30, 24, 18, 12, 6, 0))]
    out.write(bytes(head))
    carry = np.zeros(0, np.uint8)
    prev = 0
    shifts = np.arange(w, -1, -1)
    val = np.array([32, 16, 8, 4, 2, 1], np.uint8)
    for v0, nb0 in blocks:
        for i in range(0, len(v0), 1 << 16):
            v, nb = v0[i:i+(1 << 16)], nb0[i:i+(1 << 16)].astype(np.int64)
            before = np.concatenate([[prev], v[:-1]])
            jump = v > before+1
            rec = np.full((len(v), nb.shape[1]+1), -1, np.int64)
            rec[jump, 0] = (1 << w) | v[jump]
            rec[:, 1:] = nb
            rec[~jump & (v > before), 1] |= 1 << w
            prev = int(v[-1])
            rec = rec[rec >= 0]
            bits = np.concatenate([carry, ((rec[:, None] >> shifts) & 1).astype(np.uint8).ravel()])
            m = len(bits)//6*6
            out.write(((bits[:m].reshape(-1, 6)*val).sum(1)+63).astype(np.uint8).tobytes())
            carry = bits[m:]
    if len(carry):
        bits = np.concatenate([carry, np.ones(6-len(carry), np.uint8)])
        out.write(bytes([63+int((bits*val).sum())]))
    out.write(b"\n")


def main():
    ln = lines()
    # intercept test
    slope = np.zeros(H, np.int64)
    slope[:H-1] = mul(dec(np.arange(H-1)//q), inverse(KAPPA))[0]
    row = np.arange(len(ln))
    h, e, a = row//q//k, row//q % k, row % q
    tar = np.array(TARGET)
    gone = (tar[e] > 0) & (a*slope[h] % q == tar[e])
    mate = np.full(L, -1, np.int64)
    for d in range(k):
        if not TARGET[d]:
            continue
        sel = np.flatnonzero(gone & (e == d))
        for x, y in PAIRS[d]:
            px, py = (ln[sel, q] if t == q else ln[sel, a[sel]*t % q] for t in (x, y))
            assert (mate[px] < 0).all() and (mate[py] < 0).all()
            mate[px], mate[py] = py, px
    ln = np.concatenate([ln, np.arange(INF, dtype=np.int32).reshape(H, k)])
    gone = np.concatenate([gone, np.zeros(H, bool)])
    for pairs, ids in EXTRA.items():
        sel = np.array(ids)
        assert not gone[sel].any()
        gone[sel] = True
        for x, y in pairs:
            px, py = ln[sel, x], ln[sel, y]
            assert (mate[px] < 0).all() and (mate[py] < 0).all()
            mate[px], mate[py] = py, px
    kept = np.flatnonzero(~gone)
    n = L+len(kept)
    assert n == 784018
    number = np.full(len(ln), -1, np.int64)
    number[kept] = L+np.arange(len(kept))
    out = sys.stdout.buffer
    v = np.flatnonzero((mate >= 0) & (mate < np.arange(L)))

    def blocks():
        yield v, mate[v][:, None]
        for i in range(0, len(kept), 1 << 18):
            s = kept[i:i+(1 << 18)]
            yield number[s], np.sort(ln[s], 1)

    write_sparse6(n, blocks(), out)
    # at[p,e]: for b != 0 the line of direction e through p, for b = 0 the one line through p with h = q^3
    at = np.full((L-INF, k), -1, np.int32)
    for t in range(q):
        ok = ln[:INF*q, t] < AZ
        at[ln[:INF*q][ok, t]-INF, e[ok]] = row[ok]
    top = row[h == H-1]
    for t in range(q):
        at[ln[top, t]-INF] = top[:, None]
    assert (at >= 0).all()
    fin = kept[kept < INF*q]
    # a point of each line that has b != 0 when h < q^3
    ref = np.where((h < H-1) & (ln[:INF*q, 0] >= AZ), ln[:INF*q, 1], ln[:INF*q, 0])[fin]
    paired = np.flatnonzero(mate >= 0)
    for alpha, r, s in [(1, mul((0, 1), KAPPA), 1), (2, (0, 0), 0)]:
        img = point_map(alpha, r, s)
        limg = number[np.concatenate([at[img[ref]-INF, img[ln[fin, q]] % k],
                                      INF*q+img[ln[kept[len(fin):], 0]]//k])]
        full = np.concatenate([img, limg])
        if (limg < 0).any() or (mate[img[paired]] != img[mate[paired]]).any():
            continue            # the further lines need not be invariant
        for i in range(0, n, 1 << 19):
            out.write((b" " if i else b"")+" ".join(map(str, full[i:i+(1 << 19)].tolist())).encode())
        out.write(b"\n")


if __name__ == "__main__":
    main()
