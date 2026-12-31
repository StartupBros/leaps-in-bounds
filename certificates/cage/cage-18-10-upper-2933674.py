"""An 18-regular graph of girth 10 on 2933674 vertices.

Start from the incidence graph of the split Cayley hexagon of order q=17 in its Hermitian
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

q = 17
NU = 3            # i^2
KAPPA = (6, 0)     # norm 2
TARGET = [1, 5, 12, 5, 11, 12, 1, 3, 12, 7, 16, 1, 7, 8, 14, 7, 14, 14]
PAIRS = [
    [(0, 12), (1, 5), (2, 4), (3, 16), (6, 7), (8, 11), (9, 15), (10, 17), (13, 14)],
    [(0, 7), (1, 5), (2, 8), (3, 17), (4, 11), (6, 12), (9, 13), (10, 15), (14, 16)],
    [(0, 13), (1, 6), (2, 9), (3, 17), (4, 10), (5, 14), (7, 16), (8, 12), (11, 15)],
    [(0, 6), (1, 15), (2, 11), (3, 12), (4, 10), (5, 14), (7, 16), (8, 13), (9, 17)],
    [(0, 9), (1, 16), (2, 7), (3, 10), (4, 15), (5, 17), (6, 11), (8, 13), (12, 14)],
    [(0, 1), (2, 7), (3, 12), (4, 9), (5, 10), (6, 11), (8, 17), (13, 15), (14, 16)],
    [(0, 17), (1, 10), (2, 15), (3, 14), (4, 9), (5, 6), (7, 8), (11, 16), (12, 13)],
    [(0, 16), (1, 10), (2, 6), (3, 9), (4, 8), (5, 15), (7, 12), (11, 13), (14, 17)],
    [(0, 8), (1, 7), (2, 13), (3, 9), (4, 15), (5, 6), (10, 11), (12, 16), (14, 17)],
    [(0, 11), (1, 5), (2, 13), (3, 17), (4, 14), (6, 15), (7, 8), (9, 10), (12, 16)],
    [(0, 4), (1, 14), (2, 8), (3, 17), (5, 9), (6, 16), (7, 13), (10, 12), (11, 15)],
    [(0, 10), (1, 3), (2, 14), (4, 5), (6, 16), (7, 12), (8, 9), (11, 15), (13, 17)],
    [(0, 14), (1, 11), (2, 16), (3, 10), (4, 5), (6, 9), (7, 17), (8, 13), (12, 15)],
    [(0, 11), (1, 12), (2, 5), (3, 10), (4, 17), (6, 15), (7, 14), (8, 9), (13, 16)],
    [(0, 4), (1, 9), (2, 17), (3, 15), (5, 11), (6, 8), (7, 14), (10, 16), (12, 13)],
    [(0, 10), (1, 3), (2, 6), (4, 17), (5, 7), (8, 14), (9, 11), (12, 13), (15, 16)],
    [(0, 5), (1, 4), (2, 6), (3, 13), (7, 17), (8, 14), (9, 15), (10, 16), (11, 12)],
    [(0, 12), (1, 7), (2, 8), (3, 5), (4, 11), (6, 17), (9, 13), (10, 16), (14, 15)],
]
# further deleted lines, all of whose points are free: {pairs of positions: line numbers}; line INF*q+h is the line at infinity h
EXTRA = {
    ((0, 2), (1, 7), (3, 8), (4, 14), (5, 6), (9, 11), (10, 16), (12, 17), (13, 15)):
        [1503684, 1503685, 1503686, 1503687, 1503688, 1503689, 1503690, 1503691, 1503692, 1503693, 1503694, 1503695, 1503696, 1503697, 1503698, 1503699, 1503700, 1503973, 1503974, 1503975, 1503976, 1503977, 1503978, 1503979, 1503980, 1503981, 1503982, 1503983, 1503984, 1503985, 1503986, 1503987, 1503988, 1503989, 1504262, 1504263, 1504264, 1504265, 1504266, 1504267, 1504268, 1504269, 1504270, 1504271, 1504272, 1504273, 1504274, 1504275, 1504276, 1504277, 1504278, 1504551, 1504552, 1504553, 1504554, 1504555, 1504556, 1504557, 1504558, 1504559, 1504560, 1504561, 1504562, 1504563, 1504564, 1504565, 1504566, 1504567, 1504840, 1504841, 1504842, 1504843, 1504844, 1504845, 1504846, 1504847, 1504848, 1504849, 1504850, 1504851, 1504852, 1504853, 1504854, 1504855, 1504856, 1505129, 1505130, 1505131, 1505132, 1505133, 1505134, 1505135, 1505136, 1505137, 1505138, 1505139, 1505140, 1505141, 1505142, 1505143, 1505144, 1505145, 1505418, 1505419, 1505420, 1505421, 1505422, 1505423, 1505424, 1505425, 1505426, 1505427, 1505428, 1505429, 1505430, 1505431, 1505432, 1505433, 1505434, 1505707, 1505708, 1505709, 1505710, 1505711, 1505712, 1505713, 1505714, 1505715, 1505716, 1505717, 1505718, 1505719, 1505720, 1505721, 1505722, 1505723, 1505996, 1505997, 1505998, 1505999, 1506000, 1506001, 1506002, 1506003, 1506004, 1506005, 1506006, 1506007, 1506008, 1506009, 1506010, 1506011, 1506012, 1506285, 1506286, 1506287, 1506288, 1506289, 1506290, 1506291, 1506292, 1506293, 1506294, 1506295, 1506296, 1506297, 1506298, 1506299, 1506300, 1506301, 1506574, 1506575, 1506576, 1506577, 1506578, 1506579, 1506580, 1506581, 1506582, 1506583, 1506584, 1506585, 1506586, 1506587, 1506588, 1506589, 1506590, 1506863, 1506864, 1506865, 1506866, 1506867, 1506868, 1506869, 1506870, 1506871, 1506872, 1506873, 1506874, 1506875, 1506876, 1506877, 1506878, 1506879, 1507152, 1507153, 1507154, 1507155, 1507156, 1507157, 1507158, 1507159, 1507160, 1507161, 1507162, 1507163, 1507164, 1507165, 1507166, 1507167, 1507168, 1507441, 1507442, 1507443, 1507444, 1507445, 1507446, 1507447, 1507448, 1507449, 1507450, 1507451, 1507452, 1507453, 1507454, 1507455, 1507456, 1507457, 1507730, 1507731, 1507732, 1507733, 1507734, 1507735, 1507736, 1507737, 1507738, 1507739, 1507740, 1507741, 1507742, 1507743, 1507744, 1507745, 1507746, 1508019, 1508020, 1508021, 1508022, 1508023, 1508024, 1508025, 1508026, 1508027, 1508028, 1508029, 1508030, 1508031, 1508032, 1508033, 1508034, 1508035, 1508308, 1508309, 1508310, 1508311, 1508312, 1508313, 1508314, 1508315, 1508316, 1508317, 1508318, 1508319, 1508320, 1508321, 1508322, 1508323, 1508324],
    ((0, 10), (1, 7), (2, 3), (4, 12), (5, 13), (6, 14), (8, 9), (11, 15), (16, 17)):
        [1508597],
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
    assert n == 2933674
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
    for alpha, r, s in [(1, mul((0, 1), KAPPA), 0), (1, (0, 0), 1), (3, (0, 0), 0)]:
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
