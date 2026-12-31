"""A 12-regular graph of girth 10 on 339659 vertices.

Start from the incidence graph of the split Cayley hexagon of order q=11 in its Hermitian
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

q = 11
NU = 2            # i^2
KAPPA = (2, 1)     # norm 2
TARGET = [1, 8, 10, 6, 6, 6, 7, 7, 7, 3, 5, 6]
PAIRS = [
    [(0, 4), (1, 9), (2, 6), (3, 11), (5, 10), (7, 8)],
    [(0, 6), (1, 9), (2, 8), (3, 11), (4, 10), (5, 7)],
    [(0, 1), (2, 9), (3, 11), (4, 10), (5, 6), (7, 8)],
    [(0, 4), (1, 7), (2, 8), (3, 9), (5, 11), (6, 10)],
    [(0, 10), (1, 7), (2, 9), (3, 4), (5, 6), (8, 11)],
    [(0, 1), (2, 10), (3, 9), (4, 6), (5, 8), (7, 11)],
    [(0, 5), (1, 10), (2, 7), (3, 4), (6, 9), (8, 11)],
    [(0, 8), (1, 11), (2, 10), (3, 7), (4, 6), (5, 9)],
    [(0, 2), (1, 6), (3, 7), (4, 8), (5, 9), (10, 11)],
    [(0, 9), (1, 11), (2, 6), (3, 7), (4, 8), (5, 10)],
    [(0, 8), (1, 9), (2, 6), (3, 4), (5, 11), (7, 10)],
    [(0, 4), (1, 5), (2, 6), (3, 11), (7, 8), (9, 10)],
]
# further deleted lines, all of whose points are free: {pairs of positions: line numbers}; line INF*q+h is the line at infinity h
EXTRA = {
    ((0, 8), (1, 9), (2, 11), (3, 10), (4, 7), (5, 6)):
        [175692],
    ((0, 10), (1, 3), (2, 5), (4, 11), (6, 9), (7, 8)):
        [175703],
    ((0, 9), (1, 10), (2, 11), (3, 8), (4, 7), (5, 6)):
        [175714],
    ((0, 8), (1, 7), (2, 6), (3, 9), (4, 11), (5, 10)):
        [175725],
    ((0, 9), (1, 3), (2, 11), (4, 5), (6, 7), (8, 10)):
        [175736],
    ((0, 10), (1, 5), (2, 6), (3, 9), (4, 11), (7, 8)):
        [175747],
    ((0, 8), (1, 10), (2, 3), (4, 9), (5, 7), (6, 11)):
        [175758],
    ((0, 11), (1, 4), (2, 10), (3, 7), (5, 9), (6, 8)):
        [175769],
    ((0, 4), (1, 9), (2, 8), (3, 5), (6, 11), (7, 10)):
        [175781],
    ((0, 10), (1, 8), (2, 5), (3, 7), (4, 6), (9, 11)):
        [175791],
    ((0, 4), (1, 6), (2, 5), (3, 8), (7, 11), (9, 10)):
        [175802],
    ((0, 8), (1, 7), (2, 6), (3, 5), (4, 11), (9, 10)):
        [175813],
    ((0, 8), (1, 2), (3, 6), (4, 10), (5, 11), (7, 9)):
        [175824, 175829, 175965, 176088, 176091, 176097, 176223, 176224, 176230, 176356, 176360, 176361, 176486, 176489, 176621, 176754, 176757, 176881, 176884, 177017, 177018, 177019, 177022, 177144, 177149, 177153],
    ((0, 6), (1, 5), (2, 3), (4, 11), (7, 8), (9, 10)):
        [175825, 175960, 176624, 176751, 176758],
    ((0, 8), (1, 11), (2, 5), (3, 6), (4, 10), (7, 9)):
        [175826, 175957, 175961, 175966, 176089, 176090, 176092, 176227, 176362, 176484, 176488, 176490, 176494, 176617, 176625, 176753, 176756, 176880, 176883, 176886, 177012, 177146],
    ((0, 6), (1, 2), (3, 5), (4, 11), (7, 8), (9, 10)):
        [175827, 175830],
    ((0, 6), (1, 2), (3, 5), (4, 11), (7, 9), (8, 10)):
        [175828],
    ((0, 8), (1, 2), (3, 6), (4, 11), (5, 7), (9, 10)):
        [175831, 176093, 176228, 176353, 176885, 177013],
    ((0, 8), (1, 11), (2, 4), (3, 6), (5, 7), (9, 10)):
        [175832, 175833, 176493, 176619, 176748, 176752, 177148, 177150],
    ((0, 6), (1, 11), (2, 4), (3, 5), (7, 9), (8, 10)):
        [175834, 176359, 176618],
    ((0, 8), (1, 2), (3, 6), (4, 7), (5, 11), (9, 10)):
        [175956, 176095, 176485, 176487, 177014, 177015, 177151],
    ((0, 6), (1, 4), (2, 3), (5, 11), (7, 9), (8, 10)):
        [175958, 176098],
    ((0, 6), (1, 11), (2, 4), (3, 5), (7, 8), (9, 10)):
        [175959, 177147],
    ((0, 6), (1, 8), (2, 3), (4, 7), (5, 11), (9, 10)):
        [175962, 175963, 176222, 176749, 176750, 177154],
    ((0, 6), (1, 8), (2, 5), (3, 10), (4, 11), (7, 9)):
        [175964, 176354, 176620, 176622, 177020, 177145],
    ((0, 6), (1, 4), (2, 3), (5, 11), (7, 8), (9, 10)):
        [176094, 176229, 176623, 176889],
    ((0, 8), (1, 11), (2, 5), (3, 6), (4, 7), (9, 10)):
        [176096, 176225, 176492, 176616, 176888],
    ((0, 6), (1, 8), (2, 3), (4, 11), (5, 7), (9, 10)):
        [176220, 176221, 176355, 176358, 176491],
    ((0, 6), (1, 2), (3, 8), (4, 7), (5, 11), (9, 10)):
        [176226, 176357],
    ((0, 6), (1, 8), (2, 3), (4, 10), (5, 11), (7, 9)):
        [176352],
    ((0, 6), (1, 2), (3, 8), (4, 11), (5, 7), (9, 10)):
        [176626],
    ((0, 6), (1, 2), (3, 8), (4, 10), (5, 11), (7, 9)):
        [176755, 176887, 177152],
    ((0, 6), (1, 8), (2, 4), (3, 10), (5, 11), (7, 9)):
        [176882, 177021],
    ((0, 6), (1, 11), (2, 5), (3, 8), (4, 7), (9, 10)):
        [176890, 177016],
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
    assert n == 339659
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
    for alpha, r, s in [(1, mul((0, 1), KAPPA), 0), (1, (0, 0), 1), (2, (0, 0), 0)]:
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
