"""A 20-regular graph of girth 10 on 5155480 vertices.

Start from the incidence graph of the split Cayley hexagon of order q=19 in its Hermitian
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

q = 19
NU = 2            # i^2
KAPPA = (2, 1)     # norm 2
TARGET = [1, 6, 0, 0, 0, 10, 9, 0, 16, 11, 10, 0, 11, 0, 11, 0, 14, 0, 15, 0]
PAIRS = [
    [(0, 5), (1, 19), (2, 9), (3, 12), (4, 16), (6, 14), (7, 8), (10, 15), (11, 18), (13, 17)],
    [(0, 13), (1, 3), (2, 9), (4, 19), (5, 18), (6, 8), (7, 11), (10, 14), (12, 16), (15, 17)],
    [],
    [],
    [],
    [(0, 2), (1, 5), (3, 18), (4, 13), (6, 17), (7, 9), (8, 19), (10, 14), (11, 16), (12, 15)],
    [(0, 4), (1, 6), (2, 16), (3, 14), (5, 10), (7, 18), (8, 9), (11, 17), (12, 13), (15, 19)],
    [],
    [(0, 13), (1, 16), (2, 19), (3, 7), (4, 11), (5, 12), (6, 14), (8, 18), (9, 15), (10, 17)],
    [(0, 9), (1, 18), (2, 8), (3, 4), (5, 16), (6, 19), (7, 15), (10, 17), (11, 13), (12, 14)],
    [(0, 1), (2, 6), (3, 12), (4, 16), (5, 10), (7, 14), (8, 18), (9, 19), (11, 15), (13, 17)],
    [],
    [(0, 13), (1, 11), (2, 5), (3, 6), (4, 8), (7, 12), (9, 14), (10, 17), (15, 16), (18, 19)],
    [],
    [(0, 8), (1, 10), (2, 4), (3, 18), (5, 17), (6, 9), (7, 11), (12, 15), (13, 14), (16, 19)],
    [],
    [(0, 2), (1, 6), (3, 17), (4, 13), (5, 9), (7, 14), (8, 16), (10, 15), (11, 12), (18, 19)],
    [],
    [(0, 12), (1, 16), (2, 5), (3, 17), (4, 10), (6, 9), (7, 11), (8, 19), (13, 14), (15, 18)],
    [],
]
# further deleted lines, all of whose points are free: {pairs of positions: line numbers}; line INF*q+h is the line at infinity h
EXTRA = {
    ((0, 3), (1, 12), (2, 4), (5, 18), (6, 9), (7, 17), (8, 10), (11, 19), (13, 14), (15, 16)):
        [2606800, 2606801, 2606802, 2606803, 2606804, 2606805, 2606806, 2606807, 2606808, 2606809, 2606810, 2606811, 2606812, 2606813, 2606814, 2606815, 2606816, 2606817, 2606818, 2607180, 2607181, 2607182, 2607183, 2607184, 2607185, 2607186, 2607187, 2607188, 2607189, 2607190, 2607191, 2607192, 2607193, 2607194, 2607195, 2607196, 2607197, 2607198, 2607560, 2607561, 2607562, 2607563, 2607564, 2607565, 2607566, 2607567, 2607568, 2607569, 2607570, 2607571, 2607572, 2607573, 2607574, 2607575, 2607576, 2607577, 2607578, 2607940, 2607941, 2607942, 2607943, 2607944, 2607945, 2607946, 2607947, 2607948, 2607949, 2607950, 2607951, 2607952, 2607953, 2607954, 2607955, 2607956, 2607957, 2607958, 2608320, 2608321, 2608322, 2608323, 2608324, 2608325, 2608326, 2608327, 2608328, 2608329, 2608330, 2608331, 2608332, 2608333, 2608334, 2608335, 2608336, 2608337, 2608338, 2608700, 2608701, 2608702, 2608703, 2608704, 2608705, 2608706, 2608707, 2608708, 2608709, 2608710, 2608711, 2608712, 2608713, 2608714, 2608715, 2608716, 2608717, 2608718, 2609080, 2609081, 2609082, 2609083, 2609084, 2609085, 2609086, 2609087, 2609088, 2609089, 2609090, 2609091, 2609092, 2609093, 2609094, 2609095, 2609096, 2609097, 2609098, 2609460, 2609461, 2609462, 2609463, 2609464, 2609465, 2609466, 2609467, 2609468, 2609469, 2609470, 2609471, 2609472, 2609473, 2609474, 2609475, 2609476, 2609477, 2609478, 2609840, 2609841, 2609842, 2609843, 2609844, 2609845, 2609846, 2609847, 2609848, 2609849, 2609850, 2609851, 2609852, 2609853, 2609854, 2609855, 2609856, 2609857, 2609858, 2610220, 2610221, 2610222, 2610223, 2610224, 2610225, 2610226, 2610227, 2610228, 2610229, 2610230, 2610231, 2610232, 2610233, 2610234, 2610235, 2610236, 2610237, 2610238, 2610600, 2610601, 2610602, 2610603, 2610604, 2610605, 2610606, 2610607, 2610608, 2610609, 2610610, 2610611, 2610612, 2610613, 2610614, 2610615, 2610616, 2610617, 2610618, 2610980, 2610981, 2610982, 2610983, 2610984, 2610985, 2610986, 2610987, 2610988, 2610989, 2610990, 2610991, 2610992, 2610993, 2610994, 2610995, 2610996, 2610997, 2610998, 2611360, 2611361, 2611362, 2611363, 2611364, 2611365, 2611366, 2611367, 2611368, 2611369, 2611370, 2611371, 2611372, 2611373, 2611374, 2611375, 2611376, 2611377, 2611378, 2611740, 2611741, 2611742, 2611743, 2611744, 2611745, 2611746, 2611747, 2611748, 2611749, 2611750, 2611751, 2611752, 2611753, 2611754, 2611755, 2611756, 2611757, 2611758, 2612120, 2612121, 2612122, 2612123, 2612124, 2612125, 2612126, 2612127, 2612128, 2612129, 2612130, 2612131, 2612132, 2612133, 2612134, 2612135, 2612136, 2612137, 2612138, 2612500, 2612501, 2612502, 2612503, 2612504, 2612505, 2612506, 2612507, 2612508, 2612509, 2612510, 2612511, 2612512, 2612513, 2612514, 2612515, 2612516, 2612517, 2612518, 2612880, 2612881, 2612882, 2612883, 2612884, 2612885, 2612886, 2612887, 2612888, 2612889, 2612890, 2612891, 2612892, 2612893, 2612894, 2612895, 2612896, 2612897, 2612898, 2613260, 2613261, 2613262, 2613263, 2613264, 2613265, 2613266, 2613267, 2613268, 2613269, 2613270, 2613271, 2613272, 2613273, 2613274, 2613275, 2613276, 2613277, 2613278, 2613640, 2613641, 2613642, 2613643, 2613644, 2613645, 2613646, 2613647, 2613648, 2613649, 2613650, 2613651, 2613652, 2613653, 2613654, 2613655, 2613656, 2613657, 2613658],
    ((0, 10), (1, 13), (2, 18), (3, 19), (4, 14), (5, 6), (7, 15), (8, 12), (9, 11), (16, 17)):
        [2613659],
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
    assert n == 5155480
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
