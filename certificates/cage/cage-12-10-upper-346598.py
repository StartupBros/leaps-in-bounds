"""Generator witness: a 12-regular graph of girth 10 on 346598 vertices.

Start from the incidence graph of the split Cayley hexagon H(11), girth 12.  Delete 58 orbits
(7714 lines) of a group of 133 collineations, no two deleted lines sharing a point, and join the 12 points of each deleted
line in pairs, the same way along the orbit.  A cycle of length 9 or less would need three new edges with paths of length two between
them, that is a hexagon of H(11) through three deleted lines with a chosen pair on each; the pairs below avoid that.
DATA has one row for each orbit: the points of one line as base-11 numbers, consecutive ones paired.

The rule (deleted vertices all on one side, with disjoint neighbourhoods) is nbcctwya's, leaps-in-bounds PR 1058; whole-orbit deletion is
romiogemeda's, PR 877; the pairing of neighbours is from Exoo et al., arXiv:2511.07247.  The field, hexagon and sparse6 routines are from
calderaprime's cage-13-11-upper-727948.py.
Output: sparse6 on the first line, then the automorphisms, one a line, as the images of 0, 1, 2, ...
"""
import sys
import numpy as np

Q = 11
DEGREE = 12
P, DEG, LOW = (11, 1, 0)
GROUP = [[[1, 0, 0, 0, 0, 0, 0], [0, 3, 7, 10, 0, 0, 0], [0, 10, 5, 5, 0, 0, 0], [0, 8, 0, 4, 0, 0, 0], [0, 0, 0, 0, 9, 0, 4], [0, 0, 0, 0, 5, 9, 1], [0, 0, 0, 0, 7, 8, 0]]]
DATA = """
1485 3083883 3076579 3088371 3075094 3080913 3078064 3082398 3086886 3079549 3085401 3084037
1774228 2330773 2463048 2887197 2199829 3151747 3019472 3414966 2067554 2595323 3282691 293326
1776001 2690442 3192933 3311062 2055302 3429312 280632 2293012 2808692 2926942 2174762 2572313
1780381 2918969 3205926 2051366 287078 3427246 2287327 3315981 2177393 2684339 2572953 2808914
1780326 2017673 2315102 3163521 2253568 3238365 2940815 2552449 237347 3475712 2864640 2628624
1774239 3081094 2401448 2614936 2882126 2042760 3348284 3454423 2508918 2973624 2148899 268521
1386 2748339 2741651 2746953 2752376 2749604 2745688 2743037 2740386 2750990 2744302 2739000
1775671 2857488 2248484 2020003 244453 3479802 2560246 3167919 3236680 2627676 2317245 2939559
1777465 194733 2345571 2752626 3515344 1972077 2166810 2734916 3141971 3336583 2540183 2947238
1783546 2794611 2706545 2120608 249117 3468493 2457549 3131552 3043607 2369604 3380548 2032663
1784712 1993294 2278689 2216517 3207254 224675 2774118 2711946 3269426 3492770 2503364 2998672
1784949 3098921 206778 2183622 3512235 2641211 2847868 2390279 2434554 1976965 3054525 3305578
1783645 3258800 2383134 2227671 3117978 2664899 2962515 2086849 2523956 3399622 2821693 317966
1781827 2726254 1970422 3147202 3335797 204688 2753919 2537659 2943845 3525723 2159017 2349064
1776397 2739997 2910398 3066037 170401 2102437 2428477 3392198 2584237 2258197 1946677 3221797
1780282 1883011 1896926 1794197 1838604 1926087 1853850 1824689 15246 1809443 1867765 1912172
1779567 3207169 2002999 2715469 3268098 223432 2224979 3490199 2777729 2493368 2999830 2271388
1776992 3526850 1975597 198726 3144160 2946765 2343767 2541041 3328124 2159682 2762680 2725126
1783291 2770211 2276025 3279038 2712890 3497410 3207076 2494518 2001663 233134 2220035 2988583
1776948 3462192 2359211 2025647 3042311 2795064 2111843 3128628 3375996 2707416 263340 2445528
1779505 2463133 2209165 2892793 3281126 2328768 3027158 2074800 3161402 3415370 2597498 296747
1784701 193578 2944695 3523856 3330399 3138152 1962186 2765879 2541347 2155643 2349100 2734804
1 307469 307461 307468 307470 307471 307466 307464 307462 307465 307467 307463
1783601 2011059 2863636 2317024 242220 3249318 3169480 2928712 2622868 2251827 3475445 2557792
1778328 1931998 1870530 1839796 1909976 1817774 1787040 1879242 1901264 1809062 23353 1848508
1452 1787764 1789216 1793572 1799380 1792120 1786312 1795024 1796476 1790668 1797928 1800832
1778262 2473869 3016598 3412917 2596255 3290531 299409 2077671 2199936 2336963 2894212 3153504
1782268 2909636 3231672 161139 2265443 1943286 2104425 2748618 2426461 2587479 3392811 3070654
1779556 3347100 2409922 3449774 2877785 263846 2980580 2615391 2512596 3083254 2043402 2146076
1778867 2624932 240603 2322201 2561352 3168145 2928994 3246366 2018139 2243980 3472328 2865414
1775924 2526740 2957841 2081119 2239904 2815028 3116505 2670884 319836 2382717 3260649 3403462
1781750 1994061 3486200 2222223 3274010 2715166 2780946 228283 2273362 2994588 2501645 3206778
1776981 3347594 2408370 2140190 2046371 2609197 2516709 3441413 2878708 269511 3079535 2985716
1782213 1914587 1899583 1885910 1855902 1870906 1812221 15004 1840898 1797217 1827225 1929591
1342 3382203 3386229 3391597 3392939 3390255 3387571 3394281 3388913 3383545 3384887 3395502
1774470 2875702 3453323 2151792 2983172 3345853 2607302 2044322 3076001 269852 2405672 2513142
1775660 1903194 1880930 22264 1853705 1832772 1825149 1909486 1930419 1797924 1859997 1804216
1776364 2481684 3355590 2312977 3540269 3003656 2650270 3187004 2128298 1959712 184679 2834949
1780980 2851808 3299376 2643974 3507089 1988693 207834 2181765 2389599 3059521 2436261 3091663
1780958 3343398 2047840 267003 2880705 2137820 2986536 2404702 3076516 3447898 2615154 2509202
1786170 2721566 2276066 2215698 2990043 222871 3496032 2498816 3212793 3273282 1992948 2767293
1780293 3456440 2117652 2022238 3374215 3132391 2795032 2456342 2698287 257917 2360928 3036977
1774272 2029725 2122796 2787779 3467403 3120331 255453 3374332 2362277 3041901 2694708 2455227
1784723 2376226 2232742 2822771 320628 3396828 2966255 3109739 2089258 2679287 2519710 3253223
1775605 3273277 2710737 2275676 2999267 3498007 3209477 2001787 2500527 2211997 226182 2774416
1780936 320364 2374430 3409277 2963524 2229879 2532291 2675632 3106744 2086538 2820183 3251295
1779699 2984595 2508746 2612872 3447255 2046207 3075411 2151543 3341798 2403410 2879259 266508
1782235 2272428 2777262 2489469 2216438 231803 3499137 3267455 3211344 2721272 1999397 2994303
1774338 2147546 2506234 3447746 2049393 275176 2406750 3075748 2619028 2878111 2976264 3349593
1778702 3089935 2644127 3509552 2400202 2846010 1980585 3306338 2183799 3049103 217855 2442365
1782290 2170029 3200388 2797887 2572530 3313732 2298135 2685874 2056685 289157 3427197 2925993
1783623 1862273 1887804 25531 1816293 1794513 1920474 1898694 1852714 1805403 1841824 1909584
1780304 181687 1960660 2836788 2656553 3003713 3365635 2127585 2474866 3184069 3531350 2309272
1784982 3203498 3429020 2800953 2172886 2060125 2575431 2285647 3316259 2913714 2688192 289905
1774261 3223797 2418432 2901651 1935334 2579505 161073 2096407 3062724 2257480 3384749 2740578
1779589 3229037 2584811 2745928 3390154 3068041 2423815 2906924 161117 2101702 2262819 1940706
1772935 3403278 2233725 3118180 2961111 2376274 2091176 2818562 2518823 318241 2676013 3260729
1772924 2167648 2918871 2291805 3312143 2575682 2058132 2685198 3202748 2809355 3436300 285208
"""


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


def main():
    H = Hexagon()
    m, n = H.m, 2 * H.m
    N = H.neighbours()
    pts = H.pts
    gone = np.zeros(n, dtype=bool)
    perms = [H.permutation(M) for M in GROUP]
    keys = np.array([r.split() for r in DATA.strip().split("\n")], dtype=np.int64)
    V = np.stack([keys // Q**(6 - i) % Q for i in range(7)], axis=-1).astype(np.uint8)
    points = H.index(V.reshape(-1, 7)).reshape(keys.shape)
    partner = np.full(n, -1, dtype=np.int32)
    count = 0
    # the images of the listed lines under the whole group: each element is a generator times an earlier one
    unit = tuple(int(i == j) for i in range(7) for j in range(7))
    seen, queue = {unit}, [(unit, points)]
    orbit = []
    while queue:
        g, s = queue.pop()
        orbit.append(s)
        for M, p in zip(GROUP, perms):
            h = []
            for i in range(7):
                for j in range(7):
                    x = 0
                    for t in range(7):
                        x = int(ADD[x, MUL[M[i][t], g[7 * t + j]]])
                    h.append(x)
            lead = int(INV[next(x for x in h if x)])
            h = tuple(int(MUL[lead, x]) for x in h)
            if h not in seen:
                seen.add(h)
                queue.append((h, p[s]))
    assert len(orbit) == 133
    for s in orbit:
        a, b = s[:, 0::2].ravel(), s[:, 1::2].ravel()
        assert np.all(partner[a] == -1) and np.all(partner[b] == -1)
        partner[a], partner[b] = b, a
        A, B = N[s[:, 0]], N[s[:, 1]]                              # the line through the first two points
        r, c = np.nonzero((A[:, :, None] == B[:, None, :]).any(axis=2))
        assert np.array_equal(r, np.arange(len(s)))
        i = A[r, c] - m
        assert all(np.all((H.lines[i] == s[:, j:j + 1]).any(axis=1)) for j in range(s.shape[1]))
        assert not gone[m + i].any()
        gone[m + i] = True
        count += len(i)
    assert count == 7714
    keep = np.nonzero(~gone)[0]
    assert len(keep) == 346598
    del pts
    write(N, keep, partner, perms)


if __name__ == "__main__":
    main()
