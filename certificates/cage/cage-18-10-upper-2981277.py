"""Generator witness: a 18-regular graph of girth 10 on 2981277 vertices.

Start from the incidence graph of the split Cayley hexagon H(17), girth 12.  Delete 39 orbits
(35919 lines) of a group of 921 collineations, no two deleted lines sharing a point, and join the 18 points of each deleted
line in pairs, the same way along the orbit.  A cycle of length 9 or less would need three new edges with paths of length two between
them, that is a hexagon of H(17) through three deleted lines with a chosen pair on each; the pairs below avoid that.
DATA has one row for each orbit: the points of one line as base-17 numbers, consecutive ones paired.

The rule (deleted vertices all on one side, with disjoint neighbourhoods) is nbcctwya's, leaps-in-bounds PR 1058; whole-orbit deletion is
romiogemeda's, PR 877; the pairing of neighbours is from Exoo et al., arXiv:2511.07247.  The field, hexagon and sparse6 routines are from
calderaprime's cage-13-11-upper-727948.py.
Output: sparse6 on the first line, then the automorphisms, one a line, as the images of 0, 1, 2, ...
"""
import sys
import numpy as np

Q = 17
DEGREE = 18
P, DEG, LOW = (17, 1, 0)
GROUP = [[[1, 0, 0, 0, 0, 0, 0], [0, 8, 3, 7, 0, 0, 0], [0, 3, 6, 8, 0, 0, 0], [0, 9, 16, 7, 0, 0, 0], [0, 0, 0, 0, 16, 0, 11], [0, 0, 0, 0, 6, 10, 1], [0, 0, 0, 0, 16, 8, 5]], [[1, 0, 0, 0, 0, 0, 0], [0, 5, 1, 11, 0, 0, 0], [0, 6, 8, 16, 0, 0, 0], [0, 6, 14, 4, 0, 0, 0], [0, 0, 0, 0, 12, 4, 2], [0, 0, 0, 0, 14, 5, 4], [0, 0, 0, 0, 13, 3, 0]]]
DATA = """
24216178 46519787 44178037 33992657 31650907 40002327 42344077 34909637 35826617 2342039 47436767 29816947 38168367 39085347 43261057 27475197 26558217 30733927
24189866 37266334 34566156 45538823 31777833 31098224 28994134 39370713 40054946 42154123 42838645 2104379 28393133 47642913 33881923 36587014 26293956 44859214
24206357 26966834 41666836 37655380 33649126 28302252 34984544 45673090 40326216 47008508 38990798 32308506 44337672 2760477 43002254 30973088 29637670 36319962
24157361 42542912 35972225 2021045 38506024 33350281 26178406 40526780 30816482 28795437 43144100 37988357 45165145 31334149 45761131 47698655 28199451 35371037
24167265 28860353 32460630 27772455 41436239 35733861 45036516 39334138 47216936 46124125 26679644 34645963 38246529 40343428 43943705 33553441 29952875 2512668
24147573 34189116 31949587 1913214 25977266 41991130 37843589 27890480 33779280 46050526 43815910 29715260 39751890 36013896 44225746 40161726 47880219 30124807
24142566 2286585 30360758 37357244 29494030 32642430 27295879 47501841 34292365 33425637 44353441 43570234 46635113 36574037 40505644 39638916 26429151 41288851
24177096 1606976 30520901 35257730 43395630 40181967 41788654 27390759 48132459 46525772 33734564 36864706 25783783 28913925 38658512 45002317 32127588 37051536
24216416 31024899 2435675 32035515 37419228 27578897 46332753 26568281 28589513 41875846 33046131 45321848 38429844 40865230 35481517 36492133 47343369 42886462
5066 35497190 35526719 35570868 35501967 35546405 35531496 35516876 35521653 35536562 35561025 35511810 35575645 35507033 35541339 35565802 35551182 35555959
24211494 32325288 41091321 32893717 30420523 1993488 28025937 34803684 43480994 41576229 36708449 28510845 26121172 45875580 39098122 47780634 37193357 45390672
24176875 43390496 48152179 46564855 33700241 35287276 1587324 32112917 37041778 25764199 40216137 41803461 36874600 27351523 44977820 30525882 28938558 38629102
24186976 46366808 34433505 41110085 36124903 37811099 1691398 29177071 39502497 27485673 43067822 41381337 30868180 25878085 32742396 32554665 48057917 44758931
24206493 27463132 46512193 33966873 44134352 2382754 39924931 43260178 35798742 29757452 30715147 39050757 31589321 38093062 34841047 26505437 47386367 42302483
24186806 2456381 47293053 27590988 33053190 26643187 46344963 37483781 42862173 40883050 35420848 36452170 32021579 28622310 41914372 38431582 30990257 45313641
4930 46909817 46865447 46885167 46890097 46895027 46880237 46934178 46855587 46919677 46860517 46904887 46899957 46870377 46924607 46914747 46875307 46929537
24157293 46405533 41355343 43096058 30864388 1740715 34411200 32758919 44748339 39466014 32521582 48062438 41118295 25814487 27555202 37808820 36151626 29212396
24157344 29158115 46385932 34479744 1750541 41389785 25824364 41142622 32570763 27491384 39480804 37813784 30820222 36146764 44718912 32817926 48052663 43056805
24163725 47437677 30713094 39077842 42308165 33948330 34895468 29765956 35759085 46490828 2371908 27398961 44118920 38125791 43255303 39941459 31576711 26530720
24177011 35262847 28904303 1631541 25725031 41832786 38653514 27356283 33714827 40201534 48191330 45012058 30535555 32083575 36894099 43380806 46560078 37022262
24211426 46613040 32656414 2290580 34308848 40463256 29495400 27288630 41328777 30365834 44406270 37386052 39592822 33438414 43535547 47483474 36515618 26418196
24201604 43029070 34440109 29208614 36163059 37802488 27485375 25845946 44756933 32492385 46396362 41170069 41389641 1728152 39441917 32795478 48036080 30852956
24181971 27264462 2337296 32595526 46661819 33424531 43579328 36507022 39668121 26435457 47490535 37335738 30346953 41330755 34258160 44412957 29513035 40501750
24147403 39936714 43191211 33920720 38097161 47367941 44113444 31583543 27406813 2342090 42273891 26489493 46450621 29743990 39014481 34842953 35760273 30666223
4947 45497253 45453019 45438178 45457677 45477465 45472518 45448072 45511805 45482412 45516752 45501911 45492306 45443125 45487359 45506858 45467571 45462624
24196532 27036365 34135803 44074785 36975347 25616593 29876198 42654724 38395119 31295970 32715742 46914329 45494557 1420061 39815180 41234952 35555575 28456137
24216433 31039655 33026496 40884899 37473288 28579704 36438107 45331691 27628044 2460240 26592863 35486447 46283351 31991315 42871740 41920080 38424948 47318821
24142515 28583340 47305848 31060954 36476015 42870225 27604191 26625042 33019252 35413345 41891076 45347839 37455164 38434313 32040103 2482527 46326988 40911927
5253 44172035 44161529 44140806 44104324 44177288 44130300 44114830 44125336 44182541 44146059 44099360 44135553 44109577 44156565 44120083 44151312 44166782
24206544 38852554 31221526 29444227 35039352 36811449 47991873 40629564 42401661 42753901 44447390 25900033 31490245 1777299 33262342 46219487 27672130 37163689
24181954 31070303 26283426 33848766 47642532 45545973 28380274 2101761 29056976 31751918 37303931 36622316 42174329 34525468 42772423 39400779 44869271 40077481
24181801 42726030 35040602 36793829 27693457 42392371 33287086 31533859 25940230 46232773 37132401 44479257 47986000 40639144 1758429 38885628 31200200 29446973
5083 34148954 34085187 34114529 34094775 34153748 34129200 34089981 34119612 34144160 34109735 34080104 34139077 34134283 34124406 34099858 34104652 34158831
24195066 47440594 43522060 2311898 26418241 46637276 39603526 30341688 36571831 32648384 33456904 29533457 34260222 27309993 44408899 40490365 37375438 41293972
24152438 41851988 26564194 37471173 40865002 45329338 35492577 31028241 38458159 2495277 42922495 36479563 28621687 27634701 47303021 33002213 32015227 46316035
24186874 31139738 29050098 28375691 45560396 26281138 39357895 2094553 37263631 42796349 40027389 47654660 31814145 36588935 44885989 34494671 42121942 33908409
24171972 42213069 48228213 27179833 43719167 36202549 39210121 45220641 30187405 28685931 25678359 46726739 33194977 40711595 1506387 34696451 31693503 37704023
24142498 34169761 1840947 39677863 37841829 25983445 27819479 40098953 44192111 43771021 30076603 47864179 36005795 33748671 46028145 41934987 31912637 29655513
24157429 25442034 25083096 25015470 25150722 24588906 156060 24947844 24229968 24875305 24516367 25374408 24381115 24448741 25509660 25306782 24724158 24656532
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
    orbit = [points]                                               # the images of the listed lines under the whole group
    for p in reversed(perms):
        x, step = p, 1
        while not np.array_equal(x[:m], np.arange(m)):
            x, step = p[x], step + 1
        more = []
        for s in orbit:
            for _ in range(step):
                more.append(s)
                s = p[s]
        orbit = more
    for s in orbit:
        a, b = s[:, 0::2].ravel(), s[:, 1::2].ravel()
        assert np.all(partner[a] == -1) and np.all(partner[b] == -1)
        partner[a], partner[b] = b, a
        full = np.sort(s, axis=1)
        k = full[:, 0].astype(np.int64) * m + full[:, 1]
        i = np.searchsorted(H.linekey, k)
        assert np.all(H.linekey[i] == k)
        assert not gone[m + i].any()
        gone[m + i] = True
        count += len(i)
    assert count == 35919
    keep = np.nonzero(~gone)[0]
    assert len(keep) == 2981277
    del pts
    write(N, keep, partner, perms)


if __name__ == "__main__":
    main()
