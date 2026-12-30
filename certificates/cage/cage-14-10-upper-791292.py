"""Generator witness: a 14-regular graph of girth 10 on 791292 vertices.

Start from the incidence graph of the split Cayley hexagon H(13), girth 12.  Delete 72 orbits
(13176 lines) of a group of 183 collineations, no two deleted lines sharing a point, and join the 14 points of each deleted
line in pairs, the same way along the orbit.  A cycle of length 9 or less would need three new edges with paths of length two between
them, that is a hexagon of H(13) through three deleted lines with a chosen pair on each; the pairs below avoid that.
DATA has one row for each orbit: the points of one line as base-13 numbers, consecutive ones paired.

The rule (deleted vertices all on one side, with disjoint neighbourhoods) is nbcctwya's, leaps-in-bounds PR 1058; whole-orbit deletion is
romiogemeda's, PR 877; the pairing of neighbours is from Exoo et al., arXiv:2511.07247.  The field, hexagon and sparse6 routines are from
calderaprime's cage-13-11-upper-727948.py.
Output: sparse6 on the first line, then the automorphisms, one a line, as the images of 0, 1, 2, ...
"""
import sys
import numpy as np

Q = 13
DEGREE = 14
P, DEG, LOW = (13, 1, 0)
GROUP = [[[1, 0, 0, 0, 0, 0, 0], [0, 5, 0, 6, 0, 0, 0], [0, 3, 1, 2, 0, 0, 0], [0, 12, 9, 8, 0, 0, 0], [0, 0, 0, 0, 3, 0, 2], [0, 0, 0, 0, 2, 7, 7], [0, 0, 0, 0, 7, 8, 5]]]
DATA = """
4845810 7798565 9303588 8565357 7060334 8196326 5953072 397761 8934388 5584041 6691303 7429534 6322272 5214841
4836328 8405400 5851953 7789798 8096585 7109521 6774342 9356350 6467555 6158571 5516605 9047535 708838 8712187
4852881 9357433 7783328 8717313 9037373 6158159 693719 8103388 5515673 5835902 8423617 6478219 7089778 6769718
4848178 7112466 9166232 641134 7751234 6605908 6873552 9407512 8021075 5458385 5993504 8898757 5726029 8259989
4840071 8321666 6114903 8765538 6974255 5699423 9624890 9181018 7462314 6558775 7906186 444041 7418127 5255551
4836120 9293950 5943395 397709 7079400 8555654 5205268 7817527 8186675 6710252 7448379 8924802 6312543 5574416
4836432 8598385 9442306 6274609 5680184 9219174 8375422 7560062 6495375 7339296 6716310 622986 5430688 8154487
4831963 7237834 8427672 5633244 6851474 8039115 6436553 9228784 8842424 417118 7652755 6050362 5246884 9643705
4829291 7751561 8273628 6613814 7998314 646607 9411544 6860398 8889477 5475898 5722651 9164791 7135712 5995768
4842329 7481901 9618685 452504 6981310 9168547 7402887 7903478 6137987 8325224 6559733 5687849 5266103 8746801
4842212 728481 7621040 6937591 6580403 5542132 7263852 6254142 8304489 7947301 5896954 9314199 8630750 8987769
2249 8192249 8176844 8170266 8187751 8178924 8172346 8196578 8185671 8194329 8174595 8183422 8190000 8181173
4848879 6627448 7358464 8944503 5924824 6808408 9496925 8794301 6103756 8242048 7539593 8061088 5372571 552422
4846592 544635 6646910 8075766 5391227 6817886 6104472 7360155 8789180 5933496 8246742 9502425 7533497 8960156
4829187 688012 7098597 8420047 7786609 8736766 8103328 5517199 6467356 6150637 9053485 5833918 9341643 6784075
4846657 8451466 6827415 7241075 9633296 8037806 5231756 6030684 7652538 5645585 413829 8834368 9248028 6442147
4841137 5698292 6983940 8753422 7412602 6555447 9182084 5269630 9610577 7896267 6126785 7467605 428662 8324929
4831547 9041961 8718300 7778075 694954 9365622 6466726 6790387 8101736 6143065 5526501 5850162 7083290 8425397
4850621 7082708 391196 5966580 8923768 6691681 7445174 8170275 5213087 7807640 8561302 6329215 5575553 9286234
4836315 7367064 565019 5937792 8770141 6639246 6802214 5372773 6102788 7532229 8233683 8961670 9498128 8068687
4852933 6987442 8319227 9184117 5689093 7420901 7480870 5255634 433628 9617576 6122552 8752686 6553983 7885768
4844471 7814802 8928655 5587096 7443574 5215699 8557427 6700949 8186030 7072177 6329721 5958324 371397 9300052
4842459 6924487 7625512 6252023 5886216 9334050 7960730 7259705 8297976 5550998 737269 8633194 6587241 8968243
4836419 7407559 6551132 6121989 8748951 6978247 9607406 5692677 9178094 429312 7892524 7463212 8321836 5265562
4831911 6145626 7774045 5518077 9031340 7087879 6775372 8716467 8401594 8088918 5832950 6460499 9343847 686166
4852946 8083680 8419119 5531117 9342119 5837995 6482509 8728194 7776802 9035241 7096434 709098 6789556 6147070
4831638 5522198 8095236 7085409 9050671 6158366 7775969 8731404 5841465 9341377 8414503 6477633 6796900 690560
4831703 7734798 6195442 6373256 8490280 5615577 5409202 6950924 9480698 8696655 579865 9274323 7912612 7157299
4829044 9284547 5942962 5571656 8542104 5200350 8913241 371306 6685574 7428186 7056880 7799492 8170798 6314268
4841111 6693234 7451186 393341 9303140 7815797 7057845 6328454 8545188 8180577 5205722 8938529 5963674 5570502
4842225 6730579 6266154 8371088 7318621 5432633 7566297 8618764 6485100 9206806 9452285 8154339 618969 5677943
4836276 9600841 9193499 8757596 435903 6113227 6982667 5705885 7480814 6548961 5272179 7418570 8324059 7888156
4851100 5773957 7305669 9099812 662623 8519687 7857233 8808651 6354082 7596830 6065118 5484993 7016705 9388945
4829213 7850023 6526363 9009571 8361092 6017491 7175011 7035235 7683883 5877715 5368843 8869964 539630 9518443
4855163 8026682 6850819 9231275 8848672 7233253 6028829 8437677 5646395 411164 9642270 5237597 7644248 6439824
4835639 9344845 5844673 6771456 6164473 691262 6482245 8100290 5526901 7091256 8417893 7780321 8735665 9027073
4842290 7487270 7369048 7974757 5331805 8462075 6306610 489684 9552905 8578269 5819292 9065587 6910122 6422804
4837864 9639089 6826305 8843307 8446599 6032720 6429597 9242381 7253940 5633646 5236938 8049722 7650648 427635
4838657 7922075 6955538 9259905 7732561 6176487 589537 8699098 9475952 8509415 6394731 7143024 5399633 5615680
4848321 6693879 8567829 5586578 7431967 8170224 6324666 397774 9306086 7062923 5217534 8937042 5955622 7801180
2210 9282650 9291321 9309001 9302371 9293531 9304581 9289111 9297951 9286901 9284691 9295741 9300161 9306791
4829252 6696767 8190610 8937616 5576258 373503 6323264 5202755 7817107 7443773 9282558 8564113 7070270 5949761
4844497 6728184 8611871 5426806 8161109 7339054 6488438 611039 6277422 8372125 5666552 7550239 9222741 9433757
4853317 6813652 9483592 8773987 6104216 6645679 570193 8232524 8064551 8941960 7523088 5936243 7355115 5394780
2379 9333935 9317269 9336314 9324419 9319830 9338693 9331556 9319648 9329177 9326798 9314890 9322040 9312511
4849048 9322686 7258247 5547148 6933637 5900319 6578269 8289368 726830 7964758 8644736 8969346 6253659 7611587
4848256 7267348 6243533 8651081 6574552 5910148 7958116 5550568 8982100 733239 7598536 9313119 6934132 8291332
4848230 6520446 5869900 526383 6022793 7170992 5343686 7044463 9519949 7847733 7695009 8869572 8345555 9024493
4852959 5873498 7852163 8350349 5348948 5998194 7698906 8874899 8999595 526916 7174356 6524941 7049660 9524314
4855059 7951542 6574751 7600204 8976995 9330530 7277427 6251974 5900467 8302880 8625657 6926089 5549129 724997
4837916 6062685 6366105 7863705 8813446 9088474 7012426 5787657 8538418 7588677 674882 9391894 5484068 7287285
4829031 5106529 4892406 5075940 5169735 5167707 4984173 4922995 32786 5014762 5137118 4861817 4953584 5045351
4829421 8088014 9359284 5526221 5851728 8413521 9035974 7094437 6148674 6474181 7791237 8739028 696800 6771127
4842368 7277190 6920171 6589347 730678 7608014 6232328 8981503 5544485 8652876 7965033 5901504 9312158 8295857
4853330 8566130 5967170 7081010 6338450 6709730 7452290 8194850 5595890 9308690 7823570 371449 8937410 5224610
4829226 7253778 6028320 9238917 6436806 5237712 9647403 8830431 410683 8042189 7633703 5648395 8450675 6845292
4848126 5575398 8191999 378001 7814167 9297103 7058334 5226127 5953230 8541270 7436335 6331231 6709063 8919271
4829239 9608039 5698601 5279299 450060 7480940 7902439 8321572 7404370 6565766 8740874 9188737 6985068 6117903
4841852 373568 6335955 8548295 5588988 7082922 9295262 5962387 8921694 5215420 8174727 6709354 7801328 7427760
4855241 5622137 5410055 7929585 6391399 9255689 7160492 585741 8486596 6179148 9467771 8698678 7717503 6948410
4833950 6312518 391105 9298215 5587599 7819647 8544735 7428711 7066167 6703623 5225055 8935840 8182191 5950143
4844445 7706005 5863554 8351624 7031825 8874276 7183184 6537734 525018 9519895 8997074 7828803 5369463 6014913
4835600 8836181 6436745 9235411 401427 8434923 6035487 7636463 9634641 7235205 6835975 5237027 5636257 8035693
4852842 6049115 6838462 9641990 7627978 9233036 6429508 409123 8443689 5231207 8852643 5640161 7247416 8034735
4833976 7593005 9106387 6344992 5499030 7010046 8812626 7301610 7858205 6081989 8521062 9369221 5790594 665054
4837929 5137059 5085176 5061854 5013013 54080 5036335 4964172 4886770 5185900 5162578 4940850 4987494 4863448
4838722 5613379 8688009 7165059 9462666 6390233 9262167 7739048 7913352 6187537 5412880 8485313 574158 6964391
4851126 5511383 8815268 7868244 8528501 6345320 7581477 7292513 6058553 7005577 9104232 9390999 660426 5769589
2678 5645107 5642598 5647785 5632250 5652803 5627063 5637268 5653115 5637580 5640089 5634759 5629572 5650294
4836302 6295773 5312596 7488952 9081985 8470101 6400774 8574933 6905629 5819648 7383951 9558279 507052 7993807
4842177 7789238 5540563 9040826 8713733 7090852 6465058 5839264 700752 8415032 6792151 6166357 8087939 9339527
4844432 5684908 6132524 8756639 449982 6551748 9623479 9175694 8337584 6973000 7420785 7887602 7468547 5265853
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
    assert count == 13176
    keep = np.nonzero(~gone)[0]
    assert len(keep) == 791292
    del pts
    write(N, keep, partner, perms)


if __name__ == "__main__":
    main()
