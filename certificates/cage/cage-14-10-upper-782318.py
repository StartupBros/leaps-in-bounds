"""A 14-regular graph of girth 10 on 782318 vertices. See the certificate for credits.

Use the Hermitian chart of the split Cayley hexagon H(13). Points have coordinates
(A,b,c,d) up to F_q scalars, A in F_q, b,c,d in F_(q^2), with q = 13 and
Tr(b*conj(d)) + Norm(c) = 2*A^2. At infinity (A=0), label each point (h,e) by
its spread line h and direction e. The q other lines on that point have intercepts
in F_q. Deleting a line means removing its vertex from the incidence graph.

Stage 1. At each v=(h,0) with h < q^3, delete the 10 lines indexed by CLASSES.
Index 0 denotes h itself. Nonzero m denotes the line of intercept a=1/m. On that
line the point with b=t+i*a (A=1) has label t/a. On h the nonzero directions have
labels 1/e, with 0 for direction q. In both cases v has label q. On each deleted
line join the pairs of labels in CLASSES[m].

Stage 2. Write c_e=(q^3,e) for the points of the last spread line.
For each direction e, POLE[e] gives a dictionary of intercepts a and a matching.
For every listed a, delete the line of intercept a through c_e. Join c_e to its point x
(the dictionary value), and pair x+i with x+j modulo q for each matching pair (i,j).
This removes 180 of the 182 lines other than the last line itself.

After the sparse6 graph, print the permutations induced by
(b,c,d) -> (b, c+r*b, d-conj(r)*c+(-Norm(r)/2+i*s)*b) for (r,s) in GENERATORS.
"""
import sys
import numpy as np

q = 13
NU = 2            # i^2
KAPPA = (2, 1)     # norm 2
CLASSES = {
    2: ((0, 3), (1, 13), (2, 4), (5, 7), (6, 10), (8, 12), (9, 11)),
    3: ((0, 4), (1, 13), (2, 3), (5, 7), (6, 10), (8, 12), (9, 11)),
    4: ((0, 3), (1, 13), (2, 7), (4, 5), (6, 10), (8, 12), (9, 11)),
    5: ((0, 3), (1, 13), (2, 12), (4, 5), (6, 8), (7, 11), (9, 10)),
    6: ((0, 12), (1, 13), (2, 4), (3, 5), (6, 8), (7, 11), (9, 10)),
    7: ((0, 3), (1, 13), (2, 12), (4, 5), (6, 8), (7, 11), (9, 10)),
    8: ((0, 10), (1, 13), (2, 4), (3, 9), (5, 7), (6, 11), (8, 12)),
    9: ((0, 10), (1, 13), (2, 12), (3, 7), (4, 5), (6, 11), (8, 9)),
    10: ((0, 10), (1, 13), (2, 12), (3, 7), (4, 5), (6, 11), (8, 9)),
    11: ((0, 10), (1, 13), (2, 4), (3, 9), (5, 7), (6, 11), (8, 12)),
}
GENERATORS = [((0, 0), 1)]     # (r,s)
POLE = {
    0: ({0: 9, 1: 2, 2: 8, 3: 1, 4: 7, 5: 0, 7: 12, 8: 5, 9: 11, 10: 4, 11: 10, 12: 3}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
    1: ({0: 11, 1: 9, 2: 7, 3: 5, 4: 1, 5: 6, 6: 12, 7: 3, 8: 8, 9: 0, 10: 4, 11: 10, 12: 2}, ((5, 10), (2, 7), (8, 3), (11, 6), (1, 9), (4, 12))),
    2: ({0: 9, 1: 6, 2: 1, 3: 8, 4: 9, 5: 3, 6: 11, 7: 8, 8: 6, 9: 10, 10: 2, 11: 7, 12: 11}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
    3: ({0: 4, 1: 10, 2: 2, 3: 10, 4: 7, 5: 2, 6: 11, 7: 6, 8: 3, 9: 11, 10: 3, 11: 9, 12: 0}, ((2, 4), (6, 3), (9, 7), (10, 8), (1, 11), (12, 5))),
    4: ({0: 9, 1: 4, 2: 12, 3: 0, 4: 6, 5: 10, 6: 5, 7: 0, 8: 4, 9: 10, 10: 11, 11: 6, 12: 1}, ((2, 4), (6, 8), (10, 3), (1, 7), (9, 11), (12, 5))),
    5: ({0: 12, 1: 12, 2: 12, 3: 12, 4: 12, 5: 12, 6: 12, 7: 12, 8: 12, 9: 12, 10: 12, 11: 12, 12: 12}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
    6: ({0: 2, 1: 6, 2: 10, 3: 11, 4: 6, 5: 9, 6: 9, 7: 4, 8: 12, 9: 12, 10: 2, 11: 10, 12: 11}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
    7: ({0: 12, 1: 7, 2: 0, 3: 10, 4: 6, 5: 3, 6: 8, 7: 4, 8: 5, 9: 2, 10: 1, 11: 9, 12: 11}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
    8: ({0: 4, 1: 3, 2: 2, 3: 1, 4: 0, 5: 12, 6: 11, 7: 10, 8: 9, 9: 8, 10: 7, 11: 6, 12: 5}, ((3, 6), (9, 1), (10, 2), (5, 8), (11, 4), (12, 7))),
    9: ({0: 8, 1: 4, 2: 9, 3: 3, 4: 8, 5: 4, 6: 8, 7: 3, 8: 9, 9: 6, 10: 3, 11: 9, 12: 4}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
    10: ({0: 7, 1: 11, 2: 2, 3: 6, 4: 10, 5: 1, 6: 5, 7: 9, 8: 0, 9: 4, 10: 8, 12: 3}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
    11: ({0: 10, 1: 6, 2: 0, 3: 7, 4: 3, 5: 8, 6: 2, 7: 1, 8: 9, 9: 4, 10: 12, 11: 11, 12: 5}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
    12: ({0: 8, 1: 3, 2: 11, 3: 6, 4: 1, 5: 9, 6: 4, 7: 12, 8: 7, 9: 2, 10: 10, 11: 5, 12: 0}, ((2, 4), (6, 8), (10, 12), (1, 3), (11, 9), (5, 7))),
    13: ({0: 5, 1: 10, 2: 11, 3: 7, 4: 0, 5: 5, 6: 7, 7: 3, 8: 4, 9: 5, 10: 6, 11: 7, 12: 8}, ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12))),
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
    row = np.arange(len(ln))
    h, e, a = row//q//k, row//q % k, row % q
    ln = np.concatenate([ln, np.arange(INF, dtype=np.int32).reshape(H, k)])
    gone = np.zeros(len(ln), bool)
    lo, hi = [], []

    def join(x, y):
        lo.append(np.minimum(x, y))
        hi.append(np.maximum(x, y))

    for m, pairs in CLASSES.items():
        if m == 0:
            sel = INF*q+np.arange(H-1)
            col = [q]+INV[1:]+[0]      # the point in direction e has slope 1/e; direction q has 0, direction 0 is v
        else:
            sel = (np.arange(H-1)*k)*q+INV[m]
            col = [n*INV[m] % q if n < q else q for n in range(k)]
        assert not gone[sel].any()
        gone[sel] = True
        for x, y in pairs:
            join(ln[sel, col[x]], ln[sel, col[y]])
    for d, (joined, pairs) in POLE.items():
        for a_, x in joined.items():
            def at_(t):
                t = (x+t) % q
                return np.array([AZ+d*Q+code((a_, t) if d == q else (t, (a_+d*t) % q))])
            join(np.array([(H-1)*k+d]), at_(0))
            for x1, y1 in pairs:
                join(at_(x1), at_(y1))
            gone[((H-1)*k+d)*q+a_] = True
    lo, hi = np.concatenate(lo).astype(np.int64), np.concatenate(hi).astype(np.int64)
    o = np.lexsort((lo, hi))
    lo, hi = lo[o], hi[o]
    kept = np.flatnonzero(~gone)
    n = L+len(kept)
    assert n == 782318
    number = np.full(len(ln), -1, np.int64)
    number[kept] = L+np.arange(len(kept))
    out = sys.stdout.buffer
    v, first, count = np.unique(hi, return_index=True, return_counts=True)
    nb = np.full((len(v), count.max()), -1, np.int64)
    nb[np.repeat(np.arange(len(v)), count), np.arange(len(hi))-np.repeat(first, count)] = lo

    def blocks():
        yield v, nb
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
    for alpha, r, s in [(1, r, s) for r, s in GENERATORS]:
        img = point_map(alpha, r, s)
        limg = number[np.concatenate([at[img[ref]-INF, img[ln[fin, q]] % k],
                                      INF*q+img[ln[kept[len(fin):], 0]]//k])]
        full = np.concatenate([img, limg])
        assert (limg >= 0).all()
        for i in range(0, n, 1 << 19):
            out.write((b" " if i else b"")+" ".join(map(str, full[i:i+(1 << 19)].tolist())).encode())
        out.write(b"\n")


if __name__ == "__main__":
    main()
