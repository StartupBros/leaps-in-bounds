#!/usr/bin/env python3
"""A 9-regular graph of girth 10 on 40284 vertices: a cut double cover of a Cayley graph of PSL(3,4).

The Cayley graph is the one of the (9,9) and (9,10) certificates of 2026-12-21.  Let U be the Hermitian unital x^3 + y^3 + z^3 = 0
of the projective plane over F4 = {0, 1, w, w^2}: nine points, namely (0,1,b), (1,0,b), (1,b,0) with b != 0.  For p in U let
s_p = I + w p p*, where p* is the conjugate transpose of p (conjugation is squaring).  s_p is an elation: its centre is p, its axis
is the tangent of U at p, and it is an involution of determinant 1.  The graph x -- x s_p on PSL(3,4) = SL(3,4) / scalars has 20160
vertices and girth 9.

Cut: delete one edge's two ends and all their neighbours (18 vertices), take the bipartite double cover, and join the two copies of
each vertex that lost a neighbour.  See cut_cover below.
Output: the sparse6 line, then two automorphisms as vertex permutations: x -> s x for the edge {1, s}, and the exchange of the sides."""
import sys

import numpy as np

# The field F4 = {0, 1, w, w^2} is coded as 0, 1, 2, 3: addition is XOR, MUL is the multiplication table, and conjugation
# (squaring) is CONJ.
MUL = np.array([[0, 0, 0, 0], [0, 1, 2, 3], [0, 2, 3, 1], [0, 3, 1, 2]])
CONJ = (0, 1, 3, 2)
W = 2
POWERS = 4 ** np.arange(9)


def times(x, y):
    """Product of 3x3 matrices over F4 (arrays of matrices broadcast)."""
    return np.bitwise_xor.reduce(MUL[x[..., :, :, None], y[..., None, :, :]], axis=-2)


def number(x):
    """One integer for the class {x, w x, w^2 x} of x, that is, for the element of PSL(3,4)."""
    return np.min([MUL[c][x].reshape(x.shape[:-2] + (9,)) @ POWERS for c in (1, 2, 3)], axis=0)


def encode_sparse6_edges(n, hi, lo):
    width = max(1, (n - 1).bit_length())
    out = bytearray(b":")
    if n < 63:
        out.append(63 + n)
    elif n < 258048:
        out.append(126)
        out.extend(63 + ((n >> s) & 63) for s in (12, 6, 0))
    else:
        out.extend((126, 126))
        out.extend(63 + ((n >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    buf = size = last = 0
    top = 1 << width
    for v, u in zip(hi.tolist(), lo.tolist()):
        if v > last + 1:
            buf = (buf << (width + 1)) | top | v
            size += width + 1
            last = v
        buf = (buf << (width + 1)) | ((top if v > last else 0) | u)
        size += width + 1
        last = v
        while size >= 6:
            size -= 6
            out.append(63 + (buf >> size))
            buf &= (1 << size) - 1
    if size:
        pad = 6 - size
        out.append(63 + (buf << pad) + (1 << pad) - 1)
    out.append(10)
    return bytes(out)


def build():
    """PSL(3,4) on the nine generators: the elements (3x3 matrices), table[i, k] = number of elements[i] * gens[k],
    and left(g) = the vertex permutation x -> g x."""
    identity = np.eye(3, dtype=np.int64)
    points = [p for b in (1, 2, 3) for p in ((0, 1, b), (1, 0, b), (1, b, 0))]      # the unital x^3 + y^3 + z^3 = 0
    gens = np.array([[[identity[i, j] ^ MUL[W, MUL[p[i], CONJ[p[j]]]] for j in range(3)] for i in range(3)]
                     for p in points])
    assert all(np.array_equal(times(s, s), identity) for s in gens)

    elements = [identity]
    index = {int(number(identity)): 0}
    table = []
    for x in elements:                             # the list grows while it is read: closure of the generators
        products = times(x, gens)
        row = []
        for y, key in zip(products, number(products).tolist()):
            j = index.get(key)
            if j is None:
                j = index[key] = len(elements)
                elements.append(y)
            row.append(j)
        table.append(row)
    assert len(elements) == 20160                  # = |PSL(3,4)|
    elements = np.array(elements)

    def left(g):
        image = np.array([index[key] for key in number(times(g, elements)).tolist()], dtype=np.int64)
        assert len(np.unique(image)) == len(elements)
        return image

    return gens, np.array(table, dtype=np.int64), left


def cut_cover(lo, hi, nb, v0, w0):
    """The bipartite double cover of the graph with edges lo-hi on nb vertices, cut around the edge v0 w0 as in the proof of
    Theorem 1.2 of Balbuena, Gonzalez-Moreno and Montellano-Ballesteros (Discrete Appl. Math. 161 (2013) 853-857).
    Delete v0, w0 and all their neighbours from the graph, take the double cover, and join (u, 0) to (u, 1) for every u that lost
    a neighbour.  Returns the order, the edges (lo, hi) sorted by (hi, lo), and the old numbers of the vertices that are left."""
    gone = np.zeros(nb, dtype=bool)
    gone[[v0, w0]] = True
    near = np.concatenate([hi[(lo == v0) | (lo == w0)], lo[(hi == v0) | (hi == w0)]])
    gone[near] = True
    degree = np.bincount(np.concatenate([lo, hi]), minlength=nb)
    assert degree.min() == degree.max() and gone.sum() == 2 * degree[0]
    keep = ~gone[lo] & ~gone[hi]
    left_over = np.bincount(np.concatenate([lo[keep], hi[keep]]), minlength=nb)
    lost = degree - left_over
    lost[gone] = 0
    assert lost.max() == 1                          # nobody lost two neighbours
    old = np.flatnonzero(~gone)
    new = np.full(nb, -1, dtype=np.int64)
    new[old] = np.arange(len(old))
    a, b, m = new[lo[keep]], new[hi[keep]], len(old)
    u = new[np.flatnonzero(lost)]
    lo2, hi2 = np.concatenate([a, b, u]), np.concatenate([b, a, u]) + m
    order = np.lexsort((lo2, hi2))
    return 2 * m, lo2[order], hi2[order], old, new


def lift(image, old, new):
    """a symmetry of the graph that fixes the deleted set, on both sides of the cut cover"""
    im = new[image[old]]
    assert im.min() >= 0
    return np.concatenate([im, im + len(old)])


def main():
    gens, table, left = build()
    nb = len(table)
    x = np.repeat(np.arange(nb, dtype=np.int64), 9)
    y = table.ravel()
    once = x < y                                    # x s_p s_p = x, so every edge is in the table twice
    n, lo, hi, old, new = cut_cover(x[once], y[once], nb, 0, int(table[0, 0]))
    assert n == 2 * (nb - 18)
    out = sys.stdout.buffer
    out.write(encode_sparse6_edges(n, hi, lo))
    m = n // 2
    # x -> s x with s = s_p for p = points[0] exchanges the two ends 1 and s of the edge, so it fixes the deleted set
    autos = [lift(left(gens[0]), old, new), np.concatenate([np.arange(m, n), np.arange(m)])]
    for image in autos:
        out.write(" ".join(map(str, image.tolist())).encode() + b"\n")
    out.flush()


if __name__ == "__main__":
    main()
