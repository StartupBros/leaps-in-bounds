"""A 13-regular bipartite graph of girth 10 on 641542 vertices.

Start with two layers of the F_11^4 lift with offsets
(ab, a^2 b, a b^2, a^2 b^2) between L_a and R_b.
Match corresponding labels in the two layers twice. Delete R_0 at z=0
in both layers, joining the exposed L vertices across the layers.
See the functions below for all offsets. The output is sparse6 followed
by the actions of the three surviving coordinate translations.
"""

import sys
from functools import lru_cache


Q = 11
SIZE = Q**3
LEFT = [(a, z) for a in range(Q) for z in range(Q)]
RIGHT = [(b, z) for b in range(Q) for z in range(Q) if b or z]
# First shore is L in layer 0 followed by R in layer 1.
INDEX_L = {key: i for i, key in enumerate(LEFT)}
INDEX_R = {key: i + len(LEFT) for i, key in enumerate(RIGHT)}
HALF = (len(LEFT) + len(RIGHT)) * SIZE
N = 2 * HALF


@lru_cache(maxsize=None)
def translate(dx, dy, dw):
    """Add a vector in F_11^3, in the order x, y, w."""
    return tuple(
        (x + dx) % Q + Q * ((y + dy) % Q + Q * ((w + dw) % Q))
        for w in range(Q) for y in range(Q) for x in range(Q)
    )


def blocks():
    """For each block in the other shore, give the 13 reverse maps."""
    # R_b in layer 0. Go backward along the ordinary edges and forward
    # along the two interlayer matchings at each R label.
    for b, z in RIGHT:
        edges = []
        for a in range(Q):
            t = a * b
            edges.append((INDEX_L[a, (z - b * t) % Q],
                          translate(-t % Q, -a * t % Q, -t * t % Q)))
        for y, p in ((1, 0), (5, 10)):
            edges.append((INDEX_R[b, z], translate(0, y, (2 * b * y + p) % Q)))
        yield edges

    # L_a in layer 1. Go forward along the ordinary edges and backward
    # along the two interlayer matchings at each L label.
    for a, z in LEFT:
        edges = []
        for b in range(Q):
            if b == z == 0:
                # R_0 at z=0 is absent in both layers.
                edges.append((INDEX_L[a, z], translate(0, 0, 0)))
            else:
                t = a * b
                edges.append((INDEX_R[b, (z + b * t) % Q],
                              translate(t % Q, a * t % Q, t * t % Q)))
        for dz, r in ((1, 7), (7, 1)):
            edges.append((INDEX_L[a, (z - dz) % Q],
                          translate(0, 0, (-2 * a * dz - r) % Q)))
        yield edges


def sparse6():
    width = (N - 1).bit_length()
    out = bytearray(b":~~")
    out.extend(63 + ((N >> s) & 63) for s in (30, 24, 18, 12, 6, 0))
    # Jump to HALF. Every subsequent first edge increments the vertex.
    acc = HALF
    bits = width + 1
    v = HALF
    for edges in blocks():
        assert len(edges) == 13
        edges = [(target * SIZE, shift) for target, shift in edges]
        for i in range(SIZE):
            inc = 0 if v == HALF else 1 << width
            for base, shift in edges:
                acc = (acc << (width + 1)) | inc | (base + shift[i])
                inc = 0
                bits += width + 1
                while bits >= 6:
                    bits -= 6
                    out.append(63 + ((acc >> bits) & 63))
                acc &= (1 << bits) - 1
            v += 1
    assert v == N
    if bits:
        out.append(63 + ((acc << (6 - bits)) | ((1 << (6 - bits)) - 1)))
    return out


def main():
    out = sys.stdout.buffer
    out.write(sparse6())
    out.write(b"\n")
    for step in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        shift = translate(*step)
        for base in range(0, N, SIZE):
            if base:
                out.write(b" ")
            out.write(" ".join(str(base + x) for x in shift).encode("ascii"))
        out.write(b"\n")


if __name__ == "__main__":
    main()
