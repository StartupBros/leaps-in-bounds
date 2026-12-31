"""Twelve lines in general position, indexed from 0 through 11."""
from random import Random
import sys

COUNT = 104_000_000
SEED = 13_2026_1211

def rows(count=COUNT):
    # For label i the coefficients reduce to (i,1,i^2) mod 13.  Pair
    # determinants are nonzero and every triple gives a Vandermonde
    # determinant up to sign, so no draws ever have to be rejected.
    table = []
    for i in range(12):
        a0 = i if i <= 6 else i-13
        c0 = (i*i+6) % 13 - 6
        choices = []
        for code in range(256):
            a = a0 + 13*((code & 7)-4)
            b = 1 + 13*(((code >> 3) & 7)-4)
            c = c0 + 13*((code >> 6)-2)
            choices.append(f"{a} {b} {c}".encode('ascii'))
        table.append(choices)
    draw = Random(SEED).randbytes
    for _ in range(count):
        yield b' '.join([line[k] for line,k in zip(table,draw(12))]) + b'\n'

if __name__ == '__main__':
    sys.stdout.buffer.writelines(rows())
