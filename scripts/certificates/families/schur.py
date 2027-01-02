"""Schur numbers and weak Schur numbers."""

import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..witness import read_coloring


def schur_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.Schur.{name}", [params['k'], value]


def weak_schur_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "WeakLowerBound" if bound == "lower" else "WeakUpperBound"
    return f"LeapsInBounds.Schur.{name}", [params['k'], value]


def has_monochromatic_sum(colors: str, weak: bool = False) -> bool:
    """Check whether a coloring of 1, ..., n (one character per integer) has
    a monochromatic solution to x + y = z, with x ≠ y if weak.

    For each color, this squares the polynomial with a term t^x for each
    integer x of that color. The coefficient of t^z is then the number of
    pairs (x, y) with x + y = z. The product is found by FFT, so that colorings
    of millions of integers take seconds. The coefficients are integers, and
    the rounding error is far below 1/2: with double precision it's of the
    order of 1e-15 n log n, so about 1e-7 for ten million integers."""
    values = np.frombuffer(colors.encode("ascii"), dtype=np.uint8)
    n = len(values)
    # Long enough that no sum, up to 2n, wraps around
    size = 1 << (2 * n).bit_length()
    for color in np.unique(values):
        # Entry i is 1 if integer i has this color
        members = np.zeros(n + 1)
        members[1:] = values == color
        transform = np.fft.rfft(members, size)
        transform *= transform
        product = np.fft.irfft(transform, size)[:n + 1]
        pairs = np.rint(product)
        # This would be the checker's fault and not the certificate's, so it's
        # not a CertificateError
        if np.abs(product - pairs).max() > 0.01:
            raise ArithmeticError("The FFT isn't precise enough for a coloring this long")
        if weak:
            # Leave out x + x = 2x
            pairs[::2] -= members[:n // 2 + 1]
        if (pairs[members == 1] != 0).any():
            return True
    return False


def schur_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any], weak: bool) -> None:
    """S(k) >= value (or WS(k) >= value) is witnessed by a k-coloring of 1, ...,
    value with no monochromatic solution to x + y = z (with x ≠ y for WS)."""
    colors = read_coloring(cert, params["k"])
    if len(colors) != value:
        raise CertificateError(f"Coloring has {len(colors)} integers, but a lower bound of {value} needs {value}")
    if has_monochromatic_sum(colors, weak):
        raise CertificateError(f"Coloring has a monochromatic solution to x + y = z{' with x ≠ y' if weak else ''}")


def schur_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    schur_witness(params, bound, value, cert, weak=False)


def weak_schur_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    schur_witness(params, bound, value, cert, weak=True)


FAMILIES = {
    "schur": Family(
        id_pattern=re.compile(r"schur-(?P<k>\d+)"),
        lean_module="LeapsInBounds.Statements.Schur",
        lean_statement=schur_lean_statement,
        check_witness=schur_check_witness,
        witness_bound="lower",
    ),
    "weak-schur": Family(
        id_pattern=re.compile(r"weak-schur-(?P<k>\d+)"),
        lean_module="LeapsInBounds.Statements.Schur",
        lean_statement=weak_schur_lean_statement,
        check_witness=weak_schur_check_witness,
        witness_bound="lower",
    ),
}
