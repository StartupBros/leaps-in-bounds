"""Autoconvolution and autocorrelation constants (Tao's 1a, 1c and 1d)."""

import json
import math
import re
from fractions import Fraction
from typing import Any, Mapping

from ..errors import CertificateError
from ..family import Family
from ..values import Radical, parse_radical
from ..witness import read_witness_data, read_witness_file
from .minimum_overlap import read_steps


def _lean_statement(namespace: str):
    def statement(params: Mapping[str, int], bound: str, value: int | str) -> tuple[str, list[Any]]:
        name = "RadicalLowerBound" if bound == "lower" else "RadicalUpperBound"
        terms, d = parse_radical(value).lean_args()
        return f"LeapsInBounds.{namespace}.{name}", [terms, d]
    return statement


def integer_heights(heights: list[Fraction]) -> list[int]:
    """The heights scaled by the least common multiple of their denominators,
    which changes none of the ratios checked here."""
    d = math.lcm(*(h.denominator for h in heights))
    return [h.numerator * (d // h.denominator) for h in heights]


def _pack(xs: list[int], width: int) -> int:
    return int.from_bytes(b"".join(x.to_bytes(width, "little") for x in xs), "little")


def _product(a: list[int], b: list[int]) -> list[int]:
    """The coefficients of the product of the polynomials with nonnegative
    integer coefficients a and b, computed exactly by Kronecker substitution:
    each polynomial becomes one integer, with its coefficients in fixed-width
    blocks of bytes wide enough that the product's coefficients don't carry
    into each other, and one product of integers gives them all."""
    if not a or not b:
        return []
    bound = min(len(a), len(b)) * max(a) * max(b)
    width = max(1, (bound.bit_length() + 7) // 8)
    count = len(a) + len(b) - 1
    data = (_pack(a, width) * _pack(b, width)).to_bytes(width * count, "little")
    return [int.from_bytes(data[i * width:(i + 1) * width], "little") for i in range(count)]


def self_convolution(v: list[int]) -> list[int]:
    """c_k = ∑_{i + j = k} v_i v_j for k = 0, …, 2n - 2, for integers of
    either sign: with v = p - q for nonnegative p and q, c = p*p + q*q - 2 p*q."""
    if all(x >= 0 for x in v):
        return _product(v, v)
    p = [max(x, 0) for x in v]
    q = [max(-x, 0) for x in v]
    pp, qq, pq = _product(p, p), _product(q, q), _product(p, q)
    return [x + y - 2 * z for x, y, z in zip(pp, qq, pq)]


def self_correlation(w: list[int]) -> list[int]:
    """A_k = ∑_i w_i w_{i+k} for k = 0, …, n - 1, for nonnegative integers."""
    n = len(w)
    product = _product(w, w[::-1])   # coefficient n - 1 - k is A_k
    return [product[n - 1 - k] for k in range(n)]


def max_autoconvolution(heights: list[Fraction], signed: bool) -> Fraction:
    """max_t (f * f)(t) / (∫ f)², or max_t |(f * f)(t)| / (∫ f)² if signed,
    for the step function f with these heights on n equal steps of
    [-1/4, 1/4].

    With step width w = 1 / (2n), f * f is linear between multiples of w (it
    convolves two functions that are constant on the same grid), and 0 outside
    [-1/2, 1/2], so its extremes are at the knots t = -1/2 + (k + 1) w, where
    it's w c_k with c_k = ∑_{i + j = k} v_i v_j. With ∫ f = w S for S = ∑ v_i,
    the ratio is c_k / (w S²) = 2n c_k / S².
    """
    v = integer_heights(heights)
    s = sum(v)
    if s == 0:
        raise CertificateError("The heights sum to 0, so the integral is 0")
    c = self_convolution(v)
    peak = max(abs(x) for x in c) if signed else max(c)
    return Fraction(2 * len(v) * peak, s * s)


def min_autocorrelation(heights: list[Fraction], k: int) -> Fraction:
    """min_{0 <= t <= 1} ∫ f(x) f(x + t) dx / (∫ f)² for the step function f
    with these heights on the steps [i / K, (i + 1) / K), i = 0, 1, …, from 0.

    The autocorrelation is linear between multiples of 1 / K, so its least
    value on [0, 1] is at a shift t = j / K with 0 <= j <= K, where it's
    A_j / K with A_j = ∑_i v_i v_{i+j}. With ∫ f = S / K for S = ∑ v_i, the
    ratio is K A_j / S², and A_j = 0 for j >= n.
    """
    v = integer_heights(heights)
    s = sum(v)
    if s == 0:
        raise CertificateError("The heights sum to 0, so the integral is 0")
    a = self_correlation(v)
    least = min(a[: k + 1]) if len(v) > k else 0
    return Fraction(k * least, s * s)


def _json_number(token: str) -> Fraction:
    try:
        return Fraction(float(token))
    except OverflowError:
        raise CertificateError(f"Can't read {token!r} as a finite binary64 number")


def _json_constant(token: str) -> None:
    raise CertificateError(f"Can't read {token} as a step height")


def read_json_heights(cert: Mapping[str, Any]) -> list[Fraction]:
    """Heights given as a JSON list of numbers, at the path `key` (keys
    separated by dots) if given. Integers are read exactly, and other numbers
    as the binary64 values they denote, as exact rationals."""
    try:
        data = json.loads(read_witness_file(cert), parse_float=_json_number, parse_constant=_json_constant)
    except (json.JSONDecodeError, UnicodeDecodeError) as e:
        raise CertificateError(f"Can't read the witness as JSON: {e}")
    key = cert["witness"].get("key")
    if key is not None:
        if not isinstance(key, str):
            raise CertificateError("key must be text: the path to the heights, with keys separated by dots")
        for part in key.split("."):
            if not isinstance(data, dict) or part not in data:
                raise CertificateError(f"The JSON witness has no {key!r}")
            data = data[part]
    if not isinstance(data, list):
        raise CertificateError("The heights in a JSON witness must be a list of numbers")
    heights = []
    for i, x in enumerate(data):
        if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
            raise CertificateError(f"Height {i + 1} in the JSON witness isn't a number")
        heights.append(Fraction(x))
    return heights


def read_i64le_heights(cert: Mapping[str, Any]) -> list[Fraction]:
    """Integer heights as signed 64-bit little-endian integers, with nothing
    else in the file."""
    data = read_witness_file(cert)
    if len(data) % 8:
        raise CertificateError(f"The witness has {len(data)} bytes, not a whole number of 64-bit integers")
    return [Fraction(int.from_bytes(data[i:i + 8], "little", signed=True)) for i in range(0, len(data), 8)]


def read_heights(cert: Mapping[str, Any], nonnegative: bool) -> list[Fraction]:
    witness_format = cert["witness"].get("format")
    if witness_format == "steps":
        heights = read_steps(read_witness_data(cert))
    elif witness_format == "json":
        heights = read_json_heights(cert)
    elif witness_format == "i64le":
        heights = read_i64le_heights(cert)
    else:
        raise CertificateError("Witnesses for this family must use format: steps, json or i64le")
    if not heights:
        raise CertificateError("Witness has no steps")
    if nonnegative:
        for i, h in enumerate(heights):
            if h < 0:
                raise CertificateError(f"Step {i + 1} has height {h}, which is negative")
    return heights


def _compare(value: int | str, ratio: Fraction, bound: str, what: str) -> None:
    difference = (parse_radical(value) - Radical({1: ratio})).sign()
    if bound == "upper" and difference < 0:
        raise CertificateError(f"The {what} is {ratio} = {float(ratio):.15g}, more than {value}")
    if bound == "lower" and difference > 0:
        raise CertificateError(f"The {what} is {ratio} = {float(ratio):.15g}, less than {value}")


def autoconvolution_supremum_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    """C <= a is witnessed by a step function f on n equal steps of
    [-1/4, 1/4], with nonnegative rational heights, not all 0, whose largest
    autoconvolution max_t (f * f)(t) is at most a (∫ f)², computed exactly.
    Scaled to integral 1, it's admissible."""
    heights = read_heights(cert, nonnegative=True)
    _compare(value, max_autoconvolution(heights, signed=False), bound, "largest normalized autoconvolution")


def signed_autoconvolution_supremum_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    """C <= a is witnessed by a step function f on n equal steps of
    [-1/4, 1/4], with rational heights of either sign summing to a nonzero
    number, whose largest |(f * f)(t)| is at most a (∫ f)², computed exactly.
    Scaled to integral 1, it's admissible."""
    heights = read_heights(cert, nonnegative=False)
    _compare(value, max_autoconvolution(heights, signed=True), bound, "largest normalized |autoconvolution|")


def barnard_steinerberger_check_witness(params: Mapping[str, int], bound: str, value: int | str, cert: Mapping[str, Any]) -> None:
    """C >= a is witnessed by a step function f with nonnegative rational
    heights, not all 0, on the steps [i / K, (i + 1) / K) for i = 0, …, n - 1,
    with K given as cells_per_unit, whose autocorrelation ∫ f(x) f(x + t) dx is
    at least a (∫ f)² at every shift t in [0, 1], computed exactly. Scaled to
    integral 1, it's admissible."""
    k = cert["witness"].get("cells_per_unit")
    if not isinstance(k, int) or isinstance(k, bool) or k < 1:
        raise CertificateError("Barnard–Steinerberger witnesses need cells_per_unit: a positive integer K, the steps being [i/K, (i+1)/K)")
    heights = read_heights(cert, nonnegative=True)
    _compare(value, min_autocorrelation(heights, k), bound, "least normalized autocorrelation on [0, 1]")


FAMILIES = {
    "autoconvolution-supremum": Family(
        id_pattern=re.compile(r"autoconvolution-supremum"),
        lean_module="LeapsInBounds.Statements.Autocorrelation",
        lean_statement=_lean_statement("AutoconvolutionSupremum"),
        check_witness=autoconvolution_supremum_check_witness,
        witness_bound="upper",
        values="radical",
    ),
    "barnard-steinerberger": Family(
        id_pattern=re.compile(r"barnard-steinerberger"),
        lean_module="LeapsInBounds.Statements.Autocorrelation",
        lean_statement=_lean_statement("BarnardSteinerberger"),
        check_witness=barnard_steinerberger_check_witness,
        witness_bound="lower",
        values="radical",
    ),
    "signed-autoconvolution-supremum": Family(
        id_pattern=re.compile(r"signed-autoconvolution-supremum"),
        lean_module="LeapsInBounds.Statements.Autocorrelation",
        lean_statement=_lean_statement("SignedAutoconvolutionSupremum"),
        check_witness=signed_autoconvolution_supremum_check_witness,
        witness_bound="upper",
        values="radical",
    ),
}
