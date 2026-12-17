"""Covering codes: the fewest words of length n over an alphabet of q symbols
such that every word is within Hamming distance R of one of them."""

import re
from typing import Any, Mapping

import numpy as np

from ..errors import CertificateError
from ..family import Family
from ..witness import read_witness_data

# The symbols of the alphabet, in order: digits, then letters for q > 10
SYMBOLS = "0123456789abcdefghijklmnopqrstuvwxyz"
# The most words a witness can list
MAX_SEEDS = 10_000_000
# The most syndromes checked: the checker holds a boolean for each of the
# q^(n - k) cosets of the linear code, or for each word with no linear code
MAX_SYNDROMES = 3**16


def covering_code_lean_statement(params: Mapping[str, int], bound: str, value: int) -> tuple[str, list[int]]:
    name = "LowerBound" if bound == "lower" else "UpperBound"
    return f"LeapsInBounds.CoveringCode.{name}", [params['q'], params['n'], params['R'], value]


def symbol_names(q: int) -> str:
    """The symbols of a q-ary alphabet, for messages."""
    return f"{SYMBOLS[0]} to {SYMBOLS[q - 1]}"


def read_words(data: str, q: int, n: int, what: str = "Codewords") -> np.ndarray:
    """Parse whitespace-separated words of n symbols, the digits 0 to 9 and
    then the letters a to z, below q, into an array of shape (number of
    words, n)."""
    words = data.split() if isinstance(data, str) else data
    if len(words) > MAX_SEEDS:
        raise CertificateError(f"Witness has more than {MAX_SEEDS} words")
    alphabet = set(SYMBOLS[:q])
    out = np.empty((len(words), n), dtype=np.uint8)
    for i, word in enumerate(words):
        if not isinstance(word, str) or len(word) != n or not set(word) <= alphabet:
            raise CertificateError(f"{what} must be {n} symbols from {symbol_names(q)}, not {str(word)[:40]!r}")
        out[i] = [SYMBOLS.index(c) for c in word]
    return out


def is_prime(q: int) -> bool:
    return q >= 2 and all(q % d for d in range(2, int(q**0.5) + 1))


def row_reduce(G: np.ndarray, q: int) -> tuple[np.ndarray, list[int]]:
    """The reduced row echelon form of G over GF(q), for q prime, without
    zero rows, and its pivot columns."""
    G = G.astype(np.int64) % q
    pivots = []
    row = 0
    for col in range(G.shape[1]):
        nonzero = [i for i in range(row, G.shape[0]) if G[i, col]]
        if not nonzero:
            continue
        G[[row, nonzero[0]]] = G[[nonzero[0], row]]
        G[row] = (G[row] * pow(int(G[row, col]), -1, q)) % q
        for i in range(G.shape[0]):
            if i != row and G[i, col]:
                G[i] = (G[i] - G[i, col] * G[row]) % q
        pivots.append(col)
        row += 1
    return G[:row], pivots


def parity_check(G: np.ndarray, n: int, q: int) -> tuple[np.ndarray, int]:
    """A parity-check matrix H of the linear code spanned by the rows of G
    over GF(q), for q prime, with n - k rows, and the code's dimension k:
    Hx = 0 exactly when x is in the code."""
    if G.shape[0] == 0:
        return np.eye(n, dtype=np.int64), 0
    E, pivots = row_reduce(G, q)
    free = [j for j in range(n) if j not in pivots]
    H = np.zeros((len(free), n), dtype=np.int64)
    for r, j in enumerate(free):
        H[r, j] = 1
        for i, p in enumerate(pivots):
            H[r, p] = (-E[i, j]) % q
    return H, len(pivots)


def covered_syndromes(syndromes: np.ndarray, columns: np.ndarray, R: int, q: int) -> np.ndarray:
    """The syndromes within distance R of the given ones: s + Hx for x of
    weight at most R, which is the R-fold sum of {0} and the multiples of the
    columns of H. Syndromes index an array of shape (q,) * r, and adding a
    vector rolls it along each axis. With H the identity, over Z_q for any q,
    the syndromes are the words themselves."""
    r = syndromes.shape[1]
    if r == 0:
        return np.ones((), dtype=bool)
    covered = np.zeros((q,) * r, dtype=bool)
    covered[tuple(syndromes.T)] = True
    axes = tuple(range(r))
    for _ in range(R):
        grown = covered.copy()
        for h in columns:
            for a in range(1, q):
                grown |= np.roll(covered, tuple(int(v) for v in (a * h) % q), axis=axes)
        if np.array_equal(grown, covered):
            break
        covered = grown
    return covered


def covering_code_check_witness(params: Mapping[str, int], bound: str, value: int, cert: Mapping[str, Any]) -> None:
    """K_q(n, R) <= value is witnessed by value words of length n over q
    symbols such that every word is within distance R of one of them.

    The words can be listed in full, or, for q prime, as seeds with the
    generators of a linear code L over GF(q) under `linear`, for the union of
    the cosets of L that contain the seeds. With H a parity-check matrix of L,
    a word y is within distance R of the coset c + L exactly when Hy = Hc + Hx
    for some x of weight at most R, so the code covers every word exactly when
    the syndromes Hc of the seeds, plus the sums of at most R multiples of
    columns of H, give every syndrome. With no linear code, H is the identity
    and the syndromes are the words themselves.
    """
    if bound != "upper":
        raise CertificateError("Covering code witnesses can only certify upper bounds")
    witness = cert["witness"]
    if witness.get("format") != "codewords":
        raise CertificateError("Covering code witnesses must use format: codewords")
    q, n, R = params["q"], params["n"], params["R"]
    if not 2 <= q <= len(SYMBOLS):
        raise CertificateError(f"The alphabet must have from 2 to {len(SYMBOLS)} symbols")
    if not 1 <= n <= 64:
        raise CertificateError("Codes must have length from 1 to 64")
    seeds = read_words(read_witness_data(cert), q, n)
    if seeds.shape[0] == 0:
        raise CertificateError("Witness has no codewords")
    linear = witness.get("linear", [])
    if not isinstance(linear, list):
        raise CertificateError("linear must be a list of generators")
    if linear and not is_prime(q):
        raise CertificateError("A linear code can only be given for a prime alphabet size")
    G = read_words(linear, q, n, "Generators of the linear code")
    H, k = parity_check(G, n, q)
    if q ** (n - k) > MAX_SYNDROMES:
        raise CertificateError(f"The code has {q}^{n - k} syndromes to check, more than {MAX_SYNDROMES}")
    syndromes = (seeds.astype(np.int64) @ H.T) % q
    distinct = np.unique(syndromes, axis=0)
    if distinct.shape[0] != seeds.shape[0]:
        raise CertificateError("Some seeds are in the same coset of the linear code" if k else "Codewords aren't distinct")
    size = seeds.shape[0] * q**k
    if size != value:
        raise CertificateError(f"Code has {size} codewords, not {value}")
    covered = covered_syndromes(distinct, H.T, R, q)
    if not covered.all():
        missing = np.argwhere(~covered)[0]
        raise CertificateError(f"Some words are at distance more than {R} from the code, such as those with syndrome {''.join(SYMBOLS[v] for v in missing)}")


FAMILIES = {
    "covering-code": Family(
        id_pattern=re.compile(r"covering-code-(?P<q>\d+)-(?P<n>\d+)-(?P<R>\d+)"),
        lean_module="LeapsInBounds.Statements.CoveringCode",
        lean_statement=covering_code_lean_statement,
        check_witness=covering_code_check_witness,
        witness_bound="upper",
    ),
}
