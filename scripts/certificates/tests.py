"""Tests of the clique search, compiled and in Python, of counting distinct
values, and of coset graphs.

Usage: PYTHONPATH=scripts python -m unittest certificates.tests
"""

import itertools
import random
import unittest
from unittest import mock

import numpy as np

from . import graphs
from .compiled import clique_search_program, find_clique
from .errors import CertificateError
from .families.cage import cage_check_witness
from . import streaming


def random_graph(rng: random.Random, n: int, density: float, size: int = 1, rotated: int = 0) -> list[int]:
    """A random graph, whose first `rotated` vertices have the symmetry that
    find_rotation looks for, with blocks of the size given."""
    adj = [0] * n
    decided = set()
    for u, v in itertools.combinations(range(n), 2):
        edge = rng.random() < density
        # The pair, and all its images if the rotation moves both ends
        while (u, v) not in decided:
            decided |= {(u, v), (v, u)}
            if edge:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
            if max(u, v) < rotated:
                u, v = (w // size * size + (w % size + 1) % size for w in (u, v))
    return adj


def clique_number(adj: list[int]) -> int:
    """By listing every clique, with no bounds or symmetry."""
    def extend(candidates: int) -> int:
        best = 0
        while candidates:
            v = candidates.bit_length() - 1
            candidates ^= 1 << v
            best = max(best, 1 + extend(candidates & adj[v]))
        return best
    return extend((1 << len(adj)) - 1)


class CliqueSearch(unittest.TestCase):
    def setUp(self) -> None:
        self.program = clique_search_program()

    def check(self, adj: list[int]) -> None:
        largest = clique_number(adj)
        for k in range(largest + 3):
            expected = k <= largest
            with mock.patch.object(graphs, "clique_search_program", return_value=None):
                self.assertEqual(graphs.has_clique(adj, k), expected, (adj, k))
            if self.program:
                with mock.patch.object(graphs, "MIN_COMPILED_VERTICES", 0):
                    self.assertEqual(graphs.has_clique(adj, k), expected, (adj, k))
                if adj and k:
                    self.assertEqual(find_clique(self.program, [(adj, k)]), expected, (adj, k))

    def test_compiles(self) -> None:
        self.assertIsNotNone(self.program)

    def test_small(self) -> None:
        self.check([])
        self.check([0])
        self.check([0, 0])
        self.check([2, 1])

    def test_random(self) -> None:
        rng = random.Random(1)
        for _ in range(60):
            self.check(random_graph(rng, rng.randrange(1, 30), rng.uniform(0.1, 0.8)))

    def test_word_boundaries(self) -> None:
        rng = random.Random(2)
        for n in (63, 64, 65, 127, 128, 129):
            self.check(random_graph(rng, n, 0.3))
            # A clique on the last vertices only
            adj = [0] * n
            for u, v in itertools.permutations(range(n - 5, n), 2):
                adj[u] |= 1 << v
            self.check(adj)

    def test_symmetric(self) -> None:
        rng = random.Random(3)
        for _ in range(60):
            size, blocks, others = rng.randrange(2, 11), rng.randrange(1, 4), rng.randrange(4)
            adj = random_graph(rng, size * blocks + others, rng.uniform(0.2, 0.7), size, size * blocks)
            _, rotated = graphs.find_rotation(adj)
            self.assertGreater(rotated, 0)
            self.check(adj)

    def test_clique_in_a_later_search(self) -> None:
        if not self.program:
            self.skipTest("no C++ compiler")
        triangle, path = [0b110, 0b101, 0b011], [0b010, 0b101, 0b010]
        self.assertTrue(find_clique(self.program, [(path, 3), (triangle, 3)]))
        self.assertFalse(find_clique(self.program, [(path, 3), (triangle, 4)]))


class CountDistinct(unittest.TestCase):
    def test_against_a_set(self):
        rng = random.Random(1)
        edges = [k << 56 for k in range(256)] + [(k << 56) - 1 for k in range(1, 257)]
        for values in ([], [0], edges + edges[::3], [rng.getrandbits(64) >> 50 for _ in range(5000)], [rng.getrandbits(64) for _ in range(5000)] * 2):
            chunks = [b"".join(v.to_bytes(8, "little") for v in values[i:i + 97]) for i in range(0, len(values), 97)]
            with mock.patch.object(streaming, "MERGE_DIGESTS", 300):
                self.assertEqual(streaming.count_distinct(iter(chunks)), (len(values), len(set(values))))


class CosetGraphs(unittest.TestCase):
    """The coset-pgl2 witness against the same graph built in full."""

    def check(self, k: int, g: int, n: int, p, A, T, **more) -> None:
        data = {"p": p, "A": A, "T": T, **more}
        cage_check_witness({"k": k, "g": g}, "upper", n, {"id": "test", "witness": {"format": "coset-pgl2", "data": data}})

    def build(self, p: int, A: list[list[int]], T: list[int], cover: bool) -> tuple[int, set[int], int]:
        """The number of vertices, the degrees and the girth of the graph, from
        every element of the group and every edge."""
        def normal(m):
            scale = pow(next(x for x in m if x), -1, p)
            return tuple(x * scale % p for x in m)

        def times(m, n):
            return normal([sum(m[2 * i + j] * n[2 * j + l] for j in range(2)) % p for i in range(2) for l in range(2)])

        squares = {x * x % p for x in range(1, p)}
        special = all((m[0] * m[3] - m[1] * m[2]) % p in squares for m in [*A, T])
        group = [
            m for m in itertools.product(range(p), repeat=4)
            if (d := (m[0] * m[3] - m[1] * m[2]) % p) and (d in squares or not special) and next(x for x in m if x) == 1
        ]
        subgroup = {(1, 0, 0, 1)}
        while len(larger := subgroup | {times(a, normal(b)) for a in subgroup for b in A}) > len(subgroup):
            subgroup = larger
        coset = {m: frozenset(times(m, a) for a in subgroup) for m in group}
        number = {c: i for i, c in enumerate(set(coset.values()))}
        n = len(number)
        edges = {(number[coset[m]], number[coset[times(m, normal(T))]]) for m in group}
        if cover:
            edges = {(2 * u, 2 * v + 1) for u, v in edges}
        else:
            self.assertTrue(all((v, u) in edges for u, v in edges))
            edges = {(u, v) for u, v in edges if u < v}
        n *= 2 if cover else 1
        u, v = (np.array(ends, dtype=np.int64) for ends in zip(*sorted(edges)))
        return n, set(np.bincount(np.concatenate([u, v]), minlength=n).tolist()), graphs.girth(n, u, v, limit=30)

    def test_against_the_whole_graph(self) -> None:
        rng = random.Random(1)
        seen = set()
        while len(seen) < 40:
            p = rng.choice([5, 7, 11, 13])
            A = [[rng.randrange(p) for _ in range(4)] for _ in range(rng.choice([1, 1, 2]))]
            a, b, c = (rng.randrange(p) for _ in range(3))
            T = [a, b, c, -a % p]
            cover = rng.random() < 0.4
            try:
                graph = graphs.CosetGraph(p, [tuple(m) for m in A], tuple(T))
            except CertificateError:
                continue
            if graph.order_A > 60 or graph.degree < 3:
                continue
            n, degrees, girth = self.build(p, A, T, cover)
            self.assertEqual(degrees, {graph.degree})
            self.check(graph.degree, girth, n, p, A, T, double_cover=cover)
            for k, g, wrong in [(graph.degree, girth - 1, n), (graph.degree, girth + 1, n), (graph.degree + 1, girth, n), (graph.degree, girth, n - 1)]:
                with self.assertRaises(CertificateError):
                    self.check(k, g, wrong, p, A, T, double_cover=cover)
            seen.add((p, graph.order_A, graph.degree, girth, cover))

    def test_known_record(self) -> None:
        # n(10, 9) <= 100073, which a certificate here proves with the whole graph
        self.check(10, 9, 100073, 229, [[1, 0, 0, 228], [1, 1, 103, 28]], [1, 195, 162, 228])

    def test_refuses(self) -> None:
        good = {"p": 13, "A": [[1, 1, 0, 1]], "T": [0, 1, 12, 0]}
        for bad in [
            {"p": 15}, {"p": True}, {"p": 2}, {"A": []}, {"A": [[1, 1, 1, 1]]}, {"A": [[1, 1, 0, 13]]}, {"A": [1, 1, 0, 1]},
            {"T": [1, 1, 0, 1]}, {"T": [1, 0, 0, 1]}, {"T": None}, {"A": [[0, 1, 12, 0]]}, {"double_cover": 1}, {"q": 1},
        ]:
            with self.assertRaises(CertificateError, msg=str(bad)):
                self.check(13, 3, 84, **{**good, **bad})


if __name__ == "__main__":
    unittest.main()
