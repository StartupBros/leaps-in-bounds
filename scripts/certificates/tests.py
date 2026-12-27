"""Tests of the clique search, compiled and in Python.

Usage: PYTHONPATH=scripts python -m unittest certificates.tests
"""

import itertools
import random
import unittest
from unittest import mock

from . import graphs
from .compiled import clique_search_program, find_clique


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


if __name__ == "__main__":
    unittest.main()
