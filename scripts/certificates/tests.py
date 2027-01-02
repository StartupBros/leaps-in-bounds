"""Tests of the clique search, compiled and in Python, of counting distinct
values, of coset graphs, of cayley-affine graphs, and of Schur colorings.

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
from .families.degree_diameter import degree_diameter_check_witness
from .families.schur import has_monochromatic_sum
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
            for chunk, most in [(1 << 18, 150_000_000), (5, 150_000_000), (3, graph.degree ** 2 + 1)]:
                with mock.patch.multiple(graphs, COSET_CHUNK=chunk, MAX_COSET_LAYER=most):
                    try:
                        self.check(graph.degree, girth, n, p, A, T, double_cover=cover)
                    except CertificateError as e:
                        # Only for a graph that needs more than two distances
                        self.assertRegex(str(e), "too many vertices")
                        self.assertGreater(girth, 6)
                    for k, g, value, error in [
                        (graph.degree, girth - 1, n, "girth|too many vertices"), (graph.degree, girth + 1, n, "girth|too many vertices"),
                        (graph.degree + 1, girth, n, "regular"), (graph.degree, girth, n - 1, "vertices"),
                    ]:
                        with self.assertRaisesRegex(CertificateError, error):
                            self.check(k, g, value, p, A, T, double_cover=cover)
            seen.add((p, graph.order_A, graph.degree, girth, cover))

    def test_known_record(self) -> None:
        # n(10, 9) <= 100073, which a certificate here proves with the whole graph
        self.check(10, 9, 100073, 229, [[1, 0, 0, 228], [1, 1, 103, 28]], [1, 195, 162, 228])

    def test_last_distance_in_passes(self) -> None:
        # Two graphs of girth 8 where, one vertex expanded at a time, the first
        # pass over the vertices at distance 4 has none of the repeated names
        for k, n, p, A, T, most in [
            (3, 4048, 23, [21, 17, 21, 11], [13, 4, 4, 10], 18),
            (4, 1224, 17, [10, 3, 0, 11], [14, 15, 3, 3], 48),
        ]:
            with mock.patch.multiple(graphs, COSET_CHUNK=1, MAX_COSET_LAYER=most):
                self.check(k, 8, n, p, [A], T)
                with self.assertRaisesRegex(CertificateError, "too many vertices at distance 4"):
                    self.check(k, 9, n, p, [A], T)
                with self.assertRaisesRegex(CertificateError, "girth more than 6"):
                    self.check(k, 6, n, p, [A], T)

            with mock.patch.multiple(graphs, COSET_CHUNK=1, MAX_COSET_LAYER=most, MAX_COSET_PASSES=1):
                with self.assertRaisesRegex(CertificateError, r"no cycle of length 8 in 1 of \d passes"):
                    self.check(k, 8, n, p, [A], T)

    def test_neighbors_at_the_last_distance(self) -> None:
        # Graphs of odd girth where the first vertex at the last distance has
        # no neighbor at that distance. What comes after isn't held.
        for k, g, n, p, A, T, most in [
            (3, 7, 56, 7, [5, 1, 0, 3], [0, 2, 6, 0], 18),
            (4, 5, 30, 5, [4, 1, 2, 0], [4, 3, 2, 1], 16),
        ]:
            with mock.patch.multiple(graphs, COSET_CHUNK=1):
                with self.assertRaisesRegex(CertificateError, f"has girth {g}, not {g + 1}"):
                    self.check(k, g + 1, n, p, [A], T)
                with mock.patch.multiple(graphs, MAX_COSET_LAYER=most):
                    self.check(k, g, n, p, [A], T)

    def test_refuses(self) -> None:
        good = {"p": 13, "A": [[1, 1, 0, 1]], "T": [0, 1, 12, 0]}
        self.check(13, 3, 84, **good)
        for bad, error in [
            ({"p": 15}, "odd prime"), ({"p": True}, "odd prime"), ({"p": 2}, "odd prime"), ({"p": 1048583}, "odd prime"),
            ({"A": []}, "a list of matrices"), ({"A": [1, 1, 0, 1]}, "a list of matrices"), ({"A": [[1, 1, 0, 14]]}, "from 0 to"),
            ({"A": [[1, 1, 0, True]]}, "from 0 to"), ({"T": [0, 1, -1, 0]}, "from 0 to"), ({"T": None}, "from 0 to"),
            ({"A": [[1, 1, 1, 1]]}, "singular"), ({"T": [1, 1, 1, 1]}, "singular"),
            ({"T": [1, 0, 0, 1]}, "an involution"), ({"T": [2, 0, 0, 2]}, "an involution"), ({"T": [1, 1, 0, 1]}, "an involution"),
            ({"A": [[0, 1, 12, 0]]}, "must not be in A"), ({"A": [[0, 2, 11, 0]]}, "must not be in A"),
            ({"double_cover": 1}, "true or false"), ({"q": 1}, "must have p, A and T"),
        ]:
            with self.subTest(bad), self.assertRaisesRegex(CertificateError, error):
                self.check(13, 3, 84, **{**good, **bad})
        with mock.patch.object(graphs, "MAX_COSET_SUBGROUP", 12), self.assertRaisesRegex(CertificateError, "more than 12 elements"):
            self.check(13, 3, 84, **good)


class CayleyAffineGraphs(unittest.TestCase):
    """The search of cayley-affine graphs, and the checks on their groups."""

    # m, r, p, c, n, M, Z: with m below, at and above whole words, and p not prime
    GROUPS = [
        (7, 2, 2, 7, 3, [[0, 0, 1], [1, 0, 1], [0, 1, 0]], [[1, 0, 0], [0, 1, 0], [0, 0, 1]]),
        (1, 0, 3, 8, 2, [[0, 1], [1, 1]], [[2, 0], [0, 2]]),
        (64, 3, 3, 2, 16, [[2]], [[1]]),
        (65, 64, 5, 4, 2, [[2]], [[4]]),
        (128, 127, 4, 2, 2, [[3]], [[1]]),
        (211, 14, 2, 3, 15, [[0, 1], [1, 1]], [[1, 1], [1, 0]]),
    ]

    def product(self, group, g, h):
        m, r, p, c, n, M, Z = group
        x, *f, s, b = g
        X, *F, S, B = h
        for A, times in [(Z, b), (M, s)]:
            for _ in range(times):
                F = [sum(a * v for a, v in zip(row, F)) % p for row in A]
        return ((x + r**b * X) % m, *[(u + v) % p for u, v in zip(f, F)], (s + S) % c, (b + B) % n)

    def data(self, group, connection_set):
        return dict(zip(["m", "r", "p", "c", "n", "M", "Z"], group), connection_set=[list(g) for g in connection_set])

    def test_against_a_plain_search(self) -> None:
        rng = random.Random(0)
        for group, size in itertools.product(self.GROUPS, [1, 3, 5]):
            m, r, p, c, n, M, Z = group
            moduli = [m, *[p] * len(M), c, n]
            identity = (0,) * len(moduli)
            S = set()
            while len(S) < size:
                g = tuple(rng.randrange(q) for q in moduli)
                power = g
                while (following := self.product(group, power, g)) != identity and g != identity:
                    power = following
                if g != identity:
                    S |= {g, power if self.product(group, g, g) != identity else g}
            sizes, seen, layer = [1], {identity}, {identity}
            while layer := {self.product(group, g, h) for g in layer for h in S} - seen:
                seen |= layer
                sizes.append(len(seen))
            read = graphs.read_cayley_affine({"witness": {"data": self.data(group, sorted(S))}})
            with self.subTest(group=group, S=S):
                self.assertEqual(graphs.cayley_affine_ball_sizes(read, 1000), sizes)
                self.assertEqual(graphs.cayley_affine_ball_sizes(read, 2), sizes[:3])

    def check(self, k: int, value: int, **data) -> None:
        cert = {"id": "test", "witness": {"format": "cayley-affine", "data": data}}
        degree_diameter_check_witness({"d": 4, "k": k}, "lower", value, cert)

    def test_bad_witnesses(self) -> None:
        # Z_5 x Z_3^2 acted on by Z_8 x Z_2, of order 720
        good = self.data((5, 4, 3, 8, 2, [[0, 1], [1, 1]], [[2, 0], [0, 2]]), [
            (1, 1, 0, 1, 0), (4, 1, 2, 7, 0), (1, 1, 1, 0, 1), (0, 0, 0, 4, 1)])
        self.check(20, 720, **good)
        for k, value, bad, error in [
            (2, 720, {}, "diameter more than 2"), (20, 719, {}, "has order 720"),
            (20, 720, {"r": 2}, "r.n = 1"), (20, 720, {"c": 4}, "M.c = I"), (20, 720, {"Z": [[0, 1], [1, 1]]}, "Z.n = I"),
            (20, 720, {"Z": [[1, 0], [0, 2]]}, "M Z = Z M"), (20, 720, {"M": [[0, 1]]}, "1 rows of 1"),
            (20, 720, {"Z": [[3, 0], [0, 2]]}, "integers from 0"), (20, 720, {"p": 1}, "p must be"),
            (20, 720, {"connection_set": good["connection_set"][1:]}, "closed under inverses"),
            (20, 720, {"connection_set": good["connection_set"][:1] * 2}, "repeats"),
            (20, 720, {"connection_set": [[0] * 5]}, "identity"), (20, 720, {"connection_set": [[5, 0, 0, 0, 0]]}, "reduced modulo"),
            (20, 720, {"connection_set": good["connection_set"] + [[2, 0, 1, 0, 1]]}, "degree 5"),
        ]:
            with self.subTest(bad), self.assertRaisesRegex(CertificateError, error):
                self.check(k, value, **{**good, **bad})
        with mock.patch.object(graphs, "MAX_CAYLEY_AFFINE_VERTICES", 719), self.assertRaisesRegex(CertificateError, "has 720 elements"):
            self.check(20, 720, **good)


class SchurColorings(unittest.TestCase):
    def test_against_definition(self) -> None:
        rng = random.Random(1)
        found = {False: 0, True: 0}
        for _ in range(1500):
            n = rng.randrange(30)
            colors = "".join(rng.choices("0123456789z"[:rng.randint(1, 11)], k=n))
            for weak in (False, True):
                expected = any(colors[x - 1] == colors[y - 1] == colors[x + y - 1]
                               for x in range(1, n + 1) for y in range(x + weak, n - x + 1))
                found[expected] += 1
                self.assertEqual(has_monochromatic_sum(colors, weak), expected, (colors, weak))
        self.assertGreater(min(found.values()), 300)

    def test_single_sum(self) -> None:
        """One solution is found among many integers."""
        n = 300_001
        # The odd numbers have no sums, and neither do those above n/2
        colors = ["0" if i % 2 else "1" if 2 * i > n else "2" for i in range(1, n + 1)]
        for i in range(2, n // 2 + 1, 2):  # those left, each by its power of 2
            colors[i - 1] = "abcdefghijklmnopqrstuvwxy"[(i & -i).bit_length()]
        self.assertFalse(has_monochromatic_sum("".join(colors)))
        for x, y in [(1, n - 1), (150_000, 150_000), (2, 2)]:
            changed = colors.copy()
            for i in (x, y, x + y):
                changed[i - 1] = "z"
            self.assertTrue(has_monochromatic_sum("".join(changed)))
            self.assertEqual(has_monochromatic_sum("".join(changed), weak=True), x != y)


if __name__ == "__main__":
    unittest.main()
