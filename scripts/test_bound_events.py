"""Run with PYTHONPATH=scripts python -m unittest test_bound_events."""

import unittest

from process_data import Value, bound_events, comparison_value


def source(expr, date="1981-05"):
    return {"source": "paper", "value": Value(expr), "date": date, "via": None}


def certificate(n, date="2026-12-29"):
    return {"id": str(n), "value": n, "approx": n, "submitted": date, "date": date,
            "submitted_by": "contributor", "submitted_by_github": True,
            "status": "verified", "kind": "lean"}


class TowerTests(unittest.TestCase):
    def test_finite_unions(self):
        tower = "5^{3^{5^{3^{5^{3^{5^{3^{5^{3}}}}}}}}}"
        events = bound_events("upper", [source(tower)],
                              [certificate(326), certificate(324, "2027-01-01")])
        self.assertEqual([e["value"].key for e in events], [tower, "326", "324"])
        self.assertIsNone(events[0]["value"].decimal_approx)
        self.assertEqual([e["evidence"]["certificate"] for e in events], ["324"] * 3)

    def test_direction_and_date(self):
        tower = r"3\uparrow\uparrow 6"
        self.assertEqual(len(bound_events("lower", [source(tower)], [certificate(45)])), 1)
        early = certificate(45, "1970")
        self.assertEqual(len(bound_events("upper", [source(tower)], [early])), 1)
        self.assertEqual(len(bound_events("lower", [source(tower)], [early])), 2)
        self.assertGreater(comparison_value(Value(r"10\uparrow\uparrow 11010000"), 99), 99)

    def test_tower_can_be_smaller_or_equal(self):
        # The exponent is 2^(2^2) = 16. This also checks right associativity.
        tower = "2^{2^{2^{2}}}"
        events = bound_events("upper", [source(tower)], [certificate(65537)])
        self.assertEqual(len(events), 1)
        self.assertIsNone(events[0]["evidence"]["certificate"])
        events = bound_events("upper", [source(tower)], [certificate(65536)])
        self.assertEqual(len(events), 1)
        self.assertEqual(events[0]["evidence"]["certificate"], "65536")
        events = bound_events("upper", [source(tower)], [certificate(65535)])
        self.assertEqual(len(events), 2)
        # A comparison cap must never be reported as equality to a past value.
        events = bound_events("upper", [source(tower)], [certificate(8, "1970"), certificate(7, "1971")])
        self.assertFalse(any(e["also_in"] for e in events))

    def test_unknown_and_ordinary_values(self):
        for expr in (r"2\uparrow\uparrow 2\uparrow\uparrow 10", "2^{3^{0^{4}}}", "3^{3^{3^{3}}"):
            self.assertIsNone(comparison_value(Value(expr), 12))
            self.assertEqual(len(bound_events("upper", [source(expr)], [certificate(12)])), 1)
        self.assertEqual(comparison_value(Value("42"), 7), 42)
        self.assertEqual(len(bound_events("upper", [source("42")], [certificate(43)])), 1)
