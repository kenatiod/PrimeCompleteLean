"""Negative and positive fixtures for the CI axiom gate."""
import unittest
from check_axioms import check

A = "Project.certificate._native.native_decide.ax_1_1"


class GateTests(unittest.TestCase):
    def test_standard_wrapped(self):
        report, errors = check("'T' depends on axioms: [propext,\n Classical.choice, Quot.sound]", {"T": []})
        self.assertFalse(errors)
        self.assertEqual(report["T"]["trust"], "standard axioms only")

    def test_no_axioms(self):
        self.assertFalse(check("'T' does not depend on any axioms", {"T": []})[1])

    def test_missing(self):
        self.assertTrue(check("", {"T": []})[1])

    def test_unknown(self):
        self.assertTrue(check("'T' depends on axioms: [Project.fake]", {"T": []})[1])

    def test_sorry(self):
        self.assertTrue(check("'T' depends on axioms: [sorryAx]", {"T": []})[1])

    def test_native_only_for_approved_owner(self):
        log = f"'T' depends on axioms: [propext, {A}]"
        self.assertFalse(check(log, {"T": ["Project.certificate"]})[1])
        self.assertTrue(check(log, {"T": []})[1])
        self.assertTrue(check(log, {"T": ["Project.other"]})[1])

    def test_native_missing(self):
        self.assertTrue(check("'T' depends on axioms: [propext]", {"T": ["Project.certificate"]})[1])

    def test_legacy_native_not_automatically_allowed(self):
        self.assertTrue(check("'T' depends on axioms: [Lean.ofReduceBool]", {"T": []})[1])

    def test_duplicate_and_unexpected(self):
        self.assertTrue(check("'T' does not depend on any axioms\n'T' does not depend on any axioms", {"T": []})[1])
        self.assertTrue(check("'T' does not depend on any axioms", {"U": []})[1])

    def test_malformed(self):
        self.assertTrue(check("'T' depends on axioms: [propext,", {"T": []})[1])


if __name__ == "__main__":
    unittest.main()
