import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from validate_generated_sources import validate, validate_tree
from import_pell_certificates import generate
from make_pell_import_fixture import make_fixture


class GeneratedSourceTests(unittest.TestCase):
    def test_generators(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            make_fixture(base / "archive")
            out = generate(base / "archive", base / "repo", 2, 1, kernel_only=True)
            self.assertEqual(validate_tree(out), 7)
            subprocess.run([sys.executable, str(Path(__file__).resolve().with_name(
                "generate_kernel_sieve.py"))], cwd=base, check=True)
            self.assertEqual(validate_tree(base / "PrimeComplete/Track0/SieveGenerated"), 66)

    def test_forbidden_syntax(self):
        for source in (
            "set_option debug.skipKernelTC true in",
            "set_option maxHeartbeats 0 in set_option debug.skipKernelTC true",
            "theorem check : true := by native_decide",
            "axiom check : true", "unsafe def rows := 0",
            "theorem check : true := by sorry", "theorem check : true := by admit",
            "macro check : theorem", "elab check : theorem",
            "def rows := 0\n  implemented_by check", "def rows := 0\n  extern check",
            "import Mathlib", "#eval check", "def rows := \u200b0",
            "def rows := «check»", "def rows := \"check\"",
            "/- ignored -/\naxiom check : true",
            "set_option pp.fullNames false", "theorem check : true := by\n  run_tac check",
            "theorem check : true := by\n  exact Lean.ofReduceBool",
        ):
            with self.subTest(source=source), self.assertRaises(ValueError):
                validate(source)

    def test_missing_tree(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                validate_tree(Path(tmp))


if __name__ == "__main__":
    unittest.main()
