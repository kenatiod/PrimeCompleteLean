import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from source_manifest import snapshot


class ManifestTests(unittest.TestCase):
    def test_roundtrip_and_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            root = repo / "generated"
            root.mkdir()
            for name, content in (("All.lean", b"import Test\n"),
                                  ("Audit.lean", b"#print axioms Test\n"),
                                  ("axiom_policy.json", b"{}\n")):
                (root / name).write_bytes(content)
            manifest = repo / "sources.sha256"
            cli = [sys.executable, str(Path(__file__).with_name("source_manifest.py"))]
            def run(mode):
                return subprocess.run(cli + [mode, str(manifest), "generated",
                                              "--repo", str(repo)], capture_output=True)
            self.assertEqual(run("write").returncode, 0)
            self.assertEqual(run("check").returncode, 0)
            self.assertEqual(manifest.read_bytes(), snapshot(repo, ["generated"]))
            self.assertNotEqual(run("write").returncode, 0)
            (root / "All.lean").write_bytes(b"import Test\r\n")
            self.assertNotEqual(run("check").returncode, 0)
            (root / "All.lean").write_bytes(b"import Test\n")
            (root / "Extra.lean").write_bytes(b"\n")
            self.assertNotEqual(run("check").returncode, 0)
            (root / "Extra.lean").unlink()
            (root / "axiom_policy.json").unlink()
            self.assertNotEqual(run("check").returncode, 0)

    def test_missing_root(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(ValueError):
                snapshot(tmp, ["missing"])


if __name__ == "__main__":
    unittest.main()
