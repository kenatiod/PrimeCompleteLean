import json, os, pathlib, shutil, sys, tempfile, unittest
import resume_source_r13 as launcher
from resume_source_r13 import ResumeVerify, FAILED

class TestResume(unittest.TestCase):
    def test_resume_and_tamper(self):
        root = pathlib.Path(tempfile.mkdtemp())
        original_root = launcher.ROOT
        launcher.ROOT = root / "fake-repo"
        try:
            old = root / "old"; old.mkdir()
            report = root / "report"; report.mkdir()
            (old / "first.log").write_text("completed\n")
            (old / (FAILED + ".log")).write_text("failed\n")
            module = launcher.ROOT / ".lake/build/lib/lean/PrimeComplete/Certificates/Generated/Through13/Order09.olean"
            module.parent.mkdir(parents=True, exist_ok=True)
            module.write_bytes(b"test")
            v = ResumeVerify(report, old, 1, False)
            v.run("first", "unused")
            v.run(FAILED, sys.executable, "-c", "print('success')")
            self.assertEqual(len(v.records), 2)
            marker = root / "marker"
            args = [sys.executable, "-c", f"import pathlib,sys;sys.exit(0 if pathlib.Path({str(marker)!r}).exists() else 1)"]
            with self.assertRaises(Exception):
                v.run("next", *args)
            marker.touch()
            v = ResumeVerify(report, old, 1, True)
            v.run("first", "unused")
            v.run(FAILED, sys.executable, "-c", "print('success')")
            v.run("next", *args)
            v.validate_final()
            self.assertEqual(len(v.records), 3)
            self.assertEqual(len(list(report.glob("next.log.incomplete-*"))), 1)
            (report / "first.log").write_text("changed")
            v = ResumeVerify(report, old, 1, True)
            with self.assertRaisesRegex(ValueError, "log changed"):
                v.run("first", "unused")
        finally:
            launcher.ROOT = original_root
            shutil.rmtree(root)

if __name__ == "__main__":
    unittest.main()
