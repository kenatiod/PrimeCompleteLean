import tempfile
import unittest
from pathlib import Path

from import_pell_certificates import generate
from make_pell_import_fixture import make_fixture


class ImportTests(unittest.TestCase):
    def test_complete_and_missing(self):
        with tempfile.TemporaryDirectory() as tmp:
            base=Path(tmp)
            archive=base/"archive"
            make_fixture(archive)
            out=generate(archive,base/"repo",2,1)
            self.assertTrue((out/"All.lean").is_file())
            self.assertEqual(len(list(out.glob("Order*/*.lean"))),3)
            with self.assertRaises(ValueError):
                generate(archive,base/"repo",2,1)
            (archive/"order_02"/"masks_000003_000003.jsonl.gz").unlink()
            with self.assertRaises(OSError):
                generate(archive,base/"missing",2,1)
            self.assertFalse((base/"missing"/"PrimeComplete/Certificates/Generated/Through02").exists())

    def test_corrupt(self):
        with tempfile.TemporaryDirectory() as tmp:
            base=Path(tmp)
            make_fixture(base/"archive")
            f=base/"archive/order_01/masks_000001_000001.jsonl.gz"
            f.write_bytes(f.read_bytes()+b"corrupt")
            with self.assertRaises(ValueError):
                generate(base/"archive",base/"repo",2,1)


if __name__=="__main__":
    unittest.main()
