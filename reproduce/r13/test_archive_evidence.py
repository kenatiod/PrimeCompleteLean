"""Fast fail-closed tests for the R13 archive helper (no Lean or network)."""
import hashlib
import io
import tempfile
import unittest
from pathlib import Path
from zipfile import ZipFile

import archive_evidence as a


def zip_bytes(*items):
    stream = io.BytesIO()
    with ZipFile(stream, "w") as z:
        for name, content in items:
            z.writestr(name, content)
    return stream.getvalue()


def record(name, data):
    return {"name": name, "id": 1, "size_in_bytes": len(data),
            "digest": "sha256:" + hashlib.sha256(data).hexdigest()}


class ArchiveTests(unittest.TestCase):
    def test_release_manifest(self):
        _, m = a.load_manifest()
        self.assertEqual(len(a.entries(m)), 366)
        self.assertEqual(sum(r["size_in_bytes"] for _, _, r in a.entries(m)), 45222599)

    def test_valid_shard(self):
        data = zip_bytes(("manifest.json", b"{}"), ("PrimeComplete/test.olean", b"proof"))
        a.artifact_bytes(data, record("block35-shard-0", data))

    def test_corruption(self):
        data = zip_bytes(("manifest.json", b"{}"))
        with self.assertRaises(ValueError):
            a.artifact_bytes(data[:-1] + b"x", record("block35-shard-0", data))

    def test_missing_receipt(self):
        data = zip_bytes(("different.json", b"{}"))
        with self.assertRaises(ValueError):
            a.artifact_bytes(data, record("block35-replay-0", data))

    def test_traversal_and_duplicate(self):
        for names in [("../outside",), ("/absolute",), ("dir\\escape",),
                      ("C:relative",), ("a/b","a/B"), ("a//b",)]:
            data = zip_bytes(*[(n, b"data") for n in names])
            with self.subTest(names=names), self.assertRaises(ValueError):
                a.artifact_bytes(data, record("audit", data))

    def test_bundle_and_extract(self):
        data = zip_bytes(("manifest.json", b"{}"), ("PrimeComplete/test.olean", b"proof"))
        r = record("block35-shard-0", data)
        m = {"runs": [{"run": {"id": 49840865595}, "artifacts": [r]}]}
        raw = b"test manifest"
        member = a.entries(m)[0][0]
        with tempfile.TemporaryDirectory() as d:
            archive = Path(d) / "bundle.zip"
            with ZipFile(archive, "w") as z:
                a.write_entry(z, "archive_manifest.json", raw)
                a.write_entry(z, member, data)
            a.verify(archive, raw, m)
            target = Path(d) / "r13-downloads"
            a.extract(archive, target, raw, m)
            self.assertEqual((target / "block35/shards/block35-shard-0/PrimeComplete/test.olean").read_bytes(), b"proof")
            with self.assertRaises(ValueError):
                a.extract(archive, target, raw, m)
            with self.assertRaises(ValueError):
                a.verify(archive, b"other manifest", m)
            with ZipFile(archive, "a") as z:
                z.writestr("extra", b"data")
            with self.assertRaises(ValueError):
                a.verify(archive, raw, m)


if __name__ == "__main__":
    unittest.main()
