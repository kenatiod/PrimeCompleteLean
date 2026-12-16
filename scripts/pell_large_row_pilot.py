#!/usr/bin/env python3
"""Select and generate a real largest-unit order-14 row from a pinned v7 ZIP.

This is a single-row kernel cost pilot, not an order exclusion certificate.
The source data is checked by the existing importer's SHA and format checks.
"""
import argparse
import gzip
import json
from pathlib import Path, PurePosixPath
import tempfile
import zipfile

from import_pell_certificates import read_shard, sha256

NS = "PrimeComplete.PellCertificate.Compact.LargeRowPilot"
STANDARD = ["propext", "Classical.choice", "Quot.sound"]


def members(z, r):
    by_name = {}
    for name in z.namelist():
        if name.endswith("/"):
            continue
        key = PurePosixPath(name).name
        if key in by_name:
            raise ValueError("duplicate archive basename: " + key)
        by_name[key] = name
    entries = []
    for key, name in by_name.items():
        if not key.endswith(".jsonl.gz.meta.json"):
            continue
        m = json.loads(z.read(name))
        if m["r"] != r or m["schema"] != "lc-pell-cap-v1":
            raise ValueError("unexpected shard metadata")
        expected = f"masks_{m['lo']:06d}_{m['hi']-1:06d}.jsonl.gz"
        if key != expected+".meta.json" or expected not in by_name:
            raise ValueError("missing or misnamed data shard")
        if m["rows"] != m["hi"]-m["lo"]:
            raise ValueError("wrong row count")
        entries.append((m, by_name[expected], name))
    entries.sort(key=lambda x:x[0]["lo"])
    cursor = 1
    for m, _, _ in entries:
        if m["lo"] != cursor or m["hi"] != min(cursor+64,1<<r):
            raise ValueError("mask gap, overlap, or wrong shard width")
        cursor = m["hi"]
    if cursor != 1<<r:
        raise ValueError("incomplete metadata coverage")
    return entries


def inventory(z, r):
    entries = members(z,r)
    peak = max(entries,key=lambda e:e[0]["max_unit_digits"])
    report = dict(order=r,shards=len(entries),rows=sum(m["rows"] for m,_,_ in entries),
                  compressed_shard_bytes=sum(m["bytes"] for m,_,_ in entries),
                  max_unit_digits=peak[0]["max_unit_digits"],
                  largest_shard=peak[0])
    return report, peak


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--archive",type=Path,required=True)
    p.add_argument("--out",type=Path,required=True)
    a=p.parse_args()
    a.out.mkdir(parents=True,exist_ok=True)
    stats=[]
    for r in (14,15):
        path=a.archive/f"order_{r}.zip"
        with zipfile.ZipFile(path) as z:
            report, peak=inventory(z,r)
            report["archive_sha256"]=sha256(path)
            stats.append(report)
            if r!=14:
                continue
            m, data, meta=peak
            with tempfile.TemporaryDirectory() as tmp:
                root=Path(tmp)
                folder=root/"order_14"
                folder.mkdir()
                dest=folder/PurePosixPath(data).name
                dest.write_bytes(z.read(data))
                dest.with_name(dest.name+".meta.json").write_bytes(z.read(meta))
                rows=read_shard(root,14,m["lo"],m["hi"])
                with gzip.open(dest,"rt",encoding="utf-8") as f:
                    raw=[json.loads(line) for line in f]
                sizes=[max(len(row["x"]),len(row["y"])) for row in raw]
                i=max(range(len(raw)),key=lambda j:sizes[j])
                if sizes[i]!=m["max_unit_digits"]:
                    raise ValueError("unit-size metadata mismatch")
                row=raw[i]
                _,lean=rows[i]
                stats[0]["selected"]=dict(mask=row["mask"],D=row["D"],Q=row["Q"],
                    x_digits=len(row["x"]),y_digits=len(row["y"]),k=row["k"],B=row["B"],
                    divisor_candidates=__import__("math").prod(e+1 for e in row["exponents"]))
                source=Path("PrimeComplete/Certificates/LargeRowPilot.lean")
                source.parent.mkdir(parents=True,exist_ok=True)
                if source.exists():
                    raise ValueError("refusing to overwrite pilot source")
                source.write_text(
                    "import PrimeComplete.CompactPellCertificate\n\n"
                    f"namespace {NS}\n\n"
                    f"def row : CompactRow :=\n{lean}\n\n"
                    "set_option maxRecDepth 32768 in\n"
                    "set_option maxHeartbeats 0 in\n"
                    "theorem check : CompactValid 633555 row := by\n"
                    "  decide +kernel\n\n"
                    f"end {NS}\n")
                (a.out/"LargeRowPilot.lean").write_bytes(source.read_bytes())
    (a.out/"inventory.json").write_text(json.dumps(stats,indent=2)+"\n")
    print(json.dumps(stats,indent=2),flush=True)
    (a.out/"Audit.lean").write_text(
        "import PrimeComplete.Certificates.LargeRowPilot\n\n"
        f"#print axioms {NS}.check\n")
    (a.out/"policy.json").write_text(json.dumps(dict(
        standard_axioms=STANDARD,packages={"root":{NS+".check":[]}}),indent=2)+"\n")


if __name__=="__main__":
    main()
