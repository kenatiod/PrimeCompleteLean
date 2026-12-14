#!/usr/bin/env python3
"""Build/export one fixed block-45 shard or verify and assemble all shards.

Compiled artifacts are not untrusted mathematical proofs: they must come
from this pinned trusted CI build. SHA256 checks are integrity checks only.
The final kernel assembly checks index coverage; independent source replay
remains available and is the stronger reproducibility check.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess

PREFIX = "PrimeComplete/A118478Certificate/"
LIB = Path(".lake/build/lib/lean")
NS = "PrimeComplete.A118478Certificate.ThresholdTree."


def run(*args):
    subprocess.run(args, check=True)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pin():
    return dict(commit=subprocess.check_output(["git","rev-parse","HEAD"], text=True).strip(),
                toolchain=Path("lean-toolchain").read_text().strip(),
                manifest=sha(Path("lake-manifest.json")),
                shared_data=sha(LIB / (PREFIX+"Block45Data.olean")))


def names(shard):
    return [f"Block45Chunk{i:03}" for i in range(16*shard,16*(shard+1))]


def replay_data():
    run("lake","env","leanchecker","-v",(PREFIX+"Block45Data").replace("/","."))


def build(shard, out):
    replay_data()
    out.mkdir(parents=True, exist_ok=True)
    targets = names(shard)
    for name in targets:
        module = (PREFIX+name).replace("/",".")
        run("lake","build","+"+module)
        run("lake","env","leanchecker","-v",module)
    audit = out/"audit.lean"
    audit.write_text("".join(f"import {(PREFIX+n).replace('/', '.')}\n" for n in targets)
        + "".join(f"#print axioms {NS}block45_chunk{i:03}\n" for i in range(16*shard,16*(shard+1))))
    with (out/"audit.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(audit)],stdout=f,stderr=subprocess.STDOUT,check=True)
    policy = json.loads(Path("benchmarks/block45_axiom_policy.json").read_text())
    policy["packages"]["root"] = {NS+f"block45_chunk{i:03}":[] for i in range(16*shard,16*(shard+1))}
    (out/"policy.json").write_text(json.dumps(policy))
    run("python3","scripts/check_axioms.py","root",str(out/"audit.log"),
        "--policy",str(out/"policy.json"),"--report",str(out/"audit.json"))
    records = []
    for name in targets:
        rel = Path(PREFIX+name+".olean")
        src = Path(PREFIX+name+".lean")
        dest = out/rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(LIB/rel,dest)
        records.append(dict(path=str(rel),sha256=sha(dest),source_sha256=sha(src)))
    (out/"manifest.json").write_text(json.dumps(dict(pin=pin(),shard=shard,records=records),indent=2))


def import_shard(folder, shard):
    manifest_path = folder/"manifest.json"
    m = json.loads(manifest_path.read_text())
    if m["pin"] != pin() or m["shard"] != shard:
        raise ValueError("pin or shard mismatch")
    expected = {PREFIX+n+".olean" for n in names(shard)}
    paths = [r["path"] for r in m["records"]]
    if len(paths)!=len(expected) or set(paths)!=expected:
        raise ValueError("incomplete, duplicate or unexpected shard records")
    for r in m["records"]:
        rel = Path(r["path"])
        if sha(folder/rel)!=r["sha256"] or sha(rel.with_suffix(".lean"))!=r["source_sha256"]:
            raise ValueError("artifact/source mismatch")
        dest=LIB/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(folder/rel,dest)
        if sha(dest)!=r["sha256"]:
            raise ValueError("installed artifact mismatch")
    return dict(pin=m["pin"], shard=shard, manifest_sha256=sha(manifest_path))


def replay(shard, folder, receipt):
    replay_data()
    record = import_shard(folder, shard)
    for name in names(shard):
        run("lake","env","leanchecker","-v",(PREFIX+name).replace("/","."))
    # No Lake build of downloaded modules: replay the exact installed bytes.
    if import_shard(folder, shard) != record:
        raise ValueError("manifest changed during replay")
    receipt.write_text(json.dumps(record,indent=2))
    print(f"PASS cross-runner replay shard {shard}")


def assemble(root, receipts):
    replay_data()
    for shard in range(32):
        record = import_shard(root/f"block45-shard-{shard}", shard)
        receipt = json.loads((receipts/f"block45-replay-{shard}"/"receipt.json").read_text())
        if record != receipt:
            raise ValueError("missing or mismatched replay receipt")
    print("PASS exact replay receipt coverage: 32 shards, 512 chunks")
    # Build group proofs directly from imported chunks, without Lake rebuilds.
    for g in range(64):
        module = PREFIX+f"Block45Group{g:02}"
        run("lake","env","lean","-o",str(LIB/(module+".olean")),module+".lean")
        run("lake","env","leanchecker","-v",module.replace("/","."))
    for r in range(8):
        module = PREFIX+f"Block45Region{r:02}"
        run("lake","env","lean","-o",str(LIB/(module+".olean")),module+".lean")
        run("lake","env","leanchecker","-v",module.replace("/","."))
    # Do not run lake build on the assembly: missing build traces would
    # cause recompilation. Invoke Lean directly with all imported oleans.
    assembly=Path(PREFIX+"Block45Assembly.lean")
    target=LIB/assembly.with_suffix(".olean")
    run("lake","env","lean","-o",str(target),str(assembly))
    run("lake","env","leanchecker","-v",(PREFIX+"Block45Assembly").replace("/","."))
    with Path("block45-axioms.log").open("w") as f:
        subprocess.run(["lake","env","lean","benchmarks/Block45Audit.lean"],
                       stdout=f,stderr=subprocess.STDOUT,check=True)
    run("python3","scripts/check_axioms.py","root","block45-axioms.log",
        "--policy","benchmarks/block45_axiom_policy.json","--report","block45-axioms.json")
    run("python3","scripts/check_production_headlines.py","block45","block45-axioms.json")
    print("PASS complete block45 coverage: 512 chunk modules, 64 groups, 8 regions, 589 audited declarations")


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest="cmd",required=True)
    b=sub.add_parser("build"); b.add_argument("shard",type=int,choices=range(32)); b.add_argument("out",type=Path)
    a=sub.add_parser("assemble"); a.add_argument("root",type=Path); a.add_argument("receipts",type=Path)
    r=sub.add_parser("replay"); r.add_argument("shard",type=int,choices=range(32)); r.add_argument("folder",type=Path); r.add_argument("receipt",type=Path)
    args=p.parse_args()
    if args.cmd=="build": build(args.shard,args.out)
    elif args.cmd=="replay": replay(args.shard,args.folder,args.receipt)
    else: assemble(args.root,args.receipts)
