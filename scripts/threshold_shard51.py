#!/usr/bin/env python3
"""Production block 51: exact 128-shard coverage and cross-runner receipts.

All proof sources are committed and byte-checked against the deterministic
generator. Hashes bind artifacts to the pinned CI run; the independent
leanchecker replays, not hashes alone, supply kernel verification.
"""
import argparse
import json
from pathlib import Path
import shutil
import subprocess

from threshold_shard51_rehearsal import (
    prepare as prepare_sources, load, build, replay as rehearse_replay,
    import_shard, targets, pin, sha, run, lean_command, replay_command,
    PREFIX, MODULE, LIB, PLAN
)

SHARDS = 128


def prepare():
    plan = prepare_sources()
    tracked = set(subprocess.check_output(
        ["git", "ls-files"], text=True).splitlines())
    if set(plan["source_sha256"]) - tracked:
        raise ValueError("production proof sources must all be committed")
    if len(plan["shards"]) != SHARDS or len(plan["layers"][0]) != 4096:
        raise ValueError("unexpected production layout")
    if plan["audited_declarations"] != 4685:
        raise ValueError("unexpected axiom audit scope")
    print("PASS committed source bytes match deterministic generator")


def group_nodes(plan, shard):
    nodes = targets(plan, shard)
    names = {n["module"] for n in nodes}
    groups = [n for n in plan["layers"][1] if set(n["children"]) <= names]
    if len(groups) != 4 or [c for g in groups for c in g["children"]] != [n["module"] for n in nodes]:
        raise ValueError("incorrect group coverage")
    return groups


def replay(shard, folder, out):
    # Exercise the exact successful rehearsal path (including its independent
    # chunk replay, group build/replay, partial interval theorem and audit).
    rehearse_replay(shard, folder, out)
    plan = load()
    records = []
    for g in group_nodes(plan, shard):
        rel = Path(PREFIX)/(g["module"]+".olean")
        dest = out/rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(LIB/rel, dest)
        records.append(dict(path=rel.as_posix(),sha256=sha(dest),
                            source_sha256=sha(rel.with_suffix(".lean"))))
    (out/"groups.json").write_text(json.dumps(dict(
        pin=pin(),shard=shard,receipt_sha256=sha(out/"receipt.json"),
        records=records),indent=2)+"\n")
    print(f"PASS export four independently checked assembly groups for shard {shard}")


def import_groups(plan, shard, folder, receipt):
    path = folder/"groups.json"
    m = json.loads(path.read_text())
    if m["pin"] != pin() or m["shard"] != shard or m["receipt_sha256"] != sha(folder/"receipt.json"):
        raise ValueError("group manifest pin or receipt mismatch")
    if json.loads((folder/"receipt.json").read_text()) != receipt:
        raise ValueError("receipt changed")
    expected = {f"{PREFIX}/{g['module']}.olean" for g in group_nodes(plan,shard)}
    paths = [r["path"] for r in m["records"]]
    if set(paths) != expected or len(paths) != len(expected):
        raise ValueError("incomplete, duplicate or unexpected groups")
    for r in m["records"]:
        rel = Path(r["path"])
        if sha(folder/rel) != r["sha256"] or sha(rel.with_suffix(".lean")) != r["source_sha256"]:
            raise ValueError("group artifact/source mismatch")
        dest = LIB/rel
        if dest.exists():
            raise ValueError("unexpected preinstalled group")
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(folder/rel,dest)
        if sha(dest) != r["sha256"]:
            raise ValueError("installed group mismatch")
    return sha(path)


def exact_folders(root, prefix):
    actual = {x.name for x in root.iterdir()}
    expected = {f"{prefix}-{i}" for i in range(SHARDS)}
    if actual != expected:
        raise ValueError(f"inexact artifact coverage: {actual ^ expected}")


def assemble(root, receipts):
    plan = load()
    exact_folders(root, "block51-shard")
    exact_folders(receipts, "block51-replay")
    run("lake","env","leanchecker","-v",MODULE+".Block51Data")
    bound = []
    for shard in range(SHARDS):
        folder = root/f"block51-shard-{shard}"
        rf = receipts/f"block51-replay-{shard}"
        receipt = import_shard(folder,shard,targets(plan,shard),True)
        if json.loads((rf/"receipt.json").read_text()) != receipt:
            raise ValueError(f"missing or mismatched independent receipt: {shard}")
        group_hash = import_groups(plan,shard,rf,receipt)
        bound.append(dict(**receipt,groups_manifest_sha256=group_hash))
    print("PASS exact 128-shard receipt coverage: 4096 chunks, 512 groups",flush=True)
    # Layer zero was built and kernel-replayed on the independent replay
    # runners; the remaining 64 + 8 + 1 modules are checked here.
    for layer in plan["layers"][2:]+[[plan["root"]]]:
        for node in layer:
            run(*lean_command(node))
            run(*replay_command(node))
        print(f"PASS assembly layer: {len(layer)} modules",flush=True)
    with Path("block51-axioms.log").open("w") as f:
        subprocess.run(["lake","env","lean","benchmarks/Block51Audit.lean"],
                       stdout=f,stderr=subprocess.STDOUT,check=True)
    run("python3","scripts/check_axioms.py","root","block51-axioms.log",
        "--policy","benchmarks/block51_axiom_policy.json","--report","block51-axioms.json")
    run("python3","scripts/check_production_headlines.py","block51","block51-axioms.json")
    # Check the committed sources and installed chunk bytes again after assembly.
    load()
    for shard in range(SHARDS):
        receipt = import_shard(root/f"block51-shard-{shard}",shard,targets(plan,shard),False)
        if receipt != {k:v for k,v in bound[shard].items() if k!="groups_manifest_sha256"}:
            raise ValueError("chunk manifest changed during assembly")
        folder = receipts/f"block51-replay-{shard}"
        if sha(folder/"groups.json") != bound[shard]["groups_manifest_sha256"]:
            raise ValueError("group manifest changed during assembly")
        for record in json.loads((folder/"groups.json").read_text())["records"]:
            if sha(LIB/record["path"]) != record["sha256"]:
                raise ValueError("installed group changed during assembly")
    Path("block51-assembly-receipts.json").write_text(json.dumps(dict(
        pin=pin(),receipts=bound,assembly_sha256=sha(LIB/PREFIX/"Block51Assembly.olean"),
        audit_sha256=sha(Path("block51-axioms.json"))),indent=2)+"\n")
    print("PASS complete block51: 33554432 leaves, 4096 chunks, 584 intermediate modules, 4685 standard-only declarations")


def main():
    p=argparse.ArgumentParser()
    sub=p.add_subparsers(dest="cmd",required=True)
    sub.add_parser("prepare")
    b=sub.add_parser("build")
    b.add_argument("shard",type=int,choices=range(SHARDS))
    b.add_argument("out",type=Path)
    r=sub.add_parser("replay")
    r.add_argument("shard",type=int,choices=range(SHARDS))
    r.add_argument("folder",type=Path)
    r.add_argument("out",type=Path)
    a=sub.add_parser("assemble")
    a.add_argument("root",type=Path)
    a.add_argument("receipts",type=Path)
    args=p.parse_args()
    if args.cmd=="prepare": prepare()
    elif args.cmd=="build": build(args.shard,args.out)
    elif args.cmd=="replay": replay(args.shard,args.folder,args.out)
    else: assemble(args.root,args.receipts)


if __name__=="__main__":
    main()
