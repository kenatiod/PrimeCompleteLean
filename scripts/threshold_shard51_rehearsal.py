#!/usr/bin/env python3
"""Fail-closed production-shard rehearsal for Block51 (width 2, 32 chunks).

Each runner regenerates identical sources and checks their hashes.
The producer exports only kernel-checked compiled modules. The replay
runner checks the exact installed bytes; no Lake rebuild of imported chunks.
The partial shard theorem proves only its interval, not A118478(51).
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from generate_block51_production import (
    make_plan, generate, PREFIX, MODULE, NS, emit_parent
)
from benchmark_block51_concurrent import phase

WIDTH = 2
CHUNKS = 32
WORKERS = 2
LIB = Path(".lake/build/lib/lean")
PLAN = Path("block51-plan.json")


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def run(*args):
    subprocess.run(args, check=True)


def prepare():
    plan = make_plan(WIDTH, CHUNKS)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "sources"
        generate(plan, root)
        for rel, digest in plan["source_sha256"].items():
            src, dest = root / rel, Path(rel)
            if sha(src) != digest:
                raise ValueError("generated source mismatch")
            if dest.exists():
                if sha(dest) != digest:
                    raise ValueError(f"committed source differs from generator: {dest}")
            else:
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(src, dest)
        shutil.copyfile(root / PLAN, PLAN)
    print(f"Generated {len(plan['layers'][0])} chunks; {len(plan['shards'])} shards")
    return plan


def load():
    plan = json.loads(PLAN.read_text())
    expected = make_plan(WIDTH, CHUNKS)
    if any(plan[k] != v for k, v in expected.items()):
        raise ValueError("unexpected generated plan")
    for rel, digest in plan["source_sha256"].items():
        if sha(Path(rel)) != digest:
            raise ValueError("source changed: " + rel)
    return plan


def pin():
    return dict(commit=subprocess.check_output(["git","rev-parse","HEAD"],text=True).strip(),
                toolchain=Path("lean-toolchain").read_text().strip(),
                manifest=sha(Path("lake-manifest.json")),
                plan=sha(PLAN),
                shared_data=sha(LIB/PREFIX/"Block51Data.olean"))


def targets(plan, shard):
    nodes = {x["module"]: x for x in plan["layers"][0]}
    return [nodes[name] for name in plan["shards"][shard]["modules"]]


def lean_command(node):
    name = node["module"]
    return ["lake", "env", "lean", "-o", str(LIB/PREFIX/(name+".olean")),
            str(Path(PREFIX)/(name+".lean"))]


def replay_command(node):
    return ["lake", "env", "leanchecker", "-v", MODULE+"."+node["module"]]


def audited_phase(name, commands, out):
    if phase(name, commands, WORKERS, out) != "passed":
        raise RuntimeError(f"{name} incomplete; refusing certificate export or receipt")


def audit(nodes, out):
    out.mkdir(parents=True, exist_ok=True)
    a = out/"Audit.lean"
    a.write_text("".join(f"import {MODULE}.{n['module']}\n" for n in nodes) +
                 "".join(f"#print axioms {NS}.{n['theorem']}\n" for n in nodes))
    policy = {"standard_axioms":["propext","Classical.choice","Quot.sound"],
              "packages":{"root":{NS+"."+n["theorem"]:[] for n in nodes}}}
    (out/"policy.json").write_text(json.dumps(policy))
    with (out/"audit.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(a)],stdout=f,stderr=subprocess.STDOUT,check=True)
    run("python3","scripts/check_axioms.py","root",str(out/"audit.log"),
        "--policy",str(out/"policy.json"),"--report",str(out/"audit.json"))


def build(shard, out):
    plan = load()
    nodes = targets(plan, shard)
    out.mkdir(parents=True, exist_ok=False)
    run("lake","env","leanchecker","-v",MODULE+".Block51Data")
    audited_phase("build",[(n["module"],lean_command(n)) for n in nodes],out)
    audited_phase("producer-replay",[(n["module"],replay_command(n)) for n in nodes],out)
    audit(nodes,out/"audit")
    records = []
    for n in nodes:
        rel = Path(PREFIX)/(n["module"]+".olean")
        dest = out/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(LIB/rel,dest)
        records.append(dict(path=rel.as_posix(),sha256=sha(dest),
                            source_sha256=sha(rel.with_suffix(".lean"))))
    (out/"manifest.json").write_text(json.dumps(dict(pin=pin(),shard=shard,records=records),indent=2)+"\n")
    print(f"PASS producer shard {shard}: {len(nodes)} chunks")


def import_shard(folder, shard, nodes, install):
    path = folder/"manifest.json"
    m = json.loads(path.read_text())
    if m["pin"] != pin() or m["shard"] != shard:
        raise ValueError("pin or shard mismatch")
    expected = {f"{PREFIX}/{n['module']}.olean" for n in nodes}
    paths = [r["path"] for r in m["records"]]
    if set(paths) != expected or len(paths) != len(expected):
        raise ValueError("missing, unexpected, or duplicate records")
    for r in m["records"]:
        rel = Path(r["path"])
        if sha(folder/rel) != r["sha256"] or sha(rel.with_suffix(".lean")) != r["source_sha256"]:
            raise ValueError("artifact/source mismatch")
        dest = LIB/rel
        if install:
            if dest.exists():
                raise ValueError("unexpected preinstalled chunk: " + str(dest))
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(folder/rel,dest)
        if sha(dest) != r["sha256"]:
            raise ValueError("installed artifact mismatch")
    return dict(pin=m["pin"],shard=shard,manifest_sha256=sha(path))


def partial_assembly(plan, shard, nodes, out):
    # 32 chunks = 4 complete groups at layer 0. Reuse exactly the
    # generated production group sources, then combine the four groups.
    names = {n["module"] for n in nodes}
    groups = [g for g in plan["layers"][1] if set(g["children"]) <= names]
    if len(groups) != 4 or [c for g in groups for c in g["children"]] != [n["module"] for n in nodes]:
        raise ValueError("incomplete group coverage")
    for g in groups:
        run(*lean_command(g))
        run(*replay_command(g))
    node = dict(module=f"Block51ShardRehearsal{shard:03}",
                theorem=f"block51_shard_rehearsal{shard:03}",
                lo=nodes[0]["lo"],hi=nodes[-1]["hi"],
                children=[g["module"] for g in groups])
    path = Path(PREFIX)/(node["module"]+".lean")
    if path.exists():
        raise ValueError("unexpected rehearsal source")
    path.write_text(emit_parent(node,{g["module"]:g for g in groups}))
    run(*lean_command(node))
    run(*replay_command(node))
    audit(nodes+groups+[node],out/"partial-assembly-audit")
    print(f"PASS partial assembly [{node['lo']}, {node['hi']}), 37 standard-only declarations")


def replay(shard, folder, out):
    plan = load()
    nodes = targets(plan, shard)
    out.mkdir(parents=True, exist_ok=False)
    run("lake","env","leanchecker","-v",MODULE+".Block51Data")
    receipt = import_shard(folder,shard,nodes,True)
    audited_phase("cross-runner-replay",[(n["module"],replay_command(n)) for n in nodes],out)
    if import_shard(folder,shard,nodes,False) != receipt:
        raise ValueError("manifest changed during replay")
    partial_assembly(plan,shard,nodes,out)
    if import_shard(folder,shard,nodes,False) != receipt:
        raise ValueError("chunk changed during assembly")
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(f"PASS cross-runner replay and partial assembly shard {shard}")


def main():
    p = argparse.ArgumentParser()
    sub = p.add_subparsers(dest="cmd",required=True)
    sub.add_parser("prepare")
    b = sub.add_parser("build")
    b.add_argument("shard",type=int,choices=range(128))
    b.add_argument("out",type=Path)
    r = sub.add_parser("replay")
    r.add_argument("shard",type=int,choices=range(128))
    r.add_argument("folder",type=Path)
    r.add_argument("out",type=Path)
    a=p.parse_args()
    if a.cmd=="prepare": prepare()
    elif a.cmd=="build": build(a.shard,a.out)
    else: replay(a.shard,a.folder,a.out)


if __name__=="__main__":
    main()
