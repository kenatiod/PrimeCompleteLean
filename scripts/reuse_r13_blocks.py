#!/usr/bin/env python3
"""Assemble from exact, previously independently replayed CI artifacts.

No leaf regeneration. Historical commit pins are adapted ONLY after checking
the complete local proof dependency closure, toolchain, audit inputs and
successful producer workflow identity. All original artifact hash, coverage,
shared-data, receipt and independent assembly replay checks remain in force.
Do not use arbitrary or untrusted .olean files.
"""
import argparse
import importlib
import json
from pathlib import Path
import subprocess

from check_certificate_layers import closure

ROOT = Path("PrimeComplete/A118478Certificate")
LIB = Path(".lake/build/lib/lean")
PINS = json.loads(Path("scripts/r13_closure_runs.json").read_text())


def run(*args):
    subprocess.run(args, check=True)


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def preflight(p):
    b = p["block"]
    require(output("git", "rev-parse", p["merged"]+"^{tree}") == p["tree"],
            "historical merged tree mismatch")
    # The synthetic checkout tree is also checked by GitHub's commit API.
    old = json.loads(output("gh", "api", f"repos/kenatiod/PrimeCompleteLean/git/commits/{p['checkout']}"))
    require(old["tree"]["sha"] == p["tree"], "historical checkout tree mismatch")
    r = json.loads(output("gh", "api", f"repos/kenatiod/PrimeCompleteLean/actions/runs/{p['id']}"))
    require(r["head_sha"] == p["head"] and r["name"] == p["name"]
            and r["conclusion"] == "success" and r["status"] == "completed"
            and r["path"].split("@")[0] == ".github/workflows/"+p["workflow"],
            "unexpected or unsuccessful historical run")
    paths = closure(ROOT/f"Block{b}Assembly.lean")
    paths.update([Path("lean-toolchain"), Path("lakefile.lean"), Path("lake-manifest.json"),
                  Path(f"scripts/{p['script']}.py"), Path("scripts/check_axioms.py"),
                  Path("scripts/check_production_headlines.py"),
                  Path(f"benchmarks/Block{b}Audit.lean"),
                  Path(f"benchmarks/block{b}_axiom_policy.json")])
    if b == 51:
        paths.update(Path("scripts")/f for f in [
            "threshold_shard51_rehearsal.py", "generate_block51_production.py",
            "benchmark_block51_concurrent.py"])
    run("git", "diff", "--exit-code", p["merged"], "HEAD", "--", *map(str,sorted(paths)))
    old_registry = json.loads(output("git", "show", p["merged"]+":scripts/production_headlines.json"))
    registry = json.loads(Path("scripts/production_headlines.json").read_text())
    require(old_registry[f"block{b}"] == registry[f"block{b}"], "block registry changed")
    workflow = ".github/workflows/"+p["workflow"]
    old_workflow = output("git", "show", p["merged"]+":"+workflow)
    require(old_workflow.split("\njobs:\n",1)[1].strip() ==
            Path(workflow).read_text().split("\njobs:\n",1)[1].strip(),
            "distributed job implementation changed")
    print(f"PASS block {b} historical run and {len(paths)} unchanged dependencies", flush=True)


def assemble(p, downloads):
    b = p["block"]
    preflight(p)
    m = importlib.import_module(p["script"])
    # Adapt only the commit field: all original checks of the toolchain,
    # manifest, compiled shared data (and block51 plan) still execute.
    original = m.pin
    def historical_pin():
        return dict(original(), commit=p["checkout"])
    m.pin = historical_pin
    if b == 51:
        import threshold_shard51_rehearsal as rehearsal
        rehearsal.pin = historical_pin
        m.prepare()
    root, receipts = downloads/f"block{b}"/"shards", downloads/f"block{b}"/"receipts"
    for folder, prefix in [(root, f"block{b}-shard"), (receipts, f"block{b}-replay")]:
        actual = {x.name for x in folder.iterdir()}
        expected = {f"{prefix}-{i}" for i in range(p["count"])}
        require(actual == expected,
                f"{folder}: missing={expected-actual}, extra={actual-expected}")
    m.assemble(root, receipts)
    print(f"PASS assembled previously replayed block {b}", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["preflight", "assemble"])
    parser.add_argument("--downloads", type=Path, default=Path("r13-downloads"))
    args = parser.parse_args()
    for p in PINS:
        if args.mode == "preflight":
            preflight(p)
        else:
            assemble(p, args.downloads)


if __name__ == "__main__":
    main()
