#!/usr/bin/env python3
"""Reproduce the cutoff-41 R13 closure from source or archived CI shards.

Run from a fresh checkout of the release (or the verified proof revision
with this driver). This is a build/audit driver, not a proof generator.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
PIN = json.loads((HERE / "archive_manifest.json").read_text())
PC = "PrimeComplete"
CRT = Path(PC) / "A118478Certificate"
PELL = Path(PC) / "Certificates/Generated/Through13"
SIEVE = Path(PC) / "Track0/SieveGenerated"
PROOF_PATHS = ["PrimeComplete", "PrimeComplete.lean", "scripts", "benchmarks",
               "lean-toolchain", "lakefile.lean", "lake-manifest.json"]


def check(*args):
    subprocess.run([str(a) for a in args], check=True)


def output(*args):
    return subprocess.check_output([str(a) for a in args], text=True).strip()


class Verify:
    def __init__(self, report):
        self.report = report

    def run(self, label, *args):
        print(f"Checking {label} ...", flush=True)
        with (self.report / f"{label}.log").open("xb") as log:
            subprocess.run([str(a) for a in args], stdout=log,
                           stderr=subprocess.STDOUT, check=True)

    def script(self, label, name, *args):
        self.run(label, sys.executable, f"scripts/{name}.py", *args)

    def module(self, target, replay=True):
        self.run(target + "-build", "lake", "build", "+" + target)
        if replay:
            self.run(target + "-replay", "lake", "env", "leanchecker", "-v", target)

    def audit(self, label, path, policy, scope=None):
        self.run(label + "-axioms", "lake", "env", "lean", path)
        self.script(label + "-audit", "check_axioms", "root",
                    self.report / f"{label}-axioms.log", "--policy", policy,
                    "--report", self.report / f"{label}-axioms.json")
        if scope is not None:
            self.script(label + "-headline-policy", "check_production_headlines", scope,
                        self.report / f"{label}-axioms.json")

    def group(self, folder, pattern, expected=None):
        files = sorted(folder.glob(pattern))
        if not files or (expected is not None and len(files) != expected):
            raise ValueError(f"incorrect source coverage: {folder}/{pattern}: {len(files)}")
        for path in files:
            self.module(".".join(path.with_suffix("").parts))

    def small_orders(self, archive, reference):
        self.script("generate-pell", "import_pell_certificates", "--archive",
                    archive / "Certificates_v7", "--max-order", 13, "--kernel-only")
        self.script("generate-sieve", "generate_kernel_sieve")
        self.script("validate-generated", "validate_generated_sources", PELL, SIEVE)
        self.script("dependency-lint", "check_certificate_layers")
        self.script("generated-source-manifest-write", "source_manifest", "write",
                    self.report / "generated-sources.sha256", PELL, SIEVE)
        if reference:
            self.script("reference-source-manifest-check", "source_manifest", "check",
                        reference, PELL, SIEVE)
        self.group(SIEVE, "Chunk*.lean", 64)
        self.module("PrimeComplete.Track0.SieveGenerated.All")
        self.audit("sieve", SIEVE / "Audit.lean", SIEVE / "axiom_policy.json")
        for r in range(1, 14):
            self.group(PELL / f"Order{r:02}", "Chunk*.lean")
            self.module(f"PrimeComplete.Certificates.Generated.Through13.Order{r:02}")
        self.module("PrimeComplete.Certificates.Generated.Through13.All")
        self.audit("pell", PELL / "Audit.lean", PELL / "axiom_policy.json")
        self.module("PrimeComplete.OEIS.A141399Kernel")
        self.audit("classification", "PrimeComplete/OEIS/A141399KernelAudit.lean",
                   "scripts/a141399_kernel_policy.json", "classification")
        for name in ["ThresholdWitnessList"] + [f"R13Order{r}" for r in range(14, 18)]:
            self.module(f"PrimeComplete.A118478Certificate.{name}")
        self.module("PrimeComplete.Track1.R13Bridge")
        self.audit("r13-witness", "benchmarks/R13WitnessAudit.lean",
                   "benchmarks/r13_witness_policy.json")
        self.module("PrimeComplete.Track1.R13ClosureCore")

    def source_blocks(self):
        # Rebuild/replay one module at a time instead of asking Lake to launch
        # thousands of block-51 leaf builds concurrently.
        layers = {35: [("Chunk*", 32)],
                  39: [("Chunk*", 128), ("Group*", 16)],
                  45: [("Chunk*", 512), ("Group*", 64), ("Region*", 8)],
                  51: [("Chunk*", 4096), ("Layer0_*", 512),
                       ("Layer1_*", 64), ("Layer2_*", 8)]}
        # The CI shard benchmark imports Linux-specific /proc monitoring.
        # Use only the portable deterministic generator for source builds.
        regenerated = self.report / "block51-regenerated"
        self.script("block51-source-plan", "generate_block51_production",
                    "--width", 2, "--chunks-per-shard", 32, "--out", regenerated)
        plan = json.loads((regenerated / "block51-plan.json").read_text())
        if plan["audited_declarations"] != 4685 or len(plan["source_sha256"]) != 4683:
            raise ValueError("unexpected block51 generated-source coverage")
        tracked = set(output("git", "ls-files").splitlines())
        for rel, digest in plan["source_sha256"].items():
            if (rel not in tracked or
                    hashlib.sha256(Path(rel).read_bytes()).hexdigest() != digest or
                    (regenerated / rel).read_bytes() != Path(rel).read_bytes()):
                raise ValueError(f"block51 source differs from generator: {rel}")
        for b, groups in layers.items():
            self.module(f"PrimeComplete.A118478Certificate.Block{b}Data")
            for pattern, count in groups:
                self.group(CRT, f"Block{b}{pattern}.lean", count)
            self.module(f"PrimeComplete.A118478Certificate.Block{b}Assembly")
            self.audit(f"block{b}", f"benchmarks/Block{b}Audit.lean",
                       f"benchmarks/block{b}_axiom_policy.json", f"block{b}")

    def archived_blocks(self, downloads):
        self.script("historical-preflight", "reuse_r13_blocks", "preflight")
        for b in (35, 39, 45, 51):
            self.module(f"PrimeComplete.A118478Certificate.Block{b}Data")
        self.script("historical-assembly", "reuse_r13_blocks", "assemble",
                    "--downloads", downloads)

    def finish(self, archived):
        module = "PrimeComplete.OEIS.R13Closure"
        if archived:
            # Imported shard oleans have no Lake traces. Do not let Lake
            # regenerate them instead of checking the exact archived inputs.
            self.run("r13-closure-build", "lake", "env", "lean", "-o",
                     ".lake/build/lib/lean/PrimeComplete/OEIS/R13Closure.olean",
                     "PrimeComplete/OEIS/R13Closure.lean")
            self.run("r13-closure-replay", "lake", "env", "leanchecker", "-v", module)
        else:
            self.module(module)
        self.audit("r13-closure", "PrimeComplete/OEIS/R13ClosureAudit.lean",
                   "scripts/r13_closure_policy.json", "r13_closure")
        self.script("generated-source-manifest-final-check", "source_manifest", "check",
                    self.report / "generated-sources.sha256", PELL, SIEVE)


def main():
    # Ensure child Python scripts decode the committed UTF-8 Lean files on Windows.
    os.environ["PYTHONUTF8"] = "1"
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lc-solver", type=Path, required=True, help="pinned LC_Solver clone")
    p.add_argument("--report", type=Path, required=True, help="new evidence directory")
    p.add_argument("--archive", type=Path, help="use the release's archived shards")
    p.add_argument("--reference-manifest", type=Path,
                   help="optional independently obtained generated-source manifest (source route)")
    a = p.parse_args()
    if Path.cwd() != ROOT:
        p.error("run from the PrimeCompleteLean repository root")
    a.lc_solver = a.lc_solver.resolve()
    a.report = a.report.resolve()
    check("git", "diff", "--exit-code", PIN["verified_head"], "HEAD", "--", *PROOF_PATHS)
    check("git", "diff", "--exit-code", "HEAD", "--", *PROOF_PATHS)
    if output("git", "-C", a.lc_solver, "rev-parse", "HEAD") != PIN["certificate_archive"]:
        raise ValueError("incorrect LC_Solver commit")
    if output("git", "-C", a.lc_solver, "status", "--porcelain", "--untracked-files=all",
              "--", "Certificates_v7"):
        raise ValueError("dirty LC_Solver certificate archive")
    if (Path(".lake/build/lib/lean") / CRT / "Block51Chunk0000.olean").exists():
        raise ValueError("use a fresh checkout, not a previously assembled shard directory")
    a.report.mkdir(parents=True, exist_ok=False)
    v = Verify(a.report)
    summary = {"status": "failed", "mode": "archived" if a.archive else "source",
               "repository_commit": output("git", "rev-parse", "HEAD"),
               "lc_solver_commit": PIN["certificate_archive"],
               "verified_proof_commit": PIN["verified_head"]}
    try:
        v.run("toolchain", "lake", "--version")
        v.run("lean-version", "lake", "env", "lean", "--version")
        if output("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD") != PIN["mathlib_commit"]:
            raise ValueError("incorrect Mathlib revision; run lake exe cache get with the pinned manifest")
        check("git", "-C", ".lake/packages/mathlib", "diff", "--exit-code", "HEAD")
        reference = a.reference_manifest
        if a.archive:
            if reference:
                raise ValueError("archived mode uses the pinned reference manifest automatically")
            downloads = a.report / "r13-downloads"
            v.run("archive-check-and-extract", sys.executable, HERE / "archive_evidence.py",
                  "extract", a.archive.resolve(), downloads)
            refs = list((downloads / "audits/49971859839").rglob("generated-sources.sha256"))
            if len(refs) != 1:
                raise ValueError("missing or ambiguous reference source manifest")
            reference = refs[0]
        v.small_orders(a.lc_solver, reference)
        if a.archive:
            v.archived_blocks(downloads)
        else:
            v.source_blocks()
        v.finish(bool(a.archive))
        summary["status"] = "passed"
        print("PASS: three conditional R13 headline theorems replayed and strictly audited")
    finally:
        (a.report / "summary.json").write_text(json.dumps(summary, indent=2) + "\n")


if __name__ == "__main__":
    main()
