#!/usr/bin/env python3
"""Resume a local *source-mode* R13 run without weakening kernel checks.

The legacy import is deliberately limited to the reported Order09 failure.
A new per-step journal records successful commands and hashes. Future
interruptions can resume from the same new report. The original report
is read-only; all new evidence is written to the new report.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import uuid

from verify_r13 import ROOT, PIN, PELL, SIEVE, PROOF_PATHS, Verify, check, output

FAILED = "PrimeComplete.Certificates.Generated.Through13.Order09-replay"
LEGACY_NOTICE = ("Legacy successful prefix inferred from the original serial "
                 "driver's failure boundary and the supplied local report; "
                 "legacy exit codes and pre-interruption olean hashes were not "
                 "recorded. Current olean hashes are baselined on adoption, "
                 "not retroactively certified.")


def digest(p):
    with Path(p).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def atomic_json(path, value):
    tmp = path.with_name(path.name + "." + uuid.uuid4().hex + ".tmp")
    with tmp.open("x", encoding="utf-8") as f:
        json.dump(value, f, indent=2)
        f.write("\n")
        f.flush()
        os.fsync(f.fileno())
    os.replace(tmp, path)


def artifacts(label):
    """All existing olean parts of an ordinary module build/replay."""
    if not label.startswith("PrimeComplete.") or not label.endswith(("-build", "-replay")):
        return {}
    name = label.rsplit("-", 1)[0]
    base = ROOT / ".lake/build/lib/lean" / Path(*name.split("."))
    paths = [Path(str(base) + ext) for ext in (".olean", ".olean.server", ".olean.private")]
    if not paths[0].is_file():
        raise ValueError(f"missing compiled module {paths[0]}; cannot reuse verification")
    return {str(p.relative_to(ROOT)): digest(p) for p in paths if p.is_file()}


def validate_artifacts(label, expected):
    if artifacts(label) != expected:
        raise ValueError(f"compiled artifact changed after checkpoint: {label}")


def archive_unfinished(path):
    """Never overwrite a failed/interrupted log or partially written output."""
    if path.exists():
        dest = path.with_name(path.name + ".incomplete-" + uuid.uuid4().hex[:12])
        path.rename(dest)


class ResumeVerify(Verify):
    def __init__(self, report, legacy, workers, resume):
        super().__init__(report)
        self.legacy = legacy
        self.workers = workers
        self.index = 0
        self.past_failure = False
        self.legacy_used = set()
        self.legacy_logs = {p.name for p in legacy.glob("*.log")}
        self.record_dir = report / "checkpoints"
        if resume:
            records = sorted(self.record_dir.glob("*.json"))
            if [p.name for p in records] != [f"{i:06d}.json" for i in range(len(records))]:
                raise ValueError("checkpoint sequence contains a gap")
            self.records = [json.loads(p.read_text()) for p in records]
        else:
            self.record_dir.mkdir()
            self.records = []
        self.initial_records = len(self.records)

    def side_files(self, label, args):
        # Reused generated source manifest and strict axiom audit reports
        # must also still match their checkpoint.
        paths = []
        if label == "generated-source-manifest-write":
            paths.append(self.report / "generated-sources.sha256")
        if "--report" in args:
            p = Path(args[args.index("--report") + 1]).resolve()
            if p.is_relative_to(self.report):
                paths.append(p)
        return {str(p.relative_to(self.report)): digest(p) for p in paths}

    def advance(self, record):
        atomic_json(self.record_dir / f"{self.index:06d}.json", record)
        self.records.append(record)
        self.index += 1

    def check_boundary(self):
        # The original driver used check=True and exclusive log creation.
        # A real failure at this operation must leave precisely this prefix.
        if self.legacy_logs != self.legacy_used | {FAILED + ".log"}:
            extra = self.legacy_logs - self.legacy_used - {FAILED + ".log"}
            missing = self.legacy_used - self.legacy_logs
            raise ValueError(f"legacy report does not terminate at Order09 replay: "
                             f"extra={sorted(extra)}, missing={sorted(missing)}")
        self.past_failure = True

    def run(self, label, *args):
        args = [str(a) for a in args]
        log = self.report / f"{label}.log"
        if label == FAILED:
            self.check_boundary()
        if self.index < self.initial_records:
            rec = self.records[self.index]
            if rec["label"] != label or rec["command"] != args:
                raise ValueError(f"checkpoint sequence or command changed at {label}")
            if rec["origin"] == "legacy-prefix":
                if self.past_failure:
                    raise ValueError("legacy checkpoint after the failed operation")
                old = self.legacy / log.name
                if digest(old) != rec["log_sha256"]:
                    raise ValueError(f"legacy log changed: {old}")
                self.legacy_used.add(log.name)
            elif rec["origin"] != "executed" or rec.get("exit_status") != 0:
                raise ValueError(f"invalid completed checkpoint at {label}")
            if digest(log) != rec["log_sha256"]:
                raise ValueError(f"checkpoint log changed: {log}")
            validate_artifacts(label, rec["artifacts"])
            if self.side_files(label, args) != rec["outputs"]:
                raise ValueError(f"checkpoint output changed: {label}")
            self.index += 1
            return

        if not self.past_failure:
            old = self.legacy / log.name
            if not old.is_file():
                raise ValueError(f"missing prior log {old}")
            archive_unfinished(log)
            shutil.copy2(old, log)
            self.legacy_used.add(log.name)
            self.advance(dict(label=label, command=args, origin="legacy-prefix",
                              log_sha256=digest(log), artifacts=artifacts(label),
                              outputs=self.side_files(label, args)))
            return

        archive_unfinished(log)
        # The only source-plan subprocess with an output directory. Preserve
        # partial generator output from an interrupted attempt.
        if label == "block51-source-plan":
            archive_unfinished(self.report / "block51-regenerated")
        if "--report" in args:
            path = Path(args[args.index("--report") + 1]).resolve()
            if path.is_relative_to(self.report):
                archive_unfinished(path)
        env = os.environ.copy()
        # lake env passes this setting to the actual checker. It changes only
        # task scheduling, not the declarations or kernel.
        if "leanchecker" in args:
            env["LEAN_NUM_THREADS"] = str(self.workers)
        print(f"Checking {label} ...", flush=True)
        with log.open("xb") as f:
            subprocess.run(args, stdout=f, stderr=subprocess.STDOUT, env=env, check=True)
        self.advance(dict(label=label, command=args, origin="executed", exit_status=0,
                          log_sha256=digest(log), artifacts=artifacts(label),
                          outputs=self.side_files(label, args),
                          replay_workers=self.workers if "leanchecker" in args else None))

    def validate_final(self):
        if self.index != len(self.records) or not self.past_failure:
            raise ValueError("incomplete checkpoint plan")
        for rec in self.records:
            if digest(self.report / (rec["label"] + ".log")) != rec["log_sha256"]:
                raise ValueError(f"log changed: {rec['label']}")
            validate_artifacts(rec["label"], rec["artifacts"])
            if self.side_files(rec["label"], rec["command"]) != rec["outputs"]:
                raise ValueError(f"output changed: {rec['label']}")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lc-solver", type=Path, required=True)
    ap.add_argument("--legacy-report", type=Path, required=True)
    ap.add_argument("--report", type=Path, required=True)
    ap.add_argument("--replay-workers", type=int, default=1)
    ap.add_argument("--resume", action="store_true",
                    help="continue the checkpointed report created by this launcher")
    a = ap.parse_args()
    if Path.cwd() != ROOT:
        ap.error("run from the PrimeCompleteLean repository root")
    if a.replay_workers < 1:
        ap.error("replay workers must be positive")
    os.environ["PYTHONUTF8"] = "1"
    a.lc_solver, a.legacy_report, a.report = (
        p.resolve() for p in (a.lc_solver, a.legacy_report, a.report))
    if a.report == a.legacy_report or a.report.is_relative_to(a.legacy_report):
        ap.error("use a separate new report directory")
    if a.legacy_report.is_relative_to(a.report):
        ap.error("report must not contain the legacy report")
    check("git", "diff", "--exit-code", PIN["verified_head"], "HEAD", "--", *PROOF_PATHS)
    check("git", "diff", "--exit-code", "HEAD", "--", *PROOF_PATHS)
    if output("git", "-C", a.lc_solver, "rev-parse", "HEAD") != PIN["certificate_archive"]:
        raise ValueError("incorrect LC_Solver commit")
    if output("git", "-C", a.lc_solver, "status", "--porcelain", "--untracked-files=all",
              "--", "Certificates_v7"):
        raise ValueError("dirty LC_Solver certificate archive")
    if output("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD") != PIN["mathlib_commit"]:
        raise ValueError("incorrect Mathlib commit")
    check("git", "-C", ".lake/packages/mathlib", "diff", "--exit-code", "HEAD")
    summary_identity = {"mode": "source",
                        "repository_commit": output("git", "rev-parse", "HEAD"),
                        "lc_solver_commit": PIN["certificate_archive"],
                        "verified_proof_commit": PIN["verified_head"]}
    legacy_summary = json.loads((a.legacy_report / "summary.json").read_text())
    if legacy_summary.get("status") != "failed" or any(
            legacy_summary.get(k) != v for k, v in summary_identity.items()):
        raise ValueError("legacy report does not match this interrupted source verification")
    failure = a.legacy_report / (FAILED + ".log")
    if "leanchecker found a problem in PrimeComplete.Certificates.Generated.Through13.Order09." not in failure.read_text():
        raise ValueError("expected Order09 child-replay failure is not in the legacy log")
    # Confirm the exact same Lean and Lake as were used for the legacy prefix.
    for name, command in (("toolchain", ["lake", "--version"]),
                          ("lean-version", ["lake", "env", "lean", "--version"])):
        current = subprocess.check_output(command, stderr=subprocess.STDOUT).strip()
        if current != (a.legacy_report / (name + ".log")).read_bytes().strip():
            raise ValueError(f"{name} no longer matches the original run")
    check(sys.executable, "scripts/source_manifest.py", "check",
          a.legacy_report / "generated-sources.sha256", PELL, SIEVE)
    metadata = dict(summary_identity, schema=1, source_root=str(ROOT),
                    lc_solver_path=str(a.lc_solver), legacy_report=str(a.legacy_report),
                    legacy_summary_sha256=digest(a.legacy_report / "summary.json"),
                    legacy_failure_sha256=digest(failure),
                    legacy_source_manifest_sha256=digest(a.legacy_report / "generated-sources.sha256"),
                    legacy_notice=LEGACY_NOTICE)
    if a.resume:
        if json.loads((a.report / "resume-metadata.json").read_text()) != metadata:
            raise ValueError("resume metadata no longer matches the original local run")
    else:
        if (ROOT / ".lake/build/lib/lean/PrimeComplete/A118478Certificate/Block51Chunk0000.olean").exists():
            raise ValueError("unexpected already-assembled Block51 in initial legacy adoption")
        a.report.mkdir(parents=True, exist_ok=False)
        atomic_json(a.report / "resume-metadata.json", metadata)
        for name in ("generated-sources.sha256", "sieve-axioms.json"):
            shutil.copy2(a.legacy_report / name, a.report / name)
        shutil.copy2(a.legacy_report / "summary.json", a.report / "legacy-summary.json")
        shutil.copy2(failure, a.report / "legacy-failed-Order09-replay.log")
    if digest(a.report / "generated-sources.sha256") != metadata["legacy_source_manifest_sha256"]:
        raise ValueError("resumed generated source manifest changed")
    v = ResumeVerify(a.report, a.legacy_report, a.replay_workers, a.resume)
    summary = dict(summary_identity, status="failed", resumed=True,
                   legacy_notice=LEGACY_NOTICE, replay_workers=a.replay_workers)
    try:
        v.run("toolchain", "lake", "--version")
        v.run("lean-version", "lake", "env", "lean", "--version")
        v.small_orders(a.lc_solver, None)
        v.source_blocks()
        v.finish(False)
        v.validate_final()
        summary["status"] = "passed"
        print("PASS: resumed source verification; final R13 headlines replayed and audited")
    finally:
        summary["completed_checkpoints"] = len(v.records)
        atomic_json(a.report / "summary.json", summary)


if __name__ == "__main__":
    main()
