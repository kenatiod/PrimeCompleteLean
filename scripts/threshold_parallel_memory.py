#!/usr/bin/env python3
"""Isolated Lean processes; stop safely under memory pressure.

Linux only. PSS is summed over descendants of this process; /proc/meminfo
is host-wide, not a claim of exact attributable physical memory.
"""
import argparse
import json
import os
from pathlib import Path
import signal
import subprocess
import time


def read_kib(path, key):
    for line in Path(path).read_text().splitlines():
        if line.startswith(key + ":"):
            return int(line.split()[1])
    raise ValueError(f"missing {key} in {path}")


def descendants(root):
    # stat's PPid is the process parent, regardless of which thread spawned it.
    parents = {}
    for entry in Path("/proc").iterdir():
        if not entry.name.isdigit():
            continue
        try:
            stat = (entry / "stat").read_text()
            fields = stat[stat.rfind(")") + 2:].split()
            parents.setdefault(int(fields[1]), []).append(int(entry.name))
        except (OSError, ValueError, IndexError):
            continue
    result = set()
    pending = [root]
    while pending:
        for child in parents.get(pending.pop(), []):
            if child not in result:
                result.add(child)
                pending.append(child)
    return result


def aggregate():
    totals = dict(rss_kib=0, pss_kib=0, uss_kib=0, processes=0,
                  lean_processes=0, detail=[])
    for pid in descendants(os.getpid()):
        try:
            rows = Path(f"/proc/{pid}/smaps_rollup").read_text().splitlines()
        except (FileNotFoundError, ProcessLookupError, PermissionError, OSError):
            continue
        vals = {r.split(":")[0]: int(r.split()[1]) for r in rows
                if r.startswith(("Rss:", "Pss:", "Private_Clean:", "Private_Dirty:"))}
        totals["rss_kib"] += vals.get("Rss", 0)
        totals["pss_kib"] += vals.get("Pss", 0)
        totals["uss_kib"] += vals.get("Private_Clean", 0) + vals.get("Private_Dirty", 0)
        totals["processes"] += 1
        try:
            exe = Path(os.readlink(f"/proc/{pid}/exe")).name
            cmd = Path(f"/proc/{pid}/cmdline").read_bytes().replace(b"\0", b" ").decode(errors="replace")
        except OSError:
            exe, cmd = "unknown", ""
        if exe == "lean":
            totals["lean_processes"] += 1
        totals["detail"].append(dict(pid=pid, exe=exe, cmd=cmd,
                                     rss_kib=vals.get("Rss", 0),
                                     pss_kib=vals.get("Pss", 0)))
    totals["available_kib"] = read_kib("/proc/meminfo", "MemAvailable")
    totals["swap_free_kib"] = read_kib("/proc/meminfo", "SwapFree")
    return totals


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, choices=[1, 2, 4, 8], required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--reserve-mib", type=int, default=1536)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    jobs, logs, samples = [], [], []
    status = "completed"
    started = time.monotonic()
    baseline = aggregate()
    # Observe cgroup memory as well where the v2 controller is available.
    cg = Path("/sys/fs/cgroup/memory.current")
    try:
        rel = next(x.split(":", 2)[2] for x in Path("/proc/self/cgroup").read_text().splitlines()
                   if x.startswith("0::"))
        cg = Path("/sys/fs/cgroup") / rel.lstrip("/") / "memory.current"
    except (StopIteration, OSError):
        pass
    try:
        for j in range(args.workers):
            log = (args.out / f"chunk{j:02}.log").open("w")
            logs.append(log)
            jobs.append(subprocess.Popen(
                ["/usr/bin/time", "-v", "-o", str(args.out / f"chunk{j:02}.time"),
                 "lake", "env", "lean", f"benchmarks/Block35Memory{j:02}.lean"],
                stdout=log, stderr=subprocess.STDOUT, start_new_session=True))
        while any(job.poll() is None for job in jobs):
            sample = aggregate()
            sample["elapsed_s"] = time.monotonic() - started
            if cg.exists():
                sample["cgroup_bytes"] = int(cg.read_text())
            samples.append(sample)
            if sample["available_kib"] < args.reserve_mib * 1024:
                status = "memory_guard"
                break
            if any(job.poll() not in (None, 0) for job in jobs):
                status = "child_failed"
                break
            time.sleep(0.5)
    finally:
        for job in jobs:
            if job.poll() is None:
                os.killpg(job.pid, signal.SIGTERM)
        for job in jobs:
            try:
                job.wait(timeout=10)
            except subprocess.TimeoutExpired:
                os.killpg(job.pid, signal.SIGKILL)
                job.wait()
        for log in logs:
            log.close()
    codes = [job.returncode for job in jobs]
    if status == "completed" and any(codes):
        status = "child_failed"
    report = dict(workers=args.workers, status=status, returncodes=codes,
                  elapsed_s=time.monotonic()-started, baseline=baseline,
                  samples=samples)
    for key in ["rss_kib", "pss_kib", "uss_kib", "cgroup_bytes"]:
        report["peak_"+key] = max((s.get(key, 0) for s in samples), default=0)
    report["min_available_kib"] = min((s["available_kib"] for s in samples),
                                      default=baseline["available_kib"])
    report["max_observed_lean_processes"] = max((s["lean_processes"] for s in samples), default=0)
    report["individual_peak_rss_kib"] = []
    for j in range(args.workers):
        path = args.out / f"chunk{j:02}.time"
        if path.exists():
            for row in path.read_text().splitlines():
                if "Maximum resident set size (kbytes):" in row:
                    report["individual_peak_rss_kib"].append(int(row.split(":")[-1]))
    report["process_sampling_validated"] = (
        status == "completed" and
        report["max_observed_lean_processes"] == args.workers and
        len(report["individual_peak_rss_kib"]) == args.workers and
        report["peak_rss_kib"] >= 0.9 * max(report["individual_peak_rss_kib"], default=0))
    (args.out / "memory.json").write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k,v in report.items() if k != "samples"}, indent=2))
    if status == "memory_guard":
        # Explicitly incomplete measurement, not a certified proof.
        return 0
    if status != "completed":
        return 1
    for j in range(args.workers):
        subprocess.run(["python3", "scripts/check_axioms.py", "root",
                        str(args.out / f"chunk{j:02}.log"),
                        "--policy", f"benchmarks/block35_memory{j:02}_policy.json",
                        "--report", str(args.out / f"chunk{j:02}.json")], check=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
