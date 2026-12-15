#!/usr/bin/env python3
"""Linux/GitHub runner pilot: fixed four chunks, bounded concurrent workers.

Benchmark only. A resource-limited result is evidence about feasibility,
NOT a successful certificate check. Actual command/audit failures fail CI.
"""
import argparse
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import time

PREFIX = "PrimeComplete/A118478Certificate"
NS = "PrimeComplete.A118478Certificate.ThresholdTree."
INDICES = (0, 2048, 4096, 8188)
MIB = 1024 * 1024


def read_number(path):
    try:
        return int(path.read_text().strip())
    except (OSError, ValueError):
        return None


def memory_groups():
    # Discover the actual cgroup v2 membership, including finite ancestor
    # limits. Do not assume /sys/fs/cgroup is the job's own cgroup.
    root = Path("/sys/fs/cgroup")
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        if line.startswith("0::"):
            relative = line.split(":", 2)[2].lstrip("/")
            group = root / relative
            if not (group / "memory.current").exists():
                group = root
            if not (group / "memory.current").exists():
                return []
            return [p for p in (group, *group.parents)
                    if p == root or root in p.parents
                    if (p / "memory.current").exists()]
    return []


GROUPS = memory_groups()


def meminfo():
    values = {}
    for line in Path("/proc/meminfo").read_text().splitlines():
        k, _, v = line.partition(":")
        if k in ("MemTotal", "MemAvailable"):
            values[k] = int(v.split()[0]) * 1024
    return values


def events(group):
    try:
        return {k: int(v) for k, v in
                (line.split() for line in (group / "memory.events").read_text().splitlines())}
    except OSError:
        return {}


def group_snapshot():
    return [{"path": str(g), "current_bytes": read_number(g / "memory.current"),
             "limit_bytes": read_number(g / "memory.max"),
             "historical_peak_bytes": read_number(g / "memory.peak"),
             "events": events(g)} for g in GROUPS]


def process_memory(groups):
    # Each command runs in a new session. Count every process in the
    # active worker process groups, including Lake/Lean child processes.
    result = {g: {"pss_kib": 0, "private_kib": 0, "rss_kib": 0,
                  "processes": 0, "unreadable": 0} for g in groups}
    for p in Path("/proc").iterdir():
        if not p.name.isdigit():
            continue
        try:
            stat = (p / "stat").read_text()
            fields = stat[stat.rfind(")") + 2:].split()
            group = int(fields[2])
        except (OSError, ValueError, IndexError):
            continue
        if group not in result:
            continue
        record = result[group]
        try:
            values = {}
            for line in (p / "smaps_rollup").read_text().splitlines():
                if ":" in line:
                    key, _, value = line.partition(":")
                    if key in ("Pss", "Rss", "Private_Clean", "Private_Dirty", "Private_Hugetlb"):
                        values[key] = int(value.split()[0])
            if "Pss" not in values:
                record["unreadable"] += 1
                continue
            record["pss_kib"] += values["Pss"]
            record["rss_kib"] += values.get("Rss", 0)
            record["private_kib"] += sum(values.get(k, 0) for k in
                                           ("Private_Clean", "Private_Dirty", "Private_Hugetlb"))
            record["processes"] += 1
        except (OSError, ValueError, IndexError):
            record["unreadable"] += 1
    return result


def pressure(snapshot, host):
    # Conservative guard. No claim of a hard OOM guarantee: a process
    # can allocate memory faster than the sampling interval.
    for g in snapshot:
        limit, current = g["limit_bytes"], g["current_bytes"]
        if limit and current is not None and current >= 0.92 * limit:
            return "cgroup guard: " + g["path"]
    if host.get("MemAvailable", 0) < 768 * MIB:
        return "host available memory below 768 MiB"
    return None


def stop(active):
    for p, _, _ in active.values():
        try:
            os.killpg(p.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
    for p, log, _ in active.values():
        try:
            p.wait(timeout=5)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            p.wait()
        log.close()


def phase(name, commands, workers, out):
    pending = list(commands)
    active = {}
    codes = {}
    reason = None
    before = group_snapshot()
    host_before = meminfo()
    started = time.monotonic()
    peaks = {g["path"]: g["current_bytes"] or 0 for g in before}
    max_pss = max_private = max_rss = full_pss = full_private = 0
    samples = full_samples = unreadable = 0
    with (out / (name + "-samples.jsonl")).open("w", buffering=1) as trace:
        try:
            while pending or active:
                for key, (p, log, begin) in list(active.items()):
                    code = p.poll()
                    if code is not None:
                        codes[key] = {"returncode": code,
                                      "seconds": time.monotonic() - begin}
                        log.close()
                        del active[key]
                        if code:
                            reason = "command failed: " + key
                            break
                if reason:
                    break
                snap = group_snapshot()
                host = meminfo()
                reason = pressure(snap, host)
                if reason:
                    break
                while pending and len(active) < workers:
                    key, argv = pending.pop(0)
                    log = (out / (name + "-" + key + ".log")).open("w")
                    try:
                        p = subprocess.Popen(argv, stdout=log, stderr=subprocess.STDOUT,
                                             start_new_session=True)
                    except BaseException:
                        log.close()
                        raise
                    active[key] = (p, log, time.monotonic())
                if not active:
                    break
                memory = process_memory({p.pid for p, _, _ in active.values()})
                pss = sum(v["pss_kib"] for v in memory.values())
                private = sum(v["private_kib"] for v in memory.values())
                rss = sum(v["rss_kib"] for v in memory.values())
                unreadable += sum(v["unreadable"] for v in memory.values())
                samples += 1
                max_pss, max_private, max_rss = max(max_pss, pss), max(max_private, private), max(max_rss, rss)
                if len(active) == workers and all(v["processes"] for v in memory.values()):
                    full_samples += 1
                    full_pss, full_private = max(full_pss, pss), max(full_private, private)
                snap = group_snapshot()
                host = meminfo()
                for g in snap:
                    peaks[g["path"]] = max(peaks[g["path"]], g["current_bytes"] or 0)
                trace.write(json.dumps({"seconds": time.monotonic()-started,
                    "active": list(active), "worker_memory": memory,
                    "aggregate_pss_kib": pss, "aggregate_private_kib": private,
                    "aggregate_rss_kib": rss, "cgroups": snap, "host": host}) + "\n")
                reason = pressure(snap, host)
                if reason:
                    break
                time.sleep(0.5)
        finally:
            stop(active)
    after = group_snapshot()
    oom = any(g["events"].get("oom_kill", 0) >
              next(b for b in before if b["path"] == g["path"])["events"].get("oom_kill", 0)
              for g in after)
    status = ("resource_limited" if reason and ("guard:" in reason or reason.startswith("host available")) else
              "failed" if reason or oom or len(codes) != len(commands) else "passed")
    report = {"phase": name, "status": status, "reason": reason,
              "seconds": time.monotonic()-started, "workers": workers,
              "completed": codes, "samples": samples, "full_concurrency_samples": full_samples,
              "unreadable_process_samples": unreadable,
              "peak_worker_pss_kib": max_pss, "peak_worker_private_kib": max_private,
              "peak_worker_rss_kib": max_rss,
              "peak_full_concurrency_pss_kib": full_pss,
              "peak_full_concurrency_private_kib": full_private,
              "sampled_cgroup_peak_bytes": peaks,
              "cgroups_before": before, "cgroups_after": after,
              "host_before": host_before, "host_after": meminfo(),
              "oom_kill_observed": oom}
    (out / (name + ".json")).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)
    return status


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--width", type=int, choices=(2, 4), required=True)
    parser.add_argument("--workers", type=int, choices=(1, 2, 4), required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if not GROUPS:
        raise SystemExit("No readable cgroup v2 memory counters; cannot compare container peaks")
    lib = Path(".lake/build/lib/lean") / PREFIX
    modules, builds, replays = [], [], []
    for lo in INDICES:
        idx = f"{lo:04}"
        original = Path(PREFIX) / f"Block51Pilot{idx}.lean"
        name = f"Block51ConcurrentW{args.width}_{idx}"
        theorem = f"block51_concurrentW{args.width}_{idx}"
        source = original.read_text()
        for old, new in [(f"block51_pilot{idx}", theorem),
                         (f"block51Post {lo} {lo+4} := by", f"block51Post {lo} {lo+args.width} := by"),
                         ("(len := 4)", f"(len := {args.width})")]:
            if source.count(old) != 1:
                raise ValueError("unexpected baseline: " + old)
            source = source.replace(old, new)
        target = Path(PREFIX) / (name + ".lean")
        olean = lib / (name + ".olean")
        if target.exists() or olean.exists():
            raise ValueError("benchmark must start with fresh modules")
        target.write_text(source)
        (out / target.name).write_text(source)
        module = PREFIX.replace("/", ".") + "." + name
        modules.append((module, theorem))
        # Direct Lean invocation avoids multiple Lake builds writing a
        # common build trace. All shared imports were built in setup.
        builds.append((idx, ["lake", "env", "lean", "-o", str(olean), str(target)]))
        replays.append((idx, ["lake", "env", "leanchecker", "-v", module]))
    status = phase("build", builds, args.workers, out)
    if status != "passed":
        return 0 if status == "resource_limited" else 1
    status = phase("replay", replays, args.workers, out)
    if status != "passed":
        return 0 if status == "resource_limited" else 1
    audit = out / "Audit.lean"
    audit.write_text("".join(f"import {m}\n" for m, _ in modules) +
                     "".join(f"#print axioms {NS}{t}\n" for _, t in modules))
    policy = {"standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
              "packages": {"root": {NS+t: [] for _, t in modules}}}
    (out / "policy.json").write_text(json.dumps(policy))
    with (out / "axioms.log").open("w") as log:
        subprocess.run(["lake", "env", "lean", str(audit)], stdout=log,
                       stderr=subprocess.STDOUT, check=True)
    subprocess.run(["python3", "scripts/check_axioms.py", "root", str(out/"axioms.log"),
                    "--policy", str(out/"policy.json"), "--report", str(out/"axioms.json")], check=True)
    print("PASS complete benchmark build, replay and strict audit")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
