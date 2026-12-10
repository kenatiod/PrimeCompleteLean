#!/usr/bin/env python3
"""Independent reproduction of the kernel-only A141399 finite classification and conditional closure."""
import argparse
import datetime
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import time
import traceback

PROOF = "72eb07eff9e2f1681b8c41eb2e3d33d8855f3686"
ARCHIVE = "0999c433fbb2649b2b499dc25279eb69cbe5a2f3"
TOOLCHAIN = "leanprover/lean4:v4.33.0-rc1"
MATHLIB = "6c5a9081e9b704f0d366214e1fd5e68e1538a4b2"
PROOF_URL = "https://github.com/kenatiod/PrimeCompleteLean.git"
ARCHIVE_URL = "https://github.com/kenatiod/LC_Solver.git"


def installation_help(missing, system=None):
    """Print commands for missing tools only; never run installers automatically."""
    system = system or platform.system()
    lines = ["Missing prerequisites: " + ", ".join(missing),
             "Install the missing command-line tools; VS Code is not required."]
    if "git" in missing:
        if system == "Windows":
            lines += ["Git (PowerShell or Command Prompt):",
                      "  winget install --id Git.Git -e --source winget",
                      "  If winget is unavailable: https://git-scm.com/download/win"]
        elif system == "Darwin":
            lines += ["Git (Terminal; choose one):",
                      "  xcode-select --install",
                      "  brew install git   # if Homebrew is already installed"]
        elif system == "Linux":
            lines += ["Git (choose the command for your distribution):",
                      "  sudo apt-get update && sudo apt-get install git curl  # Debian/Ubuntu",
                      "  sudo dnf install git curl  # Fedora/RHEL",
                      "  sudo pacman -S git curl  # Arch",
                      "  sudo zypper install git curl  # openSUSE"]
        else:
            lines += ["Git: https://git-scm.com/downloads"]
    if "elan" in missing:
        if system == "Windows":
            lines += ["Elan (PowerShell or Command Prompt):",
                      "  winget install --id Lean.Elan -e --source winget",
                      "  Alternatively, download the official installer, review it, and run:",
                      "  curl.exe -L https://elan.lean-lang.org/elan-init.ps1 -o elan-init.ps1",
                      "  powershell.exe -ExecutionPolicy Bypass -File elan-init.ps1"]
        elif system in ("Darwin", "Linux"):
            lines += ["Elan (Terminal; curl is required):",
                      "  curl -fsSL https://elan.lean-lang.org/elan-init.sh -o elan-init.sh",
                      "  sh elan-init.sh  # after reviewing the downloaded script",
                      "  On Linux install curl with your package manager if necessary."]
        else:
            lines += ["Elan: https://github.com/leanprover/elan#manual-installation"]
    if any(name in missing for name in ("lean", "lake")):
        lines += ["Lean/Lake launchers missing: check or repair your Elan installation.",
                  "  https://github.com/leanprover/elan#manual-installation"]
    lines += ["Close and reopen your terminal after installing.",
              "Confirm: git --version; elan --version (run separately on Windows).",
              "Then rerun the verification launcher.",
              "Manual CLI instructions: https://lean-lang.org/install/manual/"]
    return "\n".join(lines)


def find_executable(name):
    home = Path(os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
    suffix = ".exe" if os.name == "nt" else ""
    candidate = home / "bin" / (name + suffix)
    if name in ("elan", "lake", "lean") and candidate.is_file():
        return str(candidate)
    return shutil.which(name)


def executable(name):
    path = find_executable(name)
    if not path:
        raise RuntimeError(installation_help([name]))
    return path


def prerequisites():
    paths = {name: find_executable(name) for name in ("git", "elan")}
    missing = [name for name, path in paths.items() if not path]
    if missing:
        raise RuntimeError(installation_help(missing))
    return paths["git"], paths["elan"]

def run(args, cwd, log, quiet=False):
    args = [str(x) for x in args]
    print(f"\n[{log.stem}] {' '.join(args)}", flush=True)
    with log.open("wb") as f:
        with subprocess.Popen(args, cwd=cwd, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT) as p:
            for line in p.stdout:
                f.write(line)
                if not quiet:
                    print(line.decode("utf-8", errors="replace").rstrip("\r\n"), flush=True)
            code = p.wait()
    if code:
        raise RuntimeError(f"Exit {code} in {log.stem}; see {log}")
    return log.read_text(encoding="utf-8", errors="replace").strip() if quiet else None


def checkout(git, url, commit, dest, logs, name, sparse=None):
    dest.mkdir()
    run([git, "init"], dest, logs / f"{name}-init.log")
    run([git, "remote", "add", "origin", url], dest, logs / f"{name}-remote.log")
    if sparse:
        run([git, "sparse-checkout", "init", "--cone"], dest, logs / f"{name}-sparse-init.log")
        run([git, "sparse-checkout", "set", sparse], dest, logs / f"{name}-sparse-set.log")
    run([git, "fetch", "--depth=1", "origin", commit], dest, logs / f"{name}-fetch.log")
    run([git, "checkout", "--detach", "FETCH_HEAD"], dest, logs / f"{name}-checkout.log")
    actual = run([git, "rev-parse", "HEAD"], dest, logs / f"{name}-commit.txt", quiet=True)
    if actual != commit:
        raise RuntimeError(f"{name} checkout mismatch: {actual} != {commit}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work-dir", type=Path, default=Path.home() / "A141399",
                        help="parent for a fresh run directory (default: ~/A141399)")
    parser.add_argument("--no-cache", action="store_true",
                        help="skip Mathlib cache download; build dependencies from source")
    parser.add_argument("--install-help", action="store_true",
                        help="show standalone CLI installation commands and exit")
    args = parser.parse_args()
    if args.install_help:
        print(installation_help(["git", "elan"]))
        return 0
    if sys.version_info < (3, 9):
        parser.error("Python 3.9 or newer is required")
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(errors="replace")
    start = time.monotonic()
    base = args.work_dir.expanduser().resolve()
    base.mkdir(parents=True, exist_ok=True)
    root = Path(tempfile.mkdtemp(prefix="verify-", dir=base))
    logs = root / "report"
    logs.mkdir()
    summary = {
        "result": "RUNNING",
        "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "os": platform.platform(), "architecture": platform.machine(),
        "python": sys.version, "expected_proof_commit": PROOF,
        "expected_archive_commit": ARCHIVE, "expected_toolchain": TOOLCHAIN,
        "expected_mathlib_commit": MATHLIB,
        "theorems": ["PrimeComplete.OEIS.A141399_order_le_13_eq_catalogue",
                     "PrimeComplete.OEIS.A141399_kernel_closure_of_wall"],
        "trust": "standard axioms only; no native computation",
        "timings_seconds": {},
    }

    def save():
        summary["elapsed_seconds"] = round(time.monotonic() - start, 2)
        (logs / "summary.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    print(f"Working directory: {root}\nReports: {logs}", flush=True)
    save()
    try:
        git, elan = prerequisites()
        summary["git"] = run([git, "--version"], root, logs / "git-version.log", quiet=True)
        summary["elan"] = run([elan, "--version"], root, logs / "elan-version.log", quiet=True)
        proof, archive = root / "proof", root / "archive"
        checkout(git, PROOF_URL, PROOF, proof, logs, "proof")
        checkout(git, ARCHIVE_URL, ARCHIVE, archive, logs, "archive", "Certificates_v7")
        if (proof / "lean-toolchain").read_text().strip() != TOOLCHAIN:
            raise RuntimeError("Pinned Lean toolchain does not match")
        manifest = json.loads((proof / "lake-manifest.json").read_text())
        mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        if mathlib["rev"] != MATHLIB:
            raise RuntimeError("Pinned Mathlib revision does not match")
        run([elan, "toolchain", "install", TOOLCHAIN], proof, logs / "toolchain-install.log")
        lake = executable("lake")
        lean = executable("lean")
        summary["lean"] = run([lean, "--version"], proof, logs / "lean-version.log", quiet=True)
        summary["lake"] = run([lake, "--version"], proof, logs / "lake-version.log", quiet=True)
        # Lake resolves the committed manifest. Do not run lake update.
        if not args.no_cache:
            try:
                run([lake, "exe", "cache", "get"], proof, logs / "mathlib-cache.log")
                summary["mathlib_cache"] = "downloaded"
            except RuntimeError as exc:
                summary["mathlib_cache"] = f"failed; attempting source build: {exc}"
                print(summary["mathlib_cache"], flush=True)
        else:
            summary["mathlib_cache"] = "skipped"
        py = sys.executable
        gen = proof / "PrimeComplete/Certificates/Generated/Through13"
        sieve = proof / "PrimeComplete/Track0/SieveGenerated"
        def timed(args, label):
            t = time.monotonic()
            run(args, proof, logs / (label + ".log"))
            summary["timings_seconds"][label] = round(time.monotonic() - t, 2)
            save()

        def strict_audit(label, source, policy, count):
            data = json.loads(policy.read_text())
            expected = data["packages"]["root"]
            if len(expected) != count or any(v != [] for v in expected.values()):
                raise RuntimeError(f"{label}: unexpected audit policy")
            shutil.copyfile(policy, logs / (label + "-policy.json"))
            raw = logs / (label + "-axioms.log")
            report = logs / (label + "-axioms.json")
            run([lake, "env", "lean", source], proof, raw, quiet=True)
            run([py, "scripts/check_axioms.py", "root", raw,
                 "--policy", policy, "--report", report],
                proof, logs / (label + "-audit-check.log"))
            checked = json.loads(report.read_text())
            if checked["errors"] or len(checked["theorems"]) != count:
                raise RuntimeError(f"{label}: failed audit")
            if any(x["native_axioms"] for x in checked["theorems"].values()):
                raise RuntimeError(f"{label}: native dependency found")
            summary[label + "_audited"] = count
            save()

        timed([py, "scripts/import_pell_certificates.py", "--archive",
               archive / "Certificates_v7", "--max-order", "13", "--kernel-only"],
              "pell-generate")
        timed([py, "scripts/generate_kernel_sieve.py"], "sieve-generate")
        for folder in (gen, sieve):
            for file in folder.rglob("*.lean"):
                if "native_decide" in file.read_text(encoding="utf-8"):
                    raise RuntimeError(f"native_decide found in {file}")

        prefix = "PrimeComplete.Track0.SieveGenerated"
        files = sorted(sieve.glob("Chunk*.lean"))
        if len(files) != 64:
            raise RuntimeError("Unexpected sieve chunk count")
        for file in files:
            timed([lake, "build", "+" + prefix + "." + file.stem],
                  "sieve-" + file.stem)
        timed([lake, "build", "+" + prefix + ".All"], "sieve-assembly")
        strict_audit("sieve", sieve / "Audit.lean", sieve / "axiom_policy.json", 137)

        prefix = "PrimeComplete.Certificates.Generated.Through13"
        count = 0
        for r in range(1, 14):
            name = f"Order{r:02d}"
            files = sorted((gen / name).glob("Chunk*.lean"))
            if not files:
                raise RuntimeError(f"No chunks for {name}")
            count += len(files)
            for file in files:
                timed([lake, "build", "+" + prefix + "." + name + "." + file.stem],
                      "pell-" + name + "-" + file.stem)
            timed([lake, "build", "+" + prefix + "." + name], "pell-" + name)
        if count != 260:
            raise RuntimeError("Unexpected Pell chunk count")
        timed([lake, "build", "+" + prefix + ".All"], "pell-assembly")
        strict_audit("pell", gen / "Audit.lean", gen / "axiom_policy.json", 810)

        timed([lake, "build", "+PrimeComplete.OEIS.A141399Kernel"], "headline-build")
        strict_audit("headline", "PrimeComplete/OEIS/A141399KernelAudit.lean",
                     proof / "scripts/a141399_kernel_policy.json", 13)
        actual = run([git, "rev-parse", "HEAD"], proof / ".lake/packages/mathlib",
                     logs / "mathlib-commit.txt", quiet=True)
        if actual != MATHLIB:
            raise RuntimeError("Actual Mathlib checkout does not match the pin")
        # Catch unexpected manifest changes as well.
        run([git, "diff", "--exit-code", "--", "lake-manifest.json", "lean-toolchain"],
            proof, logs / "pins-unchanged.log")
        summary["actual_mathlib_commit"] = actual
        summary["result"] = "PASS"
    except (Exception, KeyboardInterrupt) as exc:
        summary["result"] = "FAIL"
        summary["error"] = str(exc) or type(exc).__name__
        (logs / "failure.txt").write_text(traceback.format_exc(), encoding="utf-8")
        print(f"Verification failed: {summary['error']}", file=sys.stderr, flush=True)
    finally:
        summary["finished_utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        save()
        print(f"\n{summary['result']}: {logs / 'summary.json'}", flush=True)
        print("PASS verifies the unconditional order-13 classification and conditional closure; it does not prove the Wall.", flush=True)
    return 0 if summary["result"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
