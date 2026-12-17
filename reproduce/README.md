# Independently verify the conditional closure of A141399

**New milestone:** for the December 17, 2026 cutoff-41 effective x1z conditional closure, see the separate [R13 reproduction guide](r13/README.md). The launchers documented below preserve their original independently reproduced Wall-based proof pin.

The verified theorem is **conditional**: if A118478(r) > A002072(r) for
every r > 13, A141399 contains exactly 28 terms and its greatest term is
633555. These launchers reproduce the Lean proof and audit; they do not
prove the Wall hypothesis.

## Requirements

- Git 2.25 or newer ([installation](https://git-scm.com/downloads)).
- Python 3.9 or newer ([installation](https://www.python.org/downloads/)).
  On Windows, select the Python launcher or add Python to PATH.
- Lean's toolchain manager **elan** ([official installation instructions](https://lean-lang.org/install/manual/)).
  Installing elan is sufficient; the driver installs the exact Lean version.
- Internet access and adequate free disk space for Lean, Mathlib, certificates
  and generated compiled modules. A source build if caches are unavailable can
  require substantial resources. No PARI/GP, SymPy or LC_Solver execution is needed.

Open a new terminal after installing prerequisites. Review the launcher and
[shared driver](https://raw.githubusercontent.com/kenatiod/PrimeCompleteLean/8f8b16eb2340c78b60825b1001028a57871f03dc/reproduce/verify_A141399.py) before executing. Each launcher downloads the same
driver at an immutable Git commit and checks its Git blob identity.

## Standalone command-line prerequisites

No VS Code, IDE or editor extension is needed. The launcher reports all
missing Git/Elan prerequisites together, with commands for the current OS.
To display the instructions even when both tools are installed, pass
`--install-help` to the launcher.

### Windows (PowerShell or Command Prompt)

Install only the missing tools:

```powershell
winget install --id Git.Git -e --source winget
winget install --id Lean.Elan -e --source winget
```

If the Elan package is unavailable, download the official installer,
review it, then run:

```powershell
curl.exe -L https://elan.lean-lang.org/elan-init.ps1 -o elan-init.ps1
powershell.exe -ExecutionPolicy Bypass -File elan-init.ps1
```

If WinGet itself is unavailable, use the official
[Git for Windows installer](https://git-scm.com/download/win).

### macOS (Terminal)

For Git, choose one:

```sh
xcode-select --install
# or, if Homebrew is installed:
brew install git
```

For Elan, download and review the official installer before running it:

```sh
curl -fsSL https://elan.lean-lang.org/elan-init.sh -o elan-init.sh
sh elan-init.sh
```

### Linux (Terminal)

Install Git and curl using the package manager appropriate to your distribution:

```sh
sudo apt-get update && sudo apt-get install git curl  # Debian/Ubuntu
sudo dnf install git curl                           # Fedora/RHEL
sudo pacman -S git curl                             # Arch
sudo zypper install git curl                        # openSUSE
```

Choose just one of the above, then download and review the Elan installer:

```sh
curl -fsSL https://elan.lean-lang.org/elan-init.sh -o elan-init.sh
sh elan-init.sh
```

On all platforms, close and reopen the terminal after installation.
Confirm the tools are available:

```text
git --version
elan --version
```

The verification driver installs the exact pinned Lean toolchain. You do
not need to select or install a different Lean version manually.
The launcher never runs the prerequisite installers automatically.
See [official Elan CLI instructions](https://github.com/leanprover/elan#manual-installation)
and [Git installation instructions](https://git-scm.com/downloads).

## Run

Download the appropriate launcher from this directory (use GitHub's raw or
download button, not the HTML page). From the directory containing it:

| Platform | File | Terminal command |
| --- | --- | --- |
| Windows | verify_A141399.bat | `verify_A141399.bat` (Command Prompt), or `.\\verify_A141399.bat` (PowerShell) |
| macOS | verify_A141399.command | `bash verify_A141399.command` |
| Linux | verify_A141399.sh | `bash verify_A141399.sh` |

On macOS, optionally run `chmod +x verify_A141399.command` to make it
executable for double-clicking. Windows can also double-click the batch file;
it pauses at the end when invoked without arguments. For security, do not
disable OS protections to run a downloaded file. You can use the Python
driver directly after reviewing it if desired.

The default parent working directory is `~/A141399` (your home folder).
Every run creates a new `verify-...` directory; it never deletes previous runs.
Specify a different parent with `--work-dir "/path/to/work"`, or on Windows
`--work-dir "C:\\A141399"`. Use a short path on Windows if path lengths cause
problems. Use `--help` to list options and `--no-cache` to deliberately skip
the Mathlib cache. The native Windows build needs a supported Lean toolchain
and C compilation environment; if it fails, send the report. WSL2 is an
alternative using the Linux launcher, not a native Windows verification.

## What it does

1. Fetches exact commits of the Lean proof and LC Solver certificate archive.
2. Installs the pinned Lean toolchain using elan and resolves the committed Mathlib manifest.
3. Requests the Mathlib cache (falls back to source compilation on failure).
4. Validates the archive and generates Lean modules for orders 1–13.
5. Builds all 13 orders, the combined theorem and the production axiom audit.
6. Builds the A141399 theorem and performs the headline transitive axiom audit.
7. Checks actual Mathlib revision and that the toolchain and manifest are unchanged.

Proof commit: `0bdfe41199c76304e5f54c2b1dd6b0a7e4f0e4f6`.

Archive commit: `0999c433fbb2649b2b499dc25279eb69cbe5a2f3`.

Lean: `leanprover/lean4:v4.33.0-rc1`; Mathlib:
`6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.

Prior successful proof CI:
https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47695213141

## Results

A successful run prints PASS and exits with code zero. The final report
is `report/summary.json` inside the run directory, alongside the individual
order logs, both axiom audits, exact checkout revisions and failure details
if applicable. A failed or interrupted verification is not a proof success.
If a prerequisite fails before the driver starts, there may be no report;
send the launcher error in that case.

For independent replication, please return the report directory (or at least
summary.json and both axiom audit JSON files; on failure, also the failing log).
Logs can include local paths, so review before sharing.

Lean's compiled `native_decide` checks are part of the disclosed trust model;
the audit rejects unexpected axiom dependencies, including `sorryAx`.
The headline theorem is `PrimeComplete.OEIS.A141399_closure_of_wall`.

Both launcher smoke-test matrices passed on Windows, macOS and Linux.
Ken Clements reports successful full local verification on macOS and Linux
(December 6, 2026) and native Windows (December 7, 2026), all using the
original launcher revision a83fa2f. The revised launchers add CLI prerequisite
instructions without changing the proof or certificate pins. External review
remains pending.
See the [verification record](../docs/evidence/README.md).

## Reproduce Track 1 without production certificates

The launchers above deliberately retain their independently reproduced
December 6 proof pin. For the December 7 integrated eventual-Wall and
conditional termination theorems, use a fresh checkout of the verified
mathematical revision, with Git, Python and elan installed as above:

```text
git clone https://github.com/kenatiod/PrimeCompleteLean.git PrimeCompleteLean-Track1
cd PrimeCompleteLean-Track1
git checkout 78b42263be12a2048be2787c5a018c40ce524e9e
elan toolchain install leanprover/lean4:v4.33.0-rc1
lake exe cache get
lake build +PrimeComplete.OEIS.A141399Finiteness
lake build +PrimeComplete
```

If cache retrieval fails, Lake can compile dependencies from source.
Do not run `lake update`. The committed manifest pins Mathlib. For the
full integrated axiom audit in a POSIX shell:

```sh
lake env lean PrimeComplete/AxiomAudit.lean > axiom-root.log 2>&1
python3 scripts/check_axioms.py root axiom-root.log --report axiom-root.json
```

On Windows Command Prompt, use `py -3` instead of `python3` if needed.
The audit must succeed with 220/220 declarations; the 15 new Track 1 and
OEIS declarations have no native-decision dependencies. This is a manual
CLI reproduction of the CI procedure, not a new cross-platform launcher
or a separately reported local build. No LC Solver certificate archive is
needed for Track 1. See [verified CI](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47917639840) and
[the mathematical exposition](../docs/EVENTUAL_WALL.md).
