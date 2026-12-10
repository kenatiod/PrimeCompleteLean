# Reproduce the kernel-only A141399 classification

**Pre-release verification candidate.** The integrated proof CI is pending
at the time these launchers are prepared. Do not cite this candidate as
a successfully verified milestone until the final audit and release are
complete.

The intended results are unconditional exact classification of all
prime-complete consecutive pairs through order 13 and conditional
closure of A141399 under the Wall conjecture above order 13.
The Wall itself is not proved by this procedure.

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
[shared driver](https://raw.githubusercontent.com/kenatiod/PrimeCompleteLean/b525d1b66cb148c2a9c5c0d8b706b077c46a7264/reproduce/kernel/verify_A141399.py) before executing. Each launcher downloads the same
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
Confirm the tools are available (Lake is installed with Lean by elan):

```text
git --version
elan --version
```

The verification driver installs the exact pinned Lean toolchain. You do
not need to select or install a different Lean version manually.
The launcher never runs the prerequisite installers automatically.
See [official Elan CLI instructions](https://github.com/leanprover/elan#manual-installation)
and [Git installation instructions](https://git-scm.com/downloads).


After installing elan, the driver installs the exact Lean toolchain,
including Lake. To install and check it manually:

```text
elan toolchain install leanprover/lean4:v4.33.0-rc1
lake +leanprover/lean4:v4.33.0-rc1 --version
```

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

The driver fetches the pinned proof and LC Solver archive into a fresh
directory, checks the Lean and Mathlib pins, obtains the Mathlib cache
if available, regenerates both certificate families and checks each
chunk sequentially. No external Pell solver, factoring library or
native_decide computation is trusted in the headline proof.

- 64 sieve chunks covering 633555 starts; 137 audited declarations.
- 260 Pell chunks covering orders 1–13; 810 expected audited declarations
  (808 from the previously successful run plus two conditional conclusions).
- 13 mathematical assembly and headline theorem declarations.
- All three audits require zero native computation dependencies.

The pinned candidate proof is `72eb07eff9e2f1681b8c41eb2e3d33d8855f3686`; archive:
`0999c433fbb2649b2b499dc25279eb69cbe5a2f3`.
Lean: `leanprover/lean4:v4.33.0-rc1`; Mathlib:
`6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`.
The final release will repin the driver to the accepted proof revision
if necessary.

Prior separate kernel CI runs took about 82 minutes for Pell and
14 minutes of timed commands for the sieve on standard GitHub Ubuntu
runners. Local times vary considerably. Peak command RSS was about
11.34 GiB for Pell, 7.66 GiB for sieve; 16 GiB RAM or more is a sensible
starting point, with ample disk space and swap. These are observed
Linux figures, not guaranteed local resource limits. The exact pinned
toolchain must support the host OS and architecture.

## Results and sharing

PASS requires all three strict audits and exact version checks.
The `report/summary.json` file records the checkout pins, platform,
command timings and success/failure, accompanied by the three audit
JSON files and individual logs. Send the report directory (review
local paths before sharing), or at least summary.json and the three
audit JSON files. A failed or interrupted run is not a verification.

The headline declarations are
`PrimeComplete.OEIS.A141399_order_le_13_eq_catalogue`
and `PrimeComplete.OEIS.A141399_kernel_closure_of_wall`.

These launchers reproduce Lean's own kernel checking; they do not yet
perform independent-kernel replay using a different implementation.

## Candidate links

- [Integrated CI](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48665455379)
- [Proof source](https://github.com/kenatiod/PrimeCompleteLean/blob/72eb07eff9e2f1681b8c41eb2e3d33d8855f3686/PrimeComplete/OEIS/A141399Kernel.lean)
- [Pinned Python driver](https://github.com/kenatiod/PrimeCompleteLean/blob/b525d1b66cb148c2a9c5c0d8b706b077c46a7264/reproduce/kernel/verify_A141399.py)

The original reproduction package in the parent directory verifies the
older, explicitly native-computation-dependent result. Do not confuse
the two packages.
