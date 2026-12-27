# Reproduce the R13 cutoff-41 conditional closure

This is the **December 17, 2026 milestone**, distinct from the earlier
Wall-conditional launchers in [reproduce/README.md](../README.md).
The result is conditional on
`TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)`: for all positive starts
with greatest prime factor P > 41, log m <= 3.35 P^(2/3) - 13.5.
It identifies A141399 exactly as the known 28-term catalogue, with
greatest element 633555. It does not prove the effective x1z hypothesis.
The statement, three evidence levels and coverage are in
[docs/R13_CLOSURE.md](../../docs/R13_CLOSURE.md).

## 1. Install the prerequisites

You need Git, Python **3.11 or newer**, and Lean's toolchain manager **elan**.
Elan supplies the exact Lean compiler and Lake (Lean's build tool);
you do not install a separate version of Lake. No IDE, PARI/GP, SymPy,
or execution of LC_Solver is required. Internet access is needed to clone
the pinned dependencies and, for the archived route, check historical
GitHub run provenance. Use a short working path if needed on Windows.

The detailed [existing cross-platform installation guide](../README.md#standalone-command-line-prerequisites)
contains official download links and OS-specific commands:

- **macOS:** `xcode-select --install` (or `brew install git` if Homebrew
  is already installed); install Python from [python.org](https://www.python.org/downloads/),
  and [elan](https://lean-lang.org/install/manual/). The POSIX installer can
  be downloaded and inspected with `curl -fsSL https://elan.lean-lang.org/elan-init.sh -o elan-init.sh`
  and run with `sh elan-init.sh`.
- **Linux:** install Git, curl and Python 3.11+ using your distribution's
  package manager, then install elan using the same reviewed POSIX installer.
- **Windows:** install [Git for Windows](https://git-scm.com/download/win), Python
  and elan using the official links or WinGet. For example, in PowerShell:
  `winget install --id Git.Git -e --source winget`,
  `winget install --id Lean.Elan -e --source winget`.
  If the Elan package is unavailable, download and review the official
  [installer](https://elan.lean-lang.org/elan-init.ps1) and run it as documented
  in the earlier guide. WSL2 Ubuntu is an alternative to a native Windows build.
  Do not disable operating-system security protections.

Reopen your terminal after installation; check `git --version`,
`elan --version`, and `python3 --version` (Windows: `py -3 --version`).
Use the Python 3.11+ executable for all commands below (Windows:
replace `python3` with `py -3` or `python` as appropriate).

## 2. Clone the fixed source revisions

Commands below work in macOS/Linux terminals and Windows PowerShell
except for the noted Python command substitution. Run from a directory
with enough disk space. On Windows a short path such as C:\R13 is useful.
Disabling automatic CRLF conversion at checkout preserves the pinned
source-byte hashes rather than converting them to platform line endings.

```text
git -c core.autocrlf=false clone https://github.com/kenatiod/PrimeCompleteLean.git
cd PrimeCompleteLean
git checkout A141399-R13-closure-v1
git -c core.autocrlf=false clone https://github.com/kenatiod/LC_Solver.git ../LC_Solver-R13
git -C ../LC_Solver-R13 checkout 0999c433fbb2649b2b499dc25279eb69cbe5a2f3
elan toolchain install leanprover/lean4:v4.33.0-rc1
lake --version
lake exe cache get
```

The tagged proof sources equal the successful PR proof head
`cf9d1b3191575f6a3a87239075821649b052d41f`.
The CI synthetic checkout was `7c8886d6ac33f74203f215bbc1cf4241e0609702`,
with the identical Git tree `69b8346a59fd8b6ce5250f091f01ab22505f8cd5`.
The source driver checks the tagged mathematical source paths, the
LC_Solver archive pin and the Mathlib revision
`6c5a9081e9b704f0d366214e1fd5e68e1538a4b2`. Do not run `lake update`.
If cache retrieval fails, Lake can build dependencies from source; the
driver checks out no alternate dependency revisions. If the pinned packages
are not yet materialized, resolve the cache/dependency setup first.

## 3. Choose a verification route

### A. Independent from-source verification (stronger)

Review [verify_r13.py](verify_r13.py) and the pinned CI workflows before running.
This route needs no archived compiled proof files or GitHub token. Every
production certificate is rebuilt from the committed/generated Lean source.
The script builds and replays the chunks and parents sequentially to
limit simultaneous memory use; the final strict audits are the same as CI.

```text
python3 reproduce/r13/verify_r13.py --lc-solver ../LC_Solver-R13 --report ../R13-source-report
```

It reconstructs both independent small-order certificate families,
checks their source manifest and audits, verifies the R13 low-order
witnesses and bridge, independently regenerates and compares the full
block-51 source plan, builds/replays all four distributed CRT blocks
from source, and builds/replays all three R13 headline theorems.
With a separately obtained reference `generated-sources.sha256`
from the release's closure audit, add `--reference-manifest PATH`
to check exact generated bytes against the successful run.

The original distributed block verification was computationally expensive;
the single-machine sequential route may take far longer than the 2h33m
archived CI assembly. Allow substantial time, memory and disk space.
The full new driver has **not yet been run to completion on macOS,
native Windows or Linux**: it is a mechanically organized reproduction
of the pinned build/replay/audit commands, not a claim of new successful
cross-platform runs. On memory-constrained hardware use the repository's
original distributed workflows or a sufficiently provisioned Linux host.
If this driver fails, inspect the specific log; do not treat partial results
as completed proof verification.

### B. Reproduce the successful archived-certificate assembly

For a shorter route install the [GitHub CLI](https://cli.github.com/)
and authenticate its read access (`gh auth login`). Use a fresh Ubuntu
Linux checkout, ideally a runner compatible with the original
Ubuntu x86-64 GitHub jobs (WSL2 is an option). The existing shared-data
`.olean` hashes and toolchain checks must match; archived compiled proof
reuse has **not** been demonstrated on macOS or native Windows. Those
platforms should use the from-source route, not bypass a hash mismatch.
Download the exact ZIP and checksum from the
[fixed milestone release](https://github.com/kenatiod/PrimeCompleteLean/releases/tag/A141399-R13-closure-v1):

- `A141399-R13-closure-v1-evidence.zip`
- `A141399-R13-closure-v1-evidence.zip.sha256`
- `archive_manifest.json`

Check the outer SHA-256 using `sha256sum -c FILENAME.zip.sha256` on Linux
or compare `shasum -a 256 FILENAME.zip` (macOS) or
`Get-FileHash FILENAME.zip -Algorithm SHA256` (PowerShell) with the
checksum file. The archive helper also compares every original ZIP's ID,
size and SHA-256 to the manifest committed at the release tag, checks exact
coverage and CRCs, and rejects unsafe extraction paths. For example:

```text
python3 reproduce/r13/archive_evidence.py verify ../A141399-R13-closure-v1-evidence.zip
python3 reproduce/r13/verify_r13.py --lc-solver ../LC_Solver-R13 --report ../R13-archive-report --archive ../A141399-R13-closure-v1-evidence.zip
```

The archived driver regenerates and verifies the small-order certificates
locally and compares the generated-source manifest with the successful
closure run. It extracts only checked original ZIP bytes, performs the
unchanged historical-run/dependency/receipt/shared-data/source-hash
checks in `scripts/reuse_r13_blocks.py`, reassembles and replays the upper
layers, invokes Lean directly for R13Closure (so Lake cannot silently
regenerate imported shards), then independently replays and strictly audits
the headline. It does not replay every archived CRT leaf again in this run.
It relies on the historical independent kernel replays for those exact
leaf and group files. The archive itself is independent of the Actions
artifact download endpoints; the existing reuse preflight still needs
the historical successful run and Git commit metadata to be accessible.
If those disappear or a hash/compatibility check fails, use route A.

To inspect the evidence or extract the exact directories without Lean:

```text
python3 reproduce/r13/archive_evidence.py extract ../A141399-R13-closure-v1-evidence.zip ../R13-evidence
```

## 4. Interpret the result

Both routes write individual build, replay and strict axiom audit logs
and `summary.json` to the new report directory. Success requires exit code
zero, a passed summary, the three standard-only declarations in
`r13-closure-axioms.json`, and the final generated-source manifest check.
Do not modify the allowed axiom policies to get a pass. A failure or
interruption is not a successful proof verification. Review logs for local
paths before sharing them.

The archived CI evidence includes
[run 49971859839](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49971859839)
and [run 49971859847](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/49971859847).
The report's three headline declarations are:

- `PrimeComplete.OEIS.A141399_kernel_closure_of_R13`
- `PrimeComplete.OEIS.A141399_kernel_card_of_R13`
- `PrimeComplete.OEIS.A141399_kernel_greatest_of_R13`

All three depend exclusively on the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`. The mathematical x1z inequality
is an explicit theorem parameter, not an added axiom. Verification of this
implication does not establish the hypothesis.

The archival bundle preserves previously published CI evidence; SHA-256
hashes establish identity, not mathematical correctness. See
[the verification record](../../docs/evidence/r13-closure-2026-12-17.md).
