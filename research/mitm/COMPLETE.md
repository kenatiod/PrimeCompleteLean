# Lightweight R13 catalogue and Surányi verification

The [benchmark tag](https://github.com/kenatiod/PrimeCompleteLean/tree/r13-light-benchmark-v1) preserves the earlier Mac source with 11 selected replays. See [Mac baseline](MAC-BASELINE.md). The following instructions replace the exclusion-only instructions for the **complete** path.

[LightR13Closure.lean](../../PrimeComplete/OEIS/LightR13Closure.lean) imports the unconditional order 1–13 proof, the lightweight exclusion and the factorial consequences. All four declarations live in `PrimeComplete.OEIS.Light`. Each requires the same unproved `TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)`, bounding log m by (67/20) P^(2/3) − 27/2 for greatest prime factor P > 41.

* `A141399_kernel_closure_of_R13` identifies the set with the known starts.
* `A141399_kernel_card_of_R13` gives cardinality 28.
* `A141399_kernel_greatest_of_R13` gives greatest element 633555.
* `suranyi_kernel_of_R13` gives a! b! = c! iff (a,b,c) = (6,7,10) for naturals 2 ≤ a ≤ b and b+2 ≤ c. There is no separate long-block hypothesis.

The [factorial layer](../../PrimeComplete/Track0/R13FactorialConsequences.lean) and its audits are from [9310788](https://github.com/kenatiod/PrimeCompleteLean/commit/9310788b86192e4963bbfd421eb8027356f284ce). The order 1–13 catalogue needs no tail hypothesis. The combined argument does not settle unconditional termination.

See the [GitHub verification record and timings](COMPLETE-RUN.md) for the 433 modules checked in the distributed build.

## Reproduce from source on macOS or Linux

Use Bash, Git, Python 3.11 or newer and elan. Start with a new directory. Keep plenty of free disk space and budget several hours for a serial check. The GitHub workers run in parallel, one Lean process per generated chunk at a time on each worker. The elapsed GitHub time is not a prediction of laptop time.

```bash
set -e
git -c core.autocrlf=false clone --depth 10 --branch research/r13-light-complete https://github.com/kenatiod/PrimeCompleteLean.git PrimeCompleteLean-R13-Full
cd PrimeCompleteLean-R13-Full
git switch --detach 779f69e6323870c22306bb23769afb017db30f67
git -c core.autocrlf=false clone --filter=blob:none --sparse https://github.com/kenatiod/LC_Solver.git lc-production
git -C lc-production sparse-checkout set Certificates_v7
git -C lc-production switch --detach 0999c433fbb2649b2b499dc25279eb69cbe5a2f3
lake exe cache get
python3 research/mitm/replay-light.py
lake env python3 research/mitm/complete.py core
lake env python3 research/mitm/complete.py local
```

Run these as a script in a fresh shell. Use `caffeinate -i bash path/to/script.sh` on macOS. Keep the lid open and the machine connected to power. The final step generates both source trees, then builds and replays missing modules using local Lean tools. The generator rejects an existing Through13 directory. This path assumes a fresh checkout and is not a checkpointing launcher. Keep `.lake/light-evidence` and `results` including audit JSON files. The single-host local mode shares the verification functions with CI but has not itself been timed or run end to end.

## Trust and scope

The 61-module driver now replays every listed project module. The larger proof reuses those checked modules. In CI each catalogue worker generates its own source manifest and builds and replays its own chunks. The join regenerates the sources from the pinned archive, checks the worker revisions, exact nonoverlapping chunk membership, source manifests and primary .olean hashes, then compiles and replays the parents and final declarations. CI trusts the workers and the Actions artifact chain. A separate local run avoids that transfer.

Replay means Lean's bundled leanchecker. No nanoda or con-ron run is claimed here. Cached Mathlib and toolchain dependencies are outside the project replay. The strict axiom reports concern the audited declarations, including all four headlines. The imported legacy Track0 catalogue still has an unrelated native decision. The headline theorems do not need that axiom. This workflow targets the complete lightweight proof, not every historical certificate in the repository.
