# Complete lightweight R13 verification

The source tag [A141399-R13-light-complete-v1](https://github.com/kenatiod/PrimeCompleteLean/tree/A141399-R13-light-complete-v1) points to the exact [tested revision](https://github.com/kenatiod/PrimeCompleteLean/commit/779f69e6323870c22306bb23769afb017db30f67). This evidence snapshot adds the [instructions](../COMPLETE.md), [timings](../COMPLETE-RUN.md) and the original report ZIP from [run 51035196795](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/51035196795), artifact 17544398649. Check the ZIP in this directory with `shasum -a 256 -c SHA256SUMS`.

The order 1–13 classification is unconditional. The full 28-term catalogue, greatest start 633555 and Surányi theorem require R13. The workflow built and replayed 433 project modules across GitHub runners with Lean's own checker. The archive contains evidence, not all compiled proofs. It does not establish single-host reproduction or independent-kernel verification.

For a stable checkout use `git clone --branch A141399-R13-light-complete-v1 --depth 1 https://github.com/kenatiod/PrimeCompleteLean.git PrimeCompleteLean-R13-Full` in place of the branch clone in the instructions.
