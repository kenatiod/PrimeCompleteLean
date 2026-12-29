# From interval witnesses to bounded smoothness theorems

This material is on the publication branch. [Isolated solution](R13Wall/Solution.lean) supplies the band and Farey theorems. The assembly modules here import the isolated solution. No generated module is a new axiom.

## What gets checked

* [Mask.lean](Mask.lean) uses the first listed prime as the low bit. The generator lists primes in decreasing order. For example at 21, mask 1 is 73, mask 2 is 71 and mask 3 is 71·73. No generator-supplied D is accepted. The checker recomputes it for each row.
* Every divisor of the product of a list of primes is represented. If the first prime p divides d, divide d by p and recursively represent the quotient. Otherwise coprimality forces d to divide the product of the tail. Zero represents 1. Hence coverage of the half-open range [1,2^r) covers every divisor greater than one. This needs no uniqueness premise.
* The Boolean scan increments its index once per row and checks the final endpoint. Each generated theorem proves Region on a concrete interval. Adjacent intervals compose by joinRegions. A missing interior mask cannot be filled by simply adjoining unrelated proofs.
* [Bridge.lean](Bridge.lean) strips one prime from an integer n below 2^k at a time. The quotient is below 2^(k−1). In a representation d·z² of the quotient, multiplying by p either adds p to d or removes p from d and multiplies z by p. This proves both n ∣ K^k and n = d·z² with d ∣ K if all prime divisors of n divide K. For n=m(m+1), d=1 is impossible between consecutive squares.
* The bound H = 355584333965474962616587 is odd. The exact comparison uses 4P30 ≤ (H+2)². The difference on the right is 546873603277096319246961. Using H+1 instead would be false. If X=2m+1 exceeded H it would reach H+2. But X²=4m(m+1)+1 < 4P30. Thus n < 2^158, n divides K^158 and 4n divides K^160 since 2 divides K.
* [Constants.lean](Constants.lean) computes each prime's count of predecessors and uses Nat.nth_count. It specializes the general implication to the four target cutoffs.

## Timing

[Run 52624368628](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/52624368628) timed a fresh Lean invocation per file. User CPU time can exceed elapsed time. The measurements exclude earlier toolchain installation, Mathlib retrieval, generation and compilation of common imports. Peak RSS is reported in KiB by GNU time and includes shared mappings.

| Sample | Steps | Elapsed s | User CPU s | Peak RSS KiB |
|---|---:|---:|---:|---:|
| Import | 0 | 4.86 | 2.59 | 6793044 |
| 21, first 256 | 1163 | 6.39 | 5.00 | 6912544 |
| 21, first 1024 | 2428 | 8.25 | 8.67 | 6969132 |
| 21, first 4096 | 5981 | 15.07 | 21.58 | 7208620 |
| 21, first 16384 | 18892 | 41.82 | 72.35 | 8165708 |
| 14, first 256 | 3028 | 8.20 | 8.83 | 6943700 |

The samples overlap. The largest one certifies masks 1–16384 only. The first 256 at level 14 include 9 Farey rows. Deeply nested Farey rows originally hit the elaborator recursion limit. The generator now emits each fallback separately. Do not extrapolate a precise completion time from these prefixes.

## Reproduction

Use a clean checkout of the publication branch. The [scale workflow](../.github/workflows/scale-pell.yml) replays the benchmark. The [bridge workflow](../.github/workflows/bridge-pell.yml) compiles the numeric bridge and generates a full block. Run from publication/R13Wall with the pinned toolchain and dependencies installed. Use a clean directory to avoid mixing previous benchmark modules into the full run.

```bash
set -eu
lake build Solution
for m in Mask Bridge Constants; do
  cp "../$m.lean" .
  lake env lean -o ".lake/build/lib/lean/$m.olean" "$m.lean"
done
python3 ../full.py 14 4096 32
for m in B14_1_4096 B14_4097_4096 B14_8193_4096 B14_12289_4095 Cap14; do
  lake env lean -o ".lake/build/lib/lean/$m.olean" "$m.lean"
done
```

## Completed results

[Run 52624661698](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/52624661698) checks [Unique.lean](Unique.lean). Its injectivity proof uses coprimality of each entry with the remaining product and excludes factors of one. The four lists satisfy these conditions by kernel evaluation.

[Run 52624896321](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/52624896321) on commit f8a33d33f8114d7fd88326af19138350b759df9e proves cap14 with only propext, Classical.choice and Quot.sound. The full order-14 check has 16,383 masks, including 33 Farey rows. It checked 63,536 band steps and 6,138 bracket steps. The four modules plus final assembly took 108.01 seconds of serial elapsed time, excluding setup, imports built previously and generation.

The unconditional conclusion is that every positive 43-smooth consecutive pair with m(m+1) < P30 has m < 500000000000. This is a bounded smoothness result. The order-14 CRT inequality, the other three full replays, the remaining CRT bounds and the isolated R13 import are separate obligations. The scripts regenerate the Lean sources. No downloaded binary certificate is required.
