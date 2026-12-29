# Chained interval certificates for the four Wall blocks

The [statement](R13Wall/Challenge.lean) and [proof](R13Wall/Solution.lean) use the same four blocks. The minimum hypothesis starts at 30. See [BAND.md](BAND.md) for the thresholds and the earlier single-witness rule. This is a computational application of classical rational approximation. No priority claim is made.

## Run from the publication directory

Use Python 3.10 or later without -O. Reserve at least 0.6 GB of disk space for the generated rows.

```sh
python3 bands.py rows.jsonl
sha256sum rows.jsonl
python3 replay_bands.py
```

Expected SHA-256 for the JSON lines with LF line endings is
`10548e0bf6e5be56c3fa9e401d15900cbee3dbe9dcfce60b91f5b62ef32cf4d2`.
Each row contains block endpoint, D, classification, certificate and diagnostic list of actual in-band X. Replay ignores the diagnostic list. It checks distinct nontrivial divisors of the block primorial and the exact expected count per block. It imports constants from the generator and does not invoke its search functions. Earlier prototypes wrote empty lists for residual cases. The release generator replaces these with explicit Farey rows.

## Proof and coverage

Write X = 2m+1, m(m+1) = Dz², Y = 2z. A counterexample in a block requires 2L < X ≤ H and X odd. Since X²−1 = 4m(m+1) is smooth and H² < 2^160, every prime exponent is below 160, hence X²−1 divides Q = P_r^160. This is only used as a necessary condition. D=1 is impossible between consecutive squares. Every other squarefree kernel divides the primorial, even if its largest prime is smaller than the block cutoff.

A band step [a,b,N,h] covers l < X ≤ h. Require b positive, gcd(a,b)=1, 2b ≤ l, l < h, |a²−Db²| ≤ N and 2Nh < bD. The square-gap argument forces bX=aY and a²−Db²=1, whence X=a and Y=b. This accommodates norm −1. For norm +1 we check that a is outside the step, even, or fails divisibility by Q. In particular no assertion of completeness of a generated list of solutions enters the proof.

A fallback row [p,q,a,b] satisfies aq−pb=1 and p/q < √D < a/b. For b ≤ Y < q+b, Pell gives pY < qX and bX ≤ aY by squaring. Strict inequality in the latter would give

    Y = q(aY−bX) + b(qX−pY) ≥ q+b.

So equality holds, and b ≤ Y and the upper norm ≥1 imply Y=b and X=a. Test the same explicit endpoint. Start at Y=1, advance to q+b, and stop above H. Each next bracket has b at most the new lower bound. No floating-point comparison or continued-fraction completeness result is required to check coverage.

| r | D rows | One step | Several steps | In-band Pell | No-point gap | Farey subset | Band steps | Farey steps |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|14|16383|0|11981|4231|171|33|63536|6138|
|16|65535|1|57255|7715|564|35|203995|6562|
|19|524287|59568|449243|14099|1377|35|1047716|6562|
|21|2097151|2078017|6977|8165|3992|35|2106392|6562|

“One step” here means one step with norm other than +1, including −1. The generator chooses the farthest available endpoint over all eligible convergents. That differs from checking only the last eligible denominator. The Farey subset is already counted in the preceding columns. The 138 fallback rows include 136 with points and two without. All have D ≤ 58. Each D is counted separately in every applicable block.

## Scope

The Python replay checks all rows. The kernel pilots check only selected batches. Full formalization still needs the factorization and numeric bound bridge, Lean coverage of the enumeration, bulk replay, CRT floors, and the isolated R13 assembly. Do not infer the unrestricted Wall or termination from this experiment.

## Verification and timings

[Lean run 52621659822](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/52621659822) ran 32 kernels per class. Wall seconds including imports were 4.01 baseline, 4.01 single, 4.02 chained, 3.92 gap, 3.86 actual point and 8.07 Farey. The first four have 32, 80, 67 and 51 steps respectively. Farey used 6104 brackets. Startup dominates the smaller batches. No per-row extrapolation is justified. The next benchmark should increase batch sizes within a single process and include complete kernel ranges.

The full arithmetic replay was also tested on six damaged prefixes. It rejected a zero endpoint, a missing last interval, a zero denominator, a changed Farey numerator, a missing last bracket and a repeated D.
