# R13Wall build notes

The isolated package now defines A402105 as the least positive smoothness index represented in the interval. For n ≥ 30 the proof constructs the start floor(sqrt(P n)) + 1 to justify nonemptiness, then proves the equivalence with Diagonal. See [the three-block check](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/52617834454). The theorem oeis_of_blocks still takes BlockInputs and R13 as premises. The verification script distinguishes positive residue representatives up to min(P_r−1,B) from all positive integer roots up to B.

## Why split 17–21 again?

A smooth pair larger than or equal to a root violates the Wall. Under the diagonal assumption its product for r < 30 is below P30. Put B = 177792166982737481308293 and H = 2B+1. For each block [l,u] prove every u-smooth start through B is less than L and every positive root of P_l through B is at least L. Smoothness increases with the order and the root condition gets stricter. Thus both endpoints suffice. Use the following four blocks, then exclude all positive roots through B at order 22.

|Block|L|
|---|---:|
|14|500000000000|
|15–16|2000000000000|
|17–19|3000000000000000|
|20–21|600000000000000000000|

For 20–21 the necessary test on D concerns only 2L < X ≤ H. Write X² = D Y² + 1. Pick coprime positive a,b and N bounding |a²−Db²|. Require a² ≠ Db²+1, b < L and 2NH < bD. Then

    |(bX)²−(aY)²| ≤ b² + N Y² < bX/2 + bX/2 = bX.

The gap to a different integer square is at least bX, so bX = aY. Coprimality implies b divides Y. Therefore (a²−Db²)Y² = b² forces a²−Db² = 1, a contradiction. A continued fraction is used only to find candidate rationals. Integer checks suffice.

Run `python3 publication/pell_band_pilot.py --high` with assertions enabled. This covers all 2,097,151 choices of D, including kernels omitting both 71 and 73. One rational works for 2,075,214. The remaining 21,937 are failures of this witness rule. They require separate treatment. For the lower blocks the relative width is larger and the same test is less effective. The pilot does not implement a Lean checker for the full witness list.

## Timing baseline

[December 11 assembly](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/48838592589) logged 2574.02 seconds for the 128 order-13 chunk builds and 4421.27 seconds across 260 chunks through order 13. These are sums of serial wall times including Lake overhead. Multiplying the cumulative measurement by 32 or 256 gives about 39 or 314 runner-hours. The earlier certificates and this bounded task have different costs. Benchmark sample chunks of actual band checks before committing to a full replay.
