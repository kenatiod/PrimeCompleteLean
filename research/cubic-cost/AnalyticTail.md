# Cubic Pell branches with few omitted primes

Research proof for review, 20 December 2026. This is an unconditional paper argument using a published logarithmic-form bound. The analytic estimates have not been formalized in Lean.

Let P = p_s, let R be the primorial through P and let D > 1 divide R. Count **all** primes of R/D, including 2 and 3, and call the count j. Suppose there exist A odd, A > 2, B > 0 with A² − DB² = 4. Write u = log P, with all logarithms natural.

## Proposition

There is no positive pair m(m+1) = Dz² supported on primes through P in either of the following ranges.

1. j ≤ 6 and either P ≥ 10³⁰ or s ≥ 14 × 10²⁷.
2. P ≥ 10³⁰ and j ≤ u/log(30u) − 5.

In particular, for every fixed 0 < δ < 1 the exclusion holds for all sufficiently large P with j ≤ (1−δ) log P / log log P. All indices are included and coverage is unnecessary. These thresholds are sufficient, with no claim of optimality. The finite computation through level 43 is separate.

## Reduction to a real logarithmic form

Odd A forces D and B odd and D ≡ 5 modulo 8. Thus j ≥ 1. By the cubic descent proved in PrimeCompleteLean, a pair forces an integer k ≥ 1 with

    D ≤ 4k(k+1)−3 < 4(k+1)²,

and k(k+1) supported on 2, 3 and at most j−1 other primes through P. Indeed 2 already counts as an omission, and each prime above 3 in k(k+1) is outside D. The proof needs only the support restriction and size bound.

Set L = log(k+1) and θ(P) = log R. Then

    2L > θ(P) − j u − log 4.                                      (1)

For t distinct primes r_i in k(k+1), write k/(k+1) as the product of r_i raised to signed nonzero integer exponents b_i. Coprimality gives |b_i| ≤ L/log 2. The product minus one has absolute value exp(−L).

Use the real-field version of Matveev's estimate as stated in [Theorem 4, p. 5](https://cs.uwaterloo.ca/journals/JIS/VOL17/Bravo/luca37.pdf#page=5). The field degree is one, the heights are log r_i, each exceeding 0.16, and the exponent bound is L/log 2 ≥ 1. For t = 1 one has k = 1 and the large lower bounds below already contradict this. Otherwise

    L < 1.4 · 30^(t+3) · t^(9/2) · (1+log(L/log 2)) · ∏ log r_i.

The prime 2 occurs. If 3 does not occur, including its log in an upper bound is safe since log 3 > 1. With t ≤ j+1 and u > 1 we get

    L < C_j u^(j−1) log(5L),                                      (2)
    C_j = 1.4 · 30^(j+4) · (j+1)^(9/2) · log 2 · log 3.

Here e/log 2 < 5. For L > 1 the ratio L/log(5L) increases.

## An elementary lower estimate

For x ≥ 10³⁰ we have θ(x) > 0.91x. Here are details to make the starting point explicit. Put F(x) = log(floor(x)!) and form the classical Chebyshev combination

    F(x) − F(x/2) − F(x/3) − F(x/5) + F(x/30).

For each prime power q, its weight in units of log p is n − floor(n/2) − floor(n/3) − floor(n/5) + floor(n/30), where n = floor(x/q). This is periodic modulo 30 and is 0 or 1 by inspection. Hence the combination is at most ψ(x), the sum of log p over prime powers through x. Integral comparison gives |F(y) − (y log y − y)| ≤ 1+log y for y ≥ 1. The coefficient of x in the combination is

    log(2)/2 + log(3)/3 + log(5)/5 − log(30)/30 > 0.92.

The higher powers cost at most √x log x since each prime through √x contributes at most log x in total. Thus θ(x) > 0.92x − 5(1+log x) − √x log x > 0.91x. Both error ratios decrease throughout this range.

## Six omissions

First let P ≥ 10³⁰. By (1), L > 0.445P. At most six omissions give C_j u^(j−1) < 4.01 × 10¹⁸ u⁵. Equation (2) and monotonicity would require

    0.445P < 4.01 × 10¹⁸ u⁵ log(2.225P).

At P = 10³⁰ the right side is below 4.01 × 10¹⁸ · 69.08⁵ · 70 < 0.445 × 10³⁰. Its ratio to P decreases since 5/u + 1/log(2.225P) < 1.

For s ≥ 14 × 10²⁷ but P < 10³⁰, use θ(P) ≥ log(s!) ≥ s(log s−1). This gives 2L > s(log s−1) − 6·70 − log 4 > 0.89 × 10³⁰. Apply (2) at L = 0.445 × 10³⁰ using the same upper bound u < 69.08. This proves the stated level threshold without estimating the prime-counting function.

## Growing omissions

Assume P ≥ 10³⁰ and j ≤ u/log(30u) − 5. Then j+1 ≤ u, and j u ≤ u². The ratio (u² + log 4)/P is below 0.02 and decreasing, so (1) again forces L > 0.445P. But

    C_j u^(j−1)
    ≤ 1.4 · 30⁵ · u^(9/2) · (30u)^(j−1)
    ≤ 1.4 · 30⁵ · u^(9/2) · P/(30u)⁶
    = 1.4 P/(30 u^(3/2)).

This uses log 2 · log 3 < 1. Multiplying by log(2.225P) < 2u gives less than 0.445P, contradicting (2) by monotonicity. Finally (u/log(30u) − 5)/(u/log u) tends to one.

## Scope and reproducibility

The proof uses neither a random-prime model nor GRH, abc, the finite archive, or the D⁵ window. A small eligible set alone does not supply the lower bound (1) with a small j. Here the number of omissions from D controls both inequalities. The six-omission result leaves levels above 43 and below the analytic cutoff untreated by this combination wherever P < 10³⁰. It makes no assertion on non-cubic branches.

Run python3 constants.py for rational enclosures of the numerical constants. The script checks arithmetic only. The cited version of the logarithmic-form estimate is a published secondary statement of Matveev's theorem. No priority claim is made.
