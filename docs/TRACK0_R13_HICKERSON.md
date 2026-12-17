# Track 0: Factorial multisets under R13

Research note and exact external audit, 17 December 2026. This is **not
yet a Lean kernel proof**. Following the verified single-factorial
two-pass valuation bootstrap, and Gemini's suggestion to extend it to
Hickerson, the argument below reduces the general factorial-product
exclusion to small exact finite checks. It does not settle arbitrary
prime-complete composite blocks.

## Statement

Suppose n>a>=2, k=x+1-n>=5, and

    N = through n x = product_i (b_i!),  max_i b_i=a.

Omit any 0! and 1! factors. The product is prime-complete with greatest
prime factor P equal to the largest prime <=a. Each member of [n,x] is
composite, because a prime member greater than a cannot divide N.
The existing factorial_block_reduction proves prime completeness and
compositeness in Lean; the exact P statement follows from the
prime-support characterization of factorial products.
Bertrand gives x<2n; Sylvester–Schur then gives k<P<=a (indeed
x<2n implies k<=n, and if k=n the endpoint 2n-1 contradicts the
strict prime-between-n-and-2n conclusion). Equivalently use the
existing all-composite interval length lemma. The only conjectural hypothesis
in the following argument is the same R13 envelope as for A141399,

    H(P)=(67/20)P^(2/3)-27/2, for P>41.

Write L=log a, B=floor(log_2 x), D=floor(log_2 a).
Legendre and the existing binomial carry bound give

    a <= v2(a!) + D + 1 <= v2(N) + D + 1 <= k+B+D+1.    (1)

## 1. A uniform log-mass per unit of 2-adic valuation

For every 2<=b<=a, if a>=216, we claim

    log(b!) <= v2(b!) (L-1/2).                           (2)

For 2<=b<=124 the finite exact inequality b!<=64^v2(b!) holds
(checked by the accompanying audit). Since a>=216>128 and log2>1/2,
6 log2 < L-1/2.

For b>=125 write u=b^(1/3)>=5 and l=log b. We have
l=3 log u <=3 log 5+3(u/5-1) <=u, by log z<=z-1 and
3 log 5<7 log 2<5. Also v2(b!)>=b-1-l/log2>=b-1-(3/2)l,
since log2>=2/3. The upper log-factorial bound established in
R13Factorial.lean is log(b!) <= (b+1)l-b+1.
To prove log(b!)<=v2(b!)(l-1/2), it suffices that

    b/2 >= 1+l+(1+(3/2)l)(l-1/2).

The right side is <=1+2l+(3/2)l^2<=1+2u+(3/2)u^2<=2u^2<=b/2,
as u>=5. Finally l<=L, proving (2).

Summing (2) over the factorial arguments (of arbitrary multiplicity)
gives

    k log n <= log N <= (L-1/2) v2(N) <= (L-1/2)(k+B). (3)

## 2. Two-pass cutoff a<216 for arbitrary multiplicities

Suppose a>=216. Define t=a^(1/3)>=6. The existing verified
factorial_tail_log_bound gives L<=(4/3)log2*t<=t, so D<=(4/3)t.
The quadratic carrier bound preserves P, which is now >=43. In
particular

    log x <= (67/40)P^(2/3) -27/4 +(3/2)log2
           < (67/40)a^(2/3),
    B <= (5/2)t^2.

By (1), k>=a-1-(4/3)t-(5/2)t^2>=a/2, just as in the verified
single-factorial argument. Unlike the single-factorial case we
cannot use N<=a^a; (3) supplies the replacement:

    log n <= L+BL/k <= L+(2L/a)B <= L+B/18.

Here 2L/a<=2/t^2<=1/18. Bertrand implies

    B log2 <= log x <= log2+log n <= log2+L+B/18.

Since log2>=2/3, log2-1/18 >= (5/6)log2. Hence

    B <= (6/5)(1+L/log2) <= 6/5+(8/5)t.

As n>a, (3) also gives kL < (L-1/2)(k+B), or
k+B<2BL. Substituting this in (1),

    a < 2BL+D+1
      <= (16/5)t^2+(56/15)t+1
      < t^3=a       (t>=6).

Contradiction. This proves the cutoff a<216, not just finiteness,
conditional on R13 and the finite ratio inequalities in section 1.

## 3. Finite high-prime range: 43<=a<=215

Let q=ceil_cuberoot(a^2), B0=floor(5q/2)-8. Preserve the negative
constant in the quadratic endpoint bound. Using 0.67<=log2<0.7,
we obtain

    B <= (67/(40 log2)) a^(2/3) -27/(4 log2)+3/2
      <= (5/2)q-8.

For every a=43,...,215, the exact audit verifies
v2(a!)-B0>=15. Thus (1), in its stronger intermediate form
v2(a!)<=k+B, forces k>=15.

For every 2<=b<=215, the exact inequality

    (b!)^3 <= 2^(20 v2(b!))

holds. Summation gives k log_2 n <= (20/3)(k+B).
Also B <= 1+log_2 n. Combining,

    (k-20/3)B <= (23/3)k.

For k>=15 this implies B<=13 (the upper bound at k=15 is
69/5=13.8), so x<2^14=16384. An exact sieve of greatest prime
factors for 2<=j<16384 finds that the longest run of composite
215-smooth integers has length 13. This rules out k>=15.

## 4. Finite low-prime range: a<=42

Here R13 is not applied. Every member of the interval is 41-smooth,
and k<P<=a<=42. The exact audit verifies

    (b!)^5 <= 2^(22 v2(b!))  for 2<=b<=42,

so k log_2 n <= (22/5) v2(N).

We use a slightly sharper valuation bound than (1). Choose a member of
maximum v2 in the interval, at offset j. Its own valuation is <=B.
For every other member, its valuation is at most the valuation of the
distance from that member to the chosen one: the smaller power of two
divides their difference. Consequently

    v2(N) <= B+v2(j!)+v2((k-1-j)!)
           <= B+v2((k-1)!) <= B+k-2.

The middle inequality follows from integrality of the binomial
coefficient, and the last from Legendre for k>=5.

If n<2^12, x<n+42<2^23 immediately. Otherwise
x/n <= 1+41/n <=33/32. The exact comparison
33^16 < 2*32^16 implies log_2(33/32)<1/16, so
B-1/16 < log_2 n. It follows that

    k(B-1/16) < (22/5)(B+k-2).

If B>=23, the inequality would give
(1483/80)k < 462/5, impossible for k>=5.
Thus B<=22 and x<2^23=8388608.

Enumerate all products of nonnegative powers of the primes
2,3,5,7,11,13,17,19,23,29,31,37,41 below 2^23, with their
support masks. There are 66,951 of them including 1. Sort,
find runs of consecutive integers, and inspect every all-composite
subinterval of length >=5. There are only 12, each with a missing
prime below its greatest prime:

| Start | End | GPF | Missing prime |
| ---: | ---: | ---: | ---: |
| 24 | 28 | 13 | 11 |
| 32 | 36 | 17 | 13 |
| 48 | 52 | 17 | 11 |
| 54 | 58 | 29 | 13 |
| 62 | 66 | 31 | 17 |
| 74 | 78 | 37 | 17 |
| 152 | 156 | 31 | 23 |
| 285 | 289 | 41 | 23 |
| 285 | 290 | 41 | 23 |
| 286 | 290 | 41 | 19 |
| 492 | 496 | 41 | 7 |
| 1517 | 1521 | 41 | 17 |

None is prime-complete. This proves the finite exclusion by exact
external computation, independently of the full 41-smooth Pell audit.

## 5. Implication for Hickerson and next verification steps

Together the arguments give a candidate proof of the full
FactorialProductExclusion statement conditional on R13 alone, with
arbitrary factorial multiplicities. Every conjectural input is the
same R13 inequality; the numerical work is finite and exact, but not
yet in the Lean trust chain.

The existing hickerson_of_exclusion reduction (Factorials.lean)
then leaves only lengths 2,3,4. Combining the A141399 R13 closure
with the four existing short representations gives the expected
four nontrivial multisets:

    9!  = 7! 3! 3! 2!
    16! = 14! 5! 2!
    10! = 7! 6!
    10! = 7! 5! 3!

with factorial arguments >=2, sorted, and with the largest
argument at least two below the factorial on the left.
The present finite_multiset_certificate in Multisets.lean uses
native_decide; replace it by a kernel-only certificate before
claiming a strict R13 Hickerson closure.

Proposed verification tasks:
- generalize valuation and endpoint lemmas from the single factorial
  to a nonempty factorial multiset;
- formalize the uniform ratio, bootstrap, and two finite-range bounds;
- prove completeness of the smooth-number enumeration (or use
  a more efficient equivalent kernel certificate) and replay the
  high-range run bound;
- replay a native-free short multiset classification and assemble
  with the production A141399 R13 closure.

External reproducibility:

    python3 benchmarks/track0_r13_hickerson_audit.py

The audit was run locally and all exact integer checks passed.
No changes to PR #54 or either released theorem are required.
