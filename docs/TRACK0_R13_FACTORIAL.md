# Factorial-specific long-block exclusion under R13

This separates the single-factorial problem from the general Track 0
prime-complete block conjecture. The latter is still open. The new
module is not part of the released A141399 R13 closure.

## Mathematical argument

Suppose a! = through n x, a < n, and the interval consists of at least
five composites. Write k = x + 1 - n, L = log a, t = a^(1/3),
B = floor(log_2 x), D = floor(log_2 a).
Legendre's formula, in its digit-sum form, and the binomial carry bound
give

    a <= v2(a!) + D + 1
      <= k + B + D + 1.

The second bound uses through n x = k! * choose x k;
v2(k!) <= k and v2(choose x k) <= floor(log_2 x).
The log-factorial estimate log(a!) <= (a+1)L-a+1 follows by induction
from log z <= z-1 (no numerical Stirling approximation is trusted).
The quadratic carrier bound under R13 gives log x < (67/40)a^(2/3)
when a >= 43, because 43 divides a! and every prime in a! is <= a.

The initial tail bound a < 16384 was verified by CI run 50115990995,
commit 39d5ccca70dbb502e9ca43fa55dbf684542d9dc8. The stronger
argument below uses the same R13 hypothesis, with no additional
prime-gap or smooth-number hypothesis.

For a >= 216, t >= 6 and log(a) <= (4/3)log(2)t <= t. Indeed,
log(a) = 3 log t, 3 log 6 <= 8 log 2, and
log(t/6) <= t/6-1; also 3 <= 8 log 2. Hence D <= (4/3)t,
and the R13 endpoint bound gives B <= (5/2)t^2. Therefore

    k >= a - 1 - (4/3)t - (5/2)t^2 >= a/2.

Now n^k <= a! <= a^a gives log n <= 2L. Since Bertrand gives
x < 2n for a composite interval, the revised endpoint bound is
B <= 1+(8/3)t. Reapplying the valuation bound gives a <= k+2+4t.
Multiplying by L and using the factorial upper bound,

    aL <= kL+(2+4t)L <= (a+1)L-a+1+(2+4t)L,
    a <= 1+(3+4t)L <= 1+3t+4t^2.

This contradicts a=t^3 and t>=6. The cutoff is thus a < 216.
The finite range is independent of the older native decision
procedures.

## Finite certificate

For each 2 <= a < 216, the data consist of
F=a!, v=a-s_2(a), f=floor(log_2 F), and q with a^2<=q^3.
These identities are checked by the kernel. Since n>a and
n^k<=a!<=a^a, k<a.

For each possible k=5,...,a-1 the certificate checks at least one
of four mutually nonessential but collectively exhaustive rejections:

- If a>=43, put B0=floor(5q/2). The R13 endpoint bound gives
  floor(log_2 x)<=B0, so v<=k+B0 and f<k(B0+1).
- From x<2n and n^k<=F, we obtain
  v<=k+1+floor(log_2 n) and k floor(log_2 n)<=f, hence
  kv<=k(k+1)+f.
- If F<block(a+1,k), the monotone product cannot equal F.
- Otherwise an integer w brackets F strictly between block(w,k)
  and block(w+1,k); monotonicity excludes every possible integer n.

The independently reconstructed counts (first applicable rejection):

| Check | Number |
| --- | ---: |
| R13 bit conditions | 9,751 |
| Quadratic bit condition | 10,250 |
| Lower product | 2,085 |
| Exact root brackets | 69 |
| Total | 22,155 |

All 69 root brackets are for a<=42.

Reproduce the external exact check with
`python3 benchmarks/track0_r13_factorial_certificate_audit.py`.
The external checker does not enter the Lean trust chain.

## Verification scope

The new long-block headline is
`PrimeComplete.Track0.single_factorial_exclusion_of_R13`.
It excludes a! = through n x for 2<=a<n and a composite interval of
length at least five, conditional on R13. The sharpened bound and all finite rows built and replayed in
[run 50116754612](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50116754612)
at proof commit `892932b1472c853c915c16f905c22dd3fabf053d`.
The strict audit passed with no native-decision allowance. The subsequent
[run 50117851777](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50117851777)
at `f72ddbe378f3d14e8790e896ac674739a4657f18` rechecked that proof and
compiled and independently replayed the short-block connection. All
31/31 audited declarations depend only on the three standard axioms;
zero use approved native computation. The independent witness audit
also passed.

This does not prove the stronger general prime-complete block
exclusion, or the exclusion for arbitrary products of factorials.
## Connection to the original equation

The short-length classification and its finite checks now have kernel-only
versions in `R13FactorialConsequences.lean`. The verified theorem
`suranyi_of_R13_and_kernel_catalogue_iff` states, given R13 and
the exact kernel A141399 catalogue, that for 2<=a<=b and b+2<=c,

    a! b! = c!  iff  a=6 and b=7 and c=10.

The catalogue premise is exactly the previously verified
`A141399_kernel_closure_of_R13` conclusion. The new heavy assembly
`PrimeComplete/OEIS/R13FactorialClosure.lean` supplies it, leaving only
R13 as a mathematical hypothesis. Its source is prepared, but the
actual top-level import has not yet been compiled and independently
replayed against the production CRT and Pell assemblies. Do not claim
a new end-to-end kernel audit until that step passes.

After the existing R13 reproduction has completed, and with the new
proof sources present in the checkout, build the inexpensive layer:

    lake build +PrimeComplete.Track0.R13FactorialConsequences

Then (with the verified production R13Closure olean and all its
dependencies still available at their normal Lake paths):

    lake env lean -o .lake/build/lib/lean/PrimeComplete/OEIS/R13FactorialClosure.olean PrimeComplete/OEIS/R13FactorialClosure.lean
    lake env leanchecker -v PrimeComplete.OEIS.R13FactorialClosure
    lake env lean benchmarks/Track0R13FactorialClosureAudit.lean

Save the audit output and apply the policy:

    lake env lean benchmarks/Track0R13FactorialClosureAudit.lean > factorial-closure-axioms.log
    python3 scripts/check_axioms.py root factorial-closure-axioms.log --policy benchmarks/track0_r13_factorial_closure_policy.json --report factorial-closure-axioms.json

The production import must not be replaced by an admitted or simulated
catalogue theorem. No new assumption beyond R13 is intended.
