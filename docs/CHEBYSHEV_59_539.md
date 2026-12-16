# R17 finite Chebyshev interval cover

Claude's independently computed exact interval cover for orders 59–539
(2026-12-16). The target is the finite theta premise of the R17 closure
interface. Both the ceiling and theta are monotone in the prime order.

For each closed interval [a,b], certify the endpoint identities
p_a and p_b, CubeTest 67 (-135) p_b k, and 2^(2k+2) <= primorial(p_a)
(using Mathlib's computable cutoff primorial). The strict ceiling bound
combined with the logarithm of the primorial comparison proves the
theta inequality throughout the interval.

| a | b | k | p_a | p_b |
|---:|---:|---:|---:|---:|
|59|59|186|277|277|
|60|61|189|281|283|
|62|62|194|293|293|
|63|63|201|307|307|
|64|66|206|311|317|
|67|68|215|331|337|
|69|72|225|347|359|
|73|79|244|367|401|
|80|91|272|409|467|
|92|110|325|479|601|
|111|146|411|607|839|
|147|221|580|853|1381|
|222|419|963|1399|2897|
|420|539|1176|2903|3889|

GPT-6 independently checked every row using the actual repository
CubeTest integer scale (6931/10000, rather than the stronger decimal
log-two bound) and exact integer products. All 14 rows pass both tests.
The last cutoff primorial has 4116 bits, versus 2^2354.

The first PR stage pilots [420,539] before generating the remaining
interval lemmas. Do not treat the finite region as certified until
the full cover and strict audit pass. The analytic tail at p_540=3907
will be instantiated separately within this work.

## Pilot diagnosis

The original pilot (run 49815632879) received a runner shutdown signal
(SIGTERM, exit 143) after 102 seconds of compilation, not after its 60-minute
job timeout. This does not establish a Lean performance failure. The three
closed numerical premises now reside in separate modules, with separate
build and replay timings, an eight-minute per-command diagnostic budget,
and a final interval assembly only if all three pass. If measurements
justify it, replace the slow primitive with a verified prime table rather
than increase the budget blindly.

## Bounded prime-table pilot

The second attempt (run 49820927415) again received a runner shutdown signal,
148 seconds into the first isolated prime count (p_420). Neither the next
count nor the primorial check started. This is not a timeout diagnosis or
proof of an out-of-memory condition. Nevertheless, the repeated interruption
justifies avoiding the expensive default kernel primality decider.

Mathlib's `Nat.prime_def_le_sqrt` permits a verified classifier below 3969
using only trial divisors 0..62, with guards for d < 2 and d*d > n. The
classifier is proved equivalent to Nat.Prime, and count and product lemmas
transfer bounded computations to the original Mathlib definitions.
The new pilot checks the intervals [2839,2903), [3825,3889), and [3889,3908),
including exact counts and products, with 90-second per-command limits.
It does not yet certify p_420 or the complete 420–539 inequality. Once this
passes, the full finite region can be assembled from small checked blocks.
The original isolated long-count modules remain as diagnostic references
and are not built by the new pilot.

## Full finite region and tail (pending CI)

The bounded pilot passed at 5ba003d (run 49823435520): classifier build
5.74 s/replay 4.01 s; three-block build 6.03 s/replay 4.40 s;
9/9 declarations audited, zero native dependencies.

The production extension partitions [1,3908) into 95 adjacent blocks
of at most 64 integers, with boundaries at every required prime-count and
primorial endpoint. The omission of 0 is accounted for by count(1)=0 and
primorial(0)=1. Each block count and product is checked with the verified
classifier; Mathlib's count_add and primorial_add compose all prefixes.
12 modules contain at most eight blocks each. Endpoint primality is
checked separately using smallPrime_iff. The generated numbers were also
independently checked with exact integer arithmetic before committing.

ChebyshevEndpoints supplies all 26 distinct endpoint prime identities
(including order 540) and fourteen primorial bounds. ChebyshevIntervals
proves the common monotone interval lemma and theta_59_539. R17Tail3907
instantiates the exact rational tail test (Claude's bounds) using the same
certified prime_540, with no further long prime count. R17AnalyticRegion
combines both regions in separation_from_59, without an x1z premise.
This analytic result applies unchanged to the cutoff-41 route.

The dedicated workflow builds and independently replays each module,
then audits all 457 new theorem declarations for standard axioms only.
No claim of full certification until the complete workflow passes.

## Prefix assembly elaboration correction

The full-region attempt at 2dd42a6 failed in ChebyshevTable00 at the
application of primorial_add, with maximum recursion depth reached.
The bounded classifier and pilot blocks continued to pass. The prefix
composition now uses primorial_prefix_step with explicit equalities
for the three index expressions, avoiding definitional conversion of
large primorial expressions. All 95 prefix products use the helper;
the audit contains 458 declarations. CI is required before certification.
