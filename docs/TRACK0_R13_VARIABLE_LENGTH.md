# Track 0: variable-length bounds under the R13 hypothesis

The original 22 declarations passed [CI run 50089742848](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50089742848). With cubic amplification added, all 28 declarations passed build, leanchecker replay and strict standard-axiom audit at proof commit `b43893111b5e40d5aee3914e239692794397c7df` in [branch run 50107029233](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50107029233) and [PR run 50107040488](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50107040488). No universal long-block theorem is claimed. The existing R13 release is unchanged.

For a positive block `[n,x]`, write `k=x+1-n` and `P=G n x`. A prime
dividing the block divides one of its members, and when `k>=2` that member
belongs to an adjacent pair within the block. In particular one adjacent pair
has GPF exactly P. No assumption that the pair is prime-complete is needed.

If P>41, the explicit hypothesis
`TailEffectiveX1Z 13 (3/2) (67/20) (-27/2)` therefore bounds log n by
H(P) = (67/20) P^(2/3) - 27/2. For all-composite intervals Bertrand gives
x < 2n, so log x <= H(P)+log 2. Prime-completeness gives

    theta(P) <= k log x <= k (H(P)+log 2).

The existing binomial divisor and factorial-mass lemmas also give

    theta(P) - theta(k) <= k (H(P)+log 2) - log(k!).

For P>=16384, the existing monotone Mathlib theta error bound gives
theta(P)>=P/2 (evaluate its lower bound at 2^14). Since -27/2+log 2<0,
we obtain P^(1/3) < (67/10)k. For k>=5, the same cubic inequality
holds trivially below 16384. The exact integer statement is

    1000 * G n x < 300763 * (x+1-n)^3.

Thus all candidate starts with lengths in [5,K] form a finite set, conditional
only on R13: their first pair is smooth over the fixed set of primes through
301 K^3 and Størmer gives finiteness. No finite catalogue or effective
enumeration of all such starts is asserted.

For an eligible start n with next prime q, the additional *arithmetic test*

    300763 * (q-n)^3 <= 1000 * G n (n+4)

suffices to exclude every candidate endpoint in that gap, by GPF monotonicity
and the cubic bound. It is not asserted for every prime gap.

The missing task remains the universal forced crossing, or another uniform
exclusion argument under R13 alone (or without R13). Bounded-length
finiteness cannot establish that conclusion: k is unbounded, and
Sylvester–Schur gives only k<P, compatible with the cubic bound.
The same proof of the cubic bound does not exclude candidates at any
particular length. The terminal theorem for pairs cannot be applied
to arbitrary adjacent pairs of a prime-complete block.

Verification:
```sh
lake exe cache get
lake build +PrimeComplete.Track0.R13VariableLength
lake env leanchecker -v PrimeComplete.Track0.R13VariableLength
lake env lean benchmarks/Track0R13VariableLengthAudit.lean > track0-r13-axioms.log
python3 scripts/check_axioms.py root track0-r13-axioms.log --policy benchmarks/track0_r13_variable_length_policy.json --report track0-r13-axioms.json
```

All new declarations are required to use standard axioms only, with no
native computation allowances. The workflow replays the module and
preserves the build, replay and strict audit evidence.

## Quadratic amplification

The existing identity block(s,4) = 4 V(s)(V(s)+1), V(s)=s(s+3)/2,
does not require that the four terms themselves be prime-complete.
Choose a four-term subblock containing a carrier of P. The factor 4
does not alter the prime support, because a consecutive pair already
contains 2. The transformed consecutive pair therefore has GPF exactly P.

Since s>=n, 2 V(s)>=n^2, and R13 implies
2 log n <= H(P)+log 2. Bertrand then gives the sharper condition

    theta(P) <= (k/2) (H(P)+3 log 2).

For P>=4096, the same monotone theta error bound gives theta(P)>=(2/5)P.
Consequently the exact integer bound improves to

    4096 * G n x < 300763 * (x+1-n)^3.

Below 4096 it holds automatically for k>=5. Replacing 1000 with 4096
in the whole-gap criterion is therefore also sound. The quadratic map
does not supply an unbounded-length exclusion: the bound remains cubic
in k.

A preliminary floating-point scan of the sharper necessary inequality
up to this analytic cutoff gives maximal surviving GPFs 599, 1031,
1607, 2411, 3529 and 4789 for lengths 5 through 10 respectively (P>41).
These are research diagnostics only, not kernel-certified finite bounds.

See [the uniform-exclusion research note](TRACK0_R13_UNIFORM_RESEARCH.md)
for the external forced-extension diagnostic and a separate, provisional
factorial-specific argument under the same hypothesis.

## Cubic amplification (length at least nine)

The scaled constant-difference identity

    (s+d)^2(s+4d) - s(s+3d)^2 = 4d^3,   d in {1,2},

allows placement of a window containing a carrier of the block GPF.
The verified divisibility and carrier construction preserve P exactly
when P>41, and produce a positive consecutive pair M,M+1 with
n^3 <= 32M. Therefore under R13,

    3 log n <= H(P) + 5 log 2,
    theta(P) <= (k/3)(H(P)+8 log 2).

The three standard axioms suffice for the exact-integer theorem
`pc_G_cubic_cube_bound_of_R13`:

    13824 * G n x < 300763 * (x+1-n)^3

for every all-composite prime-complete block of length k>=9. The
case P<=41 is covered (indeed the small-P case handles P<4096).
This is a necessary condition, not an exclusion of any fixed length
or a uniform exclusion over all lengths. Claude independently reviewed
the theorem's statement, carrier argument and hypotheses.

See [cubic identity and full-support obstruction](TRACK0_IDENTITY_AMPLIFICATION.md)
for the independently reviewed but not Lean-formalized obstruction
argument. [The 41-smooth Pell reuse audit](TRACK0_SMOOTH13_REUSE.md)
recovers A002071(13) and A002072(13) by exact external arithmetic,
not by a Lean proof of all smooth pairs.
