# Track 0: variable-length bounds under the R13 hypothesis

Development branch; verification pending CI. No universal long-block theorem
is claimed. The existing R13 release is unchanged.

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
