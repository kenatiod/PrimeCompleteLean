# Reusing order-13 Pell witnesses for arbitrary 41-smooth pairs

Evidence level: **exact external computation**, supported by a
mathematical witness-reuse argument; neither the new coverage lemma nor
the 41-smooth-pair catalogue has been certified in Lean.

During Claude's independent review of PR #54 on 17 December 2026,
Claude initially suggested that the existing Lean certificates already
covered every 41-smooth pair. That suggestion was incorrect: the
certified scope is prime-complete pairs. GPT-6 checked the source and
then developed the alternative partial-support witness reuse argument
and exact audit below. Claude subsequently confirmed the distinction.

## Scope of the existing Lean certificates

`PrimeComplete/PerOrderCertificate.lean` defines

    OrderBoundAt r bound := ∀ m, primeComplete r m → m ≤ bound

and the masks in `scripts/import_pell_certificates.py` require D*Q
to be the complete primorial through the given order. The coverage
theorems therefore do not directly bound smooth pairs with missing
primes. For example,

    63927525375 = 3^3 * 5^3 * 7^7 * 23
    63927525376 = 2^13 * 11^4 * 13 * 41

is missing 17,19,29,31,37 from its combined support.

## Reuse lemma

Let S be the set of primes through 41. For any positive 41-smooth
consecutive pair start m, write

    X = 2m+1,    X^2 = 1 + D z^2,

where D is the squarefree odd-exponent part of 4m(m+1).
D>1 because otherwise the difference of two positive squares
would be one. D is a nonempty squarefree product of primes in S.
Let Q be the product of the primes in S not dividing D. Let
Q' be the product of the primes dividing z but not D, so Q'|Q.
Then z=Q' y, and every prime dividing y divides d'=D Q'^2.
Consequently

    X^2 = 1 + d' y^2.

For the full-support row with squarefree part D, the existing
compact modular witness (positive Pell unit raised to its stored
exponent) has coordinates (U,V) with

    U^2 = 1 + D V^2,
    V = Q B C,    gcd(D Q^2,C)=1,

where B is the stored smooth divisor cap. This follows from
the same modular-residue witness lemma already used by the
kernel checker. In particular (U,V/Q') is a positive solution
for parameter d'. The general Størmer divisibility theorem
in `PellCertificate.smoothPell_y_dvd` gives

    y | (Q/Q') B C.

The factors Q/Q' and C are coprime to y: the primes of y all
divide d', and the primes in Q/Q' do not. Thus y|B, and z|Q B.
There is no need to solve any new Pell equation.

All arbitrary 41-smooth pairs are therefore recovered by
checking every divisor z of Q B for each of the 8191 full-order
rows: retain exactly those for which 1+D z^2 is an odd square
greater than 1. The retained start (sqrt(1+D z^2)-1)/2 is
positive and has no prime factor greater than 41 in its
consecutive product. Coverage follows from the argument above.

## External arithmetic verification

Pinned data: LC_Solver commit
`0999c433fbb2649b2b499dc25279eb69cbe5a2f3`, same as the R13 release.
All 128 compressed order-13 shards were retrieved and checked
against their Git blob identities. The audit validates the
mask, primorial, Pell equation, smooth cap factorization, modular
witness residue and coprimality; it enumerates the full divisor cap
with exact integer square roots.

For reproduction with a local checkout of the pinned LC_Solver:

    git -C /path/to/LC_Solver worktree add --detach /tmp/smooth13-lc 0999c433fbb2649b2b499dc25279eb69cbe5a2f3
    python3 benchmarks/track0_smooth13_reuse_audit.py /tmp/smooth13-lc/Certificates_v7/order_13

Observed:
- validated witnesses: 8191
- divisors checked: 67,802,374
- maximum divisors in a single row: 552,960
- distinct 41-smooth pair starts: 869, matching [A002071(13)](https://oeis.org/A002071/list)
- greatest: 63927525375, matching [A002072(13)](https://oeis.org/A002072/list)

These are results of GPT-6's witness-reuse audit, not consequences of
the original prime-complete-only Lean coverage theorem. Both OEIS
values were independently checked against their tables. The audit uses
exact integer arithmetic; neither its enumeration nor the new
general-support reuse lemma has been replayed in Lean.

## A cheaper sufficiency bound for Track 0

A full kernel proof of the exact maximum is not needed for a potential
route to certifying the low-GPF cubic case in lengths 6..8. An external
coarse cap calculation instead uses the inequality

    X^2 <= 1 + D (Q B)^2.

The largest raw upper bound on the start, obtained with integer
square roots across all 8191 rows, is

    38942465746223330059647786   (mask 516).

For the odd-start cubic identity (denominator 4), this implies
n^3 <= 4*38942465746223330059647786, hence n<=538056413.
That is within the independently audited one-billion-start
forced-extension range. This coarse upper bound would need
only one cap inequality per existing row in Lean. The
forced-extension diagnostic is itself external computation.

When the transformed pair has GPF Q0>41, the R13 envelope
at Q0 applies and is bounded above by the envelope at P, the
block's greatest prime factor. For k>=9 the carrier construction
preserves P exactly, so it needs neither smooth-pair bound.
