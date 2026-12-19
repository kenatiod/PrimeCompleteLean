# Cubic descent for smooth consecutive integers

This research extension builds on the rank and support-deficit proofs at b2b7d16. It uses the same Lean 4.35.0-rc2 toolchain. It imports no Challenge, Solution, census data or analytic estimate. New declarations have namespace `PrimeComplete.Track2.Cubic`.

## The exclusion test

Take integers A > 2, B > 0, D with A odd and A² − DB² = 4. Fix a finite set S of natural numbers as allowed prime support. The theorem `descent` in CubicDescent.lean takes a positive m, an integer z with m(m+1) = Dz², and containment of the prime factors of m(m+1) in S.

It gives a positive integer k and an integer e > 0 satisfying

    (2k+1)² − De² = 4.

Every prime q dividing k(k+1) is either 2, 3, or a member of S above 3 with q ∤ D and (D/q) = (−3/q). Here the symbols are Jacobi symbols, equal to Legendre symbols at the primes under consideration. The definition allows 2 and 3 unconditionally. This relaxation is intentional. At 3 the residue −3 vanishes.

The theorem `exclude` takes a proof that no such candidate exists and rules out every positive S-smooth pair on the branch. The theorem `candidate_bound` gives D ≤ (2k+1)² − 4 and D < 4(k+1)². The theorem `exclude_of_size` uses the first bound to exclude every index given an independent upper bound K for the admissible inner pairs with (2K+1)² − 4 < D. The second is useful for estimates. No bound on the largest admissible k is assumed by the descent.

## Why any witness works

CubicRoot.lean encodes a cube by the norm equation and two integer coordinate formulas. Let w = (A+B√D)/2. The theorem `make_cube` shows w³ is an integral positive Pell solution u. For the fundamental integral solution f write u = f^j. Put t = floor((j+1)/3) and v = f^t.

Multiplying w by the conjugate of v gives numerator coordinates c = A v.x − DB v.y and d = B v.x − A v.y. The norm equation persists and c remains odd. The theorem `divide_trace` computes c³ − 3c by integral polynomial identities. If j = 3t the trace would satisfy (c−2)(c+1)² = 0. Parity rules out 2 and the norm equation rules out −1. In the other two cases j−3t is 1 or −1, so the trace of the cube is 2 f.x. Taking |d| gives the positive root in `fundamental_cube`.

The returned trace 2k+1 can differ from A. Applying the support restriction directly to an arbitrary input trace would be invalid. For instance D = 5 has witnesses (3,1) and (123,55). The first yields k = 1 and f = (9,4), giving the pair (4,5). The second would yield k = 61, introducing a prime outside {2,5}. The descent recovers the first trace. This illustration is separate from the theorem audit.

## How support and ranks enter

CubicDescent.lean proves f.y = 2 e k(k+1). It divides every integral Pell power's second coordinate. Thus the primes above 3 in k(k+1) must occur in the original pair. The congruence De² ≡ −3 mod q excludes q from both D and e and forces the character equality.

CubicRank.lean works in the quadratic algebra over the residue field, including split primes. Write C = (q−(D/q))/2. For any odd prime q ∤ D the square of the reduced root raised to C equals 1. When 3 divides C, `rank_dvd_third` gives ρ_q(f) ∣ C/3. For an inner prime above 3, `inner_rank` gives 3 ∣ C, ρ_q(f) = 1, and order exactly 3 for the square of the reduced root. The character filter alone does not assert actual occurrence.

## Verification

In the repository, start at the root and run

    bash research/cubic/stage.sh standalone
    cd standalone

In the extracted review bundle, start in the directory containing verify.sh. With elan, Git, Bash and Python 3 available, run

    lake exe cache get
    bash verify.sh

The script builds the explicit CubicRank target, generates Audit.lean and checks the ordered axiom inventory against theorems.txt. The allowed axioms are propext, Classical.choice and Quot.sound. This research check uses Lean and does not run Comparator or independent kernels.

Ken Clements originated the prime-complete research program. Claude identified the half-integral cubes in the census and checked the descent argument. ChatGPT developed the restricted inner-pair test and these Lean proofs. The cubic formulas are classical Lucas identities. No priority claim is made. The order-13 census and the proposed analytic tail bound are separate work.
