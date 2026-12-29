# Induction for local exponent tests

Research log for A141399, 28 December 2026. This records joint work by Ken Clements and ChatGPT. The local statements concern the simultaneous exponent sieve. They give no counterexample to the conjecture about actual consecutive integers.

## Checked module

`PrimeComplete/Track1/ExponentFaces.lean` uses a commutative ring R. For the intended application use a residue ring at one test modulus. Write G(L,x,y) when some units u,v satisfy

    y v^L = x u^L + 1.

The witnesses can depend on the modulus. Our implementation uses all powers of units for this test, which can be a relaxation of the multipliers obtainable from a particular prime partition.

| Declaration | Content |
| --- | --- |
| of_gap | An actual gap gives a local witness. |
| descend | Every witness at a multiple of L descends to L at the same modulus. |
| absorb_left, absorb_right | A unit raised to L can be appended on either side. |
| zero_left, zero_right | The exact conditions when one side vanishes. |
| resolved | If all units have L-th power one, a gap with both sides nonzero cannot lift by zeroing either side. |
| extend_left, extend_list | For a right side b^L, append arbitrarily many L-th powers on the left when each base is a unit or its L-th power vanishes and b is a unit. |

The final theorem is an induction on the list of new factors at a single modulus. The following applications and the C++ computations are mathematical arguments outside that Lean module.

## Exact recurrence for a fixed face

Fix a genuine pair a,a+1 already supported through order s, and put every missing prime in at exponent L. At a missing odd prime r tested modulo r, the number of allowed placements is

    w_L(a,r) = [a+1 in H] + [-a in H],   H = (F_r^*)^L.

The two indicators refer to putting r on the left and right, respectively. The new powers are units at all other tested primes. Hence for the tested periods, when the missing primes have valuation threshold one, the number of oriented lifts of this fixed face is the product of w over its missing primes. At an exact prime power with trivial unit powers the same exclusion follows by reducing modulo r. Every r with r-1 dividing L gives weight zero. The recurrence for a fixed face multiplies its count by w at the next prime. Zero persists.

For the whole face population there is an additional summand from consecutive pairs using the new prime. At L = 720 the counts (inherited, fresh) for orders 9, 10, 11 and 12 in the archive are (1,0), (0,1), (0,2), (0,0). Order 10 already shows why eliminating old faces alone cannot prove induction. Even knowing all face counts does not classify arbitrary modular solutions.

## A fixed period eventually admits classes forever

Fix an even period L >= 2. Set a = 2^L - 1. Once all its prime divisors are included, let C be the squarefree product of primes up to the cutoff missing from a(a+1). Assign the products

    X = a C^L,    Y = 2^L.

At any tested prime power coprime to C take u = C^(-1), v = 1. At a prime r dividing C, r is odd, X vanishes modulo r^(1+v_r(L)) since 1+v_r(L) <= L. Take u = 1, v = 2^(-1). This covers every support test and every auxiliary prime, independently of how many auxiliary primes are used. It also covers earlier periods dividing L, by descent and reduction. At a modulus with trivial L-th powers the local test is precisely the exact gap test. For C > 1 these products do not form a consecutive pair. The surviving exponent class alone makes no claim that an actual solution exists within it.

Thus no bounded collection of such separate local power-coset tests with bounded periods can establish all the remaining orders. Use a common even multiple of the periods for the construction. This limitation does not cover stronger tests requiring shared multipliers across moduli, or periods growing with the order.

## A quantitative version for 8 dividing L

At every odd prime power, 2^(L/2) is an L-th power. Indeed, for the cyclic unit group of order n, either gcd(n,L) divides L/2, or 8 divides the prime minus one. In the second case 2 has a square root modulo the prime by quadratic reciprocity, and the root lifts to all its powers since the derivative is a unit.

Use a = 2^(L/2) - 1 in the preceding construction. The only new witnesses are needed at missing odd primes, where the right side is locally an L-th power. In particular, factoring a as (2^(L/4)-1)(2^(L/4)+1) shows that every cutoff p_s >= 2^(L/4)+1 permits a local class. A necessary condition for complete exclusion by such a period is therefore

    L > 4 log_2(p_s - 1).

The actual largest prime factor of a can give a much earlier threshold. At L = 24, a = 4095 = 3^2 * 5 * 7 * 13. Put all omitted primes on the left at exponent 24. This works at every order s >= 6. At L = 48, a = 2^24 - 1 = 3^2 * 5 * 7 * 13 * 17 * 241, so the same phenomenon recurs by the cutoff 241.

## The open step

Period refinement is monotone at fixed support when all former tests are retained. Support growth at fixed period can introduce fresh faces and more general residue classes. An induction for the actual conjecture would have to control those new classes uniformly. These statements make no claim that the order-twelve computation is a Lean certificate.

## Propagating a single required divisor

The companion module `PrimeComplete/Track1/ForcedSuccessor.lean` proves `transfer` for two monoids, `forces_dvd` for natural numbers and 22 concrete `force_p_r_q` implications. If p has order d modulo r and p^d = 1 modulo q, then every return modulo r forces a return modulo q. Thus for m+1 = p^e, r dividing m forces q to divide m. Each triple works throughout the interval of cutoffs t with max(p,r) <= t < q. This is a limited cross-order induction for a fixed successor prime.

The following table lists one witness per prime and order. Each entry has the form r -> q. Blank entries fall outside the support. The inequalities, primality checks and table coverage are elementary bookkeeping outside the Lean implications.

| p | 9 | 10 | 11 | 12 |
|---|---|---|---|---|
| 2 | 11 → 31 | 11 → 31 | 29 → 43 | 29 → 43 |
| 3 | 19 → 37 | 19 → 37 | 19 → 37 | 17 → 41 |
| 5 | 7 → 31 | 7 → 31 | 23 → 67 | 23 → 67 |
| 7 | 13 → 43 | 13 → 43 | 13 → 43 | 13 → 43 |
| 11 | 13 → 37 | 13 → 37 | 13 → 37 | 29 → 43 |
| 13 | 19 → 61 | 19 → 61 | 19 → 61 | 19 → 61 |
| 17 | 5 → 29 | 11 → 71 | 11 → 71 | 11 → 71 |
| 19 | 7 → 127 | 7 → 127 | 7 → 127 | 37 → 73 |
| 23 | 5 → 53 | 5 → 53 | 31 → 41 | 31 → 41 |
| 29 |  | 11 → 31 | 13 → 67 | 37 → 61 |
| 31 |  |  | 13 → 37 | 7 → 331 |
| 37 |  |  |  | 11 → 41 |

## A common row-span criterion across orders 9–12

The companion module `PrimeComplete/Track1/ExponentRows.lean` proves `row_span`, `order12_mask1882` and `order12_mask3508`. If every auxiliary projection annihilates the same exponent vector over a field, every row in their span also annihilates it. This can force the multiplier opposite a missing prime to be trivial there. Full rank is unnecessary. Orders 9–11 used the field of 11 elements at the missing prime 23. At order 12 the prime 19 supplies the contradiction over the field of three elements.

The following figures are computational context. At period 48 the complete order-12 search leaves exactly two classes. For mask 1882 the left-side row at 19 is the row at 577 minus those at 73 and 397 modulo 3. For mask 3508 the right-side row at 19 equals that at 1153. This forces the wrong residue in both cases. The separate period-144 search eliminates all 413,343 children. The Lean implications assume the auxiliary equations. Obtaining the rows, proving that these two classes exhaust the search and deriving the arithmetic contradictions are outside the formal modules.
