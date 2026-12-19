# Odd original indices and simultaneous character constraints

[Lean source](../PrimeComplete/Track2/OddIndexCharacters.lean) ·
[Reproduction script](../scripts/odd_index_census.py) ·
[Experimental counts](odd_index_census.csv)

[Focused run 50430882337](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50430882337)
passed at [2f58f81](https://github.com/kenatiod/PrimeCompleteLean/commit/2f58f817416588415aeda58d7da8d1f43f015134).
All ten new axiom reports list only propext, Classical.choice and Quot.sound.
The run also checked exact regeneration and recompiled the original 61
order-13 certificates (at most three odd complement primes, odd x₁ known,
398 of 598 branches left open at index 1 by the original test).

[Run 50432187683](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50432187683)
checked the three further parity and square-successor results at
[9278a1f](https://github.com/kenatiod/PrimeCompleteLean/commit/9278a1fcf75dd999d1389e99edcfde0eccba7db4).

## Two different uses of parity

Write f for the original positive fundamental unit of the squarefree
Pell parameter D and (xₙ,yₙ) for the coordinates of fⁿ. A candidate
pair has xₙ = 2m+1. For n = 2k+1 the second coordinate of (fᵏ)² is
even. Multiplication by f then shows that even x₁ would give even xₙ.
Thus x₁ is odd, including when D ≡ 3 (mod 4). This applies to the
original indexing. When x₁ is even, the first odd unit f² has original
index 2 and falls outside the argument.

The Lean theorem `odd_x_of_odd_pell_index` only needs odd n and odd xₙ.
For a fundamental unit with every required external prime q dividing
yₙ, `odd_index_character_necessary` gives a nonzero internal kernel
vector. Its external bit must vanish at every even capacity, since
a negative sign there would force 2 to divide n. Neither smoothness
nor computation of the fundamental unit is needed for this implication.
The corollary `no_odd_index_of_trivial_kernel` excludes all such odd
indices if the combined threshold-one matrix has trivial kernel.

The internal matrix alone can sometimes determine the parity.
`even_fundamental_x_of_trivial_internal_kernel` needs no external
coverage. If the internal kernel is trivial, odd fundamental x would
supply an impossible nonzero vector. For even fundamental x,
`even_x_pair_square_successor` then forces n = 2k and m+1 = xₖ²,
using `square_successor_of_even_index`. For m > 0 this gives the
consecutive triple |xₖ|−1, |xₖ|, |xₖ|+1, whose product divides
m(m+1). The square-successor alternative still requires analysis.

## A common exponent vector for all rows

Fix a split a u² + 1 = b v² with positive natural u and v. Choose primes
q ≡ 1 (mod 4) on the opposite side. For the successor use c = b and
w = v. For the predecessor use c = −a and w = u. In either case
c w² ≡ 1 (mod q). Raising to (q−1)/4 and applying Euler's criterion gives

    (w/q) = c^((q−1)/4) mod q.

Only primes q ≡ 1 (mod 4) contribute these fourth-power rows. For
q ≡ 3 (mod 4), negating a nonzero root flips its quadratic character,
so c w² ≡ 1 alone cannot determine the sign of (w/q). It still
requires c to be a quadratic residue. This limits the extra information
available to the refinement, which removes 98 further index-1 candidates
at order 100.

For q ≡ 1 (mod 4), the right side is necessarily ±1 under the congruence. Encoding −1 as
one in F₂, the row equation for a support S containing every prime
divisor of w becomes

    ∑_{p in S} charBit(q,p) · (v_p(w) mod 2) = target(c,q).

The same exponent vector occurs in every row on that side. The theorem
`split_character_constraints` derives both systems from the split,
the support inclusions, and disjoint opposite-side test primes dividing
the appropriate number. The theorem `no_solution_of_row_sum` checks
a contradiction witness by adding a selected subset of rows. Every
column sum must vanish and the right-hand sides must sum to one.

### Example with b = 15334

For the assignment with successor support {2,11,13,17,41} at
D = 754963433070 the predecessor contains 5 and 37. Both rows are
(1,0,1,1,0). The right-hand sides are 1 and 0 respectively.
`no_supported_successor_15334` excludes every positive v with the stated
support bound for which 5 and 37 both divide 15334 v² − 1. This is a
specific assignment certificate. The assembly below verifies that the support contradictions cover
every possible assignment for this D.

## Scope and reproduction

The [original 61 all-index certificates](LEHMER_SIGNATURE_CENSUS.md)
cover order 13, at most three odd complement primes, and known odd
fundamental x₁. The original test left index 1 open in 398 of 598
branches. The table below updates only the index-1 test. The columns
count branches still possible under each successive test.

| Order | Branches | Original | Odd-index test | Both tests |
|---:|---:|---:|---:|---:|
| 13 | 598 | 398 | 291 | 273 |
| 20 | 2,320 | 1,618 | 1,243 | 1,184 |
| 30 | 8,180 | 5,670 | 4,344 | 4,125 |
| 40 | 19,840 | 13,755 | 10,570 | 10,344 |
| 66 | 91,652 | 63,036 | 48,192 | 47,892 |
| 100 | 323,600 | 222,493 | 170,000 | 169,902 |

For index 1 the split vector is the squarefree successor part of
the candidate itself. The script enumerates each nonzero kernel
vector, assigns every remaining prime to one side with even exponent,
checks the quadratic conditions (including the odd side modulo 4 when
2 is absent from D), and tests consistency of the two row systems.
For higher indices the fundamental split and the candidate split must
be distinguished. No higher-index count is changed here.

Run with Python 3.10 or later from the repository root, with assertions
enabled. The script tests the 28 known starts before printing CSV.

```sh
python3 scripts/odd_index_census.py --orders 13 20 30 40 66 100 > /tmp/odd_index_census.csv
diff -u docs/odd_index_census.csv /tmp/odd_index_census.csv
```

Order 13 illustrates the gap between necessary conditions and existence.
Separate exhaustive Pell verification rules out every prime-complete
pair of this order. Even so, the two tests here leave 273 of 598
narrow branches open at index 1. The separate smooth-part experiment
excluded 595 of 598 using actual Pell units. That experiment measures
the benefit of additional information and still incurs the cost of
finding a unit. For odd fundamental x and smooth D, smoothness of y₁
is equivalent to smoothness of the associated consecutive pair.
Full prime coverage is an additional condition.

These are external finite counts. Lean proves the necessary conditions,
the example and the individual exclusions detailed below. A surviving branch need not have a solution. No
infinite-tail exclusion follows from this table.

## Additional order-13 witnesses

[Run 50432578487](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50432578487)
verified the generated module at [239d3d1](https://github.com/kenatiod/PrimeCompleteLean/commit/239d3d1377e72313d411637efd53e8dff41b70eb).
The focused build contains 331 axiom reports. All 138 new declarations
use only propext, Classical.choice and Quot.sound. The workflow preserves
the generated Lean source and build log together.

| Condition | Branches | Lean statements |
|---|---:|---:|
| Trivial internal kernel | 54 | 54 odd-index exclusions with no coverage premise |
| Trivial kernel after adding external rows | 53 | 53 odd-index exclusions requiring coverage |
| Fourth-power row contradictions | 18 | 31 fixed-support exclusions |

The [assignment audit](../scripts/audit_odd_index_order13.py) categorizes
the 107 parity exclusions. For each of the 18 further branches selected by
the census, it enumerates nontrivial squarefree successor parts directly,
then checks assignments of primes with even exponents. The 164 assignments
before the side tests reduce to 31 after checking quadratic residues and
the odd side modulo 4 where applicable. For each retained assignment
the audit searches subsets of opposite-side primes for a row-sum witness.
The [CSV](odd_index_order13.csv) gives the sign convention by side.
Predecessor rows use −a and successor rows use b.

## Assignment coverage for the 18 branches

[Focused run 50434513150](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50434513150)
passed at [3cd7734](https://github.com/kenatiod/PrimeCompleteLean/commit/3cd77348e56715eab5296d66e2982570ffdc4077).
It reported 354 axiom dependencies across the focused development.
Each of the 18 [generated branch proofs](OddAssembly.lean.txt) uses
only propext, Classical.choice and Quot.sound.

[AssignmentCoverage.lean](../PrimeComplete/Track2/AssignmentCoverage.lean)
and [generate_assignment_coverage.py](../scripts/generate_assignment_coverage.py)
close the earlier assignment-enumeration gap. For each listed D with
odd complement Q the generated theorem `no_index_one_D` rules out a
fundamental solution f of x² − D y² = 1 satisfying all three conditions

- f.x is odd,
- every q in Q divides f.y,
- every odd prime dividing f.y outside D belongs to Q.

These are necessary conditions at original index one. The branch
statements contain no proposed split, chosen support, enumeration
assumption or exponent bound.

### Proof

1. Use the positive fundamental split a u² + 1 = b v² with f.y = 2uv.
   If b = 1, the index would be even. Hence its split vector is nonzero.
   Coverage supplies all external equations in the combined matrix.
2. Append one coordinate row to the combined matrix. Check a left inverse
   and recover the actual vector from its last column. This uses external
   rows as well as internal rows, so it also works when the internal
   kernel alone has dimension two.
3. Let E consist of the missing primes, including 2 exactly when D is odd.
   Define W as the subset of E dividing u. Each remaining odd prime
   divides v by coverage and primality. When D is odd, a and b are odd,
   so if u is odd the split forces v even. No prime divides both sides
   of the split because the sides differ by one.
4. For q in W test b v² ≡ 1, and for q in E outside W test −a u² ≡ 1,
   modulo q for odd q and modulo 4 for q = 2. Lean checks a universal
   implication over the **entire powerset of E**. Each viable W must
   fit at least one of the supplied row contradictions. The proof checks
   the support inclusion by showing every excluded allowed prime divides
   the opposite side. It also verifies divisibility at each test prime.
5. Apply the matching fixed-support theorem from OddOrder13. The CSV
   provides candidate witnesses. The kernel checks their sufficiency.

The external audit counts 164 assignments. Testing odd primes first
rejects 124, testing modulo 4 rejects nine more, and 31 remain. The
Lean implication requires no count or ordering of these tests.

The original 107 odd-index exclusions and these 18 index-one exclusions
account for the additional 125 branches. This does not certify the
enumeration of all 598 parameters, the counts at other orders, or
the existence of solutions on any surviving branch.

### Reproduction

The [focused workflow](../.github/workflows/track2-character-matrix.yml)
archives both generated modules and the build log. It checks the pinned
[SHA-256 of OddOrder13.lean](OddOrder13.sha256) before compiling.
On macOS use `shasum -a 256 -c docs/OddOrder13.sha256` for the hash check.

From the repository root after compiling the prerequisites through
LehmerNormalization as in the workflow, use Python 3.10 or later.

```sh
set -eu
python3 scripts/audit_odd_index_order13.py > /tmp/order13.csv
diff -u docs/odd_index_order13.csv /tmp/order13.csv
python3 scripts/generate_odd_order13.py > OddOrder13.lean
sha256sum -c docs/OddOrder13.sha256
python3 scripts/generate_assignment_coverage.py > OddAssembly.lean
diff -u docs/OddAssembly.lean.txt OddAssembly.lean
lake env lean -o .lake/build/lib/lean/PrimeComplete/Track2/OddIndexCharacters.olean PrimeComplete/Track2/OddIndexCharacters.lean
lake env lean -o .lake/build/lib/lean/PrimeComplete/Track2/AssignmentCoverage.olean PrimeComplete/Track2/AssignmentCoverage.lean
lake env lean -o .lake/build/lib/lean/OddOrder13.olean OddOrder13.lean
lake env lean OddAssembly.lean
```

## Completing the baseline list

The [partition](order13_partition.csv) assigns a family to each of the
598 squarefree parameters with at most three missing odd primes at order
13. The script [order13_partition.py](../scripts/order13_partition.py)
traverses the masks and checks the earlier witness lists. Of the original
200 index-one rejections, 61 already have all-index certificates. The
generator now emits odd-index exclusions for the other 139 by giving a
left inverse at threshold one. These assume a fundamental unit, odd index,
odd x at that index and coverage of the listed odd complement. They require
no smoothness hypothesis. The original 107 odd-index proofs remain in place.

The three families thus target 61 + 246 + 18 = 325 distinct D values.
The remaining 273 are candidates under these tests. The completeness
of the census and its reconciliation with the theorem names are external
computations. Lean checks the named implications individually. The separate
A141399Kernel classification already excludes prime-complete pairs at
order 13. Neither this example nor the index bound settles the index-one
problem or the general smooth-triple case.

Run `python3 scripts/order13_partition.py | cmp - docs/order13_partition.csv`
before regeneration. The focused workflow compares both generated modules
with pinned evidence and checks all 493 named reports against the
[manifest](track2_declarations.txt). The only permitted axioms are
propext, Classical.choice and Quot.sound.
