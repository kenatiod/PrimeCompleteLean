# From the outer cubic pair to finite inner parameters

The target is the six-omission theorem for the twenty levels from 24 to 43.
There is no hypothesis of full prime coverage. Neither the absolute height
of the outer pair nor its ordinary Pell index is bounded in advance.

## Lean statements

* InnerCoverage.mod_eight and inner_parameter use the norm equation
  4k(k+1)−3 = De². This forces D ≡ 5 modulo 8. Thus 2 is missing from D.
  Every prime above 3 of k(k+1) is eligible and missing from D, leaving
  room for five at most. If five survive in the squarefree part d, those
  five together with 2 exhaust the entire complement.
* SixOmissions fixes the actual prime prefixes by taking the first s entries
  of a literal list through 191. The product of the first 18 primes exceeds
  4(K+1)² for K=25,632,980,991. A squarefree D with six or fewer omissions
  contains at least that much prime product.
* SixSelection.six_of_rows excludes the outer pair **assuming RowsCover**.
  RowsCover asks only for Bounded on products of a selected high-prime set
  E and an arbitrary subset of {2,3}, omitting product 1. The selected sets
  include all high-prime subsets of at most four elements and exactly those
  five-element sets passing the modulus and character tests at some level.
  The eligibility condition concerns the outer D, while d indexes the inner
  Pell equation. They are different parameters.

## How the table is linked

The [checker](../inner-cert) gives Lean theorems of the form
`∀ d ∈ rows.map Row.d, Bounded support 25632980991 d`.
Here support is the same set of primes as initial 43. Each batch is
verified separately in the [replay](../census-replay). To compare the
concrete parameters to the symbolic selection, first generate parts
as described in inner-cert, then run from the repository root

```sh
python3 research/inner-coverage/join.py research/inner-cert/parts
```

The audit independently constructs E using combinations, exact products
and Euler's criterion, then checks the source hashes, batch declarations
and ordered d values. The expected totals are 451,167 base parameters and
158,572 extensions. Both join.py and the proof receipts are external checks.
The audit is not a term of type RowsCover. A single Lean theorem without
that premise still needs a verified comparison and composition of the
batch proofs. The separate four-eligible-prime result from the manuscript
is outside this target.

## Review points

1. Check that only the fifth high prime in the squarefree part triggers
   the edge test. A fifth prime in the full product may have even valuation.
2. Check that the ordinary and odd-base indices are kept separate. The
   power limit of 96 applies to the odd base.
3. Compare selected with join.py. The all-level union is intentional.
4. Check the role of the bound. A small start is immediately acceptable,
   without certifying that it is smooth. The result is a ceiling, not an
   exact count of all starts.
