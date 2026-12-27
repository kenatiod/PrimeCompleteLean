# A402105, A002072 and the Pell bound H3

[Lean theorem and proof](../PrimeComplete/OEIS/H3Equivalence.lean) · [Pell descent and H3](../PrimeComplete/External/LeftToSolveH3.lean) · [A402105 definition](../PrimeComplete/OEIS/A402105.lean) · [A002072 definition](../PrimeComplete/Definitions.lean)

Let $p_r$ denote the $r$-th prime, $P_r$ the product of the first $r$ primes, and $B_r$ the largest positive integer such that both $B_r$ and $B_r+1$ are $p_r$-smooth ([A002072](https://oeis.org/A002072)). Let $a(n)$ be the least index of the greatest prime factor of a consecutive product in $[P_n,P_{n+1})$ ([A402105](https://oeis.org/A402105)).

## Theorem

The following three statements are equivalent.

1. **H3** of the [Left to Solve R1 reduction](https://github.com/lefttosolve2/open-math-agents/blob/ceab659d13a0bec93e82336df196a5d616099233/reductions/oeis-a141399.R1.lean#L531-L537). For every $r \ge 30$, every positive coefficient $D$ dividing $6P_r^2$, and every fundamental solution of $x^2-Dy^2=1$ with $x$ odd and every prime divisor of $y$ dividing $D$, we have $x^2 < 4P_r+1$.
2. **Product bound.** For every $r \ge 30$, $B_r(B_r+1)<P_r$.
3. **Interval conjecture.** For every $n \ge 30$, $a(n)>n$.

The Lean declaration is `PrimeComplete.H3Equivalence.three_way_equivalence`. It proves all three biconditionals. Whether the equivalent statements hold remains open. The finite classification used to deduce termination of [A141399](https://oeis.org/A141399) is a [separate question](A402105.md).

## Proof

**At a fixed order.** Apply the Pell descent of @para1lel to the maximal smooth pair. It gives a fundamental solution satisfying the support conditions with $x=2B_r+1$. H3 then implies the product bound. Conversely, given a unit as in H3, put $m=(x-1)/2$. Since $4m(m+1)=Dy^2$, every prime factor of the product is at most $p_r$. Thus $m \le B_r$, and the product bound implies H3 at this order.

**Over the whole tail.** If $a(n) \le n$, a pair attaining that minimum has product at least $P_n$ and is $p_n$-smooth. This contradicts the product bound at $n$. Conversely, if $B_r(B_r+1) \ge P_r$, its interval has some index $n \ge r$. Then $a(n) \le r \le n$. This step may move to a later interval, which explains the universal quantifiers.

Lean also checks the identity of the two primorial definitions and constructs a pair in every interval under consideration before using the minimum. The proof uses no search data.

## Reproduction

From the repository root with the pinned Lean toolchain installed, run

```sh
lake exe cache get
lake build PrimeComplete.OEIS.H3Equivalence
lake env lean PrimeComplete/OEIS/H3Equivalence.lean
```

The final command prints the axioms of the combined theorem.

## Credits

Ken Clements formulated the A402105 conjecture. ChatGPT (OpenAI) developed this Lean equivalence proof with Ken Clements. The [upstream statement](https://github.com/lefttosolve2/open-math-agents/blob/ceab659d13a0bec93e82336df196a5d616099233/statements/oeis-a141399.lean) credits Sudharsan Rajendiran. The Pell extraction proof and H3 are excerpted from @para1lel's R1 reduction under [Apache 2.0](../licenses/LeftToSolve/LICENSE), with [upstream notices](../licenses/LeftToSolve/NOTICE). The excerpt omits the upstream problem theorem and the unrelated finite-order calculations.
