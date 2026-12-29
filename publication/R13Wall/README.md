# R13, the diagonal and the Wall

Publication draft for Ken Clements. No registry submission or new unconditional closure claim.

## What is proved and where

1. [Production R13](../../PrimeComplete/OEIS/A141399Kernel.lean) classifies all positive starts of prime-complete order at most 13, including equality with the catalogue, cardinality 28, and exclusion of orders 9 through 13. See [existing build and replay scope](../../docs/A141399.md). The [direct audit](../../PrimeComplete/OEIS/A141399KernelAudit.lean) already includes the precise classification theorem. Chunk replay and headline typechecking are distinct.
2. [New production bridge](../../PrimeComplete/OEIS/DiagonalWall.lean) uses the actual minimum A402105 and the actual extrema. Its hypothesis is n < A402105(n) for **every n ≥ 30**. A version starting at 35 requires adjusting the prefix or supplying intervals 30–34. For an r-smooth pair the GPF has one-based index at most r. If its product reaches primorial(max(30,r)), its interval n is at least 30 and at least r, contradicting the hypothesis. Consequently every r-smooth start is below every positive CRT root for r ≥ 30.
3. The full Wall for r ≥ 14 needs a bounded prefix. For 14 ≤ r < 30 the same proof forces the product below P30. Only those starts need testing. Since CRT floors are nondecreasing, checking the order-22 floor once reduces smoothness enumeration to 14–21.
4. [Production composition](../../PrimeComplete/OEIS/DiagonalWallKernel.lean) uses R13 internally. Under the stated diagonal and finite inputs it proves set equality, cardinality 28 and greatest start 633555. The Wall alone suffices given the existing R13 assembly. No implication in reverse is claimed.

## Isolated statement review

[Challenge.lean](Challenge.lean) exposes the definitions and statement holes. [Solution.lean](Solution.lean) supplies the conditional proofs separately. This directory does **not** contain the generated unconditional R13 proof. R13 is an explicit argument to the last two theorems here. A separate unconditional submission requires porting those certificates and their dependencies and rerunning the audits. Keep the prior Palomar package frozen.

Read Challenge alone first. Check that prime indexing starts at zero for Nat.nth, so the strict cutoff at index r selects exactly r primes. A root requires divisibility, smoothness forbids all larger primes, and Complete requires both. WallAt compares every smooth start to every positive root. Diagonal excludes precisely n-smooth starts in the half-open nth interval. Prefix only considers products below P30. Compare the literal 28 starts with the production catalogue. An independent statement audit and Comparator run remain pending.

From this directory with elan installed run `lake update`, `lake exe cache get`, `lake build Challenge Solution`, and `python3 verify_prefix.py` with assertions enabled. Use independent imports for each module. The two files intentionally define the same names. The production build requires regeneration as in [the branch workflow](../../.github/workflows/check-diagonal-publication.yml).

## Reproducible finite input outside Lean

For P = P30 the largest start with m(m+1) < P is B = 177792166982737481308293. Lift each nonnegative root modulo the old primorial by its two CRT digits for residues 0 and −1 at the next prime. Every descendant is at least its parent. Count zero separately. At 21 there are nine positive roots ≤ B and at 22 there are none.

For every nontrivial squarefree D dividing P21 enumerate convergents to √D up to numerator 2B+1 or the first positive norm-one solution. Every positive Pell solution is a convergent since its rational approximation error is strictly below 1/(2y²). All positive solutions are powers of the least one. Test all powers through the bound, including powers of even-X generators. For odd X test m=(X−1)/2 by trial division. Completeness follows by writing m(m+1)=Dz² and taking X=2m+1, Y=2z. D=1 is impossible since m(m+1) lies strictly between consecutive squares.

|Order|Count through B|Largest through B|Least positive root|
|---:|---:|---:|---:|
|14|1153|421138799639|715041747420|
|15|1502|1109496723125|51913478860880|
|16|1930|1453579866024|454746157008780|
|17|2454|20628591204480|9314160363311804|
|18|3106|31887350832896|261062105979210899|
|19|3896|31887350832896|261062105979210899|
|20|4839|119089041053696|696537082207206753590|
|21|6040|2286831727304144|54097844397380813592485|

All 6040 starts matched the archive and Michael Ross's sweep at Q=73 with X < 2^79 restricted to this range. The Python check needs neither data source. No unrestricted smooth-pair maximum is needed. This computation supplies evidence independently reproducible outside the Lean kernel.

Ken Clements directed the research. ChatGPT drafted this bridge, test and package. Claude Opus 5.5 advised on scope and review. No independent review of this new code is claimed.
