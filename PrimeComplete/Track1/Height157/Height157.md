# A 371-bit height bound for consecutive 157-smooth integers

Ken Clements and ChatGPT, 29 December 2026. Computational proof with an integer-only verifier. This supersedes the external height assumption in the level-37 research log for the purpose of the sweep. It does not certify that the sweep is complete.

## Result

For positive consecutive integers m, m+1 with every prime factor at most 157,

    m < 2^371,    X = 2m+1 < 2^372.

For 199-smooth pairs the checker independently verifies the bound m < 2^690. Neither bound uses abc. The argument uses D. H. Lehmer, [On a problem of Størmer](https://doi.org/10.1215/ijm/1256067456), Illinois J. Math. 8 (1964), Theorems 1 and 7, and the logarithm lattice of [Michael M. Ross](https://github.com/michaelmross/grimm-minimal-repair/blob/38d25956721e325531911ffccbaffc0cc9fa12ae/shortblock/extension/code/height_bound.py). The original implementation and certificate output are distinct from the independent checker.

## 1. Initial bound

Let Q be 157 or 199, P the product of primes through Q, M=(Q+1)/2. Lehmer gives

    ln(4m) < M (2 + ln(8P)) sqrt(2P).

For b the bit length of 8P and s the integer square root of 2P, use

    H = floor(M (2000 + 694 b) (s+1) / 693) + 2.

Indeed ln 2 is between 0.693 and 0.694, checked by the integer series below. Since m+1 ≤ 4m, this gives log₂(m+1) ≤ H. We never need to construct 2^H. This also avoids relying on the original floating-point evaluation of Lehmer's expression.

## 2. One reduction

Assume log₂(m+1) ≤ H. Put e_p = v_p(m+1) − v_p(m), t_p = floor(2^K ln p). The positive exponent sum and the absolute negative sum are each at most H because every prime is at least two. The squared norm of e is at most 2H², by summing squares separately on the two sides.

If m ≥ 2^K then 0 < g = 2^K ln(1+1/m) < 1. Writing u and v for the positive and negative sides' sums of absolute exponents times the fractional parts, each belongs to [0,H]. Thus

    e·t = g − u + v,     |e·t| ≤ H+1.

Consequently the nonzero vector (e,e·t) has squared length at most

    C(H) = 2H² + (H+1)².

The saving comes from opposite signs of the two rounding losses. Ross used 4H²+(4H+1)². We retain his larger threshold in the 199 check. For either threshold, excluding this vector proves m < 2^K, hence m+1 ≤ 2^K by integrality. This last implication is the induction step.

## 3. Exact certificate checks

Write B=[I | t], with t a column. For each supplied integer square matrix U the checker forms R=UB directly. Its Gram determinant is det(U)² (1+t·t) by the rank-one determinant identity. Equality to 1+t·t proves that U is unimodular. Write d_i for the leading Gram determinants with d_0=1. Exact integer elimination checks every division and every strict inequality d_i > C(H) d_(i−1).

Indeed d_i/d_(i−1) is the squared length of the ith orthogonalized row. Project any nonzero integer combination onto the orthogonal complement of the rows before its last nonzero coefficient. The projection has squared length at least this ratio, which excludes the vector in Section 2. The checker requires no quality guarantee from the reduction software.

To certify the log floors, write p=2^j r with 1 ≤ r < 2. Use ln r=2 atanh((r−1)/(r+1)) and ln 2=2 atanh(1/3). At scale S=2^(K+64), for 0 ≤ z ≤ 1/3 take w_0=floor(Sz), w_(i+1)=floor(w_i z²). Then 0 ≤ S z^(2i+1)−w_i < 9/8 by geometric summation. Each floored series term loses less than 9/8+1 before doubling. With n=floor((K+64)/3)+3 the doubled tail is bounded by 2S/(3·9^n·(1−1/9)) < 1. The checker therefore safely adds 8n+8 to its scaled lower sum. It requires the combined lower and upper endpoints to give identical integer floors.

## 4. Results and limits

The unmodified Ross script returned 7307 → 828 → 690 for Q=199 and 4621 → 666 → 555 for Q=157. It rejected the first trial at 7107 for Q=199. The printed bit lengths were summaries. The actual test uses integer division and compares the resulting floor strictly to an integer threshold. This is conservative.

The independent proof for Q=157 starts at H=140332016418981386619145832507281275. After K=4621 the remaining steps are as follows.

| H | K | Minimum floored squared length | C(H) |
|---:|---:|---:|---:|
|4621|580|1034470473|64070166|
|580|530|140269618|1010361|
|530|440|4254660|843761|
|440|385|584239|581681|
|385|380|560437|445446|
|380|371|469526|433961|

The smallest absolute slack here is 2558. No optimality is claimed. See check.txt for the large first-stage integers and both complete chains.

The original X < 2^692 sweep remains sufficient. A new sweep can use X < 2^372 for odd X. This does not certify the unrelated even-X records. If the older archive is complete below P45=197#, a missing least odd start m₁ would satisfy X₁²=4m₁(m₁+1)+1 ≥ 4P45+1 > 2^264. As X_k ≥ X₁^k by expansion, k ≥ 3 would exceed the new cutoff. The remaining multipliers are 1 and 2 relative to the least odd unit. This corollary depends on the separate archive coverage premise.

## 5. Reproduction

Run python3 check.py in the certificate directory with Python 3.10 or later. The saved integer matrices are the only proof inputs beyond Lehmer's theorem. No network, floating-point arithmetic, or third-party numerical software is needed for verification. Height157.lean records the signed charge, numerical margins, conditional chain and Pell consequences. The integer certificates and Lehmer's theorem are outside Lean. No Lean build or claim of formal verification of the full result is made here.
