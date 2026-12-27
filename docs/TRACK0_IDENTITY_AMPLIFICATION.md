# Track 0: cubic amplification and the full-support identity obstruction

Research follow-up to PR #54, based on Claude's
`track0_identity_search.md` (17 December 2026) and its report of the
24 November revision-4 Track 0 reduction note. Claude supplied the
cubic constant-difference identity, the finite numerical table, and the
full-support search through length seven. Section 1's cubic carrier and resulting bound have been verified in
Lean; section 2's full-support obstruction remains independently
reviewed mathematical reasoning and exact external arithmetic, not a
Lean theorem. The broader November note has not been available for
direct comparison in this session.

## 1. Preserve the greatest prime factor in cubic amplification

Let [n,x] be a positive block of length k>=9, let P>41 be the greatest
prime factor of its product, and choose a carrier c in [n,x] with P|c.
For positive integers s,d we have the polynomial identity

    (s+d)^2(s+4d) - s(s+3d)^2 = 4 d^3.

We choose s>=n, d in {1,2}, s+4d<=x, requiring c in
{s,s+d,s+3d,s+4d} and 4d^3|s(s+3d)^2.

* If c is not 2 mod 4: choose d=1, s=c if c+4<=x, and s=c-4
  otherwise. One of these placements is possible since k>=9.
  Here s is odd or divisible by 4, implying 4|s(s+3)^2.
* If c is 2 mod 4 and is not an endpoint: choose d=1, s=c-1
  if c+3<=x, and s=c-3 otherwise. The latter placement is
  possible since c<x and k>=9. Both choices make s odd.
* If c is 2 mod 4 and is an endpoint: choose d=2, s=c if c=n
  and s=c-8 otherwise. Then s=2 mod 4. Writing s=2a with a odd
  gives s(s+6)^2=8a(a+3)^2, divisible by 32.

Put M=s(s+3d)^2/(4d^3). By the identity,
M+1=(s+d)^2(s+4d)/(4d^3). Both integers are positive and P-smooth.
Since P>41, it survives division by the power of two 4d^3; the
selected carrier ensures P divides M(M+1). Thus GPF(M(M+1))=P
and exactly the existing R13 hypothesis applies:

    3 log n <= log M + log(4d^3) <= H(P)+log 32,
    H(P)=(67/20)P^(2/3)-27/2.

For an all-composite prime-complete block, Bertrand x<2n and the
prime-complete mass bound give

    theta(P) <= (k/3)(H(P)+8 log 2).

Using the already-verified theta(P)>=(2/5)P for P>=4096
and -27/2+8 log 2<0 gives P^(1/3)<(67/24)k. For P<4096
(including the P<=41 case), the same bound follows from k>=9.

    13824 P < 300763 k^3.

This is the cubic-strength counterpart of the verified quadratic
bound, with no appeal to a maximum smooth-pair catalogue.
The theorem `pc_G_cubic_cube_bound_of_R13` was kernel-verified at
`b43893111b5e40d5aee3914e239692794397c7df` in
[run 50107029233](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50107029233)
and [PR run 50107040488](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50107040488),
including a successful replay and strict audit of all 28 declarations. It does not
remove unbounded k. For k=6..8 Claude's odd-start cubic argument
can have a transformed GPF Q<=41. The reported maximum 41-smooth
pair start A002072(13)=63927525375 would then imply
n^3<=4*63927525375, hence n<=6347. This numerical catalogue needs
its own evidence if it is used in a kernel theorem; A141399 closure
alone only bounds prime-complete pairs.

## 2. Full-support polynomial constant-difference identities stop at four

The statement here is limited to the following identity class.
Let A(t), B(t) be nonconstant products of positive powers of t+i,
with i in {0,...,k-1}, such that their combined support uses all
k positions. Suppose A-B is a nonzero constant.
Then there are no such identities for k>=5.
The same argument allows a common nonzero leading scalar.

### Reduction to bounded signed coefficients

A and B have equal degree D, and no shared root.
Both are real-rooted, and A'=B'. Each of their root
multiplicities is at most two: if r is a root of A of
multiplicity >=3, A'(r)=A''(r)=0, hence B'(r)=B''(r)=0, but
B(r) is nonzero. Away from B's roots,

    (B'/B)'(t) = -sum_i e_i/(t+i)^2 < 0,

where e_i are the positive multiplicities, so at r with B'(r)=0,
B''(r)/B(r)<0, a contradiction. Interchange A and B for the
other multiplicities.

Write w_i for the exponent of t+i in A minus that in B.
Full support and disjointness imply w_i in {-2,-1,1,2}.
The total positive and total negative absolute weights are each D;
hence 2D>=k and D>=m=ceil(k/2).

Equality of all coefficients except the constant, after dividing
out any common leading scalar, implies equality of the first D-1
power sums by Newton's identities. With equality of degrees, this is

    sum_i w_i i^j = 0   (0<=j<D).

In particular W(z)=sum_i w_i z^i is divisible by (1-z)^m:
its first m derivatives at z=1 vanish, since the falling factorials
are polynomials in i of degrees 0 through m-1.

### Analytic exclusion for k>=24

Let T_r be the Chebyshev polynomial of the first kind, and define

    F(t)=T_(m-1)((k-2t)/(k-2)).

By the moment equations sum_i w_i F(i)=0. But |F(i)|<=1 for
1<=i<=k-1, because those arguments lie in [-1,1].
Since |w_0|>=1 and |w_i|<=2, this would imply F(0)<=2(k-1).

Put u=k-1>=23. Using T_r(cosh v)=cosh(rv) and
arcosh(k/(k-2))=2 atanh(1/sqrt(u))>=2/sqrt(u), we have

    F(0)>=cosh(y),   y=(u-1)/sqrt(u),

since m-1 >= (k-2)/2.
Here y^2=u-2+1/u >= (21/23)u.
The positive terms of the cosh series imply

    cosh(y) >= sum_{j=1}^4 y^(2j)/(2j)!
            >= (u/23) sum_{j=1}^4 21^j/(2j)!
             = (u/23) * (29799/640) > 2u.

Contradiction. This excludes every k>=24, not just a large
finite range.

### Exact finite exclusion for 5<=k<=23

For each k set m=ceil(k/2), r=k-m. Because W/(1-z)^m
has degree <=r-1, its coefficients of degree >=r are zero.
Using the expansion of (1-z)^(-m), the first r coefficients
w_0,...,w_(r-1) uniquely determine all remaining ones by

    w_j = -sum_{i<j} binom(m+j-i-1,j-i) w_i   (r<=j<k).

Enumerate the first r entries in {-2,-1,1,2}, with w_0>0
by swapping A and B if necessary. As a safe optimization, a
partial choice can be rejected when the absolute partial sum
for w_r exceeds two plus the maximum possible remaining sum.
Reject when any derived coefficient is outside the allowed set.
Then test the original degree D moment equations, not just the
first m equations.

Run:

    python3 benchmarks/track0_full_support_identity_audit.py

The only sequences satisfying the first m moment equations
for 5<=k<=23 (up to sign) are the two at k=6:

    [1,-2,1,-1,2,-1]
    [1,-1,-2,2,1,-1]

Each has D=4 and its third moment is nonzero (-18 and -24).
Thus neither gives an identity. The length-three and
length-four checks recover the familiar identities.

In combination, the analytic argument and exact finite check
exclude all k>=5 for this identity class. Claude has independently
reviewed the analytic proof and performed a separate meet-in-the-middle
finite search; Lean formalization remains pending. This does NOT exclude partial-support
identities, rational-function reductions, or any other method of
producing a consecutive pair; in particular it does not prove
the desired long-block Track 0 theorem.

## 3. Implications for research priorities

The new identity obstruction clarifies why the elementary
length-three and length-four reductions cannot simply be
extended with full coverage. Partial support remains a viable
amplification direction, and the cubic carrier construction
handles the R13 cutoff issue without a new conjecture for
k>=9. A growing-degree identity family or some different
argument is still needed for the middle range. Separately,
PR #54 gives a provisional factorial-specific closure route
using valuations; it does not depend on the identity obstruction.

## 4. Independent review (17 December 2026)

Claude independently confirmed both written arguments, using a residue/window
search for k=5..15 and n modulo 32, and a meet-in-the-middle signed-moment
search through k=23. The results agree, including the two weaker k=6
patterns and their rejection at actual degree four. Claude also checked
the Chebyshev argument for all k>=24. This independent review is reported
by Ken, not a new kernel certificate. The cubic Lean formalization subsequently passed build, replay, and
strict axiom verification at `b438931`. Claude reviewed its exact
statement, assumptions, small-GPF case, and proof structure and
confirmed the earlier quadratic theorems are unchanged.

The existing Pell source was checked in response to Claude's question:
`OrderBoundAt` explicitly requires primeComplete r m, and the
`import_pell_certificates.py` mask check requires D*Q to equal the full
primorial. Thus the generated coverage does not establish the maximum
of all 41-smooth pairs. For example the reported maximum pair uses
3^3*5^3*7^7*23 and 2^13*11^4*13*41, missing five primes through 41.
Claude's initial suggestion of already-complete smooth-pair coverage
was incorrect. GPT-6 developed and ran the additional partial-support
divisor check; this is not needed by the cubic theorem at k>=9.

The follow-up [smooth-pair reuse audit](TRACK0_SMOOTH13_REUSE.md)
recovers both A002071(13)=869 and A002072(13)=63927525375 using the
existing order-13 witnesses and no new Pell computation. This is exact
external computation, not a Lean certificate of that catalogue.
