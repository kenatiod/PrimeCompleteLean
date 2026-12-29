# Level 37 and the unrestricted maximum

Ken Clements and ChatGPT, 29 December 2026. Research log, partial computation.

The candidate for A002072(37) is W = 27129807647978258459761875.
The unconditional claim here is a lower bound. No exhaustive 157-smooth maximum is claimed.

## Explicit witness

    W   = 3^4 5^4 7 17 41 47 53^2 71 97^2 103 107 113
    W+1 = 2^2 13 23^2 31 43 59 67 73 89^2 101 137 149 157
    W(W+1) = 32819919280499052728394621947239 * 4735632150^2

Level37.lean encodes smoothness as divisibility by a power of the displayed primorial.
The file gives a witness, the numerical Pell identity, a non-hit crossing lemma,
and maximum_of_sweep with three explicit assumptions. Its sweep premise is an
upper-tail exclusion, not a kernel replay. No Lean build is claimed here.

## External finite inputs

Michael M. Ross, [Minimal Repair of Largest Prime Factors in Short Blocks](https://doi.org/10.5281/zenodo.24807959), [supplement](https://doi.org/10.5281/zenodo.24808820).
All source paths below use revision 38d25956721e325531911ffccbaffc0cc9fa12ae.

* [Algorithm A and Algorithm B](https://github.com/michaelmross/grimm-minimal-repair/tree/38d25956721e325531911ffccbaffc0cc9fa12ae/shortblock/extension)
* [199-smooth height result](https://github.com/michaelmross/grimm-minimal-repair/blob/38d25956721e325531911ffccbaffc0cc9fa12ae/shortblock/extension/results/certificates/height_199.txt)
* [Reference hashes](https://github.com/michaelmross/grimm-minimal-repair/blob/38d25956721e325531911ffccbaffc0cc9fa12ae/shortblock/extension/data/SHA256SUMS)

The sorted 151-smooth subset reconstructed from the project data has 86,125 starts,
largest 124225935845233319439173, and reproduces Ross's SHA-256 digest
d0d7204f1968c3aa7bfd470b9247cbfe74d5ee20be964a7f572d534ca4f499fa.
The bound used here is Ross's reported m < 2^690 for 199-smooth neighbors,
hence also for 157-smooth neighbors. We checked the pinned result file and did
not independently reproduce its proof. Thus X = 2m+1 < 2^691. The sweep
uses the conservative X < 2^692. Only odd X counts for this question.

## Known parameters and their powers

Write m(m+1) = D z^2 with D squarefree. D > 1 since the product is strictly
between two consecutive squares. The pair gives X^2-DY^2=1 with X=2m+1,
Y=2z. Conversely an odd X>1 has even Y since D is squarefree.
Let the least norm-one integral unit with odd real part be u=x+y sqrt(D).
It is the ordinary fundamental solution if that has odd real part, otherwise
its square. In fact the real parts satisfy X_(k+1)=2X_1 X_k-X_(k-1).
Modulo 2 this gives odd real parts at all indices in the first case and
precisely the even indices in the second. All odd-real-part solutions are
therefore positive powers of u.

**Divisibility descent.** Put V_0=0, V_1=1 and V_(k+1)=2x V_k-V_(k-1).
The coefficient in u^k is y V_k. For m_k=(X_k-1)/2 this yields

    m_k(m_k+1) = m_1(m_1+1) V_k^2.

Any smooth descendant requires a smooth least odd start. For a known smooth
start the descendant is smooth exactly when V_k is. The recurrence increases
in real part, so a finite stop at the height bound is rigorous given Ross's input.

The 100,082 known starts through 157 have 98,309 distinct D. For each D an
independent integer continued fraction confirmed the smallest listed start
is the least odd start. Exhausting all higher powers of the listed starts
up to X < 2^691 gave 1,773 distinct smooth descendants. Every one was already
listed. Exactly 143 have largest prime 157. Their largest start is
1998670827994089600. The search over known D needs no assumption that the
old archive was exhaustive. It uses the external height bound.

**Consequence.** Any additional 157-smooth pair must come from an unlisted
D whose least odd start is itself unlisted and smooth. Accepting Ross's
151-smooth completeness, the least odd start must also contain 157 in its
product. It does not follow that 157 divides D. The exact-level list has
13,035 odd and 922 even positive valuations at 157.

If the previous capped enumeration is additionally complete below P45,
the new least odd start m_1 must have m_1(m_1+1) >= P45. Then X_1 > 2^132
(using 4 P45 > 2^264). Since X_k >= X_1^k by the binomial expansion,
k <= 5 under the Ross bound. This does not remove the first power.

## What still has to run

For all 2^37 - 1 nonempty subsets of the first 37 primes take D equal to
their product. Ross's continued fraction code tests the fundamental solution
and powers under the cap or proves the fundamental unit exceeds it. Even X
records are incidental and carry no completeness claim here. The 17 low
mask bits specify chunks. Eight consecutive chunks form part i, given by
(mask >> 3) modulo 16384. Thus part 0 covers 2^23 - 1 kernels and every other
part covers 2^23. A completed run requires every part, correct counts, valid
records and comparison against known starts. This is a computational proof
protocol assuming correct implementation, not a proof from output counts alone.
