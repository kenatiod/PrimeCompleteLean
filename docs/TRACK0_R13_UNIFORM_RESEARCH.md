# Track 0: the remaining uniform exclusion and a factorial-specific route

Research note, not a Lean proof of the universal long-block exclusion.
The machine-checked foundation is the separate R13VariableLength module
(verification run 50107029233, proof commit b43893111b5e40d5aee3914e239692794397c7df; all 28 declarations pass the strict audit).
The mathematical arguments and executable external audits below need
independent review and formalization before they can be advertised as
kernel-verified results.

## 1. General prime-complete composite blocks

Write n for the start, k>=5 for the length, x=n+k-1 for the endpoint,
N for the product, P for its greatest prime factor, q for the next prime
after n and theta for the first Chebyshev function. The sharpened R13
bound is 4096 P < 300763 k^3 for k>=5, and the verified cubic
amplification improves it to 13824 P < 300763 k^3 for k>=9.
Sylvester–Schur gives k<P, which is
compatible with this inequality for arbitrarily large k. Finiteness
for each fixed k does not mean finiteness over all k.

Let T be the least prime having no multiple in [n,q-1]. Starting at
u=n+4, let G be the greatest prime factor of [n,u]. If G>=T, any
prime-complete extension must include a multiple of T, hence cross q.
If G<T, the endpoint must be at least
R=max(u,max_{p prime, p<=G} p ceil(n/p)). This remains inside the
gap; repeat with the new G. If R=u, the interval is prime-complete.
The procedure is complete for that start because every possible
prime-complete extension must contain each forced prefix.

The exact external diagnostic (not kernel replay) can be reproduced:

    c++ -O3 -std=c++17 benchmarks/track0_gap_diagnostic.cpp -o gap-audit
    ./gap-audit 100000000
    ./gap-audit 1000000000

The latter requires roughly 4–5 GB memory for the greatest-prime-factor
sieve. Observed counts, inclusive upper bounds on starts:

| Upper bound n | Eligible starts | Cross on first step | Cross on second | Later or fixed point |
| ---: | ---: | ---: | ---: | ---: |
| 100,000,000 | 72,953,925 | 72,953,924 | 1 | 0 |
| 1,000,000,000 | 759,460,534 | 759,460,533 | 1 | 0 |

The sole second-step case in both scans is n=1330, q=1361.
At 10^9 the basic cube test alone excludes 606,500,139 eligible
starts and the improved quadratic cube test excludes 679,974,964.
These tests are sufficient conditions, not necessary ones.
The empirical crossing diagnostic is unconditional within its finite
range. It is not a proof for larger starts.

A potential direction is higher-degree constant-difference identities.
If a candidate yields consecutive integers M,M+1 with
41<Q=GPF(M(M+1))<=P and log M >= d(k) log x, then
theta(P)<=k H(P)/d(k), where H(P)=(67/20)P^(2/3)-27/2.
For P>=16384 the verified theta(P)>=P/2 gives
d(k)<(67/10) k/P^(1/3)<(67/10) k^(2/3).
A uniform construction beating this amplification threshold would
rule out that region. No such family of identities has been established;
smaller P and transformed pairs below the R13 cutoff also need handling.

## 2. A separate theorem for products of factorials

Consider the more restrictive equation

    N = product_{i=1}^r (b_i!),   2<=b_i<=a,   max b_i=a,
    n>a,   k>=5.

Factors 0!,1! can be omitted. Each block integer is composite (no
prime greater than a can occur); the product is prime-complete and
P is the largest prime <=a. Set L=log a, B=log_2 x.
All logarithms other than log_2 are natural.

For a>=43 we can use the quadratic R13 bound and Bertrand:

    log x <= (67/40) P^(2/3) -27/4 +(3/2)log 2
          < (67/40) a^(2/3).

Let v_2 denote exponent of 2. Counting multiples of 2^j gives

    v_2(N) <= k + floor(B) <= k+B.

Indeed each count is <= k/2^j+1, and only floor(B) powers contribute.
Legendre's formula gives

    v_2(a!) = a - s_2(a) >= a - 1 - log_2 a.

So k+B >= a-1-log_2 a.

For a>=2^18 and every 2<=t<=a, the following convenient bound holds:

    log(t!) <= v_2(t!) (log a - 1/2).                       (1)

Proof of (1): t=2,3 directly. For 4<=t<128,
v_2(t!)>=floor(t/2)+floor(t/4)>=t/2, so the ratio is
<=2 log t<14 log 2<=log a-1/2. For t>=128 set
l=log t, T=t^(1/3), D=1+l/log 2<=1+1.5l.
We have l<=T: at t=128 this follows from log 2<0.7 and
128^(1/3)>5, and t^(1/3)-log t is increasing for t>=27.
By the upper integral estimate log(t!)<=t*l-t+1+l and the
Legendre lower bound v_2(t!)>=t-D, it suffices that

    t/2 >= 1+l+D(l-1/2).

The right side is <=1+2l+1.5l^2<=1+2T+1.5T^2<=2T^2<=t/2
since T>=5. This proves (1) with log t in place of log a, hence
also with log a.

Summing (1) and using n>a yields

    k L < log N <= (L-1/2) v_2(N) <= (L-1/2)(k+B),

so k+B<2BL. Consequently

    a - 1 - log_2 a < (67/(20 log 2)) a^(2/3) log a.

After dividing by a, the left side increases and the right side
decreases for a>=2^18. At a=2^18 the left side is
1-19/262144 and the right side is 1206/1280. Contradiction.

Thus under R13 alone, every solution of the displayed
factorial-product equation with k>=5 has a<262144. This is a
factorial-specific bound, not a bound for arbitrary prime-complete blocks.
Sylvester–Schur gives k<P<=a, and Størmer applied to the first pair
gives finiteness of the starts for this bounded set of primes. For
each fixed block, there are only finitely many multisets of factorials
>=2 dividing its product. This gives conditional finiteness, not
complete exclusion for factorial multisets.

## 3. Single factorial: a concrete exclusion route for a! b! = c!

For a<=b<c, put n=b+1, k=c-b and N=c!/b!=a!.
Then n>a and N is exactly the product in the previous section
with r=1. For k>=5 and a>=2^14, we have

    (a - 1 - log_2 a - B) L <= k L < log(a!)
                            <= a L - a + 1 + L.

The integral upper estimate is obtained by integrating log from 1
to a and adding log a. Rearranging and applying the same R13 endpoint
bound gives

    1-(1+L)/a < (1+log_2 a)L/a
                 +(67/(40 log 2)) L/a^(1/3).

For a>=2^14 the left side increases and the two terms on the right
decrease (differentiate the functions of log a).
At 2^14 the left side exceeds 1-10.8/16384; the right side is
less than 15*9.8/16384 + 67*14/(40*25) < 0.947.
Here log 2<0.7 and (2^14)^(1/3)>25. Contradiction.

This proves, subject to R13 and review of the paper argument,
that any such solution must have 2<=a<16384. No additional
conjecture or explicit prime-gap conjecture is used.

The remaining finite search is exact, with no floating-point exclusion.
Let F=a!, v=a-s_2(a), f=floor(log_2 F). Sylvester–Schur gives
5<=k<P. For P>41, the quadratic R13 endpoint bound implies

    log_2 x < (67*10000/(40*6931)) ceil_cuberoot(P^2) - 8.

This uses 0.6931<log 2<0.7; both bounds follow, for example,
by summing the positive series
log 2 = 2 sum_{j>=0} (1/3)^(2j+1)/(2j+1), using terms j=0..4
for the lower bound and a geometric tail estimate for the upper.
Thus with B0=floor(67*10000*ceil_cuberoot(P^2)/(40*6931))-8,
v<=k+B0 and f<k(B0+1). This imposes k>=v-B0 and
k>=floor(f/(B0+1))+1. For P<=41 no R13 filter is applied.

For all a, n^k<=F and x<2n give floor(log_2 x)<=1+floor(f/k).
Hence k+1+floor(f/k)>=v, or k(k+1-v)+f>=0, exactly. The
quadratic's integer superlevel set is found by bisection on each
side of its minimum. Reject lengths with
product_{j=1}^k(a+j)>F; as this lower product grows with k, all
larger lengths in the same interval can be rejected as well.
The remaining monotone integer product equation is checked by
bisection, starting at n=a (out of domain) and upper endpoint
2^(floor(f/k)+1), whose product exceeds F.

Reproduce the audit:

    python3 benchmarks/track0_single_factorial_audit.py

Observed final counts:
    lengths after R13 and Sylvester–Schur: 15,210,987
    lengths after valuation bound:           209,286
    lengths after lower product test:             69
    monotone exact root searches:                 69
    solutions:                                    0

This is an external exact-arithmetic computation. Together with the
mathematical argument above, it gives a candidate conditional exclusion
of the long-block region of a! b! = c!, pending independent review.
It is not a kernel certificate, does not cover k<5, and cannot be
used to claim the general prime-complete composite-block conjecture.
