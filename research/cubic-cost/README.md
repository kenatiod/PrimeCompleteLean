# Cubic branches, finite evidence and an analytic tail

Research record for Ken Clements, 20 December 2026. The Lean framework is in [CubicSqueeze.lean](../squeeze/CubicSqueeze.lean) at 1e2b77b. The [analytic proof](AnalyticTail.md) uses the real version of Matveev's theorem. The finite results below are computer-assisted and are separate from the Lean proof of the general implication.

## Finite conclusions

Write R_s for the primorial through P = p_s, and D > 1 for a divisor. Cubic means an odd A > 2 and positive B satisfy A² − DB² = 4. For levels 24 through 43 the computation excludes P-smooth pairs m(m+1) = Dz² on cubic branches in either case

- at most six primes omitted from D, counting 2 and 3,
- at most four eligible primes, meaning primes q above 3 through P outside D with (−3D/q) = 1.

All indices are included, with no coverage or height assumption. These are exclusions on a subfamily, not complete levels of A141399. The independent D⁵ height scan is unnecessary here.

Cubic descent gives a positive inner pair k,k+1 with N = 4k(k+1)−3 = De², where k(k+1) and N are P-smooth. Every prime above 3 of the inner product is eligible. Let d be the squarefree part of k(k+1), distinct in role from D. If at most four primes above 3 divide d, enumerate the 451,167 nontrivial products of 2, 3 and up to four of the 41 primes from 5 through 191, with 2 and 3 optional. Allow up to **five** primes above 3 in the full product.

For the first conclusion, D is odd, so at most five primes above 3 can be missing. If five divide d then 3 divides D and D=R_s/(2E) for their product E. The test D ≡ 5 mod 8 and eligibility of all five yields 40,688 level–product rows and 39,643 distinct E. Include d = E, 2E, 3E, 6E for each. The resulting 609,739 parameters give 8,580 inner starts, with largest K = 25,632,980,991. This is a restricted five-prime search. The general squeeze applies because 4(K+1)² ≤ 61# ≤ D. In the second case there are 4,386 starts with at most four primes above 3 in the full product. Of these, 425 also have N supported through 191. Testing the two smoothness conditions and the eligible count at each level rules out all the specified levels. The test has a positive control at s=23 with k=237, D=25069 and m=26792612.

## Measuring the certificate route

Take any positive odd-X integral unit X+Y√d. Split Y=BC, gcd(C,191#)=1. The first odd-X base has second coordinate y₀ dividing Y. If a relevant inner pair exists then y₀ is 191-smooth and divides B. Since d is squarefree and X₀ odd, y₀ is even. Also the primes of d y₀ occur at every later index. Reject any even divisor z of B for which d z contains more than five primes above 3. This test does not lose y₀. Test d z²+1 for squareness on the remaining divisors. For each square use that base through index 96, since the odd-base primitive divisor bound gives n ≤ (191+1)/2. The base y₀ is among those tested if needed. Additional bases only duplicate real solutions. No minimality proof is required.

| Measurement | Result |
|---|---:|
| Parameters | 609,739 |
| Median / maximum Y bits | 733 / 125,251 |
| Bytes for X and Y alone, each rounded to bytes | 271,760,415 |
| Even divisor trials | 39,830,250 |
| After the five-prime budget | 9,986,950 |
| Median / 90th / 99th percentile after budget | 8 / 36 / 120 |
| Worst row before / after budget (different d) | 196,608 / 3,456 |
| Rows with ≤64 tests after budget | 587,869 |
| Smooth Y / budget-compatible bases | 13,572 / 8,015 |
| Powers to test with the uniform bound | 769,440 |
| Recovered starts | 8,580 |

The C++ profiler computes actual first odd-X units and tests all even divisors for comparison. Its minimality sanity assertions are generator checks. The Python reconstruction uses only d and B as arithmetic inputs. The other columns serve as cross-checks. This recovered exactly the prior list (SHA-256 in recovered.sha256). This is a second route through the data, not independent witness generation. Claude subsequently supplied a separately written C++/GMP implementation and its output. The all-height rerun matched. The capped archive is not needed.

## Independent all-height cross-check

On 20 December 2026 Claude reported an independent parameter selection and ordinary-index enumeration. The supplied C++ source takes its parameter list as input. For the replay here we regenerated that input from the subset rule using crosscheck.py. All 609,739 parameters were processed with assertions enabled. The sorted four-column output (k, d, ordinary index, support group) reproduced the supplied file byte for byte. The group counts were 8,318 and 262. We also compared the height-capped archive separately. All 8,580 ordinary triples agree. The shared mathematical inputs are the support reduction, the continued-fraction description of Pell solutions, and the index bound. The archive supplies a consistency check only.

The first filter admits 9,485 ordinary fundamental units by support alone, before testing parity. Exactly 7,731 yield starts at ordinary index one. Of the remaining 1,754, exactly 284 parameters produce an admissible square, leaving 1,470 with no admissible start. Indeed when the first X is even, only even powers can give starts, and the second coordinate of the square divides that of every even power. This explains the 8,015 distinct parameters. There are 308 starts on those 284 parameters where the ordinary index is twice the first-odd-base index. The other 8,272 labels agree. The maximum k occurs at d = 14,647 and ordinary index one.

| Index | Ordinary | First odd base |
|---:|---:|---:|
|1|7731|8015|
|2|730|462|
|3|75|80|
|4|29|15|
|5|3|4|
|6|8|3|
|8|2|0|
|10|2|1|

SHA-256 digests, using numeric order with one trailing newline per row

- Sorted k alone, 483633fa1cd94a79d6beadcacfc549c5a593bcc96a29b89b9f371d8af465ea59
- Sorted four-column output, 717680d63b1a146362d8684d94dfc2d55294219d764f92844c979a3499bd9186
- Regenerated input, c9a4d3785e126779c7bd3fa1441f9d4e336ec01cd7fc69a40199866c6b32d6d5
- Supplied C++ source, b8afc87626f26b24383850a662c5c82a6a006ad25aa75ee604e55946b4b9a9c8

For reviewers with Claude's supplied files, run the following after generating recovered as described below. The third-party files are external inputs. The optional final argument to compare is the merged archive ZIP.

```bash
python3 crosscheck.py generate
g++ -O3 cubic_inner_enum_claude.cpp -lgmp -o independent
./independent parameters output stats
LC_ALL=C sort -n output > sorted
cmp sorted cubic_inner_starts_claude.txt
python3 crosscheck.py compare recovered sorted
```

This confirms the computer-assisted result. The full census remains outside the Lean proof.

## Reproduction and trust boundary

Use 64-bit Linux, g++ with OpenMP, GMP/GMPXX, Python 3 and the Lean version in challenge/lean-toolchain. In a scratch copy of this directory run bash replay.sh with that toolchain selected. It generates sets, newrows and sample and checks their hashes. In newrows the columns are d, period, X bits, Y bits, B, even divisor count, square count, budget-compatible square count and budgeted trial count. The Lean pilot checks 256 deterministic rows (every 2,401st sorted parameter starting at zero plus two stress cases). Each checks X > 1, Y > 0, odd X, the Pell equation, Y=BC and a modular inverse of C modulo 191#. B need not be certified smooth for the divisibility argument. In [run 50665373268](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50665373268) Lean took 2.59 seconds with peak RSS 496,968 KiB for the sample. All sixteen chunk theorems used no axioms. This is not a runtime estimate for the full enumeration.

The replay also invokes the following checks. For the reconstruction run python3 from_caps.py followed by sha256sum -c recovered.sha256 and python3 eligible.py. For the analytic constants run python3 constants.py. The sample does not certify the parameter partition, the remaining witnesses, the divisor enumeration, the powers, or the final lists. No Comparator or independent kernel check has been performed on these additions.

## Where the unit argument stops

For squarefree d, an algebraic integer of the quadratic field has the form (a+b√d)/2. Outside the integral-coordinate order, a,b are odd. A unit of norm +1 of this form already supplies a cubic witness after taking signs and conjugates. If its norm is −1, its square has odd trace a²+2 and supplies such a witness as well. Thus on a non-cubic branch all units have integral coordinates. A positive real proper unit root of the fundamental positive norm-one unit must then have norm −1 and exponent two, by minimality of the norm-one unit. Writing it as x+y√d gives m=x². This leaves a square-side channel, without the cubic support restriction. The argument rules out another root of this kind. It does not rule out other kinds of descent.
