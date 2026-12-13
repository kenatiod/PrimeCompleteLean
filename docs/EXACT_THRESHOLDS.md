# Exact binary thresholds

For kappa = 3/2, C=a/20, B=b/10 (a natural, b signed integer),
set D=6931*n-1000*b. Check n>0, D>=0, and
(500*a)^3*p^2 <= D^3. The pinned Mathlib theorem
Real.log_two_gt_d9 implies 6931/10000 < log 2.
Cubing and positive scaling then give the strict envelope inequality
F(p) < log(2^n). Equality in the integer cube test is safe because
the log lower bound is strict and n>0.

Primary candidate a=67, b=-135; endpoint arithmetic only:
| start | end | endpoint prime | exponent n | estimated nodes |
|---:|---:|---:|---:|---:|
| 20 | 21 | 73 | 65 | 8190 |
| 22 | 23 | 83 | 73 | 16382 |
| 24 | 26 | 101 | 86 | 65534 |
| 27 | 29 | 109 | 91 | 65534 |
| 30 | 34 | 139 | 111 | 524286 |
| 35 | 38 | 163 | 125 | 1048574 |
| 39 | 44 | 193 | 142 | 4194302 |
| 45 | 50 | 229 | 162 | 16777214 |
| 51 | 58 | 271 | 183 | 67108862 |

The endpoint primes are checked through Nat.count and Nat.nth_count.
The numeric comparisons use norm_num, not native_decide.
The block theorem still requires 2^n < A118478(s) from the future
CRT exclusion checker. No numerical exclusion or effective x1z
hypothesis is asserted. CI is required before claiming certification.
