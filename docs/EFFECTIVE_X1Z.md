# Effective Track 1 closure

Proposed by Ken Clements and Claude in their December 2026 Track 1 discussion;
Lean implementation by ChatGPT. This is a conditional analytic extension,
separate from production certificate replay.

For positive r let p_r be the r-th prime (zero-based Mathlib nth at r-1).
Assume kappa > 0, C >= 0 and log k <= C P+(k(k+1))^(1/kappa)+B for
every positive k. For sublinear growth in p we additionally need kappa > 1.
The inequality at p_r bounds log A002072(r), even if its maximizing pair
is not prime-complete. If that upper bound is strictly less than
log A118478(r), the Wall at r follows. The finite prefix and the tail
together imply the global Wall and hence, with the verified certificate
interface, exact A141399 closure.

A sufficient primorial-only tail test is
2*(C*p_r^(1/kappa)+B+log 2) < theta(p_(r+1)-1).
The log 2 correction is necessary for this particular proof using
log(A118478(r)+1). The theta value equals log of the order-r primorial.

The stated qualitative X1Z implies existence of some finite constants,
not known numeric values. This module does not assert any effective
constants, Wall values beyond the certified classification, b-file
minimality, binding order of the tail inequalities, explicit Rosser–
Schoenfeld cutoff, or iota_min model estimates. Those require separate
certification. In particular a single inequality at order 38 is not
a substitute for checking all subsequent orders or proving a uniform
tail bound. The kappa=1 case is not logically impossible for every
choice of constants; it lacks automatic sublinear domination.
