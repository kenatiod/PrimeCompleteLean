# Monotone effective x1z tail

Ken Clements, Claude and ChatGPT collaboration, December 2026.
The normalized upper envelope is C*p^(1/kappa-1)+max(B+log 2,0)/p.
For kappa >= 1 and C >= 0 this is nonincreasing on positive p, even
when B+log 2 is negative. If theta(p)/p >= c-epsilon(p), and epsilon
is nonincreasing beyond q>0, a strict separation at q suffices for
the whole tail. The general theorem allows an explicit external
Chebyshev estimate as a parameter.

The unconditional Mathlib specialization uses theta_ge on natural
numbers and the explicit error log(p)/p + log(2)/p +
2*log(p)/sqrt(p). It replaces log(p+1) by log(p)+log(2), valid
for p>=1. Mathlib proves monotonicity of log(p)/p from exp(1)
and log(p)/sqrt(p) from exp(2). The resulting bound is slightly
weaker than the original theta_ge but needs no Rosser–Schoenfeld
hypothesis. The positive constant c is log(2), approached from below.

The closure interface separates the existing finite Wall, certified
lower bounds L(r) <= A118478(r), finite exact-theta comparisons, and
the analytic tail. The finite comparisons and the cutoff test are
still explicit obligations, not computed or claimed by this module.
No numerical A118478 values or effective x1z constants are asserted.
The final theorem takes the existing small-order and catalogue
certificate interface. All new proofs are included in the root
axiom audit with no native computation permitted.

For the Rosser–Schoenfeld specialization the published starting
ranges must be preserved: alpha=1 at x>=41 and alpha=1/2 at x>=563,
in theta(x)>x*(1-alpha/log(x)). These are not used as premises
of the Mathlib-based closure theorem.
