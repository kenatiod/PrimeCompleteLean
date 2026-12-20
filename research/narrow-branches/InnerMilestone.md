# The six-omission inner census, 20 December 2026

This records the completed replay after the pilot described in the earlier
checker notes. It supersedes the pilot's progress counts.

**Lean has checked the ceiling for every one of the 609,739 listed parameters.**
For each listed d and all natural m,z, if m is positive, m(m+1)=dz²,
the product is supported on the 43 primes through 191 and at most five
distinct primes above 3 divide it, then m ≤ 25,632,980,991.

Each [batch proof](../inner-cert/InnerBlock.lean) uses a positive odd-X
Pell witness. The witness need not be fundamental. A factor walk retains
every possible odd-base ordinate, and the proof scans 96 powers per
retained ordinate. The normalized exponent uses the first odd-X base.
The specialized [Carmichael theorem](../../PrimeComplete/Track2/CarmichaelPell.lean)
applies to every index greater than one under these hypotheses.
The direct power scan needs no table of numerically computed ranks.

| Evidence | Scope |
| --- | --- |
| [Pilot and controls](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50672614935) | 256 parameters, including both extreme rows, negative controls and a nonminimal witness |
| [Full replay](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50673073774) at aed108d | 16 successful jobs, 725 modules, 76,435 audited batch theorems, 54,927,251 divisor leaves |
| [Family reduction](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/50673970706) at 93fa3dd | Specialization to levels 24–43 assuming RowsCover |
| [Table audit](../inner-coverage/join.py) | Independent generation of the parameter set and comparison with every generated batch statement outside Lean |

The [manifest](../census-replay/manifest) pins the exact 707,196,917 bytes
of generated sources through individual SHA-256 digests. The workflow
regenerates the sources, invokes Lean in separate processes, checks the
batch declaration names and permits only propext, Classical.choice and
Quot.sound. A separate extraction of the CHECKED lines from the 16 job
logs matched the local manifest. The generated sources are reproducible
from the [generator](../inner-cert/README.md) and [replay](../census-replay/README.md).

**Formal boundary.** The conclusion [six_of_rows](../inner-coverage/SixSelection.lean)
still takes RowsCover. Its quantifier ranges over selected sets of primes.
The concrete batch theorems quantify over lists of d. The ordered comparison
between those two descriptions currently runs in Python. The remaining
formal task is to prove coverage of the selected products and compose
the batch proofs into RowsCover in Lean. No end-to-end Lean exclusion,
Comparator check or independent kernel replay is claimed. The mathematical
exclusion is computer-assisted. The separate four-eligible-prime statement
and the analytic tail are outside this verification.

Ken Clements directed the research. GPT-6 implemented the checker,
generation and replay. Claude independently enumerated the inner starts
and reviewed the reduction and indexing. That earlier comparison of
8,580 starts is distinct from the new proof of an upper bound.
