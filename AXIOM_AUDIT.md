# Axiom audit policy

Both pinned Lake packages are built and their headline theorems are audited
in a separate Lean invocation, even when compiled modules are cached.
The standalone files are `PrimeComplete/AxiomAudit.lean` and
`Track1XYZ/AxiomAudit.lean`. They use fully qualified names and
`#print axioms`, which reports transitive dependencies.

The independent expected-theorem manifest is `scripts/axiom_policy.json`.
The gate fails if a report is missing, duplicated, unrecognized, malformed,
or contains an unapproved dependency. Python unit tests exercise positive
and negative cases. Both workflows retain the raw log and JSON report as
CI artifacts.

## Trust policy

- Symbolic theorems: only `propext`, `Classical.choice`, and `Quot.sound`.
  Any subset, including no axioms, is fine.
- Named finite certificates and their explicit consumers: the same standard
  axioms, plus generated native-decision axioms from the specific source
  declarations listed in the manifest. The allowed generated-name suffix
  matches our pinned Lean version. Each actual axiom is recorded verbatim.
  An unexpected or missing native dependency fails the audit; changes must
  be reviewed. Neither arbitrary project axioms nor `Lean.ofReduceBool`
  are globally permitted.
- `sorryAx`: always forbidden. A failed Lean invocation also fails the
  workflow through shell pipefail.

Explicit hypothesis parameters (wall, terminal bound, xyz, forced exclusion,
Sylvester–Schur) are not axioms. Audit success does not discharge them.
Likewise a native-decision certificate is not kernel-only verification.
This gate checks the named headline declarations and their transitive
dependencies, not every declaration in Mathlib or every unused project
definition. It does not establish mathematical adequacy of theorem statements.

## Reproduce locally

From the repository root:

```sh
python3 -m unittest discover -s scripts -p 'test_check_axioms.py'
lake build
lake env lean PrimeComplete/AxiomAudit.lean > axiom-root.log
python3 scripts/check_axioms.py root axiom-root.log --report axiom-root.json
cd Track1XYZ
lake build
lake env lean AxiomAudit.lean > axiom-xyz.log
python3 ../scripts/check_axioms.py xyz axiom-xyz.log --report axiom-xyz.json
```

For new headline theorems, add a fully qualified audit command and an
independent manifest entry. Any new computational trust exception needs
an explicit review of the proof source and the resulting audit.
