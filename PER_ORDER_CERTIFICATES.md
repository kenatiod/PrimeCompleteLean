# Per-order certificate verification

The required milestone is orders 1–13, 16,369 rows. Orders 14–18
(507,899 more rows) are optional. No higher-order data is required to
start the order-13 verification.

The per-order architecture follows Ken Clements's draft, with a
chunk-level extension. Each chunk checks both arithmetic row validity
and equality of its actual parameter list to the explicit identifier
list. The parameter-bound theorem retains only the latter list.
The order module combines these results and checks coverage of its
entire required parameterSpace independently. The assembly of all orders
uses ordinary theorem application. No wall or no-reentry hypothesis is
needed for the finite certification itself.

## Reproduce from the LC Solver archive

From the PrimeCompleteLean root, using LC_Solver commit
`0999c433fbb2649b2b499dc25279eb69cbe5a2f3`:

```sh
python3 scripts/import_pell_certificates.py --archive /path/to/LC_Solver/Certificates_v7 --max-order 13
lake build +PrimeComplete.Certificates.Generated.Through13.All
set -o pipefail
lake env lean PrimeComplete/Certificates/Generated/Through13/Audit.lean 2>&1 | tee axiom-order13.log
python3 scripts/check_axioms.py root axiom-order13.log --policy PrimeComplete/Certificates/Generated/Through13/axiom_policy.json --report axiom-order13.json
```

The importer requires every shard through the requested order, checks
metadata and SHA-256, rejects incomplete/corrupted data, and never
overwrites an existing generated directory. The full order-18 summary is
not required. Default one input shard per Lean module; change with
--group-shards to trade off parallelism and module overhead. For default
v7 shard size 64 this creates 260 chunks through order 13.

The generated All.lean contains all_orders : OrderBound 13 633555
and smallOrderCertificate_proved : SmallOrderCertificate. The generated
audit policy explicitly names every chunk and coverage native decision
and their audited consumers. Review it before accepting the result.
The generated data and audit are separate from the ordinary root policy;
the generated modules are not imported by the ordinary root library.
The production-only OEIS entry point imports them after regeneration. CI exercises the same
importer and assembly on a tiny fixture covering orders 1–2.

The coverage procedure still uses Finset subset checking on the
small parameter identifiers. It may need optimization for the
higher orders. No timing or storage estimate is asserted until
actual order-13 data are tested. If necessary a verified mask-interval
coverage routine can replace it without changing OrderBoundAt.

## Production milestone and conditional closure

Production orders 1–13 passed the Lean build and axiom audit in
[run 47692958790](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47692958790)
at Lean repository commit `79219bca403892e5b808b1377dae3283f8b68ecb`.
The archive is pinned independently in the production workflow.

After generating and building Through13 as above, build and audit the
permanent OEIS entry point:

```sh
lake build +PrimeComplete.OEIS.A141399
set -o pipefail
lake env lean PrimeComplete/OEIS/A141399Audit.lean 2>&1 | tee a141399-axioms.log
python3 scripts/a141399_axiom_policy.py PrimeComplete/Certificates/Generated/Through13/axiom_policy.json a141399-policy.json
python3 scripts/check_axioms.py root a141399-axioms.log --policy a141399-policy.json --report a141399-axioms.json
```

The headline theorem `PrimeComplete.OEIS.A141399_closure_of_wall`
explicitly assumes the Wall inequality for every r > 13 and concludes
exact catalogue equality, cardinality 28, and greatest element 633555.
It does not assume a finite-order bound or the catalogue as a hypothesis.
The policy requires precisely the 260 chunk and 13 coverage native-decision
owners for the terminal bound, plus the existing finite-catalogue owner for
the classification and its corollaries. These are compiled computations,
not kernel-only reductions. No unproved Wall axiom is introduced.
The ordinary root build remains independent of the production archive.
The headline verification passed in [CI #47695213141](https://github.com/kenatiod/PrimeCompleteLean/actions/runs/47695213141). See the [verification record](docs/evidence/README.md).
