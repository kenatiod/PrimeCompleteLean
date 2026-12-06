#!/usr/bin/env python3
"""Derive the explicit headline axiom policy from the reviewed input policies."""
import json
from pathlib import Path
import sys

generated = json.loads(Path(sys.argv[1]).read_text())
root = json.loads(Path("scripts/axiom_policy.json").read_text())
prefix = "PrimeComplete.PellCertificate.Compact.Generated.Through13."
small = generated["packages"]["root"][prefix + "smallOrderCertificate_proved"]
catalogue = root["packages"]["root"]["PrimeComplete.Track0.finite_pair_catalogue"]
# Fail closed if the production configuration or existing catalogue trust changes.
expected = []
for r in range(1, 14):
    p = prefix + f"Order{r:02d}."
    expected.extend(p + f"Chunk{i:04d}.check" for i in range(1, ((1 << r) - 1 + 63)//64 + 1))
    expected.append(p + "coverage")
if len(small) != len(expected) or set(small) != set(expected):
    raise SystemExit("unexpected finite-order native owners")
if catalogue != ["PrimeComplete.Track0.finite_pair_catalogue"]:
    raise SystemExit("unexpected catalogue native owners")
names = ["A141399_terminal_bound","A141399_classification","A141399_eq_catalogue","A141399_card","A141399_greatest","A141399_closure_of_wall"]
policy = {"standard_axioms": root["standard_axioms"], "packages": {"root": {
    "PrimeComplete.OEIS." + name: small if i == 0 else small + catalogue
    for i, name in enumerate(names)
}}}
Path(sys.argv[2]).write_text(json.dumps(policy, indent=2) + "\n")
