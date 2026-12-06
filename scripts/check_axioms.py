#!/usr/bin/env python3
"""Fail-closed check of Lean's transitive #print axioms reports."""
import argparse
import json
import re
from pathlib import Path

RECORD = re.compile(
    r"'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)
NATIVE_SUFFIX = r"\._native\.native_decide\.ax_[0-9]+_[0-9]+"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def check(log, expected):
    """Return report and errors. Native allowances are theorem-specific."""
    errors = []
    found = {}
    if re.search(r"\bsorryAx\b", log):
        errors.append("forbidden sorryAx in audit output")
    for match in RECORD.finditer(log):
        name, body = match.groups()
        if name in found:
            errors.append(f"duplicate audit: {name}")
            continue
        axioms = [] if not body else [a.strip() for a in body.split(",")]
        if any(not a for a in axioms) or len(axioms) != len(set(axioms)):
            errors.append(f"malformed dependency list: {name}")
        found[name] = axioms
    for name in sorted(expected.keys() - found.keys()):
        errors.append(f"missing audit: {name}")
    for name in sorted(found.keys() - expected.keys()):
        errors.append(f"unexpected audit: {name}")
    report = {}
    for name, axioms in sorted(found.items()):
        approved = expected.get(name, [])
        used = set()
        native = []
        for axiom in axioms:
            if axiom in STANDARD:
                continue
            owner = next((s for s in approved
                          if re.fullmatch(re.escape(s) + NATIVE_SUFFIX, axiom)), None)
            if owner is None:
                errors.append(f"{name}: unapproved axiom {axiom}")
            else:
                used.add(owner)
                native.append(axiom)
        # A removed computational dependency is also a policy change: review it.
        for owner in sorted(set(approved) - used):
            errors.append(f"{name}: expected native dependency from {owner} not found")
        report[name] = {
            "axioms": axioms,
            "native_axioms": native,
            "trust": "compiled computation" if native else "standard axioms only",
        }
    return report, errors


def main():
    p = argparse.ArgumentParser()
    p.add_argument("package", choices=["root", "xyz"])
    p.add_argument("log", type=Path)
    p.add_argument("--report", type=Path, required=True)
    p.add_argument("--policy", type=Path, default=Path(__file__).with_name("axiom_policy.json"))
    args = p.parse_args()
    policy = json.loads(args.policy.read_text())
    if set(policy["standard_axioms"]) != STANDARD:
        raise SystemExit("standard axiom policy changed; explicit code review required")
    expected = policy["packages"][args.package]
    if not expected:
        raise SystemExit("empty audit policy")
    report, errors = check(args.log.read_text(), expected)
    args.report.write_text(json.dumps({"package": args.package, "theorems": report,
                                       "errors": errors}, indent=2) + "\n")
    for name, entry in report.items():
        print(f"{name}: {', '.join(entry['axioms']) or '(none)'}")
    for error in errors:
        print(f"ERROR: {error}")
    print(f"Audited {len(report)}/{len(expected)} declarations; "
          f"{sum(bool(x['native_axioms']) for x in report.values())} use approved native computation.")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
