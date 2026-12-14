#!/usr/bin/env python3
"""Enforce standard-axiom-only production headlines from strict audit reports."""
import argparse
import json
from pathlib import Path

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
def main():
    p = argparse.ArgumentParser()
    p.add_argument("scope")
    p.add_argument("report", type=Path)
    args = p.parse_args()
    registry = json.loads(Path("scripts/production_headlines.json").read_text())
    names = registry[args.scope]
    if not names or len(names) != len(set(names)):
        raise ValueError("empty or duplicate production scope")
    report = json.loads(args.report.read_text())
    if report["errors"]:
        raise ValueError("underlying audit failed")
    for name in names:
        entry = report["theorems"][name]
        if set(entry["axioms"]) - STANDARD or entry["native_axioms"]:
            raise ValueError(f"nonstandard production dependency: {name}")
    print(f"PASS production headlines {args.scope}: {len(names)} standard-only declarations")
if __name__ == "__main__":
    main()
