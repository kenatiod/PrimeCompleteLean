"""Fail closed on missing, extra, repeated or malformed Lean axiom reports."""
import re
import sys
from pathlib import Path

POLICY = Path(__file__).resolve().parents[1] / "docs/track2_declarations.txt"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"^'([^'\n]+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)\s*$", re.M)


def check(log):
    expected = POLICY.read_text().splitlines()
    if len(expected) != 493 or len(set(expected)) != len(expected):
        raise ValueError("invalid declaration manifest")
    seen = set()
    for match in REPORT.finditer(log):
        name, axioms = match.groups()
        if name in seen:
            raise ValueError(f"duplicate report for {name}")
        seen.add(name)
        if axioms:
            bad = {a.strip() for a in axioms.split(",")} - ALLOWED
            if bad:
                raise ValueError(f"{name} uses forbidden axioms {bad}")
    if "sorryAx" in log or len(seen) != log.count("depends on axioms:") + log.count("does not depend on any axioms"):
        raise ValueError("unexpected axiom output")
    if seen != set(expected):
        raise ValueError(f"declaration mismatch: {sorted(seen ^ set(expected))}")
    print(f"Checked {len(seen)} named declarations against the standard axiom policy")


if __name__ == "__main__":
    check(Path(sys.argv[1]).read_text(encoding="utf8"))
