#!/usr/bin/env python3
"""Fail-closed lexical guard for the two kernel certificate generators.

This is deliberately a restricted generated-source language, not a Lean
parser or an independent kernel checker. Unknown syntax requires review.
"""
import argparse
from pathlib import Path
import re

WORDS = frozenset("""
import namespace end def theorem set_option in by decide kernel
maxRecDepth maxHeartbeats pp fullNames true false print axioms
PrimeComplete MaskCoverage Certificates Generated PellCertificate Compact
OEIS A141399Basic Track0 KernelSieveCatalogue KernelSieve SieveGenerated
All List CompactRow rows parameters CompactRowsValid map d check bounds
ParameterBounds rw exact parameterBounds_of_rows range fun j maskParameter
maskPrimes maskCheck MaskRangeBounds rangeBounds maskRangeBounds_of_parameters
coverage maskRangeBounds_append orderBoundAt OrderBoundAt
orderBoundAt_of_maskRangeBounds all_orders OrderBound apply orderBound_of_at
intro r hr hR interval_cases smallOrderCertificate_proved SmallOrderCertificate
terminalPairBound_of_wall_certified wall wallConjecture Brocard TerminalPairBound
terminalPairBound_of_wall A141399_no_term_above_of_wall A002072 A118478 m A141399
hm by_contra hn omega chunk knownStarts filter exactRange RangeCatalogue
rangeCatalogue_of_chunk fullRange rangeCatalogue_append finite_catalogue
bounded_catalogue hp hb hc ext change constructor rintro obtain knownStarts_valid
mpr mp PairPrimeComplete pairSieve_spec mem_chunk knownStarts_card
""".split())
INDEXED = re.compile(r"(?:Through[0-9]{2}|Order[0-9]{2}|Chunk[0-9]{3,4})\Z")
TOKEN = re.compile(r"[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[ \t\n]+|[ℕ∀∈∧≤↔←⟨⟩·→=:+.,()\[\]{}<>#|-]")
MODULE = re.compile(
    r"PrimeComplete\.(?:MaskCoverage|OEIS\.A141399Basic|Track0\.KernelSieveCatalogue|"
    r"Certificates\.Generated\.Through[0-9]{2}\.(?:All|Order[0-9]{2}(?:\.Chunk[0-9]{4})?)|"
    r"Track0\.SieveGenerated\.(?:All|Chunk[0-9]{3}))\Z")
OPTIONS = {"set_option maxRecDepth 8192 in",
           "set_option maxRecDepth 65536 in",
           "set_option maxHeartbeats 0 in",
           "set_option pp.fullNames true"}
COMMENTS = {
    "/-- Under the Wall, the kernel-certified finite orders exclude every larger start. -/",
    "/-- The conditional terminal bound written directly in OEIS notation. -/",
}
TOP = re.compile(r"(?:import |namespace |end |def |theorem |set_option |#print axioms )")
AUDIT = re.compile(r"#print axioms [A-Za-z][A-Za-z0-9_.]*\Z")


def validate(source, label="<source>"):
    def fail(message):
        raise ValueError(f"{label}: {message}")

    # Accept only the two fixed documentation comments, never arbitrary
    # comments, strings, quoted identifiers, invisible controls or escapes.
    lines = []
    for no, line in enumerate(source.split("\n"), 1):
        if line in COMMENTS:
            continue
        if not line.strip():
            if any(c not in " \t" for c in line):
                fail(f"line {no}: nonstandard whitespace")
            continue
        stripped = line.strip()
        if stripped.startswith("set_option") and stripped not in OPTIONS:
            fail(f"line {no}: unauthorized option")
        if "set_option" in stripped and stripped not in OPTIONS:
            fail(f"line {no}: embedded option")
        if stripped.startswith("import ") and not MODULE.fullmatch(stripped[7:]):
            fail(f"line {no}: unauthorized import")
        if "#" in line and not AUDIT.fullmatch(line):
            fail(f"line {no}: unauthorized command")
        if not line[0].isspace() and not TOP.match(line) and line != "]":
            fail(f"line {no}: unexpected top-level command")
        lines.append(line)
    code = "\n".join(lines)
    pos = 0
    while pos < len(code):
        token = TOKEN.match(code, pos)
        if token is None:
            fail(f"unexpected character {code[pos]!r}")
        word = token.group()
        if word[0].isascii() and (word[0].isalpha() or word[0] == "_"):
            if word not in WORDS and not INDEXED.fullmatch(word):
                fail(f"unauthorized identifier {word!r}")
        pos = token.end()


def validate_tree(root):
    root = Path(root)
    if not root.is_dir() or root.is_symlink():
        raise ValueError(f"missing or symlinked generated directory: {root}")
    count = 0
    for path in sorted(root.rglob("*")):
        if path.is_symlink():
            raise ValueError(f"symlink in generated tree: {path}")
        if path.is_file() and path.suffix == ".lean":
            # Universal newlines accommodate Windows checkouts.
            validate(path.read_text(encoding="utf-8"), str(path))
            count += 1
    if not count or not (root / "All.lean").is_file() or not (root / "Audit.lean").is_file():
        raise ValueError(f"incomplete generated source tree: {root}")
    print(f"Validated {count} generated Lean files: {root}")
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots", nargs="+", type=Path)
    args = parser.parse_args()
    for root in args.roots:
        validate_tree(root)


if __name__ == "__main__":
    main()
