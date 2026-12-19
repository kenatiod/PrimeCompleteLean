"""Check the structure of a review draft. Lean checks elaboration separately."""
import re
from pathlib import Path
src = Path("Challenge.lean").read_text()
names = re.findall(r"^theorem (\w+)", src, re.M)
if names != Path("statements.txt").read_text().split() or len(set(names)) != 21:
    raise SystemExit("unexpected statement inventory")
if any(not x.startswith("Mathlib.") for x in re.findall(r"^import (\S+)", src, re.M)):
    raise SystemExit("unexpected import")
if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by)\b",src.replace(":= by sorry","")):
    raise SystemExit("unexpected placeholder or declaration")
if any(section.count(":= by sorry") != 1 for section in src.split("\ntheorem ")[1:]):
    raise SystemExit("expected one hole per statement")
print("Draft only. Found",len(names),"theorem statements with one intentional placeholder each.")
