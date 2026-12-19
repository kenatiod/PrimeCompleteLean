#!/usr/bin/env bash
# Stage only the reviewed sources, without modifying the parent project.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=${1:?supply a new staging directory}
mkdir "$dest"
mkdir -p "$dest/PrimeComplete/Track2" "$dest/scripts"
cp pilot/{lakefile.toml,lake-manifest.json,lean-toolchain,comparator.json} LICENSE "$dest/"
cp pilot/verify-comparator.sh "$dest/scripts/"
for name in Challenge Solution; do
  cp "pilot/$name.lean.in" "$dest/$name.lean"
done
for name in CombinedCharacterMatrix PellIndexBounds BranchExclusion PrimitiveDivisors CarmichaelPell LehmerNormalization Order13Certificates OddIndexCharacters AssignmentCoverage; do
  cp "PrimeComplete/Track2/$name.lean" "$dest/PrimeComplete/Track2/"
done
python3 scripts/generate_order13_certificates.py --check
python3 scripts/order13_partition.py | cmp - docs/order13_partition.csv
python3 scripts/audit_odd_index_order13.py | cmp - docs/odd_index_order13.csv
python3 scripts/generate_odd_order13.py > "$dest/OddOrder13.lean"
python3 scripts/generate_assignment_coverage.py > "$dest/OddAssembly.lean"
cmp docs/OddAssembly.lean.txt "$dest/OddAssembly.lean"
python3 - "$dest" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
if sha256((Path(sys.argv[1]) / 'OddOrder13.lean').read_bytes()).hexdigest() != Path('docs/OddOrder13.sha256').read_text().split()[0]:
    raise SystemExit("OddOrder13 hash mismatch")
PY
printf 'import PrimeComplete.Track2.Order13Certificates\nimport OddAssembly\n' > "$dest/PrimeComplete.lean"
cat >> "$dest/lakefile.toml" <<'TOML'

[[lean_lib]]
name = "OddOrder13"

[[lean_lib]]
name = "OddAssembly"
TOML
