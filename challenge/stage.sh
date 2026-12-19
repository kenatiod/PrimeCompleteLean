#!/usr/bin/env bash
# Stage only the reviewed sources, without modifying the parent project.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=${1:?supply a new staging directory}
mkdir "$dest"
mkdir -p "$dest/PrimeComplete/Track2" "$dest/scripts"
(cd challenge && sha256sum -c frozen.sha256)
cp challenge/{lean-toolchain,lake-manifest.json,comparator.json,Challenge.lean,frozen.sha256} LICENSE "$dest/"
cp challenge/full.toml "$dest/lakefile.toml"
cp challenge/verify-comparator.sh "$dest/scripts/"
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
cp challenge/General.lean "$dest/PrimeComplete/Track2/"
python3 challenge/make_count.py > "$dest/PrimeComplete/Track2/Count.lean"
python3 challenge/assemble.py > "$dest/PrimeComplete/Track2/Families.lean"
cat > "$dest/PrimeComplete.lean" <<'LEAN'
import PrimeComplete.Track2.General
import PrimeComplete.Track2.Families
LEAN
echo 'import PrimeComplete' > "$dest/Solution.lean"
python3 - "$dest" <<'AUDIT'
import json,sys
from pathlib import Path
d = Path(sys.argv[1])
names = json.loads((d/'comparator.json').read_text())['theorem_names']
(d/'Check.lean').write_text('import Solution\n'+''.join('#print axioms '+name+'\n' for name in names))
AUDIT
python3 challenge/verify_lists.py "$dest"
