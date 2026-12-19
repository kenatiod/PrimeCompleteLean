#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
d=${1:?choose new directory}
src=research/cubic698
bash research/cubic/stage.sh "$d"
cp "$src"/TraceCap.lean "$d/PrimeComplete/Track2/"
python3 "$src"/generate.py > "$d/PrimeComplete/Track2/Catalogue.lean"
echo "$(cat "$src"/rows.sha256)  $d/PrimeComplete/Track2/Catalogue.lean" | sha256sum -c -
cp "$src"/{verify.sh,audit.py,theorems.txt} "$d/"
(cd "$d" && python3 audit.py > Audit.lean)
python3 "$src"/reconcile.py "$d/PrimeComplete/Track2/Catalogue.lean"
mkdir "$d/scripts"
cp research/independent/verify-comparator.sh "$d/scripts/"
cp research/independent/lakefile.toml "$d/"
cp "$src"/{Challenge.lean,Solution.lean,comparator.json,targets.sha256} "$d/"
(cd "$d" && sha256sum -c targets.sha256)
