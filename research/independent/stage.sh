#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
d=${1:?choose a new directory}
mkdir "$d"
mkdir -p "$d/PrimeComplete/Track2" "$d/scripts"
src=research/independent
(cd "$src" && sha256sum -c frozen.sha256)
cp "$src"/{Challenge.lean,Solution.lean,comparator.json,lean-toolchain,lakefile.toml,lake-manifest.json,frozen.sha256,audit.py,verify.sh} LICENSE "$d/"
cp "$src"/verify-comparator.sh "$d/scripts/"
for mod in CombinedCharacterMatrix PellIndexBounds PrimitiveDivisors CarmichaelPell BranchExclusion LehmerNormalization OddIndexCharacters; do
  cp "PrimeComplete/Track2/$mod.lean" "$d/PrimeComplete/Track2/"
done
cp research/{ranks,cubic}/*.lean "$d/PrimeComplete/Track2/"
(cd "$d" && python3 audit.py > Check.lean)
