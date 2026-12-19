#!/usr/bin/env bash
set -euo pipefail
dest=${1:?select a fresh directory}
mkdir "$dest"
mkdir -p "$dest/PrimeComplete/Track2"
cp challenge/{lean-toolchain,lake-manifest.json} LICENSE "$dest/"
cp challenge/full.toml "$dest/lakefile.toml"
for name in CombinedCharacterMatrix PellIndexBounds PrimitiveDivisors CarmichaelPell BranchExclusion LehmerNormalization OddIndexCharacters; do
  cp "PrimeComplete/Track2/$name.lean" "$dest/PrimeComplete/Track2/"
done
cp research/ranks/*.lean "$dest/PrimeComplete/Track2/"
cp research/ranks/{audit.py,theorems.txt,verify.sh} "$dest/"
