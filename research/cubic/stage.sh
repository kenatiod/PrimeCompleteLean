#!/usr/bin/env bash
set -euo pipefail
dest=${1:?select a fresh directory}
bash research/ranks/stage.sh "$dest"
cp research/cubic/*.lean "$dest/PrimeComplete/Track2/"
cp research/cubic/{audit.py,theorems.txt,verify.sh} "$dest/"
