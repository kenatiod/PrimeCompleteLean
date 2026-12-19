#!/usr/bin/env bash
set -euo pipefail
dest=${1:?select a fresh directory}
bash research/cubic/stage.sh "$dest"
cp research/propagation/*.lean "$dest/PrimeComplete/Track2/"
cp research/propagation/{audit.py,theorems.txt,verify.sh} "$dest/"
