set -euo pipefail
mv ../.lake .lake
lake build PrimeComplete.Track2.Level Mathlib.Tactic.FinCases
g++ -O3 ../research/cubic-cost/edge.cpp -o edge
./edge >sets
cp ../research/census-replay/manifest .
PYTHONPATH=../research/inner-complete python3 ../research/inner-finite/trees.py sets manifest
python3 ../research/inner-finite/finish.py
sha256sum -c ../research/inner-assembly/generated.sha256
lake env bash ../research/inner-finite/verify-one.sh CensusTree
lake env printenv LEAN_PATH | sed 's/$/:./;s/^/LEAN_PATH=/' >>"$GITHUB_ENV"
echo "PYTHONPATH=../research/inner-cert:../research/census-replay" >>"$GITHUB_ENV"
