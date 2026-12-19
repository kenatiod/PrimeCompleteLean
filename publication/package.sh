#!/usr/bin/env bash
# Build the clean, standalone submission directory from the frozen project.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=${1:?Choose a new output directory}
bash challenge/stage.sh "$dest"
python3 publication/port.py "$dest"
cp publication/check-lean-sources.py "$dest/scripts/"
cp -R publication/files/. "$dest/"
rm "$dest/pre-port.sha256"
(
  cd "$dest"
  sha256sum -c publication.sha256
  python3 scripts/check-lean-sources.py
  ruby scripts/validate-formalization.rb
  ruby -ryaml -rjson -e 'puts JSON.generate(YAML.safe_load(File.read("formalization.yaml")))' | python3 scripts/check-publication.py
)
