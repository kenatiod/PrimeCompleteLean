"""Check the exact declaration manifest. Keep the one legacy catalogue explicit."""
import sys
from pathlib import Path
import json
sys.path.insert(0, 'scripts')
from check_axioms import check

src = Path(__file__).with_name('Audit.lean').read_text()
names = [l.split()[-1] for l in src.splitlines() if l.startswith('#print axioms ')]
legacy = 'PrimeComplete.Track0.finite_pair_catalogue'
if len(set(names)) != 134 or len(names) != 134 or legacy not in names:
    sys.exit('Audit manifest mismatch')
policy = {k: [] for k in names}
policy[legacy] = [legacy]
report, errors = check(Path(sys.argv[1]).read_text(), policy)
Path('bank.json').write_text(json.dumps(report, indent=2) + '\n')
if errors:
    sys.exit('\n'.join(errors))
print(f'{len(names)-1} standard, one legacy compiled catalogue')
