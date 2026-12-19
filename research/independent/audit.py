"""Check the exact target inventory and the axiom reports for the solved project."""
import json, re, sys
from pathlib import Path
config = json.loads(Path('comparator.json').read_text())
names = config['theorem_names']
for src in ('Challenge.lean','Solution.lean'):
    s=Path(src).read_text()
    for pattern, key, count in [('theorem','theorem_names',21),('(?:abbrev|def)','definition_names',15)]:
        ns=['PellSupport.'+n for n in re.findall('^'+pattern+r' (\w+)',s,re.M)]
        if ns!=config[key] or len(set(ns))!=count:
            raise ValueError((src,key,ns))
for p in [Path('Solution.lean'),*Path('PrimeComplete').rglob('*.lean')]:
    if re.search(r'\b(sorry|admit|unsafe|native_decide|implemented_by|extern)\b|^ *axiom |^import Challenge',p.read_text(),re.M):
        raise ValueError(p)
if len(sys.argv)==1:
    print('import Solution')
    for name in names: print('#print axioms',name)
else:
    log=Path(sys.argv[1]).read_text()
    matches=re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]$",log,re.M)
    if [n for n,_ in matches]!=names or 'sorryAx' in log:
        raise ValueError('unexpected axiom inventory')
    for n,a in matches:
        if set(a.split(', '))-{'propext','Classical.choice','Quot.sound'}:
            raise ValueError((n,a))
    print('Verified 21 theorem reports and 15 definition names against the frozen inventory.')
