"""Generate the audit file or check the exact axiom inventory."""
import re,sys
from pathlib import Path
ns='PrimeComplete.Track2.RankSet.'
mods=['RankSet','Deficit','PairDeficit','SmoothCandidate','Witness']
names=[]
for mod in mods:
    src=Path('PrimeComplete/Track2',mod+'.lean').read_text()
    if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by)\b',src):
        raise SystemExit('unexpected proof escape in '+mod)
    names.extend(ns+n for n in re.findall(r'^theorem (\w+)',src,re.M))
if names != [ns+n for n in Path("theorems.txt").read_text().split()]:
    raise SystemExit("declarations differ from pinned inventory")
if len(sys.argv)==1:
    print('import PrimeComplete.Track2.Witness')
    for name in names: print('#print axioms',name)
else:
    log=Path(sys.argv[1]).read_text()
    reports=re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$",log,re.M)
    if [n for n,_ in reports]!=names or 'sorryAx' in log:
        raise SystemExit('unexpected axiom inventory')
    for n,a in reports:
        if a and set(a.split(', '))-{'propext','Classical.choice','Quot.sound'}:
            raise SystemExit('unexpected axiom '+n)
    print('Verified',len(reports),'theorem reports against the axiom allowlist')
