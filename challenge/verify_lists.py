"""Independently compare frozen rows to all subsets and to the proof names."""
import csv
import itertools
import json
import math
import re
from pathlib import Path
import sys

root = Path(__file__).resolve().parent
project = Path(sys.argv[1]) if len(sys.argv)>1 else root
names = {"allIndices": ("whole", 61), "baselineOdd": ("baseline", 139),
         "evenBase": ("internal", 54), "additionalOdd": ("combined", 53),
         "indexOne": ("fourth", 18), "remaining": ("open", 273)}
def require(b, why):
    if not b:
        raise ValueError(why)

def records(file):
    with (root.parent / 'docs' / file).open() as f:
        return list(csv.DictReader(f))

labels = {int(r["D"]):r["family"] for r in records("order13_partition.csv")}
split = {int(r['D']):r['test'] for r in records('odd_index_order13.csv')}
for d in labels:
    if labels[d] == 'odd':
        labels[d] = split[d]
src=(project/'Challenge.lean').read_text()
cfg=json.loads((project/'comparator.json').read_text())
for kind,key,size in [('theorem','theorem_names',20),('def','definition_names',6)]:
    decls = re.findall('^'+kind+r' (\w+)',src,re.M)
    require(len(decls)==len(set(decls))==size and cfg[key]==['PrimeComplete.PalomarPell.'+x for x in decls],key)
primes = [i for i in range(2,42) if all(i%j for j in range(2,math.isqrt(i)+1))]
expected = {}
for bits in itertools.product((0,1), repeat=len(primes)):
    d=math.prod(p for p,b in zip(primes,bits) if b)
    q=tuple(p for p in primes if p!=2 and d%p)
    if len(q)<=3:
        expected[d]=q
seen={}
families=(project/'PrimeComplete/Track2/Families.lean').read_text()
for name,(label,n) in names.items():
    body=src.split('def '+name+' :',1)[1].split(']',1)[0]
    pairs=re.findall(r'\((\d+), (∅|\{[0-9, ]+\})\)',body)
    require(len(pairs)==n,name)
    for d,qs in pairs:
        d=int(d)
        require(d not in seen and labels[d]==label,d)
        seen[d]=tuple(map(int,re.findall(r'\d+',qs)))
proofs=list(map(int,re.findall(r'\.(?:no_odd_|no_branch_(?:signature_)?|no_index_one_)(\d+)\b',families)))
require(len(proofs)==325 and set(proofs)=={d for d in labels if labels[d]!='open'},'proof list mismatch')
require(seen==expected and len(seen)==598,'narrow family mismatch')
print('All 598 parameters, six families, 325 named applications and 20 theorem names match.')
