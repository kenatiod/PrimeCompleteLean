from pathlib import Path
import sys, re
root = Path(__file__).resolve().parents[2]
src = (root/'research/parity11/Parity11.lean').read_text()
challenge = (root/'challenge/Challenge.lean').read_text()
def data(s):
    return s[s.index('def remaining :'):].split(']',1)[0]+']'
if data(src) != data(challenge):
    raise SystemExit('remaining list changed')
units = re.findall(r'  certify (\d+)\s+(\d+)\s+(\d+)\s+\(by decide \+kernel\)',src)
ds=set()
for d,x,y in units:
    d,x,y=map(int,(d,x,y))
    if not (x>1 and y>0 and x%2==0 and x*x-d*y*y==1):
        raise SystemExit(f'bad witness for {d}')
    ds.add(d)
if len(ds)!=11 or len(units)!=11:
    raise SystemExit('expected eleven distinct units')
print('Checked eleven exact integer identities and frozen residual list')
if len(sys.argv)>1:
    log=Path(sys.argv[1]).read_text()
    expected={'even_fundamental_of_witness','even_base','no_odd_index','no_index_one','census'}
    reports=re.findall(r"'PrimeComplete\.Parity11\.(\w+)' depends on axioms: \[([^\]]*)\]",log)
    if {n for n,_ in reports}!=expected or len(reports)!=5 or 'sorry' in log:
        raise SystemExit('missing or unexpected axiom report')
    for name,axioms in reports:
        if set(axioms.split(', '))-{'propext','Quot.sound','Classical.choice'}:
            raise SystemExit('unexpected axioms for '+name)
    print('All five declarations passed the axiom policy')
