"""Generate a small Lean arithmetic pilot. This does not prove enumeration completeness."""
from math import prod
R=prod(p for p in range(2,192) if all(p%j for j in range(2,p)))
rows=[line.split() for line in open("sample")]
assert len(rows)==256 and len(set(r[0] for r in rows))==256
assert {"87694492579","1288433077"} <= {r[0] for r in rows}
print("""import Init
set_option maxRecDepth 8000
set_option maxHeartbeats 0
namespace CostPilot
def check (d x y b c inv : Nat) : Bool :=
  x > 1 && y > 0 && x % 2 == 1 && x*x == d*y*y+1 &&
  y == b*c && (c*inv) % """+str(R)+""" == 1
""")
for i in range(0,len(rows),16):
 print(f'theorem chunk{i} : (')
 print(' &&\n'.join('check '+' '.join(row) for row in rows[i:i+16]))
 print(') = true := by decide +kernel')
 print(f'#print axioms chunk{i}')
print('end CostPilot')
