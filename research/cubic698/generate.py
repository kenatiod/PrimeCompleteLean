"""Produce explicit cubic witnesses and finite tests. Lean checks every row."""
import csv, math, sys
from pathlib import Path
if not __debug__: raise RuntimeError('Enable assertions')
path=Path(__file__).resolve().parent
def read(name):
    with (path/name).open() as f:return list(csv.DictReader(f))
P=(2,3,5,7,11,13,17,19,23,29,31,37,41)
rows=read('branches.csv')
traces=read('traces.csv')
T={int(t['D']):t for t in traces}
assert len(T)==len(traces)==726
assert {int(r['D']) for r in rows if int(r['known_cube'])}==set(T)
data=[]
for r in rows:
    d=int(r['D'])
    if d not in T or r['cubic_test']=='keep':continue
    assert math.prod(P)%d==0 and d%8==5
    a,b=int(T[d]['a']),int(T[d]['b'])
    assert a*a==d*b*b+4 and a%2==1 and a>2 and b>0
    m,c=1,a*a-1
    for p in P:
        while c%p==0:m*=p;c//=p
    assert m*c==a*a-1 and math.gcd(c,math.factorial(41))==1
    limit=math.isqrt((m-3)//d)
    assert all(m%(d*e*e+3) for e in range(1,limit+1))
    assert r['cubic_test'] in ('size','squarefree')
    data.append((d,a,b,m,limit,r['cubic_test']=='size'))
data.sort()
assert len(data)==len(set(t[0] for t in data))==698 and sum(t[-1] for t in data)==389
assert sum(t[4] for t in data)==52 and sum(t[4]==0 for t in data)==674
print('''import PrimeComplete.Track2.TraceCap

/-! Generated from the two census CSVs. Only the literal arithmetic is trusted
to kernel reduction. The historical group flag identifies the input cohort. -/
namespace PrimeComplete.Track2.TraceCap
set_option maxRecDepth 12000
set_option maxHeartbeats 0
''')
labels=[]
for n,i in enumerate(range(0,len(data),25)):
    label='batch'+str(n)
    labels.append(label)
    print('def '+label+' : List Row := [')
    print(',\n'.join('  ⟨'+','.join(str(x).lower() for x in t)+'⟩' for t in data[i:i+25])+']')
    print('theorem '+label+'_ok : '+label+'.all check = true := by decide +kernel')
print('def rows : List Row := '+' ++ '.join(labels))
print('theorem checked : rows.all check = true := by')
print('  simp only [rows,List.all_append,'+','.join(n+'_ok' for n in labels)+',Bool.and_self]')
print('''
def parameters := rows.map Row.d

def above (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => decide (n < x) && above x xs

theorem above_spec (xs : List ℕ) (n : ℕ) (h : above n xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, n < x := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    rw [above] at h
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    have hn : n < a := of_decide_eq_true h1
    obtain ⟨hd,hgt⟩ := ih a h2
    refine ⟨List.nodup_cons.mpr ⟨fun ha => lt_irrefl a (hgt a ha),hd⟩,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with hxa|hxs
    · rw [hxa]; exact hn
    · exact lt_trans hn (hgt x hxs)

theorem inventory :
    parameters.Nodup ∧ parameters.length = 698 ∧
    (rows.filter Row.sizeGroup).length = 389 ∧
    (rows.filter (fun r => !r.sizeGroup)).length = 309 ∧
    (rows.filter (fun r => r.limit == 0)).length = 674 ∧
    (rows.map Row.limit).sum = 52 := by
  exact ⟨(above_spec parameters 0 (by decide +kernel)).1,by decide +kernel⟩

/-- All displayed parameters lie on the prescribed order-13 branches. -/
theorem order13 (d : ℕ) (hd : d ∈ parameters) :
    1 < d ∧ d ∣ 2*3*5*7*11*13*17*19*23*29*31*37*41 ∧ d % 8 = 5 := by
  have h : parameters.all (fun x => decide
      (1 < x ∧ 304250263527210 % x = 0 ∧ x % 8 = 5)) = true := by decide +kernel
  have ht : 1 < d ∧ 304250263527210 % d = 0 ∧ d % 8 = 5 :=
    of_decide_eq_true (List.all_eq_true.mp h d hd)
  exact ⟨ht.1,Nat.dvd_of_mod_eq_zero ht.2.1,ht.2.2⟩

theorem certified (d : ℕ) (hd : d ∈ parameters) : Closed d := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
  exact block rows checked r hr

theorem no_candidate (d : ℕ) (hd : d ∈ parameters) :
    ∀ k, ¬ Cubic.Candidate (d:ℤ) S k := (certified d hd).1

theorem no_smooth_pair (d : ℕ) (hd : d ∈ parameters) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m:ℤ)*((m:ℤ)+1) = (d:ℤ)*z^2 ∧
      (m*(m+1)).primeFactors ⊆ (Finset.range 42).filter Nat.Prime :=
  (certified d hd).2

end PrimeComplete.Track2.TraceCap''')
