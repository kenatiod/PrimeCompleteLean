"""Emit the five uniform case proofs using the existing pointwise theorems."""
from pathlib import Path
import re

source = Path(__file__).resolve().parent
s = (source / 'Challenge.lean').read_text()
certs = (source.parent / 'PrimeComplete/Track2/Order13Certificates.lean').read_text()
print("""import PrimeComplete.Track2.Count
import PrimeComplete.Track2.Order13Certificates
import OddAssembly

namespace PrimeComplete.PalomarPell
open Track2

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private def Each (R : ℕ → Finset ℕ → Prop) (L : List (ℕ × Finset ℕ)) : Prop :=
  ∀ d q, (d,q) ∈ L → R d q

private theorem addCase {R : ℕ → Finset ℕ → Prop} {d : ℕ} {q : Finset ℕ}
    {L : List (ℕ × Finset ℕ)} (h : R d q) (t : Each R L) : Each R ((d,q) :: L) := by
  intro a b hm
  rcases List.mem_cons.mp hm with he | ht
  · cases he
    exact h
  · exact t a b ht

private theorem noCases {R : ℕ → Finset ℕ → Prop} : Each R [] := by
  intro a b hm
  cases hm

private theorem parityAtOne {D : ℤ} (f : Pell.Solution₁ D)
    (h : ∀ {n : ℕ}, Odd n → Odd (f^n).x → False) : Even f.x := by
  by_contra he
  have ho : Odd f.x := ⟨f.x / 2, by have := Int.not_even_iff.mp he; omega⟩
  exact h (n := 1) (by exact ⟨0, rfl⟩) (by simpa using ho)
""")
for name, family, args, conclusion in [
    ('exclude_all','allIndices','f hf n hn hc hs','False'),
    ('exclude_baseline','baselineOdd','f hf n hn hx hc','False'),
    ('even_base','evenBase','f hf','Even f.x'),
    ('exclude_additional','additionalOdd','f hf n hn hx hc','False'),
    ('exclude_index_one','indexOne','f hf hx hc hs','False')]:
    elements = s.split('def ' + family + ' :',1)[1].split(']',1)[0]
    ids = re.findall(r'\((\d+),',elements)
    assert ids
    theorem = 'theorem ' + name + s.split('theorem '+name,1)[1].split('by sorry',1)[0]
    tail = theorem.split('∈ '+family+')',1)[1].strip()
    end = re.search(r'\s+:\s+' + re.escape(conclusion) + r'\s+:=$', tail)
    if not end:
        raise ValueError(theorem)
    binders = tail[:end.start()]
    predicate = f'cases_{name}'
    print(f'private theorem {predicate} : Each (fun D Q => ∀ {binders}, {conclusion}) {family} := by')
    print('  unfold '+family)
    for d in ids:
        if name == 'exclude_all':
            tag = 'signature_' if 'theorem no_branch_signature_'+d+' :' in certs else ''
            term = f'Order13.no_branch_{tag}{d} hf ⟨n, hn, hc, hs⟩'
        elif name == 'even_base':
            term = f'parityAtOne f (fun hn hx => OddOrder13.no_odd_{d} hf hn hx)'
        elif name == 'exclude_index_one':
            term = f'Coverage.Order13.no_index_one_{d} hf hx hc hs'
        else:
            term = f'OddOrder13.no_odd_{d} hf hn hx hc'
        print(f'  refine addCase ?_ ?_\n  · exact fun {args} => {term}')
    print('  exact noCases\n')
    print(theorem.rstrip() + f'\n  {predicate} D Q h {args}\n')
print('end PrimeComplete.PalomarPell')
