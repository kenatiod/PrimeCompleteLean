import PrimeComplete.Track2.Reduction

namespace PrimeComplete.Track2.InnerCert

/-- Check the accumulated product and extend in increasing order.
Each sublist of length at most k has exactly one terminal check. -/
def subsetScan (tree : IndexTree) (k v : ℕ) (xs : List ℕ) : Bool :=
  match k, xs with
  | 0, _ => probe tree v
  | _+1, [] => probe tree v
  | j+1, x::ys => subsetScan tree j (v*x) ys && subsetScan tree (j+1) v ys

theorem subsetScan_sound {tree : IndexTree} {l xs : List ℕ} (sub : l.Sublist xs)
    {k v : ℕ} (h : l.length ≤ k) (ok : subsetScan tree k v xs = true) :
    probe tree (v*l.prod) = true := by
  induction sub generalizing k v with
  | slnil =>
    cases k <;> simpa [subsetScan] using ok
  | cons x sub ih =>
    cases k with
    | zero =>
      have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
      rw [nil,List.prod_nil,mul_one]
      simpa [subsetScan] using ok
    | succ j =>
      rw [subsetScan,Bool.and_eq_true] at ok
      exact ih h ok.2
  | cons_cons x sub ih =>
    cases k with
    | zero => simp at h
    | succ j =>
      rw [subsetScan,Bool.and_eq_true] at ok
      rw [List.prod_cons,← mul_assoc]
      simp only [List.length_cons] at h
      exact ih (Nat.le_of_succ_le_succ h) ok.1

theorem small_of_scan {tree : IndexTree} (ok : subsetScan tree 4 1 pool = true) : SmallCheck tree := by
  intro n hn l hl
  obtain ⟨hs,he⟩ := List.mem_sublistsLen.mp hl
  simpa using subsetScan_sound hs (he.le.trans hn) ok

#print axioms small_of_scan
end PrimeComplete.Track2.InnerCert
