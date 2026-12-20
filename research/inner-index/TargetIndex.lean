import PrimeComplete.Track2.SixSelection

/-! One-sided lookup for the finite join. A bad pivot may prevent a hit,
but no pivot can create one. Neither sorting nor disjointness is needed. -/
namespace PrimeComplete.Track2.InnerCert

inductive IndexTree where
  | leaf (values : List ℕ)
  | fork (pivot : ℕ) (lo hi : IndexTree)

namespace IndexTree

def hit (d : ℕ) : IndexTree → Bool
  | leaf ds => ds.contains d
  | fork pivot lo hi => if d ≤ pivot then hit d lo else hit d hi

def checked : IndexTree → Prop
  | leaf ds => ∀ d ∈ ds, Bounded (initial 43) 25632980991 d
  | fork _ lo hi => checked lo ∧ checked hi

theorem sound {tree : IndexTree} (ok : checked tree) {d : ℕ} (h : hit d tree = true) :
    Bounded (initial 43) 25632980991 d := by
  induction tree with
  | leaf ds =>
    rw [hit,List.contains_iff_mem] at h
    rw [checked] at ok
    exact ok d h
  | fork pivot lo hi hl hh =>
    rw [checked] at ok
    rw [hit] at h
    split at h
    · exact hl ok.1 h
    · exact hh ok.2 h

def complete (tree : IndexTree) : Prop :=
  ∀ E, selected E → ∀ U : Finset ℕ, U ⊆ {2,3} → 1 < ∏ p ∈ U ∪ E, p →
    hit (∏ p ∈ U ∪ E, p) tree = true

theorem cover {tree : IndexTree} (ok : checked tree) (hc : complete tree) : RowsCover := by
  intro E he U hu h
  exact sound ok (hc E he U hu h)

-- An incorrectly routed search may miss a true entry. It cannot accept an absent d.
example : hit 3 (fork 0 (leaf [3]) (leaf [5])) = false := by decide +kernel
example : hit 4 (fork 8 (leaf [3]) (leaf [5])) = false := by decide +kernel
example : hit 3 (fork 3 (leaf [3]) (leaf [5])) = true := by decide +kernel

#print axioms sound
#print axioms cover
end IndexTree
end PrimeComplete.Track2.InnerCert
