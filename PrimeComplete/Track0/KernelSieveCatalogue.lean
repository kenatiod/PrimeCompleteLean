import PrimeComplete.Track0.KernelSieve

/-! Independent catalogue specification and structural interval assembly.
The only accepted starts are those in the explicit known list. Each local
chunk equality checks both acceptances and rejections in the kernel. -/
namespace PrimeComplete.Track0.KernelSieve

def knownStarts : List ℕ :=
  [1,2,3,5,8,9,14,15,20,24,35,80,125,224,384,440,539,714,
    1715,2079,2400,3024,4374,9800,12375,123200,194480,633555]

def RangeCatalogue (lo hi : ℕ) : Prop :=
  ∀ m : ℕ, lo ≤ m → m < hi →
    (Brocard.PairPrimeComplete m ↔ m ∈ knownStarts)

/-- A checked list equality implies exact classification in its interval. -/
theorem rangeCatalogue_of_chunk {lo len : ℕ}
    (hlo : 0 < lo) (hhi : lo+len ≤ 633556)
    (hc : chunk lo len =
      knownStarts.filter (fun m => decide (lo ≤ m ∧ m < lo+len))) :
    RangeCatalogue lo (lo+len) := by
  intro m hmlo hmhi
  have hmem := mem_chunk (lo := lo) (len := len) (m := m)
  rw [hc] at hmem
  simp only [List.mem_filter, decide_eq_true_eq] at hmem
  have hspec := pairSieve_spec (m := m) (by omega) (by omega)
  constructor
  · intro hp
    exact (hmem.mpr ⟨hmlo,hmhi,hspec.mpr hp⟩).1
  · intro hk
    exact hspec.mp (hmem.mp ⟨hk,hmlo,hmhi⟩).2.2

theorem rangeCatalogue_append {lo mid hi : ℕ}
    (ha : RangeCatalogue lo mid) (hb : RangeCatalogue mid hi) :
    RangeCatalogue lo hi := by
  intro m hlo hhi
  by_cases h : m < mid
  · exact ha m hlo h
  · exact hb m (by omega) hhi

theorem knownStarts_valid :
    ∀ m ∈ knownStarts, 0 < m ∧ m ≤ 633555 := by decide +kernel

theorem knownStarts_card : knownStarts.toFinset.card = 28 := by decide +kernel

end PrimeComplete.Track0.KernelSieve
