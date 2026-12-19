import PrimeComplete.Track2.RankSet

/-! Finite support deficit and necessary indices. The objective counts
primes, not distinct ranks. A repeated rank may account for several primes. -/

namespace PrimeComplete.Track2.RankSet
open Finset
noncomputable section
variable {D : ℤ} {h : Pell.Solution₁ D} {Q : Finset ℕ} {n : ℕ}

theorem index_max_lcm (hn : 0 < n) (he : ranks h Q = n.divisors) :
    (ranks h Q).max' (show (ranks h Q).Nonempty from ⟨1,mem_insert_self _ _⟩) = n ∧
    Q.lcm (pellRank h) = n := by
  have ht : n ∈ ranks h Q := he.symm ▸ Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩
  have hd {d : ℕ} (hm : d ∈ ranks h Q) : d ∣ n :=
    Nat.dvd_of_mem_divisors (he ▸ hm)
  constructor
  · exact le_antisymm (Nat.le_of_dvd hn (hd (max'_mem _ _))) (le_max' _ _ ht)
  · apply Nat.dvd_antisymm
    · exact Finset.lcm_dvd fun q hq => hd (mem_insert.mpr (Or.inr (mem_image_of_mem _ hq)))
    · rcases mem_insert.mp ht with hn1 | hi
      · rw [hn1]; exact one_dvd _
      obtain ⟨q,hq,heq⟩ := mem_image.mp hi
      rw [← heq]
      exact Finset.dvd_lcm hq

theorem unique_index (hx : 1 < h.x) (hy : 0 < h.y) (ho : Odd h.x) (hv : Valid D Q)
    {m : ℕ} (hn : 0 < n) (hs : IndexBounds.OddExternalSmooth D (h^n).y Q)
    (hc : covered h Q n) (hm : 0 < m) (ht : IndexBounds.OddExternalSmooth D (h^m).y Q)
    (hu : covered h Q m) : n = m :=
  (index_max_lcm hn (rank_set_eq hx hy ho hv hn hs hc)).2.symm.trans
    (index_max_lcm hm (rank_set_eq hx hy ho hv hm ht hu)).2

def missing (h : Pell.Solution₁ D) (Q : Finset ℕ) (n : ℕ) : Finset ℕ :=
  Q.filter fun q => ¬ pellRank h q ∣ n

def viable (h : Pell.Solution₁ D) (Q : Finset ℕ) : Finset ℕ :=
  (ranks h Q).filter fun s => s.divisors ⊆ ranks h Q

theorem one_viable (h : Pell.Solution₁ D) (Q : Finset ℕ) : 1 ∈ viable h Q := by
  have h1 : 1 ∈ ranks h Q := mem_insert_self _ _
  refine mem_filter.mpr ⟨h1,?_⟩
  intro d hd
  rw [Nat.eq_one_of_dvd_one (Nat.dvd_of_mem_divisors hd)]
  exact h1

def costs (h : Pell.Solution₁ D) (Q : Finset ℕ) : Finset ℕ :=
  (viable h Q).image fun s => (missing h Q s).card

theorem costs_nonempty (h : Pell.Solution₁ D) (Q : Finset ℕ) :
    (costs h Q).Nonempty :=
  ⟨_,mem_image_of_mem _ (one_viable h Q)⟩

def deficitFloor (h : Pell.Solution₁ D) (Q : Finset ℕ) : ℕ :=
  (costs h Q).min' (costs_nonempty h Q)

theorem floor_le {s : ℕ} (hs : s ∈ viable h Q) :
    deficitFloor h Q ≤ (missing h Q s).card :=
  min'_le _ _ (mem_image_of_mem _ hs)

theorem viable_transfer (hv : Valid D Q) (hn : 0 < n)
    (hs : n.divisors ⊆ ranks h Q) (k : ℕ) :
    dropRank k n ∈ viable (h^k) Q := by
  have ht : (dropRank k n).divisors ⊆ ranks (h^k) Q := by
    rw [ranks_power h hv, ← image_divisors hn]
    exact image_subset_image hs
  exact mem_filter.mpr ⟨ht (Nat.mem_divisors.mpr ⟨dvd_refl _,(drop_pos hn k).ne'⟩),ht⟩

theorem missing_transfer (hv : Valid D Q) (hn : 0 < n) (k : ℕ) :
    missing (h^k) Q (dropRank k n) ⊆ missing h Q n := by
  intro q hq
  obtain ⟨hm,hnq⟩ := mem_filter.mp hq
  rw [rank_power h hv hm] at hnq
  exact mem_filter.mpr ⟨hm, fun hd => hnq (drop_mono hn hd k)⟩

/-- Every power gives a certified lower bound at every smooth index. -/
theorem witness_floor (hx : 1 < h.x) (hy : 0 < h.y) (ho : Odd h.x)
    (hv : Valid D Q) (hn : 0 < n) (hs : IndexBounds.OddExternalSmooth D (h^n).y Q)
    (k : ℕ) : deficitFloor (h^k) Q ≤ (missing h Q n).card :=
  (floor_le (viable_transfer hv hn (smooth_inclusion hx hy ho hn hs) k)).trans
    (card_le_card (missing_transfer hv hn k))

/-- A zero floor is equivalent to the divisor-set shape alone. -/
theorem floor_zero_iff (h : Pell.Solution₁ D) (hv : Valid D Q) :
    deficitFloor h Q = 0 ↔ ∃ s : ℕ, 0 < s ∧ ranks h Q = s.divisors := by
  constructor
  · intro hz
    have hm : deficitFloor h Q ∈ costs h Q := min'_mem _ _
    rw [hz] at hm
    obtain ⟨s,hs,he⟩ := mem_image.mp hm
    obtain ⟨hr,hd⟩ := mem_filter.mp hs
    have hp : 0 < s := by
      rcases mem_insert.mp hr with heq | hi
      · omega
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      exact rank_pos h hv hq
    refine ⟨s,hp,Subset.antisymm ?_ hd⟩
    intro d hmem
    rcases mem_insert.mp hmem with rfl | hi
    · exact Nat.one_mem_divisors.mpr hp.ne'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    refine Nat.mem_divisors.mpr ⟨?_,hp.ne'⟩
    by_contra hbad
    have hmq : q ∈ missing h Q s := mem_filter.mpr ⟨hq,hbad⟩
    rw [card_eq_zero.mp he] at hmq
    exact notMem_empty _ hmq
  · rintro ⟨s,hp,he⟩
    have hv' : s ∈ viable h Q := mem_filter.mpr
      ⟨he.symm ▸ Nat.mem_divisors.mpr ⟨dvd_refl _,hp.ne'⟩, he.symm.subset⟩
    have hem : missing h Q s = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hm
      obtain ⟨hq,hnq⟩ := mem_filter.mp hm
      have hi : pellRank h q ∈ ranks h Q := mem_insert.mpr (Or.inr (mem_image_of_mem _ hq))
      exact hnq (Nat.dvd_of_mem_divisors (he ▸ hi))
    have hl := floor_le hv'
    rw [hem,card_empty] at hl
    exact Nat.eq_zero_of_le_zero hl

end
end PrimeComplete.Track2.RankSet
