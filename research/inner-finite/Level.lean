import PrimeComplete.Track2.Fast
namespace PrimeComplete.Track2.InnerCert
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def level (tree : IndexTree) (s : ℕ) : Bool :=
  sweep tree (∏ p ∈ initial s, p) (pool.filter fun p => decide (p ∈ initial s))

theorem edges_of_levels {tree : IndexTree} (ok : ∀ i : Fin 20, level tree (24+i.val) = true) :
    EdgeCheck tree := by
  intro s hs ht a b c r t hl hmem sig
  have ho := ok ⟨s-24,by omega⟩
  change level tree (24+(s-24)) = true at ho
  rw [show 24+(s-24) = s by omega] at ho
  have sub := (List.mem_sublistsLen.mp hl).1
  have ord : pool.Pairwise (· < ·) := by decide +kernel
  have ord5 := ord.sublist sub
  simp at ord5
  have down : ∀ i : Fin 20, ∀ x ∈ initial (24+i.val), ∀ y ∈ pool,
      y < x → y ∈ initial (24+i.val) := by decide +kernel
  have d := down ⟨s-24,by omega⟩
  change ∀ x ∈ initial (24+(s-24)), ∀ y ∈ pool, y < x → y ∈ initial (24+(s-24)) at d
  rw [show 24+(s-24) = s by omega] at d
  have hd : ∀ y ∈ [a,b,c,r,t], decide (y ∈ initial s) = true := by
    intro y hy
    apply decide_eq_true
    by_cases h : y = t
    · exact h.symm ▸ hmem
    apply d t hmem y (sub.subset hy)
    simp at hy
    omega
  have filt := sub.filter (fun p => decide (p ∈ initial s))
  rw [List.filter_eq_self.mpr hd] at filt
  unfold level sweep at ho
  obtain ⟨_,h1,o1⟩ := visit_ok filt ho rfl
  obtain ⟨_,h2,o2⟩ := visit_ok h1 o1 rfl
  obtain ⟨_,h3,o3⟩ := visit_ok h2 o2 rfl
  obtain ⟨_,h4,o4⟩ := visit_ok h3 o3 rfl
  obtain ⟨_,_,o5⟩ := visit_ok h4 o4 rfl
  simpa only [pass_ok sub sig,Bool.not_true,Bool.false_or] using o5
#print axioms edges_of_levels
end PrimeComplete.Track2.InnerCert
