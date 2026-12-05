import PrimeComplete.Track0.ForcedExtension
import PrimeComplete.Track0.Catalogue

/-!
# A403173: maximum prime-complete composite block length per prime gap

Proposed OEIS A403173 (Ken Clements, December 2026), offset 1.
The equivalence with ForcedExclusion is unconditional. In contrast,
deriving ForcedExclusion from Brocard.TerminalPairBound is an open
mathematical obligation, not an implication supplied by this module.
-/

namespace PrimeComplete.Track0

/-- Finite set of inclusive endpoint pairs inside the open interval (p,q)
whose consecutive product is prime-complete. For consecutive prime p,q,
these are exactly the qualifying all-composite blocks. -/
noncomputable def gapBlocks (p q : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((Finset.range q).product (Finset.range q)).filter
    (fun z => p < z.1 ∧ z.1 ≤ z.2 ∧ PC (through z.1 z.2))

theorem mem_gapBlocks {p q n x : ℕ} :
    (n,x) ∈ gapBlocks p q ↔ p < n ∧ n ≤ x ∧ x < q ∧ PC (through n x) := by
  classical
  rw [gapBlocks, Finset.mem_filter]
  change ((n,x) ∈ (Finset.range q).product (Finset.range q) ∧
    p < n ∧ n ≤ x ∧ PC (through n x)) ↔ _
  rw [Finset.product_eq_sprod, Finset.mem_product]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨⟨hn,hx⟩,hp,hnx,hpc⟩
    exact ⟨hp,hnx,hx,hpc⟩
  · rintro ⟨hp,hnx,hx,hpc⟩
    exact ⟨⟨by omega,hx⟩,hp,hnx,hpc⟩

/-- Maximum, with value zero for the empty collection. -/
noncomputable def gapMax (p q : ℕ) : ℕ :=
  (gapBlocks p q).sup (fun z => z.2 + 1 - z.1)

theorem gapMax_le_iff {p q B : ℕ} :
    gapMax p q ≤ B ↔
      ∀ n x, p < n → n ≤ x → x < q → PC (through n x) → x+1-n ≤ B := by
  constructor
  · intro h n x hn hnx hx hpc
    have hm := mem_gapBlocks.mpr ⟨hn,hnx,hx,hpc⟩
    exact le_trans (Finset.le_sup (f := fun z : ℕ × ℕ => z.2+1-z.1) hm) h
  · intro h
    unfold gapMax
    apply Finset.sup_le
    rintro ⟨n,x⟩ hz
    obtain ⟨hn,hnx,hx,hpc⟩ := mem_gapBlocks.mp hz
    exact h n x hn hnx hx hpc

theorem gapMax_zero_iff {p q : ℕ} :
    gapMax p q = 0 ↔
      ¬ ∃ n x, p < n ∧ n ≤ x ∧ x < q ∧ PC (through n x) := by
  constructor
  · intro h
    rintro ⟨n,x,hn,hnx,hx,hpc⟩
    have hl := gapMax_le_iff.mp (le_of_eq h) n x hn hnx hx hpc
    omega
  · intro h
    apply le_antisymm _ (Nat.zero_le _)
    apply gapMax_le_iff.mpr
    intro n x hn hnx hx hpc
    exact False.elim (h ⟨n,x,hn,hnx,hx,hpc⟩)

theorem primes_infinite : (Set.ofPred Nat.Prime).Infinite :=
  Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime

/-- OEIS uses one-based indexing; Mathlib's nth is zero-based.
The value at index zero is an unused convention. -/
noncomputable def A403173 (r : ℕ) : ℕ :=
  gapMax (Nat.nth Nat.Prime (r-1)) (Nat.nth Nat.Prime r)

theorem indexed_gap_nextPrime {r : ℕ} (hr : 0 < r) :
    NextPrime (Nat.nth Nat.Prime (r-1)) (Nat.nth Nat.Prime r) := by
  refine ⟨Nat.nth_mem_of_infinite primes_infinite r,
    (Nat.nth_strictMono primes_infinite) (by omega), ?_⟩
  intro p hp hlt
  by_contra hnot
  have hle := Nat.le_nth_of_lt_nth_succ
    (p := Nat.Prime) (k := r-1)
    (by rw [show r-1+1 = r by omega]; omega : p < Nat.nth Nat.Prime (r-1+1))
    hp
  omega

/-- Every composite start and its next prime determine an indexed gap. -/
theorem composite_in_indexed_gap {n q : ℕ} (hn : Composite n)
    (hq : NextPrime n q) :
    ∃ r : ℕ, 0 < r ∧ Nat.nth Nat.Prime (r-1) < n ∧
      Nat.nth Nat.Prime r = q := by
  let r := Nat.count Nat.Prime q
  have hrq : Nat.nth Nat.Prime r = q := Nat.nth_count hq.1
  have hr : 0 < r := by
    by_contra h
    have hr0 : r = 0 := by omega
    rw [hr0, Nat.nth_prime_zero_eq_two] at hrq
    have := hn.1
    have := hq.2.1
    omega
  refine ⟨r,hr,?_,hrq⟩
  by_contra hnot
  have hprime := Nat.nth_mem_of_infinite primes_infinite (r-1)
  have hlt : n < Nat.nth Nat.Prime (r-1) := by
    by_contra h
    have he : n = Nat.nth Nat.Prime (r-1) := by omega
    apply hn.2
    rw [he]
    exact hprime
  have hle := hq.2.2 _ hprime hlt
  have hstrict := (Nat.nth_strictMono primes_infinite)
    (show r-1 < r by omega)
  omega

theorem interior_composite {p q n x : ℕ} (hp : p.Prime)
    (hq : NextPrime p q) (hn : p < n) (hx : x < q) :
    CompositeInterval n x := by
  intro j hj hxj
  refine ⟨by have := hp.two_le; omega, ?_⟩
  intro hjp
  have := hq.2.2 j hjp (by omega)
  omega

/-- Exact unconditional bridge from the OEIS conjecture to the existing
composite-block exclusion proposition. -/
theorem A403173_le_four_iff_compositeExclusion :
    (∀ r : ℕ, 0 < r → A403173 r ≤ 4) ↔ CompositeBlockExclusion := by
  constructor
  · intro h n x hx hc hpc
    have hn := hc n le_rfl (by omega)
    obtain ⟨q,hq⟩ := exists_nextPrime n
    have hxq := (compositeInterval_iff hn hq (by omega)).mp hc
    obtain ⟨r,hr,hnr,hrq⟩ := composite_in_indexed_gap hn hq
    have hb := h r hr
    unfold A403173 at hb
    have hlen := gapMax_le_iff.mp hb n x hnr (by omega)
      (by rw [hrq]; exact hxq) hpc
    omega
  · intro h r hr
    unfold A403173
    apply gapMax_le_iff.mpr
    intro n x hn hnx hx hpc
    by_contra hnot
    have hc := interior_composite
      (Nat.nth_mem_of_infinite primes_infinite (r-1))
      (indexed_gap_nextPrime hr) hn hx
    exact h n x (by omega) hc hpc

theorem A403173_le_four_iff_forcedExclusion :
    (∀ r : ℕ, 0 < r → A403173 r ≤ 4) ↔ ForcedExclusion :=
  A403173_le_four_iff_compositeExclusion.trans forced_iff_composite_exclusion.symm

theorem A403173_le_four_of_twoStep (h : TwoStepExclusion) :
    ∀ r : ℕ, 0 < r → A403173 r ≤ 4 :=
  A403173_le_four_iff_forcedExclusion.mpr (two_step_implies_forced h)

/-- The remaining research goal with the terminal-pair bound as sole
conditional input. A definition of a proposition, NOT a proof or axiom. -/
def TerminalImpliesForcedExclusion : Prop :=
  Brocard.TerminalPairBound → ForcedExclusion

/-- A proof of the remaining research goal would give the desired
conditional OEIS theorem. -/
theorem A403173_le_four_of_terminal
    (bridge : TerminalImpliesForcedExclusion)
    (terminal : Brocard.TerminalPairBound) :
    ∀ r : ℕ, 0 < r → A403173 r ≤ 4 :=
  A403173_le_four_iff_forcedExclusion.mpr (bridge terminal)

/-- The conditional OEIS theorem is exactly as strong as the missing
terminal-to-forced-exclusion implication. -/
theorem conditional_A403173_iff_terminal_bridge :
    (Brocard.TerminalPairBound → ∀ r : ℕ, 0 < r → A403173 r ≤ 4) ↔
      TerminalImpliesForcedExclusion := by
  constructor
  · intro h ht
    exact A403173_le_four_iff_forcedExclusion.mp (h ht)
  · intro h ht
    exact A403173_le_four_of_terminal h ht

#print axioms A403173_le_four_iff_forcedExclusion
#print axioms conditional_A403173_iff_terminal_bridge

end PrimeComplete.Track0
