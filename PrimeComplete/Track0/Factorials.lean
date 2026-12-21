import PrimeComplete.Track0.Catalogue
import PrimeComplete.Track0.ForcedExtension

/-!
# Track 0: factorial consequences

The long-block hypothesis is a parameter, not an axiom. The short single-
factorial audit is executable. The Hickerson list audit is a separately
named finite-certificate obligation.
-/
namespace PrimeComplete.Track0

def SingleFactorialExclusion : Prop :=
  ∀ n x a : ℕ, n+4 ≤ x → CompositeInterval n x → 2 ≤ a → a < n →
    through n x ≠ a.factorial

def FactorialProductExclusion : Prop :=
  ∀ n x a : ℕ, ∀ as : List ℕ, n+4 ≤ x → CompositeInterval n x →
    2 ≤ a → a < n → (∀ b ∈ as, b ≤ a) →
    through n x ≠ ((a :: as).map Nat.factorial).prod

theorem composite_exclusion_implies_factorial_product
    (h : CompositeBlockExclusion) : FactorialProductExclusion := by
  intro n x a as hx hc ha _ hmax he
  apply h n x hx hc
  rw [he]
  exact pc_factorial_list ha hmax

theorem factorial_product_implies_single (h : FactorialProductExclusion) :
    SingleFactorialExclusion := by
  intro n x a hx hc ha han he
  exact h n x a [] hx hc ha han (by simp) (by simpa using he)

theorem factorial_eq_mul_block (b k : ℕ) :
    (b+k).factorial = b.factorial * block (b+1) k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [show b+(k+1) = (b+k)+1 by omega, Nat.factorial_succ, ih, block_succ]
    ring

theorem cancel_largest_factorial {b c : ℕ} {as : List ℕ}
    (hbc : b ≤ c)
    (h : c.factorial = ((b :: as).map Nat.factorial).prod) :
    block (b+1) (c-b) = (as.map Nat.factorial).prod := by
  have hf := factorial_eq_mul_block b (c-b)
  rw [show b+(c-b) = c by omega] at hf
  simp only [List.map_cons, List.prod_cons] at h
  have he : b.factorial * block (b+1) (c-b) =
      b.factorial * (as.map Nat.factorial).prod := hf.symm.trans h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos b) he

/-- If the block equals a nonempty product of smaller factorials, it
is prime-complete and contains no prime. -/
theorem factorial_block_reduction {n x a : ℕ} {as : List ℕ}
    (ha : 2 ≤ a) (han : a < n) (hmax : ∀ b ∈ as, b ≤ a)
    (h : through n x = ((a :: as).map Nat.factorial).prod) :
    PC (through n x) ∧ CompositeInterval n x := by
  constructor
  · rw [h]
    exact pc_factorial_list ha hmax
  · intro j hj hx
    refine ⟨by omega, ?_⟩
    intro hp
    have hd : j ∣ through n x :=
      (prime_dvd_through_iff hp).mpr ⟨j,hj,hx,dvd_refl j⟩
    rw [h, prime_dvd_factorial_list hp] at hd
    obtain ⟨b, hb, hle⟩ := hd
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · have := hmax b hb
      omega

def shortStarts (k : ℕ) : Finset ℕ :=
  if k = 2 then pairStarts else if k = 3 then tripleStarts
  else if k = 4 then quadrupleStarts else ∅

theorem short_start_mem (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) {n k : ℕ}
    (hn : 0 < n) (hk : 2 ≤ k) (hk' : k ≤ 4)
    (hpc : PC (block n k)) : n ∈ shortStarts k := by
  interval_cases k
  · rw [block_two, pair_pc_iff] at hpc
    exact (pair_classification terminal cert hn).mp hpc
  · simpa [shortStarts] using (triple_classification terminal cert hn).mp hpc
  · simpa [shortStarts] using (quadruple_classification terminal cert hn).mp hpc

theorem short_start_bound {n k : ℕ} (h : n ∈ shortStarts k) : n ≤ 633555 := by
  unfold shortStarts at h
  split at h
  · exact (show ∀ m ∈ pairStarts, m ≤ 633555 by decide) n h
  · split at h
    · exact (show ∀ m ∈ tripleStarts, m ≤ 633555 by decide) n h
    · split at h
      · exact (show ∀ m ∈ quadrupleStarts, m ≤ 633555 by decide) n h
      · simp at h

theorem short_block_lt_factorial25 {n k : ℕ} (hn : n ≤ 633555)
    (hk : 2 ≤ k) (hk' : k ≤ 4) : block n k < (25 : ℕ).factorial := by
  interval_cases k
  · rw [block_two]
    calc
      _ ≤ 633555 * (633555+1) := by gcongr
      _ < _ := by decide
  · rw [block_three]
    calc
      _ ≤ 633555 * (633555+1) * (633555+2) := by gcongr
      _ < _ := by decide
  · rw [block_four]
    calc
      _ ≤ 633555 * (633555+1) * (633555+2) * (633555+3) := by gcongr
      _ < _ := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
/-- Finite audit on the already-classified starting values. -/
theorem short_single_audit :
    ∀ k : Fin 5, ∀ n ∈ shortStarts k.val, ∀ a : Fin 25,
      2 ≤ k.val → 2 ≤ a.val → a.val < n →
      block n k.val = a.val.factorial →
      a.val = 6 ∧ n = 8 ∧ k.val = 3 := by decide +kernel

theorem suranyi_of_exclusion (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) (exclude : SingleFactorialExclusion)
    {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c)
    (he : a.factorial * b.factorial = c.factorial) :
    a = 6 ∧ b = 7 ∧ c = 10 := by
  let k := c-b
  let n := b+1
  have hkn : 2 ≤ k := by dsimp [k]; omega
  have hn : 0 < n := by dsimp [n]; omega
  have hcancel : block n k = a.factorial := by
    have he' : c.factorial = ((b :: [a]).map Nat.factorial).prod := by
      simpa [List.map_cons, List.prod_cons, mul_comm] using he.symm
    have hh := cancel_largest_factorial (by omega : b ≤ c) he'
    simpa [n,k] using hh
  have hthrough : through n c = block n k := by
    unfold through n k
    congr 1
    omega
  have hrepr : through n c = ((a :: []).map Nat.factorial).prod := by
    simpa [hthrough] using hcancel
  have ⟨hpc, hc⟩ := factorial_block_reduction ha (show a < n by dsimp [n]; omega)
    (by simp : ∀ d ∈ ([] : List ℕ), d ≤ a) hrepr
  have hk4 : k ≤ 4 := by
    by_contra hnot
    have hx : n+4 ≤ c := by dsimp [n,k] at *; omega
    exact exclude n c a hx hc ha (by dsimp [n]; omega) (hthrough.trans hcancel)
  rw [hthrough] at hpc
  have hm := short_start_mem terminal cert hn hkn hk4 hpc
  have hlt := short_block_lt_factorial25 (short_start_bound hm) hkn hk4
  have ha25 : a < 25 := by
    by_contra hnot
    have hf := Nat.factorial_le (show 25 ≤ a by omega)
    omega
  obtain ⟨hA,hN,hK⟩ := short_single_audit ⟨k,by omega⟩ n hm
    ⟨a,ha25⟩ hkn ha (by dsimp [n]; omega) hcancel
  dsimp [n,k] at hN hK
  exact ⟨hA, by omega, by omega⟩

theorem suranyi_of_forced_exclusion (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) (exclude : ForcedExclusion)
    {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c)
    (he : a.factorial * b.factorial = c.factorial) :
    a = 6 ∧ b = 7 ∧ c = 10 :=
  suranyi_of_exclusion terminal cert
    (factorial_product_implies_single
      (composite_exclusion_implies_factorial_product (forced_iff_composite_exclusion.mp exclude)))
    ha hab hbc he

/-- Explicit finite audit obligation for the sorted factorial multisets.
This proposition is not a declaration of the audit as proved. -/
def ShortMultisetCertificate : Prop :=
  ∀ k n : ℕ, 2 ≤ k → k ≤ 4 → n ∈ shortStarts k →
    ∀ as : List ℕ, as.Pairwise (· ≥ ·) →
      (∀ a ∈ as, 2 ≤ a ∧ a < n) →
      block n k = (as.map Nat.factorial).prod →
      (n = 8 ∧ k = 2 ∧ as = [3,3,2]) ∨
      (n = 15 ∧ k = 2 ∧ as = [5,2]) ∨
      (n = 8 ∧ k = 3 ∧ as = [6]) ∨
      (n = 8 ∧ k = 3 ∧ as = [5,3])

/-- Conditional Hickerson reduction; the finite multiset certificate is
still an explicit argument, as is the long-block theorem. -/
theorem hickerson_of_exclusion (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) (exclude : FactorialProductExclusion)
    (audit : ShortMultisetCertificate)
    {b c a : ℕ} {as : List ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c)
    (hmax : ∀ d ∈ as, d ≤ a) (hmin : ∀ d ∈ as, 2 ≤ d)
    (hsort : (a::as).Pairwise (· ≥ ·))
    (he : c.factorial = ((b::a::as).map Nat.factorial).prod) :
    (b = 7 ∧ c = 9 ∧ a::as = [3,3,2]) ∨
    (b = 14 ∧ c = 16 ∧ a::as = [5,2]) ∨
    (b = 7 ∧ c = 10 ∧ a::as = [6]) ∨
    (b = 7 ∧ c = 10 ∧ a::as = [5,3]) := by
  let n := b+1
  let k := c-b
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hcancel : block n k = ((a::as).map Nat.factorial).prod :=
    cancel_largest_factorial (by omega) he
  have hthrough : through n c = block n k := by
    unfold through n k
    congr 1
    omega
  have hrepr := hthrough.trans hcancel
  have ⟨hpc,hcomp⟩ := factorial_block_reduction ha
    (show a < n by dsimp [n]; omega) hmax hrepr
  have hk4 : k ≤ 4 := by
    by_contra hnot
    exact exclude n c a as (by dsimp [n,k] at *; omega) hcomp ha
      (by dsimp [n]; omega) hmax hrepr
  rw [hthrough] at hpc
  have hm := short_start_mem terminal cert (show 0 < n by dsimp [n]; omega) hk hk4 hpc
  have hentries : ∀ d ∈ a::as, 2 ≤ d ∧ d < n := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨ha, by dsimp [n]; omega⟩
    · exact ⟨hmin d hd, by have := hmax d hd; dsimp [n]; omega⟩
  rcases audit k n hk hk4 hm (a::as) hsort hentries hcancel with h | h | h | h
  · obtain ⟨hn,hk,he⟩ := h
    dsimp [n,k] at hn hk
    exact Or.inl ⟨by omega,by omega,he⟩
  · obtain ⟨hn,hk,he⟩ := h
    dsimp [n,k] at hn hk
    exact Or.inr (Or.inl ⟨by omega,by omega,he⟩)
  · obtain ⟨hn,hk,he⟩ := h
    dsimp [n,k] at hn hk
    exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,he⟩))
  · obtain ⟨hn,hk,he⟩ := h
    dsimp [n,k] at hn hk
    exact Or.inr (Or.inr (Or.inr ⟨by omega,by omega,he⟩))

example : (6 : ℕ).factorial * (7 : ℕ).factorial = (10 : ℕ).factorial := by decide
example : (9 : ℕ).factorial = ([7,3,3,2].map Nat.factorial).prod := by decide
example : (10 : ℕ).factorial = ([7,5,3].map Nat.factorial).prod := by decide
example : (16 : ℕ).factorial = ([14,5,2].map Nat.factorial).prod := by decide

end PrimeComplete.Track0
