import PrimeComplete.Track0.R13FactorialCertificates
import PrimeComplete.Track0.KernelSieveCatalogue
import PrimeComplete.OEIS.A141399Basic

/-!
# Kernel-only single factorial consequences

Keep the previously native short-block computations out of the dependency
chain. The catalogue equality is exactly the conclusion of R13Closure.
-/
namespace PrimeComplete.Track0

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem triple_filter_kernel :
    ∀ n : Fin 795, (W n.val ∈ pairStarts ↔ n.val ∈ tripleStarts) := by decide +kernel

theorem quadruple_filter_kernel :
    ∀ n : Fin 1125, (V n.val ∈ pairStarts ↔ n.val ∈ quadrupleStarts) := by decide +kernel

theorem triple_classification_kernel (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) {n : ℕ} (hn : 0 < n) :
    PC (block n 3) ↔ n ∈ tripleStarts := by
  have hw : 0 < W n := by unfold W; positivity
  constructor
  · intro h
    have hb := m3_bound terminal h
    have hm := (pair_classification terminal cert hw).mp ((m3_map n).mp h)
    exact (triple_filter_kernel ⟨n, by omega⟩).mp hm
  · intro h
    have hb : n < 795 := (show ∀ m ∈ tripleStarts, m < 795 by decide) n h
    have hm := (triple_filter_kernel ⟨n, hb⟩).mpr h
    exact (m3_map n).mpr ((pair_classification terminal cert hw).mpr hm)

theorem quadruple_classification_kernel (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) {n : ℕ} (hn : 0 < n) :
    PC (block n 4) ↔ n ∈ quadrupleStarts := by
  have hv : 0 < V n := by
    have h := two_mul_V n
    have hp : 0 < n * (n+3) := by positivity
    omega
  constructor
  · intro h
    have hb := m4_bound terminal h
    have hm := (pair_classification terminal cert hv).mp ((m4_map n).mp h)
    exact (quadruple_filter_kernel ⟨n, by omega⟩).mp hm
  · intro h
    have hb : n < 1125 := (show ∀ m ∈ quadrupleStarts, m < 1125 by decide) n h
    have hm := (quadruple_filter_kernel ⟨n, hb⟩).mpr h
    exact (m4_map n).mpr ((pair_classification terminal cert hv).mpr hm)

theorem short_start_mem_kernel (terminal : Brocard.TerminalPairBound)
    (cert : PairCatalogueCertificate) {n k : ℕ}
    (hn : 0 < n) (hk : 2 ≤ k) (hk' : k ≤ 4)
    (hpc : PC (block n k)) : n ∈ shortStarts k := by
  interval_cases k
  · rw [block_two, pair_pc_iff] at hpc
    exact (pair_classification terminal cert hn).mp hpc
  · simpa [shortStarts] using (triple_classification_kernel terminal cert hn).mp hpc
  · simpa [shortStarts] using (quadruple_classification_kernel terminal cert hn).mp hpc

theorem short_single_audit_kernel :
    ∀ k : Fin 5, ∀ n ∈ shortStarts k.val, ∀ a : Fin 25,
      2 ≤ k.val → 2 ≤ a.val → a.val < n →
      block n k.val = a.val.factorial →
      a.val = 6 ∧ n = 8 ∧ k.val = 3 := by decide +kernel

theorem suranyi_of_exclusion_kernel (terminal : Brocard.TerminalPairBound)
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
  have hm := short_start_mem_kernel terminal cert hn hkn hk4 hpc
  have hlt := short_block_lt_factorial25 (short_start_bound hm) hkn hk4
  have ha25 : a < 25 := by
    by_contra hnot
    have hf := Nat.factorial_le (show 25 ≤ a by omega)
    omega
  obtain ⟨hA,hN,hK⟩ := short_single_audit_kernel ⟨k,by omega⟩ n hm
    ⟨a,ha25⟩ hkn ha (by dsimp [n]; omega) hcancel
  dsimp [n,k] at hN hK
  exact ⟨hA, by omega, by omega⟩


theorem pairStarts_eq_kernelCatalogue :
    pairStarts = KernelSieve.knownStarts.toFinset := by decide +kernel

theorem pair_catalogue_of_kernel_closure
    (h : OEIS.A141399 = (KernelSieve.knownStarts.toFinset : Set ℕ)) :
    PairCatalogueCertificate := by
  intro n hn _
  rw [pairStarts_eq_kernelCatalogue]
  constructor
  · intro hp
    have hm : n ∈ OEIS.A141399 := ⟨hn, hp⟩
    rw [h] at hm
    exact hm
  · intro hm
    have hm' : n ∈ OEIS.A141399 := by rw [h]; exact hm
    exact hm'.2

theorem terminal_of_kernel_closure
    (h : OEIS.A141399 = (KernelSieve.knownStarts.toFinset : Set ℕ)) :
    Brocard.TerminalPairBound := by
  intro n hn hp
  have hm : n ∈ OEIS.A141399 := ⟨by omega,hp⟩
  rw [h] at hm
  change n ∈ KernelSieve.knownStarts.toFinset at hm
  have hle := (KernelSieve.knownStarts_valid n (List.mem_toFinset.mp hm)).2
  omega

theorem suranyi_of_R13_and_kernel_catalogue
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (h : OEIS.A141399 = (KernelSieve.knownStarts.toFinset : Set ℕ))
    {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c)
    (he : a.factorial * b.factorial = c.factorial) :
    a = 6 ∧ b = 7 ∧ c = 10 :=
  suranyi_of_exclusion_kernel (terminal_of_kernel_closure h)
    (pair_catalogue_of_kernel_closure h) (single_factorial_exclusion_of_R13 hX)
    ha hab hbc he

theorem suranyi_of_R13_and_kernel_catalogue_iff
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    (h : OEIS.A141399 = (KernelSieve.knownStarts.toFinset : Set ℕ))
    {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c) :
    a.factorial * b.factorial = c.factorial ↔ a = 6 ∧ b = 7 ∧ c = 10 := by
  constructor
  · exact suranyi_of_R13_and_kernel_catalogue hX h ha hab hbc
  · rintro ⟨rfl,rfl,rfl⟩
    decide +kernel

end PrimeComplete.Track0
