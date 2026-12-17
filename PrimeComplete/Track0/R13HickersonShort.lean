import PrimeComplete.Track0.Multisets
import PrimeComplete.Track0.R13FactorialConsequences

/-!
# Kernel-only Hickerson short-block classification

The existing factorial-list enumeration has a completeness proof. Replay its
finite check in the kernel and use only the kernel catalogue classification.
The long-block exclusion remains an explicit premise of the last theorem.
-/
namespace PrimeComplete.Track0

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem multiset_check_kernel :
    ∀ k : Fin 5, ∀ n ∈ shortStarts k.val,
      ∀ as ∈ factorialReps 84 (block n k.val) (min 24 (n-1)),
        2 ≤ k.val → AllowedRepresentation n k.val as := by decide +kernel

theorem finite_multiset_certificate_kernel : ShortMultisetCertificate := by
  intro k n hk hk4 hm as hsort hentries he
  have hlt := short_block_lt_factorial25 (short_start_bound hm) hk hk4
  have hpow := two_pow_length_le_prod (fun a ha => (hentries a ha).1)
  have hpos : 0 < (as.map Nat.factorial).prod :=
    lt_of_lt_of_le (by positivity : 0 < 2 ^ as.length) hpow
  have hlen : as.length ≤ 84 := by
    by_contra hnot
    have hbig : 2^84 ≤ (2 : ℕ)^as.length := by
      gcongr <;> omega
    have hnum : (25 : ℕ).factorial < 2^84 := by decide
    omega
  have hcap : ∀ a ∈ as, 2 ≤ a ∧ a ≤ min 24 (n-1) := by
    intro a ha
    obtain ⟨ha2,han⟩ := hentries a ha
    have hd : a.factorial ∣ (as.map Nat.factorial).prod :=
      List.dvd_prod (List.mem_map.mpr ⟨a,ha,rfl⟩)
    have hle := Nat.le_of_dvd hpos hd
    have ha24 : a ≤ 24 := by
      by_contra hnot
      have hf := Nat.factorial_le (show 25 ≤ a by omega)
      omega
    exact ⟨ha2,le_min ha24 (by omega)⟩
  have hf := factorialReps_complete hlen hsort hcap he
  exact multiset_check_kernel ⟨k,by omega⟩ n hm as hf hk


theorem hickerson_of_exclusion_kernel (terminal : Brocard.TerminalPairBound)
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
  have hm := short_start_mem_kernel terminal cert (show 0 < n by dsimp [n]; omega) hk hk4 hpc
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


theorem hickerson_of_product_exclusion_and_kernel_catalogue
    (h : OEIS.A141399 = (KernelSieve.knownStarts.toFinset : Set ℕ))
    (exclude : FactorialProductExclusion)
    {b c a : ℕ} {as : List ℕ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c)
    (hmax : ∀ d ∈ as, d ≤ a) (hmin : ∀ d ∈ as, 2 ≤ d)
    (hsort : (a::as).Pairwise (· ≥ ·)) :
    c.factorial = ((b::a::as).map Nat.factorial).prod ↔
      (b = 7 ∧ c = 9 ∧ a::as = [3,3,2]) ∨
      (b = 14 ∧ c = 16 ∧ a::as = [5,2]) ∨
      (b = 7 ∧ c = 10 ∧ a::as = [6]) ∨
      (b = 7 ∧ c = 10 ∧ a::as = [5,3]) := by
  constructor
  · exact hickerson_of_exclusion_kernel (terminal_of_kernel_closure h)
      (pair_catalogue_of_kernel_closure h) exclude finite_multiset_certificate_kernel
      ha hab hbc hmax hmin hsort
  · intro hr
    rcases hr with ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩ | ⟨rfl,rfl,hr⟩
    all_goals rw [hr] <;> decide +kernel

end PrimeComplete.Track0
