import PrimeComplete.PellCertificate
import PrimeComplete.Track0.KernelSieveCatalogue
import PrimeComplete.OEIS.A141399Basic

/-! Mathematical assembly of the independently checked finite certificates.
The reverse inclusion uses the twelfth primorial cutoff. -/

namespace PrimeComplete.OEIS
open Track0.KernelSieve

theorem primeComplete_order_eq_card {r m : ℕ} (h : primeComplete r m) :
    (m*(m+1)).primeFactors.card = r := by
  have hm := smoothPairs_pos h.1
  have hn : m*(m+1) ≠ 0 := by positivity
  have he : (m*(m+1)).primeFactors = primeSupport r := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero hn]
    constructor
    · rintro ⟨hp,hd⟩
      exact (primeComplete_iff_support.mp h p hp).mp hd
    · intro hp
      have hprime := (mem_primeSupport.mp hp).2
      exact ⟨hprime,(primeComplete_iff_support.mp h p hprime).mpr hp⟩
  rw [he, primeSupport_card]

theorem bounded_primeComplete_order_le_eleven {r m : ℕ}
    (hb : m ≤ 633555) (h : primeComplete r m) : r ≤ 11 := by
  have hm := smoothPairs_pos h.1
  have hn : 0 < m*(m+1) := by positivity
  have hmul : m*(m+1) ≤ 633555*(633555+1) := by gcongr
  have hbound : m*(m+1) < 7420738134810 := by omega
  obtain ⟨b,_,hs⟩ := (pairPrimeComplete_iff_exists_order m).mpr
    ⟨r,primeComplete_order_pos h,h⟩
  have hb37 := cutoff_lt_37 hn hbound hs
  have hsub : primeSupport r ⊆ PellCertificate.smallSupport 11 := by
    intro p hp
    have hprime := (mem_primeSupport.mp hp).2
    have hd := (primeComplete_iff_support.mp h p hprime).mpr hp
    have hle := (hs p hprime).mp hd
    change p ∈ (37 : ℕ).primesBelow
    exact Nat.mem_primesBelow.mpr ⟨by omega,hprime⟩
  rw [PellCertificate.smallSupport_eq (r := 11) (by decide)] at hsub
  simpa only [primeSupport_card] using Finset.card_le_card hsub

theorem order_le_13_eq_catalogue_of_certificates
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    {m : ℕ | ∃ r : ℕ, 0 < r ∧ r ≤ 13 ∧ primeComplete r m} =
      (knownStarts.toFinset : Set ℕ) := by
  ext m
  change (∃ r : ℕ, 0 < r ∧ r ≤ 13 ∧ primeComplete r m) ↔
    m ∈ knownStarts.toFinset
  rw [List.mem_toFinset]
  constructor
  · rintro ⟨r,hr,hr13,h⟩
    have hm := smoothPairs_pos h.1
    have hb := small r m hr hr13 h
    exact (catalogue m (by omega) (by omega)).mp
      ((pairPrimeComplete_iff_exists_order m).mpr ⟨r,hr,h⟩)
  · intro hk
    obtain ⟨hm,hb⟩ := knownStarts_valid m hk
    have hc := (catalogue m (by omega) (by omega)).mpr hk
    obtain ⟨r,hr,h⟩ := (pairPrimeComplete_iff_exists_order m).mp hc
    have h11 := bounded_primeComplete_order_le_eleven hb h
    exact ⟨r,hr,by omega,h⟩

theorem A141399_order_le_13_of_certificates
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556) :
    {m : ℕ | m ∈ A141399 ∧ (m*(m+1)).primeFactors.card ≤ 13} =
      (knownStarts.toFinset : Set ℕ) := by
  rw [← order_le_13_eq_catalogue_of_certificates small catalogue]
  ext m
  change ((0 < m ∧ Brocard.PairPrimeComplete m) ∧
    (m*(m+1)).primeFactors.card ≤ 13) ↔
    ∃ r : ℕ, 0 < r ∧ r ≤ 13 ∧ primeComplete r m
  constructor
  · rintro ⟨⟨_,hp⟩,hc⟩
    obtain ⟨r,hr,h⟩ := (pairPrimeComplete_iff_exists_order m).mp hp
    rw [primeComplete_order_eq_card h] at hc
    exact ⟨r,hr,hc,h⟩
  · rintro ⟨r,hr,h13,h⟩
    exact ⟨⟨smoothPairs_pos h.1,
      (pairPrimeComplete_iff_exists_order m).mpr ⟨r,hr,h⟩⟩,
      (primeComplete_order_eq_card h).trans_le h13⟩

theorem A141399_eq_catalogue_of_certificates
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556)
    (wall : wallConjecture) : A141399 = (knownStarts.toFinset : Set ℕ) := by
  rw [← order_le_13_eq_catalogue_of_certificates small catalogue]
  ext m
  change (0 < m ∧ Brocard.PairPrimeComplete m) ↔
    ∃ r : ℕ, 0 < r ∧ r ≤ 13 ∧ primeComplete r m
  constructor
  · rintro ⟨_,hp⟩
    obtain ⟨r,hr,h⟩ := (pairPrimeComplete_iff_exists_order m).mp hp
    have h13 : r ≤ 13 := by
      by_contra hn
      exact wallAt_excludes_primeComplete (wall r (by omega)) h
    exact ⟨r,hr,h13,h⟩
  · rintro ⟨r,hr,_,h⟩
    exact ⟨smoothPairs_pos h.1,
      (pairPrimeComplete_iff_exists_order m).mpr ⟨r,hr,h⟩⟩

/-- Convert the certified finite-list cardinality to the corresponding set
cardinality without simplifying away the finset coercion. -/
theorem knownStarts_ncard : (knownStarts.toFinset : Set ℕ).ncard = 28 := by
  rw [Set.ncard_coe_finset]
  exact knownStarts_card

/-- Every catalogue product has no prime divisor greater than 19.
Check only divisibility by the ninth prime, using the already
certified prime-completeness of catalogue members to exclude all higher
orders. This avoids factoring large integers in kernel reduction. -/
theorem knownStarts_not_dvd_23 :
    ∀ m ∈ knownStarts, ¬ 23 ∣ m*(m+1) := by decide +kernel

/-- A catalogue member of A141399 has order at most eight. -/
theorem knownStarts_order_le_eight {m : ℕ} (hk : m ∈ knownStarts)
    (hm : m ∈ A141399) : (m*(m+1)).primeFactors.card ≤ 8 := by
  have hp : Brocard.PairPrimeComplete m := hm.2
  obtain ⟨r, hr, hc⟩ := (pairPrimeComplete_iff_exists_order m).mp hp
  rw [primeComplete_order_eq_card hc]
  by_contra hn
  have h23 : 23 ∈ primeSupport r := by
    have hsub : primeSupport 9 ⊆ primeSupport r := by
      intro p h
      rw [mem_primeSupport] at h ⊢
      have hmono := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
        (show 9 ≤ r by omega)
      exact ⟨h.1.trans_le hmono, h.2⟩
    apply hsub
    rw [← PellCertificate.smallSupport_eq (r := 9) (by decide)]
    decide +kernel
  exact knownStarts_not_dvd_23 m hk
    ((primeComplete_iff_support.mp hc 23 (by decide)).mpr h23)

/-- Exclusion of orders 9–13 from any verified classification through 13. -/
theorem A141399_order_gap_of_catalogue
    (hcat : {m : ℕ | m ∈ A141399 ∧ (m*(m+1)).primeFactors.card ≤ 13} =
      (knownStarts.toFinset : Set ℕ))
    {m : ℕ} (hm : m ∈ A141399) :
    (m*(m+1)).primeFactors.card ≤ 8 ∨ 14 ≤ (m*(m+1)).primeFactors.card := by
  by_cases h13 : (m*(m+1)).primeFactors.card ≤ 13
  · left
    have h : m ∈ {m : ℕ | m ∈ A141399 ∧ (m*(m+1)).primeFactors.card ≤ 13} :=
      ⟨hm,h13⟩
    rw [hcat] at h
    change m ∈ knownStarts.toFinset at h
    exact knownStarts_order_le_eight (List.mem_toFinset.mp h) hm
  · right
    omega

end PrimeComplete.OEIS
