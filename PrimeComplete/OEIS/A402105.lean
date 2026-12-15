import PrimeComplete.Track1.BlockCover

/-!
# The ι_min sequence (proposed OEIS A402105) and the end of A141399

`A402105 n` is the least `k` such that `prime(k)` is the greatest prime
factor of `m*(m+1)` for some `m` with `A002110(n) ≤ m*(m+1) < A002110(n+1)`.

In this project `prime(k) = orderPrime k` (so `prime(1) = 2`) and
`A002110(n) = primorial n`, the product of the first `n` primes.

Main result (`A141399_eq_catalogue_of_A402105`): if `A402105 n > n` for every
`n ≥ 30`, and no prime-complete pair of order 14–29 has `m*(m+1) < A002110(30)`,
then A141399 is exactly the 28 known terms.

The second premise, `NoLowPrimeComplete`, is needed. The hypothesis on
`A402105` speaks only about intervals `n ≥ 30`. A prime-complete pair of order
`r ≤ 29` could in principle lie in an interval below 30, where `A402105 n ≤ n`
holds and says nothing. The premise is a finite computational statement.
-/

namespace PrimeComplete

open scoped BigOperators

/-- `A002110(0) = 1`. -/
theorem primorial_zero : primorial 0 = 1 := by
  have h : primeSupport 0 = ∅ := Finset.card_eq_zero.mp (primeSupport_card 0)
  simp [primorial, h]

/-- `A002110` is monotone. -/
theorem primorial_le_of_le {s r : ℕ} (h : s ≤ r) : primorial s ≤ primorial r :=
  Nat.le_of_dvd (primorial_order_pos r)
    (Finset.prod_dvd_prod_of_subset _ _ _ (primeSupport_subset_of_le h))

/-- `A002110` is unbounded: `N < A002110(N+1)`. -/
theorem lt_primorial_succ (N : ℕ) : N < primorial (N + 1) := by
  have hp : (Nat.nth Nat.Prime N).Prime := Nat.prime_nth_prime N
  have hmem : Nat.nth Nat.Prime N ∈ primeSupport (N + 1) := by
    rw [mem_primeSupport]
    exact ⟨Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self N), hp⟩
  have hdvd : Nat.nth Nat.Prime N ∣ primorial (N + 1) := by
    unfold primorial
    exact Finset.dvd_prod_of_mem _ hmem
  have hle := Nat.le_of_dvd (primorial_order_pos (N + 1)) hdvd
  have h2 := Nat.add_two_le_nth_prime N
  omega

/-- Every positive `x` lies in a primorial interval `[A002110 n, A002110 (n+1))`. -/
theorem exists_primorial_interval {x : ℕ} (hx : 0 < x) :
    ∃ n, primorial n ≤ x ∧ x < primorial (n + 1) := by
  have hex : ∃ k, x < primorial (k + 1) := ⟨x, lt_primorial_succ x⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0, primorial_zero]
    omega
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hmin
    omega

/-- Proposed OEIS A402105 (ι_min): the least `k ≥ 1` such that `prime(k)` is the
greatest prime factor of `m*(m+1)` for some `m` in the `n`-th primorial interval. -/
noncomputable def A402105 (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ m : ℕ, primorial n ≤ m * (m + 1) ∧
    m * (m + 1) < primorial (n + 1) ∧
    _root_.Track1.greatestPrimeFactor (m * (m + 1)) = orderPrime k}

/-- A prime-complete pair of order `r` in interval `n` forces `A402105 n ≤ r ≤ n`. -/
theorem A402105_le_of_primeComplete {r m n : ℕ} (h : primeComplete r m)
    (hlo : primorial n ≤ m * (m + 1)) (hhi : m * (m + 1) < primorial (n + 1)) :
    A402105 n ≤ r ∧ r ≤ n := by
  constructor
  · unfold A402105
    apply Nat.sInf_le
    exact ⟨primeComplete_order_pos h, m, hlo, hhi, primeComplete_gpf_eq_orderPrime h⟩
  by_contra hrn
  have hpos : 0 < m * (m + 1) := Nat.mul_pos (smoothPairs_pos h.1) (Nat.succ_pos m)
  have hP : primorial r ≤ m * (m + 1) :=
    Nat.le_of_dvd hpos (primeComplete_imp_admissible h).2
  have hmono := primorial_le_of_le (show n + 1 ≤ r by omega)
  omega

namespace OEIS
open Track0.KernelSieve

/-- No prime-complete pair of order 14–29 lies below the 30th primorial interval.
This is a finite statement. Every pair of order `r ≥ 30` already satisfies it,
because `A002110(r)` divides `m*(m+1)`. -/
def NoLowPrimeComplete : Prop :=
  ∀ r m : ℕ, 13 < r → r < 30 → primeComplete r m → primorial 30 ≤ m * (m + 1)

/-- Under the A402105 hypothesis, every order above 13 has no prime-complete pair. -/
theorem orderExcluded_of_A402105
    (hA : ∀ n : ℕ, 30 ≤ n → n < A402105 n) (hlow : NoLowPrimeComplete)
    {r : ℕ} (hr : 13 < r) : OrderExcluded r := by
  intro m hm
  have hpos : 0 < m * (m + 1) := Nat.mul_pos (smoothPairs_pos hm.1) (Nat.succ_pos m)
  obtain ⟨n, hlo, hhi⟩ := exists_primorial_interval hpos
  obtain ⟨hAr, hrn⟩ := A402105_le_of_primeComplete hm hlo hhi
  have h30 : 30 ≤ n := by
    by_cases hr30 : r < 30
    · have hbig := hlow r m hr hr30 hm
      by_contra hn
      have hmono := primorial_le_of_le (show n + 1 ≤ 30 by omega)
      omega
    · omega
  have hgt := hA n h30
  omega

/-- If `A402105 n > n` for all `n ≥ 30`, and the finite low-order premise holds,
then A141399 consists of exactly the 28 known terms. -/
theorem A141399_eq_catalogue_of_A402105
    (small : SmallOrderCertificate) (catalogue : RangeCatalogue 1 633556)
    (hA : ∀ n : ℕ, 30 ≤ n → n < A402105 n) (hlow : NoLowPrimeComplete) :
    A141399 = (knownStarts.toFinset : Set ℕ) :=
  A141399_eq_catalogue_of_exclusion small catalogue
    (fun _ hr => orderExcluded_of_A402105 hA hlow hr)

end OEIS
end PrimeComplete
