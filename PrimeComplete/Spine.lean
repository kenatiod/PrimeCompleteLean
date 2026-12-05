import PrimeComplete.WallConjecture
import PrimeComplete.Brocard
import PrimeComplete.Track0.Support

/-!
# Order, OEIS extrema and the wall-to-terminal implication

The order is the number of distinct prime factors. Mathlib's nth prime
is zero-indexed; primeSupport r contains primes strictly below nth Prime r.
No small-order search or wall conjecture is assumed proved.
-/

namespace PrimeComplete

open scoped BigOperators

theorem mem_primeSupport {r p : ℕ} :
    p ∈ primeSupport r ↔ p < Nat.nth Nat.Prime r ∧ p.Prime :=
  Nat.mem_primesBelow

theorem primeSupport_card (r : ℕ) : (primeSupport r).card = r := by
  unfold primeSupport
  rw [Nat.primesBelow_card_eq_primeCounting']
  exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime r

theorem two_mem_primeSupport {r : ℕ} (hr : 0 < r) :
    2 ∈ primeSupport r := by
  apply mem_primeSupport.mpr
  refine ⟨?_, Nat.prime_two⟩
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) hr
  change Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime r at h
  simpa only [Nat.nth_prime_zero_eq_two] using h

theorem smoothPairs_pos {r m : ℕ} (h : m ∈ smoothPairs r) : 0 < m :=
  Nat.pos_of_ne_zero h.1.1

/-- Smoothness is precisely containment of the prime support of the product. -/
theorem smoothPairs_iff {r m : ℕ} :
    m ∈ smoothPairs r ↔
      ∀ p : ℕ, p.Prime → p ∣ m*(m+1) → p ∈ primeSupport r := by
  constructor
  · intro h p hp hd
    rcases hp.dvd_mul.mp hd with hdiv | hdiv
    · exact Nat.mem_factoredNumbers'.mp h.1 p hp hdiv
    · exact Nat.mem_factoredNumbers'.mp h.2 p hp hdiv
  · intro h
    refine ⟨Nat.mem_factoredNumbers'.mpr ?_, Nat.mem_factoredNumbers'.mpr ?_⟩
    · intro p hp hd
      exact h p hp (dvd_mul_of_dvd_left hd _)
    · intro p hp hd
      exact h p hp (dvd_mul_of_dvd_right hd _)

/-- Exact prime support characterization, including positivity automatically. -/
theorem primeComplete_iff_support {r m : ℕ} :
    primeComplete r m ↔
      ∀ p : ℕ, p.Prime → (p ∣ m*(m+1) ↔ p ∈ primeSupport r) := by
  constructor
  · intro h p hp
    exact ⟨smoothPairs_iff.mp h.1 p hp, h.2 p⟩
  · intro h
    refine ⟨smoothPairs_iff.mpr (fun p hp => (h p hp).mp), ?_⟩
    intro p hp
    exact (h p (mem_primeSupport.mp hp).2).mpr hp

theorem primeComplete_order_pos {r m : ℕ} (h : primeComplete r m) :
    0 < r := by
  have h2 := (primeComplete_iff_support.mp h 2 Nat.prime_two).mp
    (Nat.even_mul_succ_self m).two_dvd
  by_contra hn
  have hr : r = 0 := by omega
  simpa [hr, primeSupport, Nat.nth_prime_zero_eq_two] using h2

/-- The natural cutoff b can be replaced by the first prime strictly above b. -/
theorem exists_order_for_cutoff {b : ℕ} (hb : 2 ≤ b) :
    ∃ r : ℕ, 0 < r ∧ ∀ p : ℕ, p.Prime →
      (p ∈ primeSupport r ↔ p ≤ b) := by
  have he : ∃ q : ℕ, q.Prime ∧ b < q := by
    obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (b+1)
    exact ⟨q, hp, by omega⟩
  let q := Nat.find he
  have hq : q.Prime ∧ b < q := Nat.find_spec he
  let r := Nat.count Nat.Prime q
  have hnth : Nat.nth Nat.Prime r = q := Nat.nth_count hq.1
  have hr : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    rw [hz, Nat.nth_prime_zero_eq_two] at hnth
    have := hq.2
    omega
  refine ⟨r, hr, ?_⟩
  intro p hp
  rw [mem_primeSupport, hnth]
  constructor
  · rintro ⟨hlt, _⟩
    by_contra h
    have hmin : q ≤ p := Nat.find_min' he ⟨hp, by omega⟩
    omega
  · intro h
    exact ⟨h.trans_lt hq.2, hp⟩

/-- The indexed order is unique. -/
theorem primeComplete_order_unique {r s m : ℕ}
    (hr : primeComplete r m) (hs : primeComplete s m) : r = s := by
  have he : primeSupport r = primeSupport s := by
    ext p
    constructor
    · intro hp
      exact (primeComplete_iff_support.mp hs p (mem_primeSupport.mp hp).2).mp
        ((primeComplete_iff_support.mp hr p (mem_primeSupport.mp hp).2).mpr hp)
    · intro hp
      exact (primeComplete_iff_support.mp hr p (mem_primeSupport.mp hp).2).mp
        ((primeComplete_iff_support.mp hs p (mem_primeSupport.mp hp).2).mpr hp)
  simpa only [primeSupport_card] using congrArg Finset.card he

theorem pairPrimeComplete_iff_exists_order (m : ℕ) :
    Brocard.PairPrimeComplete m ↔ ∃ r : ℕ, 0 < r ∧ primeComplete r m := by
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨r, hr, hs⟩ := exists_order_for_cutoff hb
    exact ⟨r, hr, primeComplete_iff_support.mpr (fun p hp =>
      (h p hp).trans (hs p hp).symm)⟩
  · rintro ⟨r, hr, h⟩
    let b := Nat.nth Nat.Prime r - 1
    have h2 := (mem_primeSupport.mp (two_mem_primeSupport hr)).1
    refine ⟨b, by dsimp [b]; omega, ?_⟩
    intro p hp
    rw [primeComplete_iff_support.mp h p hp, mem_primeSupport]
    dsimp [b]
    exact ⟨fun h => by omega, fun h => ⟨by omega, hp⟩⟩

theorem pairPrimeComplete_iff_unique_order (m : ℕ) :
    Brocard.PairPrimeComplete m ↔ ∃! r : ℕ, 0 < r ∧ primeComplete r m := by
  rw [pairPrimeComplete_iff_exists_order]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, ⟨hr, h⟩, fun s hs => primeComplete_order_unique hs.2 h⟩
  · rintro ⟨r, hr, _⟩
    exact ⟨r, hr⟩

theorem primorial_order_pos (r : ℕ) : 0 < primorial r := by
  unfold primorial
  exact Finset.prod_pos (fun p hp => (mem_primeSupport.mp hp).2.pos)

theorem primeComplete_imp_admissible {r m : ℕ} (h : primeComplete r m) :
    admissible r m := by
  refine ⟨smoothPairs_pos h.1, ?_⟩
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (mem_primeSupport.mp hp).2.prime
  · exact h.2

theorem admissible_nonempty (r : ℕ) : {m : ℕ | admissible r m}.Nonempty :=
  ⟨primorial r, primorial_order_pos r, dvd_mul_right _ _⟩

theorem A118478_is_admissible (r : ℕ) : admissible r (A118478 r) := by
  exact Nat.csInf_mem (admissible_nonempty r)

theorem A118478_le_of_admissible {r m : ℕ} (h : admissible r m) :
    A118478 r ≤ m :=
  csInf_le (OrderBot.bddBelow _) h

theorem smoothPairs_nonempty {r : ℕ} (hr : 0 < r) :
    (smoothPairs r).Nonempty := by
  refine ⟨1, smoothPairs_iff.mpr ?_⟩
  intro p hp hd
  have hdiv : p ∣ 2 := by simpa using hd
  have hle := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hdiv
  have he : p = 2 := le_antisymm hle hp.two_le
  subst p
  exact two_mem_primeSupport hr

theorem A002072_is_smooth {r : ℕ} (hr : 0 < r) :
    A002072 r ∈ smoothPairs r :=
  (smoothPairs_nonempty hr).csSup_mem (smoothPairs_finite r)

theorem le_A002072_of_smooth {r m : ℕ} (h : m ∈ smoothPairs r) :
    m ≤ A002072 r :=
  le_csSup (smoothPairs_finite r).bddAbove h

theorem primeComplete_squeeze {r m : ℕ} (h : primeComplete r m) :
    A118478 r ≤ m ∧ m ≤ A002072 r :=
  ⟨A118478_le_of_admissible (primeComplete_imp_admissible h),
    le_A002072_of_smooth h.1⟩

theorem wallAt_excludes_primeComplete {r m : ℕ} (h : wallAt r) :
    ¬ primeComplete r m := by
  intro hm
  have hs := primeComplete_squeeze hm
  exact (not_lt_of_ge (hs.1.trans hs.2)) h

/-- A sufficient finite-order obligation. This is not an assumed axiom,
and the existing bounded catalogue does not by itself discharge it. -/
def SmallOrderCertificate : Prop :=
  ∀ r m : ℕ, 0 < r → r ≤ 13 → primeComplete r m → m ≤ 633555

theorem terminalPairBound_of_wall
    (wall : wallConjecture) (small : SmallOrderCertificate) :
    Brocard.TerminalPairBound := by
  intro m hm h
  obtain ⟨r, hr, hc⟩ := (pairPrimeComplete_iff_exists_order m).mp h
  by_cases hsmall : r ≤ 13
  · exact (not_lt_of_ge (small r m hr hsmall hc)) hm
  · exact wallAt_excludes_primeComplete (wall r (by omega)) hc

/-- The bounded certificate is also necessary for the terminal bound. -/
theorem smallOrderCertificate_of_terminal (h : Brocard.TerminalPairBound) :
    SmallOrderCertificate := by
  intro r m hr _ hc
  by_contra hm
  exact h m (by omega) ((pairPrimeComplete_iff_exists_order m).mpr ⟨r, hr, hc⟩)

/-- Under the wall, the terminal conjecture is exactly the finite-order obligation. -/
theorem terminalPairBound_iff_smallOrderCertificate_of_wall (wall : wallConjecture) :
    Brocard.TerminalPairBound ↔ SmallOrderCertificate :=
  ⟨smallOrderCertificate_of_terminal, terminalPairBound_of_wall wall⟩

end PrimeComplete
