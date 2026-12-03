import PrimeComplete.Brocard
import Mathlib

/-!
# Last consecutive product that is a primorial (conditional)

This module proves, **assuming** that no prime-complete consecutive product
starts above 633555, that the greatest positive starting value of two
consecutive integers whose product is a primorial is 714:

  714 * 715 = 510510 = 17# = P₇.

The hypothesis is exactly `Brocard.TerminalPairBound`, already used for the
conditional Erdős #398 result. It is not proved or introduced as an axiom.

We use Mathlib's `_root_.primorial n`: the product of all primes at most `n`.
Its possible values are exactly the ordinary primorials `P_r` (with
duplicates for composite upper bounds). This lets us use the library lemma
`Nat.Prime.dvd_primorial_iff` and avoid assuming a second notion of
prime-completeness.
-/

namespace PrimeComplete.PrimorialPairs

/-- A product equal to a genuine primorial is prime-complete. The
`n < 2` case is impossible for a *positive* consecutive pair. -/
theorem pair_complete_of_primorial {m n : ℕ}
    (hm : 0 < m) (h : m * (m + 1) = _root_.primorial n) :
    Brocard.PairPrimeComplete m := by
  have hn : 2 ≤ n := by
    by_contra hnot
    have hnle : n ≤ 1 := by omega
    have hsmall : _root_.primorial n = 1 := by
      interval_cases n <;> simp
    rw [hsmall] at h
    nlinarith
  refine ⟨n, hn, ?_⟩
  intro p hp
  rw [h]
  exact hp.dvd_primorial_iff

/-- Every positive consecutive primorial pair lies under the **conjectural**
terminal bound, given that bound as an explicit hypothesis. -/
theorem pair_start_le_633555 (terminal : Brocard.TerminalPairBound)
    {m n : ℕ} (hm : 0 < m)
    (h : m * (m + 1) = _root_.primorial n) :
    m ≤ 633555 := by
  by_contra hnot
  exact terminal m (by omega) (pair_complete_of_primorial hm h)

/-- The primorial of 37 already exceeds the largest product allowed by the
terminal-value hypothesis. Therefore only primorial upper bounds below 37
need be checked. -/
theorem primorial_index_below_37 (terminal : Brocard.TerminalPairBound)
    {m n : ℕ} (hm : 0 < m)
    (h : m * (m + 1) = _root_.primorial n) :
    n < 37 := by
  have hmle : m ≤ 633555 := pair_start_le_633555 terminal hm h
  have hprod : _root_.primorial n ≤ 401392571580 := by
    rw [← h]
    calc
      m * (m + 1) ≤ 633555 * (633555 + 1) :=
        Nat.mul_le_mul hmle (Nat.add_le_add_right hmle 1)
      _ = 401392571580 := by norm_num
  have h37 : _root_.primorial 37 = 7420738134810 := by decide
  by_contra hnot
  have hmono : _root_.primorial 37 ≤ _root_.primorial n :=
    _root_.primorial_mono (by omega : 37 ≤ n)
  rw [h37] at hmono
  omega

/-! ## Exhaustive finite primorial audit

For n < 37, the entire primorial range consists of twelve distinct values.
We verify this by reduction in 37 closed natural-number cases. To exclude
the four values greater than 510510 we use explicit gaps between consecutive products;
no `Nat.sqrt`, floating-point arithmetic, untrusted external search or
unproved certificate is needed.
-/

/-- The twelve possible primorial values whose upper bound is less than 37.
The proof evaluates the 37 individual finite cases in Lean's kernel. -/
theorem finite_primorial_value_audit (n : ℕ) (hn : n < 37) :
    _root_.primorial n = 1 ∨
    _root_.primorial n = 2 ∨
    _root_.primorial n = 6 ∨
    _root_.primorial n = 30 ∨
    _root_.primorial n = 210 ∨
    _root_.primorial n = 2310 ∨
    _root_.primorial n = 30030 ∨
    _root_.primorial n = 510510 ∨
    _root_.primorial n = 9699690 ∨
    _root_.primorial n = 223092870 ∨
    _root_.primorial n = 6469693230 ∨
    _root_.primorial n = 200560490130 := by
  interval_cases n <;> decide

/-- If a consecutive product is at most 510510, its starting value is
at most 714. -/
private theorem start_le_714_of_small_product {m : ℕ}
    (h : m * (m + 1) ≤ 510510) : m ≤ 714 := by
  by_contra hnot
  have hbig : 715 ≤ m := by omega
  have hlarge : 715 * 716 ≤ m * (m + 1) :=
    Nat.mul_le_mul hbig (Nat.add_le_add_right hbig 1)
  omega

/-- No integer consecutive product lies strictly between
`k(k+1)` and `(k+1)(k+2)`. -/
private theorem no_pair_between {m k q : ℕ}
    (hlo : k * (k + 1) < q)
    (hhi : q < (k + 1) * (k + 2))
    (h : m * (m + 1) = q) : False := by
  by_cases hm : m ≤ k
  · have hprod : m * (m + 1) ≤ k * (k + 1) :=
      Nat.mul_le_mul hm (Nat.add_le_add_right hm 1)
    rw [h] at hprod
    omega
  · have hbig : k + 1 ≤ m := by omega
    have hprod : (k + 1) * (k + 2) ≤ m * (m + 1) :=
      Nat.mul_le_mul hbig (by omega)
    rw [h] at hprod
    omega

/-- Exact finite exclusion: among all primorials whose bound is below 37,
no consecutive primorial product has starting value greater than 714.
The four primorials greater than 510510 are each strictly between two consecutive products. -/
theorem finite_primorial_pair_audit {m n : ℕ}
    (hn : n < 37) (h : m * (m + 1) = _root_.primorial n) :
    m ≤ 714 := by
  rcases finite_primorial_value_audit n hn with hP | hP | hP | hP | hP | hP | hP | hP | hP | hP | hP | hP
  · apply start_le_714_of_small_product
    rw [h, hP] <;> norm_num
  · apply start_le_714_of_small_product
    rw [h, hP] <;> norm_num
  · apply start_le_714_of_small_product
    rw [h, hP] <;> norm_num
  · apply start_le_714_of_small_product
    rw [h, hP] <;> norm_num
  · apply start_le_714_of_small_product
    rw [h, hP] <;> norm_num
  · apply start_le_714_of_small_product
    rw [h, hP] <;> norm_num
  · apply start_le_714_of_small_product
    rw [h, hP] <;> norm_num
  · apply start_le_714_of_small_product
    rw [h, hP] <;> norm_num
  · exfalso
    exact no_pair_between (m := m) (k := 3113) (q := 9699690)
      (by norm_num) (by norm_num) (by simpa only [hP] using h)
  · exfalso
    exact no_pair_between (m := m) (k := 14935) (q := 223092870)
      (by norm_num) (by norm_num) (by simpa only [hP] using h)
  · exfalso
    exact no_pair_between (m := m) (k := 80433) (q := 6469693230)
      (by norm_num) (by norm_num) (by simpa only [hP] using h)
  · exfalso
    exact no_pair_between (m := m) (k := 447839) (q := 200560490130)
      (by norm_num) (by norm_num) (by simpa only [hP] using h)

/-- The conditional numerical bound on every positive solution to
`m(m+1) = n#`. This uses the terminal hypothesis only to make the
finite arithmetic audit exhaustive. -/
theorem pair_start_le_714 (terminal : Brocard.TerminalPairBound)
    {m n : ℕ} (hm : 0 < m)
    (h : m * (m + 1) = _root_.primorial n) :
    m ≤ 714 := by
  have hn : n < 37 := primorial_index_below_37 terminal hm h
  exact finite_primorial_pair_audit hn h

/-- **Conditional maximum theorem.**
If 633555 is the last prime-complete consecutive-pair starting value,
then 714 is the greatest positive starting value whose consecutive product
is a primorial. Here `_root_.primorial n` runs through precisely the usual
primorial values, including `P₇ = 17#`. -/
theorem greatest_consecutive_primorial_of_terminal
    (terminal : Brocard.TerminalPairBound) :
    IsGreatest
      {m : ℕ | 0 < m ∧ ∃ n : ℕ, m * (m + 1) = _root_.primorial n}
      714 := by
  constructor
  · exact ⟨by norm_num, 17, by decide⟩
  · intro m hm
    obtain ⟨hpos, n, hpair⟩ := hm
    exact pair_start_le_714 terminal hpos hpair

end PrimeComplete.PrimorialPairs

#print axioms PrimeComplete.PrimorialPairs.greatest_consecutive_primorial_of_terminal
