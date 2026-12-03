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

/-- Exact finite check: for upper bounds `n < 37`, if `4*n# + 1`
is a square, then `n# ≤ 17# = 510510`. This covers all such primorials,
without searching over 633555 candidate starting values.

The check is kernel-decided over the 37 possible natural upper bounds. -/
theorem finite_primorial_square_audit :
    ∀ n : Fin 37,
      (Nat.sqrt (4 * _root_.primorial n.val + 1)) ^ 2 =
        4 * _root_.primorial n.val + 1 →
      _root_.primorial n.val ≤ 510510 := by
  intro n h
  fin_cases n <;> norm_num [_root_.primorial] at h <;> norm_num [_root_.primorial]

/-- The conditional numerical bound on every positive solution to
`m(m+1) = n#`. This uses the terminal hypothesis only to make the
finite check exhaustive. -/
theorem pair_start_le_714 (terminal : Brocard.TerminalPairBound)
    {m n : ℕ} (hm : 0 < m)
    (h : m * (m + 1) = _root_.primorial n) :
    m ≤ 714 := by
  have hn : n < 37 := primorial_index_below_37 terminal hm h
  have hsquare : 4 * _root_.primorial n + 1 = (2 * m + 1) ^ 2 := by
    rw [← h]
    ring
  have hsqrt : (Nat.sqrt (4 * _root_.primorial n + 1)) ^ 2 =
      4 * _root_.primorial n + 1 :=
    (Nat.exists_mul_self' _).mp
      ⟨2 * m + 1, by simpa only [pow_two] using hsquare.symm⟩
  have hP : _root_.primorial n ≤ 510510 :=
    finite_primorial_square_audit ⟨n, hn⟩ hsqrt
  rw [← h] at hP
  by_contra hnot
  have hbig : 715 ≤ m := by omega
  have hlarge : 715 * 716 ≤ m * (m + 1) :=
    Nat.mul_le_mul hbig (by omega)
  norm_num at hlarge
  omega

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
