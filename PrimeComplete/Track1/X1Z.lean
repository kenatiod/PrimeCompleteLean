/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ken Clements
-/
import Mathlib.NumberTheory.Chebyshev
import PrimeComplete.Spine
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Track 1: the xyz conjecture implies A141399 is finite

This port of Track1XYZ/PrimeCompleteX1Z.lean uses the main pinned Mathlib.
Write `P⁺(m)` for `greatestPrimeFactor m`, with the same conventions at
zero and one as the newer Mathlib `Nat.maxPrimeFac`. The independent
package is retained as a reference; no toolchain is changed.

## The conjectures, as hypotheses

* `XYZ`: part (a) of the Lagarias–Soundararajan xyz conjecture with smoothness exponent above 1.
  For some `κ > 1`, only finitely many primitive positive solutions of `X + Y = Z` have
  `P⁺(XYZ) < (log Z)^κ`. This is what `κ₀ > 1` says. The strong form `κ₀ = 3/2` implies it; the
  weak forms do not, and abc gives only `κ₀ ≥ 1`. It is stated for positive triples, which is
  weaker than the published conjecture, so the theorems below are slightly stronger for it.
  (J. C. Lagarias and K. Soundararajan, *Smooth solutions to the abc equation: the xyz
  Conjecture*, J. Théor. Nombres Bordeaux 23 (2011).)
* `X1Z`: the case `Y = 1` (`X = n`, `Z = n + 1`). For some `κ > 1`, only finitely many `n` have
  `P⁺(n (n+1)) < (log (n+1))^κ`.

## Results

* `x1z_of_xyz`: `XYZ → X1Z`.
* `maxPrimeFac_le_log` (**unconditional**): if `n (n+1)` is prime-complete with large enough
  greatest prime factor `P`, then `P ≤ (4 / log 2) · log (n+1)`. The proof uses `P# ∣ n (n+1)` and
  Chebyshev's lower bound for `θ`; no Størmer and no prime number theorem.
* `finite_of_x1z`: `X1Z →` only finitely many `n` have `n (n+1)` prime-complete. Small greatest
  prime factors are covered by `X1Z` itself, so Størmer's theorem is not needed.
* `finite_of_xyz`: `XYZ →` the same.

These give finiteness, not the last term: the threshold implicit in `X1Z` is not effective, so
they cannot show that 633555 is the last term of A141399.
-/

open Real Filter Asymptotics Nat Topology

namespace Track1

/-- Project-local compatibility interface for Mathlib's newer maxPrimeFac.
The exceptional inputs 0 and 1 return themselves. -/
def greatestPrimeFactor (n : ℕ) : ℕ :=
  if h : n.primeFactors.Nonempty then n.primeFactors.max' h else n

@[simp] theorem greatestPrimeFactor_zero : greatestPrimeFactor 0 = 0 := by
  simp [greatestPrimeFactor]

@[simp] theorem greatestPrimeFactor_one : greatestPrimeFactor 1 = 1 := by
  simp [greatestPrimeFactor]

theorem greatestPrimeFactor_mem {n : ℕ} (hn : 1 < n) :
    greatestPrimeFactor n ∈ n.primeFactors := by
  have h := Nat.nonempty_primeFactors.mpr hn
  unfold greatestPrimeFactor
  rw [dif_pos h]
  exact Finset.max'_mem _ _

theorem greatestPrimeFactor_prime {n : ℕ} (hn : 1 < n) :
    (greatestPrimeFactor n).Prime :=
  Nat.prime_of_mem_primeFactors (greatestPrimeFactor_mem hn)

theorem greatestPrimeFactor_dvd {n : ℕ} : greatestPrimeFactor n ∣ n := by
  unfold greatestPrimeFactor
  split_ifs with h
  · exact Nat.dvd_of_mem_primeFactors (Finset.max'_mem _ h)
  · exact dvd_refl n

theorem le_greatestPrimeFactor {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hd : p ∣ n) : p ≤ greatestPrimeFactor n := by
  have hm := hp.mem_primeFactors hd hn
  unfold greatestPrimeFactor
  rw [dif_pos (show n.primeFactors.Nonempty from ⟨p, hm⟩)]
  exact Finset.le_max' _ _ hm

/-- `n` is prime-complete: `n` is even (so `n > 1`), and every prime not exceeding a prime
factor of `n` also divides `n`. -/
def PrimeComplete (n : ℕ) : Prop :=
  2 ∣ n ∧ n ≠ 0 ∧ ∀ p q, p.Prime → q.Prime → q ∣ n → p ≤ q → p ∣ n

/-- The downward-closed support and bounded-support definitions agree on
all natural numbers, including the degenerate inputs 0 and 1. -/
theorem primeComplete_iff_pc (n : ℕ) :
    PrimeComplete n ↔ _root_.PrimeComplete.Track0.PC n := by
  constructor
  · intro h
    have hn : 1 < n := by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.1) h.1
      omega
    have hp := greatestPrimeFactor_prime hn
    refine ⟨greatestPrimeFactor n, hp.two_le, ?_⟩
    intro p hpp
    exact ⟨le_greatestPrimeFactor h.2.1 hpp,
      fun hle => h.2.2 p _ hpp hp greatestPrimeFactor_dvd hle⟩
  · rintro ⟨b, hb, h⟩
    refine ⟨(h 2 Nat.prime_two).mpr hb, ?_, ?_⟩
    · intro hn
      obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b+1)
      have hle := (h p hp).mp (by simp [hn])
      omega
    · intro p q hp hq hd hpq
      exact (h p hp).mpr (hpq.trans ((h q hq).mp hd))

theorem primeComplete_pair_iff_order (n : ℕ) :
    PrimeComplete (n*(n+1)) ↔
      ∃! r : ℕ, 0 < r ∧ _root_.PrimeComplete.primeComplete r n := by
  rw [primeComplete_iff_pc, _root_.PrimeComplete.Track0.pair_pc_iff,
    _root_.PrimeComplete.pairPrimeComplete_iff_unique_order]

/-- The xyz conjecture with smoothness exponent above 1 (Lagarias–Soundararajan, part (a)),
for primitive positive solutions of `X + Y = Z`. -/
def XYZ : Prop :=
  ∃ κ : ℝ, 1 < κ ∧
    {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1 ∧
      (greatestPrimeFactor (t.1 * t.2.1 * t.2.2) : ℝ) < Real.log t.2.2 ^ κ}.Finite

/-- The `Y = 1` case of `XYZ`: consecutive integers `n`, `n + 1`. -/
def X1Z : Prop :=
  ∃ κ : ℝ, 1 < κ ∧ {n : ℕ | 0 < n ∧ (greatestPrimeFactor (n * (n + 1)) : ℝ) < Real.log ((n : ℝ) + 1) ^ κ}.Finite

/-! ### xyz implies x1z -/

theorem x1z_of_xyz (h : XYZ) : X1Z := by
  obtain ⟨κ, hκ, hfin⟩ := h
  refine ⟨κ, hκ, ?_⟩
  refine (Set.Finite.preimage (f := fun n : ℕ => (n, 1, n + 1)) ?_ hfin).subset ?_
  · intro a _ b _ hab
    simpa using hab
  · rintro n ⟨hn, hlt⟩
    refine ⟨hn, one_pos, rfl, Nat.coprime_one_right n, ?_⟩
    simpa [mul_one, Nat.cast_add, Nat.cast_one] using hlt

/-! ### The unconditional growth bound -/

/-- A prime-complete number is divisible by the primorial of its greatest prime factor. -/
theorem primorial_maxPrimeFac_dvd {m : ℕ} (hm : PrimeComplete m) : primorial (greatestPrimeFactor m) ∣ m := by
  have h1 : 1 < m := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm.2.1) hm.1
    omega
  have hP := greatestPrimeFactor_prime h1
  rw [primorial_eq_prod_primesLE]
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (prime_of_mem_primesLE hp).prime
  · intro p hp
    exact hm.2.2 p _ (prime_of_mem_primesLE hp) hP greatestPrimeFactor_dvd (mem_primesLE.1 hp).1

/-- `θ(P) = log P# ≤ log m` for a prime-complete `m` with greatest prime factor `P`. -/
theorem theta_maxPrimeFac_le {m : ℕ} (hm : PrimeComplete m) :
    Chebyshev.theta ((greatestPrimeFactor m) : ℝ) ≤ Real.log m := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  apply Real.log_le_log (by exact_mod_cast primorial_pos _)
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm.2.1) (primorial_maxPrimeFac_dvd hm)

theorem log_mul_succ_le (n : ℕ) : Real.log ((n * (n + 1) : ℕ) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hpos : (0 : ℝ) < ((n * (n + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn (Nat.succ_pos n)
  have hle : ((n * (n + 1) : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith
  calc Real.log ((n * (n + 1) : ℕ) : ℝ) ≤ Real.log (((n : ℝ) + 1) ^ 2) := Real.log_le_log hpos hle
    _ = 2 * Real.log ((n : ℝ) + 1) := by rw [Real.log_pow]; push_cast; ring

/-- Chebyshev: eventually `θ(x) ≥ (log 2 / 2) x`, from Mathlib's `theta_ge'`. -/
theorem eventually_theta_ge : ∀ᶠ x : ℝ in atTop, Real.log 2 / 2 * x ≤ Chebyshev.theta x := by
  have hlog : (fun x : ℝ => Real.log (x + 2)) =o[atTop] id := by
    have h1 : (fun x : ℝ => Real.log (x + 2)) =o[atTop] (fun x => x + 2) :=
      Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_atTop_add_const_right _ 2 tendsto_id)
    refine h1.trans_isBigO (IsBigO.of_bound 3 ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [norm_eq_abs, id]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  have hsq : (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop] id := by
    have h2 : (fun x : ℝ => Real.sqrt x * Real.log x) =o[atTop] (fun x => Real.sqrt x * x ^ (1 / 2 : ℝ)) :=
      (isBigO_refl Real.sqrt atTop).mul_isLittleO (isLittleO_log_rpow_atTop (by norm_num))
    refine h2.congr' (EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]
    norm_num
  have hsum : (fun x : ℝ => Real.log 2 + Real.log (x + 2) + 2 * (Real.sqrt x * Real.log x)) =o[atTop] id :=
    ((isLittleO_const_id_atTop _).add hlog).add (hsq.const_mul_left 2)
  have hc : (0 : ℝ) < Real.log 2 / 2 := by positivity
  filter_upwards [hsum.bound hc, eventually_ge_atTop (1 : ℝ)] with x hb hx
  have ht := Chebyshev.theta_ge' hx
  simp only [norm_eq_abs, id] at hb
  rw [abs_of_pos (by linarith : (0 : ℝ) < x)] at hb
  have hab := le_abs_self (Real.log 2 + Real.log (x + 2) + 2 * (Real.sqrt x * Real.log x))
  nlinarith

theorem exists_theta_ge_nat : ∃ N : ℕ, ∀ P : ℕ, N ≤ P → Real.log 2 / 2 * P ≤ Chebyshev.theta P := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 eventually_theta_ge
  exact ⟨⌈X⌉₊, fun P hP => hX P (Nat.ceil_le.1 hP)⟩

/-- **Unconditional growth bound.** If `n (n+1)` is prime-complete and its greatest prime factor
`P` is large enough, then `P ≤ (4 / log 2) · log (n+1)`. -/
theorem maxPrimeFac_le_log : ∃ N : ℕ, ∀ n : ℕ, PrimeComplete (n * (n + 1)) →
    N ≤ greatestPrimeFactor (n * (n + 1)) →
      (greatestPrimeFactor (n * (n + 1)) : ℝ) ≤ 4 / Real.log 2 * Real.log ((n : ℝ) + 1) := by
  obtain ⟨N, hN⟩ := exists_theta_ge_nat
  refine ⟨N, fun n hn hPN => ?_⟩
  have key : Real.log 2 / 2 * (greatestPrimeFactor (n * (n + 1)) : ℝ) ≤ 2 * Real.log ((n : ℝ) + 1) :=
    (hN _ hPN).trans ((theta_maxPrimeFac_le hn).trans (log_mul_succ_le n))
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
  linarith

/-! ### x1z implies finiteness -/

/-- **x1z implies A141399 is finite.** -/
theorem finite_of_x1z (h : X1Z) : {n : ℕ | PrimeComplete (n * (n + 1))}.Finite := by
  obtain ⟨κ, hκ, hF⟩ := h
  obtain ⟨N, hN⟩ := maxPrimeFac_le_log
  have hL : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ (κ - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hL
  have hpowκ : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hL
  -- for large n, (log (n+1))^κ exceeds both N and (4 / log 2) log (n+1)
  have hev : ∀ᶠ n : ℕ in atTop, (N : ℝ) < Real.log ((n : ℝ) + 1) ^ κ ∧
      4 / Real.log 2 * Real.log ((n : ℝ) + 1) < Real.log ((n : ℝ) + 1) ^ κ := by
    filter_upwards [hpowκ.eventually_gt_atTop (N : ℝ), hpow.eventually_gt_atTop (4 / Real.log 2),
      hL.eventually_gt_atTop 0] with n h1 h2 h3
    refine ⟨h1, ?_⟩
    have hsplit : Real.log ((n : ℝ) + 1) ^ κ =
        Real.log ((n : ℝ) + 1) ^ (κ - 1) * Real.log ((n : ℝ) + 1) := by
      rw [← Real.rpow_add_one (ne_of_gt h3), sub_add_cancel]
    rw [hsplit]
    exact mul_lt_mul_of_pos_right h2 h3
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  refine (hF.union (Set.finite_lt_nat M)).subset ?_
  intro n hn
  by_contra hnot
  have hMn : M ≤ n := Nat.le_of_not_lt fun h => hnot (Or.inr h)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => hn.2.1 (by simp [h0])
  -- n is not in the exceptional set of X1Z, so P⁺ ≥ (log (n+1))^κ
  have hPL : Real.log ((n : ℝ) + 1) ^ κ ≤ (greatestPrimeFactor (n * (n + 1)) : ℝ) :=
    not_lt.1 fun hlt => hnot (Or.inl ⟨hn0, hlt⟩)
  obtain ⟨h1, h2⟩ := hM n hMn
  by_cases hPN : N ≤ greatestPrimeFactor (n * (n + 1))
  · have hP := hN n hn hPN
    linarith
  · have hlt : (greatestPrimeFactor (n * (n + 1)) : ℝ) < N := by exact_mod_cast Nat.lt_of_not_le hPN
    linarith

/-- **xyz (with κ₀ > 1) implies A141399 is finite.** -/
theorem finite_of_xyz (h : XYZ) : {n : ℕ | PrimeComplete (n * (n + 1))}.Finite :=
  finite_of_x1z (x1z_of_xyz h)

/-- The strictly weaker sufficient growth hypothesis, using log(n+1)
to match the unconditional Chebyshev bound. -/
def LogSeparation : Prop :=
  ∃ C : ℝ, 4 / Real.log 2 < C ∧
    ∀ᶠ n : ℕ in atTop,
      C * Real.log ((n : ℝ) + 1) ≤ (greatestPrimeFactor (n*(n+1)) : ℝ)

/-- Equivalent eventual hypothesis with log n instead. The strict
margin on the constant absorbs the bounded logarithmic shift. -/
def LogSeparationNat : Prop :=
  ∃ C : ℝ, 4 / Real.log 2 < C ∧
    ∀ᶠ n : ℕ in atTop,
      C * Real.log (n : ℝ) ≤ (greatestPrimeFactor (n*(n+1)) : ℝ)

theorem logSeparation_iff_logSeparationNat :
    LogSeparation ↔ LogSeparationNat := by
  have hK : 0 < 4 / Real.log 2 := by positivity
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, ?_⟩
    filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log hnpos (by linarith)) (hK.trans hC).le).trans hn
  · rintro ⟨C, hC, h⟩
    let D : ℝ := (4 / Real.log 2 + C)/2
    have hD : 4 / Real.log 2 < D := by dsimp [D]; linarith
    have hDC : D < C := by dsimp [D]; linarith
    have hDpos := hK.trans hD
    have hgap : 0 < C-D := by linarith
    have hL : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine ⟨D, hD, ?_⟩
    filter_upwards [h, eventually_ge_atTop (1 : ℕ),
      hL.eventually_ge_atTop (D * Real.log 2 / (C-D))] with n hn hn1 hlarge
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    have hlog : Real.log ((n : ℝ)+1) ≤ Real.log 2 + Real.log (n : ℝ) := by
      calc
        Real.log ((n : ℝ)+1) ≤ Real.log (2*(n : ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        _ = _ := Real.log_mul (by norm_num) hnpos.ne'
    have hmul := (div_le_iff₀ hgap).mp hlarge
    have hDlog := mul_le_mul_of_nonneg_left hlog hDpos.le
    nlinarith

/-- X1Z implies the weaker eventual logarithmic separation. -/
theorem logSeparation_of_x1z (h : X1Z) : LogSeparation := by
  obtain ⟨κ, hκ, hF⟩ := h
  let C : ℝ := 4 / Real.log 2 + 1
  refine ⟨C, by dsimp [C]; linarith, ?_⟩
  have hL : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1) ^ (κ-1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hL
  obtain ⟨B, hB⟩ := hF.bddAbove
  filter_upwards [eventually_gt_atTop B, eventually_gt_atTop (0 : ℕ),
    hpow.eventually_ge_atTop C, hL.eventually_gt_atTop 0] with n hnB hn0 hpowC hlog
  have hPL : Real.log ((n : ℝ)+1) ^ κ ≤ (greatestPrimeFactor (n*(n+1)) : ℝ) := by
    by_contra! hh
    exact (not_le_of_gt hnB) (hB (show n ∈ {n : ℕ | 0 < n ∧
      (greatestPrimeFactor (n*(n+1)) : ℝ) < Real.log ((n : ℝ)+1) ^ κ} from ⟨hn0, hh⟩))
  calc
    C * Real.log ((n : ℝ)+1) ≤
        Real.log ((n : ℝ)+1) ^ (κ-1) * Real.log ((n : ℝ)+1) :=
      mul_le_mul_of_nonneg_right hpowC hlog.le
    _ = Real.log ((n : ℝ)+1) ^ κ := by
      rw [← Real.rpow_add_one hlog.ne', sub_add_cancel]
    _ ≤ _ := hPL

/-- Finiteness needs only logarithmic separation, not a power of log. -/
theorem finite_of_logSeparation (h : LogSeparation) :
    {n : ℕ | PrimeComplete (n*(n+1))}.Finite := by
  obtain ⟨C, hC, hsep⟩ := h
  obtain ⟨N, hN⟩ := maxPrimeFac_le_log
  have hCpos : 0 < C := (show 0 < 4 / Real.log 2 by positivity).trans hC
  have hL : Tendsto (fun n : ℕ => Real.log ((n : ℝ)+1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop,
      ¬ PrimeComplete (n*(n+1)) := by
    filter_upwards [hsep, hL.eventually_gt_atTop ((N : ℝ)/C),
      hL.eventually_gt_atTop 0] with n hlow hlarge hpos hpc
    have hNc := (div_lt_iff₀ hCpos).mp hlarge
    have hNg : N ≤ greatestPrimeFactor (n*(n+1)) := by
      exact_mod_cast (show (N : ℝ) ≤ (greatestPrimeFactor (n*(n+1)) : ℝ) from
        (by simpa only [mul_comm] using hNc.le : (N : ℝ) ≤ C * Real.log ((n : ℝ)+1)).trans hlow)
    have hu := hN n hpc hNg
    have hstrict := mul_lt_mul_of_pos_right hC hpos
    linarith
  obtain ⟨M,hM⟩ := eventually_atTop.1 hev
  exact (Set.finite_lt_nat M).subset (fun n hn =>
    lt_of_not_ge (fun hge => hM n hge hn))

theorem finite_of_logSeparationNat (h : LogSeparationNat) :
    {n : ℕ | _root_.PrimeComplete.Track0.PC (n*(n+1))}.Finite := by
  have hf := finite_of_logSeparation (logSeparation_iff_logSeparationNat.mpr h)
  exact hf.subset (fun n hn => (primeComplete_iff_pc _).mpr hn)

theorem finite_pairs_of_xyz (h : XYZ) :
    {n : ℕ | _root_.PrimeComplete.Brocard.PairPrimeComplete n}.Finite := by
  have hf := finite_of_logSeparationNat
    (logSeparation_iff_logSeparationNat.mp (logSeparation_of_x1z (x1z_of_xyz h)))
  exact hf.subset (fun n hn => (_root_.PrimeComplete.Track0.pair_pc_iff n).mpr hn)

end Track1

#print axioms Track1.maxPrimeFac_le_log
#print axioms Track1.finite_of_x1z
#print axioms Track1.finite_of_xyz