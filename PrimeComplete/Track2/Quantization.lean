import PrimeComplete.Track1.RedQueen

/-!
# Microscopic exponent quantization

The counting code is now interpreted as actual integer prime powers.
A sign selects one of the two factors, and magnitude offset e encodes
exponent e+1. Every coordinate is nonzero by construction. No
distribution assumption or uniform separation theorem is asserted.
-/
namespace PrimeComplete.Track1.LatticeCounting

open scoped BigOperators
open Nat.Stormer

/-- Coordinate enumeration of the same nested Code used by Rankin counting. -/
def coord : (r : ℕ) → Code r → Fin r → Bool × ℕ
  | 0, _, i => Fin.elim0 i
  | r+1, z, i => Fin.cases z.1 (coord r z.2) i

def ofCoords : (r : ℕ) → (Fin r → Bool × ℕ) → Code r
  | 0, _ => ()
  | r+1, f => (f 0,ofCoords r (fun i => f i.succ))

theorem coord_ofCoords (r : ℕ) (f : Fin r → Bool × ℕ) (i : Fin r) :
    coord r (ofCoords r f) i = f i := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih (fun i => f i.succ) j

theorem ofCoords_coord (r : ℕ) (z : Code r) :
    ofCoords r (coord r z) = z := by
  induction r with
  | zero => cases z; rfl
  | succ r ih =>
    change ofCoords (r+1) (coord (r+1) z) = z
    change (z.1,ofCoords r (coord r z.2)) = z
    rw [ih]
    cases z
    rfl

def coordinateEquiv (r : ℕ) : Code r ≃ (Fin r → Bool × ℕ) where
  toFun := coord r
  invFun := ofCoords r
  left_inv := ofCoords_coord r
  right_inv := fun f => funext (coord_ofCoords r f)

/-- false sends the prime power to A; true sends it to B. -/
def exponentA {r : ℕ} (z : Code r) (i : Fin r) : ℕ :=
  if (coord r z i).1 then 0 else (coord r z i).2+1

def exponentB {r : ℕ} (z : Code r) (i : Fin r) : ℕ :=
  if (coord r z i).1 then (coord r z i).2+1 else 0

def signedExponent {r : ℕ} (z : Code r) (i : Fin r) : ℤ :=
  (exponentB z i : ℤ) - (exponentA z i : ℤ)

theorem exponent_sum {r : ℕ} (z : Code r) (i : Fin r) :
    exponentA z i + exponentB z i = (coord r z i).2+1 := by
  unfold exponentA exponentB
  by_cases h : (coord r z i).1 = true <;> simp [h]

theorem signedExponent_ne_zero {r : ℕ} (z : Code r) (i : Fin r) :
    signedExponent z i ≠ 0 := by
  unfold signedExponent exponentA exponentB
  split <;> simp_all <;> omega

theorem mass_eq_sum (r : ℕ) (w : Fin r → ℝ) (z : Code r) :
    mass r w z = ∑ i : Fin r, ((coord r z i).2+1 : ℕ)*w i := by
  induction r with
  | zero => simp [mass]
  | succ r ih =>
    rw [Fin.sum_univ_succ]
    change ((z.1.2 : ℝ)+1)*w 0 + mass r (fun i => w i.succ) z.2 =
      ((z.1.2+1 : ℕ):ℝ)*w 0 +
      ∑ i : Fin r, (((coord r z.2 i).2+1 : ℕ):ℝ)*w i.succ
    rw [ih]
    simp

noncomputable def primeAt {r : ℕ} (i : Fin r) : ℕ := Nat.nth Nat.Prime i

theorem primeAt_prime {r : ℕ} (i : Fin r) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

theorem primeAt_injective (r : ℕ) : Function.Injective (@primeAt r) := by
  intro i j h
  apply Fin.ext
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h

theorem primeSupport_eq_image (r : ℕ) :
    primeSupport r = Finset.univ.image (@primeAt r) := by
  classical
  have hsub : Finset.univ.image (@primeAt r) ⊆ primeSupport r := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact mem_primeSupport.mpr
      ⟨Nat.nth_strictMono Nat.infinite_setOfPred_prime i.isLt,primeAt_prime i⟩
  have hcard : (primeSupport r).card ≤ (Finset.univ.image (@primeAt r)).card := by
    rw [primeSupport_card,Finset.card_image_of_injective _ (primeAt_injective r)]
    simp
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

noncomputable def factorA {r : ℕ} (z : Code r) : ℕ :=
  ∏ i : Fin r, primeAt i ^ exponentA z i

noncomputable def factorB {r : ℕ} (z : Code r) : ℕ :=
  ∏ i : Fin r, primeAt i ^ exponentB z i

theorem factorA_pos {r : ℕ} (z : Code r) : 0 < factorA z :=
  Finset.prod_pos (fun i _ => pow_pos (primeAt_prime i).pos _)

theorem factorB_pos {r : ℕ} (z : Code r) : 0 < factorB z :=
  Finset.prod_pos (fun i _ => pow_pos (primeAt_prime i).pos _)

theorem log_factorA {r : ℕ} (z : Code r) :
    Real.log (factorA z : ℝ) =
      ∑ i : Fin r, (exponentA z i : ℝ)*primeWeight i := by
  unfold factorA primeWeight
  rw [Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  exact Track2.log_exponent_product Finset.univ primeAt (exponentA z)
    (fun i _ => (primeAt_prime i).pos)

theorem log_factorB {r : ℕ} (z : Code r) :
    Real.log (factorB z : ℝ) =
      ∑ i : Fin r, (exponentB z i : ℝ)*primeWeight i := by
  unfold factorB primeWeight
  rw [Nat.cast_prod]
  simp_rw [Nat.cast_pow]
  exact Track2.log_exponent_product Finset.univ primeAt (exponentB z)
    (fun i _ => (primeAt_prime i).pos)

noncomputable def imbalance {r : ℕ} (z : Code r) : ℝ :=
  ∑ i : Fin r, (signedExponent z i : ℝ)*primeWeight i

theorem mass_eq_log_factors {r : ℕ} (z : Code r) :
    mass r primeWeight z = Real.log (factorA z : ℝ)+Real.log (factorB z : ℝ) := by
  rw [mass_eq_sum,log_factorA,log_factorB,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul,← Nat.cast_add,exponent_sum]

theorem imbalance_eq_log_ratio {r : ℕ} (z : Code r) :
    imbalance z = Real.log (factorB z : ℝ)-Real.log (factorA z : ℝ) := by
  unfold imbalance signedExponent
  rw [log_factorA,log_factorB,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  ring

theorem mass_ge_primorialLog {r : ℕ} (z : Code r) :
    primorialLog r ≤ mass r primeWeight z := by
  rw [mass_eq_sum]
  unfold primorialLog
  apply Finset.sum_le_sum
  intro i _
  change primeWeight i ≤ (((coord r z i).2+1 : ℕ):ℝ)*primeWeight i
  have h : (1:ℝ) ≤ (((coord r z i).2+1 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ (coord r z i).2+1 by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (primeWeight_pos i).le]

/-- Exact narrow-target condition on oriented codes. Orientation excludes
the equal-factor case, for which Real.log 0 is totalized in Lean. -/
def Oriented {r : ℕ} (z : Code r) : Prop := factorA z < factorB z

noncomputable def targetEnergy {r : ℕ} (z : Code r) : ℝ :=
  mass r primeWeight z/2 + Real.log (imbalance z)

theorem code_unit_gap_iff {r : ℕ} (z : Code r) (h : Oriented z) :
    factorB z = factorA z+1 ↔ targetEnergy z < 0 := by
  unfold targetEnergy
  rw [mass_eq_log_factors,imbalance_eq_log_ratio]
  exact Track2.log_energy_unit_gap_iff (factorA_pos z) h

theorem imbalance_pos {r : ℕ} (z : Code r) (h : Oriented z) :
    0 < imbalance z := by
  rw [imbalance_eq_log_ratio]
  exact sub_pos.mpr (Real.log_lt_log (by exact_mod_cast factorA_pos z)
    (by exact_mod_cast h))

/-- The width exp(-H/2) is the actual strict threshold for the positive
logarithmic imbalance, not a probabilistic approximation. -/
theorem code_unit_gap_iff_width {r : ℕ} (z : Code r) (h : Oriented z) :
    factorB z = factorA z+1 ↔ imbalance z < Real.exp (-mass r primeWeight z/2) := by
  rw [code_unit_gap_iff z h]
  unfold targetEnergy
  rw [← Real.log_lt_log_iff (imbalance_pos z h) (Real.exp_pos _),Real.log_exp]
  constructor <;> intro hlt <;> linarith

theorem width_le_primorial_scale {r : ℕ} (z : Code r) :
    Real.exp (-mass r primeWeight z/2) ≤ Real.exp (-primorialLog r/2) := by
  apply Real.exp_le_exp.mpr
  linarith [mass_ge_primorialLog z]

/-- The actual prime-support factors are represented by a code. -/
theorem exists_code_of_primeComplete {r m : ℕ} (h : primeComplete r m) :
    ∃ z : Code r, factorA z = m ∧ factorB z = m+1 := by
  classical
  have hm := smoothPairs_pos h.1
  let f : Fin r → Bool × ℕ := fun i =>
    if primeAt i ∣ m then (false,m.factorization (primeAt i)-1)
    else (true,(m+1).factorization (primeAt i)-1)
  let z := ofCoords r f
  have hf (i : Fin r) : coord r z i = f i := coord_ofCoords r f i
  have hp (i : Fin r) : primeAt i ∈ primeSupport r := by
    rw [primeSupport_eq_image]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have he (i : Fin r) :
      exponentA z i = m.factorization (primeAt i) ∧
      exponentB z i = (m+1).factorization (primeAt i) := by
    have hprime := primeAt_prime i
    have hd := h.2 _ (hp i)
    have hiffA := hprime.dvd_iff_one_le_factorization hm.ne'
    have hiffB := hprime.dvd_iff_one_le_factorization (show m+1 ≠ 0 by omega)
    unfold exponentA exponentB
    rw [hf]
    dsimp [f]
    by_cases ha : primeAt i ∣ m
    · have hb : ¬ primeAt i ∣ m+1 := by
        intro hb
        have hh := Nat.dvd_sub hb ha
        rw [show m+1-m = 1 by omega] at hh
        exact hprime.not_dvd_one hh
      have hpos := hiffA.mp ha
      have hz : (m+1).factorization (primeAt i) = 0 := by
        by_contra hn
        exact hb (hiffB.mpr (by omega))
      simp [ha,hz] <;> omega
    · have hb := (hprime.dvd_mul.mp hd).resolve_left ha
      have hpos := hiffB.mp hb
      have hz : m.factorization (primeAt i) = 0 := by
        by_contra hn
        exact ha (hiffA.mpr (by omega))
      simp [ha,hz]
      omega
  refine ⟨z,?_,?_⟩
  · unfold factorA
    calc
      _ = ∏ i : Fin r, primeAt i ^ m.factorization (primeAt i) :=
        Finset.prod_congr rfl (fun i _ => by rw [(he i).1])
      _ = ∏ p ∈ primeSupport r, p ^ m.factorization p := by
        rw [primeSupport_eq_image,Finset.prod_image (fun i _ j _ hij => primeAt_injective r hij)]
      _ = m := Nat.Stormer.prod_factorization_over_superset h.1.1
  · unfold factorB
    calc
      _ = ∏ i : Fin r, primeAt i ^ (m+1).factorization (primeAt i) :=
        Finset.prod_congr rfl (fun i _ => by rw [(he i).2])
      _ = ∏ p ∈ primeSupport r, p ^ (m+1).factorization p := by
        rw [primeSupport_eq_image,Finset.prod_image (fun i _ j _ hij => primeAt_injective r hij)]
      _ = m+1 := Nat.Stormer.prod_factorization_over_superset h.1.2

/-- Open microscopic exclusion target, with the orientation made explicit. -/
def QuantizedSeparationFrom (R : ℕ) : Prop :=
  ∀ r : ℕ, R < r → ∀ z : Code r, Oriented z → 0 ≤ targetEnergy z

theorem noPCFrom_of_quantizedSeparation {R : ℕ} (h : QuantizedSeparationFrom R) :
    PellCertificate.noPCFrom R := by
  intro r hr m hm
  obtain ⟨z,ha,hb⟩ := exists_code_of_primeComplete hm
  have ho : Oriented z := by unfold Oriented; omega
  have hg : factorB z = factorA z+1 := by omega
  exact (not_lt_of_ge (h r hr z ho)) ((code_unit_gap_iff z ho).mp hg)

theorem terminal_of_quantizedSeparation {R : ℕ} (h : QuantizedSeparationFrom R)
    (small : PellCertificate.OrderBound R 633555) : Brocard.TerminalPairBound :=
  PellCertificate.terminalPairBound_of_noPCFrom (noPCFrom_of_quantizedSeparation h) small

/-- ABC-style height caps can restrict the remaining separation task to a
finite energy region; this is a conditional interface, not an ABC claim. -/
def EnergyCapFrom (R : ℕ) (C : ℝ) : Prop :=
  ∀ r : ℕ, R < r → ∀ m : ℕ, primeComplete r m →
    Real.log (m : ℝ)+Real.log ((m+1 : ℕ):ℝ) ≤ C*primorialLog r

theorem noPCFrom_of_capped_separation {R : ℕ} {C : ℝ} (hc : EnergyCapFrom R C)
    (hs : ∀ r : ℕ, R < r → ∀ z : Code r, Oriented z →
      mass r primeWeight z ≤ C*primorialLog r → 0 ≤ targetEnergy z) :
    PellCertificate.noPCFrom R := by
  intro r hr m hm
  obtain ⟨z,ha,hb⟩ := exists_code_of_primeComplete hm
  have ho : Oriented z := by unfold Oriented; omega
  have hg : factorB z = factorA z+1 := by omega
  have hmass : mass r primeWeight z ≤ C*primorialLog r := by
    rw [mass_eq_log_factors,ha,hb]
    exact hc r hr m hm
  exact (not_lt_of_ge (hs r hr z ho hmass)) ((code_unit_gap_iff z ho).mp hg)

end PrimeComplete.Track1.LatticeCounting
