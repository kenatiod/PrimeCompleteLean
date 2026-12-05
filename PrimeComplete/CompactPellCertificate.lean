import PrimeComplete.PellCertificate
import Mathlib.Data.Nat.ModEq

/-!
# Compact Pell witnesses for LC Solver v7

A positive unit in the squarefree equation is powered symbolically.
Only modular residues of the power are evaluated by the checker.
The verified ordinary row checker then gives the required bound.
-/

namespace PrimeComplete.PellCertificate.Compact

open Nat.Stormer

abbrev Pair := ℕ × ℕ

def mul (D : ℕ) (a b : Pair) : Pair :=
  (a.1*b.1+D*a.2*b.2, a.1*b.2+a.2*b.1)

def PositiveUnit (D : ℕ) (a : Pair) : Prop :=
  1 < a.1 ∧ 0 < a.2 ∧ a.1^2 = 1+D*a.2^2

instance (D : ℕ) (a : Pair) : Decidable (PositiveUnit D a) := by
  unfold PositiveUnit
  infer_instance

theorem mul_unit {D : ℕ} {a b : Pair}
    (ha : PositiveUnit D a) (hb : PositiveUnit D b) :
    PositiveUnit D (mul D a b) := by
  obtain ⟨ha1,ha2,hae⟩ := ha
  obtain ⟨hb1,hb2,hbe⟩ := hb
  refine ⟨?_,?_,?_⟩
  · change 1 < a.1*b.1+D*a.2*b.2
    have h := Nat.mul_le_mul (show 2 ≤ a.1 by omega) (show 2 ≤ b.1 by omega)
    omega
  · change 0 < a.1*b.2+a.2*b.1
    positivity
  · calc
      (mul D a b).1^2 =
          a.1^2*b.1^2+2*D*a.1*a.2*b.1*b.2+D^2*a.2^2*b.2^2 := by
            simp only [mul]
            ring
      _ = 1+D*(a.1^2*b.2^2+2*a.1*a.2*b.1*b.2+a.2^2*b.1^2) := by
            rw [hae,hbe]
            ring
      _ = 1+D*(mul D a b).2^2 := by
            simp only [mul]
            ring

def step (D : ℕ) (base a : Pair) (bit : Bool) : Pair :=
  if bit then mul D (mul D a a) base else mul D a a

def reduce (M : ℕ) (a : Pair) : Pair := (a.1%M,a.2%M)

/-- Bits are in most significant first order, with the leading 1 omitted.
Starting at base makes every represented exponent strictly positive. -/
def exactPower (D : ℕ) (base : Pair) (bits : List Bool) : Pair :=
  bits.foldl (step D base) base

def modStep (D M : ℕ) (base a : Pair) (bit : Bool) : Pair :=
  reduce M (step D (reduce M base) a bit)

def modPower (D M : ℕ) (base : Pair) (bits : List Bool) : Pair :=
  bits.foldl (modStep D M base) (reduce M base)

def PairCongr (M : ℕ) (a b : Pair) : Prop :=
  Nat.ModEq M a.1 b.1 ∧ Nat.ModEq M a.2 b.2

theorem reduce_congr (M : ℕ) (a : Pair) : PairCongr M (reduce M a) a :=
  ⟨Nat.mod_modEq _ _, Nat.mod_modEq _ _⟩

theorem mul_congr {D M : ℕ} {a a' b b' : Pair}
    (ha : PairCongr M a a') (hb : PairCongr M b b') :
    PairCongr M (mul D a b) (mul D a' b') := by
  exact ⟨(ha.1.mul hb.1).add ((ha.2.mul_left D).mul hb.2),
    (ha.1.mul hb.2).add (ha.2.mul hb.1)⟩

theorem step_congr {D M : ℕ} {base base' a a' : Pair} (bit : Bool)
    (hb : PairCongr M base base') (ha : PairCongr M a a') :
    PairCongr M (step D base a bit) (step D base' a' bit) := by
  cases bit
  · exact mul_congr ha ha
  · exact mul_congr (mul_congr ha ha) hb

theorem fold_unit (D : ℕ) (base : Pair) (bits : List Bool)
    (hb : PositiveUnit D base) (a : Pair) (ha : PositiveUnit D a) :
    PositiveUnit D (bits.foldl (step D base) a) := by
  induction bits generalizing a with
  | nil => exact ha
  | cons bit bits ih =>
    apply ih
    cases bit
    · exact mul_unit ha ha
    · exact mul_unit (mul_unit ha ha) hb

theorem exactPower_unit {D : ℕ} {base : Pair} (bits : List Bool)
    (hb : PositiveUnit D base) :
    PositiveUnit D (exactPower D base bits) :=
  fold_unit D base bits hb base hb

theorem fold_congr (D M : ℕ) (base : Pair) (bits : List Bool)
    (a b : Pair) (hab : PairCongr M a b) :
    PairCongr M (bits.foldl (modStep D M base) a)
      (bits.foldl (step D base) b) := by
  induction bits generalizing a b with
  | nil => exact hab
  | cons bit bits ih =>
    apply ih
    have h := step_congr (D := D) bit (reduce_congr M base) hab
    exact ⟨(reduce_congr M _).1.trans h.1,(reduce_congr M _).2.trans h.2⟩

theorem modPower_congr (D M : ℕ) (base : Pair) (bits : List Bool) :
    PairCongr M (modPower D M base bits) (exactPower D base bits) :=
  fold_congr D M base bits _ _ (reduce_congr M base)

/-- The modular certificate constructs an ordinary positive Pell witness
with the required coprime cofactor, without evaluating its huge power. -/
theorem witness_of_modular_cap {D Q B c : ℕ} {base : Pair}
    (bits : List Bool) (hb : PositiveUnit D base)
    (hQ : 0 < Q) (hB : 0 < B) (hc : c < D*Q^2)
    (hcop : Nat.Coprime (D*Q^2) c)
    (hres : (modPower D (Q*B*(D*Q^2)) base bits).2 = Q*B*c) :
    ∃ X Y C : ℕ, 1 < X ∧ 0 < Y ∧ X^2 = 1+(D*Q^2)*Y^2 ∧
      Y = B*C ∧ Nat.Coprime (D*Q^2) C := by
  let a := exactPower D base bits
  let d := D*Q^2
  let M := Q*B*d
  have ha := exactPower_unit bits hb
  change PositiveUnit D a at ha
  have hmod := (modPower_congr D M base bits).2
  change (modPower D M base bits).2 % M = a.2 % M at hmod
  have hlt : Q*B*c < M := by
    exact Nat.mul_lt_mul_of_pos_left hc (Nat.mul_pos hQ hB)
  change (modPower D M base bits).2 = Q*B*c at hres
  rw [hres, Nat.mod_eq_of_lt hlt] at hmod
  let C := c+d*(a.2/M)
  have hw : a.2 = Q*(B*C) := calc
    a.2 = a.2%M+M*(a.2/M) := (Nat.mod_add_div _ _).symm
    _ = Q*(B*C) := by rw [← hmod]; dsimp [C,M]; ring
  have hy : 0 < B*C := by
    by_contra! h
    have hz : B*C = 0 := by omega
    have hp := ha.2.1
    rw [hw,hz,mul_zero] at hp
    omega
  have hcop' : Nat.Coprime d C := by
    dsimp [C]
    simpa using hcop
  refine ⟨a.1,B*C,C,ha.1,hy,?_,rfl,hcop'⟩
  calc
    a.1^2 = 1+D*a.2^2 := ha.2.2
    _ = 1+(D*Q^2)*(B*C)^2 := by rw [hw]; ring

/-- A factored cap allows enumeration by exponents rather than scanning
all naturals up to the cap. The coprimality conditions are checked. -/
def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::fs => p^e * factorProduct fs

def FactorsValid : List (ℕ × ℕ) → Prop
  | [] => True
  | (p,e)::fs => p.Prime ∧ Nat.Coprime (p^e) (factorProduct fs) ∧ FactorsValid fs

instance (fs : List (ℕ × ℕ)) : Decidable (FactorsValid fs) := by
  induction fs with
  | nil => exact isTrue trivial
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    change Decidable (p.Prime ∧ Nat.Coprime (p^e) (factorProduct fs) ∧ FactorsValid fs)
    infer_instance

def divisorCandidates : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e)::fs =>
    (List.range (e+1)).flatMap (fun j =>
      (divisorCandidates fs).map (fun t => p^j*t))

theorem divisor_mem_candidates {fs : List (ℕ × ℕ)} (hv : FactorsValid fs)
    {t : ℕ} (ht : t ∣ factorProduct fs) : t ∈ divisorCandidates fs := by
  induction fs generalizing t with
  | nil =>
    have h : t = 1 := Nat.dvd_one.mp ht
    simp [divisorCandidates,h]
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    obtain ⟨hp,hcop,hv⟩ := hv
    change t ∣ p^e*factorProduct fs at ht
    have hsplit := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime
      (x := t) hcop).mpr ht
    obtain ⟨j,hje,hj⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right t (p^e))
    have hm := ih hv (Nat.gcd_dvd_right t (factorProduct fs))
    simp only [divisorCandidates,List.mem_flatMap,List.mem_range,List.mem_map]
    exact ⟨j,by omega,_,hm,by rw [← hj,hsplit]⟩

structure CompactRow where
  D : ℕ
  Q : ℕ
  x : ℕ
  y : ℕ
  bits : List Bool
  cap : ℕ
  c : ℕ
  factors : List (ℕ × ℕ)
  deriving Repr, DecidableEq

def CompactRow.d (row : CompactRow) : ℕ := row.D*row.Q^2

def CompactValid (bound : ℕ) (row : CompactRow) : Prop :=
  PositiveUnit row.D (row.x,row.y) ∧ 0 < row.Q ∧ 0 < row.cap ∧
  row.c < row.d ∧ Nat.Coprime row.d row.c ∧
  (modPower row.D (row.Q*row.cap*row.d) (row.x,row.y) row.bits).2 =
    row.Q*row.cap*row.c ∧
  FactorsValid row.factors ∧ factorProduct row.factors = row.cap ∧
  (1+row.d*row.cap^2 ≤ (2*bound+1)^2 ∨
    ∀ t ∈ divisorCandidates row.factors,
      (Nat.sqrt (1+row.d*t^2))^2 ≠ 1+row.d*t^2 ∨
        Nat.sqrt (1+row.d*t^2) ≤ 2*bound+1)

instance (bound : ℕ) (row : CompactRow) : Decidable (CompactValid bound row) := by
  unfold CompactValid
  infer_instance

theorem compactValid_bounds_smooth_solution {bound : ℕ} {row : CompactRow}
    (h : CompactValid bound row) {x y : ℕ}
    (hx : 1 < x) (hy : 0 < y) (hxy : x^2 = 1+row.d*y^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ row.d) :
    x ≤ 2*bound+1 := by
  obtain ⟨hb,hQ,hB,hc,hcop,hres,hfac,hprod,hcheck⟩ := h
  obtain ⟨X,Y,C,hX,hY,hXY,hBC,hcop'⟩ :=
    witness_of_modular_cap row.bits hb hQ hB hc hcop hres
  let ordinary : Row := ⟨row.d,X,Y,row.cap,C⟩
  have hv : RowValid bound ordinary := by
    refine ⟨hX,hY,hXY,hBC,hcop',?_⟩
    rcases hcheck with hf | hl
    · exact Or.inl hf
    · apply Or.inr
      intro t ht
      have hd := Nat.dvd_of_mem_divisors ht
      change t ∣ row.cap at hd
      rw [← hprod] at hd
      exact hl t (divisor_mem_candidates hfac hd)
  exact rowValid_bounds_smooth_solution hv hx hy hxy hs

def CompactCovers (R : ℕ) (rows : List CompactRow) : Prop :=
  ∀ r : Fin (R+1),
    parameterSpace (smallSupport r.val) ⊆ (rows.map CompactRow.d).toFinset

instance (R : ℕ) (rows : List CompactRow) : Decidable (CompactCovers R rows) := by
  unfold CompactCovers
  infer_instance

def CompactRowsValid (bound : ℕ) (rows : List CompactRow) : Prop :=
  ∀ row ∈ rows, CompactValid bound row

instance (bound : ℕ) (rows : List CompactRow) : Decidable (CompactRowsValid bound rows) := by
  unfold CompactRowsValid
  infer_instance

theorem orderBound_of_compactRows {R bound : ℕ} (hR : R ≤ 18)
    (rows : List CompactRow) (hcover : CompactCovers R rows)
    (hvalid : CompactRowsValid bound rows) : OrderBound R bound := by
  intro r m hr hrR hm
  let d := pellParameter (primeSupport r) (consecutivePellNumber m)
  let y := pellSquareFactor (primeSupport r) (consecutivePellNumber m)
  have hd : d ∈ parameterSpace (smallSupport r) := by
    rw [smallSupport_eq (hrR.trans hR)]
    exact actual_parameter_mem hm
  have hmem := hcover ⟨r,by omega⟩ hd
  obtain ⟨row,hrow,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  have h2 := two_mem_primeSupport hr
  have hxy : (2*m+1)^2 = 1+d*y^2 :=
    consecutive_pell_equation h2 hm.1.1 hm.1.2
  have hy : 0 < y := pellSquareFactor_pos_of_consecutive h2 hm.1.1 hm.1.2
  have hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ d :=
    fun p hp hdvd => prime_dvd_pellParameter_of_dvd_pellSquareFactor hp hdvd
  rw [← he] at hxy hs
  have hx := compactValid_bounds_smooth_solution (hvalid row hrow)
    (show 1 < 2*m+1 by have := smoothPairs_pos hm.1; omega) hy hxy hs
  omega

theorem smallOrderCertificate_of_compactRows (rows : List CompactRow)
    (hc : CompactCovers 13 rows) (hv : CompactRowsValid 633555 rows) :
    SmallOrderCertificate :=
  orderBound_of_compactRows (by decide) rows hc hv

end PrimeComplete.PellCertificate.Compact
