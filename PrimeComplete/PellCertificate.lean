import PrimeComplete.FullSupportCodes
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors

/-!
# Complete certificates for finite-order prime-complete pair searches

A positive Pell witness need NOT be certified fundamental. Any smooth
positive Pell solution is fundamental by the vendored Størmer theorem;
its y-coordinate therefore divides the y-coordinate of every positive
witness. Removing a cofactor coprime to the parameter leaves a divisor
bound. This reduces an unbounded search to a finite arithmetic check.
-/

namespace PrimeComplete.PellCertificate

open Nat.Stormer
open scoped BigOperators

private def natSolution {d x y : ℕ} (h : x^2 = 1+d*y^2) :
    Pell.Solution₁ (d : ℤ) :=
  Pell.Solution₁.mk (x : ℤ) (y : ℤ) <|
    sub_eq_iff_eq_add.mpr (by exact_mod_cast h)

@[simp] private theorem natSolution_x {d x y : ℕ} (h : x^2 = 1+d*y^2) :
    (natSolution h).x = (x : ℤ) := rfl

@[simp] private theorem natSolution_y {d x y : ℕ} (h : x^2 = 1+d*y^2) :
    (natSolution h).y = (y : ℤ) := rfl

/-- A smooth positive solution's y divides the y of ANY positive witness. -/
theorem smoothPell_y_dvd {d x y X Y : ℕ}
    (hx : 1 < x) (hy : 0 < y) (hxy : x^2 = 1+d*y^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ d)
    (hX : 1 < X) (hY : 0 < Y) (hXY : X^2 = 1+d*Y^2) :
    y ∣ Y := by
  let a := natSolution hxy
  let b := natSolution hXY
  have haX : 1 < a.x := by
    change (1 : ℤ) < (x : ℤ)
    exact_mod_cast hx
  have haY : 0 < a.y := by
    change (0 : ℤ) < (y : ℤ)
    exact_mod_cast hy
  have hbX : 0 < b.x := by
    change (0 : ℤ) < (X : ℤ)
    exact_mod_cast (show 0 < X by omega)
  have hbY : 0 ≤ b.y := by
    change (0 : ℤ) ≤ (Y : ℤ)
    positivity
  obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x haX)
    (Pell.Solution₁.d_nonsquare_of_one_lt_x haX)
  have ha : a = f := by
    apply eq_fundamental_of_primeFactors_y_subset_parameter hf haX haY
    simpa only [a, natSolution_y, Int.natAbs_natCast] using hs
  obtain ⟨k,hk⟩ := hf.eq_pow_of_nonneg hbX hbY
  have hdiv : f.y ∣ b.y := by
    rw [hk, pell_y_pow_eq_mul_pellY]
    exact dvd_mul_right _ _
  rw [← ha] at hdiv
  exact Int.natCast_dvd.mp (show (y : ℤ) ∣ (Y : ℤ) from hdiv)

/-- The solver supplies a factorization Y = B*C, with C coprime to d.
B need not be exactly the smooth part; any such upper divisor suffices. -/
theorem smoothPell_y_dvd_cap {d x y X Y B C : ℕ}
    (hx : 1 < x) (hy : 0 < y) (hxy : x^2 = 1+d*y^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ d)
    (hX : 1 < X) (hY : 0 < Y) (hXY : X^2 = 1+d*Y^2)
    (hBC : Y = B*C) (hc : Nat.Coprime d C) :
    y ∣ B := by
  have hdiv := smoothPell_y_dvd hx hy hxy hs hX hY hXY
  have hcop : Nat.Coprime y C := by
    by_contra hn
    obtain ⟨p,hp,hpy,hpC⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hc (hs p hp hpy) hpC)
  apply hcop.dvd_mul_right.mp
  rwa [← hBC]

/-- A row contains an ordinary Pell solution and a certified divisor cap. -/
structure Row where
  d : ℕ
  x : ℕ
  y : ℕ
  cap : ℕ
  cofactor : ℕ
  deriving Repr, DecidableEq

/-- For each divisor t of the cap, either 1+d*t^2 is not a square,
or its square root is small enough. A cheap square-bound test can bypass
the divisor enumeration entirely. -/
def RowValid (bound : ℕ) (row : Row) : Prop :=
  1 < row.x ∧ 0 < row.y ∧ row.x^2 = 1+row.d*row.y^2 ∧
  row.y = row.cap*row.cofactor ∧ Nat.Coprime row.d row.cofactor ∧
  (1+row.d*row.cap^2 ≤ (2*bound+1)^2 ∨
    ∀ t ∈ row.cap.divisors,
      (Nat.sqrt (1+row.d*t^2))^2 ≠ 1+row.d*t^2 ∨
        Nat.sqrt (1+row.d*t^2) ≤ 2*bound+1)

instance (bound : ℕ) (row : Row) : Decidable (RowValid bound row) := by
  unfold RowValid
  infer_instance

theorem rowValid_bounds_smooth_solution {bound : ℕ} {row : Row}
    (h : RowValid bound row) {x y : ℕ}
    (hx : 1 < x) (hy : 0 < y) (hxy : x^2 = 1+row.d*y^2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ row.d) :
    x ≤ 2*bound+1 := by
  obtain ⟨hX,hY,hXY,hBC,hcop,hcheck⟩ := h
  have hdiv := smoothPell_y_dvd_cap hx hy hxy hs hX hY hXY hBC hcop
  have hcap : 0 < row.cap := by
    by_contra! hn
    have he : row.cap = 0 := by omega
    simp [he] at hBC
    omega
  rcases hcheck with hfast | hslow
  · have hle : y ≤ row.cap := Nat.le_of_dvd hcap hdiv
    have hsq : x^2 ≤ (2*bound+1)^2 := calc
      x^2 = 1+row.d*y^2 := hxy
      _ ≤ 1+row.d*row.cap^2 := by gcongr
      _ ≤ _ := hfast
    by_contra! hn
    have hlt : (2*bound+1)^2 < x^2 := by gcongr
    omega
  · have ht := hslow y (Nat.mem_divisors.mpr ⟨hdiv,hcap.ne'⟩)
    rw [← hxy, Nat.sqrt_eq'] at ht
    exact ht.resolve_left (fun hne => hne rfl)

/-- Parameters arising from every possible nonempty odd-coordinate subset. -/
def parameterFor (s odd : Finset ℕ) : ℕ :=
  ∏ p ∈ s, p ^ (if p ∈ odd then 1 else 2)

def parameterSpace (s : Finset ℕ) : Finset ℕ :=
  (s.powerset.erase ∅).image (parameterFor s)

/-- This finite parameter space contains every prime-complete Pell parameter. -/
theorem actual_parameter_mem {r m : ℕ} (h : primeComplete r m) :
    pellParameter (primeSupport r) (consecutivePellNumber m) ∈
      parameterSpace (primeSupport r) := by
  classical
  let O := (primeSupport r).filter
    (fun p => reducedExponent ((consecutivePellNumber m).factorization p) = 1)
  have hO : O.Nonempty := by
    obtain ⟨p,hp⟩ := consecutiveCode_admissible
      (two_mem_primeSupport (primeComplete_order_pos h)) h.1.1 h.1.2
    exact ⟨p.val, Finset.mem_filter.mpr ⟨p.property, congrArg Fin.val hp⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨O, Finset.mem_erase.mpr ⟨hO.ne_empty,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ?_⟩
  unfold parameterFor pellParameter
  apply Finset.prod_congr rfl
  intro p hp
  have hnon := primeComplete_code_ne_zero h ⟨p,hp⟩
  have hn : reducedExponent ((consecutivePellNumber m).factorization p) ≠ 0 :=
    fun hz => hnon (Fin.ext hz)
  have hlt := reducedExponent_lt_three ((consecutivePellNumber m).factorization p)
  simp only [O, Finset.mem_filter, hp, true_and]
  split_ifs with h1
  · rw [h1]
  · have h2 : reducedExponent ((consecutivePellNumber m).factorization p) = 2 := by omega
    rw [h2]

/-- Computable support table: entry r is the prime strictly above S_r. -/
def cutoff (r : ℕ) : ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67][r]!

def smallSupport (r : ℕ) : Finset ℕ :=
  (cutoff r).primesBelow

theorem cutoff_check :
    ∀ i : Fin 19, (cutoff i.val).Prime ∧ Nat.count Nat.Prime (cutoff i.val) = i.val := by
  decide

theorem smallSupport_eq {r : ℕ} (hr : r ≤ 18) :
    smallSupport r = primeSupport r := by
  obtain ⟨hp,hc⟩ := cutoff_check ⟨r, by omega⟩
  have h := Nat.nth_count hp
  rw [hc] at h
  unfold smallSupport primeSupport
  rw [h]

/-- The row table must cover every parameter of every required order,
not merely certify the rows that the external solver happened to supply. -/
def Covers (R : ℕ) (rows : List Row) : Prop :=
  ∀ r : Fin (R+1),
    parameterSpace (smallSupport r.val) ⊆ (rows.map Row.d).toFinset

instance (R : ℕ) (rows : List Row) : Decidable (Covers R rows) := by
  unfold Covers
  infer_instance

def RowsValid (bound : ℕ) (rows : List Row) : Prop :=
  ∀ row ∈ rows, RowValid bound row

instance (bound : ℕ) (rows : List Row) : Decidable (RowsValid bound rows) := by
  unfold RowsValid
  infer_instance

def OrderBound (R bound : ℕ) : Prop :=
  ∀ r m : ℕ, 0 < r → r ≤ R → primeComplete r m → m ≤ bound

/-- Soundness of the entire certificate: all orders and all codes are covered.
Only the row equations, coprimality, divisor tests and coverage are checked;
the external solver is not part of the mathematical proof. -/
theorem orderBound_of_rows {R bound : ℕ} (hR : R ≤ 18)
    (rows : List Row) (hcover : Covers R rows) (hvalid : RowsValid bound rows) :
    OrderBound R bound := by
  intro r m hr hrR hm
  let d := pellParameter (primeSupport r) (consecutivePellNumber m)
  let y := pellSquareFactor (primeSupport r) (consecutivePellNumber m)
  have hd : d ∈ parameterSpace (smallSupport r) := by
    rw [smallSupport_eq (hrR.trans hR)]
    exact actual_parameter_mem hm
  have hmem := hcover ⟨r, by omega⟩ hd
  obtain ⟨row,hrow,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
  have h2 := two_mem_primeSupport hr
  have hxy : (2*m+1)^2 = 1+d*y^2 :=
    consecutive_pell_equation h2 hm.1.1 hm.1.2
  have hy : 0 < y := pellSquareFactor_pos_of_consecutive h2 hm.1.1 hm.1.2
  have hs : ∀ p : ℕ, p.Prime → p ∣ y → p ∣ d :=
    fun p hp hdvd => prime_dvd_pellParameter_of_dvd_pellSquareFactor hp hdvd
  rw [← he] at hxy hs
  have hx := rowValid_bounds_smooth_solution (hvalid row hrow)
    (show 1 < 2*m+1 by have := smoothPairs_pos hm.1; omega) hy hxy hs
  omega

theorem smallOrderCertificate_of_rows (rows : List Row)
    (hcover : Covers 13 rows) (hvalid : RowsValid 633555 rows) :
    SmallOrderCertificate :=
  orderBound_of_rows (by decide) rows hcover hvalid

end PrimeComplete.PellCertificate
