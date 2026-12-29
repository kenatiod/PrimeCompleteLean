import Mathlib

namespace PrimeComplete.BalancedTransition

/-- When x is the current CRT representative, the next digit for the side
m+c is ((x+c)*i)%q with i the negative inverse of P modulo q. -/
theorem digit {x P t m c q i : ℕ} (he : m = x + P*t)
    (hi : q ∣ P*i+1) (hd : q ∣ m+c) :
    m = (x + P*(((x+c)*i)%q)) + (P*q)*(t/q) := by
  have e : (x+c)*i + t*(P*i+1) = t + (m+c)*i := by rw [he]; ring
  have h1 : t*(P*i+1)%q = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hi t)
  have h2 : (m+c)*i%q = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd i)
  have h3 : ((x+c)*i)%q = t%q := by
    have u := congrArg (fun z : ℕ => z%q) e
    change ((x+c)*i + t*(P*i+1))%q = (t+(m+c)*i)%q at u
    rw [Nat.add_mod, h1, add_zero, Nat.mod_mod, Nat.add_mod t, h2,
      add_zero, Nat.mod_mod] at u
    exact u
  rw [h3, he, mul_assoc P q, add_assoc, ← mul_add, Nat.mod_add_div]

def Valid (N : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | P, (q,i)::rs => q.Prime ∧ q ∣ N ∧ q ∣ P*i+1 ∧ Valid N (P*q) rs

def belowFree (b : ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | P, x, [] => if x == 0 then decide (b ≤ P) else decide (b ≤ x)
  | P, x, (q,i)::rs =>
     belowFree b (P*q) (x+P*((x*i)%q)) rs &&
     belowFree b (P*q) (x+P*(((x+1)*i)%q)) rs

theorem sound {b N m : ℕ} (pos : 0 < m) (div : N ∣ m*(m+1))
    (rs : List (ℕ × ℕ)) (P x t : ℕ) (he : m = x + P*t)
    (valid : Valid N P rs) (pass : belowFree b P x rs = true) : b ≤ m := by
  induction rs generalizing P x t with
  | nil =>
    by_cases h : x = 0
    · simp [belowFree, h] at pass
      subst x
      have ht : 0 < t := Nat.pos_of_ne_zero (by intro ht; simp [ht] at he; omega)
      exact le_trans pass (by rw [he,zero_add]; exact Nat.le_mul_of_pos_right P ht)
    · simp [belowFree, h] at pass
      exact le_trans pass (by rw [he]; omega)
  | cons r rs ih =>
    obtain ⟨q,i⟩ := r
    rw [Valid] at valid
    obtain ⟨hq,hn,hi,hv⟩ := valid
    rw [belowFree, Bool.and_eq_true] at pass
    rcases hq.dvd_mul.mp (dvd_trans hn div) with ha | hb
    · have h := digit (c:=0) he hi ha
      exact ih _ _ _ h hv pass.1
    · exact ih _ _ _ (digit (c:=1) he hi hb) hv pass.2

def first13 : List (ℕ × ℕ) :=
  [(2,1),(3,1),(5,4),(7,3),(11,10),(13,10),(17,2),(19,1),
   (23,3),(29,17),(31,13),(37,10),(41,34)]
def first14 := first13 ++ [(43,38)]

set_option maxHeartbeats 0
set_option maxRecDepth 16384

theorem floor13 {m : ℕ} (pos : 0 < m) (h : 304250263527210 ∣ m*(m+1)) :
    11182598504 ≤ m := by
  exact sound pos h first13 1 0 m (by simp) (by simp only [first13, Valid] <;> decide) (by decide +kernel)

theorem floor14 {m : ℕ} (pos : 0 < m) (h : 13082761331670030 ∣ m*(m+1)) :
    715041747420 ≤ m := by
  exact sound pos h first14 1 0 m (by simp) (by simp only [first14, first13, List.cons_append, List.nil_append, Valid] <;> decide) (by decide +kernel)

theorem attained :
    304250263527210 ∣ 11182598504*(11182598504+1) ∧
    13082761331670030 ∣ 715041747420*(715041747420+1) := by decide

theorem no_small_14 {m : ℕ} (pos : 0 < m) (hi : m ≤ 421138799639) :
    ¬ 13082761331670030 ∣ m*(m+1) := by
  intro h
  have := floor14 pos h
  omega

end PrimeComplete.BalancedTransition
namespace PrimeComplete.BalancedTransition

/-- Inconsistent cubic character rows for mask 1882 at order 13. -/
theorem incompatible_1882 (x3 x7 x11 x17 x23 x29 x31 : ZMod 3)
    (h19 : 2*x3 + 2*x17 + x23 + x29 = 1)
    (h73 : 2*x11 + 2*x23 + x29 + x31 = 1)
    (h397 : x3 + x7 + x11 + x23 + x29 = 2)
    (h577 : x7 + 2*x17 + x23 + x31 = 2)
    : False := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have bad : (0 : ZMod 3) = 1 := by
    linear_combination 2*h19 + 2*h73 + 2*h397 + 1*h577 - 2*x3*h3 - 1*x7*h3 - 2*x11*h3 - 2*x17*h3 - 3*x23*h3 - 2*x29*h3 - 1*x31*h3 + 3*h3
  exact zero_ne_one bad

/-- Inconsistent cubic character rows for mask 5788 at order 14. -/
theorem incompatible_5788 (x5 x11 x19 x29 x31 x41 : ZMod 3)
    (h73 : 2*x5 + 2*x11 + x19 + x29 + x31 + 2*x41 = 2)
    (h181 : 2*x11 + 2*x41 = 2)
    (h1153 : 2*x5 + x11 + x19 + x29 + x31 + x41 = 0)
    : False := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have bad : (0 : ZMod 3) = 1 := by
    linear_combination 1*h73 + 1*h181 + 2*h1153 - 2*x5*h3 - 2*x11*h3 - 1*x19*h3 - 1*x29*h3 - 1*x31*h3 - 2*x41*h3 + 1*h3
  exact zero_ne_one bad

/-- Inconsistent cubic character rows for mask 10915 at order 14. -/
theorem incompatible_10915 (x5 x7 x11 x17 x23 x31 x41 : ZMod 3)
    (h577 : 2*x5 + x7 + 2*x17 + x23 + x31 = 1)
    (h1009 : x5 + 2*x7 + x11 + x17 + 2*x31 + 2*x41 = 2)
    (h1153 : 2*x5 + x11 + 2*x17 + 2*x23 + x31 + x41 = 1)
    (h1873 : 2*x7 + 2*x41 = 2)
    : False := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have bad : (0 : ZMod 3) = 1 := by
    linear_combination 1*h577 + 2*h1009 + 1*h1153 + 2*h1873 - 2*x5*h3 - 3*x7*h3 - 1*x11*h3 - 2*x17*h3 - 1*x23*h3 - 2*x31*h3 - 3*x41*h3 + 3*h3
  exact zero_ne_one bad

/-- Inconsistent cubic character rows for mask 13540 at order 14. -/
theorem incompatible_13540 (x2 x3 x11 x23 x29 x37 : ZMod 3)
    (h19 : 2*x2 + 2*x3 + x23 + x29 = 0)
    (h73 : x2 + 2*x11 + 2*x23 + x29 + 2*x37 = 1)
    (h541 : x2 + 2*x3 + x11 + 2*x23 + x37 = 1)
    : False := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have bad : (0 : ZMod 3) = 1 := by
    linear_combination 1*h19 + 2*h73 + 2*h541 - 2*x2*h3 - 2*x3*h3 - 2*x11*h3 - 3*x23*h3 - 1*x29*h3 - 2*x37*h3 + 1*h3
  exact zero_ne_one bad

/-- Inconsistent cubic character rows for mask 13540_35 at order 14. -/
theorem incompatible_13540_35 (x2 x3 x11 x23 x29 x37 : ZMod 3)
    (h19 : 2*x2 + 2*x3 + x23 + x29 = 2)
    (h73 : x2 + 2*x11 + 2*x23 + x29 + 2*x37 = 2)
    (h541 : x2 + 2*x3 + x11 + 2*x23 + x37 = 2)
    : False := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have bad : (0 : ZMod 3) = 1 := by
    linear_combination 1*h19 + 2*h73 + 2*h541 - 2*x2*h3 - 2*x3*h3 - 2*x11*h3 - 3*x23*h3 - 1*x29*h3 - 2*x37*h3 + 3*h3
  exact zero_ne_one bad

/-- Inconsistent cubic character rows for mask 13764 at order 14. -/
theorem incompatible_13764 (x5 x17 x19 x23 x31 x41 x43 : ZMod 3)
    (h37 : x5 + 2*x17 + x19 + x41 = 1)
    (h541 : x5 + 2*x19 + 2*x23 + x31 + 2*x41 + x43 = 0)
    (h1657 : 2*x17 + 2*x19 + x23 + 2*x31 + 2*x41 + 2*x43 = 0)
    : False := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have bad : (0 : ZMod 3) = 1 := by
    linear_combination 1*h37 + 2*h541 + 2*h1657 - 1*x5*h3 - 2*x17*h3 - 3*x19*h3 - 2*x23*h3 - 2*x31*h3 - 3*x41*h3 - 2*x43*h3
  exact zero_ne_one bad

/-- Inconsistent cubic character rows for mask 15184 at order 14. -/
theorem incompatible_15184 (x2 x3 x5 x13 x19 x31 : ZMod 3)
    (h73 : x2 + 2*x5 + x13 + x19 + x31 = 0)
    (h181 : x2 + 2*x3 + 2*x13 = 0)
    (h1153 : 2*x2 + 2*x3 + 2*x5 + x19 + x31 = 1)
    : False := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have bad : (0 : ZMod 3) = 1 := by
    linear_combination 2*h73 + 2*h181 + 1*h1153 - 2*x2*h3 - 2*x3*h3 - 2*x5*h3 - 2*x13*h3 - 1*x19*h3 - 1*x31*h3
  exact zero_ne_one bad

/-- Inconsistent cubic character rows for mask 15184_48 at order 14. -/
theorem incompatible_15184_48 (x2 x3 x5 x13 x19 x31 : ZMod 3)
    (h73 : x2 + 2*x5 + x13 + x19 + x31 = 1)
    (h181 : x2 + 2*x3 + 2*x13 = 1)
    (h1153 : 2*x2 + 2*x3 + 2*x5 + x19 + x31 = 0)
    : False := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  have bad : (0 : ZMod 3) = 1 := by
    linear_combination 2*h73 + 2*h181 + 1*h1153 - 2*x2*h3 - 2*x3*h3 - 2*x5*h3 - 2*x13*h3 - 1*x19*h3 - 1*x31*h3 + 1*h3
  exact zero_ne_one bad

end PrimeComplete.BalancedTransition
