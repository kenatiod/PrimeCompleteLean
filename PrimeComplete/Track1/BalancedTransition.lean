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
  exact sound pos h first13 1 0 m (by simp) (by decide) (by decide +kernel)

theorem floor14 {m : ℕ} (pos : 0 < m) (h : 13082761331670030 ∣ m*(m+1)) :
    715041747420 ≤ m := by
  exact sound pos h first14 1 0 m (by simp) (by decide) (by decide +kernel)

theorem attained :
    304250263527210 ∣ 11182598504*(11182598504+1) ∧
    13082761331670030 ∣ 715041747420*(715041747420+1) := by decide

theorem no_small_14 {m : ℕ} (pos : 0 < m) (hi : m ≤ 421138799639) :
    ¬ 13082761331670030 ∣ m*(m+1) := by
  intro h
  have := floor14 pos h
  omega

end PrimeComplete.BalancedTransition
