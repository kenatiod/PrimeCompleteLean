import PrimeComplete.Track1.TwoPrimeSuccessor

namespace PrimeComplete.TwoPrimeSuccessor

/-- Each prime up to y other than p,q is mandatory on the left. -/
def Required (p q y m : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ≤ y → r ≠ p → r ≠ q → r ∣ m

/-- A small finite test excluding the parity combination i,j. -/
abbrev Reject (p q y i j r : ℕ) : Prop :=
  r.Prime ∧ r ≤ y ∧ r ≠ p ∧ r ≠ q ∧
  ((p : ZMod r) ^ ((r-1)/2)) ^ 2 = 1 ∧
  ((q : ZMod r) ^ ((r-1)/2)) ^ 2 = 1 ∧
  ((p : ZMod r) ^ ((r-1)/2)) ^ i * ((q : ZMod r) ^ ((r-1)/2)) ^ j ≠ 1

theorem mod_two {M : Type*} [Monoid M] (x : M) (hx : x^2 = 1) (n : ℕ) :
    x ^ (n % 2) = x ^ n := by
  calc
    _ = x ^ (n%2 + 2*(n/2)) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem reject_sound {p q y i j r a b m : ℕ}
    (t : Reject p q y i j r) (h : Required p q y m) (he : m+1 = p^a*q^b)
    (ha : a%2=i) (hb : b%2=j) : False := by
  obtain ⟨hr, hy, hp, hq, u, v, bad⟩ := t
  have hm : (m : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff m r).mpr (h r hr hy hp hq)
  have base : (p : ZMod r)^a * (q : ZMod r)^b = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul, ← he, Nat.cast_add,
      Nat.cast_one, hm, zero_add]
  apply bad
  rw [← ha, ← hb, mod_two _ u, mod_two _ v, ← pow_mul, ← pow_mul,
    Nat.mul_comm ((r-1)/2) a, Nat.mul_comm ((r-1)/2) b, pow_mul, pow_mul,
    ← mul_pow, base, one_pow]

def BothEven (p q y : ℕ) : Prop :=
  ∀ a b m : ℕ, Required p q y m → m+1 = p^a*q^b → 2 ∣ a ∧ 2 ∣ b

theorem parity {p q y : ℕ} (r s t : ℕ)
    (h1 : Reject p q y 1 0 r) (h2 : Reject p q y 0 1 s)
    (h3 : Reject p q y 1 1 t) : BothEven p q y := by
  intro a b m h he
  have c1 := reject_sound h1 h he
  have c2 := reject_sound h2 h he
  have c3 := reject_sound h3 h he
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact ⟨Nat.dvd_of_mod_eq_zero ha, Nat.dvd_of_mod_eq_zero hb⟩
  · exact (c2 ha hb).elim
  · exact (c1 ha hb).elim
  · exact (c3 ha hb).elim

theorem persist {p q y z : ℕ} (hyp : BothEven p q y) (h : y ≤ z) : BothEven p q z := by
  intro a b m hr he
  exact hyp a b m (fun r hp hy => hr r hp (le_trans hy h)) he

theorem even_2_3 : BothEven 2 3 17 := by
  exact parity 5 5 7 (by decide) (by decide) (by decide)

theorem even_2_5 : BothEven 2 5 17 := by
  exact parity 3 3 7 (by decide) (by decide) (by decide)

theorem even_2_7 : BothEven 2 7 17 := by
  exact parity 3 5 3 (by decide) (by decide) (by decide)

theorem even_2_11 : BothEven 2 11 17 := by
  exact parity 3 3 5 (by decide) (by decide) (by decide)

theorem even_2_13 : BothEven 2 13 17 := by
  exact parity 3 5 3 (by decide) (by decide) (by decide)

theorem even_2_17 : BothEven 2 17 17 := by
  exact parity 3 3 7 (by decide) (by decide) (by decide)

theorem even_2_19 : BothEven 2 19 19 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_2_23 : BothEven 2 23 23 := by
  exact parity 3 3 11 (by decide) (by decide) (by decide)

theorem even_2_29 : BothEven 2 29 29 := by
  exact parity 3 3 5 (by decide) (by decide) (by decide)

theorem even_2_31 : BothEven 2 31 31 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_2_37 : BothEven 2 37 37 := by
  exact parity 3 5 3 (by decide) (by decide) (by decide)

theorem even_3_5 : BothEven 3 5 17 := by
  exact parity 7 7 13 (by decide) (by decide) (by decide)

theorem even_3_7 : BothEven 3 7 17 := by
  exact parity 5 5 11 (by decide) (by decide) (by decide)

theorem even_3_11 : BothEven 3 11 17 := by
  exact parity 5 13 5 (by decide) (by decide) (by decide)

theorem even_3_13 : BothEven 3 13 17 := by
  exact parity 5 5 11 (by decide) (by decide) (by decide)

theorem even_3_17 : BothEven 3 17 17 := by
  exact parity 5 5 11 (by decide) (by decide) (by decide)

theorem even_3_19 : BothEven 3 19 19 := by
  exact parity 5 7 5 (by decide) (by decide) (by decide)

theorem even_3_23 : BothEven 3 23 23 := by
  exact parity 5 5 7 (by decide) (by decide) (by decide)

theorem even_3_29 : BothEven 3 29 29 := by
  exact parity 5 11 5 (by decide) (by decide) (by decide)

theorem even_3_31 : BothEven 3 31 31 := by
  exact parity 5 7 5 (by decide) (by decide) (by decide)

theorem even_3_37 : BothEven 3 37 37 := by
  exact parity 5 5 7 (by decide) (by decide) (by decide)

theorem even_5_7 : BothEven 5 7 17 := by
  exact parity 3 11 3 (by decide) (by decide) (by decide)

theorem even_5_11 : BothEven 5 11 17 := by
  exact parity 3 3 7 (by decide) (by decide) (by decide)

theorem even_5_13 : BothEven 5 13 17 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_5_17 : BothEven 5 17 17 := by
  exact parity 3 3 11 (by decide) (by decide) (by decide)

theorem even_5_19 : BothEven 5 19 19 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_5_23 : BothEven 5 23 23 := by
  exact parity 3 3 7 (by decide) (by decide) (by decide)

theorem even_5_29 : BothEven 5 29 29 := by
  exact parity 3 3 7 (by decide) (by decide) (by decide)

theorem even_5_31 : BothEven 5 31 31 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_5_37 : BothEven 5 37 37 := by
  exact parity 3 13 3 (by decide) (by decide) (by decide)

theorem even_7_11 : BothEven 7 11 17 := by
  exact parity 5 3 3 (by decide) (by decide) (by decide)

theorem even_7_13 : BothEven 7 13 17 := by
  exact parity 5 5 17 (by decide) (by decide) (by decide)

theorem even_7_17 : BothEven 7 17 17 := by
  exact parity 5 3 3 (by decide) (by decide) (by decide)

theorem even_7_19 : BothEven 7 19 19 := by
  exact parity 5 11 5 (by decide) (by decide) (by decide)

theorem even_7_23 : BothEven 7 23 23 := by
  exact parity 5 3 3 (by decide) (by decide) (by decide)

theorem even_7_29 : BothEven 7 29 29 := by
  exact parity 5 3 3 (by decide) (by decide) (by decide)

theorem even_7_31 : BothEven 7 31 31 := by
  exact parity 5 13 5 (by decide) (by decide) (by decide)

theorem even_7_37 : BothEven 7 37 37 := by
  exact parity 5 5 11 (by decide) (by decide) (by decide)

theorem even_11_13 : BothEven 11 13 17 := by
  exact parity 3 5 3 (by decide) (by decide) (by decide)

theorem even_11_17 : BothEven 11 17 17 := by
  exact parity 3 3 5 (by decide) (by decide) (by decide)

theorem even_11_19 : BothEven 11 19 19 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_11_23 : BothEven 11 23 23 := by
  exact parity 3 3 5 (by decide) (by decide) (by decide)

theorem even_11_29 : BothEven 11 29 29 := by
  exact parity 3 3 13 (by decide) (by decide) (by decide)

theorem even_11_31 : BothEven 11 31 31 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_11_37 : BothEven 11 37 37 := by
  exact parity 3 5 3 (by decide) (by decide) (by decide)

theorem even_13_17 : BothEven 13 17 17 := by
  exact parity 5 3 3 (by decide) (by decide) (by decide)

theorem even_13_19 : BothEven 13 19 19 := by
  exact parity 5 7 5 (by decide) (by decide) (by decide)

theorem even_13_23 : BothEven 13 23 23 := by
  exact parity 5 3 3 (by decide) (by decide) (by decide)

theorem even_13_29 : BothEven 13 29 29 := by
  exact parity 5 3 3 (by decide) (by decide) (by decide)

theorem even_13_31 : BothEven 13 31 31 := by
  exact parity 5 7 5 (by decide) (by decide) (by decide)

theorem even_13_37 : BothEven 13 37 37 := by
  exact parity 5 5 7 (by decide) (by decide) (by decide)

theorem even_17_19 : BothEven 17 19 19 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_17_23 : BothEven 17 23 23 := by
  exact parity 3 3 7 (by decide) (by decide) (by decide)

theorem even_17_29 : BothEven 17 29 29 := by
  exact parity 3 3 5 (by decide) (by decide) (by decide)

theorem even_17_31 : BothEven 17 31 31 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_17_37 : BothEven 17 37 37 := by
  exact parity 3 5 3 (by decide) (by decide) (by decide)

theorem even_19_23 : BothEven 19 23 23 := by
  exact parity 7 3 3 (by decide) (by decide) (by decide)

theorem even_19_29 : BothEven 19 29 29 := by
  exact parity 7 3 3 (by decide) (by decide) (by decide)

theorem even_19_31 : BothEven 19 31 31 := by
  exact parity 7 7 11 (by decide) (by decide) (by decide)

theorem even_19_37 : BothEven 19 37 37 := by
  exact parity 7 5 5 (by decide) (by decide) (by decide)

theorem even_23_29 : BothEven 23 29 29 := by
  exact parity 3 3 5 (by decide) (by decide) (by decide)

theorem even_23_31 : BothEven 23 31 31 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_23_37 : BothEven 23 37 37 := by
  exact parity 3 5 3 (by decide) (by decide) (by decide)

theorem even_29_31 : BothEven 29 31 31 := by
  exact parity 3 7 3 (by decide) (by decide) (by decide)

theorem even_29_37 : BothEven 29 37 37 := by
  exact parity 3 5 3 (by decide) (by decide) (by decide)

theorem even_31_37 : BothEven 31 37 37 := by
  exact parity 7 5 5 (by decide) (by decide) (by decide)

end PrimeComplete.TwoPrimeSuccessor
