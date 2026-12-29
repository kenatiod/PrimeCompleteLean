import Mathlib

namespace PrimeComplete.TripleParity

def Required (p q r y m : ℕ) : Prop :=
  ∀ z : ℕ, z.Prime → z ≤ y → z ≠ p → z ≠ q → z ≠ r → z ∣ m

abbrev Reject (p q r y i j k z : ℕ) : Prop :=
  z.Prime ∧ z ≤ y ∧ z ≠ p ∧ z ≠ q ∧ z ≠ r ∧
  ((p : ZMod z) ^ ((z-1)/2)) ^ 2 = 1 ∧
  ((q : ZMod z) ^ ((z-1)/2)) ^ 2 = 1 ∧
  ((r : ZMod z) ^ ((z-1)/2)) ^ 2 = 1 ∧
  ((p : ZMod z) ^ ((z-1)/2)) ^ i * ((q : ZMod z) ^ ((z-1)/2)) ^ j *
    ((r : ZMod z) ^ ((z-1)/2)) ^ k ≠ 1

theorem mod_two {M : Type*} [Monoid M] (x : M) (hx : x^2 = 1) (n : ℕ) :
    x ^ (n % 2) = x ^ n := by
  calc
    _ = x ^ (n%2 + 2*(n/2)) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
    _ = _ := by rw [Nat.mod_add_div]

theorem swapPow {M : Type*} [Monoid M] (x : M) (a b : ℕ) :
    (x^a)^b = (x^b)^a := by rw [← pow_mul, Nat.mul_comm, pow_mul]

theorem reject_sound {p q r y i j k z a b c m : ℕ}
    (t : Reject p q r y i j k z) (h : Required p q r y m) (he : m+1 = p^a*q^b*r^c)
    (ha : a%2=i) (hb : b%2=j) (hc : c%2=k) : False := by
  obtain ⟨hz, hy, hp, hq, hr, u, v, w, bad⟩ := t
  have hm : (m : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff m z).mpr (h z hz hy hp hq hr)
  have base : (p : ZMod z)^a * (q : ZMod z)^b * (r : ZMod z)^c = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_mul,
      ← Nat.cast_mul, ← he, Nat.cast_add, Nat.cast_one, hm, zero_add]
  apply bad
  rw [← ha, ← hb, ← hc, mod_two _ u, mod_two _ v, mod_two _ w,
    swapPow (p : ZMod z), swapPow (q : ZMod z), swapPow (r : ZMod z),
    ← mul_pow, ← mul_pow, base, one_pow]

def AllEven (p q r y : ℕ) : Prop :=
  ∀ a b c m : ℕ, Required p q r y m → m+1 = p^a*q^b*r^c → 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c

theorem persist {p q r y z : ℕ} (hyp : AllEven p q r y) (h : y ≤ z) : AllEven p q r z := by
  intro a b c m hr he
  exact hyp a b c m (fun t hp hy => hr t hp (le_trans hy h)) he

theorem parity {p q r y : ℕ} (z1 z2 z3 z4 z5 z6 z7 : ℕ)
    (h1 : Reject p q r y 0 0 1 z1) (h2 : Reject p q r y 0 1 0 z2)
    (h3 : Reject p q r y 0 1 1 z3) (h4 : Reject p q r y 1 0 0 z4)
    (h5 : Reject p q r y 1 0 1 z5) (h6 : Reject p q r y 1 1 0 z6)
    (h7 : Reject p q r y 1 1 1 z7) : AllEven p q r y := by
  intro a b c m h he
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact ⟨Nat.dvd_of_mod_eq_zero ha, Nat.dvd_of_mod_eq_zero hb, Nat.dvd_of_mod_eq_zero hc⟩
  · exact (reject_sound h1 h he ha hb hc).elim
  · exact (reject_sound h2 h he ha hb hc).elim
  · exact (reject_sound h3 h he ha hb hc).elim
  · exact (reject_sound h4 h he ha hb hc).elim
  · exact (reject_sound h5 h he ha hb hc).elim
  · exact (reject_sound h6 h he ha hb hc).elim
  · exact (reject_sound h7 h he ha hb hc).elim

theorem even_2_3_5 : AllEven 2 3 5 13 := by
  exact parity 7 7 13 11 7 7 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_7 : AllEven 2 3 7 17 := by
  exact parity 5 5 11 5 17 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_11 : AllEven 2 3 11 13 := by
  exact parity 13 5 5 5 5 7 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_13 : AllEven 2 3 13 13 := by
  exact parity 5 5 11 5 7 7 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_17 : AllEven 2 3 17 17 := by
  exact parity 5 5 11 5 7 7 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_19 : AllEven 2 3 19 19 := by
  exact parity 7 5 5 5 5 7 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_23 : AllEven 2 3 23 23 := by
  exact parity 5 5 7 5 11 7 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_29 : AllEven 2 3 29 29 := by
  exact parity 11 5 5 5 5 7 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_31 : AllEven 2 3 31 31 := by
  exact parity 7 5 5 5 5 7 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_3_37 : AllEven 2 3 37 37 := by
  exact parity 5 5 7 5 11 7 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_7 : AllEven 2 5 7 13 := by
  exact parity 11 3 3 3 3 11 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_11 : AllEven 2 5 11 17 := by
  exact parity 3 3 7 3 17 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_13 : AllEven 2 5 13 17 := by
  exact parity 7 3 3 3 3 7 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_17 : AllEven 2 5 17 17 := by
  exact parity 3 3 11 3 7 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_19 : AllEven 2 5 19 19 := by
  exact parity 7 3 3 3 3 7 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_23 : AllEven 2 5 23 23 := by
  exact parity 3 3 7 3 11 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_29 : AllEven 2 5 29 29 := by
  exact parity 3 3 7 3 13 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_31 : AllEven 2 5 31 31 := by
  exact parity 7 3 3 3 3 7 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_5_37 : AllEven 2 5 37 37 := by
  exact parity 13 3 3 3 3 7 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_7_11 : AllEven 2 7 11 13 := by
  exact parity 3 5 3 3 5 3 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_7_13 : AllEven 2 7 13 17 := by
  exact parity 5 5 17 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_7_17 : AllEven 2 7 17 17 := by
  exact parity 3 5 3 3 13 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_7_19 : AllEven 2 7 19 19 := by
  exact parity 11 5 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_7_23 : AllEven 2 7 23 23 := by
  exact parity 3 5 3 3 11 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_7_29 : AllEven 2 7 29 29 := by
  exact parity 3 5 3 3 5 3 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_7_31 : AllEven 2 7 31 31 := by
  exact parity 13 5 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_7_37 : AllEven 2 7 37 37 := by
  exact parity 5 5 11 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_11_13 : AllEven 2 11 13 13 := by
  exact parity 5 3 3 3 3 5 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_11_17 : AllEven 2 11 17 17 := by
  exact parity 3 3 5 3 7 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_11_19 : AllEven 2 11 19 19 := by
  exact parity 7 3 3 3 3 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_11_23 : AllEven 2 11 23 23 := by
  exact parity 3 3 5 3 13 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_11_29 : AllEven 2 11 29 29 := by
  exact parity 3 3 13 3 5 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_11_31 : AllEven 2 11 31 31 := by
  exact parity 7 3 3 3 3 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_11_37 : AllEven 2 11 37 37 := by
  exact parity 5 3 3 3 3 5 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_13_17 : AllEven 2 13 17 17 := by
  exact parity 3 5 3 3 7 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_13_19 : AllEven 2 13 19 19 := by
  exact parity 7 5 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_13_23 : AllEven 2 13 23 23 := by
  exact parity 3 5 3 3 11 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_13_29 : AllEven 2 13 29 29 := by
  exact parity 3 5 3 3 5 3 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_13_31 : AllEven 2 13 31 31 := by
  exact parity 7 5 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_13_37 : AllEven 2 13 37 37 := by
  exact parity 5 5 7 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_17_19 : AllEven 2 17 19 19 := by
  exact parity 7 3 3 3 3 7 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_17_23 : AllEven 2 17 23 23 := by
  exact parity 3 3 7 3 11 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_17_29 : AllEven 2 17 29 29 := by
  exact parity 3 3 5 3 5 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_17_31 : AllEven 2 17 31 31 := by
  exact parity 7 3 3 3 3 7 23 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_17_37 : AllEven 2 17 37 37 := by
  exact parity 5 3 3 3 3 7 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_19_23 : AllEven 2 19 23 23 := by
  exact parity 3 7 3 3 11 3 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_19_29 : AllEven 2 19 29 29 := by
  exact parity 3 7 3 3 5 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_19_31 : AllEven 2 19 31 31 := by
  exact parity 7 7 11 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_19_37 : AllEven 2 19 37 37 := by
  exact parity 5 7 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_23_29 : AllEven 2 23 29 29 := by
  exact parity 3 3 5 3 5 11 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_23_31 : AllEven 2 23 31 31 := by
  exact parity 7 3 3 3 3 11 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_23_37 : AllEven 2 23 37 37 := by
  exact parity 5 3 3 3 3 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_29_31 : AllEven 2 29 31 31 := by
  exact parity 7 3 3 3 3 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_29_37 : AllEven 2 29 37 37 := by
  exact parity 5 3 3 3 3 5 19 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_2_31_37 : AllEven 2 31 37 37 := by
  exact parity 5 7 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_7 : AllEven 3 5 7 17 := by
  exact parity 11 13 11 17 11 13 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_11 : AllEven 3 5 11 17 := by
  exact parity 13 7 7 7 7 13 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_13 : AllEven 3 5 13 19 := by
  exact parity 7 7 11 7 11 19 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_17 : AllEven 3 5 17 17 := by
  exact parity 7 7 11 7 11 13 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_19 : AllEven 3 5 19 19 := by
  exact parity 7 7 11 7 11 13 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_23 : AllEven 3 5 23 23 := by
  exact parity 17 7 7 7 7 13 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_29 : AllEven 3 5 29 29 := by
  exact parity 11 7 7 7 7 13 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_31 : AllEven 3 5 31 31 := by
  exact parity 7 7 19 7 13 13 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_5_37 : AllEven 3 5 37 37 := by
  exact parity 13 7 7 7 7 13 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_7_11 : AllEven 3 7 11 17 := by
  exact parity 13 5 5 5 5 13 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_7_13 : AllEven 3 7 13 17 := by
  exact parity 5 5 17 5 11 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_7_17 : AllEven 3 7 17 17 := by
  exact parity 5 5 13 5 11 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_7_19 : AllEven 3 7 19 31 := by
  exact parity 11 5 5 5 5 11 31 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_7_23 : AllEven 3 7 23 23 := by
  exact parity 5 5 11 5 19 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_7_29 : AllEven 3 7 29 29 := by
  exact parity 11 5 5 5 5 11 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_7_31 : AllEven 3 7 31 31 := by
  exact parity 13 5 5 5 5 11 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_7_37 : AllEven 3 7 37 37 := by
  exact parity 5 5 11 5 13 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_11_13 : AllEven 3 11 13 23 := by
  exact parity 5 17 5 5 17 5 23 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_11_17 : AllEven 3 11 17 19 := by
  exact parity 5 13 5 5 19 5 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_11_19 : AllEven 3 11 19 19 := by
  exact parity 7 13 7 5 5 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_11_23 : AllEven 3 11 23 23 := by
  exact parity 5 13 5 5 7 5 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_11_29 : AllEven 3 11 29 29 := by
  exact parity 17 13 13 5 5 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_11_31 : AllEven 3 11 31 31 := by
  exact parity 7 13 7 5 5 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_11_37 : AllEven 3 11 37 37 := by
  exact parity 5 13 5 5 7 5 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_13_17 : AllEven 3 13 17 19 := by
  exact parity 5 5 19 5 11 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_13_19 : AllEven 3 13 19 19 := by
  exact parity 7 5 5 5 5 11 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_13_23 : AllEven 3 13 23 23 := by
  exact parity 5 5 7 5 7 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_13_29 : AllEven 3 13 29 29 := by
  exact parity 11 5 5 5 5 11 19 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_13_31 : AllEven 3 13 31 31 := by
  exact parity 7 5 5 5 5 11 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_13_37 : AllEven 3 13 37 37 := by
  exact parity 5 5 7 5 7 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_17_19 : AllEven 3 17 19 19 := by
  exact parity 7 5 5 5 5 11 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_17_23 : AllEven 3 17 23 23 := by
  exact parity 5 5 7 5 7 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_17_29 : AllEven 3 17 29 29 := by
  exact parity 11 5 5 5 5 11 23 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_17_31 : AllEven 3 17 31 31 := by
  exact parity 7 5 5 5 5 11 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_17_37 : AllEven 3 17 37 37 := by
  exact parity 5 5 7 5 7 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_19_23 : AllEven 3 19 23 23 := by
  exact parity 5 7 5 5 7 5 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_19_29 : AllEven 3 19 29 29 := by
  exact parity 11 7 7 5 5 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_19_31 : AllEven 3 19 31 31 := by
  exact parity 7 7 11 5 5 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_19_37 : AllEven 3 19 37 37 := by
  exact parity 5 7 5 5 7 5 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_23_29 : AllEven 3 23 29 29 := by
  exact parity 11 5 5 5 5 7 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_23_31 : AllEven 3 23 31 31 := by
  exact parity 7 5 5 5 5 7 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_23_37 : AllEven 3 23 37 37 := by
  exact parity 5 5 13 5 7 7 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_29_31 : AllEven 3 29 31 31 := by
  exact parity 7 11 7 5 5 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_29_37 : AllEven 3 29 37 37 := by
  exact parity 5 11 5 5 7 5 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_3_31_37 : AllEven 3 31 37 37 := by
  exact parity 5 7 5 5 7 5 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_7_11 : AllEven 5 7 11 29 := by
  exact parity 3 13 3 3 29 3 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_7_13 : AllEven 5 7 13 17 := by
  exact parity 11 11 17 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_7_17 : AllEven 5 7 17 23 := by
  exact parity 3 11 3 3 11 3 23 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_7_19 : AllEven 5 7 19 19 := by
  exact parity 11 11 17 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_7_23 : AllEven 5 7 23 23 := by
  exact parity 3 11 3 3 13 3 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_7_29 : AllEven 5 7 29 29 := by
  exact parity 3 11 3 3 11 3 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_7_31 : AllEven 5 7 31 31 := by
  exact parity 13 11 11 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_7_37 : AllEven 5 7 37 37 := by
  exact parity 13 11 11 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_11_13 : AllEven 5 11 13 19 := by
  exact parity 7 3 3 3 3 7 19 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_11_17 : AllEven 5 11 17 17 := by
  exact parity 3 3 7 3 13 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_11_19 : AllEven 5 11 19 19 := by
  exact parity 7 3 3 3 3 7 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_11_23 : AllEven 5 11 23 23 := by
  exact parity 3 3 13 3 7 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_11_29 : AllEven 5 11 29 29 := by
  exact parity 3 3 13 3 7 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_11_31 : AllEven 5 11 31 31 := by
  exact parity 7 3 3 3 3 7 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_11_37 : AllEven 5 11 37 37 := by
  exact parity 13 3 3 3 3 7 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_13_17 : AllEven 5 13 17 17 := by
  exact parity 3 7 3 3 11 3 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_13_19 : AllEven 5 13 19 23 := by
  exact parity 7 7 23 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_13_23 : AllEven 5 13 23 23 := by
  exact parity 3 7 3 3 7 3 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_13_29 : AllEven 5 13 29 29 := by
  exact parity 3 7 3 3 7 3 23 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_13_31 : AllEven 5 13 31 31 := by
  exact parity 7 7 11 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_13_37 : AllEven 5 13 37 37 := by
  exact parity 17 7 7 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_17_19 : AllEven 5 17 19 19 := by
  exact parity 7 3 3 3 3 11 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_17_23 : AllEven 5 17 23 23 := by
  exact parity 3 3 7 3 7 11 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_17_29 : AllEven 5 17 29 29 := by
  exact parity 3 3 7 3 7 11 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_17_31 : AllEven 5 17 31 31 := by
  exact parity 7 3 3 3 3 11 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_17_37 : AllEven 5 17 37 37 := by
  exact parity 13 3 3 3 3 11 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_19_23 : AllEven 5 19 23 23 := by
  exact parity 3 7 3 3 7 3 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_19_29 : AllEven 5 19 29 31 := by
  exact parity 3 7 3 3 7 3 31 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_19_31 : AllEven 5 19 31 31 := by
  exact parity 7 7 11 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_19_37 : AllEven 5 19 37 37 := by
  exact parity 13 7 7 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_23_29 : AllEven 5 23 29 29 := by
  exact parity 3 3 11 3 7 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_23_31 : AllEven 5 23 31 31 := by
  exact parity 7 3 3 3 3 7 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_23_37 : AllEven 5 23 37 37 := by
  exact parity 13 3 3 3 3 7 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_29_31 : AllEven 5 29 31 31 := by
  exact parity 7 3 3 3 3 7 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_29_37 : AllEven 5 29 37 37 := by
  exact parity 13 3 3 3 3 7 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_5_31_37 : AllEven 5 31 37 37 := by
  exact parity 13 7 7 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_11_13 : AllEven 7 11 13 17 := by
  exact parity 5 3 3 5 17 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_11_17 : AllEven 7 11 17 23 := by
  exact parity 3 3 5 5 3 3 23 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_11_19 : AllEven 7 11 19 19 := by
  exact parity 13 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_11_23 : AllEven 7 11 23 23 := by
  exact parity 3 3 5 5 3 3 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_11_29 : AllEven 7 11 29 29 := by
  exact parity 3 3 13 5 3 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_11_31 : AllEven 7 11 31 31 := by
  exact parity 13 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_11_37 : AllEven 7 11 37 37 := by
  exact parity 5 3 3 5 19 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_13_17 : AllEven 7 13 17 19 := by
  exact parity 3 5 3 5 3 19 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_13_19 : AllEven 7 13 19 19 := by
  exact parity 11 5 5 5 5 17 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_13_23 : AllEven 7 13 23 23 := by
  exact parity 3 5 3 5 3 17 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_13_29 : AllEven 7 13 29 29 := by
  exact parity 3 5 3 5 3 17 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_13_31 : AllEven 7 13 31 31 := by
  exact parity 17 5 5 5 5 17 23 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_13_37 : AllEven 7 13 37 37 := by
  exact parity 5 5 11 5 11 17 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_17_19 : AllEven 7 17 19 19 := by
  exact parity 11 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_17_23 : AllEven 7 17 23 23 := by
  exact parity 3 3 11 5 3 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_17_29 : AllEven 7 17 29 29 := by
  exact parity 3 3 5 5 3 3 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_17_31 : AllEven 7 17 31 31 := by
  exact parity 13 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_17_37 : AllEven 7 17 37 37 := by
  exact parity 5 3 3 5 11 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_19_23 : AllEven 7 19 23 23 := by
  exact parity 3 11 3 5 3 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_19_29 : AllEven 7 19 29 29 := by
  exact parity 3 11 3 5 3 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_19_31 : AllEven 7 19 31 31 := by
  exact parity 13 11 11 5 5 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_19_37 : AllEven 7 19 37 37 := by
  exact parity 5 11 5 5 11 5 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_23_29 : AllEven 7 23 29 29 := by
  exact parity 3 3 5 5 3 3 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_23_31 : AllEven 7 23 31 31 := by
  exact parity 13 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_23_37 : AllEven 7 23 37 37 := by
  exact parity 5 3 3 5 11 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_29_31 : AllEven 7 29 31 31 := by
  exact parity 13 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_29_37 : AllEven 7 29 37 37 := by
  exact parity 5 3 3 5 11 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_7_31_37 : AllEven 7 31 37 37 := by
  exact parity 5 13 5 5 11 5 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_13_17 : AllEven 11 13 17 19 := by
  exact parity 3 5 3 3 5 3 19 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_13_19 : AllEven 11 13 19 19 := by
  exact parity 7 5 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_13_23 : AllEven 11 13 23 23 := by
  exact parity 3 5 3 3 5 3 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_13_29 : AllEven 11 13 29 29 := by
  exact parity 3 5 3 3 19 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_13_31 : AllEven 11 13 31 31 := by
  exact parity 7 5 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_13_37 : AllEven 11 13 37 37 := by
  exact parity 5 5 7 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_17_19 : AllEven 11 17 19 19 := by
  exact parity 7 3 3 3 3 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_17_23 : AllEven 11 17 23 23 := by
  exact parity 3 3 7 3 5 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_17_29 : AllEven 11 17 29 29 := by
  exact parity 3 3 5 3 13 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_17_31 : AllEven 11 17 31 31 := by
  exact parity 7 3 3 3 3 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_17_37 : AllEven 11 17 37 37 := by
  exact parity 5 3 3 3 3 5 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_19_23 : AllEven 11 19 23 23 := by
  exact parity 3 7 3 3 5 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_19_29 : AllEven 11 19 29 29 := by
  exact parity 3 7 3 3 13 3 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_19_31 : AllEven 11 19 31 31 := by
  exact parity 7 7 17 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_19_37 : AllEven 11 19 37 37 := by
  exact parity 5 7 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_23_29 : AllEven 11 23 29 29 := by
  exact parity 3 3 5 3 13 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_23_31 : AllEven 11 23 31 31 := by
  exact parity 7 3 3 3 3 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_23_37 : AllEven 11 23 37 37 := by
  exact parity 5 3 3 3 3 5 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_29_31 : AllEven 11 29 31 31 := by
  exact parity 7 3 3 3 3 13 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_29_37 : AllEven 11 29 37 37 := by
  exact parity 5 3 3 3 3 13 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_11_31_37 : AllEven 11 31 37 37 := by
  exact parity 5 7 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_17_19 : AllEven 13 17 19 19 := by
  exact parity 7 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_17_23 : AllEven 13 17 23 23 := by
  exact parity 3 3 7 5 3 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_17_29 : AllEven 13 17 29 29 := by
  exact parity 3 3 5 5 3 3 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_17_31 : AllEven 13 17 31 31 := by
  exact parity 7 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_17_37 : AllEven 13 17 37 37 := by
  exact parity 5 3 3 5 7 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_19_23 : AllEven 13 19 23 23 := by
  exact parity 3 7 3 5 3 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_19_29 : AllEven 13 19 29 29 := by
  exact parity 3 7 3 5 3 5 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_19_31 : AllEven 13 19 31 31 := by
  exact parity 7 7 11 5 5 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_19_37 : AllEven 13 19 37 37 := by
  exact parity 5 7 5 5 7 5 17 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_23_29 : AllEven 13 23 29 29 := by
  exact parity 3 3 5 5 3 3 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_23_31 : AllEven 13 23 31 31 := by
  exact parity 7 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_23_37 : AllEven 13 23 37 37 := by
  exact parity 5 3 3 5 7 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_29_31 : AllEven 13 29 31 31 := by
  exact parity 7 3 3 5 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_29_37 : AllEven 13 29 37 37 := by
  exact parity 5 3 3 5 7 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_13_31_37 : AllEven 13 31 37 37 := by
  exact parity 5 7 5 5 7 5 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_19_23 : AllEven 17 19 23 23 := by
  exact parity 3 7 3 3 7 3 13 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_19_29 : AllEven 17 19 29 29 := by
  exact parity 3 7 3 3 5 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_19_31 : AllEven 17 19 31 31 := by
  exact parity 7 7 11 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_19_37 : AllEven 17 19 37 37 := by
  exact parity 5 7 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_23_29 : AllEven 17 23 29 29 := by
  exact parity 3 3 5 3 5 7 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_23_31 : AllEven 17 23 31 31 := by
  exact parity 7 3 3 3 3 7 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_23_37 : AllEven 17 23 37 37 := by
  exact parity 5 3 3 3 3 7 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_29_31 : AllEven 17 29 31 31 := by
  exact parity 7 3 3 3 3 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_29_37 : AllEven 17 29 37 37 := by
  exact parity 5 3 3 3 3 5 7 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_17_31_37 : AllEven 17 31 37 37 := by
  exact parity 5 7 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_19_23_29 : AllEven 19 23 29 29 := by
  exact parity 3 3 5 7 3 3 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_19_23_31 : AllEven 19 23 31 31 := by
  exact parity 7 3 3 7 11 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_19_23_37 : AllEven 19 23 37 37 := by
  exact parity 5 3 3 7 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_19_29_31 : AllEven 19 29 31 31 := by
  exact parity 7 3 3 7 11 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_19_29_37 : AllEven 19 29 37 37 := by
  exact parity 5 3 3 7 5 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_19_31_37 : AllEven 19 31 37 37 := by
  exact parity 5 7 5 7 5 11 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_23_29_31 : AllEven 23 29 31 31 := by
  exact parity 7 3 3 3 3 5 5 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_23_29_37 : AllEven 23 29 37 37 := by
  exact parity 5 3 3 3 3 5 11 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_23_31_37 : AllEven 23 31 37 37 := by
  exact parity 5 7 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

theorem even_29_31_37 : AllEven 29 31 37 37 := by
  exact parity 5 7 5 3 3 3 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

end PrimeComplete.TripleParity
