import Mathlib

/-! Local propagation when the successor is a power of a single prime. -/
namespace PrimeComplete.ExponentFaces

/-- A positive period and the absence of any earlier return at r
transfer every return to q. No bound on the exponent is used. -/
theorem transfer {A B : Type*} [Monoid A] [Monoid B] {x : A} {y : B}
    (d : ℕ) (hd : 0 < d) (hx : x ^ d = 1) (hy : y ^ d = 1)
    (hmin : ∀ i : Fin d, x ^ i.val = 1 → i.val = 0)
    (e : ℕ) (he : x ^ e = 1) : y ^ e = 1 := by
  have hx' : x ^ e = x ^ (e % d) := by
    calc
      x ^ e = x ^ (e % d + d * (e / d)) := congrArg (fun n : ℕ => x ^ n) (Nat.mod_add_div e d).symm
      _ = x ^ (e % d) := by rw [pow_add, pow_mul, hx, one_pow, mul_one]
  have hy' : y ^ e = y ^ (e % d) := by
    calc
      y ^ e = y ^ (e % d + d * (e / d)) := congrArg (fun n : ℕ => y ^ n) (Nat.mod_add_div e d).symm
      _ = y ^ (e % d) := by rw [pow_add, pow_mul, hy, one_pow, mul_one]
  have hz : e % d = 0 := hmin ⟨e % d, Nat.mod_lt e hd⟩ (hx'.symm.trans he)
  rw [hy', hz, pow_zero]

/-- If m+1=p^e and r divides m, then q must also divide m. -/
def Forces (p r q : ℕ) : Prop :=
  ∀ e : ℕ, (p : ZMod r) ^ e = 1 → (p : ZMod q) ^ e = 1

theorem forces_dvd {m e p r q : ℕ} (h : Forces p r q) (he : m + 1 = p ^ e)
    (hr : r ∣ m) : q ∣ m := by
  have hz : (m : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff m r).mpr hr
  have h1 : (p : ZMod r) ^ e = 1 := by
    rw [← Nat.cast_pow, ← he, Nat.cast_add, Nat.cast_one, hz, zero_add]
  have h2 := h e h1
  rw [← Nat.cast_pow, ← he, Nat.cast_add, Nat.cast_one] at h2
  exact (ZMod.natCast_eq_zero_iff m q).mp (add_right_cancel (h2.trans (zero_add 1).symm))

theorem force_2_11_31 : Forces 2 11 31 := by
  exact transfer (x := (2 : ZMod 11)) (y := (2 : ZMod 31)) 10
    (by decide) (by decide) (by decide) (by decide)

theorem force_3_19_37 : Forces 3 19 37 := by
  exact transfer (x := (3 : ZMod 19)) (y := (3 : ZMod 37)) 18
    (by decide) (by decide) (by decide) (by decide)

theorem force_5_7_31 : Forces 5 7 31 := by
  exact transfer (x := (5 : ZMod 7)) (y := (5 : ZMod 31)) 6
    (by decide) (by decide) (by decide) (by decide)

theorem force_7_13_43 : Forces 7 13 43 := by
  exact transfer (x := (7 : ZMod 13)) (y := (7 : ZMod 43)) 12
    (by decide) (by decide) (by decide) (by decide)

theorem force_11_13_37 : Forces 11 13 37 := by
  exact transfer (x := (11 : ZMod 13)) (y := (11 : ZMod 37)) 12
    (by decide) (by decide) (by decide) (by decide)

theorem force_13_19_61 : Forces 13 19 61 := by
  exact transfer (x := (13 : ZMod 19)) (y := (13 : ZMod 61)) 18
    (by decide) (by decide) (by decide) (by decide)

theorem force_17_5_29 : Forces 17 5 29 := by
  exact transfer (x := (17 : ZMod 5)) (y := (17 : ZMod 29)) 4
    (by decide) (by decide) (by decide) (by decide)

theorem force_19_7_127 : Forces 19 7 127 := by
  exact transfer (x := (19 : ZMod 7)) (y := (19 : ZMod 127)) 6
    (by decide) (by decide) (by decide) (by decide)

theorem force_23_5_53 : Forces 23 5 53 := by
  exact transfer (x := (23 : ZMod 5)) (y := (23 : ZMod 53)) 4
    (by decide) (by decide) (by decide) (by decide)

theorem force_17_11_71 : Forces 17 11 71 := by
  exact transfer (x := (17 : ZMod 11)) (y := (17 : ZMod 71)) 10
    (by decide) (by decide) (by decide) (by decide)

theorem force_29_11_31 : Forces 29 11 31 := by
  exact transfer (x := (29 : ZMod 11)) (y := (29 : ZMod 31)) 10
    (by decide) (by decide) (by decide) (by decide)

theorem force_2_29_43 : Forces 2 29 43 := by
  exact transfer (x := (2 : ZMod 29)) (y := (2 : ZMod 43)) 28
    (by decide) (by decide) (by decide) (by decide)

theorem force_5_23_67 : Forces 5 23 67 := by
  exact transfer (x := (5 : ZMod 23)) (y := (5 : ZMod 67)) 22
    (by decide) (by decide) (by decide) (by decide)

theorem force_23_31_41 : Forces 23 31 41 := by
  exact transfer (x := (23 : ZMod 31)) (y := (23 : ZMod 41)) 10
    (by decide) (by decide) (by decide) (by decide)

theorem force_29_13_67 : Forces 29 13 67 := by
  exact transfer (x := (29 : ZMod 13)) (y := (29 : ZMod 67)) 3
    (by decide) (by decide) (by decide) (by decide)

theorem force_31_13_37 : Forces 31 13 37 := by
  exact transfer (x := (31 : ZMod 13)) (y := (31 : ZMod 37)) 4
    (by decide) (by decide) (by decide) (by decide)

theorem force_3_17_41 : Forces 3 17 41 := by
  exact transfer (x := (3 : ZMod 17)) (y := (3 : ZMod 41)) 16
    (by decide) (by decide) (by decide) (by decide)

theorem force_11_29_43 : Forces 11 29 43 := by
  exact transfer (x := (11 : ZMod 29)) (y := (11 : ZMod 43)) 28
    (by decide) (by decide) (by decide) (by decide)

theorem force_19_37_73 : Forces 19 37 73 := by
  exact transfer (x := (19 : ZMod 37)) (y := (19 : ZMod 73)) 36
    (by decide) (by decide) (by decide) (by decide)

theorem force_29_37_61 : Forces 29 37 61 := by
  exact transfer (x := (29 : ZMod 37)) (y := (29 : ZMod 61)) 12
    (by decide) (by decide) (by decide) (by decide)

theorem force_31_7_331 : Forces 31 7 331 := by
  exact transfer (x := (31 : ZMod 7)) (y := (31 : ZMod 331)) 6
    (by decide) (by decide) (by decide) (by decide)

theorem force_37_11_41 : Forces 37 11 41 := by
  exact transfer (x := (37 : ZMod 11)) (y := (37 : ZMod 41)) 5
    (by decide) (by decide) (by decide) (by decide)

end PrimeComplete.ExponentFaces
