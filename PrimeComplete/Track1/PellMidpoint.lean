import Mathlib

namespace PrimeComplete.PellMidpoint

/-- Continuant cut, with a coprime pair of consecutive denominators. -/
theorem mirror {d q r a b y : ℕ} (hc : Nat.Coprime q r)
    (hq : d ∣ q) (hy : y = q*a+r*b) : d ∣ y ↔ d ∣ b := by
  have h : Nat.Coprime d r := hc.coprime_dvd_left hq
  constructor
  · intro hd
    have hd' : d ∣ r*b := by
      rw [hy] at hd
      simpa using Nat.dvd_sub hd (dvd_mul_of_dvd_left hq a)
    exact h.dvd_of_dvd_mul_left hd'
  · intro hb
    rw [hy]
    exact dvd_add (dvd_mul_of_dvd_left hq a) (dvd_mul_of_dvd_right hb r)

/-- In a symmetric cut of the half-coefficient z, a shared divisor
    must divide the interior half-continuant. -/
theorem interior {d q r a b c z : ℕ} (hc : Nat.Coprime q r)
    (hq : d ∣ q) (hz : z = a*q^2+b*q*r+c*r^2) (hd : d ∣ z) : d ∣ c := by
  have h : z = q*(a*q+b*r)+r^2*c := by rw [hz]; ring
  exact (mirror (hc.pow_right 2) hq h).mp hd

/-- The coefficients are the two diagonal half-continuants and
    the off-diagonal continuant, respectively. -/
theorem cubic {d q r a b c z : ℕ} (hc : Nat.Coprime q r)
    (hq : d ∣ q) (hz : z = a*q^2+b*q*r+c*r^2) (hd : d ∣ z)
    (hp : 0 < q) (hr : 0 < r) (hi : 0 < c)
    (ha : c+1 ≤ a) (hb : 2*c+1 ≤ b) : d*(d+1)*(d+2) ≤ z := by
  have dc := Nat.le_of_dvd hi (interior hc hq hz hd)
  have dq := Nat.le_of_dvd hp hq
  calc
    d*(d+1)*(d+2) = (d+1)*d^2+(2*d+1)*d*1+d*1^2 := by ring
    _ ≤ a*q^2+b*q*r+c*r^2 := by gcongr <;> omega
    _ = z := hz.symm

/-- The two central factors are coprime. -/
theorem central {w r : ℕ} (h : Nat.Coprime w r) (c : ℕ) :
    Nat.Coprime w (c*w+r) := by
  let g := Nat.gcd w (c*w+r)
  have gw : g ∣ w := Nat.gcd_dvd_left _ _
  have gr : g ∣ r := by
    have hh : g ∣ c*w+r := Nat.gcd_dvd_right _ _
    simpa using Nat.dvd_sub hh (dvd_mul_of_dvd_right gw c)
  have gg := Nat.dvd_gcd gw gr
  rw [show Nat.gcd w r = 1 from h] at gg
  exact Nat.eq_one_of_dvd_one gg

/-- A prime power cannot be split between the central factors. -/
theorem concentration {d w r c z : ℕ}
    (he : z = w*(c*w+r)) (hd : d ∣ z)
    (h : Nat.Coprime d w) : d ∣ c*w+r := by
  rw [he] at hd
  exact h.dvd_of_dvd_mul_left hd

/-- The full Pell coefficient allows the extra factor two. -/
theorem fullCubic {d q r a b c y : ℕ} (hc : Nat.Coprime q r)
    (hq : d ∣ q) (hy : y = a*q^2+b*q*r+c*r^2) (hd : d ∣ y)
    (hp : 0 < q) (hr : 0 < r) (hi : 0 < c)
    (ha : c+2 ≤ a) (hb : 2*c+2 ≤ b) : d*(d+1)*(d+3) ≤ y := by
  have dc := Nat.le_of_dvd hi (interior hc hq hy hd)
  have dq := Nat.le_of_dvd hp hq
  calc
    d*(d+1)*(d+3) = (d+2)*d^2+(2*d+2)*d*1+d*1^2 := by ring
    _ ≤ a*q^2+b*q*r+c*r^2 := by gcongr <;> omega
    _ = y := hy.symm

#print axioms fullCubic

end PrimeComplete.PellMidpoint
