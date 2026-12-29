import Mathlib

namespace PrimeComplete.PellCoefficient

/-- A square representative modulo the square of a candidate divisor. -/
def SquareAt (a d : ℤ) : Prop := ∃ w : ℤ, d^2 ∣ w^2 - a

/-- Split equation on a Pell pair with odd x. -/
theorem splitUnit {A B u v : ℤ} (h : B*v^2 - A*u^2 = 1) :
    (2*A*u^2+1)^2 - A*B*(2*u*v)^2 = 1 := by
  linear_combination -4*A*u^2*h

theorem leftRestriction {A B u v d : ℤ} (h : B*v^2 - A*u^2 = 1)
    (hd : d ∣ u) : SquareAt B d := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨B*v,A*B*k^2,?_⟩
  rw [hk] at h
  linear_combination B*h

theorem rightRestriction {A B u v d : ℤ} (h : B*v^2 - A*u^2 = 1)
    (hd : d ∣ v) : SquareAt (-A) d := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨A*u,A*B*k^2,?_⟩
  rw [hk] at h
  linear_combination -A*h

/-- If either side of a split could supply the same divisor, -D must
    be square modulo its square. The two possibilities can use different units. -/
theorem bothSides {A B d : ℤ} (l : SquareAt B d) (r : SquareAt (-A) d) :
    SquareAt (-(A*B)) d := by
  obtain ⟨w,i,hi⟩ := l
  obtain ⟨z,j,hj⟩ := r
  refine ⟨w*z,i*z^2+B*j,?_⟩
  linear_combination z^2*hi + B*hj

theorem absent {A B u v q : ℤ} (h : B*v^2 - A*u^2 = 1)
    (hq : Prime q) (l : ¬ SquareAt B q) (r : ¬ SquareAt (-A) q) :
    ¬ q ∣ u*v := by
  intro hd
  rcases hq.dvd_or_dvd hd with hl | hr
  · exact l (leftRestriction h hl)
  · exact r (rightRestriction h hr)

end PrimeComplete.PellCoefficient
