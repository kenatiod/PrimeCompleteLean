import PrimeComplete.Track2.Witness

/-! Odd norm-four solutions certify that the fundamental integral unit is
a cube in the half-integral coordinates. Reduce the exponent modulo three
using conjugation, so no maximal-order or minimal-trace oracle is needed. -/
namespace PrimeComplete.Track2.Cubic

variable {D a b : ℤ} {f : Pell.Solution₁ D}

/-- Twice each coordinate of the cube of (a+b√D)/2. -/
def Cube (a b : ℤ) (f : Pell.Solution₁ D) : Prop :=
  a^2 - D*b^2 = 4 ∧ 2*f.x = a^3 - 3*a ∧ 2*f.y = b*(a^2-1)

theorem make_cube (hn : a^2 - D*b^2 = 4) (ha : Odd a)
    (hx : 2 < a) (hy : 0 < b) :
    ∃ u : Pell.Solution₁ D, Cube a b u ∧ 1 < u.x ∧ 0 < u.y := by
  obtain ⟨t,rfl⟩ := ha
  let x := 4*t^3 + 6*t^2 - 1
  let y := 2*b*t*(t+1)
  have he : x^2 - D*y^2 = 1 := by
    dsimp [x,y]
    linear_combination 4*t^2*(t+1)^2 * hn
  refine ⟨Pell.Solution₁.mk x y he,⟨hn,?_,?_⟩,?_,?_⟩
  · change 2*x = _
    dsimp [x]; ring
  · change 2*y = _
    dsimp [y]; ring
  · change 1 < x
    have ht : 1 ≤ t := by omega
    have ht3 : 0 < t^3 := by positivity
    dsimp [x]
    nlinarith
  · change 0 < y
    have ht : 0 < t := by omega
    dsimp [y]; positivity

/-- Trace after dividing the half-integral unit by an integral unit. -/
theorem divide_trace {u : Pell.Solution₁ D} (hc : Cube a b u)
    (v : Pell.Solution₁ D) :
    (a*v.x-D*b*v.y)^3 - 3*(a*v.x-D*b*v.y) =
      2*(u.x*(v^3).x - D*u.y*(v^3).y) := by
  obtain ⟨hn,hx,hy⟩ := hc
  rw [show v^3 = v*v*v by rw [pow_succ,pow_two]]
  simp only [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul]
  linear_combination
    -(v.x^3+3*D*v.x*v.y^2) * hx + D*(3*v.x^2*v.y+D*v.y^3) * hy
    + (-3*D*a*v.x*v.y^2 + D^2*b*v.y^3) * hn
    + 3*(a*v.x-D*b*v.y) * v.prop

theorem divide_odd (hn : a^2 - D*b^2 = 4) (ha : Odd a)
    (v : Pell.Solution₁ D) : Odd (a*v.x-D*b*v.y) := by
  obtain ⟨t,ht⟩ := ha
  have h : (a*v.x-D*b*v.y)^2 =
      1 + 2*(2*t*(t+1) + D*(a^2-2)*v.y^2 - a*D*b*v.x*v.y) := by
    linear_combination a^2 * v.prop - D*v.y^2 * hn + (a+2*t+1)*ht
  have ho : (a*v.x-D*b*v.y) % 2 = 1 := by
    generalize a*v.x-D*b*v.y = c at *
    by_contra hbad
    have he : c = 2*(c/2) := by omega
    rw [he] at h
    ring_nf at h
    omega
  exact ⟨(a*v.x-D*b*v.y)/2,by omega⟩

/-- At a multiple of three the quotient would have trace 2 or -1.
The negative repeated root -1 is incompatible with positive D. -/
theorem reduced_trace (hf : Pell.IsFundamental f)
    (hn : a^2 - D*b^2 = 4) (ha : Odd a) (hx : 2 < a) (hy : 0 < b) :
    ∃ c d : ℤ, Odd c ∧ c^2 - D*d^2 = 4 ∧ c^3-3*c = 2*f.x := by
  obtain ⟨u,hc,hu,hu'⟩ := make_cube hn ha hx hy
  obtain ⟨j,hj⟩ := hf.eq_pow_of_nonneg (show 0 < u.x by omega) hu'.le
  let t := (j+1)/3
  let v := f^t
  let c := a*v.x-D*b*v.y
  let d := b*v.x-a*v.y
  have hodd : Odd c := divide_odd hn ha v
  have he : c^2-D*d^2 = 4 := by
    dsimp only [c,d]
    linear_combination (v.x^2-D*v.y^2)*hn + 4*v.prop
  have htr := divide_trace hc v
  change c^3 - 3*c = _ at htr
  have ht : j = t*3 ∨ j = t*3+1 ∨ j+1 = t*3 := by unfold t; omega
  rcases ht with h | h | h
  · have hh : u = v^3 := by rw [hj,h,pow_mul]
    rw [← hh] at htr
    have hzero : (c-2)*(c+1)^2 = 0 := by
      nlinarith only [htr,u.prop]
    have hpos := Pell.Solution₁.d_pos_of_one_lt_x hf.1
    have hd : 0 ≤ D*d^2 := by positivity
    obtain ⟨l,hl⟩ := hodd
    rcases mul_eq_zero.mp hzero with hz | hz
    · omega
    · nlinarith
  · refine ⟨c,d,hodd,he,?_⟩
    have hh : u = v^3*f := by rw [hj,h,pow_succ,pow_mul]
    rw [hh,Pell.Solution₁.x_mul,Pell.Solution₁.y_mul] at htr
    linear_combination htr + 2*f.x*(v^3).prop
  · refine ⟨c,d,hodd,he,?_⟩
    have hh : v^3 = u*f := by rw [hj,← pow_succ,h,pow_mul]
    rw [hh,Pell.Solution₁.x_mul,Pell.Solution₁.y_mul] at htr
    linear_combination htr + 2*f.x*u.prop

/-- A single odd trace of norm four suffices. The returned trace may differ. -/
theorem fundamental_cube (hf : Pell.IsFundamental f)
    (hn : a^2 - D*b^2 = 4) (ha : Odd a) (hx : 2 < a) (hy : 0 < b) :
    ∃ k : ℕ, 0 < k ∧ ∃ e : ℤ, 0 < e ∧ Cube (2*(k:ℤ)+1) e f := by
  obtain ⟨c,d,ho,he,ht⟩ := reduced_trace hf hn ha hx hy
  have hD := Pell.Solution₁.d_pos_of_one_lt_x hf.1
  have hfx := hf.1
  have hfy := hf.2.1
  have hc : 2 < c := by
    by_contra! h
    nlinarith only [ht,hfx,mul_nonpos_of_nonpos_of_nonneg
      (show c-2 ≤ 0 by omega) (sq_nonneg (c+1))]
  have hd : d ≠ 0 := by intro h; rw [h] at he; nlinarith
  have ha' : c^2 - D*|d|^2 = 4 := by rw [sq_abs]; exact he
  obtain ⟨w,hw,_,hwy⟩ := make_cube ha' ho hc (abs_pos.mpr hd)
  have hwx : w.x = f.x := by linarith only [hw.2.1,ht]
  have hp := w.prop
  rw [hwx] at hp
  have hsq : w.y^2 = f.y^2 := by
    apply mul_left_cancel₀ (ne_of_gt hD)
    linarith only [hp,f.prop]
  have hye : w.y = f.y := by nlinarith
  obtain ⟨t,hc'⟩ := ho
  refine ⟨t.toNat,by omega,|d|,abs_pos.mpr hd,?_⟩
  rw [show 2*(t.toNat:ℤ)+1 = c by omega]
  exact ⟨ha',ht.symm,by rw [← hye]; exact hw.2.2⟩

end PrimeComplete.Track2.Cubic
