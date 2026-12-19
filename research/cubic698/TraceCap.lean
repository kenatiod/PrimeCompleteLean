import PrimeComplete.Track2.CubicDescent

/-! The fundamental odd trace controls every other positive odd norm-four
trace. This is a divisibility statement for the inner consecutive product.
No input trace has to be proved minimal. -/
namespace PrimeComplete.Track2.TraceCap
open Cubic

variable {D a b A B : ℤ} {f : Pell.Solution₁ D}

/-- Retain the quotient in the exponent reduction from Cubic.reduced_trace. -/
theorem reduced_with_power (hf : Pell.IsFundamental f)
    (hn : a^2 - D*b^2 = 4) (ha : Odd a) (hx : 2 < a) (hy : 0 < b) :
    ∃ t : ℕ, ∃ c : ℤ, c = a*(f^t).x-D*b*(f^t).y ∧ c^3-3*c = 2*f.x := by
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
  · refine ⟨t,c,rfl,?_⟩
    have hh : u = v^3*f := by rw [hj,h,pow_succ,pow_mul]
    rw [hh,Pell.Solution₁.x_mul,Pell.Solution₁.y_mul] at htr
    linear_combination htr + 2*f.x*(v^3).prop
  · refine ⟨t,c,rfl,?_⟩
    have hh : v^3 = u*f := by rw [hj,← pow_succ,h,pow_mul]
    rw [hh,Pell.Solution₁.x_mul,Pell.Solution₁.y_mul] at htr
    linear_combination htr + 2*f.x*u.prop

/-- If a is the positive trace above the fundamental unit, a²−1 divides
A²−1 for every positive odd trace A on the branch. -/
theorem trace_dvd (hf : Pell.IsFundamental f) (hc : Cube a b f) (ha : 2 < a)
    (hn : A^2 - D*B^2 = 4) (ho : Odd A) (hx : 2 < A) (hy : 0 < B) :
    a^2-1 ∣ A^2-1 := by
  obtain ⟨t,c,he,ht⟩ := reduced_with_power hf hn ho hx hy
  have hzero : (c-a)*(c^2+c*a+a^2-3) = 0 := by
    linear_combination ht + hc.2.1
  have hpos : 0 < c^2+c*a+a^2-3 := by
    nlinarith [sq_nonneg (2*c+a)]
  have hca : c = a := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hpos.ne')
  rw [hca] at he
  let v := f^t
  change a = A*v.x-D*B*v.y at he
  have hid : a^2-A^2 = (2*v.y)*D*((A^2-2)*v.y-A*B*v.x) := by
    rw [he]
    linear_combination A^2*v.prop - D*v.y^2*hn
  have hdiv : a^2-1 ∣ 2*v.y := by
    obtain ⟨j,hj⟩ := RankSet.y_dvd_power f t
    change a^2-1 ∣ 2*(f^t).y
    rw [hj,← mul_assoc,hc.2.2]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [show A^2-1 = (a^2-1)-(a^2-A^2) by ring,hid]
  exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _)

def S : Finset ℕ := (Finset.range 42).filter Nat.Prime

theorem small {d : ℕ} {p : ℕ} (hp : p ∈ allowed (d:ℤ) S) : p ≤ 41 := by
  rcases Finset.mem_insert.mp hp with h|h
  · omega
  rcases Finset.mem_insert.mp h with h|h
  · omega
  have hS : p ∈ S := (Finset.mem_filter.mp h).1
  have := Finset.mem_range.mp (Finset.mem_filter.mp hS).1
  omega

/-- For an allowed candidate k, every factor of four times its product
is small. Thus its divisors are coprime to any cofactor avoiding 41!. -/
theorem coprime_inner {d k C : ℕ} (hk : Candidate (d:ℤ) S k)
    (hC : Nat.Coprime C (Nat.factorial 41)) :
    Nat.Coprime (4*(k*(k+1))) C := by
  by_contra h
  obtain ⟨p,hp,hpd,hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hle : p ≤ 41 := by
    rcases hp.dvd_mul.mp hpd with h4|ht
    · have := Nat.le_of_dvd (by decide : 0 < 4) h4
      omega
    have hk0 := hk.1
    exact small (hk.2.1 (hp.mem_primeFactors ht (by positivity)))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p,hp,hpc,Nat.dvd_factorial hp.pos hle⟩) hC

/-- A cap M need only contain the small part of A²−1. -/
theorem candidate_divisor {d k M C : ℕ}
    (hn : A^2 - (d:ℤ)*B^2 = 4) (ho : Odd A) (hx : 2 < A) (hy : 0 < B)
    (hcap : A^2-1 = (M:ℤ)*C) (hC : Nat.Coprime C (Nat.factorial 41))
    (hk : Candidate (d:ℤ) S k) :
    ∃ e : ℕ, 0 < e ∧ d*e^2+3 ∣ M := by
  obtain ⟨u,_,hu,_⟩ := make_cube hn ho hx hy
  obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hu) (Pell.Solution₁.d_nonsquare_of_one_lt_x hu)
  obtain ⟨j,hj,e,he,hf'⟩ := fundamental_cube hf hn ho hx hy
  have ht := trace_dvd hf hf' (by omega) hn ho hx hy
  obtain ⟨r,hr,hr'⟩ := hk.2.2
  have ht' := trace_dvd hf hf' (by omega) hr' ⟨(k:ℤ),rfl⟩
    (by have := hk.1; omega) hr
  have heq : (2*(j:ℤ)+1)^2-1 = ((d*e.toNat^2+3:ℕ):ℤ) := by
    push_cast
    rw [Int.toNat_of_nonneg he.le]
    linarith only [hf'.1]
  rw [heq,hcap] at ht
  rw [heq,show (2*(k:ℤ)+1)^2-1 = ((4*(k*(k+1)):ℕ):ℤ) by push_cast; ring] at ht'
  have h1 : d*e.toNat^2+3 ∣ M*C := by exact_mod_cast ht
  have h2 : d*e.toNat^2+3 ∣ 4*(k*(k+1)) := by exact_mod_cast ht'
  exact ⟨e.toNat,by omega,((coprime_inner hk hC).of_dvd_left h2).dvd_mul_right.mp h1⟩

structure Row where
  d : ℕ
  a : ℕ
  b : ℕ
  cap : ℕ
  limit : ℕ
  sizeGroup : Bool

def check (r : Row) : Bool :=
  let C := (r.a^2-1)/r.cap
  decide (2 < r.a ∧ r.a % 2 = 1 ∧ 0 < r.b ∧
    r.a^2 = r.d*r.b^2+4 ∧ r.a^2 = r.cap*C+1 ∧
    Nat.gcd C (Nat.factorial 41) = 1 ∧
    r.cap < r.d*(r.limit+1)^2+3) &&
  (List.range r.limit).all fun i => r.cap % (r.d*(i+1)^2+3) != 0

def Closed (d : ℕ) : Prop :=
  (∀ k, ¬ Candidate (d:ℤ) S k) ∧
  ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m:ℤ)*((m:ℤ)+1) = (d:ℤ)*z^2 ∧
    (m*(m+1)).primeFactors ⊆ S

theorem sound (r : Row) (h : check r = true) : Closed r.d := by
  let C := (r.a^2-1)/r.cap
  unfold check at h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,ho,hb,hn,hm,hg,hl⟩ := of_decide_eq_true h1
  have hx : 2 < (r.a:ℤ) := by omega
  have hy : 0 < (r.b:ℤ) := by omega
  have ha' : Odd (r.a:ℤ) := ⟨(r.a:ℤ)/2,by omega⟩
  have hn' : (r.a:ℤ)^2-(r.d:ℤ)*(r.b:ℤ)^2 = 4 := by
    have hh := congrArg (fun x : ℕ => (x:ℤ)) hn
    push_cast at hh
    linarith
  have hm' : (r.a:ℤ)^2-1 = (r.cap:ℤ)*C := by
    change r.a^2 = r.cap*C+1 at hm
    have hh := congrArg (fun x : ℕ => (x:ℤ)) hm
    push_cast at hh
    linarith
  have bad : ∀ k, ¬ Candidate (r.d:ℤ) S k := by
    intro k hk
    obtain ⟨e,he,hd⟩ := candidate_divisor hn' ha' hx hy hm' hg hk
    have hpos : 0 < r.cap := by
      by_contra! h0
      rw [show r.cap = 0 by omega,zero_mul] at hm
      nlinarith
    have hle := Nat.le_of_dvd hpos hd
    have he' : e ≤ r.limit := by
      by_contra! hgt
      have ht : (r.limit+1)^2 ≤ e^2 := Nat.pow_le_pow_left hgt 2
      have := Nat.mul_le_mul_left r.d ht
      omega
    have hh := List.all_eq_true.mp h2 (e-1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel he,Nat.mod_eq_zero_of_dvd hd] at hh
    contradiction
  exact ⟨bad,Cubic.exclude hn' ha' hx hy bad⟩

theorem block (rs : List Row) (h : rs.all check = true) :
    ∀ r ∈ rs, Closed r.d := by
  intro r hr
  exact sound r (List.all_eq_true.mp h r hr)

end PrimeComplete.Track2.TraceCap
