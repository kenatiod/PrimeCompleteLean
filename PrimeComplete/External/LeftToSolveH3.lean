import Mathlib

/-!
Pell descent for Left to Solve R1.H3, from https://github.com/lefttosolve2/open-math-agents
Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
See licenses/LeftToSolve. Statement by Sudharsan Rajendiran, reduction by @para1lel.
Modified for PrimeCompleteLean: excerpt only the definitions, Pell descent
and H3, expose extract, adapt Mathlib names. No conjecture or CRT proof imported.
-/

namespace OMA.S_oeis_a141399

/-- The product of the first r primes (A002110(r)). -/
noncomputable def primorial (r : ℕ) : ℕ := ∏ i ∈ Finset.range r, Nat.nth Nat.Prime i

/-- m is p(r)-smooth: no prime factor exceeds the r-th prime. -/
def Smooth (r m : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ m → q ≤ Nat.nth Nat.Prime (r - 1)

end OMA.S_oeis_a141399

namespace OMA.R_oeis_a141399_R1
open OMA.S_oeis_a141399
open Pell

/-- The quotient of Pell second coordinates. Modulo any divisor
of D the first coordinate is a pure power, hence the quotient has the
same residue as a formal derivative. -/
private lemma multiplier {D : ℤ} (v : Solution₁ D) (hv : 1 < v.x) (n : ℕ) :
    ∃ c : ℤ, (v^(n+1)).y = v.y*c ∧ (n : ℤ)+1 ≤ c ∧
      (0 < n → (n : ℤ)+1 < c) ∧
      ∀ t : ℤ, t ∣ D → (v^(n+1)).x ≡ v.x^(n+1) [ZMOD t] ∧
        c ≡ ((n : ℤ)+1)*v.x^n [ZMOD t] := by
  induction n with
  | zero => exact ⟨1,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨c,m,hc,_,h⟩ := ih
    have hx := Solution₁.x_pow_pos (zero_lt_one.trans hv) (n+1)
    have hc' : c < v.x*c := lt_mul_of_one_lt_left (by omega) hv
    refine ⟨(v^(n+1)).x + v.x*c, ?_, by omega, by omega, ?_⟩
    · rw [pow_succ v (n+1), Solution₁.y_mul, m]
      ring
    intro t ht
    obtain ⟨a,b⟩ := h t ht
    constructor
    · rw [pow_succ v (n+1),Solution₁.x_mul,pow_succ v.x (n+1)]
      have z : D*((v^(n+1)).y*v.y) ≡ 0 [ZMOD t] :=
        Int.modEq_zero_iff_dvd.mpr (ht.trans (dvd_mul_right _ _))
      simpa using (a.mul_right v.x).add z
    · refine (a.add (b.mul_left v.x)).trans ?_
      unfold Int.ModEq
      congr 1
      push_cast
      rw [pow_succ]
      ring


/-- Keeping the first correction modulo D² makes a single factor of
p in the coefficient sufficient when p ≥ 5. The factor 6 clears both
binomial denominators. -/
private lemma expand {D : ℤ} (v : Solution₁ D) (hv : 0 < v.y) (hx : 1 < v.x)
    (n : ℕ) (c : ℤ) (hc : (v^(n+1)).y = v.y*c) :
    ∃ f g : ℤ,
      6*v.x^2*(v^(n+1)).x = 6*v.x^(n+3) +
        3*n*(n+1:ℤ)*v.x^(n+1)*D*v.y^2 + D^2*f ∧
      6*v.x^2*c = 6*(n+1:ℤ)*v.x^(n+2) +
        (n-1:ℤ)*n*(n+1:ℤ)*v.x^n*D*v.y^2 + D^2*g := by
  induction n generalizing c with
  | zero =>
    simp only [zero_add,pow_one] at hc
    have he : 1 = c := mul_left_cancel₀ (a := v.y) hv.ne' (by simpa using hc)
    subst c
    refine ⟨0,0,?_ ,?_⟩ <;> simp <;> ring
  | succ n ih =>
    obtain ⟨b,hb,_⟩ := multiplier v hx n
    obtain ⟨f,g,h1,h2⟩ := ih b hb
    have cc : c = (v^(n+1)).x + v.x*b := by
      apply mul_left_cancel₀ hv.ne'
      rw [← hc, pow_succ v (n.succ), Solution₁.y_mul, hb]
      ring
    refine ⟨v.x*f + D*v.y^2*g + (n-1:ℤ)*n*(n+1:ℤ)*v.x^n*v.y^4,
      f+v.x*g, ?_, ?_⟩
    · rw [pow_succ v (n.succ), Solution₁.x_mul, hb]
      push_cast
      linear_combination v.x*h1 + D*v.y^2*h2
    · rw [cc]
      push_cast
      linear_combination h1 + v.x*h2

/-- Størmer descent with a smaller coefficient. Choose a prime index p of
a proper power. Its multiplier is larger than p, but every prime q dividing
it must equal p, and even q² cannot divide it. -/
private lemma initial {D : ℤ} (u : Solution₁ D) (hx : 1 < u.x) (hy : 0 < u.y)
    (support : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y →
      (p : ℤ) ∣ D ∧ ((p : ℤ) ∣ 6 → (p : ℤ)^2 ∣ D)) :
    IsFundamental u := by
  obtain ⟨v,hv⟩ := IsFundamental.exists_of_not_isSquare
    (u.d_pos_of_one_lt_x hx) (u.d_nonsquare_of_one_lt_x hx)
  obtain ⟨n,hn⟩ := hv.eq_pow_of_nonneg (zero_lt_one.trans hx) hy.le
  by_cases h1 : n = 1
  · simpa [hn,h1] using hv
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨k,hk⟩ := dvd
  have hk0 : k ≠ 0 := by
    intro e
    simp [hk,e] at hn
    simp [hn] at hy
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  obtain ⟨c,e,_,large,res⟩ := multiplier v hv.1 a
  have big : (p : ℤ) < c := by
    have := large (by have := hp.two_le; omega)
    omega
  have dcy : c ∣ u.y := by
    rw [hn,hk,pow_mul]
    have step (s : ℕ) : (v^p).y ∣ ((v^p)^s).y := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ, Solution₁.y_mul]
        exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_left ih _)
    apply dvd_trans _ (step _)
    rw [ha,e]
    exact dvd_mul_left _ _
  have castc : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (by omega)
  have ub : p < c.natAbs := by omega
  have fac {q : ℕ} (hq : q.Prime) (dq : q ∣ c.natAbs) : q = p ∧ ¬ q*q ∣ c.natAbs := by
    have prime := Nat.prime_iff_prime_int.mp hq
    have qc : (q : ℤ) ∣ c := Int.natCast_dvd.mpr dq
    obtain ⟨d1,special⟩ := support q hq (qc.trans dcy)
    have nx (s : ℕ) : ¬ (q : ℤ) ∣ v.x ^ s := by
      intro e'
      apply prime.not_dvd_one
      rw [← v.prop]
      exact dvd_sub (dvd_pow (prime.dvd_of_dvd_pow e') (by decide : 2 ≠ 0))
        (d1.trans (dvd_mul_right _ _))
    have mod (t : ℤ) (dt : t ∣ D) : t ∣ c ↔ t ∣ (p : ℤ)*v.x^a := by
      rw [ha, Nat.cast_succ]
      exact (res t dt).2.dvd_iff
    have qp : (q : ℤ) ∣ p := (prime.dvd_mul.mp ((mod _ d1).mp qc)).resolve_right (nx a)
    have qp' := (Nat.dvd_prime_two_le hp hq.two_le).mp (by exact_mod_cast qp)
    refine ⟨qp',fun h2 => ?_⟩
    have q2 : (q : ℤ)^2 ∣ c := by
      rw [pow_two,← castc]
      exact_mod_cast h2
    by_cases small : (q : ℤ) ∣ 6
    · have wrong := (mod _ (special small)).mp q2
      rw [pow_two,← qp'] at wrong
      exact nx a ((mul_dvd_mul_iff_left prime.ne_zero).mp wrong)
    obtain ⟨f,g,_,corr⟩ := expand v hv.2.1 hv.1 a c e
    have ix : (a : ℤ) + 1 = q := by omega
    rw [ix] at corr
    have lead : (q : ℤ)^2 ∣ 6*(q : ℤ)*v.x^(a+2) := by
      have endterm : (q : ℤ)^2 ∣ D^2*g := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d1 _) _
      have middle : (q : ℤ)^2 ∣ (a-1:ℤ)*a*(q : ℤ)*v.x^a*D*v.y^2 := by
        rw [pow_two]
        obtain ⟨z,hz⟩ := d1
        exact ⟨((a-1:ℤ)*a*v.x^a*v.y^2*z), by
          linear_combination ((a-1:ℤ)*a*q*v.x^a*v.y^2)*hz⟩
      have whole : (q : ℤ)^2 ∣ 6*v.x^2*c := dvd_mul_of_dvd_right q2 _
      rw [corr] at whole
      exact (dvd_add_left middle).mp ((dvd_add_left endterm).mp whole)
    rw [pow_two, mul_comm 6 (q:ℤ),mul_assoc] at lead
    have res' := (mul_dvd_mul_iff_left prime.ne_zero).mp lead
    exact nx (a+2) ((prime.dvd_mul.mp res').resolve_left small)
  obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd (show c.natAbs ≠ 1 by omega)
  obtain ⟨qp,d2⟩ := fac hq dq
  obtain ⟨w,hw⟩ := dq
  have ne : w ≠ 1 := by intro one; rw [one,mul_one] at hw; omega
  obtain ⟨z,hz,dz⟩ := Nat.exists_prime_and_dvd ne
  have ze := (fac hz (dz.trans (show w ∣ c.natAbs from hw.symm ▸ dvd_mul_left w q))).1
  exfalso
  apply d2
  rw [hw]
  exact Nat.mul_dvd_mul (dvd_refl _) (by rwa [qp,← ze])

private lemma Ppos (r : ℕ) : 0 < S_oeis_a141399.primorial r :=
  Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos

private lemma dividesP {q r : ℕ} (hr : 1 ≤ r) (hq : q.Prime)
    (h : q ≤ Nat.nth Nat.Prime (r-1)) : q ∣ S_oeis_a141399.primorial r := by
  have e := Nat.nth_count hq
  have hi : Nat.count Nat.Prime q ≤ r-1 :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp (e.le.trans h)
  have d := Finset.dvd_prod_of_mem (Nat.nth Nat.Prime)
    (show Nat.count Nat.Prime q ∈ Finset.range r from Finset.mem_range.mpr (by omega))
  rwa [e] at d

/-- For fixed r there are only finitely many coefficients D and at most
one fundamental solution at each D. Put only the primes missing from the
squarefree part, and possibly 2 and 3, into the extra square factor. -/
lemma extract {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (left : Smooth r m) (right : Smooth r (m+1)) :
    ∃ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 ∧ ∃ u : Solution₁ (D : ℤ),
      IsFundamental u ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) ∧
      u.x = (2*m+1:ℤ) := by
  let P := S_oeis_a141399.primorial r
  let A := 4*m*(m+1)
  have hA : 0 < A := by unfold A; positivity
  have all (p : ℕ) (hp : p.Prime) (hd : p ∣ A) : p ∣ P := by
    apply dividesP hr hp
    rcases hp.dvd_mul.mp hd with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (n:=2) (by simpa using h)
        exact ((Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h2).le.trans
          (Nat.prime_nth_prime _).two_le
      exact left p hp h
    exact right p hp h
  obtain ⟨d,y,_,hy,eq,free⟩ := Nat.sq_mul_squarefree_of_pos hA
  have da : d ∣ A := eq ▸ dvd_mul_left d (y^2)
  have ya : y ∣ A := by
    rw [← eq]
    exact (dvd_pow_self y (by decide : 2 ≠ 0)).trans (dvd_mul_right _ _)
  have dp : d ∣ P := by
    rw [← Nat.prod_primeFactors_of_squarefree free, Nat.prod_primeFactors_dvd_iff (Ppos r).ne']
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨pr,all p pr ((Nat.dvd_of_mem_primeFactors hp).trans da),(Ppos r).ne'⟩
  obtain ⟨w,hw⟩ := dp
  let c := y.gcd (P.gcd (6*w))
  have cp : c ∣ P := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have cw : c ∣ 6*w := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  obtain ⟨z,hz⟩ : c ∣ y := Nat.gcd_dvd_left _ _
  have hz0 : 0 < z := Nat.pos_of_mul_pos_left (hz ▸ hy : 0 < c*z)
  let D := d*c^2
  have small : D ∣ 6*P^2 := by
    have e : d*(6*w) = 6*P := by rw [hw]; ring
    have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl d) cw) cp
    rw [e, mul_assoc d, ← pow_two, mul_assoc 6, ← pow_two] at h
    exact h
  have de : (2*m+1:ℤ)^2 - (D:ℤ)*(z:ℤ)^2 = 1 := by
    change y^2*d = 4*m*(m+1) at eq
    rw [hz] at eq
    have e : ((c:ℤ)*z)^2*d = 4*m*(m+1:ℤ) := by exact_mod_cast eq
    unfold D
    push_cast
    linear_combination -e
  let u := Solution₁.mk (2*m+1:ℤ) (z:ℤ) de
  have supp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y →
      (p : ℤ) ∣ D ∧ ((p : ℤ) ∣ 6 → (p : ℤ)^2 ∣ (D:ℤ)) := by
    intro p hp h
    change (p:ℤ) ∣ (z:ℤ) at h
    have pz : p ∣ z := by exact_mod_cast h
    have py : p ∣ y := by rw [hz]; exact dvd_mul_of_dvd_right pz _
    have pp := all p hp (py.trans ya)
    have sq (h6 : p ∣ 6*w) : (p:ℤ)^2 ∣ (D:ℤ) := by
      have pc : p ∣ c := Nat.dvd_gcd py (Nat.dvd_gcd pp h6)
      have h' : p^2 ∣ D := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pc _) _
      exact_mod_cast h'
    constructor
    · rw [hw] at pp
      rcases hp.dvd_mul.mp pp with pd|pw
      · exact_mod_cast (show p ∣ D from dvd_mul_of_dvd_left pd _)
      exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (sq (dvd_mul_of_dvd_right pw _))
    · intro p6
      exact sq (dvd_mul_of_dvd_left (by exact_mod_cast p6) _)
  exact ⟨D,small,u,initial u (show 1 < (2*m+1:ℤ) by omega)
    (show 0 < (z:ℤ) by omega) supp,fun p hp h => (supp p hp h).1,rfl⟩

/-- Above 109, bound the square of the fundamental first coordinate when
all prime factors of the second coordinate occur in the coefficient. -/
def H3 : Prop :=
  ∀ r : ℕ, 30 ≤ r → ∀ D : ℕ, D ∣ 6*(S_oeis_a141399.primorial r)^2 →
    ∀ u : Solution₁ (D : ℤ), IsFundamental u → Odd u.x →
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ u.y → (p : ℤ) ∣ D) →
      u.x^2 < 4*(S_oeis_a141399.primorial r : ℤ)+1

end OMA.R_oeis_a141399_R1
