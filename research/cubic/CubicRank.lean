import PrimeComplete.Track2.CubicDescent

/-! Local interpretation of the restricted support. -/
namespace PrimeComplete.Track2.Cubic
variable {D a b : ℤ} {f : Pell.Solution₁ D} {q k : ℕ} [Fact q.Prime]

/-- Reduction of the half-integral root, including its norm and cube. -/
theorem local_root (hq : q ≠ 2) (hc : Cube a b f) :
    ∃ e : ModQuad D q, e * star e = 1 ∧ e^3 = reducePell D q f ∧
      2*e.im = (b:ZMod q) := by
  let _ : Fact (2 < q) := ⟨lt_of_le_of_ne (Fact.out : q.Prime).two_le (Ne.symm hq)⟩
  have h2 : (2:ZMod q) ≠ 0 := by
    intro h0
    apply CharP.neg_one_ne_one (ZMod q) q
    linear_combination -h0
  let r := (a:ZMod q)/2
  let s := (b:ZMod q)/2
  have hr : 2*r = (a:ZMod q) := by dsimp [r]; field_simp
  have hs : 2*s = (b:ZMod q) := by dsimp [s]; field_simp
  have hn := congrArg (fun z : ℤ => (z:ZMod q)) hc.1
  have hx := congrArg (fun z : ℤ => (z:ZMod q)) hc.2.1
  have hy := congrArg (fun z : ℤ => (z:ZMod q)) hc.2.2
  push_cast at hn hx hy
  rw [← hr,← hs] at hn
  rw [← hr] at hx
  rw [← hr,← hs] at hy
  have hnorm : r^2 - (D:ZMod q)*s^2 = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h2)
    linear_combination hn
  refine ⟨⟨r,s⟩,?_,?_,hs⟩
  · apply QuadraticAlgebra.ext
    · simp [QuadraticAlgebra.re_one] <;> linear_combination hnorm
    · simp [QuadraticAlgebra.im_one] <;> ring
  · rw [pow_succ,pow_two]
    apply QuadraticAlgebra.ext
    · simp [reducePell]
      apply mul_left_cancel₀ h2
      linear_combination -hx - 6*r*hnorm
    · simp [reducePell]
      apply mul_left_cancel₀ h2
      linear_combination -hy - 2*s*hnorm

theorem local_period (hq : q ≠ 2) (hd : ¬ (q:ℤ) ∣ D)
    {e : ModQuad D q} (he : e * star e = 1) :
    (e^2)^(normOneOrder D q / 2) = 1 := by
  have hD : jacobiSym D q ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym,ne_eq,legendreSym.eq_zero_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have ho := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hq
  have hp := (Fact.out : q.Prime).pos
  rw [← pow_mul]
  rcases (jacobiSym.trichotomy D q).resolve_left hD with h|h
  · have hL : legendreSym q D = 1 := by rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hF : e^q = e := by rw [modQuad_frobenius D q hq e,hL]; simp
    have hm : e^(q-1)*(e*star e) = e^q*star e := by
      rw [← mul_assoc,← pow_succ,show q-1+1=q by omega]
    rw [he,hF,he,mul_one] at hm
    rwa [show 2*(normOneOrder D q/2) = q-1 by unfold normOneOrder; rw [h]; omega]
  · have hL : legendreSym q D = -1 := by rwa [jacobiSym.legendreSym.to_jacobiSym]
    have hF : e^q = star e := by
      rw [modQuad_frobenius D q hq e,hL]
      apply QuadraticAlgebra.ext <;> simp
    rw [show 2*(normOneOrder D q/2) = q+1 by unfold normOneOrder; rw [h]; omega,
      pow_succ,hF,mul_comm,he]

/-- The cubic analogue of the capacity restriction. -/
theorem rank_dvd_third (hq : q ≠ 2) (hd : ¬ (q:ℤ) ∣ D)
    (hc : Cube a b f) (ht : 3 ∣ normOneOrder D q / 2) :
    pellRank f q ∣ (normOneOrder D q / 2) / 3 := by
  obtain ⟨e,he,hu,_⟩ := local_root hq hc
  rw [pellRank,orderOf_dvd_iff_pow_eq_one,← hu,← pow_mul e 3 2,
    mul_comm 3 2,pow_mul,← pow_mul,Nat.mul_div_cancel' ht]
  exact local_period hq hd he

/-- A prime above three in the inner product has exact rank three
for the half-integral root and rank one for its integral cube. -/
theorem inner_rank (hq : 3 < q) (hc : Cube (2*(k:ℤ)+1) b f)
    (hd : q ∣ k*(k+1)) :
    3 ∣ normOneOrder D q / 2 ∧ pellRank f q = 1 ∧
      ∃ e : ModQuad D q, e^3 = reducePell D q f ∧ orderOf (e^2) = 3 := by
  have h2 : q ≠ 2 := by omega
  obtain ⟨hD,hb,_⟩ := character hc.1 Fact.out hq hd
  obtain ⟨e,he,hu,hi⟩ := local_root h2 hc
  have hv : (q:ℤ) ∣ f.y := by
    rw [(coordinates hc).2.2,mul_assoc (2*b)]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  have hr : pellRank f q ∣ 1 := (pell_y_dvd_iff_rank_dvd q h2 f 1).mp (by simpa using hv)
  have ht : orderOf (e^2) ∣ 3 := by
    rw [pellRank,orderOf_dvd_iff_pow_eq_one,pow_one,← hu] at hr
    rw [orderOf_dvd_iff_pow_eq_one,← pow_mul,mul_comm 2 3,pow_mul,hr]
  have hne : orderOf (e^2) ≠ 1 := by
    intro hone
    have hh : e^2 = 1 := by simpa [hone] using pow_orderOf_eq_one (e^2)
    rw [pow_succ,hh,one_mul] at hu
    rw [hu] at hi
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
    apply hb
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [← hi]
    change 2*(f.y:ZMod q) = 0
    rw [hz,mul_zero]
  have h3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ht |>.resolve_left hne
  have hp := orderOf_dvd_of_pow_eq_one (local_period h2 hD he)
  rw [h3] at hp
  exact ⟨hp,Nat.eq_one_of_dvd_one hr,e,hu,h3⟩

end PrimeComplete.Track2.Cubic
