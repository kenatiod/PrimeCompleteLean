import PrimeComplete.Track2.CubicRoot

/-! The inner pair of a cubic branch has a restricted prime support.
All bounds here concern finite sets of primes and use exact arithmetic. -/
namespace PrimeComplete.Track2.Cubic
open Finset
variable {D b : ℤ} {f : Pell.Solution₁ D} {k m q n : ℕ} {S : Finset ℕ}

/-- The inner product divides the second coordinate of the integral cube. -/
theorem coordinates (hc : Cube (2*(k:ℤ)+1) b f) :
    f.x - 1 = 2*(2*(k:ℤ)-1)*((k:ℤ)+1)^2 ∧
    f.x + 1 = 2*(2*(k:ℤ)+3)*(k:ℤ)^2 ∧
    f.y = 2*b*(k:ℤ)*((k:ℤ)+1) := by
  obtain ⟨_,hx,hy⟩ := hc
  exact ⟨by nlinarith only [hx],by nlinarith only [hx],by nlinarith only [hy]⟩

theorem character (hn : (2*(k:ℤ)+1)^2 - D*b^2 = 4)
    (hp : q.Prime) (hq : 3 < q) (hd : q ∣ k*(k+1)) :
    ¬ (q:ℤ) ∣ D ∧ ¬ (q:ℤ) ∣ b ∧ jacobiSym D q = jacobiSym (-3) q := by
  let _ : Fact q.Prime := ⟨hp⟩
  have he : (q:ℤ) ∣ D*b^2+3 := by
    rw [show D*b^2+3 = 4*((k*(k+1):ℕ):ℤ) by push_cast; nlinarith only [hn]]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
  push_cast at hz
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have hd' : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h)
    exact (not_le_of_gt hq) (Nat.le_of_dvd (by decide) hd')
  have hD : (D : ZMod q) ≠ 0 := by intro h; simp [h,h3] at hz
  have hb : (b : ZMod q) ≠ 0 := by intro h; simp [h,h3] at hz
  refine ⟨fun h => hD ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h),
    fun h => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h),?_⟩
  have hne : (((-3:ℤ)*D:ℤ) : ZMod q) ≠ 0 := by
    push_cast
    exact mul_ne_zero (neg_ne_zero.mpr h3) hD
  have hsym : legendreSym q ((-3)*D) = 1 := by
    apply legendreSym.eq_one_of_sq_sub_mul_sq_eq_zero' hne
      (x := (D:ZMod q)*b) (y := 1) (by simp [hD,hb])
    push_cast
    linear_combination (D:ZMod q)*hz
  rw [jacobiSym.legendreSym.to_jacobiSym,jacobiSym.mul_left] at hsym
  rcases jacobiSym.trichotomy D q with h|h|h <;> rw [h] at hsym ⊢ <;> omega

def eligible (D : ℤ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => 3 < q ∧ ¬ (q:ℤ) ∣ D ∧ jacobiSym D q = jacobiSym (-3) q

def allowed (D : ℤ) (S : Finset ℕ) : Finset ℕ := insert 2 (insert 3 (eligible D S))

theorem restricted_support (hc : Cube (2*(k:ℤ)+1) b f)
    (hm : 0 < m) (hx : (f^n).x = 2*(m:ℤ)+1)
    (hs : (m*(m+1)).primeFactors ⊆ S) :
    (k*(k+1)).primeFactors ⊆ allowed D S := by
  intro q hq
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  by_cases h2 : q = 2
  · simp [allowed,h2]
  by_cases h3 : q = 3
  · simp [allowed,h3]
  have ht : 3 < q := by have := hp.two_le; omega
  have hv : (q:ℤ) ∣ f.y := by
    rw [(coordinates hc).2.2,mul_assoc (2*b)]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  have hh := hv.trans (RankSet.y_dvd_power f n)
  have hqS := hs (hp.mem_primeFactors ((RankSet.pair_mod hx hp h2).2 (Or.inr hh))
    (by positivity))
  obtain ⟨hD,_,he⟩ := character hc.1 hp ht hd
  exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hqS,ht,hD,he⟩))

/-- Finite candidate test. The norm equation retains the exact square condition. -/
def Candidate (D : ℤ) (S : Finset ℕ) (k : ℕ) : Prop :=
  0 < k ∧ (k*(k+1)).primeFactors ⊆ allowed D S ∧
    ∃ e : ℤ, 0 < e ∧ (2*(k:ℤ)+1)^2-D*e^2 = 4

theorem candidate_bound (hc : Candidate D S k) :
    D ≤ (2*(k:ℤ)+1)^2-4 ∧ D < 4*((k:ℤ)+1)^2 := by
  obtain ⟨hk,_,e,he,hn⟩ := hc
  have hd : 0 < D := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg e)]
  have ht : D ≤ (2*(k:ℤ)+1)^2-4 := by
    nlinarith only [hn,mul_nonneg hd.le (show 0 ≤ e^2-1 by nlinarith)]
  exact ⟨ht,by nlinarith⟩

/-- Direct entry point for m(m+1) = D z². The odd norm-four witness
is arbitrary. Neither the Pell index nor the fundamental unit is input. -/
theorem descent {a z : ℤ} (hn : a^2 - D*b^2 = 4) (ha : Odd a)
    (hx : 2 < a) (hy : 0 < b) (hm : 0 < m)
    (hp : (m:ℤ)*((m:ℤ)+1) = D*z^2)
    (hs : (m*(m+1)).primeFactors ⊆ S) :
    ∃ k, Candidate D S k := by
  have hz : z ≠ 0 := by intro h; rw [h] at hp; nlinarith
  let u : Pell.Solution₁ D := Pell.Solution₁.mk (2*(m:ℤ)+1) (2*|z|)
    (by rw [mul_pow,sq_abs]; nlinarith only [hp])
  have hu : 1 < u.x := by change 1 < 2*(m:ℤ)+1; omega
  have hv : 0 < u.y := by change 0 < 2*|z|; exact mul_pos (by decide) (abs_pos.mpr hz)
  obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hu) (Pell.Solution₁.d_nonsquare_of_one_lt_x hu)
  obtain ⟨k,hk,e,he,hc⟩ := fundamental_cube hf hn ha hx hy
  obtain ⟨j,hj⟩ := hf.eq_pow_of_nonneg (show 0 < u.x by omega) hv.le
  have heq : (f^j).x = 2*(m:ℤ)+1 := by rw [← hj]; rfl
  exact ⟨k,hk,restricted_support hc hm heq hs,e,he,hc.1⟩

theorem exclude {a : ℤ} (hn : a^2 - D*b^2 = 4) (ha : Odd a)
    (hx : 2 < a) (hy : 0 < b) (bad : ∀ k, ¬ Candidate D S k) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m:ℤ)*((m:ℤ)+1) = D*z^2 ∧
      (m*(m+1)).primeFactors ⊆ S := by
  rintro ⟨m,z,hm,hp,hs⟩
  obtain ⟨k,hk⟩ := descent hn ha hx hy hm hp hs
  exact bad k hk

/-- A bound on the largest allowed inner pair suffices even without
enumerating the exact square condition. -/
theorem exclude_of_size {a : ℤ} {K : ℕ} (hn : a^2 - D*b^2 = 4) (ha : Odd a)
    (hx : 2 < a) (hy : 0 < b)
    (hK : ∀ t : ℕ, 0 < t → (t*(t+1)).primeFactors ⊆ allowed D S → t ≤ K)
    (hD : (2*(K:ℤ)+1)^2-4 < D) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m:ℤ)*((m:ℤ)+1) = D*z^2 ∧
      (m*(m+1)).primeFactors ⊆ S := by
  apply exclude hn ha hx hy
  intro t ht
  have hb := (candidate_bound ht).1
  have hle : (t:ℤ) ≤ K := by exact_mod_cast hK t ht.1 ht.2.1
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ (K:ℤ)+t+1 by positivity)]

end PrimeComplete.Track2.Cubic
