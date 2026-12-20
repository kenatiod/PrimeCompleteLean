import PrimeComplete.Track2.CubicDescent

/-! The inner pair and the odd norm factor together detect smoothness.
All sets of allowed primes are finite. The outer multiplier may be signed. -/
namespace PrimeComplete.Track2.Cubic
open Finset
variable {D a b : ℤ} {S : Finset ℕ} {k m q : ℕ}

def normFactor (k : ℕ) : ℕ := 4 * (k*(k+1)) - 3

def branch (D : ℤ) (S : Finset ℕ) : Prop :=
  ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m:ℤ)*((m:ℤ)+1) = D*z^2 ∧
    (m*(m+1)).primeFactors ⊆ S

theorem norm_cast (hk : 0 < k) :
    (normFactor k : ℤ) = (2*(k:ℤ)+1)^2-4 := by
  have h : 0 < k*(k+1) := by positivity
  unfold normFactor
  rw [Nat.cast_sub (by omega : 3 ≤ 4*(k*(k+1)))]
  push_cast
  ring

/-- The explicit outer pair has product N times the square of the inner product. -/
theorem outer_identity (hk : 0 < k) :
    let m := (2*k-1)*(k+1)^2
    0 < m ∧ m+1 = (2*k+3)*k^2 ∧
      m*(m+1) = normFactor k * (k*(k+1))^2 := by
  dsimp only
  have ht : 0 < 2*k-1 := by omega
  have hl : 1 ≤ 2*k := by omega
  refine ⟨by positivity, ?_, ?_⟩
  · apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hl]
    ring
  · apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub hl, norm_cast hk]
    ring

theorem inner_eligible (hk : 0 < k) (he : (normFactor k : ℤ) = D*b^2)
    (hs : (k*(k+1)).primeFactors ⊆ S) (hq : q ∈ (k*(k+1)).primeFactors)
    (h3 : 3 < q) : q ∈ eligible D S ∧ ¬ (q:ℤ) ∣ b := by
  rw [norm_cast hk] at he
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hD,hb,hχ⟩ := character (D := D) (b := b) (k := k) (by linarith) hp h3 hd
  exact ⟨mem_filter.mpr ⟨hs hq,h3,hD,hχ⟩,hb⟩

/-- The same fundamental inner pair works for every outer solution. -/
theorem inner_divides {f : Pell.Solution₁ D} (hf : Pell.IsFundamental f)
    (hc : Cube (2*(k:ℤ)+1) b f) (hk : 0 < k)
    {z : ℤ} (hm : 0 < m) (hp : (m:ℤ)*((m:ℤ)+1) = D*z^2) :
    normFactor k * (k*(k+1))^2 ∣ m*(m+1) := by
  have hz : z ≠ 0 := by intro h; rw [h] at hp; nlinarith
  let u : Pell.Solution₁ D := Pell.Solution₁.mk (2*(m:ℤ)+1) (2*|z|)
    (by rw [mul_pow,sq_abs]; nlinarith only [hp])
  have hu : 1 < u.x := by change 1 < 2*(m:ℤ)+1; omega
  have hv : 0 < u.y := by change 0 < 2*|z|; exact mul_pos (by decide) (abs_pos.mpr hz)
  obtain ⟨j,hj⟩ := hf.eq_pow_of_nonneg (show 0 < u.x by omega) hv.le
  have h := RankSet.y_dvd_power f j
  rw [← hj, (coordinates hc).2.2] at h
  change 2*b*(k:ℤ)*((k:ℤ)+1) ∣ 2*|z| at h
  obtain ⟨t,ht⟩ := h
  have hz' : |z| = b*(k:ℤ)*((k:ℤ)+1)*t := by linarith only [ht]
  have hn : (normFactor k : ℤ) = D*b^2 := by rw [norm_cast hk]; linarith only [hc.1]
  have hd : ((normFactor k * (k*(k+1))^2 : ℕ) : ℤ) ∣ ((m*(m+1) : ℕ) : ℤ) := by
    refine ⟨t^2, ?_⟩
    push_cast
    rw [hp, ← sq_abs z, hz', hn]
    ring
  exact_mod_cast hd

theorem smooth_iff_inner (hn : a^2 - D*b^2 = 4) (ha : Odd a)
    (hx : 2 < a) (hy : 0 < b) :
    branch D S ↔ ∃ k : ℕ, 0 < k ∧ (k*(k+1)).primeFactors ⊆ S ∧
      (normFactor k).primeFactors ⊆ S ∧ ∃ e : ℤ, 0 < e ∧ (normFactor k : ℤ) = D*e^2 := by
  constructor
  · rintro ⟨m,z,hm,hp,hs⟩
    have hz : z ≠ 0 := by intro h; rw [h] at hp; nlinarith
    let u : Pell.Solution₁ D := Pell.Solution₁.mk (2*(m:ℤ)+1) (2*|z|)
      (by rw [mul_pow,sq_abs]; nlinarith only [hp])
    have hu : 1 < u.x := by change 1 < 2*(m:ℤ)+1; omega
    obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare
      (Pell.Solution₁.d_pos_of_one_lt_x hu) (Pell.Solution₁.d_nonsquare_of_one_lt_x hu)
    obtain ⟨t,ht,e,he,hc⟩ := fundamental_cube hf hn ha hx hy
    have hd := inner_divides hf hc ht hm hp
    refine ⟨t,ht,?_,?_,e,he,by rw [norm_cast ht]; linarith only [hc.1]⟩
    · intro p h
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp h
      apply hs
      apply hpr.mem_primeFactors _ (by positivity)
      apply dvd_trans _ hd
      rw [pow_two]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdiv _) _
    · intro p h
      obtain ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp h
      exact hs (hpr.mem_primeFactors ((dvd_mul_of_dvd_left hdiv _).trans hd) (by positivity))
  · rintro ⟨t,ht,hs,hn',e,he,heq⟩
    obtain ⟨hm,_,hid⟩ := outer_identity ht
    refine ⟨(2*t-1)*(t+1)^2,e*((t*(t+1):ℕ):ℤ),hm,?_,?_⟩
    · have h := congrArg (fun n : ℕ => (n:ℤ)) hid
      push_cast at h ⊢
      rw [h,heq]
      ring
    · intro p h
      rw [hid] at h
      obtain ⟨hpr,hdiv,hne⟩ := Nat.mem_primeFactors.mp h
      rcases hpr.dvd_or_dvd hdiv with h|h
      · exact hn' (hpr.mem_primeFactors h (fun h0 => hne (by rw [h0,zero_mul])))
      · exact hs (hpr.mem_primeFactors (hpr.dvd_of_dvd_pow h) (by positivity))

end PrimeComplete.Track2.Cubic
