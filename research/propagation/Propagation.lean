import PrimeComplete.Track2.CubicDescent

/-! Fixed-parameter propagation of exclusions across prime cutoffs. -/
namespace PrimeComplete.Track2.Propagation
open Finset RankSet

variable {D : ℤ} {h : Pell.Solution₁ D} {S T : Finset ℕ}

noncomputable def demand (h : Pell.Solution₁ D) (S : Finset ℕ) :=
  (outside D S).lcm (pellRank h)

theorem demand_dvd (h : Pell.Solution₁ D) (hs : S ⊆ T) :
    demand h S ∣ demand h T := by
  apply Finset.lcm_dvd
  intro q hq
  obtain ⟨hm,hv⟩ := mem_filter.mp hq
  exact Finset.dvd_lcm (mem_filter.mpr ⟨hs hm,hv⟩)

/-- An arbitrary witness excludes an interval of larger targets. -/
theorem interval {u : Pell.Solution₁ D} {m P : ℕ}
    (hg : 1 < h.x) (hgy : 0 < h.y) (hgo : Odd h.x)
    (ht : S ⊆ T) (hp : ∀ q ∈ T, Nat.Prime q) (hb : ∀ q ∈ T, q ≤ P)
    (hP : 1 ≤ P) (hm : 0 < m) (hx : u.x = 2*(m:ℤ)+1) (hy : 0 < u.y)
    (he : (m*(m+1)).primeFactors = T) : 2 * demand h S ≤ P+1 := by
  obtain ⟨s,hs,hr⟩ := arbitrary_witness_shape hp hg hgy hgo hm hx hy he
  have hl : demand h T = s := (index_max_lcm hs hr).2
  have hle := Nat.le_of_dvd hs ((demand_dvd h ht).trans (dvd_of_eq hl))
  have hm' : s ∈ ranks h (outside D T) := hr.symm ▸ Nat.mem_divisors.mpr ⟨dvd_refl _,hs.ne'⟩
  rcases mem_insert.mp hm' with h1|hi
  · omega
  obtain ⟨q,hq,heq⟩ := mem_image.mp hi
  obtain ⟨htq,h2,hd⟩ := mem_filter.mp hq
  let _ : Fact q.Prime := ⟨hp q htq⟩
  have hc := pell_rank_dvd_half_order q h2 hd h
  rw [heq] at hc
  have hnz : jacobiSym D q ≠ 0 := by
    rw [← jacobiSym.legendreSym.to_jacobiSym, ne_eq, legendreSym.eq_zero_iff,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have hq2 := (hp q htq).two_le
  have hmax := hb q htq
  have hh : 0 < normOneOrder D q / 2 ∧ normOneOrder D q ≤ P+1 := by
    unfold normOneOrder
    rcases (jacobiSym.trichotomy D q).resolve_left hnz with e|e <;> rw [e] <;> omega
  have := Nat.le_of_dvd hh.1 hc
  omega

/-- A new external prime whose rank increases the LCM forces an exact
pair at the old support. The index in the conclusion is the old LCM. -/
theorem predecessor {p n m : ℕ} (hh : 1 < h.x) (hy : 0 < h.y) (ho : Odd h.x)
    (hp : ∀ q ∈ S, Nat.Prime q) (h2 : 2 ∈ S)
    (hpp : p.Prime) (hp2 : p ≠ 2) (hd : ¬ (p:ℤ) ∣ D)
    (jump : ¬ pellRank h p ∣ demand h S)
    (hn : 0 < n) (hm : 0 < m) (hx : (h^n).x = 2*(m:ℤ)+1)
    (he : (m*(m+1)).primeFactors = insert p S) :
    ∃ t : ℕ, 0 < t ∧ (h ^ demand h S).x = 2*(t:ℤ)+1 ∧
      (t*(t+1)).primeFactors = S := by
  have hpr : ∀ q ∈ insert p S, Nat.Prime q := by
    intro q hq
    rcases mem_insert.mp hq with rfl|hqs
    · exact hpp
    exact hp q hqs
  have hr := pair_rank_set (h := h) hh hy ho hpr hn hm hx he
  have hl : demand h (insert p S) = n := (index_max_lcm hn hr).2
  have hdn : demand h S ∣ n :=
    (demand_dvd h (subset_insert p S)).trans (dvd_of_eq hl)
  have hpos := Nat.pos_of_dvd_of_pos hdn hn
  have hgt := (positive_pell_power h hh hy _ hpos).1
  obtain ⟨a,ha⟩ := IndexBounds.pell_x_pow_odd h ho (demand h S)
  have ht : 0 < a.toNat := by omega
  have hx' : (h ^ demand h S).x = 2*(a.toNat:ℤ)+1 := by omega
  refine ⟨a.toNat,ht,hx',?_⟩
  apply Finset.Subset.antisymm
  · intro q hq
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    by_cases hq2 : q = 2
    · rwa [hq2]
    have hdiv := (pair_mod hx' hqp hq2).mp hqd
    have hnew := (pair_mod hx hqp hq2).mpr
      (hdiv.imp_right fun hq' => hq'.trans (IndexBounds.pell_y_dvd_of_dvd h hdn))
    have hmem : q ∈ insert p S := he ▸ hqp.mem_primeFactors hnew (by positivity)
    rcases mem_insert.mp hmem with eq|old
    · subst q
      let _ : Fact p.Prime := ⟨hpp⟩
      exact False.elim (jump ((pell_y_dvd_iff_rank_dvd p hp2 h _).mp
        (hdiv.resolve_left hd)))
    exact old
  · intro q hq
    by_contra hbad
    have hm' : q ∈ missing h (outside D S) (demand h S) := by
      rw [missing_eq_sdiff hp ht hx']
      exact mem_sdiff.mpr ⟨hq,hbad⟩
    obtain ⟨hq',hnot⟩ := mem_filter.mp hm'
    exact hnot (Finset.dvd_lcm hq')

/-- The descended inner pair comes from the fundamental integral unit. -/
theorem fundamental_inner {A B z : ℤ} {m : ℕ}
    (hn : A^2-D*B^2 = 4) (ha : Odd A) (hx : 2 < A) (hy : 0 < B)
    (hm : 0 < m) (he : (m:ℤ)*((m:ℤ)+1) = D*z^2)
    (hs : (m*(m+1)).primeFactors ⊆ S) :
    ∃ f : Pell.Solution₁ D, Pell.IsFundamental f ∧
      ∃ k : ℕ, 0 < k ∧ ∃ e : ℤ, 0 < e ∧ Cubic.Cube (2*(k:ℤ)+1) e f ∧
        (k*(k+1)).primeFactors ⊆ Cubic.allowed D S := by
  obtain ⟨w,_,hw,_⟩ := Cubic.make_cube hn ha hx hy
  obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hw) (Pell.Solution₁.d_nonsquare_of_one_lt_x hw)
  obtain ⟨k,hk,e,hp,hc⟩ := Cubic.fundamental_cube hf hn ha hx hy
  let u : Pell.Solution₁ D := Pell.Solution₁.mk (2*(m:ℤ)+1) (2*|z|)
    (by rw [mul_pow,sq_abs]; nlinarith only [he])
  obtain ⟨j,hj⟩ := hf.eq_pow_of_nonneg (show 0 < u.x by change 0 < 2*(m:ℤ)+1; omega)
    (show 0 ≤ u.y by change 0 ≤ 2*|z|; positivity)
  have heq : (f^j).x = 2*(m:ℤ)+1 := by rw [← hj]; rfl
  exact ⟨f,hf,k,hk,e,hp,hc,Cubic.restricted_support hc hm heq hs⟩

end PrimeComplete.Track2.Propagation
