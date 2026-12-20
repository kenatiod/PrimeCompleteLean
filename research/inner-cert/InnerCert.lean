import PrimeComplete.Track2.Witness

/-! Finite inner census. The factor list may be in any order.
The square-root hint and the list of possible ordinates are untrusted. -/
namespace PrimeComplete.Track2.InnerCert
open RankSet Finset

def walk (test : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | [], z, _ => test z
  | p :: ps, z, blocked =>
    walk test ps z p && (p == blocked || walk test ps (z*p) blocked)

theorem walk_sound {test : ℕ → Bool} {ps : List ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) {v z b : ℕ} (hv : v ∣ ps.prod)
    (hb : ¬ b ∣ v) (hw : walk test ps z b = true) : test (z*v) = true := by
  induction ps generalizing v z b with
  | nil =>
    rw [Nat.eq_one_of_dvd_one hv,mul_one]
    exact hw
  | cons p ps ih =>
    have h := hp p (by simp)
    have ht : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    rw [List.prod_cons] at hv
    rw [walk,Bool.and_eq_true_iff] at hw
    by_cases hd : p ∣ v
    · have ne : p ≠ b := fun he => hb (he ▸ hd)
      obtain ⟨w,rfl⟩ := hd
      rw [← mul_assoc]
      apply ih ht (Nat.dvd_of_mul_dvd_mul_left h.pos hv)
        (fun he => hb (dvd_mul_of_dvd_right he p))
      simpa [ne] using hw.2
    · exact ih ht ((h.coprime_iff_not_dvd.mpr hd).symm.dvd_mul_left.mp hv) hd hw.1

structure Row where
  d : ℕ
  x : ℕ
  y : ℕ
  cap : ℕ
  factors : List ℕ
  hint : ℕ
  keep : List ℕ

def trial (r : Row) (z : ℕ) : Bool :=
  let t := r.hint*z/r.cap
  let N := r.d*z*z+1
  decide ((t*t < N ∧ N < (t+1)*(t+1)) ∨ N%2 = 0) || r.keep.contains z

def check (r : Row) : Bool :=
  let c := r.y/r.cap
  decide (1 < r.x ∧ 0 < r.y ∧ r.x % 2 = 1 ∧ r.x*r.x = r.d*r.y*r.y+1 ∧
    r.y = r.cap*c ∧ Nat.gcd c (Nat.factorial 191) = 1 ∧ r.cap = r.factors.prod) &&
  (r.factors.all fun p => decide p.Prime) && walk (trial r) r.factors 1 0

theorem kept (r : Row) (hr : check r = true) {v x : ℕ}
    (hv : v ∣ r.cap) (hpos : 0 < v) (ho : Odd x) (he : x*x = r.d*v*v+1) : v ∈ r.keep := by
  unfold check at hr
  simp only [Bool.and_eq_true_iff] at hr
  obtain ⟨⟨hc,hp⟩,hw⟩ := hr
  have hh := of_decide_eq_true hc
  rw [hh.2.2.2.2.2.2] at hv
  have ht := walk_sound (fun p h => of_decide_eq_true (List.all_eq_true.mp hp p h))
    hv (by simp [hpos.ne'] : ¬ 0 ∣ v) hw
  rw [one_mul] at ht
  simp only [trial,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem] at ht
  rcases ht with (h|heven)|h
  · let t := r.hint*v/r.cap
    change t*t < r.d*v*v+1 ∧ r.d*v*v+1 < (t+1)*(t+1) at h
    rw [← he] at h
    by_cases hle : x ≤ t
    · exact False.elim (h.1.not_ge (Nat.mul_le_mul hle hle))
    · have : t+1 ≤ x := by omega
      exact False.elim (h.2.not_ge (Nat.mul_le_mul this this))
  · rw [← he] at heven
    obtain ⟨a,ha⟩ := ho
    have : x*x = 2*(2*a*a+2*a)+1 := by rw [ha]; ring
    omega
  · exact h

theorem sound (r : Row) (hr : check r = true) {S : Finset ℕ} (h2 : 2 ∈ S)
    (hp : ∀ p ∈ S, Nat.Prime p) (hP : ∀ p ∈ S, p ≤ 191)
    {m : ℕ} {u : Pell.Solution₁ (r.d:ℤ)} (hm : 0 < m)
    (hx : u.x = 2*(m:ℤ)+1) (hy : 0 < u.y) (hs : (m*(m+1)).primeFactors ⊆ S) :
    ∃ (f : Pell.Solution₁ (r.d:ℤ)) (n : ℕ), 1 < f.x ∧ 0 < f.y ∧ Odd f.x ∧
      f.y.natAbs ∈ r.keep ∧ 0 < n ∧ n ≤ 96 ∧ u = f^n ∧
      n ∈ viable f (outside (r.d:ℤ) S) ∧
      missing f (outside (r.d:ℤ) S) n = S \ (m*(m+1)).primeFactors := by
  have hc := hr
  unfold check at hc
  obtain ⟨ha,hb,ho,he,hyc,hg,_⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have eq : (r.x:ℤ)^2 - (r.d:ℤ)*(r.y:ℤ)^2 = 1 := by
    have H := congrArg (fun t : ℕ => (t:ℤ)) he
    push_cast at H
    nlinarith only [H]
  let g := Pell.Solution₁.mk (r.x:ℤ) (r.y:ℤ) eq
  have ga : 1 < g.x := by change 1 < (r.x:ℤ); omega
  have gb : 0 < g.y := by change 0 < (r.y:ℤ); omega
  have go : Odd g.x := ⟨(r.x:ℤ)/2,by change (r.x:ℤ) = _; omega⟩
  obtain ⟨f,n,k,fa,fb,fo,hn,_,hu,hw⟩ := common_base ga gb go hm hx hy
  rw [hu] at hx
  have hy' : (f^k).y.natAbs = r.cap*(r.y/r.cap) := by
    rw [← hw]
    exact hyc
  have hcop : ∀ p ∈ S, ¬ p ∣ r.y/r.cap := by
    intro p h hd
    exact (Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hp p h,hd,Nat.dvd_factorial (hp p h).pos (hP p h)⟩) hg
  have hd := base_y_dvd_cap h2 hm hx hs k hy' hcop
  have ht : f.x.natAbs*f.x.natAbs = r.d*f.y.natAbs*f.y.natAbs+1 := by
    have H : (f.x.natAbs:ℤ)*f.x.natAbs = (r.d:ℤ)*f.y.natAbs*f.y.natAbs+1 := by
      rw [Int.natAbs_of_nonneg (by omega : 0 ≤ f.x),Int.natAbs_of_nonneg fb.le]
      nlinarith only [f.prop]
    exact_mod_cast H
  have sm := pair_smooth hm hx hs
  have hdiv := smooth_inclusion fa fb fo hn sm
  have hn' : n ≤ 96 := by
    by_cases h : 1 < n
    · exact lehmer_index_bound f fa fb fo n h 191 _ sm
        (fun p hp' => hP p (mem_filter.mp hp').1)
    · omega
  have ho' : Odd f.x.natAbs := by
    obtain ⟨i,hi⟩ := fo
    exact ⟨i.toNat,by omega⟩
  exact ⟨f,n,fa,fb,fo,kept r hr hd (by omega) ho' ht,hn,hn',hu,
    mem_filter.mpr ⟨hdiv (Nat.mem_divisors.mpr ⟨dvd_refl _,hn.ne'⟩),hdiv⟩,
    missing_eq_sdiff hp hm hx⟩

#print axioms walk_sound
#print axioms kept
#print axioms sound
end PrimeComplete.Track2.InnerCert
