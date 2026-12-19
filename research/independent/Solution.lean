import PrimeComplete.Track2.CubicRank

open PrimeComplete.Track2

namespace PellSupport
open Finset
noncomputable section

abbrev Quad (D : ℤ) (q : ℕ) := QuadraticAlgebra (ZMod q) (D : ZMod q) 0

def residue {D : ℤ} (h : Pell.Solution₁ D) (q : ℕ) : Quad D q :=
  ⟨(h.x : ZMod q), (h.y : ZMod q)⟩

/-- The square removes the sign ambiguity at a zero of the second coordinate.
The theorem `rank_spec` characterizes the rank by its multiples. -/
def rank {D : ℤ} (h : Pell.Solution₁ D) (q : ℕ) : ℕ :=
  orderOf ((residue h q)^2)

def capacity (D : ℤ) (q : ℕ) : ℕ := ((q : ℤ) - jacobiSym D q).toNat / 2

def external (D : ℤ) (Q : Finset ℕ) : Prop :=
  ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ ¬ (q : ℤ) ∣ D

def outside (D : ℤ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun q => q ≠ 2 ∧ ¬ (q : ℤ) ∣ D

def ranks {D : ℤ} (h : Pell.Solution₁ D) (Q : Finset ℕ) : Finset ℕ :=
  insert 1 (Q.image (rank h))

def dropRank (j d : ℕ) := d / d.gcd j

variable {D : ℤ}

/-- At an odd unramified prime the rank is the first positive occurrence. -/
theorem rank_spec (h : Pell.Solution₁ D) (q : ℕ) (hp : q.Prime)
    (h2 : q ≠ 2) (hd : ¬ (q : ℤ) ∣ D) :
    0 < rank h q ∧ rank h q ∣ capacity D q ∧
      ∀ n : ℕ, (q : ℤ) ∣ (h^n).y ↔ rank h q ∣ n := by
  let _ : Fact q.Prime := ⟨hp⟩
  have hv : RankSet.Valid D {q} := by
    intro t ht
    rw [mem_singleton.mp ht]
    exact ⟨hp,h2,hd⟩
  exact ⟨RankSet.rank_pos h hv (mem_singleton_self q),
    pell_rank_dvd_half_order q h2 hd h,pell_y_dvd_iff_rank_dvd q h2 h⟩

/-- The two inclusions have separate hypotheses. -/
theorem rank_inclusions (h : Pell.Solution₁ D) (hx : 1 < h.x) (hy : 0 < h.y)
    (ho : Odd h.x) (n : ℕ) (hn : 0 < n) (Q : Finset ℕ) (hv : external D Q) :
    ((∀ q : ℕ, q.Prime → q ≠ 2 → ¬ (q : ℤ) ∣ D → (q : ℤ) ∣ (h^n).y → q ∈ Q) →
      n.divisors ⊆ ranks h Q) ∧
    ((∀ q ∈ Q, (q : ℤ) ∣ (h^n).y) → ranks h Q ⊆ n.divisors) := by
  exact ⟨fun hs => RankSet.smooth_inclusion (Q := Q) (h := h) hx hy ho hn hs,
    fun hc => RankSet.coverage_inclusion (h := h) (Q := Q) hv hn hc⟩

/-- Exact prime support forces a unique index for this base, even for empty Q. -/
theorem exact_index (h : Pell.Solution₁ D) (hx : 1 < h.x) (hy : 0 < h.y)
    (ho : Odd h.x) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (he : (h^n).x = 2*(m : ℤ)+1) (S : Finset ℕ)
    (hs : (m*(m+1)).primeFactors = S) :
    let Q := outside D S
    ranks h Q = n.divisors ∧ (ranks h Q).max = ↑n ∧ Q.lcm (rank h) = n := by
  have hp : ∀ q ∈ S, Nat.Prime q := by
    intro q hq
    rw [← hs] at hq
    exact (Nat.mem_primeFactors.mp hq).1
  have hh := RankSet.pair_rank_set (h := h) hx hy ho hp hn hm he hs
  have hm' := RankSet.index_max_lcm hn hh
  refine ⟨hh,?_,hm'.2⟩
  change (RankSet.ranks h (RankSet.outside D S)).max = _
  rw [← hm'.1]
  exact (Finset.coe_max' (show (RankSet.ranks h (RankSet.outside D S)).Nonempty from ⟨1,mem_insert_self _ _⟩)).symm

/-- Every divisor of the transformed index has a preimage. -/
theorem divisor_image (n j : ℕ) (hn : 0 < n) :
    n.divisors.image (dropRank j) = (dropRank j n).divisors := by
  exact RankSet.image_divisors hn j

theorem rank_power (h : Pell.Solution₁ D) (q j : ℕ)
    (hp : q.Prime) (h2 : q ≠ 2) (hd : ¬ (q : ℤ) ∣ D) :
    rank (h^j) q = dropRank j (rank h q) := by
  have hv : RankSet.Valid D {q} := by
    intro t ht
    rw [mem_singleton.mp ht]
    exact ⟨hp,h2,hd⟩
  exact RankSet.rank_power h hv (mem_singleton_self q) j

theorem transfer (h : Pell.Solution₁ D) (Q : Finset ℕ) (hv : external D Q)
    (n j : ℕ) (hn : 0 < n) (he : ranks h Q = n.divisors) :
    ranks (h^j) Q = (dropRank j n).divisors := by
  change RankSet.ranks h Q = n.divisors at he
  change RankSet.ranks (h^j) Q = (RankSet.dropRank j n).divisors
  rw [RankSet.ranks_power h (show RankSet.Valid D Q from hv),he,RankSet.image_divisors hn]

/-! ## Missing primes and arbitrary witnesses -/

def missing (h : Pell.Solution₁ D) (Q : Finset ℕ) (s : ℕ) : Finset ℕ :=
  Q.filter fun q => ¬ rank h q ∣ s

def viable (h : Pell.Solution₁ D) (Q : Finset ℕ) : Finset ℕ :=
  (ranks h Q).filter fun s => s.divisors ⊆ ranks h Q

/-- Count primes with multiplicity one per prime, including ties in rank.
The minimum always has a candidate because 1 is viable. -/
def deficitFloor (h : Pell.Solution₁ D) (Q : Finset ℕ) : ℕ :=
  ((viable h Q).image fun s => (missing h Q s).card).min' (by
    refine ⟨_,mem_image_of_mem _ (show 1 ∈ viable h Q from ?_)⟩
    have h1 : 1 ∈ ranks h Q := mem_insert_self _ _
    refine mem_filter.mpr ⟨h1,?_⟩
    intro d hd
    rw [Nat.eq_one_of_dvd_one (Nat.dvd_of_mem_divisors hd)]
    exact h1)

theorem missing_support (h : Pell.Solution₁ D) (S : Finset ℕ)
    (hp : ∀ q ∈ S, Nat.Prime q) (m n : ℕ) (hm : 0 < m)
    (he : (h^n).x = 2*(m : ℤ)+1) :
    missing h (outside D S) n = S \ (m*(m+1)).primeFactors := by
  exact RankSet.missing_eq_sdiff (h := h) (n := n) hp hm he

/-- A zero floor characterizes the divisor-set test alone. -/
theorem zero_floor (h : Pell.Solution₁ D) (Q : Finset ℕ) (hv : external D Q) :
    deficitFloor h Q = 0 ↔ ∃ s : ℕ, 0 < s ∧ ranks h Q = s.divisors := by
  exact RankSet.floor_zero_iff h (show RankSet.Valid D Q from hv)

theorem power_floor (h : Pell.Solution₁ D) (Q : Finset ℕ) (hv : external D Q)
    (j : ℕ) : deficitFloor (h^j) Q ≤ deficitFloor h Q := by
  exact RankSet.power_floor_le h (show RankSet.Valid D Q from hv) j


private theorem pair_unit (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2) :
    ∃ u : Pell.Solution₁ D, u.x = 2*(m : ℤ)+1 ∧ 0 < u.y := by
  have hz : z ≠ 0 := by intro h; rw [h] at he; nlinarith
  refine ⟨Pell.Solution₁.mk (2*(m:ℤ)+1) (2*|z|)
    (by rw [mul_pow,sq_abs]; nlinarith only [he]),rfl,?_⟩
  exact mul_pos (by decide : (0:ℤ) < 2) (abs_pos.mpr hz)

/-- No known relation between the witness and the pair is required beyond D. -/
theorem witness_deficit (g : Pell.Solution₁ D) (hx : 1 < g.x) (hy : 0 < g.y)
    (ho : Odd g.x) (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2)
    (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q) (hs : (m*(m+1)).primeFactors ⊆ S) :
    deficitFloor g (outside D S) ≤ S.card - (m*(m+1)).primeFactors.card := by
  obtain ⟨u,hu,hv⟩ := pair_unit m z hm he
  exact RankSet.arbitrary_witness_floor (g := g) (u := u) hp hx hy ho hm hu hv hs

def primesThrough (P : ℕ) := (range (P+1)).filter Nat.Prime

/-- P is the actual greatest prime factor, so the right side is ι − ω. -/
theorem iota_omega (g : Pell.Solution₁ D) (hx : 1 < g.x) (hy : 0 < g.y)
    (ho : Odd g.x) (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2) (P : ℕ)
    (hP : P ∈ (m*(m+1)).primeFactors) (hb : ∀ q ∈ (m*(m+1)).primeFactors, q ≤ P) :
    deficitFloor g (outside D (primesThrough P)) ≤
      (primesThrough P).card - (m*(m+1)).primeFactors.card := by
  -- Membership pins the intended endpoint. The bound works at any larger cutoff too.
  clear hP
  apply witness_deficit g hx hy ho m z hm he (primesThrough P)
  · exact fun q hq => (mem_filter.mp hq).2
  · intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hb q hq)),
      (Nat.mem_primeFactors.mp hq).1⟩

/-- A single failed witness test excludes exact support at every index. -/
theorem bad_shape (g : Pell.Solution₁ D) (hx : 1 < g.x) (hy : 0 < g.y)
    (ho : Odd g.x) (S : Finset ℕ) (hp : ∀ q ∈ S, Nat.Prime q)
    (bad : ∀ s : ℕ, 0 < s → ranks g (outside D S) ≠ s.divisors) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m : ℤ)*((m : ℤ)+1) = D*z^2 ∧
      (m*(m+1)).primeFactors = S := by
  rintro ⟨m,z,hm,he,hs⟩
  have h := witness_deficit g hx hy ho m z hm he S hp hs.subset
  rw [hs,Nat.sub_self] at h
  have hv : external D (outside D S) := RankSet.outside_valid D hp
  obtain ⟨s,hp',heq⟩ := (zero_floor g _ hv).mp (Nat.eq_zero_of_le_zero h)
  exact bad s hp' heq

/-- The cofactor C need only avoid S. B can overestimate the smooth part. -/
theorem smooth_candidate (g : Pell.Solution₁ D) (hx : 1 < g.x) (hy : 0 < g.y)
    (ho : Odd g.x) (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2)
    (S : Finset ℕ) (h2 : 2 ∈ S) (hs : (m*(m+1)).primeFactors ⊆ S)
    (B C : ℕ) (hf : g.y.natAbs = B*C) (hc : ∀ p ∈ S, ¬ p ∣ C) :
    ∃ v : ℕ, 0 < v ∧ v ∣ B ∧ ∃ x : ℤ, 1 < x ∧ Odd x ∧ x^2 = 1 + D*(v : ℤ)^2 := by
  obtain ⟨u,hu,hv⟩ := pair_unit m z hm he
  exact RankSet.arbitrary_smooth_candidate (g := g) (u := u) h2 hx hy ho hm hu hv hs hf hc

/-! ## Cubic descent -/

/-- Coordinate form of f = ((a + b√D)/2)³ with norm-one root. -/
def Cube (a b : ℤ) (f : Pell.Solution₁ D) : Prop :=
  a^2 - D*b^2 = 4 ∧ 2*f.x = a^3 - 3*a ∧ 2*f.y = b*(a^2-1)

def allowed (D : ℤ) (S : Finset ℕ) : Finset ℕ :=
  insert 2 (insert 3 (S.filter fun q =>
    3 < q ∧ ¬ (q : ℤ) ∣ D ∧ jacobiSym D q = jacobiSym (-3) q))

def Candidate (D : ℤ) (S : Finset ℕ) (k : ℕ) : Prop :=
  0 < k ∧ (k*(k+1)).primeFactors ⊆ allowed D S ∧
    ∃ e : ℤ, 0 < e ∧ (2*(k : ℤ)+1)^2 - D*e^2 = 4

/-- The trace recovered for the fundamental solution may differ from A. -/
theorem fundamental_cube (f : Pell.Solution₁ D) (hf : Pell.IsFundamental f)
    (A B : ℤ) (hn : A^2 - D*B^2 = 4) (ha : Odd A) (hx : 2 < A) (hy : 0 < B) :
    ∃ k : ℕ, 0 < k ∧ ∃ e : ℤ, 0 < e ∧ Cube (2*(k : ℤ)+1) e f := by
  exact Cubic.fundamental_cube hf hn ha hx hy

theorem coordinates (f : Pell.Solution₁ D) (k : ℕ) (e : ℤ)
    (hc : Cube (2*(k : ℤ)+1) e f) :
    f.x - 1 = 2*(2*(k : ℤ)-1)*((k : ℤ)+1)^2 ∧
    f.x + 1 = 2*(2*(k : ℤ)+3)*(k : ℤ)^2 ∧
    f.y = 2*e*(k : ℤ)*((k : ℤ)+1) := by
  exact Cubic.coordinates (f := f) (k := k) (b := e) hc

theorem restricted_support (f : Pell.Solution₁ D) (k : ℕ) (e : ℤ)
    (hc : Cube (2*(k : ℤ)+1) e f) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hx : (f^n).x = 2*(m : ℤ)+1) (S : Finset ℕ) (hs : (m*(m+1)).primeFactors ⊆ S) :
    (k*(k+1)).primeFactors ⊆ allowed D S := by
  -- The supporting divisibility lemma works for index zero as well.
  clear hn
  exact Cubic.restricted_support (f := f) (n := n) (k := k) (b := e) hc hm hx hs

theorem descent (A B : ℤ) (hn : A^2 - D*B^2 = 4) (ha : Odd A)
    (hx : 2 < A) (hy : 0 < B) (m : ℕ) (z : ℤ) (hm : 0 < m)
    (he : (m : ℤ)*((m : ℤ)+1) = D*z^2) (S : Finset ℕ)
    (hs : (m*(m+1)).primeFactors ⊆ S) :
    ∃ k, Candidate D S k ∧ D ≤ (2*(k : ℤ)+1)^2-4 ∧ D < 4*((k : ℤ)+1)^2 := by
  obtain ⟨k,hk⟩ := Cubic.descent hn ha hx hy hm he hs
  exact ⟨k,hk,Cubic.candidate_bound hk⟩

theorem exclude (A B : ℤ) (hn : A^2 - D*B^2 = 4) (ha : Odd A)
    (hx : 2 < A) (hy : 0 < B) (S : Finset ℕ) (bad : ∀ k, ¬ Candidate D S k) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m : ℤ)*((m : ℤ)+1) = D*z^2 ∧
      (m*(m+1)).primeFactors ⊆ S := by
  exact Cubic.exclude (S := S) hn ha hx hy bad

theorem exclude_of_size (A B : ℤ) (hn : A^2 - D*B^2 = 4) (ha : Odd A)
    (hx : 2 < A) (hy : 0 < B) (S : Finset ℕ) (K : ℕ)
    (hK : ∀ t : ℕ, 0 < t → (t*(t+1)).primeFactors ⊆ allowed D S → t ≤ K)
    (hD : (2*(K : ℤ)+1)^2-4 < D) :
    ¬ ∃ (m : ℕ) (z : ℤ), 0 < m ∧ (m : ℤ)*((m : ℤ)+1) = D*z^2 ∧
      (m*(m+1)).primeFactors ⊆ S := by
  exact Cubic.exclude_of_size (S := S) (K := K) hn ha hx hy hK hD

theorem rank_dvd_third (f : Pell.Solution₁ D) (a b : ℤ) (hc : Cube a b f)
    (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hd : ¬ (q : ℤ) ∣ D)
    (ht : 3 ∣ capacity D q) : rank f q ∣ capacity D q / 3 := by
  let _ : Fact q.Prime := ⟨hp⟩
  exact Cubic.rank_dvd_third (f := f) (a := a) (b := b) h2 hd hc ht

private theorem pinned_root {a b : ℤ} {f : Pell.Solution₁ D} {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (hc : Cubic.Cube a b f) :
    ∃ e : ModQuad D q, e * star e = 1 ∧ e^3 = reducePell D q f ∧
      2*e.re = (a:ZMod q) ∧ 2*e.im = (b:ZMod q) := by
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
  refine ⟨⟨r,s⟩,?_,?_,hr,hs⟩
  · apply QuadraticAlgebra.ext
    · simp [QuadraticAlgebra.re_one]; linear_combination hnorm
    · simp [QuadraticAlgebra.im_one]; ring
  · rw [pow_succ,pow_two]
    apply QuadraticAlgebra.ext
    · simp [reducePell]
      apply mul_left_cancel₀ h2
      linear_combination -hx - 6*r*hnorm
    · simp [reducePell]
      apply mul_left_cancel₀ h2
      linear_combination -hy - 2*s*hnorm

/-- The square of this specific reduced root has order three.
The root itself can have order six. -/
theorem inner_rank (f : Pell.Solution₁ D) (k : ℕ) (b : ℤ)
    (hc : Cube (2*(k : ℤ)+1) b f) (q : ℕ) (hp : q.Prime)
    (hq : 3 < q) (hd : q ∣ k*(k+1)) :
    ¬ (q : ℤ) ∣ D ∧ ¬ (q : ℤ) ∣ b ∧ jacobiSym D q = jacobiSym (-3) q ∧
    3 ∣ capacity D q ∧ rank f q = 1 ∧
    ∃ w : Quad D q, 2*w.re = ((2*(k : ℤ)+1 : ℤ) : ZMod q) ∧
      2*w.im = (b : ZMod q) ∧ w^3 = residue f q ∧ orderOf (w^2) = 3 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have h2 : q ≠ 2 := by omega
  obtain ⟨hD,hb,hsym⟩ := Cubic.character hc.1 hp hq hd
  obtain ⟨e,he,hu,hre,hi⟩ := pinned_root (f := f) (a := 2*(k:ℤ)+1) (b := b) h2 hc
  have hv : (q:ℤ) ∣ f.y := by
    rw [(Cubic.coordinates (f := f) (k := k) (b := b) hc).2.2,mul_assoc (2*b)]
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
  have hr : pellRank f q ∣ 1 := (pell_y_dvd_iff_rank_dvd q h2 f 1).mp (by simpa using hv)
  have ht : orderOf (e^2) ∣ 3 := by
    rw [pellRank,orderOf_dvd_iff_pow_eq_one,pow_one,← hu] at hr
    rw [orderOf_dvd_iff_pow_eq_one,← pow_mul,mul_comm 2 3,pow_mul,hr]
  have hne : orderOf (e^2) ≠ 1 := by
    intro hone
    have hh := pow_orderOf_eq_one (e^2)
    rw [hone,pow_one] at hh
    rw [pow_succ,hh,one_mul] at hu
    rw [hu] at hi
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
    apply hb
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [← hi]
    change 2*(f.y:ZMod q) = 0
    rw [hz,mul_zero]
  have h3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp ht |>.resolve_left hne
  have hper := orderOf_dvd_of_pow_eq_one (Cubic.local_period h2 hD he)
  rw [h3] at hper
  exact ⟨hD,hb,hsym,hper,Nat.eq_one_of_dvd_one hr,e,hre,hi,hu,h3⟩

end
end PellSupport
