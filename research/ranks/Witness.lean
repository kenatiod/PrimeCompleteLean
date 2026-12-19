import PrimeComplete.Track2.SmoothCandidate
import PrimeComplete.Track2.OddIndexCharacters

/-! Witness-only statements. Neither an index nor a generator has to be
known to the caller. Both positive odd-x solutions use a common base. -/
namespace PrimeComplete.Track2.RankSet

variable {D : ℤ} {u g f : Pell.Solution₁ D} {S : Finset ℕ} {m : ℕ}

/-- When needed, squaring converts an even-x witness to an odd-x witness. -/
theorem odd_square (g : Pell.Solution₁ D) : Odd (g^2).x := by
  refine ⟨g.x^2 - 1,?_⟩
  rw [pow_two g,Pell.Solution₁.x_mul]
  nlinarith only [g.prop]

def base (f : Pell.Solution₁ D) : Pell.Solution₁ D :=
  if f.x % 2 = 1 then f else f^2

theorem base_properties (hf : Pell.IsFundamental f) :
    1 < (base f).x ∧ 0 < (base f).y ∧ Odd (base f).x := by
  unfold base
  split
  · rename_i h
    exact ⟨hf.1,hf.2.1,f.x / 2,by omega⟩
  · have hh := positive_pell_power f hf.1 hf.2.1 2 (by decide)
    exact ⟨hh.1,hh.2,odd_square f⟩

theorem base_generates (hf : Pell.IsFundamental f)
    (hu : 1 < u.x) (hy : 0 < u.y) (ho : Odd u.x) :
    ∃ n : ℕ, 0 < n ∧ u = base f ^ n := by
  obtain ⟨n,he⟩ := hf.eq_pow_of_nonneg (show 0 < u.x by omega) hy.le
  have hn : 0 < n := by
    by_contra! hz
    rw [he,show n = 0 by omega,pow_zero,Pell.Solution₁.x_one] at hu
    omega
  unfold base
  split
  · exact ⟨n,hn,he⟩
  · rename_i h
    have ht : n = 2*(n/2) := by
      by_contra hbad
      have hodd : Odd n := ⟨n/2,by omega⟩
      rw [he] at ho
      obtain ⟨i,hi⟩ := odd_x_of_odd_pell_index f hodd ho
      omega
    refine ⟨n/2,by omega,?_⟩
    rw [← pow_mul,← ht]
    exact he

theorem common_base (hg : 1 < g.x) (hgy : 0 < g.y) (hgo : Odd g.x)
    (hm : 0 < m) (hx : u.x = 2*(m : ℤ)+1) (hy : 0 < u.y) :
    ∃ (h : Pell.Solution₁ D) (n k : ℕ), 1 < h.x ∧ 0 < h.y ∧ Odd h.x ∧
      0 < n ∧ 0 < k ∧ u = h^n ∧ g = h^k := by
  obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hg) (Pell.Solution₁.d_nonsquare_of_one_lt_x hg)
  obtain ⟨n,hn,hu⟩ := base_generates hf (show 1 < u.x by omega) hy ⟨(m : ℤ),hx⟩
  obtain ⟨k,hk,hw⟩ := base_generates hf hg hgy hgo
  obtain ⟨ha,hb,hc⟩ := base_properties hf
  exact ⟨base f,n,k,ha,hb,hc,hn,hk,hu,hw⟩

/-- The witness need only be a positive odd-x integer solution for D. -/
theorem arbitrary_witness_floor (hp : ∀ q ∈ S, Nat.Prime q)
    (hg : 1 < g.x) (hgy : 0 < g.y) (hgo : Odd g.x)
    (hm : 0 < m) (hx : u.x = 2*(m : ℤ)+1) (hy : 0 < u.y)
    (hs : (m*(m+1)).primeFactors ⊆ S) :
    deficitFloor g (outside D S) ≤ S.card - (m*(m+1)).primeFactors.card := by
  obtain ⟨h,n,k,ha,hb,hc,hn,_,hu,hw⟩ := common_base hg hgy hgo hm hx hy
  rw [hu] at hx
  rw [hw]
  exact pair_deficit_floor ha hb hc hp hn hm hx hs k

/-- Completeness forces a divisor set even if the witness exponent is unknown.
The resulting s need not equal the pair's original index. -/
theorem arbitrary_witness_shape (hp : ∀ q ∈ S, Nat.Prime q)
    (hg : 1 < g.x) (hgy : 0 < g.y) (hgo : Odd g.x)
    (hm : 0 < m) (hx : u.x = 2*(m : ℤ)+1) (hy : 0 < u.y)
    (hs : (m*(m+1)).primeFactors = S) :
    ∃ s : ℕ, 0 < s ∧ ranks g (outside D S) = s.divisors := by
  apply (floor_zero_iff g (outside_valid D hp)).mp
  have hb := arbitrary_witness_floor hp hg hgy hgo hm hx hy hs.subset
  rw [hs,Nat.sub_self] at hb
  exact Nat.eq_zero_of_le_zero hb

/-- Any positive odd-x witness gives a finite candidate test for a smooth pair.
The candidate itself must have odd first coordinate. -/
theorem arbitrary_smooth_candidate (h2 : 2 ∈ S)
    (hg : 1 < g.x) (hgy : 0 < g.y) (hgo : Odd g.x)
    (hm : 0 < m) (hx : u.x = 2*(m : ℤ)+1) (hy : 0 < u.y)
    (hs : (m*(m+1)).primeFactors ⊆ S)
    {B C : ℕ} (he : g.y.natAbs = B*C) (hc : ∀ p ∈ S, ¬ p ∣ C) :
    ∃ v : ℕ, 0 < v ∧ v ∣ B ∧ ∃ x : ℤ, 1 < x ∧ Odd x ∧ x^2 = 1 + D * (v : ℤ)^2 := by
  obtain ⟨h,n,k,ha,hb,ho,_,_,hu,hw⟩ := common_base hg hgy hgo hm hx hy
  rw [hu] at hx
  rw [hw] at he
  refine ⟨h.y.natAbs,by omega,base_y_dvd_cap h2 hm hx hs k he hc,h.x,ha,ho,?_⟩
  rw [Int.natAbs_of_nonneg hb.le]
  nlinarith only [h.prop]

/-- Passing to a further power can weaken the floor but cannot raise it. -/
theorem power_floor_le (h : Pell.Solution₁ D) {Q : Finset ℕ} (hv : Valid D Q) (k : ℕ) :
    deficitFloor (h^k) Q ≤ deficitFloor h Q := by
  have hm : deficitFloor h Q ∈ costs h Q := Finset.min'_mem _ _
  obtain ⟨s,hs,he⟩ := Finset.mem_image.mp hm
  obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hs
  have hp : 0 < s := by
    rcases Finset.mem_insert.mp hr with heq | hi
    · omega
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact rank_pos h hv hq
  exact (floor_le (viable_transfer hv hp hd k)).trans
    ((Finset.card_le_card (missing_transfer hv hp k)).trans (le_of_eq he))

/-- A failed shape check excludes all positive pairs for the parameter. -/
theorem exclude_of_bad_shape (hp : ∀ q ∈ S, Nat.Prime q)
    (hg : 1 < g.x) (hgy : 0 < g.y) (hgo : Odd g.x)
    (bad : ∀ s : ℕ, 0 < s → ranks g (outside D S) ≠ s.divisors) :
    ¬ ∃ (m : ℕ) (u : Pell.Solution₁ D), 0 < m ∧ u.x = 2*(m : ℤ)+1 ∧
        0 < u.y ∧ (m*(m+1)).primeFactors = S := by
  rintro ⟨m,u,hm,hx,hy,hs⟩
  obtain ⟨s,hp',he⟩ := arbitrary_witness_shape hp hg hgy hgo hm hx hy hs
  exact bad s hp' he

end PrimeComplete.Track2.RankSet
