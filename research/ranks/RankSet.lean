import PrimeComplete.Track2.CarmichaelPell

/-! Divisor sets and support deficit for Pell powers. No minimality assumption
is needed for the base or for the power used as a witness. -/

namespace PrimeComplete.Track2.RankSet
open Finset
noncomputable section

/-- Rank change under the kth power. -/
def dropRank (k d : ℕ) := d / d.gcd k

theorem drop_dvd_iff {d : ℕ} (hd : 0 < d) (k s : ℕ) :
    dropRank k d ∣ s ↔ d ∣ k*s := by
  let g := Nat.gcd d k
  have hg : 0 < g := Nat.gcd_pos_of_pos_left k hd
  have hdg : g * (d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d k)
  have hkg : g * (k/g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right d k)
  have hc : Nat.Coprime (d/g) (k/g) := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left k hd)
  change d/g ∣ s ↔ _
  constructor
  · intro h
    have hh := Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_right h (k/g))
    rwa [← mul_assoc, hdg, hkg] at hh
  · intro h
    apply hc.dvd_of_dvd_mul_left
    apply (Nat.mul_dvd_mul_iff_left hg).mp
    rwa [← mul_assoc, hdg, hkg]

theorem drop_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < dropRank k n :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)) (Nat.gcd_pos_of_pos_left k hn)

theorem drop_mono {d n : ℕ} (hn : 0 < n) (h : d ∣ n) (k : ℕ) :
    dropRank k d ∣ dropRank k n :=
  (drop_dvd_iff (Nat.pos_of_dvd_of_pos h hn) k _).2
    (h.trans ((drop_dvd_iff hn k _).1 (dvd_refl _)))

/-- A divisor s lifts to gcd(n,k)*s. -/
theorem image_divisors {n : ℕ} (hn : 0 < n) (k : ℕ) :
    n.divisors.image (dropRank k) = (dropRank k n).divisors := by
  ext s
  constructor
  · intro hs
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
    exact Nat.mem_divisors.mpr ⟨drop_mono hn (Nat.dvd_of_mem_divisors hd) k,
      (drop_pos hn k).ne'⟩
  · intro hs
    let g := n.gcd k
    have hg : 0 < g := Nat.gcd_pos_of_pos_left k hn
    have h : g*s ∣ n := by
      have hh : g*s ∣ g*(n/g) := Nat.mul_dvd_mul_left g (Nat.dvd_of_mem_divisors hs)
      rwa [Nat.mul_div_cancel' (show g ∣ n from Nat.gcd_dvd_left n k)] at hh
    have he : (g*s).gcd k = g := by
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h) (Nat.gcd_dvd_right _ _)
      · exact Nat.dvd_gcd (dvd_mul_right g s) (Nat.gcd_dvd_right n k)
    exact mem_image.mpr ⟨g*s, Nat.mem_divisors.mpr ⟨h,hn.ne'⟩, by
      unfold dropRank
      rw [he, Nat.mul_div_cancel_left _ hg]⟩

variable {D : ℤ} {h : Pell.Solution₁ D} {Q : Finset ℕ} {n : ℕ}

/-- The primes being tested are odd and external to D. -/
def Valid (D : ℤ) (Q : Finset ℕ) : Prop :=
  ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ ¬ ((q : ℤ) ∣ D)

def ranks (h : Pell.Solution₁ D) (Q : Finset ℕ) : Finset ℕ :=
  insert 1 (Q.image (pellRank h))

def covered (h : Pell.Solution₁ D) (Q : Finset ℕ) (n : ℕ) : Prop :=
  ∀ q ∈ Q, (q : ℤ) ∣ (h^n).y

theorem rank_pos (h : Pell.Solution₁ D) (hv : Valid D Q) {q : ℕ} (hq : q ∈ Q) :
    0 < pellRank h q := by
  obtain ⟨hp,h2,hD⟩ := hv q hq
  let : Fact q.Prime := ⟨hp⟩
  apply Nat.pos_of_dvd_of_pos (pell_rank_dvd_half_order q h2 hD h)
  have ht := hp.two_le
  unfold normOneOrder
  rcases jacobiSym.trichotomy D q with e | e | e <;> rw [e] <;> omega

theorem rank_power (h : Pell.Solution₁ D) (hv : Valid D Q) {q : ℕ} (hq : q ∈ Q)
    (k : ℕ) : pellRank (h^k) q = dropRank k (pellRank h q) := by
  obtain ⟨hp,h2,_⟩ := hv q hq
  let : Fact q.Prime := ⟨hp⟩
  have he (s : ℕ) : pellRank (h^k) q ∣ s ↔ dropRank k (pellRank h q) ∣ s := by
    rw [drop_dvd_iff (rank_pos h hv hq), ← pell_y_dvd_iff_rank_dvd q h2,
      ← pell_y_dvd_iff_rank_dvd q h2, pow_mul]
  exact Nat.dvd_antisymm ((he _).2 (dvd_refl _)) ((he _).1 (dvd_refl _))

theorem ranks_power (h : Pell.Solution₁ D) (hv : Valid D Q) (k : ℕ) :
    ranks (h^k) Q = (ranks h Q).image (dropRank k) := by
  have he : dropRank k 1 = 1 := by simp [dropRank]
  rw [ranks, ranks, image_insert, he, image_image]
  exact congrArg (insert (1 : ℕ)) (image_congr fun q hq => rank_power h hv hq k)

theorem smooth_inclusion (hx : 1 < h.x) (hy : 0 < h.y) (ho : Odd h.x)
    (_hn : 0 < n) (hs : IndexBounds.OddExternalSmooth D (h^n).y Q) :
    n.divisors ⊆ ranks h Q := by
  intro d hd
  by_cases h1 : d = 1
  · exact mem_insert.mpr (Or.inl h1)
  have hpos := Nat.pos_of_mem_divisors hd
  obtain ⟨q,hq⟩ := unramified_primitive_every_index h hx hy ho d (by omega)
  have hr := pell_rank_eq_of_primitive h hq
  obtain ⟨_,hp,h2,hD,_⟩ := hq
  let : Fact q.Prime := ⟨hp⟩
  have hqn := (pell_y_dvd_iff_rank_dvd q h2 h n).2 (hr.symm ▸ Nat.dvd_of_mem_divisors hd)
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨q,hs q hp h2 hD hqn,hr⟩))

theorem coverage_inclusion (hv : Valid D Q) (hn : 0 < n) (hc : covered h Q n) :
    ranks h Q ⊆ n.divisors := by
  intro d hd
  rcases mem_insert.mp hd with rfl | hm
  · exact Nat.one_mem_divisors.mpr hn.ne'
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  obtain ⟨hp,h2,_⟩ := hv q hq
  let : Fact q.Prime := ⟨hp⟩
  exact Nat.mem_divisors.mpr ⟨(pell_y_dvd_iff_rank_dvd q h2 h n).1 (hc q hq),hn.ne'⟩

theorem rank_set_eq (hx : 1 < h.x) (hy : 0 < h.y) (ho : Odd h.x)
    (hv : Valid D Q) (hn : 0 < n)
    (hs : IndexBounds.OddExternalSmooth D (h^n).y Q) (hc : covered h Q n) :
    ranks h Q = n.divisors :=
  Subset.antisymm (coverage_inclusion hv hn hc) (smooth_inclusion hx hy ho hn hs)

theorem witness_transfer (hx : 1 < h.x) (hy : 0 < h.y) (ho : Odd h.x)
    (hv : Valid D Q) (hn : 0 < n)
    (hs : IndexBounds.OddExternalSmooth D (h^n).y Q) (hc : covered h Q n) (k : ℕ) :
    ranks (h^k) Q = (dropRank k n).divisors := by
  rw [ranks_power h hv, rank_set_eq hx hy ho hv hn hs hc, image_divisors hn]

end
end PrimeComplete.Track2.RankSet
