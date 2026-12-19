import PrimeComplete.Track2.CarmichaelPell
import PrimeComplete.Track2.BranchExclusion
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.SmoothNumbers

/-!
# Lehmer's 1964 Theorem 1, in its even-parameter normalization

D. H. Lehmer, "On a problem of Størmer", Illinois J. Math. 8 (1964),
57–79, Theorem 1, DOI 10.1215/ijm/1256067456.

The classical parameter is 2Δ, where Δ is squarefree and Δ ≠ 2.
Every positive solution has odd first coordinate, so the specialized
Carmichael theorem applies to the actual fundamental unit. The sharper
index bound below has no exceptional indices greater than one in this
odd-x family. This is a formalization of classical mathematics, not a
claim of discovery of Lehmer's theorem.
-/

namespace PrimeComplete.Track2

/-- An even Pell parameter forces an odd first coordinate. -/
theorem even_parameter_odd_x (δ : ℕ) (f : Pell.Solution₁ (2 * (δ : ℤ))) :
    Odd f.x :=
  odd_x_of_mod_four_ne_three f (by omega)

/-- Index bound in Lehmer's parameter convention, including index one. -/
theorem lehmer_even_parameter_index_bound (δ : ℕ)
    (f : Pell.Solution₁ (2 * (δ : ℤ))) (hx : 1 < f.x) (hy : 0 < f.y)
    (P n : ℕ) (hP : 2 ≤ P) (hn : 0 < n) (S : Finset ℕ)
    (hs : IndexBounds.OddExternalSmooth (2 * (δ : ℤ)) (f^n).y S)
    (hS : ∀ q ∈ S, q ≤ P) :
    n ≤ (P+1)/2 := by
  by_cases h : n = 1
  · omega
  · exact lehmer_index_bound f hx hy (even_parameter_odd_x δ f) n
      (by omega) P S hs hS

/-- A divisor of a smooth number is smooth; the natural square factor
in the normalized Pell representation can be taken from m(m+1)/2. -/
theorem lehmer_parameter_decomposition (S : Finset ℕ) (m : ℕ)
    (hm : m ∈ Nat.factoredNumbers S)
    (hm1 : m+1 ∈ Nat.factoredNumbers S) :
    ∃ δ b : ℕ, 0 < δ ∧ 0 < b ∧ Squarefree δ ∧
      m*(m+1) = 2*δ*b^2 ∧ δ ∈ Nat.factoredNumbers S ∧
      2*b ∈ Nat.factoredNumbers S := by
  have hmp : 0 < m := Nat.pos_of_ne_zero hm.1
  have hp : 0 < m*(m+1) := Nat.mul_pos hmp (by omega)
  obtain ⟨a,ha⟩ := Nat.two_dvd_mul_add_one m
  have ha0 : 0 < a := by omega
  obtain ⟨δ,b,hδ,hb,he,hsq⟩ := Nat.sq_mul_squarefree_of_pos ha0
  have heq : m*(m+1) = 2*δ*b^2 := by
    rw [ha, ← he]
    ring
  have hs := Nat.mul_mem_factoredNumbers hm hm1
  have hδdvd : δ ∣ m*(m+1) := ⟨2*b^2, by rw [heq]; ring⟩
  have hbdvd : 2*b ∣ m*(m+1) := ⟨δ*b, by rw [heq]; ring⟩
  exact ⟨δ,b,hδ,hb,hsq,heq,Nat.mem_factoredNumbers_of_dvd hs hδdvd,
    Nat.mem_factoredNumbers_of_dvd hs hbdvd⟩

/-- The forward direction of Lehmer's theorem with the actual Mathlib
fundamental solution, the classical squarefree parameter Δ, and the
sharper index bound floor((P+1)/2). -/
theorem lehmer_smooth_neighbors_forward (S : Finset ℕ) (P m : ℕ)
    (h2 : 2 ∈ S) (hP : ∀ q ∈ S, q ≤ P)
    (hm : m ∈ Nat.factoredNumbers S)
    (hm1 : m+1 ∈ Nat.factoredNumbers S) :
    ∃ δ : ℕ, Squarefree δ ∧ δ ≠ 2 ∧ δ ∈ Nat.factoredNumbers S ∧
      ∃ f : Pell.Solution₁ (2*(δ : ℤ)), Pell.IsFundamental f ∧
        ∃ n : ℕ, 0 < n ∧ n ≤ (P+1)/2 ∧
          (f^n).x = 2*(m : ℤ)+1 ∧ (f^n).y.natAbs ∈ Nat.factoredNumbers S := by
  obtain ⟨δ,b,hδ,hb,hsq,heq,hδs,hbs⟩ := lehmer_parameter_decomposition S m hm hm1
  have heqZ : (m : ℤ)*((m : ℤ)+1) = 2*(δ : ℤ)*(b : ℤ)^2 := by exact_mod_cast heq
  let u : Pell.Solution₁ (2*(δ : ℤ)) :=
    Pell.Solution₁.mk (2*(m : ℤ)+1) (2*(b : ℤ)) (by nlinarith only [heqZ])
  have hux : u.x = 2*(m : ℤ)+1 := rfl
  have huy : u.y = 2*(b : ℤ) := rfl
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.1
  have hux1 : 1 < u.x := by rw [hux]; omega
  have huyp : 0 < u.y := by rw [huy]; omega
  have hDpos := Pell.Solution₁.d_pos_of_one_lt_x hux1
  have hDnon := Pell.Solution₁.d_nonsquare_of_one_lt_x hux1
  have hδne : δ ≠ 2 := by
    intro he
    apply hDnon
    exact ⟨(2 : ℤ), by norm_num [he]⟩
  have hus : u.y.natAbs ∈ Nat.factoredNumbers S := by
    rw [huy, show (2 : ℤ)*(b : ℤ) = ((2*b : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_natCast]
    exact hbs
  obtain ⟨f,hf⟩ := Pell.IsFundamental.exists_of_not_isSquare hDpos hDnon
  obtain ⟨n,hn⟩ := hf.eq_pow_of_nonneg (by omega : 0 < u.x) huyp.le
  have hnpos : 0 < n := by
    by_contra! h
    have h0 : n = 0 := by omega
    rw [hn,h0] at huyp
    simpa using huyp
  have hys : (f^n).y.natAbs ∈ Nat.factoredNumbers S := by rwa [hn] at hus
  have hs : IndexBounds.OddExternalSmooth (2*(δ : ℤ)) (f^n).y S := by
    intro q hq _ _ hqy
    exact (Nat.mem_factoredNumbers'.mp hys) q hq (Int.natCast_dvd.mp hqy)
  have hnle := lehmer_even_parameter_index_bound δ f hf.1 hf.2.1 P n
    (hP 2 h2) hnpos S hs hP
  exact ⟨δ,hsq,hδne,hδs,f,hf,n,hnpos,hnle,hn ▸ hux,hys⟩

/-- Conversely a positive Pell power in the normalized parameter with
smooth Δ and smooth y yields a smooth consecutive pair. -/
theorem lehmer_smooth_neighbors_backward (S : Finset ℕ) (m δ n : ℕ)
    (h2 : 2 ∈ S) (hδ : δ ∈ Nat.factoredNumbers S)
    (f : Pell.Solution₁ (2*(δ : ℤ))) (hf : Pell.IsFundamental f)
    (hn : 0 < n) (hx : (f^n).x = 2*(m : ℤ)+1)
    (hy : (f^n).y.natAbs ∈ Nat.factoredNumbers S) :
    m ∈ Nat.factoredNumbers S ∧ m+1 ∈ Nat.factoredNumbers S := by
  have hpos := positive_pell_power f hf.1 hf.2.1 n hn
  have hycast : ((f^n).y.natAbs : ℤ) = (f^n).y := Int.natAbs_of_nonneg hpos.2.le
  have hnumZ : 4*(m : ℤ)*((m : ℤ)+1) =
      2*(δ : ℤ)*((f^n).y.natAbs : ℤ)^2 := by
    rw [hycast]
    have he := (f^n).prop
    rw [hx] at he
    nlinarith only [he]
  have hnum : 4*m*(m+1) = 2*δ*(f^n).y.natAbs^2 := by exact_mod_cast hnumZ
  have h2s : 2 ∈ Nat.factoredNumbers S := by
    apply Nat.mem_factoredNumbers'.mpr
    intro q hq hqd
    have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hqd
    simpa [he] using h2
  have hysq : (f^n).y.natAbs^2 ∈ Nat.factoredNumbers S := by
    simpa [pow_two] using Nat.mul_mem_factoredNumbers hy hy
  have hs := Nat.mul_mem_factoredNumbers (Nat.mul_mem_factoredNumbers h2s hδ) hysq
  have hm : m ∣ 2*δ*(f^n).y.natAbs^2 := ⟨4*(m+1),by rw [← hnum]; ring⟩
  have hm1 : m+1 ∣ 2*δ*(f^n).y.natAbs^2 := ⟨4*m,by rw [← hnum]; ring⟩
  exact ⟨Nat.mem_factoredNumbers_of_dvd hs hm,Nat.mem_factoredNumbers_of_dvd hs hm1⟩

/-- Classical Lehmer Theorem 1, with a sharpened index cutoff in the
even-parameter family and arbitrary finite allowed prime support.
The bound P may be chosen as the largest allowed prime. -/
theorem lehmer_smooth_neighbors_iff (S : Finset ℕ) (P m : ℕ)
    (h2 : 2 ∈ S) (hP : ∀ q ∈ S, q ≤ P) :
    (m ∈ Nat.factoredNumbers S ∧ m+1 ∈ Nat.factoredNumbers S) ↔
    ∃ δ : ℕ, Squarefree δ ∧ δ ≠ 2 ∧ δ ∈ Nat.factoredNumbers S ∧
      ∃ f : Pell.Solution₁ (2*(δ : ℤ)), Pell.IsFundamental f ∧
        ∃ n : ℕ, 0 < n ∧ n ≤ (P+1)/2 ∧
          (f^n).x = 2*(m : ℤ)+1 ∧ (f^n).y.natAbs ∈ Nat.factoredNumbers S := by
  constructor
  · rintro ⟨hm,hm1⟩
    exact lehmer_smooth_neighbors_forward S P m h2 hP hm hm1
  · rintro ⟨δ,_,_,hδ,f,hf,n,hn,_,hx,hy⟩
    exact lehmer_smooth_neighbors_backward S m δ n h2 hδ f hf hn hx hy

#print axioms even_parameter_odd_x
#print axioms lehmer_even_parameter_index_bound
#print axioms lehmer_parameter_decomposition
#print axioms lehmer_smooth_neighbors_forward
#print axioms lehmer_smooth_neighbors_backward
#print axioms lehmer_smooth_neighbors_iff

end PrimeComplete.Track2
