import PrimeComplete.Track2.PairDeficit

/-! The smooth-part argument of Luca and Najman (2011), step 6.
Compare PrimeComplete/PellCertificate.lean, smoothPell_y_dvd_cap.
Here smoothness is required at an arbitrary power and uses a finite support
independent of the Pell parameter. -/
namespace PrimeComplete.Track2.RankSet
open Finset
variable {D : ℤ} {h : Pell.Solution₁ D} {S : Finset ℕ} {n m : ℕ}

theorem y_dvd_power (h : Pell.Solution₁ D) (k : ℕ) :
    h.y ∣ (h^k).y := by
  induction k with
  | zero =>
    rw [pow_zero, Pell.Solution₁.y_one]
    exact (dvd_zero _ : h.y ∣ (0 : ℤ))
  | succ k ih =>
    rw [pow_succ,Pell.Solution₁.y_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_refl _) _) (dvd_mul_of_dvd_left ih _)

theorem base_support (h2 : 2 ∈ S) (hm : 0 < m)
    (hx : (h^n).x = 2*(m : ℤ)+1) (hs : (m*(m+1)).primeFactors ⊆ S)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ h.y.natAbs) : p ∈ S := by
  by_cases he : p = 2
  · rw [he]; exact h2
  have hv : (p : ℤ) ∣ h.y := Int.ofNat_dvd_left.mpr hd
  have hu : (p : ℤ) ∣ (h^n).y := hv.trans (y_dvd_power h n)
  exact hs (hp.mem_primeFactors ((pair_mod hx hp he).2 (Or.inr hu)) (by positivity))

/-- The cofactor need only avoid S. B may overestimate the smooth part. -/
theorem base_y_dvd_cap (h2 : 2 ∈ S) (hm : 0 < m)
    (hx : (h^n).x = 2*(m : ℤ)+1) (hs : (m*(m+1)).primeFactors ⊆ S)
    (k : ℕ) {B C : ℕ} (he : (h^k).y.natAbs = B*C) (hc : ∀ p ∈ S, ¬ p ∣ C) :
    h.y.natAbs ∣ B := by
  have hd : h.y.natAbs ∣ (h^k).y.natAbs := by
    obtain ⟨t,ht⟩ := y_dvd_power h k
    rw [ht, Int.natAbs_mul]
    exact dvd_mul_right _ _
  have co : Nat.Coprime h.y.natAbs C := by
    by_contra hbad
    obtain ⟨p,hp,hpy,hpc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    exact hc p (base_support h2 hm hx hs hp hpy) hpc
  apply co.dvd_mul_right.mp
  rwa [← he]

theorem smooth_part_candidate (hy : 0 < h.y) (h2 : 2 ∈ S) (hm : 0 < m)
    (hx : (h^n).x = 2*(m : ℤ)+1) (hs : (m*(m+1)).primeFactors ⊆ S)
    (k : ℕ) {B C : ℕ} (he : (h^k).y.natAbs = B*C) (hc : ∀ p ∈ S, ¬ p ∣ C) :
    ∃ v : ℕ, 0 < v ∧ v ∣ B ∧ ∃ x : ℤ, x^2 = 1 + D * (v : ℤ)^2 := by
  refine ⟨h.y.natAbs,by omega,base_y_dvd_cap h2 hm hx hs k he hc,h.x,?_⟩
  rw [Int.natAbs_of_nonneg hy.le]
  nlinarith only [h.prop]

end PrimeComplete.Track2.RankSet
