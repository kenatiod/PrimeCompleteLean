module
public import Mask
@[expose] public section
namespace R13Wall

/-- Strip one prime at a time, retaining both the parity kernel and a
multiplicity bound. No executable factorization is trusted. -/
theorem strip {K n : ℕ} (k : ℕ) (pos : 0 < n) (size : n < 2^k)
    (support : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ K) :
    n ∣ K^k ∧ ∃ d z : ℕ, d ∣ K ∧ n = d*z*z := by
  induction k generalizing n with
  | zero => simp at size; omega
  | succ k ih =>
    by_cases one : n = 1
    · subst n
      exact ⟨one_dvd _, 1, 1, one_dvd _, by decide⟩
    obtain ⟨p, pp, hpn⟩ := Nat.exists_prime_and_dvd one
    have pk := support p pp hpn
    obtain ⟨t, rfl⟩ := hpn
    have tp : 0 < t := by
      by_contra h
      rw [show t=0 by omega, mul_zero] at pos
      omega
    have ts : t < 2^k := by
      rw [pow_succ] at size
      have := Nat.mul_le_mul_right t pp.two_le
      omega
    obtain ⟨td, d, z, dk, eq⟩ := ih tp ts
      (fun q pq hd => support q pq (hd.trans (dvd_mul_left t p)))
    constructor
    · rw [pow_succ, mul_comm (K^k)]
      exact Nat.mul_dvd_mul pk td
    · rw [eq]
      by_cases h : p ∣ d
      · obtain ⟨e, rfl⟩ := h
        exact ⟨e, p*z, (dvd_mul_left e p).trans dk, by ring⟩
      · exact ⟨p*d, z, (pp.coprime_iff_not_dvd.mpr h).mul_dvd_of_dvd_of_dvd pk dk, by ring⟩

theorem smooth_support {r m : ℕ} (hm : Smooth r m) :
    ∀ p : ℕ, p.Prime → p ∣ m*(m+1) → p ∣ P r := by
  intro p hp hd
  have ht := hm.2 p hp hd
  have he : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hi : Nat.count Nat.Prime p < r := by
    by_contra hn
    have hh := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (Nat.le_of_not_gt hn)
    rw [he] at hh
    exact (not_le_of_gt ht) hh
  have h : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ∣ P r := by
    unfold P
    exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hi)
  rwa [he] at h

def ceilingX : ℕ := 355584333965474962616587

theorem cap_of_region {ps : List ℕ} {r L : ℕ}
    (pr : ∀ p ∈ ps, Nat.Prime p) (prodEq : ps.prod = P r)
    (bound : 4 * P 30 ≤ (ceilingX+2)^2)
    (all : Region ps (ps.prod^160) (2*L) ceilingX 1 (2^ps.length)) :
    SmoothCap r L := by
  intro m sm hm
  by_contra hn
  unfold Small at sm
  have mp := hm.1
  have high : 2*m+1 ≤ ceilingX := by
    by_contra h
    have hl : ceilingX+2 ≤ 2*m+1 := by unfold ceilingX at h ⊢; omega
    nlinarith only [Nat.mul_le_mul hl hl, Nat.succ_le_of_lt sm, bound]
  have size : m*(m+1) < 2^158 := by
    unfold ceilingX at high
    have le : m ≤ 177792166982737481308293 := by omega
    exact lt_of_le_of_lt (Nat.mul_le_mul le (Nat.succ_le_succ le)) (by decide +kernel)
  have sup : ∀ p : ℕ, p.Prime → p ∣ m*(m+1) → p ∣ ps.prod := by
    rw [prodEq]
    exact smooth_support hm
  have pos := Nat.mul_pos mp (Nat.succ_pos m)
  obtain ⟨hd,d,z,dk,eq⟩ := strip 158 pos size sup
  have dp : 0 < d := by
    by_contra h
    rw [show d=0 by omega, zero_mul, zero_mul] at eq
    omega
  have dz : 1 < d := by
    by_contra h
    rw [show d=1 by omega, one_mul] at eq
    by_cases hz : z ≤ m
    · nlinarith [Nat.mul_le_mul hz hz]
    · have hh : m+1 ≤ z := by omega
      nlinarith [Nat.mul_le_mul hh hh]
  have even : 2 ∣ m*(m+1) := by
    by_cases h : 2 ∣ m
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (show 2 ∣ m+1 by omega) _
  have two := sup 2 Nat.prime_two even
  have dv : (2*m+1)*(2*m+1)-1 ∣ ps.prod^160 := by
    rw [show (2*m+1)*(2*m+1)-1 = m*(m+1)*4 by
      apply Nat.sub_eq_of_eq_add
      ring, show ps.prod^160 = ps.prod^158 * ps.prod^2 by rw [← pow_add]]
    exact Nat.mul_dvd_mul hd (show 2^2 ∣ ps.prod^2 from pow_dvd_pow_of_dvd two 2)
  have ylo : 1 ≤ 2*z := by
    by_contra h
    rw [show z=0 by omega, mul_zero] at eq
    omega
  have yhi : 2*z ≤ ceilingX := by
    have lt : z < m+1 := by
      by_contra h
      have le : m+1 ≤ z := by omega
      nlinarith [Nat.mul_le_mul le le, Nat.mul_le_mul_right (z*z) (show 1 ≤ d by omega)]
    omega
  exact divisor_safe pr all dz dk (2*m+1) (2*z) (by nlinarith [eq]) (by omega)
    dv (by omega) high ylo yhi

#print axioms cap_of_region
end R13Wall
