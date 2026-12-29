module
public import Mask
@[expose] public section
namespace R13Wall

def separated : List ℕ → Bool
  | [] => true
  | p :: ps => decide (1 < p ∧ Nat.gcd p ps.prod = 1) && separated ps

theorem kernel_dvd (ps : List ℕ) (i : ℕ) : kernelAt ps i ∣ ps.prod := by
  induction ps generalizing i with
  | nil => simp [kernelAt]
  | cons p ps ih =>
    rw [kernelAt, List.prod_cons]
    split
    · exact (ih _).trans (dvd_mul_left _ _)
    · exact Nat.mul_dvd_mul (dvd_refl p) (ih _)

theorem kernel_injective (ps : List ℕ) (sep : separated ps = true)
    (i j : ℕ) (hi : i < 2^ps.length) (hj : j < 2^ps.length)
    (he : kernelAt ps i = kernelAt ps j) : i = j := by
  induction ps generalizing i j with
  | nil =>
    simp at hi hj
    omega
  | cons p ps ih =>
    simp only [separated, Bool.and_eq_true, decide_eq_true_eq] at sep
    obtain ⟨⟨hp, hg⟩, hs⟩ := sep
    have hcop : Nat.Coprime p ps.prod := hg
    have hn (k : ℕ) : ¬ p ∣ kernelAt ps k := by
      intro hd
      have hh := hd.trans (kernel_dvd ps k)
      have h1 : p ∣ 1 := hcop.dvd_of_dvd_mul_left (by simpa using hh)
      have := Nat.dvd_one.mp h1
      omega
    simp only [List.length_cons, pow_succ] at hi hj
    have recEq := ih hs (i/2) (j/2) (by omega) (by omega)
    by_cases h : i%2 = 0 <;> by_cases g : j%2 = 0 <;> simp only [kernelAt, h, g, if_true, if_false] at he
    · have := recEq he
      omega
    · exact False.elim (hn (i/2) ⟨kernelAt ps (j/2), he⟩)
    · exact False.elim (hn (j/2) ⟨kernelAt ps (i/2), he.symm⟩)
    · have := recEq (Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) he)
      omega

theorem sep14 : separated [43,41,37,31,29,23,19,17,13,11,7,5,3,2] = true := by decide +kernel
theorem sep16 : separated [53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2] = true := by decide +kernel
theorem sep19 : separated [67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2] = true := by decide +kernel
theorem sep21 : separated [73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2] = true := by decide +kernel

theorem unique_mask {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (sep : separated ps = true) {d : ℕ} (hd : d ∣ ps.prod) :
    ∃! i, i < 2^ps.length ∧ kernelAt ps i = d := by
  obtain ⟨i, hi, he⟩ := mask_exists ps hp d hd
  exact ⟨i, ⟨hi, he⟩, fun j h => kernel_injective ps sep j i h.1 hi (h.2.trans he.symm)⟩

#print axioms unique_mask
end R13Wall
