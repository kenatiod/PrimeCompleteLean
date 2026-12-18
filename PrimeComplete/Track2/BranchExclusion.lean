import PrimeComplete.Track2.CombinedCharacterMatrix
import PrimeComplete.Track2.PellIndexBounds

/-!
# Whole-branch count exclusion

The character matrix forces the occurrence of a particular complement
prime to lie at indices divisible by a large power of two. The smoothness
hypothesis limits the available odd external primes. Combining the two,
with the positive squarefree split derived from odd x, excludes all
positive indices in the branch, not just the fundamental solution.
-/

namespace PrimeComplete.Track2

open scoped BigOperators Matrix
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Whole-branch count squeeze. For an odd fundamental x-coordinate,
a trivial filtered kernel and a cardinality budget smaller than s
exclude every positive index with full Q-coverage and odd external
smoothness. For prime-completeness take Q to be the odd complement. -/
theorem no_prime_complete_branch_of_filtered_kernel
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (ho : Odd f.x) (hbig : Q.card < s) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q := by
  obtain ⟨q, hq, _, _, _, hforced⟩ :=
    exists_forced_prime_of_odd_fundamental p Q s hp hinj hQ hdisj hker hf ho
  rintro ⟨n, hn, hcover, hsmooth⟩
  exact (IndexBounds.no_prime_complete_of_forced_two_power f hf.1 hf.2.1 ho s Q q hbig
    (fun j _ hd => hforced j hd)) ⟨n, hn, hcover q hq, hsmooth⟩

#print axioms no_prime_complete_branch_of_filtered_kernel

/-- An even x in the Pell equation forces D = 3 modulo 4.
Thus the odd-x hypothesis is automatic for every other residue class. -/
theorem odd_x_of_mod_four_ne_three {D : ℤ} (f : Pell.Solution₁ D)
    (hD : D % 4 ≠ 3) : Odd f.x := by
  by_cases hx : Even f.x
  · exfalso
    obtain ⟨k, hk⟩ := hx
    have he := f.prop
    rw [hk] at he
    by_cases hy : Even f.y
    · obtain ⟨l, hl⟩ := hy
      rw [hl] at he
      have hbad : (4 : ℤ) ∣ 1 := ⟨k^2 - D*l^2, by linear_combination -he⟩
      norm_num at hbad
    · let l := f.y / 2
      have hl : f.y = 2*l+1 := by
        have hy' := Int.not_even_iff.mp hy
        dsimp [l]
        omega
      rw [hl] at he
      have hd : (4 : ℤ) ∣ D+1 :=
        ⟨k^2 - D*(l^2+l), by linear_combination -he⟩
      omega
  · refine ⟨f.x / 2, ?_⟩
    have hx' := Int.not_even_iff.mp hx
    omega

/-- Whole-branch count exclusion without a fundamental-coordinate check
whenever the parameter is not 3 modulo 4. -/
theorem no_prime_complete_branch_of_filtered_kernel_mod_four
    (p : ι → ℕ) (Q : Finset ℕ) (s : ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (hQ : ∀ q ∈ Q, q.Prime) (hdisj : ∀ q ∈ Q, ∀ i, q ≠ p i)
    (hker : ∀ w : ι → F2,
      (combinedMatrix p (highTwoAdicComplement p Q s)) *ᵥ w = 0 → w = 0)
    {f : Pell.Solution₁ (primeProd univ p)} (hf : Pell.IsFundamental f)
    (hD : primeProd univ p % 4 ≠ 3) (hbig : Q.card < s) :
    ¬ ∃ n : ℕ, 0 < n ∧ (∀ q ∈ Q, (q : ℤ) ∣ (f^n).y) ∧
      IndexBounds.OddExternalSmooth (primeProd univ p) (f^n).y Q :=
  no_prime_complete_branch_of_filtered_kernel p Q s hp hinj hQ hdisj hker hf
    (odd_x_of_mod_four_ne_three f hD) hbig

/-! ## Concrete all-index exclusion: P₈ / 17

The following certificate checks the entries of the actual matrix with
certified Jacobi-symbol evaluation. Seven nonzero rows have an integer
inverse; explicit row combinations below certify the trivial kernel
over F₂. No fundamental unit, native computation, or search is used.
-/

def branch570570Primes : Fin 7 → ℕ := ![2, 3, 5, 7, 11, 13, 19]

theorem branch570570_primeProd :
    primeProd univ branch570570Primes = 570570 := by
  norm_num [primeProd, branch570570Primes, Fin.prod_univ_succ]

private def branch570570ExternalRow : Fin 7 → F2 := ![0,1,1,1,1,0,0]

private def branch570570InternalRows : Fin 7 → Fin 7 → F2 :=
  ![![0,0,0,0,0,0,0],
    ![1,0,1,0,1,0,0],
    ![1,1,0,1,0,1,0],
    ![0,1,1,1,0,1,1],
    ![1,0,0,1,1,1,1],
    ![1,0,1,1,1,1,1],
    ![1,1,0,0,0,1,0]]

private theorem branch570570_sum_erase (i : Fin 7) (g : Fin 7 → F2) :
    (∑ j ∈ univ.erase i, g j) = ∑ j, if j = i then 0 else g j := by
  calc
    _ = ∑ j ∈ univ.erase i, if j = i then 0 else g j := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [(Finset.mem_erase.mp hj).1]
    _ = (∑ j ∈ univ.erase i, if j = i then 0 else g j) +
      (if i = i then 0 else g i) := by simp
    _ = _ := Finset.sum_erase_add _ _ (Finset.mem_univ i)

private theorem branch570570_external_entry (j : Fin 7) :
    externalEntry branch570570Primes 17 j = branch570570ExternalRow j := by
  unfold externalEntry
  rw [branch570570_primeProd]
  fin_cases j <;>
    norm_num [branch570570Primes, branch570570ExternalRow, charBit] <;> decide

/-- Raw character bits are certified separately before computing the diagonal
sums, so the latter are just arithmetic over the two-element field. -/
private def branch570570RawChars : Fin 7 → Fin 7 → F2 :=
  ![![0,0,0,0,0,0,0],
    ![1,0,1,0,1,0,0],
    ![1,1,0,1,0,1,0],
    ![0,1,1,0,0,1,1],
    ![1,0,0,1,0,1,1],
    ![1,0,1,1,1,0,1],
    ![1,1,0,0,0,1,0]]

private theorem branch570570_raw_char (i j : Fin 7) :
    charBit (branch570570Primes i) (branch570570Primes j : ℤ) =
      branch570570RawChars i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [branch570570Primes, branch570570RawChars, charBit] <;> decide

private theorem branch570570_sum_fin7 (g : Fin 7 → F2) :
    (∑ j, g j) = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + g 6))))) := by
  simp [Fin.sum_univ_succ] <;> rfl

set_option maxHeartbeats 3000000 in
private theorem branch570570_internal_entry (i j : Fin 7) :
    internalEntry branch570570Primes i j = branch570570InternalRows i j := by
  unfold internalEntry
  simp only [internalDiag, branch570570_raw_char, branch570570_sum_erase,
    branch570570_sum_fin7]
  fin_cases i <;> fin_cases j <;>
    norm_num [branch570570Primes, branch570570InternalRows, branch570570RawChars, charBit] <;> decide

private theorem branch570570_filter_mem :
    17 ∈ highTwoAdicComplement branch570570Primes {17} 3 := by
  rw [mem_highTwoAdicComplement]
  norm_num [normOneOrder, branch570570_primeProd] <;> decide

/-- Trivial kernel for the actual filtered character matrix at s = 3. -/
theorem branch570570_trivial_kernel (w : Fin 7 → F2)
    (hw : (combinedMatrix branch570570Primes
      (highTwoAdicComplement branch570570Primes {17} 3)) *ᵥ w = 0) : w = 0 := by
  have he := congrFun hw (Sum.inl ⟨17, branch570570_filter_mem⟩)
  change (∑ j, externalEntry branch570570Primes 17 j * w j) = 0 at he
  have h0 : w 1 + w 2 + w 3 + w 4 = 0 := by
    simpa [branch570570_external_entry, branch570570ExternalRow,
      Fin.sum_univ_succ, add_assoc] using he
  have hi (i : Fin 7) : (∑ j, branch570570InternalRows i j * w j) = 0 := by
    have h := congrFun hw (Sum.inr i)
    change (∑ j, internalEntry branch570570Primes i j * w j) = 0 at h
    simpa only [branch570570_internal_entry] using h
  have h1 : w 0 + w 2 + w 4 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 1
  have h2 : w 0 + w 1 + w 3 + w 5 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 2
  have h3 : w 1 + w 2 + w 3 + w 5 + w 6 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 3
  have h4 : w 0 + w 3 + w 4 + w 5 + w 6 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 4
  have h5 : w 0 + w 2 + w 3 + w 4 + w 5 + w 6 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 5
  have h6 : w 0 + w 1 + w 5 = 0 := by
    simpa [branch570570InternalRows, Fin.sum_univ_succ, add_assoc] using hi 6
  funext j
  fin_cases j
  · change w 0 = 0
    linear_combination -h0 + 2*h1 + h2 + h3 + h4 - 2*h5 - h6
  · change w 1 = 0
    linear_combination h1 + h3 + h4 - 2*h5
  · change w 2 = 0
    linear_combination -h4 + h5
  · change w 3 = 0
    linear_combination h2 - h6
  · change w 4 = 0
    linear_combination h0 - h1 - h2 - h3 + h5 + h6
  · change w 5 = 0
    linear_combination h0 - 3*h1 - h2 - 2*h3 - 2*h4 + 4*h5 + 2*h6
  · change w 6 = 0
    linear_combination -h0 + 2*h1 + 2*h3 + 2*h4 - 3*h5 - h6

/-- D=P₈/17, Q={17}. No positive index simultaneously has the required
prime 17 and odd external smoothness. The fundamental solution is not
computed, and its parity follows from D modulo 4. -/
theorem no_prime_complete_branch_570570 :
    ∀ {f : Pell.Solution₁ (570570 : ℤ)}, Pell.IsFundamental f →
      ¬ ∃ n : ℕ, 0 < n ∧ (17 : ℤ) ∣ (f^n).y ∧
        IndexBounds.OddExternalSmooth 570570 (f^n).y {17} := by
  rw [← branch570570_primeProd]
  intro f hf
  have hp : ∀ i, (branch570570Primes i).Prime := by
    intro i
    fin_cases i <;> norm_num [branch570570Primes]
  have hinj : Function.Injective branch570570Primes := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [branch570570Primes]
  have hQ : ∀ q ∈ ({17} : Finset ℕ), q.Prime := by
    intro q hq
    have hq' := Finset.mem_singleton.mp hq
    subst q
    norm_num
  have hdisj : ∀ q ∈ ({17} : Finset ℕ), ∀ i, q ≠ branch570570Primes i := by
    intro q hq i
    have hq' := Finset.mem_singleton.mp hq
    subst q
    fin_cases i <;> norm_num [branch570570Primes]
  have hD : primeProd univ branch570570Primes % 4 ≠ 3 := by
    norm_num [branch570570_primeProd]
  have hbig : ({17} : Finset ℕ).card < 3 := by decide
  simpa using
    (no_prime_complete_branch_of_filtered_kernel_mod_four branch570570Primes {17} 3
      hp hinj hQ hdisj branch570570_trivial_kernel hf hD hbig)

#print axioms odd_x_of_mod_four_ne_three
#print axioms no_prime_complete_branch_of_filtered_kernel_mod_four
#print axioms branch570570_primeProd
#print axioms branch570570_trivial_kernel
#print axioms no_prime_complete_branch_570570

end PrimeComplete.Track2
