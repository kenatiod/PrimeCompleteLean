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

end PrimeComplete.Track2
