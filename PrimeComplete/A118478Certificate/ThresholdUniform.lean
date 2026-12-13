import PrimeComplete.A118478Certificate.ThresholdIndexed

namespace PrimeComplete.A118478Certificate.ThresholdTree

/-- Uniform width intervals cover the full half-open range. -/
theorem indexChecks_uniform {ps : List ℕ} {T lo w : ℕ} {pre post : List Step}
    (n : ℕ)
    (h : ∀ j : ℕ, j < n →
      IndexChecks ps T pre post (lo+j*w) (lo+(j+1)*w)) :
    IndexChecks ps T pre post lo (lo+n*w) := by
  induction n with
  | zero =>
    intro i hlo hhi
    simp at hhi
    omega
  | succ n ih =>
    exact indexChecks_append (ih (fun j hj => h j (by omega))) (h n (by omega))

/-- Bounded Boolean evaluation, with no unbounded Nat decision procedure. -/
def checkIndexRange (ps : List ℕ) (T : ℕ) (pre post : List Step)
    (lo len : ℕ) : Bool :=
  (List.range len).all (fun j =>
    check ps T (cutModulus 1 pre) (frontierAt 1 0 pre (lo+j)) post)

theorem indexChecks_of_range {ps : List ℕ} {T lo len : ℕ} {pre post : List Step}
    (h : checkIndexRange ps T pre post lo len = true) :
    IndexChecks ps T pre post lo (lo+len) := by
  intro i hlo hhi
  have hj : i-lo ∈ List.range len := List.mem_range.mpr (by omega)
  unfold checkIndexRange at h
  have hh := List.all_eq_true.mp h (i-lo) hj
  have he : lo+(i-lo) = i := by omega
  simpa [he] using hh

end PrimeComplete.A118478Certificate.ThresholdTree
