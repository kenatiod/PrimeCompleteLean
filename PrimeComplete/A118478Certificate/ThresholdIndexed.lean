import PrimeComplete.A118478Certificate.ThresholdCut

/-! Indexed cuts: use the most significant branch bit first. A chunk
computes its own residue in linear time in prefix depth, with no
materialization of the exponentially large frontier list. -/

namespace PrimeComplete.A118478Certificate.ThresholdTree

def frontierAt (M a : ℕ) : List Step → ℕ → ℕ
  | [], _ => a
  | s::ss, i =>
    if i < 2^ss.length then
      frontierAt (M*s.p) (lift M a s 0) ss i
    else
      frontierAt (M*s.p) (lift M a s (s.p-1)) ss (i-2^ss.length)

theorem mem_frontier_iff_index (M a b : ℕ) (ss : List Step) :
    b ∈ frontier M a ss ↔
      ∃ i : ℕ, i < 2^ss.length ∧ b = frontierAt M a ss i := by
  induction ss generalizing M a with
  | nil =>
    simp [frontier, frontierAt]
  | cons s ss ih =>
    simp only [frontier, List.mem_append, ih, List.length_cons, pow_succ]
    constructor
    · rintro (⟨i,hi,he⟩ | ⟨i,hi,he⟩)
      · refine ⟨i, by omega, ?_⟩
        simpa [frontierAt, hi] using he
      · refine ⟨2^ss.length+i, by omega, ?_⟩
        have hn : ¬ 2^ss.length+i < 2^ss.length := by omega
        have hs : 2^ss.length+i-2^ss.length = i := by omega
        simpa [frontierAt, hn, hs] using he
    · rintro ⟨i,hi,he⟩
      by_cases h : i < 2^ss.length
      · exact Or.inl ⟨i,h,by simpa [frontierAt,h] using he⟩
      · exact Or.inr ⟨i-2^ss.length,by omega,by simpa [frontierAt,h] using he⟩

theorem indexed_cut_exclusion {r T : ℕ} {ps : List ℕ} {pre post : List Step}
    (hps : ∀ p ∈ ps, p ∈ primeSupport r)
    (hv : valid ps 1 pre = true)
    (hv' : valid ps (cutModulus 1 pre) post = true)
    (h : ∀ i : ℕ, i < 2^pre.length →
      check ps T (cutModulus 1 pre) (frontierAt 1 0 pre i) post = true) :
    T < A118478 r := by
  apply cut_exclusion hps hv hv'
  intro b hb
  obtain ⟨i,hi,rfl⟩ := (mem_frontier_iff_index 1 0 b pre).mp hb
  exact h i hi

/-- A half-open interval of chunk indices. Separate modules can prove
disjoint intervals without constructing a frontier list. -/
def IndexChecks (ps : List ℕ) (T : ℕ) (pre post : List Step)
    (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi →
    check ps T (cutModulus 1 pre) (frontierAt 1 0 pre i) post = true

theorem indexChecks_append {ps : List ℕ} {T lo mid hi : ℕ} {pre post : List Step}
    (hl : IndexChecks ps T pre post lo mid)
    (hr : IndexChecks ps T pre post mid hi) :
    IndexChecks ps T pre post lo hi := by
  intro i hlo hhi
  by_cases h : i < mid
  · exact hl i hlo h
  · exact hr i (by omega) hhi

theorem indexChecks_singleton {ps : List ℕ} {T i : ℕ} {pre post : List Step}
    (h : check ps T (cutModulus 1 pre) (frontierAt 1 0 pre i) post = true) :
    IndexChecks ps T pre post i (i+1) := by
  intro j hlo hhi
  have he : j = i := by omega
  simpa [he] using h

theorem indexed_range_exclusion {r T : ℕ} {ps : List ℕ} {pre post : List Step}
    (hps : ∀ p ∈ ps, p ∈ primeSupport r)
    (hv : valid ps 1 pre = true)
    (hv' : valid ps (cutModulus 1 pre) post = true)
    (h : IndexChecks ps T pre post 0 (2^pre.length)) :
    T < A118478 r :=
  indexed_cut_exclusion hps hv hv' (fun i hi => h i (Nat.zero_le i) hi)

end PrimeComplete.A118478Certificate.ThresholdTree
