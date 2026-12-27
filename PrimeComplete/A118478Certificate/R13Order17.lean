import PrimeComplete.A118478Certificate.ThresholdWitnessList

/-! Exact arithmetic certificate for order 17, independently generated
and cross-checked against Claude's descending-prime CRT traversal. -/
namespace PrimeComplete.A118478Certificate.ThresholdTree

def r13Order17Primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
def r13Order17Steps : List Step := [⟨59,0,1⟩,⟨53,2597,531⟩,⟨47,46906,100064⟩,⟨43,3821195,2498473⟩,⟨41,56877004,202229344⟩,⟨37,1036425389,8550509451⟩,⟨31,191738696781,105456283229⟩,⟨29,4457924700136,4160729720126⟩,⟨23,34474617681045,163754433984959⟩,⟨19,2775206723324043,991145258330015⟩,⟨17,26364463871578400,37663519816540570⟩]
def r13Order17Witnesses : List ℕ := [139,163]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order17_nextPrime : Nat.nth Nat.Prime 17 = 61 := by
  have hc : Nat.count Nat.Prime 61 = 17 := by decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order17_support : ∀ p ∈ r13Order17Primes, p ∈ primeSupport 17 := by
  intro p hp
  rw [mem_primeSupport, r13Order17_nextPrime]
  simp [r13Order17Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order17_valid : valid r13Order17Primes 1 r13Order17Steps = true := by
  decide +kernel

theorem r13Order17_modulus : cutModulus 1 r13Order17Steps = 64027983688118969 := by
  decide +kernel

theorem r13Order17_leaves : (frontier 1 0 r13Order17Steps).length = 2048 := by
  rw [frontier_length]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order17_witnesses :
    ∀ q ∈ r13Order17Witnesses, q.Prime ∧ q ∉ primeSupport 17 := by
  intro q hq
  simp [r13Order17Witnesses] at hq
  rcases hq with rfl | rfl
  all_goals rw [mem_primeSupport, r13Order17_nextPrime] <;> norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order17_check : witnessListCheck r13Order17Primes (2^54)
    r13Order17Witnesses r13Order17Steps = true := by
  decide +kernel

theorem r13Order17_exclusion : ∀ m : ℕ, primeComplete 17 m → (2 : ℕ)^54 < m :=
  primeComplete_gt_of_witnessListCheck r13Order17_support r13Order17_witnesses
    r13Order17_valid r13Order17_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order17_omit_witness_0 :
    witnessListCheck r13Order17Primes (2^54) [163]
      r13Order17Steps = false := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order17_omit_witness_1 :
    witnessListCheck r13Order17Primes (2^54) [139]
      r13Order17Steps = false := by
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
