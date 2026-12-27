import PrimeComplete.A118478Certificate.ThresholdWitnessList

/-! Exact arithmetic certificate for order 15, independently generated
and cross-checked against Claude's descending-prime CRT traversal. -/
namespace PrimeComplete.A118478Certificate.ThresholdTree

def r13Order15Primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def r13Order15Steps : List Step := [⟨47,0,1⟩,⟨43,1505,517⟩,⟨41,34358,48504⟩,⟨37,165723,2900135⟩,⟨31,39856142,55185426⟩,⟨29,1140498805,1615706639⟩,⟨23,52367903418,11024821772⟩,⟨19,126785450379,1077676328213⟩,⟨17,12044617785911,8431232450137⟩]
def r13Order15Witnesses : List ℕ := []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order15_nextPrime : Nat.nth Nat.Prime 15 = 53 := by
  have hc : Nat.count Nat.Prime 53 = 15 := by decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order15_support : ∀ p ∈ r13Order15Primes, p ∈ primeSupport 15 := by
  intro p hp
  rw [mem_primeSupport, r13Order15_nextPrime]
  simp [r13Order15Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order15_valid : valid r13Order15Primes 1 r13Order15Steps = true := by
  decide +kernel

theorem r13Order15_modulus : cutModulus 1 r13Order15Steps = 20475850236047 := by
  decide +kernel

theorem r13Order15_leaves : (frontier 1 0 r13Order15Steps).length = 512 := by
  rw [frontier_length]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order15_check : check r13Order15Primes (2^44) 1 0 r13Order15Steps = true := by
  decide +kernel

theorem r13Order15_allocation_exclusion : (2 : ℕ)^44 < A118478 15 :=
  exclusion_of_check r13Order15_support r13Order15_valid r13Order15_check

theorem r13Order15_exclusion : ∀ m : ℕ, primeComplete 15 m → (2 : ℕ)^44 < m := by
  intro m hm
  exact r13Order15_allocation_exclusion.trans_le (primeComplete_squeeze hm).1

end PrimeComplete.A118478Certificate.ThresholdTree
