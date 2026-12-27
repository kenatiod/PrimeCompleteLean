import PrimeComplete.A118478Certificate.ThresholdWitnessList

/-! Exact arithmetic certificate for order 14, independently generated
and cross-checked against Claude's descending-prime CRT traversal. -/
namespace PrimeComplete.A118478Certificate.ThresholdTree

def r13Order14Primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43]
def r13Order14Steps : List Step := [⟨43,0,1⟩,⟨41,861,903⟩,⟨37,35261,29971⟩,⟨31,1435083,587079⟩,⟨29,26288094,32354576⟩,⟨23,1114210712,234570676⟩,⟨19,24278064967,1348781387⟩,⟨17,281895309884,153761078118⟩,⟨13,1742625552005,3920907492009⟩]
def r13Order14Witnesses : List ℕ := [19540397]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order14_nextPrime : Nat.nth Nat.Prime 14 = 47 := by
  have hc : Nat.count Nat.Prime 47 = 14 := by decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order14_support : ∀ p ∈ r13Order14Primes, p ∈ primeSupport 14 := by
  intro p hp
  rw [mem_primeSupport, r13Order14_nextPrime]
  simp [r13Order14Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order14_valid : valid r13Order14Primes 1 r13Order14Steps = true := by
  decide +kernel

theorem r13Order14_modulus : cutModulus 1 r13Order14Steps = 5663533044013 := by
  decide +kernel

theorem r13Order14_leaves : (frontier 1 0 r13Order14Steps).length = 512 := by
  rw [frontier_length]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order14_witnesses :
    ∀ q ∈ r13Order14Witnesses, q.Prime ∧ q ∉ primeSupport 14 := by
  intro q hq
  simp [r13Order14Witnesses] at hq
  subst q
  rw [mem_primeSupport, r13Order14_nextPrime]
  norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order14_check : witnessListCheck r13Order14Primes (2^40)
    r13Order14Witnesses r13Order14Steps = true := by
  decide +kernel

theorem r13Order14_exclusion : ∀ m : ℕ, primeComplete 14 m → (2 : ℕ)^40 < m :=
  primeComplete_gt_of_witnessListCheck r13Order14_support r13Order14_witnesses
    r13Order14_valid r13Order14_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order14_omit_witness_0 :
    witnessListCheck r13Order14Primes (2^40) []
      r13Order14Steps = false := by
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
