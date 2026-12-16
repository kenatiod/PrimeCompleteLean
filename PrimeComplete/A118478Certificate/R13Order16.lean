import PrimeComplete.A118478Certificate.ThresholdWitnessList

/-! Exact arithmetic certificate for order 16, independently generated
and cross-checked against Claude's descending-prime CRT traversal. -/
namespace PrimeComplete.A118478Certificate.ThresholdTree

def r13Order16Primes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def r13Order16Steps : List Step := [⟨53,0,1⟩,⟨47,2068,424⟩,⟨43,72240,34874⟩,⟨41,4177408,214226⟩,⟨37,61482863,101007559⟩,⟨31,324980843,4712222209⟩,⟨29,75558045766,70520842714⟩,⟨23,876473330875,2483341104143⟩,⟨19,30238329915154,33598144350170⟩,⟨17,319182371326616,766037691183876⟩]
def r13Order16Witnesses : List ℕ := [20759,2361066707,4649]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order16_nextPrime : Nat.nth Nat.Prime 16 = 59 := by
  have hc : Nat.count Nat.Prime 59 = 16 := by decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order16_support : ∀ p ∈ r13Order16Primes, p ∈ primeSupport 16 := by
  intro p hp
  rw [mem_primeSupport, r13Order16_nextPrime]
  simp [r13Order16Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order16_valid : valid r13Order16Primes 1 r13Order16Steps = true := by
  decide +kernel

theorem r13Order16_modulus : cutModulus 1 r13Order16Steps = 1085220062510491 := by
  decide +kernel

theorem r13Order16_leaves : (frontier 1 0 r13Order16Steps).length = 1024 := by
  rw [frontier_length]
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order16_witnesses :
    ∀ q ∈ r13Order16Witnesses, q.Prime ∧ q ∉ primeSupport 16 := by
  intro q hq
  simp [r13Order16Witnesses] at hq
  rcases hq with rfl | rfl | rfl
  all_goals rw [mem_primeSupport, r13Order16_nextPrime] <;> norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order16_check : witnessListCheck r13Order16Primes (2^49)
    r13Order16Witnesses r13Order16Steps = true := by
  decide +kernel

theorem r13Order16_exclusion : ∀ m : ℕ, primeComplete 16 m → (2 : ℕ)^49 < m :=
  primeComplete_gt_of_witnessListCheck r13Order16_support r13Order16_witnesses
    r13Order16_valid r13Order16_check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order16_omit_witness_0 :
    witnessListCheck r13Order16Primes (2^49) [2361066707,4649]
      r13Order16Steps = false := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order16_omit_witness_1 :
    witnessListCheck r13Order16Primes (2^49) [20759,4649]
      r13Order16Steps = false := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem r13Order16_omit_witness_2 :
    witnessListCheck r13Order16Primes (2^49) [20759,2361066707]
      r13Order16Steps = false := by
  decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
