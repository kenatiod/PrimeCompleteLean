import PrimeComplete.A118478Certificate.ThresholdCutCore

namespace PrimeComplete.A118478Certificate.ThresholdTree

def block20Primes : List ℕ := [71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
def block20Steps : List Step := [⟨71,0,1⟩,⟨67,3551,1207⟩,⟨61,4758,285420⟩,⟨59,15959736,1160708⟩,⟨53,376649747,530733733⟩,⟨47,29036271329,13610752185⟩,⟨43,85294047027,1748527964033⟩,⟨41,42177906254358,33008796199062⟩,⟨37,375933512267096,2405974478509408⟩,⟨31,8345723972329510,77893423741742084⟩,⟨29,431195738570357966,2069739545137718232⟩,⟨23,7502805851124228592,50018705674161523940⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block20_support : ∀ p ∈ block20Primes, p ∈ primeSupport 20 := by
  have hc : Nat.count Nat.Prime 73 = 20 := by decide
  have hn : Nat.nth Nat.Prime 20 = 73 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [block20Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- First unpartitioned production pilot. Resource limits are deliberately
local. The theorem is an exact exclusion, not a timing assertion. -/
theorem block20_exclusion : (2 : ℕ)^65 < A118478 20 := by
  apply exclusion_of_check block20_support (ss := block20Steps)
  · decide +kernel
  · decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
