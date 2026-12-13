import PrimeComplete.A118478Certificate.ThresholdUniform

namespace PrimeComplete.A118478Certificate.ThresholdTree

def block24Primes : List ℕ := [89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
def block24Steps : List Step := [⟨89,0,1⟩,⟨83,6142,1246⟩,⟨79,568800,14774⟩,⟨73,30929370,11671460⟩,⟨71,1448428187,1576230673⟩,⟨67,120986354361,81665789193⟩,⟨61,11551172182522,810608574212⟩,⟨59,259597395891394,469747668755854⟩,⟨53,33549872973773363,5105415452530729⟩,⟨47,1546211537052163641,270587018984128637⟩,⟨43,76305539353524275635,1816798556036292277⟩,⟨41,2890526502653741012708,312489351638242271644⟩,⟨37,64060317085839665687021,54451269522963715833967⟩,⟨31,2488743318784871011940728,1185115866088033815209870⟩,⟨29,77151042882331001370162538,29390873478983238617204776⟩]
def block24Pre : List Step := block24Steps.take 5
def block24Post : List Step := block24Steps.drop 5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block24_support : ∀ p ∈ block24Primes, p ∈ primeSupport 24 := by
  have hc : Nat.count Nat.Prime 97 = 24 := by decide
  have hn : Nat.nth Nat.Prime 24 = 97 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [block24Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem block24_pre_valid : valid block24Primes 1 block24Pre = true := by decide +kernel
theorem block24_post_valid : valid block24Primes (cutModulus 1 block24Pre) block24Post = true := by decide +kernel
theorem block24_depth : 2^block24Pre.length = 32 := by decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
