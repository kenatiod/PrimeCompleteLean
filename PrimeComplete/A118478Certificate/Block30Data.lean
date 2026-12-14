import PrimeComplete.A118478Certificate.ThresholdUniform

namespace PrimeComplete.A118478Certificate.ThresholdTree

def block30Primes : List ℕ := [113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
def block30Steps : List Step := [⟨113,0,1⟩,⟨109,3052,9266⟩,⟨107,1207067,110853⟩,⟨103,3953758,131791900⟩,⟨101,4343861025,9366450333⟩,⟨97,795198058707,534702142923⟩,⟨89,31917604839097,86443513105885⟩,⟨83,1301972297394792,8522000492038632⟩,⟨79,559966448997705112,216127401367535306⟩,⟨73,13193595456209087090,43461255620453463352⟩,⟨71,1756300383376539063672,2266194043066502017640⟩,⟨67,140787304925506437845886,128719821646177314601952⟩,⟨61,1617042759430102514687023,14822891961442606384631035⟩,⟨59,526077911067926684778177825,443878237463563140281587539⟩,⟨53,37828289792728103177330849158,13579386079440857550836715082⟩,⟨47,2159122386631096350583037698039,257038379360844803640837821195⟩,⟨43,57987858383806587701373012461593,45907054553846881930253634865427⟩,⟨41,311684738812960408894879941981058,3948006691630831846001812598426722⟩]
def block30Pre : List Step := block30Steps.take 6
def block30Post : List Step := block30Steps.drop 6

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block30_support : ∀ p ∈ block30Primes, p ∈ primeSupport 30 := by
  have hc : Nat.count Nat.Prime 127 = 30 := by decide
  have hn : Nat.nth Nat.Prime 30 = 127 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [block30Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem block30_pre_valid : valid block30Primes 1 block30Pre = true := by decide +kernel
theorem block30_post_valid : valid block30Primes (cutModulus 1 block30Pre) block30Post = true := by decide +kernel
theorem block30_depth : 2^block30Pre.length = 64 := by decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
