import PrimeComplete.A118478Certificate.ThresholdIndexed

namespace PrimeComplete.A118478Certificate.ThresholdTree

def block22Primes : List ℕ := [79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
def block22Steps : List Step := [⟨79,0,1⟩,⟨73,949,4819⟩,⟨71,178778,230680⟩,⟨67,4094571,23339049⟩,⟨61,1015043904,658406856⟩,⟨59,26775212145,71958382637⟩,⟨53,1875938300840,3356942222554⟩,⟨47,198849459888935,47095924710537⟩,⟨43,2213508461395240,8362143076382014⟩,⟨41,137483469991104290,296118243057763084⟩,⟨37,15609661669759225429,433601713048867373⟩,⟨31,48129790148424278404,449211374718626598428⟩,⟨29,2984046989202305260987,11438846791942170167113⟩]
def block22Pre : List Step := block22Steps.take 2
def block22Post : List Step := block22Steps.drop 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block22_support : ∀ p ∈ block22Primes, p ∈ primeSupport 22 := by
  have hc : Nat.count Nat.Prime 83 = 22 := by decide
  have hn : Nat.nth Nat.Prime 22 = 83 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [block22Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem block22_pre_valid : valid block22Primes 1 block22Pre = true := by decide +kernel
theorem block22_post_valid : valid block22Primes (cutModulus 1 block22Pre) block22Post = true := by decide +kernel
theorem block22_depth : 2^block22Pre.length = 4 := by decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
