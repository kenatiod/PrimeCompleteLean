import PrimeComplete.A118478Certificate.ThresholdUniform

namespace PrimeComplete.A118478Certificate.ThresholdTree

def block27Primes : List ℕ := [103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2]
def block27Steps : List Step := [⟨103,0,1⟩,⟨101,5151,5253⟩,⟨97,41613,967479⟩,⟨89,79718190,10090910⟩,⟨83,7184727921,269427297⟩,⟨79,342891139983,245987122161⟩,⟨73,27677278320722,15310834815718⟩,⟨71,1289643394093171,1762512638593999⟩,⟨67,30521560326871691,173972893863168633⟩,⟨61,4703372446370927430,7770789259221532274⟩,⟨59,386699012873366250794,349276527756588871684⟩,⟨53,17663412975118922939449,21343290678268698551833⟩,⟨47,1560268146135504859651241,273046925573713350438967⟩,⟨43,54999452151276546302706211,23833095932219836731172691⟩,⟨41,315330192333985532135515605,2916804279089366172253519337⟩]
def block27Pre : List Step := block27Steps.take 5
def block27Post : List Step := block27Steps.drop 5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block27_support : ∀ p ∈ block27Primes, p ∈ primeSupport 27 := by
  have hc : Nat.count Nat.Prime 107 = 27 := by decide
  have hn : Nat.nth Nat.Prime 27 = 107 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [block27Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem block27_pre_valid : valid block27Primes 1 block27Pre = true := by decide +kernel
theorem block27_post_valid : valid block27Primes (cutModulus 1 block27Pre) block27Post = true := by decide +kernel
theorem block27_depth : 2^block27Pre.length = 32 := by decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
