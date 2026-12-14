import PrimeComplete.A118478Certificate.ThresholdUniform

namespace PrimeComplete.A118478Certificate.ThresholdTree

def block35Primes : List ℕ := [53,47,43,41,37,31,29,23,19,17,13,11,7,5,3,2,149,139,137,131,127,113,109,107,103,101,97,89,83,79,73,71,67,61,59]
def block35Steps : List Step := [⟨149,0,1⟩,⟨139,18626,2086⟩,⟨137,2008968,828440⟩,⟨131,252529224,119171094⟩,⟨127,7434006341,39771933919⟩,⟨113,1132942566217,4201328683051⟩,⟨109,53342712492671,528092853677433⟩,⟨107,32560391705525769,29653213874675253⟩,⟨103,933204083703015316,5474797291057689848⟩,⟨101,448560096233249361411,198648042617581860053⟩,⟨97,39479696469900704509244,23299492998629923972668⟩,⟨89,125558378937061256963823,5461789483762164677926257⟩,⟨83,251430653821465167070053556,212319218782570585525823002⟩,⟨79,12521246560308965320088667040,24114993375409859134985580964⟩,⟨73,2308083115950285940669677624190,366362399357188244550742480030⟩,⟨71,82907810974531699741833023230790,106977820612298967408816804168760⟩,⟨67,189885631586830667150649827399550,12532451684730824031942888608370234⟩,⟨61,12722337316317654699093538435769784,763340238979059281945612306146186980⟩,⟨59,18625501831089046479472940269966962313,27162190170338192782564704560368486705⟩]
def block35Pre : List Step := block35Steps.take 7
def block35Post : List Step := block35Steps.drop 7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem block35_support : ∀ p ∈ block35Primes, p ∈ primeSupport 35 := by
  have hc : Nat.count Nat.Prime 151 = 35 := by decide
  have hn : Nat.nth Nat.Prime 35 = 151 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  intro p hp
  rw [mem_primeSupport, hn]
  simp [block35Primes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem block35_pre_valid : valid block35Primes 1 block35Pre = true := by decide +kernel
theorem block35_post_valid : valid block35Primes (cutModulus 1 block35Pre) block35Post = true := by decide +kernel
theorem block35_depth : 2^block35Pre.length = 128 := by decide +kernel

end PrimeComplete.A118478Certificate.ThresholdTree
