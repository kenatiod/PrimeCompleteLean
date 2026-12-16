import PrimeComplete.A118478Certificate.Block51Layer2_0000
import PrimeComplete.A118478Certificate.Block51Layer2_0001
import PrimeComplete.A118478Certificate.Block51Layer2_0002
import PrimeComplete.A118478Certificate.Block51Layer2_0003
import PrimeComplete.A118478Certificate.Block51Layer2_0004
import PrimeComplete.A118478Certificate.Block51Layer2_0005
import PrimeComplete.A118478Certificate.Block51Layer2_0006
import PrimeComplete.A118478Certificate.Block51Layer2_0007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_indexed : (2 : ℕ)^183 < A118478 51 := by
  apply indexed_range_exclusion block51_support block51_pre_valid block51_post_valid
  rw [block51_depth]
  change IndexChecks block51Primes (2^183) block51Pre block51Post 0 (0+8*1024)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_layer2_0000
  · exact block51_layer2_0001
  · exact block51_layer2_0002
  · exact block51_layer2_0003
  · exact block51_layer2_0004
  · exact block51_layer2_0005
  · exact block51_layer2_0006
  · exact block51_layer2_0007

end PrimeComplete.A118478Certificate.ThresholdTree
