import PrimeComplete.A118478Certificate.Block51Chunk3808
import PrimeComplete.A118478Certificate.Block51Chunk3809
import PrimeComplete.A118478Certificate.Block51Chunk3810
import PrimeComplete.A118478Certificate.Block51Chunk3811
import PrimeComplete.A118478Certificate.Block51Chunk3812
import PrimeComplete.A118478Certificate.Block51Chunk3813
import PrimeComplete.A118478Certificate.Block51Chunk3814
import PrimeComplete.A118478Certificate.Block51Chunk3815

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0476 : IndexChecks block51Primes (2^183) block51Pre block51Post 7616 7632 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7616 (7616+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3808
  · exact block51_chunk3809
  · exact block51_chunk3810
  · exact block51_chunk3811
  · exact block51_chunk3812
  · exact block51_chunk3813
  · exact block51_chunk3814
  · exact block51_chunk3815

end PrimeComplete.A118478Certificate.ThresholdTree
