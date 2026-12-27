import PrimeComplete.A118478Certificate.Block51Chunk3832
import PrimeComplete.A118478Certificate.Block51Chunk3833
import PrimeComplete.A118478Certificate.Block51Chunk3834
import PrimeComplete.A118478Certificate.Block51Chunk3835
import PrimeComplete.A118478Certificate.Block51Chunk3836
import PrimeComplete.A118478Certificate.Block51Chunk3837
import PrimeComplete.A118478Certificate.Block51Chunk3838
import PrimeComplete.A118478Certificate.Block51Chunk3839

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0479 : IndexChecks block51Primes (2^183) block51Pre block51Post 7664 7680 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7664 (7664+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3832
  · exact block51_chunk3833
  · exact block51_chunk3834
  · exact block51_chunk3835
  · exact block51_chunk3836
  · exact block51_chunk3837
  · exact block51_chunk3838
  · exact block51_chunk3839

end PrimeComplete.A118478Certificate.ThresholdTree
