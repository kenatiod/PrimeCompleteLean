import PrimeComplete.A118478Certificate.Block51Chunk3032
import PrimeComplete.A118478Certificate.Block51Chunk3033
import PrimeComplete.A118478Certificate.Block51Chunk3034
import PrimeComplete.A118478Certificate.Block51Chunk3035
import PrimeComplete.A118478Certificate.Block51Chunk3036
import PrimeComplete.A118478Certificate.Block51Chunk3037
import PrimeComplete.A118478Certificate.Block51Chunk3038
import PrimeComplete.A118478Certificate.Block51Chunk3039

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0379 : IndexChecks block51Primes (2^183) block51Pre block51Post 6064 6080 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6064 (6064+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3032
  · exact block51_chunk3033
  · exact block51_chunk3034
  · exact block51_chunk3035
  · exact block51_chunk3036
  · exact block51_chunk3037
  · exact block51_chunk3038
  · exact block51_chunk3039

end PrimeComplete.A118478Certificate.ThresholdTree
