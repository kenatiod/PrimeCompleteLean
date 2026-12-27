import PrimeComplete.A118478Certificate.Block51Chunk3152
import PrimeComplete.A118478Certificate.Block51Chunk3153
import PrimeComplete.A118478Certificate.Block51Chunk3154
import PrimeComplete.A118478Certificate.Block51Chunk3155
import PrimeComplete.A118478Certificate.Block51Chunk3156
import PrimeComplete.A118478Certificate.Block51Chunk3157
import PrimeComplete.A118478Certificate.Block51Chunk3158
import PrimeComplete.A118478Certificate.Block51Chunk3159

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0394 : IndexChecks block51Primes (2^183) block51Pre block51Post 6304 6320 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6304 (6304+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3152
  · exact block51_chunk3153
  · exact block51_chunk3154
  · exact block51_chunk3155
  · exact block51_chunk3156
  · exact block51_chunk3157
  · exact block51_chunk3158
  · exact block51_chunk3159

end PrimeComplete.A118478Certificate.ThresholdTree
