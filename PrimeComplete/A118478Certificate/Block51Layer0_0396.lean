import PrimeComplete.A118478Certificate.Block51Chunk3168
import PrimeComplete.A118478Certificate.Block51Chunk3169
import PrimeComplete.A118478Certificate.Block51Chunk3170
import PrimeComplete.A118478Certificate.Block51Chunk3171
import PrimeComplete.A118478Certificate.Block51Chunk3172
import PrimeComplete.A118478Certificate.Block51Chunk3173
import PrimeComplete.A118478Certificate.Block51Chunk3174
import PrimeComplete.A118478Certificate.Block51Chunk3175

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0396 : IndexChecks block51Primes (2^183) block51Pre block51Post 6336 6352 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6336 (6336+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3168
  · exact block51_chunk3169
  · exact block51_chunk3170
  · exact block51_chunk3171
  · exact block51_chunk3172
  · exact block51_chunk3173
  · exact block51_chunk3174
  · exact block51_chunk3175

end PrimeComplete.A118478Certificate.ThresholdTree
