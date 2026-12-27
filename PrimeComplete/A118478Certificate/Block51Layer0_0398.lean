import PrimeComplete.A118478Certificate.Block51Chunk3184
import PrimeComplete.A118478Certificate.Block51Chunk3185
import PrimeComplete.A118478Certificate.Block51Chunk3186
import PrimeComplete.A118478Certificate.Block51Chunk3187
import PrimeComplete.A118478Certificate.Block51Chunk3188
import PrimeComplete.A118478Certificate.Block51Chunk3189
import PrimeComplete.A118478Certificate.Block51Chunk3190
import PrimeComplete.A118478Certificate.Block51Chunk3191

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0398 : IndexChecks block51Primes (2^183) block51Pre block51Post 6368 6384 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6368 (6368+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3184
  · exact block51_chunk3185
  · exact block51_chunk3186
  · exact block51_chunk3187
  · exact block51_chunk3188
  · exact block51_chunk3189
  · exact block51_chunk3190
  · exact block51_chunk3191

end PrimeComplete.A118478Certificate.ThresholdTree
