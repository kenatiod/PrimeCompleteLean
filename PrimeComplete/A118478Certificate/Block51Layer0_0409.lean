import PrimeComplete.A118478Certificate.Block51Chunk3272
import PrimeComplete.A118478Certificate.Block51Chunk3273
import PrimeComplete.A118478Certificate.Block51Chunk3274
import PrimeComplete.A118478Certificate.Block51Chunk3275
import PrimeComplete.A118478Certificate.Block51Chunk3276
import PrimeComplete.A118478Certificate.Block51Chunk3277
import PrimeComplete.A118478Certificate.Block51Chunk3278
import PrimeComplete.A118478Certificate.Block51Chunk3279

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0409 : IndexChecks block51Primes (2^183) block51Pre block51Post 6544 6560 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6544 (6544+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3272
  · exact block51_chunk3273
  · exact block51_chunk3274
  · exact block51_chunk3275
  · exact block51_chunk3276
  · exact block51_chunk3277
  · exact block51_chunk3278
  · exact block51_chunk3279

end PrimeComplete.A118478Certificate.ThresholdTree
