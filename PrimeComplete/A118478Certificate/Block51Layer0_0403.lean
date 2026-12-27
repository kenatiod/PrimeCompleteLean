import PrimeComplete.A118478Certificate.Block51Chunk3224
import PrimeComplete.A118478Certificate.Block51Chunk3225
import PrimeComplete.A118478Certificate.Block51Chunk3226
import PrimeComplete.A118478Certificate.Block51Chunk3227
import PrimeComplete.A118478Certificate.Block51Chunk3228
import PrimeComplete.A118478Certificate.Block51Chunk3229
import PrimeComplete.A118478Certificate.Block51Chunk3230
import PrimeComplete.A118478Certificate.Block51Chunk3231

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0403 : IndexChecks block51Primes (2^183) block51Pre block51Post 6448 6464 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6448 (6448+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3224
  · exact block51_chunk3225
  · exact block51_chunk3226
  · exact block51_chunk3227
  · exact block51_chunk3228
  · exact block51_chunk3229
  · exact block51_chunk3230
  · exact block51_chunk3231

end PrimeComplete.A118478Certificate.ThresholdTree
