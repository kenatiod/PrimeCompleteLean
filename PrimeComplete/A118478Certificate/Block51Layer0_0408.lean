import PrimeComplete.A118478Certificate.Block51Chunk3264
import PrimeComplete.A118478Certificate.Block51Chunk3265
import PrimeComplete.A118478Certificate.Block51Chunk3266
import PrimeComplete.A118478Certificate.Block51Chunk3267
import PrimeComplete.A118478Certificate.Block51Chunk3268
import PrimeComplete.A118478Certificate.Block51Chunk3269
import PrimeComplete.A118478Certificate.Block51Chunk3270
import PrimeComplete.A118478Certificate.Block51Chunk3271

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0408 : IndexChecks block51Primes (2^183) block51Pre block51Post 6528 6544 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6528 (6528+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3264
  · exact block51_chunk3265
  · exact block51_chunk3266
  · exact block51_chunk3267
  · exact block51_chunk3268
  · exact block51_chunk3269
  · exact block51_chunk3270
  · exact block51_chunk3271

end PrimeComplete.A118478Certificate.ThresholdTree
