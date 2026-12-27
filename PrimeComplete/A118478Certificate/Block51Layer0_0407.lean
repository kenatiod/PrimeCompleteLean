import PrimeComplete.A118478Certificate.Block51Chunk3256
import PrimeComplete.A118478Certificate.Block51Chunk3257
import PrimeComplete.A118478Certificate.Block51Chunk3258
import PrimeComplete.A118478Certificate.Block51Chunk3259
import PrimeComplete.A118478Certificate.Block51Chunk3260
import PrimeComplete.A118478Certificate.Block51Chunk3261
import PrimeComplete.A118478Certificate.Block51Chunk3262
import PrimeComplete.A118478Certificate.Block51Chunk3263

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0407 : IndexChecks block51Primes (2^183) block51Pre block51Post 6512 6528 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6512 (6512+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3256
  · exact block51_chunk3257
  · exact block51_chunk3258
  · exact block51_chunk3259
  · exact block51_chunk3260
  · exact block51_chunk3261
  · exact block51_chunk3262
  · exact block51_chunk3263

end PrimeComplete.A118478Certificate.ThresholdTree
