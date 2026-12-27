import PrimeComplete.A118478Certificate.Block51Chunk3328
import PrimeComplete.A118478Certificate.Block51Chunk3329
import PrimeComplete.A118478Certificate.Block51Chunk3330
import PrimeComplete.A118478Certificate.Block51Chunk3331
import PrimeComplete.A118478Certificate.Block51Chunk3332
import PrimeComplete.A118478Certificate.Block51Chunk3333
import PrimeComplete.A118478Certificate.Block51Chunk3334
import PrimeComplete.A118478Certificate.Block51Chunk3335

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0416 : IndexChecks block51Primes (2^183) block51Pre block51Post 6656 6672 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6656 (6656+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3328
  · exact block51_chunk3329
  · exact block51_chunk3330
  · exact block51_chunk3331
  · exact block51_chunk3332
  · exact block51_chunk3333
  · exact block51_chunk3334
  · exact block51_chunk3335

end PrimeComplete.A118478Certificate.ThresholdTree
