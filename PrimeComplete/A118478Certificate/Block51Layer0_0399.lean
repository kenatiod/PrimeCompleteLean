import PrimeComplete.A118478Certificate.Block51Chunk3192
import PrimeComplete.A118478Certificate.Block51Chunk3193
import PrimeComplete.A118478Certificate.Block51Chunk3194
import PrimeComplete.A118478Certificate.Block51Chunk3195
import PrimeComplete.A118478Certificate.Block51Chunk3196
import PrimeComplete.A118478Certificate.Block51Chunk3197
import PrimeComplete.A118478Certificate.Block51Chunk3198
import PrimeComplete.A118478Certificate.Block51Chunk3199

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0399 : IndexChecks block51Primes (2^183) block51Pre block51Post 6384 6400 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6384 (6384+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3192
  · exact block51_chunk3193
  · exact block51_chunk3194
  · exact block51_chunk3195
  · exact block51_chunk3196
  · exact block51_chunk3197
  · exact block51_chunk3198
  · exact block51_chunk3199

end PrimeComplete.A118478Certificate.ThresholdTree
