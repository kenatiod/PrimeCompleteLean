import PrimeComplete.A118478Certificate.Block51Chunk3240
import PrimeComplete.A118478Certificate.Block51Chunk3241
import PrimeComplete.A118478Certificate.Block51Chunk3242
import PrimeComplete.A118478Certificate.Block51Chunk3243
import PrimeComplete.A118478Certificate.Block51Chunk3244
import PrimeComplete.A118478Certificate.Block51Chunk3245
import PrimeComplete.A118478Certificate.Block51Chunk3246
import PrimeComplete.A118478Certificate.Block51Chunk3247

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0405 : IndexChecks block51Primes (2^183) block51Pre block51Post 6480 6496 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6480 (6480+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3240
  · exact block51_chunk3241
  · exact block51_chunk3242
  · exact block51_chunk3243
  · exact block51_chunk3244
  · exact block51_chunk3245
  · exact block51_chunk3246
  · exact block51_chunk3247

end PrimeComplete.A118478Certificate.ThresholdTree
