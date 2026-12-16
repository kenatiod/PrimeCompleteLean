import PrimeComplete.A118478Certificate.Block51Chunk3248
import PrimeComplete.A118478Certificate.Block51Chunk3249
import PrimeComplete.A118478Certificate.Block51Chunk3250
import PrimeComplete.A118478Certificate.Block51Chunk3251
import PrimeComplete.A118478Certificate.Block51Chunk3252
import PrimeComplete.A118478Certificate.Block51Chunk3253
import PrimeComplete.A118478Certificate.Block51Chunk3254
import PrimeComplete.A118478Certificate.Block51Chunk3255

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0406 : IndexChecks block51Primes (2^183) block51Pre block51Post 6496 6512 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6496 (6496+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3248
  · exact block51_chunk3249
  · exact block51_chunk3250
  · exact block51_chunk3251
  · exact block51_chunk3252
  · exact block51_chunk3253
  · exact block51_chunk3254
  · exact block51_chunk3255

end PrimeComplete.A118478Certificate.ThresholdTree
