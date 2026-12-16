import PrimeComplete.A118478Certificate.Block51Chunk0224
import PrimeComplete.A118478Certificate.Block51Chunk0225
import PrimeComplete.A118478Certificate.Block51Chunk0226
import PrimeComplete.A118478Certificate.Block51Chunk0227
import PrimeComplete.A118478Certificate.Block51Chunk0228
import PrimeComplete.A118478Certificate.Block51Chunk0229
import PrimeComplete.A118478Certificate.Block51Chunk0230
import PrimeComplete.A118478Certificate.Block51Chunk0231

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0028 : IndexChecks block51Primes (2^183) block51Pre block51Post 448 464 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 448 (448+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0224
  · exact block51_chunk0225
  · exact block51_chunk0226
  · exact block51_chunk0227
  · exact block51_chunk0228
  · exact block51_chunk0229
  · exact block51_chunk0230
  · exact block51_chunk0231

end PrimeComplete.A118478Certificate.ThresholdTree
