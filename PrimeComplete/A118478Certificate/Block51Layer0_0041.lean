import PrimeComplete.A118478Certificate.Block51Chunk0328
import PrimeComplete.A118478Certificate.Block51Chunk0329
import PrimeComplete.A118478Certificate.Block51Chunk0330
import PrimeComplete.A118478Certificate.Block51Chunk0331
import PrimeComplete.A118478Certificate.Block51Chunk0332
import PrimeComplete.A118478Certificate.Block51Chunk0333
import PrimeComplete.A118478Certificate.Block51Chunk0334
import PrimeComplete.A118478Certificate.Block51Chunk0335

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0041 : IndexChecks block51Primes (2^183) block51Pre block51Post 656 672 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 656 (656+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0328
  · exact block51_chunk0329
  · exact block51_chunk0330
  · exact block51_chunk0331
  · exact block51_chunk0332
  · exact block51_chunk0333
  · exact block51_chunk0334
  · exact block51_chunk0335

end PrimeComplete.A118478Certificate.ThresholdTree
