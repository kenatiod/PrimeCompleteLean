import PrimeComplete.A118478Certificate.Block51Chunk0336
import PrimeComplete.A118478Certificate.Block51Chunk0337
import PrimeComplete.A118478Certificate.Block51Chunk0338
import PrimeComplete.A118478Certificate.Block51Chunk0339
import PrimeComplete.A118478Certificate.Block51Chunk0340
import PrimeComplete.A118478Certificate.Block51Chunk0341
import PrimeComplete.A118478Certificate.Block51Chunk0342
import PrimeComplete.A118478Certificate.Block51Chunk0343

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0042 : IndexChecks block51Primes (2^183) block51Pre block51Post 672 688 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 672 (672+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0336
  · exact block51_chunk0337
  · exact block51_chunk0338
  · exact block51_chunk0339
  · exact block51_chunk0340
  · exact block51_chunk0341
  · exact block51_chunk0342
  · exact block51_chunk0343

end PrimeComplete.A118478Certificate.ThresholdTree
