import PrimeComplete.A118478Certificate.Block51Chunk0264
import PrimeComplete.A118478Certificate.Block51Chunk0265
import PrimeComplete.A118478Certificate.Block51Chunk0266
import PrimeComplete.A118478Certificate.Block51Chunk0267
import PrimeComplete.A118478Certificate.Block51Chunk0268
import PrimeComplete.A118478Certificate.Block51Chunk0269
import PrimeComplete.A118478Certificate.Block51Chunk0270
import PrimeComplete.A118478Certificate.Block51Chunk0271

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0033 : IndexChecks block51Primes (2^183) block51Pre block51Post 528 544 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 528 (528+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0264
  · exact block51_chunk0265
  · exact block51_chunk0266
  · exact block51_chunk0267
  · exact block51_chunk0268
  · exact block51_chunk0269
  · exact block51_chunk0270
  · exact block51_chunk0271

end PrimeComplete.A118478Certificate.ThresholdTree
