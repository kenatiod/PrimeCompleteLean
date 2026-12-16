import PrimeComplete.A118478Certificate.Block51Chunk0256
import PrimeComplete.A118478Certificate.Block51Chunk0257
import PrimeComplete.A118478Certificate.Block51Chunk0258
import PrimeComplete.A118478Certificate.Block51Chunk0259
import PrimeComplete.A118478Certificate.Block51Chunk0260
import PrimeComplete.A118478Certificate.Block51Chunk0261
import PrimeComplete.A118478Certificate.Block51Chunk0262
import PrimeComplete.A118478Certificate.Block51Chunk0263

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0032 : IndexChecks block51Primes (2^183) block51Pre block51Post 512 528 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 512 (512+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0256
  · exact block51_chunk0257
  · exact block51_chunk0258
  · exact block51_chunk0259
  · exact block51_chunk0260
  · exact block51_chunk0261
  · exact block51_chunk0262
  · exact block51_chunk0263

end PrimeComplete.A118478Certificate.ThresholdTree
