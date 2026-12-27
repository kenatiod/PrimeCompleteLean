import PrimeComplete.A118478Certificate.Block51Chunk0312
import PrimeComplete.A118478Certificate.Block51Chunk0313
import PrimeComplete.A118478Certificate.Block51Chunk0314
import PrimeComplete.A118478Certificate.Block51Chunk0315
import PrimeComplete.A118478Certificate.Block51Chunk0316
import PrimeComplete.A118478Certificate.Block51Chunk0317
import PrimeComplete.A118478Certificate.Block51Chunk0318
import PrimeComplete.A118478Certificate.Block51Chunk0319

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0039 : IndexChecks block51Primes (2^183) block51Pre block51Post 624 640 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 624 (624+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0312
  · exact block51_chunk0313
  · exact block51_chunk0314
  · exact block51_chunk0315
  · exact block51_chunk0316
  · exact block51_chunk0317
  · exact block51_chunk0318
  · exact block51_chunk0319

end PrimeComplete.A118478Certificate.ThresholdTree
