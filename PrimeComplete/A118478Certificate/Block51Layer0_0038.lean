import PrimeComplete.A118478Certificate.Block51Chunk0304
import PrimeComplete.A118478Certificate.Block51Chunk0305
import PrimeComplete.A118478Certificate.Block51Chunk0306
import PrimeComplete.A118478Certificate.Block51Chunk0307
import PrimeComplete.A118478Certificate.Block51Chunk0308
import PrimeComplete.A118478Certificate.Block51Chunk0309
import PrimeComplete.A118478Certificate.Block51Chunk0310
import PrimeComplete.A118478Certificate.Block51Chunk0311

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0038 : IndexChecks block51Primes (2^183) block51Pre block51Post 608 624 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 608 (608+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0304
  · exact block51_chunk0305
  · exact block51_chunk0306
  · exact block51_chunk0307
  · exact block51_chunk0308
  · exact block51_chunk0309
  · exact block51_chunk0310
  · exact block51_chunk0311

end PrimeComplete.A118478Certificate.ThresholdTree
