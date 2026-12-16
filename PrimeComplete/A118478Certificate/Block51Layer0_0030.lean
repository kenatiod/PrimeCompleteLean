import PrimeComplete.A118478Certificate.Block51Chunk0240
import PrimeComplete.A118478Certificate.Block51Chunk0241
import PrimeComplete.A118478Certificate.Block51Chunk0242
import PrimeComplete.A118478Certificate.Block51Chunk0243
import PrimeComplete.A118478Certificate.Block51Chunk0244
import PrimeComplete.A118478Certificate.Block51Chunk0245
import PrimeComplete.A118478Certificate.Block51Chunk0246
import PrimeComplete.A118478Certificate.Block51Chunk0247

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0030 : IndexChecks block51Primes (2^183) block51Pre block51Post 480 496 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 480 (480+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0240
  · exact block51_chunk0241
  · exact block51_chunk0242
  · exact block51_chunk0243
  · exact block51_chunk0244
  · exact block51_chunk0245
  · exact block51_chunk0246
  · exact block51_chunk0247

end PrimeComplete.A118478Certificate.ThresholdTree
