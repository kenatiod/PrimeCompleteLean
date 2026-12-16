import PrimeComplete.A118478Certificate.Block51Chunk0192
import PrimeComplete.A118478Certificate.Block51Chunk0193
import PrimeComplete.A118478Certificate.Block51Chunk0194
import PrimeComplete.A118478Certificate.Block51Chunk0195
import PrimeComplete.A118478Certificate.Block51Chunk0196
import PrimeComplete.A118478Certificate.Block51Chunk0197
import PrimeComplete.A118478Certificate.Block51Chunk0198
import PrimeComplete.A118478Certificate.Block51Chunk0199

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0024 : IndexChecks block51Primes (2^183) block51Pre block51Post 384 400 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 384 (384+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0192
  · exact block51_chunk0193
  · exact block51_chunk0194
  · exact block51_chunk0195
  · exact block51_chunk0196
  · exact block51_chunk0197
  · exact block51_chunk0198
  · exact block51_chunk0199

end PrimeComplete.A118478Certificate.ThresholdTree
