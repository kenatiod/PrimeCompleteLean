import PrimeComplete.A118478Certificate.Block51Chunk0152
import PrimeComplete.A118478Certificate.Block51Chunk0153
import PrimeComplete.A118478Certificate.Block51Chunk0154
import PrimeComplete.A118478Certificate.Block51Chunk0155
import PrimeComplete.A118478Certificate.Block51Chunk0156
import PrimeComplete.A118478Certificate.Block51Chunk0157
import PrimeComplete.A118478Certificate.Block51Chunk0158
import PrimeComplete.A118478Certificate.Block51Chunk0159

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0019 : IndexChecks block51Primes (2^183) block51Pre block51Post 304 320 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 304 (304+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0152
  · exact block51_chunk0153
  · exact block51_chunk0154
  · exact block51_chunk0155
  · exact block51_chunk0156
  · exact block51_chunk0157
  · exact block51_chunk0158
  · exact block51_chunk0159

end PrimeComplete.A118478Certificate.ThresholdTree
