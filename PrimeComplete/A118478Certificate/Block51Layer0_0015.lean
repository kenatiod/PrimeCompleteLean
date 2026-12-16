import PrimeComplete.A118478Certificate.Block51Chunk0120
import PrimeComplete.A118478Certificate.Block51Chunk0121
import PrimeComplete.A118478Certificate.Block51Chunk0122
import PrimeComplete.A118478Certificate.Block51Chunk0123
import PrimeComplete.A118478Certificate.Block51Chunk0124
import PrimeComplete.A118478Certificate.Block51Chunk0125
import PrimeComplete.A118478Certificate.Block51Chunk0126
import PrimeComplete.A118478Certificate.Block51Chunk0127

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0015 : IndexChecks block51Primes (2^183) block51Pre block51Post 240 256 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 240 (240+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0120
  · exact block51_chunk0121
  · exact block51_chunk0122
  · exact block51_chunk0123
  · exact block51_chunk0124
  · exact block51_chunk0125
  · exact block51_chunk0126
  · exact block51_chunk0127

end PrimeComplete.A118478Certificate.ThresholdTree
