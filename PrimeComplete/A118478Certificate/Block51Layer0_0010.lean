import PrimeComplete.A118478Certificate.Block51Chunk0080
import PrimeComplete.A118478Certificate.Block51Chunk0081
import PrimeComplete.A118478Certificate.Block51Chunk0082
import PrimeComplete.A118478Certificate.Block51Chunk0083
import PrimeComplete.A118478Certificate.Block51Chunk0084
import PrimeComplete.A118478Certificate.Block51Chunk0085
import PrimeComplete.A118478Certificate.Block51Chunk0086
import PrimeComplete.A118478Certificate.Block51Chunk0087

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0010 : IndexChecks block51Primes (2^183) block51Pre block51Post 160 176 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 160 (160+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0080
  · exact block51_chunk0081
  · exact block51_chunk0082
  · exact block51_chunk0083
  · exact block51_chunk0084
  · exact block51_chunk0085
  · exact block51_chunk0086
  · exact block51_chunk0087

end PrimeComplete.A118478Certificate.ThresholdTree
