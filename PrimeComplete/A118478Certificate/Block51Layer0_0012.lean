import PrimeComplete.A118478Certificate.Block51Chunk0096
import PrimeComplete.A118478Certificate.Block51Chunk0097
import PrimeComplete.A118478Certificate.Block51Chunk0098
import PrimeComplete.A118478Certificate.Block51Chunk0099
import PrimeComplete.A118478Certificate.Block51Chunk0100
import PrimeComplete.A118478Certificate.Block51Chunk0101
import PrimeComplete.A118478Certificate.Block51Chunk0102
import PrimeComplete.A118478Certificate.Block51Chunk0103

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0012 : IndexChecks block51Primes (2^183) block51Pre block51Post 192 208 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 192 (192+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0096
  · exact block51_chunk0097
  · exact block51_chunk0098
  · exact block51_chunk0099
  · exact block51_chunk0100
  · exact block51_chunk0101
  · exact block51_chunk0102
  · exact block51_chunk0103

end PrimeComplete.A118478Certificate.ThresholdTree
