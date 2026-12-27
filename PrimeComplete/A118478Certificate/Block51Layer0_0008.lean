import PrimeComplete.A118478Certificate.Block51Chunk0064
import PrimeComplete.A118478Certificate.Block51Chunk0065
import PrimeComplete.A118478Certificate.Block51Chunk0066
import PrimeComplete.A118478Certificate.Block51Chunk0067
import PrimeComplete.A118478Certificate.Block51Chunk0068
import PrimeComplete.A118478Certificate.Block51Chunk0069
import PrimeComplete.A118478Certificate.Block51Chunk0070
import PrimeComplete.A118478Certificate.Block51Chunk0071

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0008 : IndexChecks block51Primes (2^183) block51Pre block51Post 128 144 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 128 (128+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0064
  · exact block51_chunk0065
  · exact block51_chunk0066
  · exact block51_chunk0067
  · exact block51_chunk0068
  · exact block51_chunk0069
  · exact block51_chunk0070
  · exact block51_chunk0071

end PrimeComplete.A118478Certificate.ThresholdTree
