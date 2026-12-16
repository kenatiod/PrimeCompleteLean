import PrimeComplete.A118478Certificate.Block51Chunk2032
import PrimeComplete.A118478Certificate.Block51Chunk2033
import PrimeComplete.A118478Certificate.Block51Chunk2034
import PrimeComplete.A118478Certificate.Block51Chunk2035
import PrimeComplete.A118478Certificate.Block51Chunk2036
import PrimeComplete.A118478Certificate.Block51Chunk2037
import PrimeComplete.A118478Certificate.Block51Chunk2038
import PrimeComplete.A118478Certificate.Block51Chunk2039

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0254 : IndexChecks block51Primes (2^183) block51Pre block51Post 4064 4080 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4064 (4064+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2032
  · exact block51_chunk2033
  · exact block51_chunk2034
  · exact block51_chunk2035
  · exact block51_chunk2036
  · exact block51_chunk2037
  · exact block51_chunk2038
  · exact block51_chunk2039

end PrimeComplete.A118478Certificate.ThresholdTree
