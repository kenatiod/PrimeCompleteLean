import PrimeComplete.A118478Certificate.Block51Chunk2088
import PrimeComplete.A118478Certificate.Block51Chunk2089
import PrimeComplete.A118478Certificate.Block51Chunk2090
import PrimeComplete.A118478Certificate.Block51Chunk2091
import PrimeComplete.A118478Certificate.Block51Chunk2092
import PrimeComplete.A118478Certificate.Block51Chunk2093
import PrimeComplete.A118478Certificate.Block51Chunk2094
import PrimeComplete.A118478Certificate.Block51Chunk2095

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0261 : IndexChecks block51Primes (2^183) block51Pre block51Post 4176 4192 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4176 (4176+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2088
  · exact block51_chunk2089
  · exact block51_chunk2090
  · exact block51_chunk2091
  · exact block51_chunk2092
  · exact block51_chunk2093
  · exact block51_chunk2094
  · exact block51_chunk2095

end PrimeComplete.A118478Certificate.ThresholdTree
