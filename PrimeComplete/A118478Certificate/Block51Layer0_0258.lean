import PrimeComplete.A118478Certificate.Block51Chunk2064
import PrimeComplete.A118478Certificate.Block51Chunk2065
import PrimeComplete.A118478Certificate.Block51Chunk2066
import PrimeComplete.A118478Certificate.Block51Chunk2067
import PrimeComplete.A118478Certificate.Block51Chunk2068
import PrimeComplete.A118478Certificate.Block51Chunk2069
import PrimeComplete.A118478Certificate.Block51Chunk2070
import PrimeComplete.A118478Certificate.Block51Chunk2071

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0258 : IndexChecks block51Primes (2^183) block51Pre block51Post 4128 4144 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4128 (4128+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2064
  · exact block51_chunk2065
  · exact block51_chunk2066
  · exact block51_chunk2067
  · exact block51_chunk2068
  · exact block51_chunk2069
  · exact block51_chunk2070
  · exact block51_chunk2071

end PrimeComplete.A118478Certificate.ThresholdTree
