import PrimeComplete.A118478Certificate.Block51Chunk2072
import PrimeComplete.A118478Certificate.Block51Chunk2073
import PrimeComplete.A118478Certificate.Block51Chunk2074
import PrimeComplete.A118478Certificate.Block51Chunk2075
import PrimeComplete.A118478Certificate.Block51Chunk2076
import PrimeComplete.A118478Certificate.Block51Chunk2077
import PrimeComplete.A118478Certificate.Block51Chunk2078
import PrimeComplete.A118478Certificate.Block51Chunk2079

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0259 : IndexChecks block51Primes (2^183) block51Pre block51Post 4144 4160 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4144 (4144+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2072
  · exact block51_chunk2073
  · exact block51_chunk2074
  · exact block51_chunk2075
  · exact block51_chunk2076
  · exact block51_chunk2077
  · exact block51_chunk2078
  · exact block51_chunk2079

end PrimeComplete.A118478Certificate.ThresholdTree
