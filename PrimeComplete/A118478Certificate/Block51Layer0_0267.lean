import PrimeComplete.A118478Certificate.Block51Chunk2136
import PrimeComplete.A118478Certificate.Block51Chunk2137
import PrimeComplete.A118478Certificate.Block51Chunk2138
import PrimeComplete.A118478Certificate.Block51Chunk2139
import PrimeComplete.A118478Certificate.Block51Chunk2140
import PrimeComplete.A118478Certificate.Block51Chunk2141
import PrimeComplete.A118478Certificate.Block51Chunk2142
import PrimeComplete.A118478Certificate.Block51Chunk2143

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0267 : IndexChecks block51Primes (2^183) block51Pre block51Post 4272 4288 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4272 (4272+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2136
  · exact block51_chunk2137
  · exact block51_chunk2138
  · exact block51_chunk2139
  · exact block51_chunk2140
  · exact block51_chunk2141
  · exact block51_chunk2142
  · exact block51_chunk2143

end PrimeComplete.A118478Certificate.ThresholdTree
