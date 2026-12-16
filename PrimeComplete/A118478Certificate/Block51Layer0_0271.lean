import PrimeComplete.A118478Certificate.Block51Chunk2168
import PrimeComplete.A118478Certificate.Block51Chunk2169
import PrimeComplete.A118478Certificate.Block51Chunk2170
import PrimeComplete.A118478Certificate.Block51Chunk2171
import PrimeComplete.A118478Certificate.Block51Chunk2172
import PrimeComplete.A118478Certificate.Block51Chunk2173
import PrimeComplete.A118478Certificate.Block51Chunk2174
import PrimeComplete.A118478Certificate.Block51Chunk2175

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0271 : IndexChecks block51Primes (2^183) block51Pre block51Post 4336 4352 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4336 (4336+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2168
  · exact block51_chunk2169
  · exact block51_chunk2170
  · exact block51_chunk2171
  · exact block51_chunk2172
  · exact block51_chunk2173
  · exact block51_chunk2174
  · exact block51_chunk2175

end PrimeComplete.A118478Certificate.ThresholdTree
