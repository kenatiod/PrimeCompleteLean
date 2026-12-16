import PrimeComplete.A118478Certificate.Block51Chunk2152
import PrimeComplete.A118478Certificate.Block51Chunk2153
import PrimeComplete.A118478Certificate.Block51Chunk2154
import PrimeComplete.A118478Certificate.Block51Chunk2155
import PrimeComplete.A118478Certificate.Block51Chunk2156
import PrimeComplete.A118478Certificate.Block51Chunk2157
import PrimeComplete.A118478Certificate.Block51Chunk2158
import PrimeComplete.A118478Certificate.Block51Chunk2159

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0269 : IndexChecks block51Primes (2^183) block51Pre block51Post 4304 4320 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4304 (4304+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2152
  · exact block51_chunk2153
  · exact block51_chunk2154
  · exact block51_chunk2155
  · exact block51_chunk2156
  · exact block51_chunk2157
  · exact block51_chunk2158
  · exact block51_chunk2159

end PrimeComplete.A118478Certificate.ThresholdTree
