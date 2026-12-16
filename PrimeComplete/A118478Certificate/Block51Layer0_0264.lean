import PrimeComplete.A118478Certificate.Block51Chunk2112
import PrimeComplete.A118478Certificate.Block51Chunk2113
import PrimeComplete.A118478Certificate.Block51Chunk2114
import PrimeComplete.A118478Certificate.Block51Chunk2115
import PrimeComplete.A118478Certificate.Block51Chunk2116
import PrimeComplete.A118478Certificate.Block51Chunk2117
import PrimeComplete.A118478Certificate.Block51Chunk2118
import PrimeComplete.A118478Certificate.Block51Chunk2119

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0264 : IndexChecks block51Primes (2^183) block51Pre block51Post 4224 4240 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4224 (4224+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2112
  · exact block51_chunk2113
  · exact block51_chunk2114
  · exact block51_chunk2115
  · exact block51_chunk2116
  · exact block51_chunk2117
  · exact block51_chunk2118
  · exact block51_chunk2119

end PrimeComplete.A118478Certificate.ThresholdTree
