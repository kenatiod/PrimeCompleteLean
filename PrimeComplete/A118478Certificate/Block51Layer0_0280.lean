import PrimeComplete.A118478Certificate.Block51Chunk2240
import PrimeComplete.A118478Certificate.Block51Chunk2241
import PrimeComplete.A118478Certificate.Block51Chunk2242
import PrimeComplete.A118478Certificate.Block51Chunk2243
import PrimeComplete.A118478Certificate.Block51Chunk2244
import PrimeComplete.A118478Certificate.Block51Chunk2245
import PrimeComplete.A118478Certificate.Block51Chunk2246
import PrimeComplete.A118478Certificate.Block51Chunk2247

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0280 : IndexChecks block51Primes (2^183) block51Pre block51Post 4480 4496 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4480 (4480+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2240
  · exact block51_chunk2241
  · exact block51_chunk2242
  · exact block51_chunk2243
  · exact block51_chunk2244
  · exact block51_chunk2245
  · exact block51_chunk2246
  · exact block51_chunk2247

end PrimeComplete.A118478Certificate.ThresholdTree
