import PrimeComplete.A118478Certificate.Block51Chunk2208
import PrimeComplete.A118478Certificate.Block51Chunk2209
import PrimeComplete.A118478Certificate.Block51Chunk2210
import PrimeComplete.A118478Certificate.Block51Chunk2211
import PrimeComplete.A118478Certificate.Block51Chunk2212
import PrimeComplete.A118478Certificate.Block51Chunk2213
import PrimeComplete.A118478Certificate.Block51Chunk2214
import PrimeComplete.A118478Certificate.Block51Chunk2215

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0276 : IndexChecks block51Primes (2^183) block51Pre block51Post 4416 4432 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4416 (4416+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2208
  · exact block51_chunk2209
  · exact block51_chunk2210
  · exact block51_chunk2211
  · exact block51_chunk2212
  · exact block51_chunk2213
  · exact block51_chunk2214
  · exact block51_chunk2215

end PrimeComplete.A118478Certificate.ThresholdTree
