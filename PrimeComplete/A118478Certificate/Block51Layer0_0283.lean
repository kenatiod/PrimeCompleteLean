import PrimeComplete.A118478Certificate.Block51Chunk2264
import PrimeComplete.A118478Certificate.Block51Chunk2265
import PrimeComplete.A118478Certificate.Block51Chunk2266
import PrimeComplete.A118478Certificate.Block51Chunk2267
import PrimeComplete.A118478Certificate.Block51Chunk2268
import PrimeComplete.A118478Certificate.Block51Chunk2269
import PrimeComplete.A118478Certificate.Block51Chunk2270
import PrimeComplete.A118478Certificate.Block51Chunk2271

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0283 : IndexChecks block51Primes (2^183) block51Pre block51Post 4528 4544 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4528 (4528+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2264
  · exact block51_chunk2265
  · exact block51_chunk2266
  · exact block51_chunk2267
  · exact block51_chunk2268
  · exact block51_chunk2269
  · exact block51_chunk2270
  · exact block51_chunk2271

end PrimeComplete.A118478Certificate.ThresholdTree
