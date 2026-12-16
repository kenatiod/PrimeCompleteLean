import PrimeComplete.A118478Certificate.Block51Chunk2328
import PrimeComplete.A118478Certificate.Block51Chunk2329
import PrimeComplete.A118478Certificate.Block51Chunk2330
import PrimeComplete.A118478Certificate.Block51Chunk2331
import PrimeComplete.A118478Certificate.Block51Chunk2332
import PrimeComplete.A118478Certificate.Block51Chunk2333
import PrimeComplete.A118478Certificate.Block51Chunk2334
import PrimeComplete.A118478Certificate.Block51Chunk2335

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0291 : IndexChecks block51Primes (2^183) block51Pre block51Post 4656 4672 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4656 (4656+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2328
  · exact block51_chunk2329
  · exact block51_chunk2330
  · exact block51_chunk2331
  · exact block51_chunk2332
  · exact block51_chunk2333
  · exact block51_chunk2334
  · exact block51_chunk2335

end PrimeComplete.A118478Certificate.ThresholdTree
