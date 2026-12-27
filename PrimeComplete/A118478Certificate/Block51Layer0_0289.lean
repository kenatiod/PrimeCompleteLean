import PrimeComplete.A118478Certificate.Block51Chunk2312
import PrimeComplete.A118478Certificate.Block51Chunk2313
import PrimeComplete.A118478Certificate.Block51Chunk2314
import PrimeComplete.A118478Certificate.Block51Chunk2315
import PrimeComplete.A118478Certificate.Block51Chunk2316
import PrimeComplete.A118478Certificate.Block51Chunk2317
import PrimeComplete.A118478Certificate.Block51Chunk2318
import PrimeComplete.A118478Certificate.Block51Chunk2319

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0289 : IndexChecks block51Primes (2^183) block51Pre block51Post 4624 4640 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4624 (4624+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2312
  · exact block51_chunk2313
  · exact block51_chunk2314
  · exact block51_chunk2315
  · exact block51_chunk2316
  · exact block51_chunk2317
  · exact block51_chunk2318
  · exact block51_chunk2319

end PrimeComplete.A118478Certificate.ThresholdTree
