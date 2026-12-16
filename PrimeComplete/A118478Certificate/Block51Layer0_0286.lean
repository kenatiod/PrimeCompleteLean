import PrimeComplete.A118478Certificate.Block51Chunk2288
import PrimeComplete.A118478Certificate.Block51Chunk2289
import PrimeComplete.A118478Certificate.Block51Chunk2290
import PrimeComplete.A118478Certificate.Block51Chunk2291
import PrimeComplete.A118478Certificate.Block51Chunk2292
import PrimeComplete.A118478Certificate.Block51Chunk2293
import PrimeComplete.A118478Certificate.Block51Chunk2294
import PrimeComplete.A118478Certificate.Block51Chunk2295

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0286 : IndexChecks block51Primes (2^183) block51Pre block51Post 4576 4592 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4576 (4576+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2288
  · exact block51_chunk2289
  · exact block51_chunk2290
  · exact block51_chunk2291
  · exact block51_chunk2292
  · exact block51_chunk2293
  · exact block51_chunk2294
  · exact block51_chunk2295

end PrimeComplete.A118478Certificate.ThresholdTree
