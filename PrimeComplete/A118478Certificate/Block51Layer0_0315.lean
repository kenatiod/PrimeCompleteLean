import PrimeComplete.A118478Certificate.Block51Chunk2520
import PrimeComplete.A118478Certificate.Block51Chunk2521
import PrimeComplete.A118478Certificate.Block51Chunk2522
import PrimeComplete.A118478Certificate.Block51Chunk2523
import PrimeComplete.A118478Certificate.Block51Chunk2524
import PrimeComplete.A118478Certificate.Block51Chunk2525
import PrimeComplete.A118478Certificate.Block51Chunk2526
import PrimeComplete.A118478Certificate.Block51Chunk2527

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0315 : IndexChecks block51Primes (2^183) block51Pre block51Post 5040 5056 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5040 (5040+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2520
  · exact block51_chunk2521
  · exact block51_chunk2522
  · exact block51_chunk2523
  · exact block51_chunk2524
  · exact block51_chunk2525
  · exact block51_chunk2526
  · exact block51_chunk2527

end PrimeComplete.A118478Certificate.ThresholdTree
