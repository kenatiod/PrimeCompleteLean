import PrimeComplete.A118478Certificate.Block51Chunk2440
import PrimeComplete.A118478Certificate.Block51Chunk2441
import PrimeComplete.A118478Certificate.Block51Chunk2442
import PrimeComplete.A118478Certificate.Block51Chunk2443
import PrimeComplete.A118478Certificate.Block51Chunk2444
import PrimeComplete.A118478Certificate.Block51Chunk2445
import PrimeComplete.A118478Certificate.Block51Chunk2446
import PrimeComplete.A118478Certificate.Block51Chunk2447

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0305 : IndexChecks block51Primes (2^183) block51Pre block51Post 4880 4896 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4880 (4880+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2440
  · exact block51_chunk2441
  · exact block51_chunk2442
  · exact block51_chunk2443
  · exact block51_chunk2444
  · exact block51_chunk2445
  · exact block51_chunk2446
  · exact block51_chunk2447

end PrimeComplete.A118478Certificate.ThresholdTree
