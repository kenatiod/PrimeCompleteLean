import PrimeComplete.A118478Certificate.Block51Chunk2448
import PrimeComplete.A118478Certificate.Block51Chunk2449
import PrimeComplete.A118478Certificate.Block51Chunk2450
import PrimeComplete.A118478Certificate.Block51Chunk2451
import PrimeComplete.A118478Certificate.Block51Chunk2452
import PrimeComplete.A118478Certificate.Block51Chunk2453
import PrimeComplete.A118478Certificate.Block51Chunk2454
import PrimeComplete.A118478Certificate.Block51Chunk2455

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0306 : IndexChecks block51Primes (2^183) block51Pre block51Post 4896 4912 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4896 (4896+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2448
  · exact block51_chunk2449
  · exact block51_chunk2450
  · exact block51_chunk2451
  · exact block51_chunk2452
  · exact block51_chunk2453
  · exact block51_chunk2454
  · exact block51_chunk2455

end PrimeComplete.A118478Certificate.ThresholdTree
