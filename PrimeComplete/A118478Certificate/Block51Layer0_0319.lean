import PrimeComplete.A118478Certificate.Block51Chunk2552
import PrimeComplete.A118478Certificate.Block51Chunk2553
import PrimeComplete.A118478Certificate.Block51Chunk2554
import PrimeComplete.A118478Certificate.Block51Chunk2555
import PrimeComplete.A118478Certificate.Block51Chunk2556
import PrimeComplete.A118478Certificate.Block51Chunk2557
import PrimeComplete.A118478Certificate.Block51Chunk2558
import PrimeComplete.A118478Certificate.Block51Chunk2559

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0319 : IndexChecks block51Primes (2^183) block51Pre block51Post 5104 5120 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5104 (5104+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2552
  · exact block51_chunk2553
  · exact block51_chunk2554
  · exact block51_chunk2555
  · exact block51_chunk2556
  · exact block51_chunk2557
  · exact block51_chunk2558
  · exact block51_chunk2559

end PrimeComplete.A118478Certificate.ThresholdTree
