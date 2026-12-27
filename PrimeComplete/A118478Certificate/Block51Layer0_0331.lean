import PrimeComplete.A118478Certificate.Block51Chunk2648
import PrimeComplete.A118478Certificate.Block51Chunk2649
import PrimeComplete.A118478Certificate.Block51Chunk2650
import PrimeComplete.A118478Certificate.Block51Chunk2651
import PrimeComplete.A118478Certificate.Block51Chunk2652
import PrimeComplete.A118478Certificate.Block51Chunk2653
import PrimeComplete.A118478Certificate.Block51Chunk2654
import PrimeComplete.A118478Certificate.Block51Chunk2655

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0331 : IndexChecks block51Primes (2^183) block51Pre block51Post 5296 5312 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5296 (5296+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2648
  · exact block51_chunk2649
  · exact block51_chunk2650
  · exact block51_chunk2651
  · exact block51_chunk2652
  · exact block51_chunk2653
  · exact block51_chunk2654
  · exact block51_chunk2655

end PrimeComplete.A118478Certificate.ThresholdTree
