import PrimeComplete.A118478Certificate.Block51Chunk2784
import PrimeComplete.A118478Certificate.Block51Chunk2785
import PrimeComplete.A118478Certificate.Block51Chunk2786
import PrimeComplete.A118478Certificate.Block51Chunk2787
import PrimeComplete.A118478Certificate.Block51Chunk2788
import PrimeComplete.A118478Certificate.Block51Chunk2789
import PrimeComplete.A118478Certificate.Block51Chunk2790
import PrimeComplete.A118478Certificate.Block51Chunk2791

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0348 : IndexChecks block51Primes (2^183) block51Pre block51Post 5568 5584 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5568 (5568+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2784
  · exact block51_chunk2785
  · exact block51_chunk2786
  · exact block51_chunk2787
  · exact block51_chunk2788
  · exact block51_chunk2789
  · exact block51_chunk2790
  · exact block51_chunk2791

end PrimeComplete.A118478Certificate.ThresholdTree
