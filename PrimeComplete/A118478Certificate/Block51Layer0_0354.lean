import PrimeComplete.A118478Certificate.Block51Chunk2832
import PrimeComplete.A118478Certificate.Block51Chunk2833
import PrimeComplete.A118478Certificate.Block51Chunk2834
import PrimeComplete.A118478Certificate.Block51Chunk2835
import PrimeComplete.A118478Certificate.Block51Chunk2836
import PrimeComplete.A118478Certificate.Block51Chunk2837
import PrimeComplete.A118478Certificate.Block51Chunk2838
import PrimeComplete.A118478Certificate.Block51Chunk2839

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0354 : IndexChecks block51Primes (2^183) block51Pre block51Post 5664 5680 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5664 (5664+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2832
  · exact block51_chunk2833
  · exact block51_chunk2834
  · exact block51_chunk2835
  · exact block51_chunk2836
  · exact block51_chunk2837
  · exact block51_chunk2838
  · exact block51_chunk2839

end PrimeComplete.A118478Certificate.ThresholdTree
