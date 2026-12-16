import PrimeComplete.A118478Certificate.Block51Chunk2840
import PrimeComplete.A118478Certificate.Block51Chunk2841
import PrimeComplete.A118478Certificate.Block51Chunk2842
import PrimeComplete.A118478Certificate.Block51Chunk2843
import PrimeComplete.A118478Certificate.Block51Chunk2844
import PrimeComplete.A118478Certificate.Block51Chunk2845
import PrimeComplete.A118478Certificate.Block51Chunk2846
import PrimeComplete.A118478Certificate.Block51Chunk2847

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0355 : IndexChecks block51Primes (2^183) block51Pre block51Post 5680 5696 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5680 (5680+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2840
  · exact block51_chunk2841
  · exact block51_chunk2842
  · exact block51_chunk2843
  · exact block51_chunk2844
  · exact block51_chunk2845
  · exact block51_chunk2846
  · exact block51_chunk2847

end PrimeComplete.A118478Certificate.ThresholdTree
