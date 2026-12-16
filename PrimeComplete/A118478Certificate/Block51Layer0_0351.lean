import PrimeComplete.A118478Certificate.Block51Chunk2808
import PrimeComplete.A118478Certificate.Block51Chunk2809
import PrimeComplete.A118478Certificate.Block51Chunk2810
import PrimeComplete.A118478Certificate.Block51Chunk2811
import PrimeComplete.A118478Certificate.Block51Chunk2812
import PrimeComplete.A118478Certificate.Block51Chunk2813
import PrimeComplete.A118478Certificate.Block51Chunk2814
import PrimeComplete.A118478Certificate.Block51Chunk2815

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0351 : IndexChecks block51Primes (2^183) block51Pre block51Post 5616 5632 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5616 (5616+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2808
  · exact block51_chunk2809
  · exact block51_chunk2810
  · exact block51_chunk2811
  · exact block51_chunk2812
  · exact block51_chunk2813
  · exact block51_chunk2814
  · exact block51_chunk2815

end PrimeComplete.A118478Certificate.ThresholdTree
