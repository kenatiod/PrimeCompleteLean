import PrimeComplete.A118478Certificate.Block51Chunk2776
import PrimeComplete.A118478Certificate.Block51Chunk2777
import PrimeComplete.A118478Certificate.Block51Chunk2778
import PrimeComplete.A118478Certificate.Block51Chunk2779
import PrimeComplete.A118478Certificate.Block51Chunk2780
import PrimeComplete.A118478Certificate.Block51Chunk2781
import PrimeComplete.A118478Certificate.Block51Chunk2782
import PrimeComplete.A118478Certificate.Block51Chunk2783

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0347 : IndexChecks block51Primes (2^183) block51Pre block51Post 5552 5568 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5552 (5552+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2776
  · exact block51_chunk2777
  · exact block51_chunk2778
  · exact block51_chunk2779
  · exact block51_chunk2780
  · exact block51_chunk2781
  · exact block51_chunk2782
  · exact block51_chunk2783

end PrimeComplete.A118478Certificate.ThresholdTree
