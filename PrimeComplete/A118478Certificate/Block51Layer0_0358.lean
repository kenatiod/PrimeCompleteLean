import PrimeComplete.A118478Certificate.Block51Chunk2864
import PrimeComplete.A118478Certificate.Block51Chunk2865
import PrimeComplete.A118478Certificate.Block51Chunk2866
import PrimeComplete.A118478Certificate.Block51Chunk2867
import PrimeComplete.A118478Certificate.Block51Chunk2868
import PrimeComplete.A118478Certificate.Block51Chunk2869
import PrimeComplete.A118478Certificate.Block51Chunk2870
import PrimeComplete.A118478Certificate.Block51Chunk2871

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0358 : IndexChecks block51Primes (2^183) block51Pre block51Post 5728 5744 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5728 (5728+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2864
  · exact block51_chunk2865
  · exact block51_chunk2866
  · exact block51_chunk2867
  · exact block51_chunk2868
  · exact block51_chunk2869
  · exact block51_chunk2870
  · exact block51_chunk2871

end PrimeComplete.A118478Certificate.ThresholdTree
