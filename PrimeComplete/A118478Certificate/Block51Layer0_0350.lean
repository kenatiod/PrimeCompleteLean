import PrimeComplete.A118478Certificate.Block51Chunk2800
import PrimeComplete.A118478Certificate.Block51Chunk2801
import PrimeComplete.A118478Certificate.Block51Chunk2802
import PrimeComplete.A118478Certificate.Block51Chunk2803
import PrimeComplete.A118478Certificate.Block51Chunk2804
import PrimeComplete.A118478Certificate.Block51Chunk2805
import PrimeComplete.A118478Certificate.Block51Chunk2806
import PrimeComplete.A118478Certificate.Block51Chunk2807

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0350 : IndexChecks block51Primes (2^183) block51Pre block51Post 5600 5616 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5600 (5600+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2800
  · exact block51_chunk2801
  · exact block51_chunk2802
  · exact block51_chunk2803
  · exact block51_chunk2804
  · exact block51_chunk2805
  · exact block51_chunk2806
  · exact block51_chunk2807

end PrimeComplete.A118478Certificate.ThresholdTree
