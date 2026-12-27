import PrimeComplete.A118478Certificate.Block51Chunk2664
import PrimeComplete.A118478Certificate.Block51Chunk2665
import PrimeComplete.A118478Certificate.Block51Chunk2666
import PrimeComplete.A118478Certificate.Block51Chunk2667
import PrimeComplete.A118478Certificate.Block51Chunk2668
import PrimeComplete.A118478Certificate.Block51Chunk2669
import PrimeComplete.A118478Certificate.Block51Chunk2670
import PrimeComplete.A118478Certificate.Block51Chunk2671

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0333 : IndexChecks block51Primes (2^183) block51Pre block51Post 5328 5344 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5328 (5328+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2664
  · exact block51_chunk2665
  · exact block51_chunk2666
  · exact block51_chunk2667
  · exact block51_chunk2668
  · exact block51_chunk2669
  · exact block51_chunk2670
  · exact block51_chunk2671

end PrimeComplete.A118478Certificate.ThresholdTree
