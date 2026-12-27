import PrimeComplete.A118478Certificate.Block51Chunk2792
import PrimeComplete.A118478Certificate.Block51Chunk2793
import PrimeComplete.A118478Certificate.Block51Chunk2794
import PrimeComplete.A118478Certificate.Block51Chunk2795
import PrimeComplete.A118478Certificate.Block51Chunk2796
import PrimeComplete.A118478Certificate.Block51Chunk2797
import PrimeComplete.A118478Certificate.Block51Chunk2798
import PrimeComplete.A118478Certificate.Block51Chunk2799

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0349 : IndexChecks block51Primes (2^183) block51Pre block51Post 5584 5600 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5584 (5584+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2792
  · exact block51_chunk2793
  · exact block51_chunk2794
  · exact block51_chunk2795
  · exact block51_chunk2796
  · exact block51_chunk2797
  · exact block51_chunk2798
  · exact block51_chunk2799

end PrimeComplete.A118478Certificate.ThresholdTree
