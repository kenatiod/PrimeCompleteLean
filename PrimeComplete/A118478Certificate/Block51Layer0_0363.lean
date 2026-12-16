import PrimeComplete.A118478Certificate.Block51Chunk2904
import PrimeComplete.A118478Certificate.Block51Chunk2905
import PrimeComplete.A118478Certificate.Block51Chunk2906
import PrimeComplete.A118478Certificate.Block51Chunk2907
import PrimeComplete.A118478Certificate.Block51Chunk2908
import PrimeComplete.A118478Certificate.Block51Chunk2909
import PrimeComplete.A118478Certificate.Block51Chunk2910
import PrimeComplete.A118478Certificate.Block51Chunk2911

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0363 : IndexChecks block51Primes (2^183) block51Pre block51Post 5808 5824 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5808 (5808+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2904
  · exact block51_chunk2905
  · exact block51_chunk2906
  · exact block51_chunk2907
  · exact block51_chunk2908
  · exact block51_chunk2909
  · exact block51_chunk2910
  · exact block51_chunk2911

end PrimeComplete.A118478Certificate.ThresholdTree
