import PrimeComplete.A118478Certificate.Block51Chunk1032
import PrimeComplete.A118478Certificate.Block51Chunk1033
import PrimeComplete.A118478Certificate.Block51Chunk1034
import PrimeComplete.A118478Certificate.Block51Chunk1035
import PrimeComplete.A118478Certificate.Block51Chunk1036
import PrimeComplete.A118478Certificate.Block51Chunk1037
import PrimeComplete.A118478Certificate.Block51Chunk1038
import PrimeComplete.A118478Certificate.Block51Chunk1039

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0129 : IndexChecks block51Primes (2^183) block51Pre block51Post 2064 2080 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2064 (2064+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1032
  · exact block51_chunk1033
  · exact block51_chunk1034
  · exact block51_chunk1035
  · exact block51_chunk1036
  · exact block51_chunk1037
  · exact block51_chunk1038
  · exact block51_chunk1039

end PrimeComplete.A118478Certificate.ThresholdTree
