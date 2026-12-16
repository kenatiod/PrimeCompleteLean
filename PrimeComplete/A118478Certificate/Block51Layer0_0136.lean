import PrimeComplete.A118478Certificate.Block51Chunk1088
import PrimeComplete.A118478Certificate.Block51Chunk1089
import PrimeComplete.A118478Certificate.Block51Chunk1090
import PrimeComplete.A118478Certificate.Block51Chunk1091
import PrimeComplete.A118478Certificate.Block51Chunk1092
import PrimeComplete.A118478Certificate.Block51Chunk1093
import PrimeComplete.A118478Certificate.Block51Chunk1094
import PrimeComplete.A118478Certificate.Block51Chunk1095

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0136 : IndexChecks block51Primes (2^183) block51Pre block51Post 2176 2192 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2176 (2176+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1088
  · exact block51_chunk1089
  · exact block51_chunk1090
  · exact block51_chunk1091
  · exact block51_chunk1092
  · exact block51_chunk1093
  · exact block51_chunk1094
  · exact block51_chunk1095

end PrimeComplete.A118478Certificate.ThresholdTree
