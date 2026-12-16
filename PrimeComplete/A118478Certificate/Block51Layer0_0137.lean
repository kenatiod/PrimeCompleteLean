import PrimeComplete.A118478Certificate.Block51Chunk1096
import PrimeComplete.A118478Certificate.Block51Chunk1097
import PrimeComplete.A118478Certificate.Block51Chunk1098
import PrimeComplete.A118478Certificate.Block51Chunk1099
import PrimeComplete.A118478Certificate.Block51Chunk1100
import PrimeComplete.A118478Certificate.Block51Chunk1101
import PrimeComplete.A118478Certificate.Block51Chunk1102
import PrimeComplete.A118478Certificate.Block51Chunk1103

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0137 : IndexChecks block51Primes (2^183) block51Pre block51Post 2192 2208 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2192 (2192+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1096
  · exact block51_chunk1097
  · exact block51_chunk1098
  · exact block51_chunk1099
  · exact block51_chunk1100
  · exact block51_chunk1101
  · exact block51_chunk1102
  · exact block51_chunk1103

end PrimeComplete.A118478Certificate.ThresholdTree
