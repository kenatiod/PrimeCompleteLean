import PrimeComplete.A118478Certificate.Block51Chunk1152
import PrimeComplete.A118478Certificate.Block51Chunk1153
import PrimeComplete.A118478Certificate.Block51Chunk1154
import PrimeComplete.A118478Certificate.Block51Chunk1155
import PrimeComplete.A118478Certificate.Block51Chunk1156
import PrimeComplete.A118478Certificate.Block51Chunk1157
import PrimeComplete.A118478Certificate.Block51Chunk1158
import PrimeComplete.A118478Certificate.Block51Chunk1159

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0144 : IndexChecks block51Primes (2^183) block51Pre block51Post 2304 2320 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2304 (2304+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1152
  · exact block51_chunk1153
  · exact block51_chunk1154
  · exact block51_chunk1155
  · exact block51_chunk1156
  · exact block51_chunk1157
  · exact block51_chunk1158
  · exact block51_chunk1159

end PrimeComplete.A118478Certificate.ThresholdTree
