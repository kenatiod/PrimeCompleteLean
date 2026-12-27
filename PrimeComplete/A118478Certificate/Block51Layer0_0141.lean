import PrimeComplete.A118478Certificate.Block51Chunk1128
import PrimeComplete.A118478Certificate.Block51Chunk1129
import PrimeComplete.A118478Certificate.Block51Chunk1130
import PrimeComplete.A118478Certificate.Block51Chunk1131
import PrimeComplete.A118478Certificate.Block51Chunk1132
import PrimeComplete.A118478Certificate.Block51Chunk1133
import PrimeComplete.A118478Certificate.Block51Chunk1134
import PrimeComplete.A118478Certificate.Block51Chunk1135

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0141 : IndexChecks block51Primes (2^183) block51Pre block51Post 2256 2272 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2256 (2256+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1128
  · exact block51_chunk1129
  · exact block51_chunk1130
  · exact block51_chunk1131
  · exact block51_chunk1132
  · exact block51_chunk1133
  · exact block51_chunk1134
  · exact block51_chunk1135

end PrimeComplete.A118478Certificate.ThresholdTree
