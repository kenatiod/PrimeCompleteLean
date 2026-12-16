import PrimeComplete.A118478Certificate.Block51Chunk1176
import PrimeComplete.A118478Certificate.Block51Chunk1177
import PrimeComplete.A118478Certificate.Block51Chunk1178
import PrimeComplete.A118478Certificate.Block51Chunk1179
import PrimeComplete.A118478Certificate.Block51Chunk1180
import PrimeComplete.A118478Certificate.Block51Chunk1181
import PrimeComplete.A118478Certificate.Block51Chunk1182
import PrimeComplete.A118478Certificate.Block51Chunk1183

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0147 : IndexChecks block51Primes (2^183) block51Pre block51Post 2352 2368 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2352 (2352+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1176
  · exact block51_chunk1177
  · exact block51_chunk1178
  · exact block51_chunk1179
  · exact block51_chunk1180
  · exact block51_chunk1181
  · exact block51_chunk1182
  · exact block51_chunk1183

end PrimeComplete.A118478Certificate.ThresholdTree
