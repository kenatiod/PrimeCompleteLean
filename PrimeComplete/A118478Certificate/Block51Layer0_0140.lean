import PrimeComplete.A118478Certificate.Block51Chunk1120
import PrimeComplete.A118478Certificate.Block51Chunk1121
import PrimeComplete.A118478Certificate.Block51Chunk1122
import PrimeComplete.A118478Certificate.Block51Chunk1123
import PrimeComplete.A118478Certificate.Block51Chunk1124
import PrimeComplete.A118478Certificate.Block51Chunk1125
import PrimeComplete.A118478Certificate.Block51Chunk1126
import PrimeComplete.A118478Certificate.Block51Chunk1127

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0140 : IndexChecks block51Primes (2^183) block51Pre block51Post 2240 2256 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2240 (2240+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1120
  · exact block51_chunk1121
  · exact block51_chunk1122
  · exact block51_chunk1123
  · exact block51_chunk1124
  · exact block51_chunk1125
  · exact block51_chunk1126
  · exact block51_chunk1127

end PrimeComplete.A118478Certificate.ThresholdTree
