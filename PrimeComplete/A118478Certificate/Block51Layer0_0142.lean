import PrimeComplete.A118478Certificate.Block51Chunk1136
import PrimeComplete.A118478Certificate.Block51Chunk1137
import PrimeComplete.A118478Certificate.Block51Chunk1138
import PrimeComplete.A118478Certificate.Block51Chunk1139
import PrimeComplete.A118478Certificate.Block51Chunk1140
import PrimeComplete.A118478Certificate.Block51Chunk1141
import PrimeComplete.A118478Certificate.Block51Chunk1142
import PrimeComplete.A118478Certificate.Block51Chunk1143

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0142 : IndexChecks block51Primes (2^183) block51Pre block51Post 2272 2288 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2272 (2272+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1136
  · exact block51_chunk1137
  · exact block51_chunk1138
  · exact block51_chunk1139
  · exact block51_chunk1140
  · exact block51_chunk1141
  · exact block51_chunk1142
  · exact block51_chunk1143

end PrimeComplete.A118478Certificate.ThresholdTree
