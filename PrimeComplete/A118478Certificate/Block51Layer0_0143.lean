import PrimeComplete.A118478Certificate.Block51Chunk1144
import PrimeComplete.A118478Certificate.Block51Chunk1145
import PrimeComplete.A118478Certificate.Block51Chunk1146
import PrimeComplete.A118478Certificate.Block51Chunk1147
import PrimeComplete.A118478Certificate.Block51Chunk1148
import PrimeComplete.A118478Certificate.Block51Chunk1149
import PrimeComplete.A118478Certificate.Block51Chunk1150
import PrimeComplete.A118478Certificate.Block51Chunk1151

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0143 : IndexChecks block51Primes (2^183) block51Pre block51Post 2288 2304 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2288 (2288+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1144
  · exact block51_chunk1145
  · exact block51_chunk1146
  · exact block51_chunk1147
  · exact block51_chunk1148
  · exact block51_chunk1149
  · exact block51_chunk1150
  · exact block51_chunk1151

end PrimeComplete.A118478Certificate.ThresholdTree
