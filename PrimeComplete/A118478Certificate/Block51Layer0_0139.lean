import PrimeComplete.A118478Certificate.Block51Chunk1112
import PrimeComplete.A118478Certificate.Block51Chunk1113
import PrimeComplete.A118478Certificate.Block51Chunk1114
import PrimeComplete.A118478Certificate.Block51Chunk1115
import PrimeComplete.A118478Certificate.Block51Chunk1116
import PrimeComplete.A118478Certificate.Block51Chunk1117
import PrimeComplete.A118478Certificate.Block51Chunk1118
import PrimeComplete.A118478Certificate.Block51Chunk1119

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0139 : IndexChecks block51Primes (2^183) block51Pre block51Post 2224 2240 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2224 (2224+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1112
  · exact block51_chunk1113
  · exact block51_chunk1114
  · exact block51_chunk1115
  · exact block51_chunk1116
  · exact block51_chunk1117
  · exact block51_chunk1118
  · exact block51_chunk1119

end PrimeComplete.A118478Certificate.ThresholdTree
