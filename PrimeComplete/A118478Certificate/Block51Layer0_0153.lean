import PrimeComplete.A118478Certificate.Block51Chunk1224
import PrimeComplete.A118478Certificate.Block51Chunk1225
import PrimeComplete.A118478Certificate.Block51Chunk1226
import PrimeComplete.A118478Certificate.Block51Chunk1227
import PrimeComplete.A118478Certificate.Block51Chunk1228
import PrimeComplete.A118478Certificate.Block51Chunk1229
import PrimeComplete.A118478Certificate.Block51Chunk1230
import PrimeComplete.A118478Certificate.Block51Chunk1231

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0153 : IndexChecks block51Primes (2^183) block51Pre block51Post 2448 2464 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2448 (2448+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1224
  · exact block51_chunk1225
  · exact block51_chunk1226
  · exact block51_chunk1227
  · exact block51_chunk1228
  · exact block51_chunk1229
  · exact block51_chunk1230
  · exact block51_chunk1231

end PrimeComplete.A118478Certificate.ThresholdTree
