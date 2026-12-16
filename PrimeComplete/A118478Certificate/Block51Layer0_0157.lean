import PrimeComplete.A118478Certificate.Block51Chunk1256
import PrimeComplete.A118478Certificate.Block51Chunk1257
import PrimeComplete.A118478Certificate.Block51Chunk1258
import PrimeComplete.A118478Certificate.Block51Chunk1259
import PrimeComplete.A118478Certificate.Block51Chunk1260
import PrimeComplete.A118478Certificate.Block51Chunk1261
import PrimeComplete.A118478Certificate.Block51Chunk1262
import PrimeComplete.A118478Certificate.Block51Chunk1263

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0157 : IndexChecks block51Primes (2^183) block51Pre block51Post 2512 2528 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2512 (2512+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1256
  · exact block51_chunk1257
  · exact block51_chunk1258
  · exact block51_chunk1259
  · exact block51_chunk1260
  · exact block51_chunk1261
  · exact block51_chunk1262
  · exact block51_chunk1263

end PrimeComplete.A118478Certificate.ThresholdTree
