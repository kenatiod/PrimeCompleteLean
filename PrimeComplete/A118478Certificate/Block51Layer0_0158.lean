import PrimeComplete.A118478Certificate.Block51Chunk1264
import PrimeComplete.A118478Certificate.Block51Chunk1265
import PrimeComplete.A118478Certificate.Block51Chunk1266
import PrimeComplete.A118478Certificate.Block51Chunk1267
import PrimeComplete.A118478Certificate.Block51Chunk1268
import PrimeComplete.A118478Certificate.Block51Chunk1269
import PrimeComplete.A118478Certificate.Block51Chunk1270
import PrimeComplete.A118478Certificate.Block51Chunk1271

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0158 : IndexChecks block51Primes (2^183) block51Pre block51Post 2528 2544 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2528 (2528+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1264
  · exact block51_chunk1265
  · exact block51_chunk1266
  · exact block51_chunk1267
  · exact block51_chunk1268
  · exact block51_chunk1269
  · exact block51_chunk1270
  · exact block51_chunk1271

end PrimeComplete.A118478Certificate.ThresholdTree
