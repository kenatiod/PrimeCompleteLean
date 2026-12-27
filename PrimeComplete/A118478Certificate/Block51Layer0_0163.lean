import PrimeComplete.A118478Certificate.Block51Chunk1304
import PrimeComplete.A118478Certificate.Block51Chunk1305
import PrimeComplete.A118478Certificate.Block51Chunk1306
import PrimeComplete.A118478Certificate.Block51Chunk1307
import PrimeComplete.A118478Certificate.Block51Chunk1308
import PrimeComplete.A118478Certificate.Block51Chunk1309
import PrimeComplete.A118478Certificate.Block51Chunk1310
import PrimeComplete.A118478Certificate.Block51Chunk1311

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0163 : IndexChecks block51Primes (2^183) block51Pre block51Post 2608 2624 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2608 (2608+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1304
  · exact block51_chunk1305
  · exact block51_chunk1306
  · exact block51_chunk1307
  · exact block51_chunk1308
  · exact block51_chunk1309
  · exact block51_chunk1310
  · exact block51_chunk1311

end PrimeComplete.A118478Certificate.ThresholdTree
