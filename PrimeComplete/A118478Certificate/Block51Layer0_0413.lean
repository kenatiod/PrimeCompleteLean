import PrimeComplete.A118478Certificate.Block51Chunk3304
import PrimeComplete.A118478Certificate.Block51Chunk3305
import PrimeComplete.A118478Certificate.Block51Chunk3306
import PrimeComplete.A118478Certificate.Block51Chunk3307
import PrimeComplete.A118478Certificate.Block51Chunk3308
import PrimeComplete.A118478Certificate.Block51Chunk3309
import PrimeComplete.A118478Certificate.Block51Chunk3310
import PrimeComplete.A118478Certificate.Block51Chunk3311

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0413 : IndexChecks block51Primes (2^183) block51Pre block51Post 6608 6624 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6608 (6608+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3304
  · exact block51_chunk3305
  · exact block51_chunk3306
  · exact block51_chunk3307
  · exact block51_chunk3308
  · exact block51_chunk3309
  · exact block51_chunk3310
  · exact block51_chunk3311

end PrimeComplete.A118478Certificate.ThresholdTree
