import PrimeComplete.A118478Certificate.Block51Chunk2304
import PrimeComplete.A118478Certificate.Block51Chunk2305
import PrimeComplete.A118478Certificate.Block51Chunk2306
import PrimeComplete.A118478Certificate.Block51Chunk2307
import PrimeComplete.A118478Certificate.Block51Chunk2308
import PrimeComplete.A118478Certificate.Block51Chunk2309
import PrimeComplete.A118478Certificate.Block51Chunk2310
import PrimeComplete.A118478Certificate.Block51Chunk2311

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0288 : IndexChecks block51Primes (2^183) block51Pre block51Post 4608 4624 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4608 (4608+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2304
  · exact block51_chunk2305
  · exact block51_chunk2306
  · exact block51_chunk2307
  · exact block51_chunk2308
  · exact block51_chunk2309
  · exact block51_chunk2310
  · exact block51_chunk2311

end PrimeComplete.A118478Certificate.ThresholdTree
