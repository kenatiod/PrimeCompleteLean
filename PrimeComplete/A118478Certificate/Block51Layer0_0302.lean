import PrimeComplete.A118478Certificate.Block51Chunk2416
import PrimeComplete.A118478Certificate.Block51Chunk2417
import PrimeComplete.A118478Certificate.Block51Chunk2418
import PrimeComplete.A118478Certificate.Block51Chunk2419
import PrimeComplete.A118478Certificate.Block51Chunk2420
import PrimeComplete.A118478Certificate.Block51Chunk2421
import PrimeComplete.A118478Certificate.Block51Chunk2422
import PrimeComplete.A118478Certificate.Block51Chunk2423

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0302 : IndexChecks block51Primes (2^183) block51Pre block51Post 4832 4848 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4832 (4832+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2416
  · exact block51_chunk2417
  · exact block51_chunk2418
  · exact block51_chunk2419
  · exact block51_chunk2420
  · exact block51_chunk2421
  · exact block51_chunk2422
  · exact block51_chunk2423

end PrimeComplete.A118478Certificate.ThresholdTree
