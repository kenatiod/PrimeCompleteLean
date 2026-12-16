import PrimeComplete.A118478Certificate.Block51Chunk2432
import PrimeComplete.A118478Certificate.Block51Chunk2433
import PrimeComplete.A118478Certificate.Block51Chunk2434
import PrimeComplete.A118478Certificate.Block51Chunk2435
import PrimeComplete.A118478Certificate.Block51Chunk2436
import PrimeComplete.A118478Certificate.Block51Chunk2437
import PrimeComplete.A118478Certificate.Block51Chunk2438
import PrimeComplete.A118478Certificate.Block51Chunk2439

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0304 : IndexChecks block51Primes (2^183) block51Pre block51Post 4864 4880 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4864 (4864+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2432
  · exact block51_chunk2433
  · exact block51_chunk2434
  · exact block51_chunk2435
  · exact block51_chunk2436
  · exact block51_chunk2437
  · exact block51_chunk2438
  · exact block51_chunk2439

end PrimeComplete.A118478Certificate.ThresholdTree
