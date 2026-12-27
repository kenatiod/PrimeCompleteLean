import PrimeComplete.A118478Certificate.Block51Chunk2408
import PrimeComplete.A118478Certificate.Block51Chunk2409
import PrimeComplete.A118478Certificate.Block51Chunk2410
import PrimeComplete.A118478Certificate.Block51Chunk2411
import PrimeComplete.A118478Certificate.Block51Chunk2412
import PrimeComplete.A118478Certificate.Block51Chunk2413
import PrimeComplete.A118478Certificate.Block51Chunk2414
import PrimeComplete.A118478Certificate.Block51Chunk2415

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0301 : IndexChecks block51Primes (2^183) block51Pre block51Post 4816 4832 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4816 (4816+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2408
  · exact block51_chunk2409
  · exact block51_chunk2410
  · exact block51_chunk2411
  · exact block51_chunk2412
  · exact block51_chunk2413
  · exact block51_chunk2414
  · exact block51_chunk2415

end PrimeComplete.A118478Certificate.ThresholdTree
