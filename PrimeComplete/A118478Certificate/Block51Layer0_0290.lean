import PrimeComplete.A118478Certificate.Block51Chunk2320
import PrimeComplete.A118478Certificate.Block51Chunk2321
import PrimeComplete.A118478Certificate.Block51Chunk2322
import PrimeComplete.A118478Certificate.Block51Chunk2323
import PrimeComplete.A118478Certificate.Block51Chunk2324
import PrimeComplete.A118478Certificate.Block51Chunk2325
import PrimeComplete.A118478Certificate.Block51Chunk2326
import PrimeComplete.A118478Certificate.Block51Chunk2327

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0290 : IndexChecks block51Primes (2^183) block51Pre block51Post 4640 4656 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4640 (4640+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2320
  · exact block51_chunk2321
  · exact block51_chunk2322
  · exact block51_chunk2323
  · exact block51_chunk2324
  · exact block51_chunk2325
  · exact block51_chunk2326
  · exact block51_chunk2327

end PrimeComplete.A118478Certificate.ThresholdTree
