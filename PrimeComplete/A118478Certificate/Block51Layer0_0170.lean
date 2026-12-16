import PrimeComplete.A118478Certificate.Block51Chunk1360
import PrimeComplete.A118478Certificate.Block51Chunk1361
import PrimeComplete.A118478Certificate.Block51Chunk1362
import PrimeComplete.A118478Certificate.Block51Chunk1363
import PrimeComplete.A118478Certificate.Block51Chunk1364
import PrimeComplete.A118478Certificate.Block51Chunk1365
import PrimeComplete.A118478Certificate.Block51Chunk1366
import PrimeComplete.A118478Certificate.Block51Chunk1367

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0170 : IndexChecks block51Primes (2^183) block51Pre block51Post 2720 2736 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2720 (2720+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1360
  · exact block51_chunk1361
  · exact block51_chunk1362
  · exact block51_chunk1363
  · exact block51_chunk1364
  · exact block51_chunk1365
  · exact block51_chunk1366
  · exact block51_chunk1367

end PrimeComplete.A118478Certificate.ThresholdTree
