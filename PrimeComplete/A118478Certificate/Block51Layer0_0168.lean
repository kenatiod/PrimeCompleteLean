import PrimeComplete.A118478Certificate.Block51Chunk1344
import PrimeComplete.A118478Certificate.Block51Chunk1345
import PrimeComplete.A118478Certificate.Block51Chunk1346
import PrimeComplete.A118478Certificate.Block51Chunk1347
import PrimeComplete.A118478Certificate.Block51Chunk1348
import PrimeComplete.A118478Certificate.Block51Chunk1349
import PrimeComplete.A118478Certificate.Block51Chunk1350
import PrimeComplete.A118478Certificate.Block51Chunk1351

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0168 : IndexChecks block51Primes (2^183) block51Pre block51Post 2688 2704 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2688 (2688+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1344
  · exact block51_chunk1345
  · exact block51_chunk1346
  · exact block51_chunk1347
  · exact block51_chunk1348
  · exact block51_chunk1349
  · exact block51_chunk1350
  · exact block51_chunk1351

end PrimeComplete.A118478Certificate.ThresholdTree
