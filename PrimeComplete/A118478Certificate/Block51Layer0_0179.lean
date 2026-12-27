import PrimeComplete.A118478Certificate.Block51Chunk1432
import PrimeComplete.A118478Certificate.Block51Chunk1433
import PrimeComplete.A118478Certificate.Block51Chunk1434
import PrimeComplete.A118478Certificate.Block51Chunk1435
import PrimeComplete.A118478Certificate.Block51Chunk1436
import PrimeComplete.A118478Certificate.Block51Chunk1437
import PrimeComplete.A118478Certificate.Block51Chunk1438
import PrimeComplete.A118478Certificate.Block51Chunk1439

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0179 : IndexChecks block51Primes (2^183) block51Pre block51Post 2864 2880 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2864 (2864+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1432
  · exact block51_chunk1433
  · exact block51_chunk1434
  · exact block51_chunk1435
  · exact block51_chunk1436
  · exact block51_chunk1437
  · exact block51_chunk1438
  · exact block51_chunk1439

end PrimeComplete.A118478Certificate.ThresholdTree
