import PrimeComplete.A118478Certificate.Block51Chunk1456
import PrimeComplete.A118478Certificate.Block51Chunk1457
import PrimeComplete.A118478Certificate.Block51Chunk1458
import PrimeComplete.A118478Certificate.Block51Chunk1459
import PrimeComplete.A118478Certificate.Block51Chunk1460
import PrimeComplete.A118478Certificate.Block51Chunk1461
import PrimeComplete.A118478Certificate.Block51Chunk1462
import PrimeComplete.A118478Certificate.Block51Chunk1463

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0182 : IndexChecks block51Primes (2^183) block51Pre block51Post 2912 2928 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2912 (2912+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1456
  · exact block51_chunk1457
  · exact block51_chunk1458
  · exact block51_chunk1459
  · exact block51_chunk1460
  · exact block51_chunk1461
  · exact block51_chunk1462
  · exact block51_chunk1463

end PrimeComplete.A118478Certificate.ThresholdTree
