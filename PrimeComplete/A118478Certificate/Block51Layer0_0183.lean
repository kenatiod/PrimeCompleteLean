import PrimeComplete.A118478Certificate.Block51Chunk1464
import PrimeComplete.A118478Certificate.Block51Chunk1465
import PrimeComplete.A118478Certificate.Block51Chunk1466
import PrimeComplete.A118478Certificate.Block51Chunk1467
import PrimeComplete.A118478Certificate.Block51Chunk1468
import PrimeComplete.A118478Certificate.Block51Chunk1469
import PrimeComplete.A118478Certificate.Block51Chunk1470
import PrimeComplete.A118478Certificate.Block51Chunk1471

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0183 : IndexChecks block51Primes (2^183) block51Pre block51Post 2928 2944 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2928 (2928+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1464
  · exact block51_chunk1465
  · exact block51_chunk1466
  · exact block51_chunk1467
  · exact block51_chunk1468
  · exact block51_chunk1469
  · exact block51_chunk1470
  · exact block51_chunk1471

end PrimeComplete.A118478Certificate.ThresholdTree
