import PrimeComplete.A118478Certificate.Block51Chunk1504
import PrimeComplete.A118478Certificate.Block51Chunk1505
import PrimeComplete.A118478Certificate.Block51Chunk1506
import PrimeComplete.A118478Certificate.Block51Chunk1507
import PrimeComplete.A118478Certificate.Block51Chunk1508
import PrimeComplete.A118478Certificate.Block51Chunk1509
import PrimeComplete.A118478Certificate.Block51Chunk1510
import PrimeComplete.A118478Certificate.Block51Chunk1511

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0188 : IndexChecks block51Primes (2^183) block51Pre block51Post 3008 3024 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3008 (3008+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1504
  · exact block51_chunk1505
  · exact block51_chunk1506
  · exact block51_chunk1507
  · exact block51_chunk1508
  · exact block51_chunk1509
  · exact block51_chunk1510
  · exact block51_chunk1511

end PrimeComplete.A118478Certificate.ThresholdTree
