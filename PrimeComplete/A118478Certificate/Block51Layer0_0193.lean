import PrimeComplete.A118478Certificate.Block51Chunk1544
import PrimeComplete.A118478Certificate.Block51Chunk1545
import PrimeComplete.A118478Certificate.Block51Chunk1546
import PrimeComplete.A118478Certificate.Block51Chunk1547
import PrimeComplete.A118478Certificate.Block51Chunk1548
import PrimeComplete.A118478Certificate.Block51Chunk1549
import PrimeComplete.A118478Certificate.Block51Chunk1550
import PrimeComplete.A118478Certificate.Block51Chunk1551

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0193 : IndexChecks block51Primes (2^183) block51Pre block51Post 3088 3104 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3088 (3088+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1544
  · exact block51_chunk1545
  · exact block51_chunk1546
  · exact block51_chunk1547
  · exact block51_chunk1548
  · exact block51_chunk1549
  · exact block51_chunk1550
  · exact block51_chunk1551

end PrimeComplete.A118478Certificate.ThresholdTree
