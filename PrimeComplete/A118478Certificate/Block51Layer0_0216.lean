import PrimeComplete.A118478Certificate.Block51Chunk1728
import PrimeComplete.A118478Certificate.Block51Chunk1729
import PrimeComplete.A118478Certificate.Block51Chunk1730
import PrimeComplete.A118478Certificate.Block51Chunk1731
import PrimeComplete.A118478Certificate.Block51Chunk1732
import PrimeComplete.A118478Certificate.Block51Chunk1733
import PrimeComplete.A118478Certificate.Block51Chunk1734
import PrimeComplete.A118478Certificate.Block51Chunk1735

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0216 : IndexChecks block51Primes (2^183) block51Pre block51Post 3456 3472 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3456 (3456+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1728
  · exact block51_chunk1729
  · exact block51_chunk1730
  · exact block51_chunk1731
  · exact block51_chunk1732
  · exact block51_chunk1733
  · exact block51_chunk1734
  · exact block51_chunk1735

end PrimeComplete.A118478Certificate.ThresholdTree
