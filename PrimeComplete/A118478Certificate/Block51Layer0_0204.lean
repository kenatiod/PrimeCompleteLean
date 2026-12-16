import PrimeComplete.A118478Certificate.Block51Chunk1632
import PrimeComplete.A118478Certificate.Block51Chunk1633
import PrimeComplete.A118478Certificate.Block51Chunk1634
import PrimeComplete.A118478Certificate.Block51Chunk1635
import PrimeComplete.A118478Certificate.Block51Chunk1636
import PrimeComplete.A118478Certificate.Block51Chunk1637
import PrimeComplete.A118478Certificate.Block51Chunk1638
import PrimeComplete.A118478Certificate.Block51Chunk1639

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0204 : IndexChecks block51Primes (2^183) block51Pre block51Post 3264 3280 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3264 (3264+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1632
  · exact block51_chunk1633
  · exact block51_chunk1634
  · exact block51_chunk1635
  · exact block51_chunk1636
  · exact block51_chunk1637
  · exact block51_chunk1638
  · exact block51_chunk1639

end PrimeComplete.A118478Certificate.ThresholdTree
