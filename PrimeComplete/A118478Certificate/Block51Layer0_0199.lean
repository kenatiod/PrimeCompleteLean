import PrimeComplete.A118478Certificate.Block51Chunk1592
import PrimeComplete.A118478Certificate.Block51Chunk1593
import PrimeComplete.A118478Certificate.Block51Chunk1594
import PrimeComplete.A118478Certificate.Block51Chunk1595
import PrimeComplete.A118478Certificate.Block51Chunk1596
import PrimeComplete.A118478Certificate.Block51Chunk1597
import PrimeComplete.A118478Certificate.Block51Chunk1598
import PrimeComplete.A118478Certificate.Block51Chunk1599

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0199 : IndexChecks block51Primes (2^183) block51Pre block51Post 3184 3200 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3184 (3184+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1592
  · exact block51_chunk1593
  · exact block51_chunk1594
  · exact block51_chunk1595
  · exact block51_chunk1596
  · exact block51_chunk1597
  · exact block51_chunk1598
  · exact block51_chunk1599

end PrimeComplete.A118478Certificate.ThresholdTree
