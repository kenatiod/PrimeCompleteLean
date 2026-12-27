import PrimeComplete.A118478Certificate.Block51Chunk1608
import PrimeComplete.A118478Certificate.Block51Chunk1609
import PrimeComplete.A118478Certificate.Block51Chunk1610
import PrimeComplete.A118478Certificate.Block51Chunk1611
import PrimeComplete.A118478Certificate.Block51Chunk1612
import PrimeComplete.A118478Certificate.Block51Chunk1613
import PrimeComplete.A118478Certificate.Block51Chunk1614
import PrimeComplete.A118478Certificate.Block51Chunk1615

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0201 : IndexChecks block51Primes (2^183) block51Pre block51Post 3216 3232 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3216 (3216+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1608
  · exact block51_chunk1609
  · exact block51_chunk1610
  · exact block51_chunk1611
  · exact block51_chunk1612
  · exact block51_chunk1613
  · exact block51_chunk1614
  · exact block51_chunk1615

end PrimeComplete.A118478Certificate.ThresholdTree
