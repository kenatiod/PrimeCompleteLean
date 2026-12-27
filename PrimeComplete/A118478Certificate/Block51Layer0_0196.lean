import PrimeComplete.A118478Certificate.Block51Chunk1568
import PrimeComplete.A118478Certificate.Block51Chunk1569
import PrimeComplete.A118478Certificate.Block51Chunk1570
import PrimeComplete.A118478Certificate.Block51Chunk1571
import PrimeComplete.A118478Certificate.Block51Chunk1572
import PrimeComplete.A118478Certificate.Block51Chunk1573
import PrimeComplete.A118478Certificate.Block51Chunk1574
import PrimeComplete.A118478Certificate.Block51Chunk1575

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0196 : IndexChecks block51Primes (2^183) block51Pre block51Post 3136 3152 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3136 (3136+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1568
  · exact block51_chunk1569
  · exact block51_chunk1570
  · exact block51_chunk1571
  · exact block51_chunk1572
  · exact block51_chunk1573
  · exact block51_chunk1574
  · exact block51_chunk1575

end PrimeComplete.A118478Certificate.ThresholdTree
