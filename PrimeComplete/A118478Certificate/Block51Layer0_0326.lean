import PrimeComplete.A118478Certificate.Block51Chunk2608
import PrimeComplete.A118478Certificate.Block51Chunk2609
import PrimeComplete.A118478Certificate.Block51Chunk2610
import PrimeComplete.A118478Certificate.Block51Chunk2611
import PrimeComplete.A118478Certificate.Block51Chunk2612
import PrimeComplete.A118478Certificate.Block51Chunk2613
import PrimeComplete.A118478Certificate.Block51Chunk2614
import PrimeComplete.A118478Certificate.Block51Chunk2615

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0326 : IndexChecks block51Primes (2^183) block51Pre block51Post 5216 5232 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5216 (5216+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2608
  · exact block51_chunk2609
  · exact block51_chunk2610
  · exact block51_chunk2611
  · exact block51_chunk2612
  · exact block51_chunk2613
  · exact block51_chunk2614
  · exact block51_chunk2615

end PrimeComplete.A118478Certificate.ThresholdTree
