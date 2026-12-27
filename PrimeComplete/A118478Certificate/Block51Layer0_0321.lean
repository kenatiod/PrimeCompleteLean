import PrimeComplete.A118478Certificate.Block51Chunk2568
import PrimeComplete.A118478Certificate.Block51Chunk2569
import PrimeComplete.A118478Certificate.Block51Chunk2570
import PrimeComplete.A118478Certificate.Block51Chunk2571
import PrimeComplete.A118478Certificate.Block51Chunk2572
import PrimeComplete.A118478Certificate.Block51Chunk2573
import PrimeComplete.A118478Certificate.Block51Chunk2574
import PrimeComplete.A118478Certificate.Block51Chunk2575

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0321 : IndexChecks block51Primes (2^183) block51Pre block51Post 5136 5152 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5136 (5136+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2568
  · exact block51_chunk2569
  · exact block51_chunk2570
  · exact block51_chunk2571
  · exact block51_chunk2572
  · exact block51_chunk2573
  · exact block51_chunk2574
  · exact block51_chunk2575

end PrimeComplete.A118478Certificate.ThresholdTree
