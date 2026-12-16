import PrimeComplete.A118478Certificate.Block51Chunk2600
import PrimeComplete.A118478Certificate.Block51Chunk2601
import PrimeComplete.A118478Certificate.Block51Chunk2602
import PrimeComplete.A118478Certificate.Block51Chunk2603
import PrimeComplete.A118478Certificate.Block51Chunk2604
import PrimeComplete.A118478Certificate.Block51Chunk2605
import PrimeComplete.A118478Certificate.Block51Chunk2606
import PrimeComplete.A118478Certificate.Block51Chunk2607

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0325 : IndexChecks block51Primes (2^183) block51Pre block51Post 5200 5216 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5200 (5200+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2600
  · exact block51_chunk2601
  · exact block51_chunk2602
  · exact block51_chunk2603
  · exact block51_chunk2604
  · exact block51_chunk2605
  · exact block51_chunk2606
  · exact block51_chunk2607

end PrimeComplete.A118478Certificate.ThresholdTree
