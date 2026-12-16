import PrimeComplete.A118478Certificate.Block51Chunk3600
import PrimeComplete.A118478Certificate.Block51Chunk3601
import PrimeComplete.A118478Certificate.Block51Chunk3602
import PrimeComplete.A118478Certificate.Block51Chunk3603
import PrimeComplete.A118478Certificate.Block51Chunk3604
import PrimeComplete.A118478Certificate.Block51Chunk3605
import PrimeComplete.A118478Certificate.Block51Chunk3606
import PrimeComplete.A118478Certificate.Block51Chunk3607

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0450 : IndexChecks block51Primes (2^183) block51Pre block51Post 7200 7216 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7200 (7200+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3600
  · exact block51_chunk3601
  · exact block51_chunk3602
  · exact block51_chunk3603
  · exact block51_chunk3604
  · exact block51_chunk3605
  · exact block51_chunk3606
  · exact block51_chunk3607

end PrimeComplete.A118478Certificate.ThresholdTree
