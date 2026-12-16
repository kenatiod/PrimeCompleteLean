import PrimeComplete.A118478Certificate.Block51Chunk3672
import PrimeComplete.A118478Certificate.Block51Chunk3673
import PrimeComplete.A118478Certificate.Block51Chunk3674
import PrimeComplete.A118478Certificate.Block51Chunk3675
import PrimeComplete.A118478Certificate.Block51Chunk3676
import PrimeComplete.A118478Certificate.Block51Chunk3677
import PrimeComplete.A118478Certificate.Block51Chunk3678
import PrimeComplete.A118478Certificate.Block51Chunk3679

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0459 : IndexChecks block51Primes (2^183) block51Pre block51Post 7344 7360 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7344 (7344+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3672
  · exact block51_chunk3673
  · exact block51_chunk3674
  · exact block51_chunk3675
  · exact block51_chunk3676
  · exact block51_chunk3677
  · exact block51_chunk3678
  · exact block51_chunk3679

end PrimeComplete.A118478Certificate.ThresholdTree
