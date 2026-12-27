import PrimeComplete.A118478Certificate.Block51Chunk3760
import PrimeComplete.A118478Certificate.Block51Chunk3761
import PrimeComplete.A118478Certificate.Block51Chunk3762
import PrimeComplete.A118478Certificate.Block51Chunk3763
import PrimeComplete.A118478Certificate.Block51Chunk3764
import PrimeComplete.A118478Certificate.Block51Chunk3765
import PrimeComplete.A118478Certificate.Block51Chunk3766
import PrimeComplete.A118478Certificate.Block51Chunk3767

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0470 : IndexChecks block51Primes (2^183) block51Pre block51Post 7520 7536 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7520 (7520+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3760
  · exact block51_chunk3761
  · exact block51_chunk3762
  · exact block51_chunk3763
  · exact block51_chunk3764
  · exact block51_chunk3765
  · exact block51_chunk3766
  · exact block51_chunk3767

end PrimeComplete.A118478Certificate.ThresholdTree
