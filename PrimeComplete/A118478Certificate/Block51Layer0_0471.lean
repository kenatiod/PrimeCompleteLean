import PrimeComplete.A118478Certificate.Block51Chunk3768
import PrimeComplete.A118478Certificate.Block51Chunk3769
import PrimeComplete.A118478Certificate.Block51Chunk3770
import PrimeComplete.A118478Certificate.Block51Chunk3771
import PrimeComplete.A118478Certificate.Block51Chunk3772
import PrimeComplete.A118478Certificate.Block51Chunk3773
import PrimeComplete.A118478Certificate.Block51Chunk3774
import PrimeComplete.A118478Certificate.Block51Chunk3775

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0471 : IndexChecks block51Primes (2^183) block51Pre block51Post 7536 7552 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7536 (7536+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3768
  · exact block51_chunk3769
  · exact block51_chunk3770
  · exact block51_chunk3771
  · exact block51_chunk3772
  · exact block51_chunk3773
  · exact block51_chunk3774
  · exact block51_chunk3775

end PrimeComplete.A118478Certificate.ThresholdTree
