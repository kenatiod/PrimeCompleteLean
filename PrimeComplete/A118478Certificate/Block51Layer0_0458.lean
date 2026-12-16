import PrimeComplete.A118478Certificate.Block51Chunk3664
import PrimeComplete.A118478Certificate.Block51Chunk3665
import PrimeComplete.A118478Certificate.Block51Chunk3666
import PrimeComplete.A118478Certificate.Block51Chunk3667
import PrimeComplete.A118478Certificate.Block51Chunk3668
import PrimeComplete.A118478Certificate.Block51Chunk3669
import PrimeComplete.A118478Certificate.Block51Chunk3670
import PrimeComplete.A118478Certificate.Block51Chunk3671

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0458 : IndexChecks block51Primes (2^183) block51Pre block51Post 7328 7344 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7328 (7328+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3664
  · exact block51_chunk3665
  · exact block51_chunk3666
  · exact block51_chunk3667
  · exact block51_chunk3668
  · exact block51_chunk3669
  · exact block51_chunk3670
  · exact block51_chunk3671

end PrimeComplete.A118478Certificate.ThresholdTree
