import PrimeComplete.A118478Certificate.Block51Chunk3800
import PrimeComplete.A118478Certificate.Block51Chunk3801
import PrimeComplete.A118478Certificate.Block51Chunk3802
import PrimeComplete.A118478Certificate.Block51Chunk3803
import PrimeComplete.A118478Certificate.Block51Chunk3804
import PrimeComplete.A118478Certificate.Block51Chunk3805
import PrimeComplete.A118478Certificate.Block51Chunk3806
import PrimeComplete.A118478Certificate.Block51Chunk3807

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0475 : IndexChecks block51Primes (2^183) block51Pre block51Post 7600 7616 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7600 (7600+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3800
  · exact block51_chunk3801
  · exact block51_chunk3802
  · exact block51_chunk3803
  · exact block51_chunk3804
  · exact block51_chunk3805
  · exact block51_chunk3806
  · exact block51_chunk3807

end PrimeComplete.A118478Certificate.ThresholdTree
