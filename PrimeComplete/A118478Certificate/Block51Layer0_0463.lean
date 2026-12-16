import PrimeComplete.A118478Certificate.Block51Chunk3704
import PrimeComplete.A118478Certificate.Block51Chunk3705
import PrimeComplete.A118478Certificate.Block51Chunk3706
import PrimeComplete.A118478Certificate.Block51Chunk3707
import PrimeComplete.A118478Certificate.Block51Chunk3708
import PrimeComplete.A118478Certificate.Block51Chunk3709
import PrimeComplete.A118478Certificate.Block51Chunk3710
import PrimeComplete.A118478Certificate.Block51Chunk3711

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0463 : IndexChecks block51Primes (2^183) block51Pre block51Post 7408 7424 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7408 (7408+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3704
  · exact block51_chunk3705
  · exact block51_chunk3706
  · exact block51_chunk3707
  · exact block51_chunk3708
  · exact block51_chunk3709
  · exact block51_chunk3710
  · exact block51_chunk3711

end PrimeComplete.A118478Certificate.ThresholdTree
