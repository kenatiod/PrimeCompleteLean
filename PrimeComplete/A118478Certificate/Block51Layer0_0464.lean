import PrimeComplete.A118478Certificate.Block51Chunk3712
import PrimeComplete.A118478Certificate.Block51Chunk3713
import PrimeComplete.A118478Certificate.Block51Chunk3714
import PrimeComplete.A118478Certificate.Block51Chunk3715
import PrimeComplete.A118478Certificate.Block51Chunk3716
import PrimeComplete.A118478Certificate.Block51Chunk3717
import PrimeComplete.A118478Certificate.Block51Chunk3718
import PrimeComplete.A118478Certificate.Block51Chunk3719

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0464 : IndexChecks block51Primes (2^183) block51Pre block51Post 7424 7440 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7424 (7424+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3712
  · exact block51_chunk3713
  · exact block51_chunk3714
  · exact block51_chunk3715
  · exact block51_chunk3716
  · exact block51_chunk3717
  · exact block51_chunk3718
  · exact block51_chunk3719

end PrimeComplete.A118478Certificate.ThresholdTree
