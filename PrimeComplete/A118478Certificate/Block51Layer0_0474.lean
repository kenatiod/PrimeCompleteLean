import PrimeComplete.A118478Certificate.Block51Chunk3792
import PrimeComplete.A118478Certificate.Block51Chunk3793
import PrimeComplete.A118478Certificate.Block51Chunk3794
import PrimeComplete.A118478Certificate.Block51Chunk3795
import PrimeComplete.A118478Certificate.Block51Chunk3796
import PrimeComplete.A118478Certificate.Block51Chunk3797
import PrimeComplete.A118478Certificate.Block51Chunk3798
import PrimeComplete.A118478Certificate.Block51Chunk3799

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0474 : IndexChecks block51Primes (2^183) block51Pre block51Post 7584 7600 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7584 (7584+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3792
  · exact block51_chunk3793
  · exact block51_chunk3794
  · exact block51_chunk3795
  · exact block51_chunk3796
  · exact block51_chunk3797
  · exact block51_chunk3798
  · exact block51_chunk3799

end PrimeComplete.A118478Certificate.ThresholdTree
