import PrimeComplete.A118478Certificate.Block51Chunk3816
import PrimeComplete.A118478Certificate.Block51Chunk3817
import PrimeComplete.A118478Certificate.Block51Chunk3818
import PrimeComplete.A118478Certificate.Block51Chunk3819
import PrimeComplete.A118478Certificate.Block51Chunk3820
import PrimeComplete.A118478Certificate.Block51Chunk3821
import PrimeComplete.A118478Certificate.Block51Chunk3822
import PrimeComplete.A118478Certificate.Block51Chunk3823

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0477 : IndexChecks block51Primes (2^183) block51Pre block51Post 7632 7648 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7632 (7632+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3816
  · exact block51_chunk3817
  · exact block51_chunk3818
  · exact block51_chunk3819
  · exact block51_chunk3820
  · exact block51_chunk3821
  · exact block51_chunk3822
  · exact block51_chunk3823

end PrimeComplete.A118478Certificate.ThresholdTree
