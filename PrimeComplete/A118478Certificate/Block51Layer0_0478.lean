import PrimeComplete.A118478Certificate.Block51Chunk3824
import PrimeComplete.A118478Certificate.Block51Chunk3825
import PrimeComplete.A118478Certificate.Block51Chunk3826
import PrimeComplete.A118478Certificate.Block51Chunk3827
import PrimeComplete.A118478Certificate.Block51Chunk3828
import PrimeComplete.A118478Certificate.Block51Chunk3829
import PrimeComplete.A118478Certificate.Block51Chunk3830
import PrimeComplete.A118478Certificate.Block51Chunk3831

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0478 : IndexChecks block51Primes (2^183) block51Pre block51Post 7648 7664 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7648 (7648+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3824
  · exact block51_chunk3825
  · exact block51_chunk3826
  · exact block51_chunk3827
  · exact block51_chunk3828
  · exact block51_chunk3829
  · exact block51_chunk3830
  · exact block51_chunk3831

end PrimeComplete.A118478Certificate.ThresholdTree
