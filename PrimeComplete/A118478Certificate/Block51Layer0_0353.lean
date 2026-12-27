import PrimeComplete.A118478Certificate.Block51Chunk2824
import PrimeComplete.A118478Certificate.Block51Chunk2825
import PrimeComplete.A118478Certificate.Block51Chunk2826
import PrimeComplete.A118478Certificate.Block51Chunk2827
import PrimeComplete.A118478Certificate.Block51Chunk2828
import PrimeComplete.A118478Certificate.Block51Chunk2829
import PrimeComplete.A118478Certificate.Block51Chunk2830
import PrimeComplete.A118478Certificate.Block51Chunk2831

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0353 : IndexChecks block51Primes (2^183) block51Pre block51Post 5648 5664 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5648 (5648+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2824
  · exact block51_chunk2825
  · exact block51_chunk2826
  · exact block51_chunk2827
  · exact block51_chunk2828
  · exact block51_chunk2829
  · exact block51_chunk2830
  · exact block51_chunk2831

end PrimeComplete.A118478Certificate.ThresholdTree
