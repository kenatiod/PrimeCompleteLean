import PrimeComplete.A118478Certificate.Block51Chunk3992
import PrimeComplete.A118478Certificate.Block51Chunk3993
import PrimeComplete.A118478Certificate.Block51Chunk3994
import PrimeComplete.A118478Certificate.Block51Chunk3995
import PrimeComplete.A118478Certificate.Block51Chunk3996
import PrimeComplete.A118478Certificate.Block51Chunk3997
import PrimeComplete.A118478Certificate.Block51Chunk3998
import PrimeComplete.A118478Certificate.Block51Chunk3999

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0499 : IndexChecks block51Primes (2^183) block51Pre block51Post 7984 8000 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7984 (7984+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3992
  · exact block51_chunk3993
  · exact block51_chunk3994
  · exact block51_chunk3995
  · exact block51_chunk3996
  · exact block51_chunk3997
  · exact block51_chunk3998
  · exact block51_chunk3999

end PrimeComplete.A118478Certificate.ThresholdTree
