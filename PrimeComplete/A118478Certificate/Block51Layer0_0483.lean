import PrimeComplete.A118478Certificate.Block51Chunk3864
import PrimeComplete.A118478Certificate.Block51Chunk3865
import PrimeComplete.A118478Certificate.Block51Chunk3866
import PrimeComplete.A118478Certificate.Block51Chunk3867
import PrimeComplete.A118478Certificate.Block51Chunk3868
import PrimeComplete.A118478Certificate.Block51Chunk3869
import PrimeComplete.A118478Certificate.Block51Chunk3870
import PrimeComplete.A118478Certificate.Block51Chunk3871

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0483 : IndexChecks block51Primes (2^183) block51Pre block51Post 7728 7744 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7728 (7728+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3864
  · exact block51_chunk3865
  · exact block51_chunk3866
  · exact block51_chunk3867
  · exact block51_chunk3868
  · exact block51_chunk3869
  · exact block51_chunk3870
  · exact block51_chunk3871

end PrimeComplete.A118478Certificate.ThresholdTree
