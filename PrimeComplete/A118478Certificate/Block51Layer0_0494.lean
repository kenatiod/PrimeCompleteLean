import PrimeComplete.A118478Certificate.Block51Chunk3952
import PrimeComplete.A118478Certificate.Block51Chunk3953
import PrimeComplete.A118478Certificate.Block51Chunk3954
import PrimeComplete.A118478Certificate.Block51Chunk3955
import PrimeComplete.A118478Certificate.Block51Chunk3956
import PrimeComplete.A118478Certificate.Block51Chunk3957
import PrimeComplete.A118478Certificate.Block51Chunk3958
import PrimeComplete.A118478Certificate.Block51Chunk3959

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0494 : IndexChecks block51Primes (2^183) block51Pre block51Post 7904 7920 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7904 (7904+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3952
  · exact block51_chunk3953
  · exact block51_chunk3954
  · exact block51_chunk3955
  · exact block51_chunk3956
  · exact block51_chunk3957
  · exact block51_chunk3958
  · exact block51_chunk3959

end PrimeComplete.A118478Certificate.ThresholdTree
