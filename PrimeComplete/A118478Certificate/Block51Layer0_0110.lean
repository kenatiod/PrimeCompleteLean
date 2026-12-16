import PrimeComplete.A118478Certificate.Block51Chunk0880
import PrimeComplete.A118478Certificate.Block51Chunk0881
import PrimeComplete.A118478Certificate.Block51Chunk0882
import PrimeComplete.A118478Certificate.Block51Chunk0883
import PrimeComplete.A118478Certificate.Block51Chunk0884
import PrimeComplete.A118478Certificate.Block51Chunk0885
import PrimeComplete.A118478Certificate.Block51Chunk0886
import PrimeComplete.A118478Certificate.Block51Chunk0887

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0110 : IndexChecks block51Primes (2^183) block51Pre block51Post 1760 1776 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1760 (1760+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0880
  · exact block51_chunk0881
  · exact block51_chunk0882
  · exact block51_chunk0883
  · exact block51_chunk0884
  · exact block51_chunk0885
  · exact block51_chunk0886
  · exact block51_chunk0887

end PrimeComplete.A118478Certificate.ThresholdTree
