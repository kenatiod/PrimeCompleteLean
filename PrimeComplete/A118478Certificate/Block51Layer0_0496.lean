import PrimeComplete.A118478Certificate.Block51Chunk3968
import PrimeComplete.A118478Certificate.Block51Chunk3969
import PrimeComplete.A118478Certificate.Block51Chunk3970
import PrimeComplete.A118478Certificate.Block51Chunk3971
import PrimeComplete.A118478Certificate.Block51Chunk3972
import PrimeComplete.A118478Certificate.Block51Chunk3973
import PrimeComplete.A118478Certificate.Block51Chunk3974
import PrimeComplete.A118478Certificate.Block51Chunk3975

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0496 : IndexChecks block51Primes (2^183) block51Pre block51Post 7936 7952 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7936 (7936+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3968
  · exact block51_chunk3969
  · exact block51_chunk3970
  · exact block51_chunk3971
  · exact block51_chunk3972
  · exact block51_chunk3973
  · exact block51_chunk3974
  · exact block51_chunk3975

end PrimeComplete.A118478Certificate.ThresholdTree
