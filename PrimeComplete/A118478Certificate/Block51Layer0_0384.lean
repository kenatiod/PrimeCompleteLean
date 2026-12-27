import PrimeComplete.A118478Certificate.Block51Chunk3072
import PrimeComplete.A118478Certificate.Block51Chunk3073
import PrimeComplete.A118478Certificate.Block51Chunk3074
import PrimeComplete.A118478Certificate.Block51Chunk3075
import PrimeComplete.A118478Certificate.Block51Chunk3076
import PrimeComplete.A118478Certificate.Block51Chunk3077
import PrimeComplete.A118478Certificate.Block51Chunk3078
import PrimeComplete.A118478Certificate.Block51Chunk3079

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0384 : IndexChecks block51Primes (2^183) block51Pre block51Post 6144 6160 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6144 (6144+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3072
  · exact block51_chunk3073
  · exact block51_chunk3074
  · exact block51_chunk3075
  · exact block51_chunk3076
  · exact block51_chunk3077
  · exact block51_chunk3078
  · exact block51_chunk3079

end PrimeComplete.A118478Certificate.ThresholdTree
