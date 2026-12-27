import PrimeComplete.A118478Certificate.Block51Chunk3040
import PrimeComplete.A118478Certificate.Block51Chunk3041
import PrimeComplete.A118478Certificate.Block51Chunk3042
import PrimeComplete.A118478Certificate.Block51Chunk3043
import PrimeComplete.A118478Certificate.Block51Chunk3044
import PrimeComplete.A118478Certificate.Block51Chunk3045
import PrimeComplete.A118478Certificate.Block51Chunk3046
import PrimeComplete.A118478Certificate.Block51Chunk3047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0380 : IndexChecks block51Primes (2^183) block51Pre block51Post 6080 6096 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6080 (6080+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3040
  · exact block51_chunk3041
  · exact block51_chunk3042
  · exact block51_chunk3043
  · exact block51_chunk3044
  · exact block51_chunk3045
  · exact block51_chunk3046
  · exact block51_chunk3047

end PrimeComplete.A118478Certificate.ThresholdTree
