import PrimeComplete.A118478Certificate.Block51Chunk3008
import PrimeComplete.A118478Certificate.Block51Chunk3009
import PrimeComplete.A118478Certificate.Block51Chunk3010
import PrimeComplete.A118478Certificate.Block51Chunk3011
import PrimeComplete.A118478Certificate.Block51Chunk3012
import PrimeComplete.A118478Certificate.Block51Chunk3013
import PrimeComplete.A118478Certificate.Block51Chunk3014
import PrimeComplete.A118478Certificate.Block51Chunk3015

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0376 : IndexChecks block51Primes (2^183) block51Pre block51Post 6016 6032 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6016 (6016+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3008
  · exact block51_chunk3009
  · exact block51_chunk3010
  · exact block51_chunk3011
  · exact block51_chunk3012
  · exact block51_chunk3013
  · exact block51_chunk3014
  · exact block51_chunk3015

end PrimeComplete.A118478Certificate.ThresholdTree
