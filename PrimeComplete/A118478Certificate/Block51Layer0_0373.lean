import PrimeComplete.A118478Certificate.Block51Chunk2984
import PrimeComplete.A118478Certificate.Block51Chunk2985
import PrimeComplete.A118478Certificate.Block51Chunk2986
import PrimeComplete.A118478Certificate.Block51Chunk2987
import PrimeComplete.A118478Certificate.Block51Chunk2988
import PrimeComplete.A118478Certificate.Block51Chunk2989
import PrimeComplete.A118478Certificate.Block51Chunk2990
import PrimeComplete.A118478Certificate.Block51Chunk2991

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0373 : IndexChecks block51Primes (2^183) block51Pre block51Post 5968 5984 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5968 (5968+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2984
  · exact block51_chunk2985
  · exact block51_chunk2986
  · exact block51_chunk2987
  · exact block51_chunk2988
  · exact block51_chunk2989
  · exact block51_chunk2990
  · exact block51_chunk2991

end PrimeComplete.A118478Certificate.ThresholdTree
