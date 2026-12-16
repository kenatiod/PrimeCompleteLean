import PrimeComplete.A118478Certificate.Block51Chunk2992
import PrimeComplete.A118478Certificate.Block51Chunk2993
import PrimeComplete.A118478Certificate.Block51Chunk2994
import PrimeComplete.A118478Certificate.Block51Chunk2995
import PrimeComplete.A118478Certificate.Block51Chunk2996
import PrimeComplete.A118478Certificate.Block51Chunk2997
import PrimeComplete.A118478Certificate.Block51Chunk2998
import PrimeComplete.A118478Certificate.Block51Chunk2999

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0374 : IndexChecks block51Primes (2^183) block51Pre block51Post 5984 6000 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5984 (5984+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2992
  · exact block51_chunk2993
  · exact block51_chunk2994
  · exact block51_chunk2995
  · exact block51_chunk2996
  · exact block51_chunk2997
  · exact block51_chunk2998
  · exact block51_chunk2999

end PrimeComplete.A118478Certificate.ThresholdTree
