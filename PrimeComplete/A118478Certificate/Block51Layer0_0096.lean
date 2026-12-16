import PrimeComplete.A118478Certificate.Block51Chunk0768
import PrimeComplete.A118478Certificate.Block51Chunk0769
import PrimeComplete.A118478Certificate.Block51Chunk0770
import PrimeComplete.A118478Certificate.Block51Chunk0771
import PrimeComplete.A118478Certificate.Block51Chunk0772
import PrimeComplete.A118478Certificate.Block51Chunk0773
import PrimeComplete.A118478Certificate.Block51Chunk0774
import PrimeComplete.A118478Certificate.Block51Chunk0775

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0096 : IndexChecks block51Primes (2^183) block51Pre block51Post 1536 1552 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1536 (1536+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0768
  · exact block51_chunk0769
  · exact block51_chunk0770
  · exact block51_chunk0771
  · exact block51_chunk0772
  · exact block51_chunk0773
  · exact block51_chunk0774
  · exact block51_chunk0775

end PrimeComplete.A118478Certificate.ThresholdTree
