import PrimeComplete.A118478Certificate.Block51Chunk3384
import PrimeComplete.A118478Certificate.Block51Chunk3385
import PrimeComplete.A118478Certificate.Block51Chunk3386
import PrimeComplete.A118478Certificate.Block51Chunk3387
import PrimeComplete.A118478Certificate.Block51Chunk3388
import PrimeComplete.A118478Certificate.Block51Chunk3389
import PrimeComplete.A118478Certificate.Block51Chunk3390
import PrimeComplete.A118478Certificate.Block51Chunk3391

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0423 : IndexChecks block51Primes (2^183) block51Pre block51Post 6768 6784 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6768 (6768+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3384
  · exact block51_chunk3385
  · exact block51_chunk3386
  · exact block51_chunk3387
  · exact block51_chunk3388
  · exact block51_chunk3389
  · exact block51_chunk3390
  · exact block51_chunk3391

end PrimeComplete.A118478Certificate.ThresholdTree
