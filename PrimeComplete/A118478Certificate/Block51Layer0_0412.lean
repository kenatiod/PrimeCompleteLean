import PrimeComplete.A118478Certificate.Block51Chunk3296
import PrimeComplete.A118478Certificate.Block51Chunk3297
import PrimeComplete.A118478Certificate.Block51Chunk3298
import PrimeComplete.A118478Certificate.Block51Chunk3299
import PrimeComplete.A118478Certificate.Block51Chunk3300
import PrimeComplete.A118478Certificate.Block51Chunk3301
import PrimeComplete.A118478Certificate.Block51Chunk3302
import PrimeComplete.A118478Certificate.Block51Chunk3303

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0412 : IndexChecks block51Primes (2^183) block51Pre block51Post 6592 6608 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6592 (6592+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3296
  · exact block51_chunk3297
  · exact block51_chunk3298
  · exact block51_chunk3299
  · exact block51_chunk3300
  · exact block51_chunk3301
  · exact block51_chunk3302
  · exact block51_chunk3303

end PrimeComplete.A118478Certificate.ThresholdTree
