import PrimeComplete.A118478Certificate.Block51Chunk3336
import PrimeComplete.A118478Certificate.Block51Chunk3337
import PrimeComplete.A118478Certificate.Block51Chunk3338
import PrimeComplete.A118478Certificate.Block51Chunk3339
import PrimeComplete.A118478Certificate.Block51Chunk3340
import PrimeComplete.A118478Certificate.Block51Chunk3341
import PrimeComplete.A118478Certificate.Block51Chunk3342
import PrimeComplete.A118478Certificate.Block51Chunk3343

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0417 : IndexChecks block51Primes (2^183) block51Pre block51Post 6672 6688 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6672 (6672+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3336
  · exact block51_chunk3337
  · exact block51_chunk3338
  · exact block51_chunk3339
  · exact block51_chunk3340
  · exact block51_chunk3341
  · exact block51_chunk3342
  · exact block51_chunk3343

end PrimeComplete.A118478Certificate.ThresholdTree
