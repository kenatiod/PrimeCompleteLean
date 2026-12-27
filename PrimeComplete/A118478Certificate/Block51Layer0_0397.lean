import PrimeComplete.A118478Certificate.Block51Chunk3176
import PrimeComplete.A118478Certificate.Block51Chunk3177
import PrimeComplete.A118478Certificate.Block51Chunk3178
import PrimeComplete.A118478Certificate.Block51Chunk3179
import PrimeComplete.A118478Certificate.Block51Chunk3180
import PrimeComplete.A118478Certificate.Block51Chunk3181
import PrimeComplete.A118478Certificate.Block51Chunk3182
import PrimeComplete.A118478Certificate.Block51Chunk3183

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0397 : IndexChecks block51Primes (2^183) block51Pre block51Post 6352 6368 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 6352 (6352+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3176
  · exact block51_chunk3177
  · exact block51_chunk3178
  · exact block51_chunk3179
  · exact block51_chunk3180
  · exact block51_chunk3181
  · exact block51_chunk3182
  · exact block51_chunk3183

end PrimeComplete.A118478Certificate.ThresholdTree
