import PrimeComplete.A118478Certificate.Block51Chunk1192
import PrimeComplete.A118478Certificate.Block51Chunk1193
import PrimeComplete.A118478Certificate.Block51Chunk1194
import PrimeComplete.A118478Certificate.Block51Chunk1195
import PrimeComplete.A118478Certificate.Block51Chunk1196
import PrimeComplete.A118478Certificate.Block51Chunk1197
import PrimeComplete.A118478Certificate.Block51Chunk1198
import PrimeComplete.A118478Certificate.Block51Chunk1199

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0149 : IndexChecks block51Primes (2^183) block51Pre block51Post 2384 2400 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2384 (2384+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1192
  · exact block51_chunk1193
  · exact block51_chunk1194
  · exact block51_chunk1195
  · exact block51_chunk1196
  · exact block51_chunk1197
  · exact block51_chunk1198
  · exact block51_chunk1199

end PrimeComplete.A118478Certificate.ThresholdTree
