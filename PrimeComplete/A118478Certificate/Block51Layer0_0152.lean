import PrimeComplete.A118478Certificate.Block51Chunk1216
import PrimeComplete.A118478Certificate.Block51Chunk1217
import PrimeComplete.A118478Certificate.Block51Chunk1218
import PrimeComplete.A118478Certificate.Block51Chunk1219
import PrimeComplete.A118478Certificate.Block51Chunk1220
import PrimeComplete.A118478Certificate.Block51Chunk1221
import PrimeComplete.A118478Certificate.Block51Chunk1222
import PrimeComplete.A118478Certificate.Block51Chunk1223

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0152 : IndexChecks block51Primes (2^183) block51Pre block51Post 2432 2448 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2432 (2432+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1216
  · exact block51_chunk1217
  · exact block51_chunk1218
  · exact block51_chunk1219
  · exact block51_chunk1220
  · exact block51_chunk1221
  · exact block51_chunk1222
  · exact block51_chunk1223

end PrimeComplete.A118478Certificate.ThresholdTree
