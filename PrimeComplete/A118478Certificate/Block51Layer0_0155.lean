import PrimeComplete.A118478Certificate.Block51Chunk1240
import PrimeComplete.A118478Certificate.Block51Chunk1241
import PrimeComplete.A118478Certificate.Block51Chunk1242
import PrimeComplete.A118478Certificate.Block51Chunk1243
import PrimeComplete.A118478Certificate.Block51Chunk1244
import PrimeComplete.A118478Certificate.Block51Chunk1245
import PrimeComplete.A118478Certificate.Block51Chunk1246
import PrimeComplete.A118478Certificate.Block51Chunk1247

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0155 : IndexChecks block51Primes (2^183) block51Pre block51Post 2480 2496 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2480 (2480+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1240
  · exact block51_chunk1241
  · exact block51_chunk1242
  · exact block51_chunk1243
  · exact block51_chunk1244
  · exact block51_chunk1245
  · exact block51_chunk1246
  · exact block51_chunk1247

end PrimeComplete.A118478Certificate.ThresholdTree
