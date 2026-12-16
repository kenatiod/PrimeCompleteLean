import PrimeComplete.A118478Certificate.Block51Chunk1200
import PrimeComplete.A118478Certificate.Block51Chunk1201
import PrimeComplete.A118478Certificate.Block51Chunk1202
import PrimeComplete.A118478Certificate.Block51Chunk1203
import PrimeComplete.A118478Certificate.Block51Chunk1204
import PrimeComplete.A118478Certificate.Block51Chunk1205
import PrimeComplete.A118478Certificate.Block51Chunk1206
import PrimeComplete.A118478Certificate.Block51Chunk1207

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0150 : IndexChecks block51Primes (2^183) block51Pre block51Post 2400 2416 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2400 (2400+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1200
  · exact block51_chunk1201
  · exact block51_chunk1202
  · exact block51_chunk1203
  · exact block51_chunk1204
  · exact block51_chunk1205
  · exact block51_chunk1206
  · exact block51_chunk1207

end PrimeComplete.A118478Certificate.ThresholdTree
