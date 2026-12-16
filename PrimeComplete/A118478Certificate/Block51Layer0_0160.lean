import PrimeComplete.A118478Certificate.Block51Chunk1280
import PrimeComplete.A118478Certificate.Block51Chunk1281
import PrimeComplete.A118478Certificate.Block51Chunk1282
import PrimeComplete.A118478Certificate.Block51Chunk1283
import PrimeComplete.A118478Certificate.Block51Chunk1284
import PrimeComplete.A118478Certificate.Block51Chunk1285
import PrimeComplete.A118478Certificate.Block51Chunk1286
import PrimeComplete.A118478Certificate.Block51Chunk1287

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0160 : IndexChecks block51Primes (2^183) block51Pre block51Post 2560 2576 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2560 (2560+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1280
  · exact block51_chunk1281
  · exact block51_chunk1282
  · exact block51_chunk1283
  · exact block51_chunk1284
  · exact block51_chunk1285
  · exact block51_chunk1286
  · exact block51_chunk1287

end PrimeComplete.A118478Certificate.ThresholdTree
