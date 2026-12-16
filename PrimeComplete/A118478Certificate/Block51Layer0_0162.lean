import PrimeComplete.A118478Certificate.Block51Chunk1296
import PrimeComplete.A118478Certificate.Block51Chunk1297
import PrimeComplete.A118478Certificate.Block51Chunk1298
import PrimeComplete.A118478Certificate.Block51Chunk1299
import PrimeComplete.A118478Certificate.Block51Chunk1300
import PrimeComplete.A118478Certificate.Block51Chunk1301
import PrimeComplete.A118478Certificate.Block51Chunk1302
import PrimeComplete.A118478Certificate.Block51Chunk1303

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0162 : IndexChecks block51Primes (2^183) block51Pre block51Post 2592 2608 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2592 (2592+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1296
  · exact block51_chunk1297
  · exact block51_chunk1298
  · exact block51_chunk1299
  · exact block51_chunk1300
  · exact block51_chunk1301
  · exact block51_chunk1302
  · exact block51_chunk1303

end PrimeComplete.A118478Certificate.ThresholdTree
