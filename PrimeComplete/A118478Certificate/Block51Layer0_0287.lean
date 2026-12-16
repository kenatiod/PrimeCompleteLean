import PrimeComplete.A118478Certificate.Block51Chunk2296
import PrimeComplete.A118478Certificate.Block51Chunk2297
import PrimeComplete.A118478Certificate.Block51Chunk2298
import PrimeComplete.A118478Certificate.Block51Chunk2299
import PrimeComplete.A118478Certificate.Block51Chunk2300
import PrimeComplete.A118478Certificate.Block51Chunk2301
import PrimeComplete.A118478Certificate.Block51Chunk2302
import PrimeComplete.A118478Certificate.Block51Chunk2303

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0287 : IndexChecks block51Primes (2^183) block51Pre block51Post 4592 4608 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4592 (4592+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2296
  · exact block51_chunk2297
  · exact block51_chunk2298
  · exact block51_chunk2299
  · exact block51_chunk2300
  · exact block51_chunk2301
  · exact block51_chunk2302
  · exact block51_chunk2303

end PrimeComplete.A118478Certificate.ThresholdTree
