import PrimeComplete.A118478Certificate.Block51Chunk2344
import PrimeComplete.A118478Certificate.Block51Chunk2345
import PrimeComplete.A118478Certificate.Block51Chunk2346
import PrimeComplete.A118478Certificate.Block51Chunk2347
import PrimeComplete.A118478Certificate.Block51Chunk2348
import PrimeComplete.A118478Certificate.Block51Chunk2349
import PrimeComplete.A118478Certificate.Block51Chunk2350
import PrimeComplete.A118478Certificate.Block51Chunk2351

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0293 : IndexChecks block51Primes (2^183) block51Pre block51Post 4688 4704 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4688 (4688+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2344
  · exact block51_chunk2345
  · exact block51_chunk2346
  · exact block51_chunk2347
  · exact block51_chunk2348
  · exact block51_chunk2349
  · exact block51_chunk2350
  · exact block51_chunk2351

end PrimeComplete.A118478Certificate.ThresholdTree
