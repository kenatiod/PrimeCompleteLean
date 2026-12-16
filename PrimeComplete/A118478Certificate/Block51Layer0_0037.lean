import PrimeComplete.A118478Certificate.Block51Chunk0296
import PrimeComplete.A118478Certificate.Block51Chunk0297
import PrimeComplete.A118478Certificate.Block51Chunk0298
import PrimeComplete.A118478Certificate.Block51Chunk0299
import PrimeComplete.A118478Certificate.Block51Chunk0300
import PrimeComplete.A118478Certificate.Block51Chunk0301
import PrimeComplete.A118478Certificate.Block51Chunk0302
import PrimeComplete.A118478Certificate.Block51Chunk0303

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0037 : IndexChecks block51Primes (2^183) block51Pre block51Post 592 608 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 592 (592+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0296
  · exact block51_chunk0297
  · exact block51_chunk0298
  · exact block51_chunk0299
  · exact block51_chunk0300
  · exact block51_chunk0301
  · exact block51_chunk0302
  · exact block51_chunk0303

end PrimeComplete.A118478Certificate.ThresholdTree
