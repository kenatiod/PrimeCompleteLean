import PrimeComplete.A118478Certificate.Block51Chunk0368
import PrimeComplete.A118478Certificate.Block51Chunk0369
import PrimeComplete.A118478Certificate.Block51Chunk0370
import PrimeComplete.A118478Certificate.Block51Chunk0371
import PrimeComplete.A118478Certificate.Block51Chunk0372
import PrimeComplete.A118478Certificate.Block51Chunk0373
import PrimeComplete.A118478Certificate.Block51Chunk0374
import PrimeComplete.A118478Certificate.Block51Chunk0375

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0046 : IndexChecks block51Primes (2^183) block51Pre block51Post 736 752 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 736 (736+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0368
  · exact block51_chunk0369
  · exact block51_chunk0370
  · exact block51_chunk0371
  · exact block51_chunk0372
  · exact block51_chunk0373
  · exact block51_chunk0374
  · exact block51_chunk0375

end PrimeComplete.A118478Certificate.ThresholdTree
