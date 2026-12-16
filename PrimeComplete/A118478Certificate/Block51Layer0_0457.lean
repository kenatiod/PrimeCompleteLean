import PrimeComplete.A118478Certificate.Block51Chunk3656
import PrimeComplete.A118478Certificate.Block51Chunk3657
import PrimeComplete.A118478Certificate.Block51Chunk3658
import PrimeComplete.A118478Certificate.Block51Chunk3659
import PrimeComplete.A118478Certificate.Block51Chunk3660
import PrimeComplete.A118478Certificate.Block51Chunk3661
import PrimeComplete.A118478Certificate.Block51Chunk3662
import PrimeComplete.A118478Certificate.Block51Chunk3663

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0457 : IndexChecks block51Primes (2^183) block51Pre block51Post 7312 7328 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7312 (7312+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3656
  · exact block51_chunk3657
  · exact block51_chunk3658
  · exact block51_chunk3659
  · exact block51_chunk3660
  · exact block51_chunk3661
  · exact block51_chunk3662
  · exact block51_chunk3663

end PrimeComplete.A118478Certificate.ThresholdTree
