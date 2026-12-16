import PrimeComplete.A118478Certificate.Block51Chunk3576
import PrimeComplete.A118478Certificate.Block51Chunk3577
import PrimeComplete.A118478Certificate.Block51Chunk3578
import PrimeComplete.A118478Certificate.Block51Chunk3579
import PrimeComplete.A118478Certificate.Block51Chunk3580
import PrimeComplete.A118478Certificate.Block51Chunk3581
import PrimeComplete.A118478Certificate.Block51Chunk3582
import PrimeComplete.A118478Certificate.Block51Chunk3583

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0447 : IndexChecks block51Primes (2^183) block51Pre block51Post 7152 7168 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7152 (7152+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3576
  · exact block51_chunk3577
  · exact block51_chunk3578
  · exact block51_chunk3579
  · exact block51_chunk3580
  · exact block51_chunk3581
  · exact block51_chunk3582
  · exact block51_chunk3583

end PrimeComplete.A118478Certificate.ThresholdTree
