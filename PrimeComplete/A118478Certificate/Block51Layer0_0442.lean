import PrimeComplete.A118478Certificate.Block51Chunk3536
import PrimeComplete.A118478Certificate.Block51Chunk3537
import PrimeComplete.A118478Certificate.Block51Chunk3538
import PrimeComplete.A118478Certificate.Block51Chunk3539
import PrimeComplete.A118478Certificate.Block51Chunk3540
import PrimeComplete.A118478Certificate.Block51Chunk3541
import PrimeComplete.A118478Certificate.Block51Chunk3542
import PrimeComplete.A118478Certificate.Block51Chunk3543

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0442 : IndexChecks block51Primes (2^183) block51Pre block51Post 7072 7088 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7072 (7072+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3536
  · exact block51_chunk3537
  · exact block51_chunk3538
  · exact block51_chunk3539
  · exact block51_chunk3540
  · exact block51_chunk3541
  · exact block51_chunk3542
  · exact block51_chunk3543

end PrimeComplete.A118478Certificate.ThresholdTree
