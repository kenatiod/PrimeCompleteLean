import PrimeComplete.A118478Certificate.Block51Chunk3888
import PrimeComplete.A118478Certificate.Block51Chunk3889
import PrimeComplete.A118478Certificate.Block51Chunk3890
import PrimeComplete.A118478Certificate.Block51Chunk3891
import PrimeComplete.A118478Certificate.Block51Chunk3892
import PrimeComplete.A118478Certificate.Block51Chunk3893
import PrimeComplete.A118478Certificate.Block51Chunk3894
import PrimeComplete.A118478Certificate.Block51Chunk3895

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0486 : IndexChecks block51Primes (2^183) block51Pre block51Post 7776 7792 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7776 (7776+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3888
  · exact block51_chunk3889
  · exact block51_chunk3890
  · exact block51_chunk3891
  · exact block51_chunk3892
  · exact block51_chunk3893
  · exact block51_chunk3894
  · exact block51_chunk3895

end PrimeComplete.A118478Certificate.ThresholdTree
