import PrimeComplete.A118478Certificate.Block51Chunk2888
import PrimeComplete.A118478Certificate.Block51Chunk2889
import PrimeComplete.A118478Certificate.Block51Chunk2890
import PrimeComplete.A118478Certificate.Block51Chunk2891
import PrimeComplete.A118478Certificate.Block51Chunk2892
import PrimeComplete.A118478Certificate.Block51Chunk2893
import PrimeComplete.A118478Certificate.Block51Chunk2894
import PrimeComplete.A118478Certificate.Block51Chunk2895

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0361 : IndexChecks block51Primes (2^183) block51Pre block51Post 5776 5792 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5776 (5776+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2888
  · exact block51_chunk2889
  · exact block51_chunk2890
  · exact block51_chunk2891
  · exact block51_chunk2892
  · exact block51_chunk2893
  · exact block51_chunk2894
  · exact block51_chunk2895

end PrimeComplete.A118478Certificate.ThresholdTree
