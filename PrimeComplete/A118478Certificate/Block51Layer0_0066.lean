import PrimeComplete.A118478Certificate.Block51Chunk0528
import PrimeComplete.A118478Certificate.Block51Chunk0529
import PrimeComplete.A118478Certificate.Block51Chunk0530
import PrimeComplete.A118478Certificate.Block51Chunk0531
import PrimeComplete.A118478Certificate.Block51Chunk0532
import PrimeComplete.A118478Certificate.Block51Chunk0533
import PrimeComplete.A118478Certificate.Block51Chunk0534
import PrimeComplete.A118478Certificate.Block51Chunk0535

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0066 : IndexChecks block51Primes (2^183) block51Pre block51Post 1056 1072 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1056 (1056+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0528
  · exact block51_chunk0529
  · exact block51_chunk0530
  · exact block51_chunk0531
  · exact block51_chunk0532
  · exact block51_chunk0533
  · exact block51_chunk0534
  · exact block51_chunk0535

end PrimeComplete.A118478Certificate.ThresholdTree
