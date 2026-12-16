import PrimeComplete.A118478Certificate.Block51Chunk0712
import PrimeComplete.A118478Certificate.Block51Chunk0713
import PrimeComplete.A118478Certificate.Block51Chunk0714
import PrimeComplete.A118478Certificate.Block51Chunk0715
import PrimeComplete.A118478Certificate.Block51Chunk0716
import PrimeComplete.A118478Certificate.Block51Chunk0717
import PrimeComplete.A118478Certificate.Block51Chunk0718
import PrimeComplete.A118478Certificate.Block51Chunk0719

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0089 : IndexChecks block51Primes (2^183) block51Pre block51Post 1424 1440 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1424 (1424+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0712
  · exact block51_chunk0713
  · exact block51_chunk0714
  · exact block51_chunk0715
  · exact block51_chunk0716
  · exact block51_chunk0717
  · exact block51_chunk0718
  · exact block51_chunk0719

end PrimeComplete.A118478Certificate.ThresholdTree
