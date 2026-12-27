import PrimeComplete.A118478Certificate.Block51Chunk1680
import PrimeComplete.A118478Certificate.Block51Chunk1681
import PrimeComplete.A118478Certificate.Block51Chunk1682
import PrimeComplete.A118478Certificate.Block51Chunk1683
import PrimeComplete.A118478Certificate.Block51Chunk1684
import PrimeComplete.A118478Certificate.Block51Chunk1685
import PrimeComplete.A118478Certificate.Block51Chunk1686
import PrimeComplete.A118478Certificate.Block51Chunk1687

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0210 : IndexChecks block51Primes (2^183) block51Pre block51Post 3360 3376 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3360 (3360+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1680
  · exact block51_chunk1681
  · exact block51_chunk1682
  · exact block51_chunk1683
  · exact block51_chunk1684
  · exact block51_chunk1685
  · exact block51_chunk1686
  · exact block51_chunk1687

end PrimeComplete.A118478Certificate.ThresholdTree
