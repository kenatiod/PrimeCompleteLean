import PrimeComplete.A118478Certificate.Block51Chunk1688
import PrimeComplete.A118478Certificate.Block51Chunk1689
import PrimeComplete.A118478Certificate.Block51Chunk1690
import PrimeComplete.A118478Certificate.Block51Chunk1691
import PrimeComplete.A118478Certificate.Block51Chunk1692
import PrimeComplete.A118478Certificate.Block51Chunk1693
import PrimeComplete.A118478Certificate.Block51Chunk1694
import PrimeComplete.A118478Certificate.Block51Chunk1695

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0211 : IndexChecks block51Primes (2^183) block51Pre block51Post 3376 3392 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3376 (3376+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1688
  · exact block51_chunk1689
  · exact block51_chunk1690
  · exact block51_chunk1691
  · exact block51_chunk1692
  · exact block51_chunk1693
  · exact block51_chunk1694
  · exact block51_chunk1695

end PrimeComplete.A118478Certificate.ThresholdTree
