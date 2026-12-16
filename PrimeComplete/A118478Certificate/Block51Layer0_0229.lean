import PrimeComplete.A118478Certificate.Block51Chunk1832
import PrimeComplete.A118478Certificate.Block51Chunk1833
import PrimeComplete.A118478Certificate.Block51Chunk1834
import PrimeComplete.A118478Certificate.Block51Chunk1835
import PrimeComplete.A118478Certificate.Block51Chunk1836
import PrimeComplete.A118478Certificate.Block51Chunk1837
import PrimeComplete.A118478Certificate.Block51Chunk1838
import PrimeComplete.A118478Certificate.Block51Chunk1839

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0229 : IndexChecks block51Primes (2^183) block51Pre block51Post 3664 3680 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3664 (3664+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1832
  · exact block51_chunk1833
  · exact block51_chunk1834
  · exact block51_chunk1835
  · exact block51_chunk1836
  · exact block51_chunk1837
  · exact block51_chunk1838
  · exact block51_chunk1839

end PrimeComplete.A118478Certificate.ThresholdTree
