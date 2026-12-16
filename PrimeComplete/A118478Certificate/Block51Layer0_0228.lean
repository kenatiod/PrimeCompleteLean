import PrimeComplete.A118478Certificate.Block51Chunk1824
import PrimeComplete.A118478Certificate.Block51Chunk1825
import PrimeComplete.A118478Certificate.Block51Chunk1826
import PrimeComplete.A118478Certificate.Block51Chunk1827
import PrimeComplete.A118478Certificate.Block51Chunk1828
import PrimeComplete.A118478Certificate.Block51Chunk1829
import PrimeComplete.A118478Certificate.Block51Chunk1830
import PrimeComplete.A118478Certificate.Block51Chunk1831

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0228 : IndexChecks block51Primes (2^183) block51Pre block51Post 3648 3664 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3648 (3648+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1824
  · exact block51_chunk1825
  · exact block51_chunk1826
  · exact block51_chunk1827
  · exact block51_chunk1828
  · exact block51_chunk1829
  · exact block51_chunk1830
  · exact block51_chunk1831

end PrimeComplete.A118478Certificate.ThresholdTree
