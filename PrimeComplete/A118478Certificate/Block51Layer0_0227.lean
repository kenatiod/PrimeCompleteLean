import PrimeComplete.A118478Certificate.Block51Chunk1816
import PrimeComplete.A118478Certificate.Block51Chunk1817
import PrimeComplete.A118478Certificate.Block51Chunk1818
import PrimeComplete.A118478Certificate.Block51Chunk1819
import PrimeComplete.A118478Certificate.Block51Chunk1820
import PrimeComplete.A118478Certificate.Block51Chunk1821
import PrimeComplete.A118478Certificate.Block51Chunk1822
import PrimeComplete.A118478Certificate.Block51Chunk1823

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0227 : IndexChecks block51Primes (2^183) block51Pre block51Post 3632 3648 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3632 (3632+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1816
  · exact block51_chunk1817
  · exact block51_chunk1818
  · exact block51_chunk1819
  · exact block51_chunk1820
  · exact block51_chunk1821
  · exact block51_chunk1822
  · exact block51_chunk1823

end PrimeComplete.A118478Certificate.ThresholdTree
