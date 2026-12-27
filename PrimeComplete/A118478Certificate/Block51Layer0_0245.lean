import PrimeComplete.A118478Certificate.Block51Chunk1960
import PrimeComplete.A118478Certificate.Block51Chunk1961
import PrimeComplete.A118478Certificate.Block51Chunk1962
import PrimeComplete.A118478Certificate.Block51Chunk1963
import PrimeComplete.A118478Certificate.Block51Chunk1964
import PrimeComplete.A118478Certificate.Block51Chunk1965
import PrimeComplete.A118478Certificate.Block51Chunk1966
import PrimeComplete.A118478Certificate.Block51Chunk1967

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0245 : IndexChecks block51Primes (2^183) block51Pre block51Post 3920 3936 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3920 (3920+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1960
  · exact block51_chunk1961
  · exact block51_chunk1962
  · exact block51_chunk1963
  · exact block51_chunk1964
  · exact block51_chunk1965
  · exact block51_chunk1966
  · exact block51_chunk1967

end PrimeComplete.A118478Certificate.ThresholdTree
