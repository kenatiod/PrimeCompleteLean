import PrimeComplete.A118478Certificate.Block51Chunk1968
import PrimeComplete.A118478Certificate.Block51Chunk1969
import PrimeComplete.A118478Certificate.Block51Chunk1970
import PrimeComplete.A118478Certificate.Block51Chunk1971
import PrimeComplete.A118478Certificate.Block51Chunk1972
import PrimeComplete.A118478Certificate.Block51Chunk1973
import PrimeComplete.A118478Certificate.Block51Chunk1974
import PrimeComplete.A118478Certificate.Block51Chunk1975

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0246 : IndexChecks block51Primes (2^183) block51Pre block51Post 3936 3952 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3936 (3936+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1968
  · exact block51_chunk1969
  · exact block51_chunk1970
  · exact block51_chunk1971
  · exact block51_chunk1972
  · exact block51_chunk1973
  · exact block51_chunk1974
  · exact block51_chunk1975

end PrimeComplete.A118478Certificate.ThresholdTree
