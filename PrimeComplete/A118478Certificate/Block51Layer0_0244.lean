import PrimeComplete.A118478Certificate.Block51Chunk1952
import PrimeComplete.A118478Certificate.Block51Chunk1953
import PrimeComplete.A118478Certificate.Block51Chunk1954
import PrimeComplete.A118478Certificate.Block51Chunk1955
import PrimeComplete.A118478Certificate.Block51Chunk1956
import PrimeComplete.A118478Certificate.Block51Chunk1957
import PrimeComplete.A118478Certificate.Block51Chunk1958
import PrimeComplete.A118478Certificate.Block51Chunk1959

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0244 : IndexChecks block51Primes (2^183) block51Pre block51Post 3904 3920 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3904 (3904+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1952
  · exact block51_chunk1953
  · exact block51_chunk1954
  · exact block51_chunk1955
  · exact block51_chunk1956
  · exact block51_chunk1957
  · exact block51_chunk1958
  · exact block51_chunk1959

end PrimeComplete.A118478Certificate.ThresholdTree
