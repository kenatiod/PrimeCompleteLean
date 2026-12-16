import PrimeComplete.A118478Certificate.Block51Chunk1920
import PrimeComplete.A118478Certificate.Block51Chunk1921
import PrimeComplete.A118478Certificate.Block51Chunk1922
import PrimeComplete.A118478Certificate.Block51Chunk1923
import PrimeComplete.A118478Certificate.Block51Chunk1924
import PrimeComplete.A118478Certificate.Block51Chunk1925
import PrimeComplete.A118478Certificate.Block51Chunk1926
import PrimeComplete.A118478Certificate.Block51Chunk1927

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0240 : IndexChecks block51Primes (2^183) block51Pre block51Post 3840 3856 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3840 (3840+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1920
  · exact block51_chunk1921
  · exact block51_chunk1922
  · exact block51_chunk1923
  · exact block51_chunk1924
  · exact block51_chunk1925
  · exact block51_chunk1926
  · exact block51_chunk1927

end PrimeComplete.A118478Certificate.ThresholdTree
