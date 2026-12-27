import PrimeComplete.A118478Certificate.Block51Chunk0992
import PrimeComplete.A118478Certificate.Block51Chunk0993
import PrimeComplete.A118478Certificate.Block51Chunk0994
import PrimeComplete.A118478Certificate.Block51Chunk0995
import PrimeComplete.A118478Certificate.Block51Chunk0996
import PrimeComplete.A118478Certificate.Block51Chunk0997
import PrimeComplete.A118478Certificate.Block51Chunk0998
import PrimeComplete.A118478Certificate.Block51Chunk0999

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0124 : IndexChecks block51Primes (2^183) block51Pre block51Post 1984 2000 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1984 (1984+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0992
  · exact block51_chunk0993
  · exact block51_chunk0994
  · exact block51_chunk0995
  · exact block51_chunk0996
  · exact block51_chunk0997
  · exact block51_chunk0998
  · exact block51_chunk0999

end PrimeComplete.A118478Certificate.ThresholdTree
