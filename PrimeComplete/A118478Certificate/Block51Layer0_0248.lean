import PrimeComplete.A118478Certificate.Block51Chunk1984
import PrimeComplete.A118478Certificate.Block51Chunk1985
import PrimeComplete.A118478Certificate.Block51Chunk1986
import PrimeComplete.A118478Certificate.Block51Chunk1987
import PrimeComplete.A118478Certificate.Block51Chunk1988
import PrimeComplete.A118478Certificate.Block51Chunk1989
import PrimeComplete.A118478Certificate.Block51Chunk1990
import PrimeComplete.A118478Certificate.Block51Chunk1991

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0248 : IndexChecks block51Primes (2^183) block51Pre block51Post 3968 3984 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3968 (3968+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1984
  · exact block51_chunk1985
  · exact block51_chunk1986
  · exact block51_chunk1987
  · exact block51_chunk1988
  · exact block51_chunk1989
  · exact block51_chunk1990
  · exact block51_chunk1991

end PrimeComplete.A118478Certificate.ThresholdTree
