import PrimeComplete.A118478Certificate.Block51Chunk1992
import PrimeComplete.A118478Certificate.Block51Chunk1993
import PrimeComplete.A118478Certificate.Block51Chunk1994
import PrimeComplete.A118478Certificate.Block51Chunk1995
import PrimeComplete.A118478Certificate.Block51Chunk1996
import PrimeComplete.A118478Certificate.Block51Chunk1997
import PrimeComplete.A118478Certificate.Block51Chunk1998
import PrimeComplete.A118478Certificate.Block51Chunk1999

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0249 : IndexChecks block51Primes (2^183) block51Pre block51Post 3984 4000 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 3984 (3984+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1992
  · exact block51_chunk1993
  · exact block51_chunk1994
  · exact block51_chunk1995
  · exact block51_chunk1996
  · exact block51_chunk1997
  · exact block51_chunk1998
  · exact block51_chunk1999

end PrimeComplete.A118478Certificate.ThresholdTree
