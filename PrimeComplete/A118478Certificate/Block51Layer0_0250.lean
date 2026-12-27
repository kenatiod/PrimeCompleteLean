import PrimeComplete.A118478Certificate.Block51Chunk2000
import PrimeComplete.A118478Certificate.Block51Chunk2001
import PrimeComplete.A118478Certificate.Block51Chunk2002
import PrimeComplete.A118478Certificate.Block51Chunk2003
import PrimeComplete.A118478Certificate.Block51Chunk2004
import PrimeComplete.A118478Certificate.Block51Chunk2005
import PrimeComplete.A118478Certificate.Block51Chunk2006
import PrimeComplete.A118478Certificate.Block51Chunk2007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0250 : IndexChecks block51Primes (2^183) block51Pre block51Post 4000 4016 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4000 (4000+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2000
  · exact block51_chunk2001
  · exact block51_chunk2002
  · exact block51_chunk2003
  · exact block51_chunk2004
  · exact block51_chunk2005
  · exact block51_chunk2006
  · exact block51_chunk2007

end PrimeComplete.A118478Certificate.ThresholdTree
