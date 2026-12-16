import PrimeComplete.A118478Certificate.Block51Chunk2008
import PrimeComplete.A118478Certificate.Block51Chunk2009
import PrimeComplete.A118478Certificate.Block51Chunk2010
import PrimeComplete.A118478Certificate.Block51Chunk2011
import PrimeComplete.A118478Certificate.Block51Chunk2012
import PrimeComplete.A118478Certificate.Block51Chunk2013
import PrimeComplete.A118478Certificate.Block51Chunk2014
import PrimeComplete.A118478Certificate.Block51Chunk2015

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0251 : IndexChecks block51Primes (2^183) block51Pre block51Post 4016 4032 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 4016 (4016+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2008
  · exact block51_chunk2009
  · exact block51_chunk2010
  · exact block51_chunk2011
  · exact block51_chunk2012
  · exact block51_chunk2013
  · exact block51_chunk2014
  · exact block51_chunk2015

end PrimeComplete.A118478Certificate.ThresholdTree
