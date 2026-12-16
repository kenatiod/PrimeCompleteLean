import PrimeComplete.A118478Certificate.Block51Chunk1008
import PrimeComplete.A118478Certificate.Block51Chunk1009
import PrimeComplete.A118478Certificate.Block51Chunk1010
import PrimeComplete.A118478Certificate.Block51Chunk1011
import PrimeComplete.A118478Certificate.Block51Chunk1012
import PrimeComplete.A118478Certificate.Block51Chunk1013
import PrimeComplete.A118478Certificate.Block51Chunk1014
import PrimeComplete.A118478Certificate.Block51Chunk1015

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0126 : IndexChecks block51Primes (2^183) block51Pre block51Post 2016 2032 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2016 (2016+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1008
  · exact block51_chunk1009
  · exact block51_chunk1010
  · exact block51_chunk1011
  · exact block51_chunk1012
  · exact block51_chunk1013
  · exact block51_chunk1014
  · exact block51_chunk1015

end PrimeComplete.A118478Certificate.ThresholdTree
