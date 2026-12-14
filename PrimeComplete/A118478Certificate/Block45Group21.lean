import PrimeComplete.A118478Certificate.Block45Chunk168
import PrimeComplete.A118478Certificate.Block45Chunk169
import PrimeComplete.A118478Certificate.Block45Chunk170
import PrimeComplete.A118478Certificate.Block45Chunk171
import PrimeComplete.A118478Certificate.Block45Chunk172
import PrimeComplete.A118478Certificate.Block45Chunk173
import PrimeComplete.A118478Certificate.Block45Chunk174
import PrimeComplete.A118478Certificate.Block45Chunk175

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group21 : IndexChecks block45Primes (2^162) block45Pre block45Post 672 704 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 672 (672+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk168
  · exact block45_chunk169
  · exact block45_chunk170
  · exact block45_chunk171
  · exact block45_chunk172
  · exact block45_chunk173
  · exact block45_chunk174
  · exact block45_chunk175

end PrimeComplete.A118478Certificate.ThresholdTree
