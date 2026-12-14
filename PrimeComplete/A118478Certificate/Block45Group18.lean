import PrimeComplete.A118478Certificate.Block45Chunk144
import PrimeComplete.A118478Certificate.Block45Chunk145
import PrimeComplete.A118478Certificate.Block45Chunk146
import PrimeComplete.A118478Certificate.Block45Chunk147
import PrimeComplete.A118478Certificate.Block45Chunk148
import PrimeComplete.A118478Certificate.Block45Chunk149
import PrimeComplete.A118478Certificate.Block45Chunk150
import PrimeComplete.A118478Certificate.Block45Chunk151

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group18 : IndexChecks block45Primes (2^162) block45Pre block45Post 576 608 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 576 (576+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk144
  · exact block45_chunk145
  · exact block45_chunk146
  · exact block45_chunk147
  · exact block45_chunk148
  · exact block45_chunk149
  · exact block45_chunk150
  · exact block45_chunk151

end PrimeComplete.A118478Certificate.ThresholdTree
