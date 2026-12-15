import PrimeComplete.A118478Certificate.Block45Chunk104
import PrimeComplete.A118478Certificate.Block45Chunk105
import PrimeComplete.A118478Certificate.Block45Chunk106
import PrimeComplete.A118478Certificate.Block45Chunk107
import PrimeComplete.A118478Certificate.Block45Chunk108
import PrimeComplete.A118478Certificate.Block45Chunk109
import PrimeComplete.A118478Certificate.Block45Chunk110
import PrimeComplete.A118478Certificate.Block45Chunk111

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group13 : IndexChecks block45Primes (2^162) block45Pre block45Post 416 448 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 416 (416+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk104
  · exact block45_chunk105
  · exact block45_chunk106
  · exact block45_chunk107
  · exact block45_chunk108
  · exact block45_chunk109
  · exact block45_chunk110
  · exact block45_chunk111

end PrimeComplete.A118478Certificate.ThresholdTree
