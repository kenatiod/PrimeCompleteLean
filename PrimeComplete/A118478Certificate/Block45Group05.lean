import PrimeComplete.A118478Certificate.Block45Chunk040
import PrimeComplete.A118478Certificate.Block45Chunk041
import PrimeComplete.A118478Certificate.Block45Chunk042
import PrimeComplete.A118478Certificate.Block45Chunk043
import PrimeComplete.A118478Certificate.Block45Chunk044
import PrimeComplete.A118478Certificate.Block45Chunk045
import PrimeComplete.A118478Certificate.Block45Chunk046
import PrimeComplete.A118478Certificate.Block45Chunk047

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group05 : IndexChecks block45Primes (2^162) block45Pre block45Post 160 192 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 160 (160+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk040
  · exact block45_chunk041
  · exact block45_chunk042
  · exact block45_chunk043
  · exact block45_chunk044
  · exact block45_chunk045
  · exact block45_chunk046
  · exact block45_chunk047

end PrimeComplete.A118478Certificate.ThresholdTree
