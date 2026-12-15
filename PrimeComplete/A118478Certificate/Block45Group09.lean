import PrimeComplete.A118478Certificate.Block45Chunk072
import PrimeComplete.A118478Certificate.Block45Chunk073
import PrimeComplete.A118478Certificate.Block45Chunk074
import PrimeComplete.A118478Certificate.Block45Chunk075
import PrimeComplete.A118478Certificate.Block45Chunk076
import PrimeComplete.A118478Certificate.Block45Chunk077
import PrimeComplete.A118478Certificate.Block45Chunk078
import PrimeComplete.A118478Certificate.Block45Chunk079

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group09 : IndexChecks block45Primes (2^162) block45Pre block45Post 288 320 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 288 (288+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk072
  · exact block45_chunk073
  · exact block45_chunk074
  · exact block45_chunk075
  · exact block45_chunk076
  · exact block45_chunk077
  · exact block45_chunk078
  · exact block45_chunk079

end PrimeComplete.A118478Certificate.ThresholdTree
