import PrimeComplete.A118478Certificate.Block45Chunk000
import PrimeComplete.A118478Certificate.Block45Chunk001
import PrimeComplete.A118478Certificate.Block45Chunk002
import PrimeComplete.A118478Certificate.Block45Chunk003
import PrimeComplete.A118478Certificate.Block45Chunk004
import PrimeComplete.A118478Certificate.Block45Chunk005
import PrimeComplete.A118478Certificate.Block45Chunk006
import PrimeComplete.A118478Certificate.Block45Chunk007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group00 : IndexChecks block45Primes (2^162) block45Pre block45Post 0 32 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 0 (0+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk000
  · exact block45_chunk001
  · exact block45_chunk002
  · exact block45_chunk003
  · exact block45_chunk004
  · exact block45_chunk005
  · exact block45_chunk006
  · exact block45_chunk007

end PrimeComplete.A118478Certificate.ThresholdTree
