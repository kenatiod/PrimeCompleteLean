import PrimeComplete.A118478Certificate.Block45Chunk088
import PrimeComplete.A118478Certificate.Block45Chunk089
import PrimeComplete.A118478Certificate.Block45Chunk090
import PrimeComplete.A118478Certificate.Block45Chunk091
import PrimeComplete.A118478Certificate.Block45Chunk092
import PrimeComplete.A118478Certificate.Block45Chunk093
import PrimeComplete.A118478Certificate.Block45Chunk094
import PrimeComplete.A118478Certificate.Block45Chunk095

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group11 : IndexChecks block45Primes (2^162) block45Pre block45Post 352 384 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 352 (352+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk088
  · exact block45_chunk089
  · exact block45_chunk090
  · exact block45_chunk091
  · exact block45_chunk092
  · exact block45_chunk093
  · exact block45_chunk094
  · exact block45_chunk095

end PrimeComplete.A118478Certificate.ThresholdTree
