import PrimeComplete.A118478Certificate.Block39Chunk088
import PrimeComplete.A118478Certificate.Block39Chunk089
import PrimeComplete.A118478Certificate.Block39Chunk090
import PrimeComplete.A118478Certificate.Block39Chunk091
import PrimeComplete.A118478Certificate.Block39Chunk092
import PrimeComplete.A118478Certificate.Block39Chunk093
import PrimeComplete.A118478Certificate.Block39Chunk094
import PrimeComplete.A118478Certificate.Block39Chunk095

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group11 : IndexChecks block39Primes (2^142) block39Pre block39Post 352 384 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 352 (352+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk088
  · exact block39_chunk089
  · exact block39_chunk090
  · exact block39_chunk091
  · exact block39_chunk092
  · exact block39_chunk093
  · exact block39_chunk094
  · exact block39_chunk095

end PrimeComplete.A118478Certificate.ThresholdTree
