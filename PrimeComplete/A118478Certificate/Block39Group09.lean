import PrimeComplete.A118478Certificate.Block39Chunk072
import PrimeComplete.A118478Certificate.Block39Chunk073
import PrimeComplete.A118478Certificate.Block39Chunk074
import PrimeComplete.A118478Certificate.Block39Chunk075
import PrimeComplete.A118478Certificate.Block39Chunk076
import PrimeComplete.A118478Certificate.Block39Chunk077
import PrimeComplete.A118478Certificate.Block39Chunk078
import PrimeComplete.A118478Certificate.Block39Chunk079

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group09 : IndexChecks block39Primes (2^142) block39Pre block39Post 288 320 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 288 (288+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk072
  · exact block39_chunk073
  · exact block39_chunk074
  · exact block39_chunk075
  · exact block39_chunk076
  · exact block39_chunk077
  · exact block39_chunk078
  · exact block39_chunk079

end PrimeComplete.A118478Certificate.ThresholdTree
