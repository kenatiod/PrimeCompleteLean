import PrimeComplete.A118478Certificate.Block39Chunk104
import PrimeComplete.A118478Certificate.Block39Chunk105
import PrimeComplete.A118478Certificate.Block39Chunk106
import PrimeComplete.A118478Certificate.Block39Chunk107
import PrimeComplete.A118478Certificate.Block39Chunk108
import PrimeComplete.A118478Certificate.Block39Chunk109
import PrimeComplete.A118478Certificate.Block39Chunk110
import PrimeComplete.A118478Certificate.Block39Chunk111

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group13 : IndexChecks block39Primes (2^142) block39Pre block39Post 416 448 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 416 (416+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk104
  · exact block39_chunk105
  · exact block39_chunk106
  · exact block39_chunk107
  · exact block39_chunk108
  · exact block39_chunk109
  · exact block39_chunk110
  · exact block39_chunk111

end PrimeComplete.A118478Certificate.ThresholdTree
