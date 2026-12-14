import PrimeComplete.A118478Certificate.Block39Chunk096
import PrimeComplete.A118478Certificate.Block39Chunk097
import PrimeComplete.A118478Certificate.Block39Chunk098
import PrimeComplete.A118478Certificate.Block39Chunk099
import PrimeComplete.A118478Certificate.Block39Chunk100
import PrimeComplete.A118478Certificate.Block39Chunk101
import PrimeComplete.A118478Certificate.Block39Chunk102
import PrimeComplete.A118478Certificate.Block39Chunk103

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group12 : IndexChecks block39Primes (2^142) block39Pre block39Post 384 416 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 384 (384+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk096
  · exact block39_chunk097
  · exact block39_chunk098
  · exact block39_chunk099
  · exact block39_chunk100
  · exact block39_chunk101
  · exact block39_chunk102
  · exact block39_chunk103

end PrimeComplete.A118478Certificate.ThresholdTree
