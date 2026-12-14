import PrimeComplete.A118478Certificate.Block45Chunk096
import PrimeComplete.A118478Certificate.Block45Chunk097
import PrimeComplete.A118478Certificate.Block45Chunk098
import PrimeComplete.A118478Certificate.Block45Chunk099
import PrimeComplete.A118478Certificate.Block45Chunk100
import PrimeComplete.A118478Certificate.Block45Chunk101
import PrimeComplete.A118478Certificate.Block45Chunk102
import PrimeComplete.A118478Certificate.Block45Chunk103

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group12 : IndexChecks block45Primes (2^162) block45Pre block45Post 384 416 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 384 (384+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk096
  · exact block45_chunk097
  · exact block45_chunk098
  · exact block45_chunk099
  · exact block45_chunk100
  · exact block45_chunk101
  · exact block45_chunk102
  · exact block45_chunk103

end PrimeComplete.A118478Certificate.ThresholdTree
