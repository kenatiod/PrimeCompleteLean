import PrimeComplete.A118478Certificate.Block39Chunk000
import PrimeComplete.A118478Certificate.Block39Chunk001
import PrimeComplete.A118478Certificate.Block39Chunk002
import PrimeComplete.A118478Certificate.Block39Chunk003
import PrimeComplete.A118478Certificate.Block39Chunk004
import PrimeComplete.A118478Certificate.Block39Chunk005
import PrimeComplete.A118478Certificate.Block39Chunk006
import PrimeComplete.A118478Certificate.Block39Chunk007

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group00 : IndexChecks block39Primes (2^142) block39Pre block39Post 0 32 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 0 (0+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk000
  · exact block39_chunk001
  · exact block39_chunk002
  · exact block39_chunk003
  · exact block39_chunk004
  · exact block39_chunk005
  · exact block39_chunk006
  · exact block39_chunk007

end PrimeComplete.A118478Certificate.ThresholdTree
