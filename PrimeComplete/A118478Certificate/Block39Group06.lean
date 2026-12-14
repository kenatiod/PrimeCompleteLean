import PrimeComplete.A118478Certificate.Block39Chunk048
import PrimeComplete.A118478Certificate.Block39Chunk049
import PrimeComplete.A118478Certificate.Block39Chunk050
import PrimeComplete.A118478Certificate.Block39Chunk051
import PrimeComplete.A118478Certificate.Block39Chunk052
import PrimeComplete.A118478Certificate.Block39Chunk053
import PrimeComplete.A118478Certificate.Block39Chunk054
import PrimeComplete.A118478Certificate.Block39Chunk055

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block39_group06 : IndexChecks block39Primes (2^142) block39Pre block39Post 192 224 := by
  change IndexChecks block39Primes (2^142) block39Pre block39Post 192 (192+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block39_chunk048
  · exact block39_chunk049
  · exact block39_chunk050
  · exact block39_chunk051
  · exact block39_chunk052
  · exact block39_chunk053
  · exact block39_chunk054
  · exact block39_chunk055

end PrimeComplete.A118478Certificate.ThresholdTree
