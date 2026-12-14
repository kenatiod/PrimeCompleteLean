import PrimeComplete.A118478Certificate.Block45Chunk048
import PrimeComplete.A118478Certificate.Block45Chunk049
import PrimeComplete.A118478Certificate.Block45Chunk050
import PrimeComplete.A118478Certificate.Block45Chunk051
import PrimeComplete.A118478Certificate.Block45Chunk052
import PrimeComplete.A118478Certificate.Block45Chunk053
import PrimeComplete.A118478Certificate.Block45Chunk054
import PrimeComplete.A118478Certificate.Block45Chunk055

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group06 : IndexChecks block45Primes (2^162) block45Pre block45Post 192 224 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 192 (192+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk048
  · exact block45_chunk049
  · exact block45_chunk050
  · exact block45_chunk051
  · exact block45_chunk052
  · exact block45_chunk053
  · exact block45_chunk054
  · exact block45_chunk055

end PrimeComplete.A118478Certificate.ThresholdTree
