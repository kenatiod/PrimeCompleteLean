import PrimeComplete.A118478Certificate.Block45Chunk480
import PrimeComplete.A118478Certificate.Block45Chunk481
import PrimeComplete.A118478Certificate.Block45Chunk482
import PrimeComplete.A118478Certificate.Block45Chunk483
import PrimeComplete.A118478Certificate.Block45Chunk484
import PrimeComplete.A118478Certificate.Block45Chunk485
import PrimeComplete.A118478Certificate.Block45Chunk486
import PrimeComplete.A118478Certificate.Block45Chunk487

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group60 : IndexChecks block45Primes (2^162) block45Pre block45Post 1920 1952 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1920 (1920+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk480
  · exact block45_chunk481
  · exact block45_chunk482
  · exact block45_chunk483
  · exact block45_chunk484
  · exact block45_chunk485
  · exact block45_chunk486
  · exact block45_chunk487

end PrimeComplete.A118478Certificate.ThresholdTree
