import PrimeComplete.A118478Certificate.Block45Chunk488
import PrimeComplete.A118478Certificate.Block45Chunk489
import PrimeComplete.A118478Certificate.Block45Chunk490
import PrimeComplete.A118478Certificate.Block45Chunk491
import PrimeComplete.A118478Certificate.Block45Chunk492
import PrimeComplete.A118478Certificate.Block45Chunk493
import PrimeComplete.A118478Certificate.Block45Chunk494
import PrimeComplete.A118478Certificate.Block45Chunk495

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group61 : IndexChecks block45Primes (2^162) block45Pre block45Post 1952 1984 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1952 (1952+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk488
  · exact block45_chunk489
  · exact block45_chunk490
  · exact block45_chunk491
  · exact block45_chunk492
  · exact block45_chunk493
  · exact block45_chunk494
  · exact block45_chunk495

end PrimeComplete.A118478Certificate.ThresholdTree
