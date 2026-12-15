import PrimeComplete.A118478Certificate.Block45Chunk328
import PrimeComplete.A118478Certificate.Block45Chunk329
import PrimeComplete.A118478Certificate.Block45Chunk330
import PrimeComplete.A118478Certificate.Block45Chunk331
import PrimeComplete.A118478Certificate.Block45Chunk332
import PrimeComplete.A118478Certificate.Block45Chunk333
import PrimeComplete.A118478Certificate.Block45Chunk334
import PrimeComplete.A118478Certificate.Block45Chunk335

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_group41 : IndexChecks block45Primes (2^162) block45Pre block45Post 1312 1344 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1312 (1312+8*4)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_chunk328
  · exact block45_chunk329
  · exact block45_chunk330
  · exact block45_chunk331
  · exact block45_chunk332
  · exact block45_chunk333
  · exact block45_chunk334
  · exact block45_chunk335

end PrimeComplete.A118478Certificate.ThresholdTree
