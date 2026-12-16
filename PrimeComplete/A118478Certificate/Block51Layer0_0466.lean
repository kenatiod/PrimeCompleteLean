import PrimeComplete.A118478Certificate.Block51Chunk3728
import PrimeComplete.A118478Certificate.Block51Chunk3729
import PrimeComplete.A118478Certificate.Block51Chunk3730
import PrimeComplete.A118478Certificate.Block51Chunk3731
import PrimeComplete.A118478Certificate.Block51Chunk3732
import PrimeComplete.A118478Certificate.Block51Chunk3733
import PrimeComplete.A118478Certificate.Block51Chunk3734
import PrimeComplete.A118478Certificate.Block51Chunk3735

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0466 : IndexChecks block51Primes (2^183) block51Pre block51Post 7456 7472 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7456 (7456+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3728
  · exact block51_chunk3729
  · exact block51_chunk3730
  · exact block51_chunk3731
  · exact block51_chunk3732
  · exact block51_chunk3733
  · exact block51_chunk3734
  · exact block51_chunk3735

end PrimeComplete.A118478Certificate.ThresholdTree
