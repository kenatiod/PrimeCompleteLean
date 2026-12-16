import PrimeComplete.A118478Certificate.Block51Chunk0504
import PrimeComplete.A118478Certificate.Block51Chunk0505
import PrimeComplete.A118478Certificate.Block51Chunk0506
import PrimeComplete.A118478Certificate.Block51Chunk0507
import PrimeComplete.A118478Certificate.Block51Chunk0508
import PrimeComplete.A118478Certificate.Block51Chunk0509
import PrimeComplete.A118478Certificate.Block51Chunk0510
import PrimeComplete.A118478Certificate.Block51Chunk0511

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0063 : IndexChecks block51Primes (2^183) block51Pre block51Post 1008 1024 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1008 (1008+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0504
  · exact block51_chunk0505
  · exact block51_chunk0506
  · exact block51_chunk0507
  · exact block51_chunk0508
  · exact block51_chunk0509
  · exact block51_chunk0510
  · exact block51_chunk0511

end PrimeComplete.A118478Certificate.ThresholdTree
