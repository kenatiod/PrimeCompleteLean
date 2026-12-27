import PrimeComplete.A118478Certificate.Block51Chunk0608
import PrimeComplete.A118478Certificate.Block51Chunk0609
import PrimeComplete.A118478Certificate.Block51Chunk0610
import PrimeComplete.A118478Certificate.Block51Chunk0611
import PrimeComplete.A118478Certificate.Block51Chunk0612
import PrimeComplete.A118478Certificate.Block51Chunk0613
import PrimeComplete.A118478Certificate.Block51Chunk0614
import PrimeComplete.A118478Certificate.Block51Chunk0615

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0076 : IndexChecks block51Primes (2^183) block51Pre block51Post 1216 1232 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1216 (1216+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0608
  · exact block51_chunk0609
  · exact block51_chunk0610
  · exact block51_chunk0611
  · exact block51_chunk0612
  · exact block51_chunk0613
  · exact block51_chunk0614
  · exact block51_chunk0615

end PrimeComplete.A118478Certificate.ThresholdTree
