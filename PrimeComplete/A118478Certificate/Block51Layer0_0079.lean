import PrimeComplete.A118478Certificate.Block51Chunk0632
import PrimeComplete.A118478Certificate.Block51Chunk0633
import PrimeComplete.A118478Certificate.Block51Chunk0634
import PrimeComplete.A118478Certificate.Block51Chunk0635
import PrimeComplete.A118478Certificate.Block51Chunk0636
import PrimeComplete.A118478Certificate.Block51Chunk0637
import PrimeComplete.A118478Certificate.Block51Chunk0638
import PrimeComplete.A118478Certificate.Block51Chunk0639

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0079 : IndexChecks block51Primes (2^183) block51Pre block51Post 1264 1280 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1264 (1264+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0632
  · exact block51_chunk0633
  · exact block51_chunk0634
  · exact block51_chunk0635
  · exact block51_chunk0636
  · exact block51_chunk0637
  · exact block51_chunk0638
  · exact block51_chunk0639

end PrimeComplete.A118478Certificate.ThresholdTree
