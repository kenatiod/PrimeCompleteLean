import PrimeComplete.A118478Certificate.Block51Chunk0728
import PrimeComplete.A118478Certificate.Block51Chunk0729
import PrimeComplete.A118478Certificate.Block51Chunk0730
import PrimeComplete.A118478Certificate.Block51Chunk0731
import PrimeComplete.A118478Certificate.Block51Chunk0732
import PrimeComplete.A118478Certificate.Block51Chunk0733
import PrimeComplete.A118478Certificate.Block51Chunk0734
import PrimeComplete.A118478Certificate.Block51Chunk0735

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0091 : IndexChecks block51Primes (2^183) block51Pre block51Post 1456 1472 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1456 (1456+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0728
  · exact block51_chunk0729
  · exact block51_chunk0730
  · exact block51_chunk0731
  · exact block51_chunk0732
  · exact block51_chunk0733
  · exact block51_chunk0734
  · exact block51_chunk0735

end PrimeComplete.A118478Certificate.ThresholdTree
