import PrimeComplete.A118478Certificate.Block51Chunk0800
import PrimeComplete.A118478Certificate.Block51Chunk0801
import PrimeComplete.A118478Certificate.Block51Chunk0802
import PrimeComplete.A118478Certificate.Block51Chunk0803
import PrimeComplete.A118478Certificate.Block51Chunk0804
import PrimeComplete.A118478Certificate.Block51Chunk0805
import PrimeComplete.A118478Certificate.Block51Chunk0806
import PrimeComplete.A118478Certificate.Block51Chunk0807

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0100 : IndexChecks block51Primes (2^183) block51Pre block51Post 1600 1616 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1600 (1600+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0800
  · exact block51_chunk0801
  · exact block51_chunk0802
  · exact block51_chunk0803
  · exact block51_chunk0804
  · exact block51_chunk0805
  · exact block51_chunk0806
  · exact block51_chunk0807

end PrimeComplete.A118478Certificate.ThresholdTree
