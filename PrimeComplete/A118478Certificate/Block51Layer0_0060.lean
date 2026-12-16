import PrimeComplete.A118478Certificate.Block51Chunk0480
import PrimeComplete.A118478Certificate.Block51Chunk0481
import PrimeComplete.A118478Certificate.Block51Chunk0482
import PrimeComplete.A118478Certificate.Block51Chunk0483
import PrimeComplete.A118478Certificate.Block51Chunk0484
import PrimeComplete.A118478Certificate.Block51Chunk0485
import PrimeComplete.A118478Certificate.Block51Chunk0486
import PrimeComplete.A118478Certificate.Block51Chunk0487

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0060 : IndexChecks block51Primes (2^183) block51Pre block51Post 960 976 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 960 (960+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0480
  · exact block51_chunk0481
  · exact block51_chunk0482
  · exact block51_chunk0483
  · exact block51_chunk0484
  · exact block51_chunk0485
  · exact block51_chunk0486
  · exact block51_chunk0487

end PrimeComplete.A118478Certificate.ThresholdTree
