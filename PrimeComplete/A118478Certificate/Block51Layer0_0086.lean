import PrimeComplete.A118478Certificate.Block51Chunk0688
import PrimeComplete.A118478Certificate.Block51Chunk0689
import PrimeComplete.A118478Certificate.Block51Chunk0690
import PrimeComplete.A118478Certificate.Block51Chunk0691
import PrimeComplete.A118478Certificate.Block51Chunk0692
import PrimeComplete.A118478Certificate.Block51Chunk0693
import PrimeComplete.A118478Certificate.Block51Chunk0694
import PrimeComplete.A118478Certificate.Block51Chunk0695

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0086 : IndexChecks block51Primes (2^183) block51Pre block51Post 1376 1392 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1376 (1376+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0688
  · exact block51_chunk0689
  · exact block51_chunk0690
  · exact block51_chunk0691
  · exact block51_chunk0692
  · exact block51_chunk0693
  · exact block51_chunk0694
  · exact block51_chunk0695

end PrimeComplete.A118478Certificate.ThresholdTree
