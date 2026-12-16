import PrimeComplete.A118478Certificate.Block51Chunk0656
import PrimeComplete.A118478Certificate.Block51Chunk0657
import PrimeComplete.A118478Certificate.Block51Chunk0658
import PrimeComplete.A118478Certificate.Block51Chunk0659
import PrimeComplete.A118478Certificate.Block51Chunk0660
import PrimeComplete.A118478Certificate.Block51Chunk0661
import PrimeComplete.A118478Certificate.Block51Chunk0662
import PrimeComplete.A118478Certificate.Block51Chunk0663

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0082 : IndexChecks block51Primes (2^183) block51Pre block51Post 1312 1328 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1312 (1312+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0656
  · exact block51_chunk0657
  · exact block51_chunk0658
  · exact block51_chunk0659
  · exact block51_chunk0660
  · exact block51_chunk0661
  · exact block51_chunk0662
  · exact block51_chunk0663

end PrimeComplete.A118478Certificate.ThresholdTree
