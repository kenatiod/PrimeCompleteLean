import PrimeComplete.A118478Certificate.Block51Chunk0536
import PrimeComplete.A118478Certificate.Block51Chunk0537
import PrimeComplete.A118478Certificate.Block51Chunk0538
import PrimeComplete.A118478Certificate.Block51Chunk0539
import PrimeComplete.A118478Certificate.Block51Chunk0540
import PrimeComplete.A118478Certificate.Block51Chunk0541
import PrimeComplete.A118478Certificate.Block51Chunk0542
import PrimeComplete.A118478Certificate.Block51Chunk0543

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0067 : IndexChecks block51Primes (2^183) block51Pre block51Post 1072 1088 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1072 (1072+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0536
  · exact block51_chunk0537
  · exact block51_chunk0538
  · exact block51_chunk0539
  · exact block51_chunk0540
  · exact block51_chunk0541
  · exact block51_chunk0542
  · exact block51_chunk0543

end PrimeComplete.A118478Certificate.ThresholdTree
