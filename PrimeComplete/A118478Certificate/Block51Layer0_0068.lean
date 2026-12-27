import PrimeComplete.A118478Certificate.Block51Chunk0544
import PrimeComplete.A118478Certificate.Block51Chunk0545
import PrimeComplete.A118478Certificate.Block51Chunk0546
import PrimeComplete.A118478Certificate.Block51Chunk0547
import PrimeComplete.A118478Certificate.Block51Chunk0548
import PrimeComplete.A118478Certificate.Block51Chunk0549
import PrimeComplete.A118478Certificate.Block51Chunk0550
import PrimeComplete.A118478Certificate.Block51Chunk0551

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0068 : IndexChecks block51Primes (2^183) block51Pre block51Post 1088 1104 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1088 (1088+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0544
  · exact block51_chunk0545
  · exact block51_chunk0546
  · exact block51_chunk0547
  · exact block51_chunk0548
  · exact block51_chunk0549
  · exact block51_chunk0550
  · exact block51_chunk0551

end PrimeComplete.A118478Certificate.ThresholdTree
