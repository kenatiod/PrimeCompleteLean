import PrimeComplete.A118478Certificate.Block51Chunk0592
import PrimeComplete.A118478Certificate.Block51Chunk0593
import PrimeComplete.A118478Certificate.Block51Chunk0594
import PrimeComplete.A118478Certificate.Block51Chunk0595
import PrimeComplete.A118478Certificate.Block51Chunk0596
import PrimeComplete.A118478Certificate.Block51Chunk0597
import PrimeComplete.A118478Certificate.Block51Chunk0598
import PrimeComplete.A118478Certificate.Block51Chunk0599

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0074 : IndexChecks block51Primes (2^183) block51Pre block51Post 1184 1200 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1184 (1184+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0592
  · exact block51_chunk0593
  · exact block51_chunk0594
  · exact block51_chunk0595
  · exact block51_chunk0596
  · exact block51_chunk0597
  · exact block51_chunk0598
  · exact block51_chunk0599

end PrimeComplete.A118478Certificate.ThresholdTree
