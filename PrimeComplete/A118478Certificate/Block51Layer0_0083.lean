import PrimeComplete.A118478Certificate.Block51Chunk0664
import PrimeComplete.A118478Certificate.Block51Chunk0665
import PrimeComplete.A118478Certificate.Block51Chunk0666
import PrimeComplete.A118478Certificate.Block51Chunk0667
import PrimeComplete.A118478Certificate.Block51Chunk0668
import PrimeComplete.A118478Certificate.Block51Chunk0669
import PrimeComplete.A118478Certificate.Block51Chunk0670
import PrimeComplete.A118478Certificate.Block51Chunk0671

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0083 : IndexChecks block51Primes (2^183) block51Pre block51Post 1328 1344 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1328 (1328+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0664
  · exact block51_chunk0665
  · exact block51_chunk0666
  · exact block51_chunk0667
  · exact block51_chunk0668
  · exact block51_chunk0669
  · exact block51_chunk0670
  · exact block51_chunk0671

end PrimeComplete.A118478Certificate.ThresholdTree
