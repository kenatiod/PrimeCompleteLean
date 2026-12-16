import PrimeComplete.A118478Certificate.Block51Chunk0720
import PrimeComplete.A118478Certificate.Block51Chunk0721
import PrimeComplete.A118478Certificate.Block51Chunk0722
import PrimeComplete.A118478Certificate.Block51Chunk0723
import PrimeComplete.A118478Certificate.Block51Chunk0724
import PrimeComplete.A118478Certificate.Block51Chunk0725
import PrimeComplete.A118478Certificate.Block51Chunk0726
import PrimeComplete.A118478Certificate.Block51Chunk0727

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0090 : IndexChecks block51Primes (2^183) block51Pre block51Post 1440 1456 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1440 (1440+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0720
  · exact block51_chunk0721
  · exact block51_chunk0722
  · exact block51_chunk0723
  · exact block51_chunk0724
  · exact block51_chunk0725
  · exact block51_chunk0726
  · exact block51_chunk0727

end PrimeComplete.A118478Certificate.ThresholdTree
