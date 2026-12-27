import PrimeComplete.A118478Certificate.Block51Chunk3736
import PrimeComplete.A118478Certificate.Block51Chunk3737
import PrimeComplete.A118478Certificate.Block51Chunk3738
import PrimeComplete.A118478Certificate.Block51Chunk3739
import PrimeComplete.A118478Certificate.Block51Chunk3740
import PrimeComplete.A118478Certificate.Block51Chunk3741
import PrimeComplete.A118478Certificate.Block51Chunk3742
import PrimeComplete.A118478Certificate.Block51Chunk3743

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0467 : IndexChecks block51Primes (2^183) block51Pre block51Post 7472 7488 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7472 (7472+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3736
  · exact block51_chunk3737
  · exact block51_chunk3738
  · exact block51_chunk3739
  · exact block51_chunk3740
  · exact block51_chunk3741
  · exact block51_chunk3742
  · exact block51_chunk3743

end PrimeComplete.A118478Certificate.ThresholdTree
