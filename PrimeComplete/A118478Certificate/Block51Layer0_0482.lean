import PrimeComplete.A118478Certificate.Block51Chunk3856
import PrimeComplete.A118478Certificate.Block51Chunk3857
import PrimeComplete.A118478Certificate.Block51Chunk3858
import PrimeComplete.A118478Certificate.Block51Chunk3859
import PrimeComplete.A118478Certificate.Block51Chunk3860
import PrimeComplete.A118478Certificate.Block51Chunk3861
import PrimeComplete.A118478Certificate.Block51Chunk3862
import PrimeComplete.A118478Certificate.Block51Chunk3863

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0482 : IndexChecks block51Primes (2^183) block51Pre block51Post 7712 7728 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 7712 (7712+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk3856
  · exact block51_chunk3857
  · exact block51_chunk3858
  · exact block51_chunk3859
  · exact block51_chunk3860
  · exact block51_chunk3861
  · exact block51_chunk3862
  · exact block51_chunk3863

end PrimeComplete.A118478Certificate.ThresholdTree
