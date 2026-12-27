import PrimeComplete.A118478Certificate.Block51Chunk2856
import PrimeComplete.A118478Certificate.Block51Chunk2857
import PrimeComplete.A118478Certificate.Block51Chunk2858
import PrimeComplete.A118478Certificate.Block51Chunk2859
import PrimeComplete.A118478Certificate.Block51Chunk2860
import PrimeComplete.A118478Certificate.Block51Chunk2861
import PrimeComplete.A118478Certificate.Block51Chunk2862
import PrimeComplete.A118478Certificate.Block51Chunk2863

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0357 : IndexChecks block51Primes (2^183) block51Pre block51Post 5712 5728 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5712 (5712+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2856
  · exact block51_chunk2857
  · exact block51_chunk2858
  · exact block51_chunk2859
  · exact block51_chunk2860
  · exact block51_chunk2861
  · exact block51_chunk2862
  · exact block51_chunk2863

end PrimeComplete.A118478Certificate.ThresholdTree
