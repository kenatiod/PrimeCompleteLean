import PrimeComplete.A118478Certificate.Block51Chunk2880
import PrimeComplete.A118478Certificate.Block51Chunk2881
import PrimeComplete.A118478Certificate.Block51Chunk2882
import PrimeComplete.A118478Certificate.Block51Chunk2883
import PrimeComplete.A118478Certificate.Block51Chunk2884
import PrimeComplete.A118478Certificate.Block51Chunk2885
import PrimeComplete.A118478Certificate.Block51Chunk2886
import PrimeComplete.A118478Certificate.Block51Chunk2887

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0360 : IndexChecks block51Primes (2^183) block51Pre block51Post 5760 5776 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 5760 (5760+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk2880
  · exact block51_chunk2881
  · exact block51_chunk2882
  · exact block51_chunk2883
  · exact block51_chunk2884
  · exact block51_chunk2885
  · exact block51_chunk2886
  · exact block51_chunk2887

end PrimeComplete.A118478Certificate.ThresholdTree
