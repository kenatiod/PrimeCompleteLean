import PrimeComplete.A118478Certificate.Block51Chunk0864
import PrimeComplete.A118478Certificate.Block51Chunk0865
import PrimeComplete.A118478Certificate.Block51Chunk0866
import PrimeComplete.A118478Certificate.Block51Chunk0867
import PrimeComplete.A118478Certificate.Block51Chunk0868
import PrimeComplete.A118478Certificate.Block51Chunk0869
import PrimeComplete.A118478Certificate.Block51Chunk0870
import PrimeComplete.A118478Certificate.Block51Chunk0871

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0108 : IndexChecks block51Primes (2^183) block51Pre block51Post 1728 1744 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1728 (1728+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0864
  · exact block51_chunk0865
  · exact block51_chunk0866
  · exact block51_chunk0867
  · exact block51_chunk0868
  · exact block51_chunk0869
  · exact block51_chunk0870
  · exact block51_chunk0871

end PrimeComplete.A118478Certificate.ThresholdTree
