import PrimeComplete.A118478Certificate.Block51Chunk0952
import PrimeComplete.A118478Certificate.Block51Chunk0953
import PrimeComplete.A118478Certificate.Block51Chunk0954
import PrimeComplete.A118478Certificate.Block51Chunk0955
import PrimeComplete.A118478Certificate.Block51Chunk0956
import PrimeComplete.A118478Certificate.Block51Chunk0957
import PrimeComplete.A118478Certificate.Block51Chunk0958
import PrimeComplete.A118478Certificate.Block51Chunk0959

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0119 : IndexChecks block51Primes (2^183) block51Pre block51Post 1904 1920 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1904 (1904+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0952
  · exact block51_chunk0953
  · exact block51_chunk0954
  · exact block51_chunk0955
  · exact block51_chunk0956
  · exact block51_chunk0957
  · exact block51_chunk0958
  · exact block51_chunk0959

end PrimeComplete.A118478Certificate.ThresholdTree
