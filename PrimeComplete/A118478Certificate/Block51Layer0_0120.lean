import PrimeComplete.A118478Certificate.Block51Chunk0960
import PrimeComplete.A118478Certificate.Block51Chunk0961
import PrimeComplete.A118478Certificate.Block51Chunk0962
import PrimeComplete.A118478Certificate.Block51Chunk0963
import PrimeComplete.A118478Certificate.Block51Chunk0964
import PrimeComplete.A118478Certificate.Block51Chunk0965
import PrimeComplete.A118478Certificate.Block51Chunk0966
import PrimeComplete.A118478Certificate.Block51Chunk0967

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0120 : IndexChecks block51Primes (2^183) block51Pre block51Post 1920 1936 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 1920 (1920+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0960
  · exact block51_chunk0961
  · exact block51_chunk0962
  · exact block51_chunk0963
  · exact block51_chunk0964
  · exact block51_chunk0965
  · exact block51_chunk0966
  · exact block51_chunk0967

end PrimeComplete.A118478Certificate.ThresholdTree
