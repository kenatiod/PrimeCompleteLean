import PrimeComplete.A118478Certificate.Block51Chunk0376
import PrimeComplete.A118478Certificate.Block51Chunk0377
import PrimeComplete.A118478Certificate.Block51Chunk0378
import PrimeComplete.A118478Certificate.Block51Chunk0379
import PrimeComplete.A118478Certificate.Block51Chunk0380
import PrimeComplete.A118478Certificate.Block51Chunk0381
import PrimeComplete.A118478Certificate.Block51Chunk0382
import PrimeComplete.A118478Certificate.Block51Chunk0383

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0047 : IndexChecks block51Primes (2^183) block51Pre block51Post 752 768 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 752 (752+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk0376
  · exact block51_chunk0377
  · exact block51_chunk0378
  · exact block51_chunk0379
  · exact block51_chunk0380
  · exact block51_chunk0381
  · exact block51_chunk0382
  · exact block51_chunk0383

end PrimeComplete.A118478Certificate.ThresholdTree
