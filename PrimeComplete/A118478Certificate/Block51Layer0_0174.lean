import PrimeComplete.A118478Certificate.Block51Chunk1392
import PrimeComplete.A118478Certificate.Block51Chunk1393
import PrimeComplete.A118478Certificate.Block51Chunk1394
import PrimeComplete.A118478Certificate.Block51Chunk1395
import PrimeComplete.A118478Certificate.Block51Chunk1396
import PrimeComplete.A118478Certificate.Block51Chunk1397
import PrimeComplete.A118478Certificate.Block51Chunk1398
import PrimeComplete.A118478Certificate.Block51Chunk1399

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block51_layer0_0174 : IndexChecks block51Primes (2^183) block51Pre block51Post 2784 2800 := by
  change IndexChecks block51Primes (2^183) block51Pre block51Post 2784 (2784+8*2)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block51_chunk1392
  · exact block51_chunk1393
  · exact block51_chunk1394
  · exact block51_chunk1395
  · exact block51_chunk1396
  · exact block51_chunk1397
  · exact block51_chunk1398
  · exact block51_chunk1399

end PrimeComplete.A118478Certificate.ThresholdTree
