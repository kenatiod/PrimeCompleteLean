import PrimeComplete.A118478Certificate.Block45Group40
import PrimeComplete.A118478Certificate.Block45Group41
import PrimeComplete.A118478Certificate.Block45Group42
import PrimeComplete.A118478Certificate.Block45Group43
import PrimeComplete.A118478Certificate.Block45Group44
import PrimeComplete.A118478Certificate.Block45Group45
import PrimeComplete.A118478Certificate.Block45Group46
import PrimeComplete.A118478Certificate.Block45Group47

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_region05 : IndexChecks block45Primes (2^162) block45Pre block45Post 1280 1536 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1280 (1280+8*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_group40
  · exact block45_group41
  · exact block45_group42
  · exact block45_group43
  · exact block45_group44
  · exact block45_group45
  · exact block45_group46
  · exact block45_group47

end PrimeComplete.A118478Certificate.ThresholdTree
