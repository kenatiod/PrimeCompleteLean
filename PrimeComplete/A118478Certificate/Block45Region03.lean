import PrimeComplete.A118478Certificate.Block45Group24
import PrimeComplete.A118478Certificate.Block45Group25
import PrimeComplete.A118478Certificate.Block45Group26
import PrimeComplete.A118478Certificate.Block45Group27
import PrimeComplete.A118478Certificate.Block45Group28
import PrimeComplete.A118478Certificate.Block45Group29
import PrimeComplete.A118478Certificate.Block45Group30
import PrimeComplete.A118478Certificate.Block45Group31

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_region03 : IndexChecks block45Primes (2^162) block45Pre block45Post 768 1024 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 768 (768+8*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_group24
  · exact block45_group25
  · exact block45_group26
  · exact block45_group27
  · exact block45_group28
  · exact block45_group29
  · exact block45_group30
  · exact block45_group31

end PrimeComplete.A118478Certificate.ThresholdTree
