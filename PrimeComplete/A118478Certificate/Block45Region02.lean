import PrimeComplete.A118478Certificate.Block45Group16
import PrimeComplete.A118478Certificate.Block45Group17
import PrimeComplete.A118478Certificate.Block45Group18
import PrimeComplete.A118478Certificate.Block45Group19
import PrimeComplete.A118478Certificate.Block45Group20
import PrimeComplete.A118478Certificate.Block45Group21
import PrimeComplete.A118478Certificate.Block45Group22
import PrimeComplete.A118478Certificate.Block45Group23

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_region02 : IndexChecks block45Primes (2^162) block45Pre block45Post 512 768 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 512 (512+8*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_group16
  · exact block45_group17
  · exact block45_group18
  · exact block45_group19
  · exact block45_group20
  · exact block45_group21
  · exact block45_group22
  · exact block45_group23

end PrimeComplete.A118478Certificate.ThresholdTree
