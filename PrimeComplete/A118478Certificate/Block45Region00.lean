import PrimeComplete.A118478Certificate.Block45Group00
import PrimeComplete.A118478Certificate.Block45Group01
import PrimeComplete.A118478Certificate.Block45Group02
import PrimeComplete.A118478Certificate.Block45Group03
import PrimeComplete.A118478Certificate.Block45Group04
import PrimeComplete.A118478Certificate.Block45Group05
import PrimeComplete.A118478Certificate.Block45Group06
import PrimeComplete.A118478Certificate.Block45Group07

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_region00 : IndexChecks block45Primes (2^162) block45Pre block45Post 0 256 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 0 (0+8*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_group00
  · exact block45_group01
  · exact block45_group02
  · exact block45_group03
  · exact block45_group04
  · exact block45_group05
  · exact block45_group06
  · exact block45_group07

end PrimeComplete.A118478Certificate.ThresholdTree
