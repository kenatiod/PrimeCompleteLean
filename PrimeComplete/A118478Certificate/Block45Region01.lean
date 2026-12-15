import PrimeComplete.A118478Certificate.Block45Group08
import PrimeComplete.A118478Certificate.Block45Group09
import PrimeComplete.A118478Certificate.Block45Group10
import PrimeComplete.A118478Certificate.Block45Group11
import PrimeComplete.A118478Certificate.Block45Group12
import PrimeComplete.A118478Certificate.Block45Group13
import PrimeComplete.A118478Certificate.Block45Group14
import PrimeComplete.A118478Certificate.Block45Group15

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_region01 : IndexChecks block45Primes (2^162) block45Pre block45Post 256 512 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 256 (256+8*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_group08
  · exact block45_group09
  · exact block45_group10
  · exact block45_group11
  · exact block45_group12
  · exact block45_group13
  · exact block45_group14
  · exact block45_group15

end PrimeComplete.A118478Certificate.ThresholdTree
