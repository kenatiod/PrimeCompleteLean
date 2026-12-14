import PrimeComplete.A118478Certificate.Block45Group56
import PrimeComplete.A118478Certificate.Block45Group57
import PrimeComplete.A118478Certificate.Block45Group58
import PrimeComplete.A118478Certificate.Block45Group59
import PrimeComplete.A118478Certificate.Block45Group60
import PrimeComplete.A118478Certificate.Block45Group61
import PrimeComplete.A118478Certificate.Block45Group62
import PrimeComplete.A118478Certificate.Block45Group63

namespace PrimeComplete.A118478Certificate.ThresholdTree

set_option maxHeartbeats 2000000 in
theorem block45_region07 : IndexChecks block45Primes (2^162) block45Pre block45Post 1792 2048 := by
  change IndexChecks block45Primes (2^162) block45Pre block45Post 1792 (1792+8*32)
  apply indexChecks_uniform
  intro j hj
  interval_cases j
  · exact block45_group56
  · exact block45_group57
  · exact block45_group58
  · exact block45_group59
  · exact block45_group60
  · exact block45_group61
  · exact block45_group62
  · exact block45_group63

end PrimeComplete.A118478Certificate.ThresholdTree
