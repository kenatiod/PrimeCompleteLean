import PrimeComplete.Track0.CatalogueBridge
import PrimeComplete.Track0.SieveGenerated.All

/-! Run scripts/generate_kernel_sieve.py before building this optional module. -/
namespace PrimeComplete.Track0

theorem kernel_pair_catalogue : PairCatalogueCertificate :=
  catalogue_of_kernel_range KernelSieve.Generated.fullRange

end PrimeComplete.Track0
