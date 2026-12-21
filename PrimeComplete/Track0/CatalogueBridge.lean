import PrimeComplete.Track0.Catalogue
import PrimeComplete.Track0.KernelSieveCatalogue

/-! Convert the kernel sieve's half-open interval to the Track 0 certificate. -/
namespace PrimeComplete.Track0

theorem catalogue_of_kernel_range (h : KernelSieve.RangeCatalogue 1 633556) :
    PairCatalogueCertificate := by
  intro n hn hb
  have eq : KernelSieve.knownStarts.toFinset = pairStarts := by decide +kernel
  rw [← eq, List.mem_toFinset]
  exact h n hn (by omega)

end PrimeComplete.Track0
