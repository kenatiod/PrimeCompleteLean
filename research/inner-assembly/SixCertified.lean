import All
import Certificates

namespace PrimeComplete.Track2.InnerCert

/-- All mathematically selected parameters have checked power bounds. -/
theorem rowsCertified : RowsCover := remainingCheck verifiedCertificates

/-- No smooth consecutive pair at any height on a squarefree cubic branch
with at most six primes missing from its parameter, at levels 24 to 43. -/
theorem sixCertified {s D : ℕ} {a b : ℤ}
    (hs : 24 ≤ s) (ht : s ≤ 43) (hsq : Squarefree D)
    (hd : D.primeFactors ⊆ initial s) (hj : (initial s \ D.primeFactors).card ≤ 6)
    (ha : Odd a) (hx : 2 < a) (hy : 0 < b) (hn : a^2 - (D:ℤ)*b^2 = 4) :
    ¬ Cubic.branch (D:ℤ) (initial s) :=
  six_of_rows rowsCertified hs ht hsq hd hj ha hx hy hn

#print axioms rowsCertified
#print axioms sixCertified
end PrimeComplete.Track2.InnerCert
