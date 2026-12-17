import PrimeComplete.OEIS.R13Closure
import PrimeComplete.Track0.R13FactorialConsequences

/-! Final assembly against the released closure, after generated and
distributed certificate modules are available. -/
namespace PrimeComplete.OEIS

theorem suranyi_kernel_of_R13
    (hX : TailEffectiveX1Z 13 (3/2) (67/20) (-27/2))
    {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b+2 ≤ c) :
    a.factorial * b.factorial = c.factorial ↔ a = 6 ∧ b = 7 ∧ c = 10 :=
  Track0.suranyi_of_R13_and_kernel_catalogue_iff hX
    (A141399_kernel_closure_of_R13 hX) ha hab hbc

end PrimeComplete.OEIS
