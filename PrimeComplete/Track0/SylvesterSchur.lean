import PrimeComplete.Track0.Structural
import PrimeComplete.External.SylvesterSchur.Main

/-!
# Connecting the classical Sylvester–Schur theorem to Track 0

The external proof is Adam Kiezun's submission to Mathlib PR #39251,
closed unmerged. See SYLVESTER_SCHUR.md for provenance and trust scope.
-/
namespace PrimeComplete.Track0

theorem sylvester_schur_proved : SylvesterSchur := by
  intro n k hk hkn
  obtain ⟨p, hp, hpk, hd⟩ := Nat.exists_prime_gt_and_dvd_ascFactorial hk hkn
  exact ⟨p, hp, hpk, by simpa only [block_eq_ascFactorial] using hd⟩

theorem sylvester_schur_binomial_proved : SylvesterSchurBinomial :=
  sylvester_schur_iff_binomial.mp sylvester_schur_proved

theorem basic_composite_restrictions_proved : BasicCompositeRestrictions :=
  basic_composite_restrictions_of_sylvester_schur sylvester_schur_proved

#print axioms Nat.exists_prime_gt_and_dvd_ascFactorial
#print axioms sylvester_schur_proved
#print axioms sylvester_schur_binomial_proved
#print axioms basic_composite_restrictions_proved

end PrimeComplete.Track0
