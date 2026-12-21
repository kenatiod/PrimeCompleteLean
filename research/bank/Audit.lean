import PrimeComplete.Track0.KernelSieveCatalogue
import PrimeComplete.Track1.EventualWall
import PrimeComplete.PrimorialPairs
import PrimeComplete.Track0.Multisets
import PrimeComplete.Track0.A403173
import PrimeComplete.Track0.Structural

set_option pp.fullNames true

#print axioms PrimeComplete.PrimorialPairs.pair_complete_of_primorial
#print axioms PrimeComplete.PrimorialPairs.pair_start_le_633555
#print axioms PrimeComplete.PrimorialPairs.primorial_index_below_37
#print axioms PrimeComplete.PrimorialPairs.finite_primorial_value_audit
#print axioms PrimeComplete.PrimorialPairs.finite_primorial_pair_audit
#print axioms PrimeComplete.PrimorialPairs.pair_start_le_714
#print axioms PrimeComplete.PrimorialPairs.greatest_consecutive_primorial_of_terminal
#print axioms PrimeComplete.Track0.supportCheckCore_spec
#print axioms PrimeComplete.Track0.supportCheck_spec
#print axioms PrimeComplete.Track0.pairSupport_spec
#print axioms PrimeComplete.Track0.pairCheck_spec
#print axioms PrimeComplete.Track0.catalogue_of_check
#print axioms PrimeComplete.Track0.pair_classification
#print axioms PrimeComplete.Track0.finite_pair_catalogue
#print axioms PrimeComplete.Track0.triple_filter
#print axioms PrimeComplete.Track0.quadruple_filter
#print axioms PrimeComplete.Track0.triple_classification
#print axioms PrimeComplete.Track0.quadruple_classification
#print axioms PrimeComplete.Track0.symmetric_classification
#print axioms PrimeComplete.Track0.landing_ge
#print axioms PrimeComplete.Track0.landing_lt_add
#print axioms PrimeComplete.Track0.dvd_landing
#print axioms PrimeComplete.Track0.landing_le_of_dvd
#print axioms PrimeComplete.Track0.prime_dvd_through_iff_landing
#print axioms PrimeComplete.Track0.mem_support_iff
#print axioms PrimeComplete.Track0.le_G_of_dvd
#print axioms PrimeComplete.Track0.G_le
#print axioms PrimeComplete.Track0.G_mono
#print axioms PrimeComplete.Track0.G_ge_two
#print axioms PrimeComplete.Track0.R_le_iff
#print axioms PrimeComplete.Track0.R_mono
#print axioms PrimeComplete.Track0.required_extension
#print axioms PrimeComplete.Track0.pc_iff_required_le
#print axioms PrimeComplete.Track0.exists_nextPrime
#print axioms PrimeComplete.Track0.compositeInterval_iff
#print axioms PrimeComplete.Track0.advance_ge
#print axioms PrimeComplete.Track0.run_ge_start
#print axioms PrimeComplete.Track0.run_le_candidate
#print axioms PrimeComplete.Track0.fixed_iff_pc
#print axioms PrimeComplete.Track0.run_fixed_or_large
#print axioms PrimeComplete.Track0.run_terminates
#print axioms PrimeComplete.Track0.forced_dichotomy
#print axioms PrimeComplete.Track0.crossing_iff_no_candidate
#print axioms PrimeComplete.Track0.one_step_exclusion
#print axioms PrimeComplete.Track0.exists_missing
#print axioms PrimeComplete.Track0.threshold_spec
#print axioms PrimeComplete.Track0.threshold_gt_remaining
#print axioms PrimeComplete.Track0.R_ge_iff_threshold
#print axioms PrimeComplete.Track0.forced_iff_composite_exclusion
#print axioms PrimeComplete.Track0.two_step_implies_forced
#print axioms PrimeComplete.Track0.nextPrime_1330
#print axioms PrimeComplete.Track0.not_universal_one_step
#print axioms PrimeComplete.Track0.pair_pc_iff
#print axioms PrimeComplete.Track0.block_succ
#print axioms PrimeComplete.Track0.prime_dvd_block_iff
#print axioms PrimeComplete.Track0.prime_dvd_through_iff
#print axioms PrimeComplete.Track0.support_mono
#print axioms PrimeComplete.Track0.support_mul
#print axioms PrimeComplete.Track0.pc_congr
#print axioms PrimeComplete.Track0.pc_factorial
#print axioms PrimeComplete.Track0.prime_dvd_factorial_list
#print axioms PrimeComplete.Track0.pc_factorial_list
#print axioms PrimeComplete.Track0.block_two
#print axioms PrimeComplete.Track0.block_three
#print axioms PrimeComplete.Track0.block_four
#print axioms PrimeComplete.Track0.m3_identity
#print axioms PrimeComplete.Track0.m3_map
#print axioms PrimeComplete.Track0.two_mul_V
#print axioms PrimeComplete.Track0.m4_identity
#print axioms PrimeComplete.Track0.four_pair_support
#print axioms PrimeComplete.Track0.m4_map
#print axioms PrimeComplete.Track0.m3_bound
#print axioms PrimeComplete.Track0.m4_bound
#print axioms PrimeComplete.Track0.symmetric_odd_map
#print axioms PrimeComplete.Track0.symmetric_to_pair
#print axioms PrimeComplete.Track0.symmetric_bound
#print axioms PrimeComplete.Track0.mem_gapBlocks
#print axioms PrimeComplete.Track0.gapMax_le_iff
#print axioms PrimeComplete.Track0.gapMax_zero_iff
#print axioms PrimeComplete.Track0.primes_infinite
#print axioms PrimeComplete.Track0.indexed_gap_nextPrime
#print axioms PrimeComplete.Track0.composite_in_indexed_gap
#print axioms PrimeComplete.Track0.interior_composite
#print axioms PrimeComplete.Track0.A403173_le_four_iff_compositeExclusion
#print axioms PrimeComplete.Track0.A403173_le_four_iff_forcedExclusion
#print axioms PrimeComplete.Track0.A403173_le_four_of_twoStep
#print axioms PrimeComplete.Track0.A403173_le_four_of_terminal
#print axioms PrimeComplete.Track0.conditional_A403173_iff_terminal_bridge
#print axioms PrimeComplete.Track0.composite_exclusion_implies_factorial_product
#print axioms PrimeComplete.Track0.factorial_product_implies_single
#print axioms PrimeComplete.Track0.factorial_eq_mul_block
#print axioms PrimeComplete.Track0.cancel_largest_factorial
#print axioms PrimeComplete.Track0.factorial_block_reduction
#print axioms PrimeComplete.Track0.short_start_mem
#print axioms PrimeComplete.Track0.short_start_bound
#print axioms PrimeComplete.Track0.short_block_lt_factorial25
#print axioms PrimeComplete.Track0.short_single_audit
#print axioms PrimeComplete.Track0.suranyi_of_exclusion
#print axioms PrimeComplete.Track0.suranyi_of_forced_exclusion
#print axioms PrimeComplete.Track0.hickerson_of_exclusion
#print axioms PrimeComplete.Track0.factorialReps_complete
#print axioms PrimeComplete.Track0.two_pow_length_le_prod
#print axioms PrimeComplete.Track0.multiset_check
#print axioms PrimeComplete.Track0.finite_multiset_certificate
#print axioms PrimeComplete.Track0.hickerson_of_forced_exclusion
#print axioms PrimeComplete.Track0.G_prime_dvd
#print axioms PrimeComplete.Track0.missing_iff_floor
#print axioms PrimeComplete.Track0.stationary_of_same_G
#print axioms PrimeComplete.Track0.permanent_pc
#print axioms PrimeComplete.Track0.cofactor_criterion
#print axioms PrimeComplete.Track0.cofactor_gap
#print axioms PrimeComplete.Track0.cofactor_cascade
#print axioms PrimeComplete.Track0.fef_implies_pc
#print axioms PrimeComplete.Track0.block_eq_ascFactorial
#print axioms PrimeComplete.Track0.block_eq_factorial_mul_choose
#print axioms PrimeComplete.Track0.large_prime_divides_choose
#print axioms PrimeComplete.Track0.factorial_factorization_antitone
#print axioms PrimeComplete.Track0.factorial_factorization_eq_one
#print axioms PrimeComplete.Track0.factorial_fef
#print axioms PrimeComplete.Track0.factorialFEF_proved
#print axioms PrimeComplete.Track0.composite_interval_endpoint_lt_double
#print axioms PrimeComplete.Track0.composite_block_length_bound
#print axioms PrimeComplete.Track0.prime_dvd_composite_through_twice_le
#print axioms PrimeComplete.Track0.composite_interval_twice_G_le
#print axioms PrimeComplete.Track0.sylvester_schur_iff_binomial
#print axioms PrimeComplete.Track0.large_G_of_sylvester_schur
#print axioms PrimeComplete.Track0.basic_composite_restrictions_of_sylvester_schur

namespace PrimeComplete.Track0

theorem catalogue_of_kernel_range (h : KernelSieve.RangeCatalogue 1 633556) :
    PairCatalogueCertificate := by
  intro n hn hb
  have eq : KernelSieve.knownStarts.toFinset = pairStarts := by decide +kernel
  rw [← eq, List.mem_toFinset]
  exact h n hn (by omega)

end PrimeComplete.Track0

#print axioms PrimeComplete.Track0.catalogue_of_kernel_range
#print axioms PrimeComplete.Track0.run_1330_one
#print axioms PrimeComplete.Track0.run_1330_two
#print axioms PrimeComplete.eventualWall_of_x1z
#print axioms PrimeComplete.eventualWall_of_xyz
#print axioms Track1.finite_of_x1z
#print axioms Track1.finite_of_xyz
