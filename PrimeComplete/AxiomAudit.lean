import PrimeComplete

/-!
# Headline theorem axiom audit
Keep this list and scripts/axiom_policy.json in sync. This is a standalone CI
entry point, not a mathematical import of the main library.
-/

set_option pp.fullNames true

#print axioms Nat.Stormer.pell_smooth_x_unique
#print axioms Nat.Stormer.consecutive_eq_of_consecutiveCode_eq
#print axioms Nat.Stormer.consecutiveCode_admissible
#print axioms Nat.Stormer.finite_consecutiveFactoredNumbers
#print axioms Nat.Stormer.ncard_consecutiveFactoredNumbers_le_sub
#print axioms PrimeComplete.smoothPairs_finite
#print axioms PrimeComplete.primeComplete_finite
#print axioms PrimeComplete.Brocard.factorial_pair_prime_complete
#print axioms PrimeComplete.Brocard.brocard_to_consecutive_pair
#print axioms PrimeComplete.Brocard.brocard_pair_bounded
#print axioms PrimeComplete.Brocard.brocard_factorial_index_le_fifteen
#print axioms PrimeComplete.Brocard.brocard_finite_audit
#print axioms PrimeComplete.Brocard.erdos_398_of_terminal
#print axioms PrimeComplete.PrimorialPairs.pair_complete_of_primorial
#print axioms PrimeComplete.PrimorialPairs.finite_primorial_value_audit
#print axioms PrimeComplete.PrimorialPairs.finite_primorial_pair_audit
#print axioms PrimeComplete.PrimorialPairs.greatest_consecutive_primorial_of_terminal
#print axioms PrimeComplete.Track0.pair_pc_iff
#print axioms PrimeComplete.Track0.pc_factorial
#print axioms PrimeComplete.Track0.pc_factorial_list
#print axioms PrimeComplete.Track0.m3_map
#print axioms PrimeComplete.Track0.m4_map
#print axioms PrimeComplete.Track0.symmetric_odd_map
#print axioms PrimeComplete.Track0.symmetric_bound
#print axioms PrimeComplete.Track0.required_extension
#print axioms PrimeComplete.Track0.pc_iff_required_le
#print axioms PrimeComplete.Track0.run_terminates
#print axioms PrimeComplete.Track0.forced_dichotomy
#print axioms PrimeComplete.Track0.crossing_iff_no_candidate
#print axioms PrimeComplete.Track0.R_ge_iff_threshold
#print axioms PrimeComplete.Track0.forced_iff_composite_exclusion
#print axioms PrimeComplete.Track0.two_step_implies_forced
#print axioms PrimeComplete.Track0.permanent_pc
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
#print axioms PrimeComplete.Track0.A403173_le_four_iff_forcedExclusion
#print axioms PrimeComplete.Track0.conditional_A403173_iff_terminal_bridge
#print axioms PrimeComplete.Track0.pairCheck_spec
#print axioms PrimeComplete.Track0.pair_classification
#print axioms PrimeComplete.Track0.symmetric_classification
#print axioms PrimeComplete.Track0.factorialReps_complete
#print axioms PrimeComplete.Track0.hickerson_of_exclusion
#print axioms PrimeComplete.Track0.finite_pair_catalogue
#print axioms PrimeComplete.Track0.triple_filter
#print axioms PrimeComplete.Track0.quadruple_filter
#print axioms PrimeComplete.Track0.triple_classification
#print axioms PrimeComplete.Track0.quadruple_classification
#print axioms PrimeComplete.Track0.short_single_audit
#print axioms PrimeComplete.Track0.short_start_mem
#print axioms PrimeComplete.Track0.suranyi_of_exclusion
#print axioms PrimeComplete.Track0.suranyi_of_forced_exclusion
#print axioms PrimeComplete.Track0.multiset_check
#print axioms PrimeComplete.Track0.finite_multiset_certificate
#print axioms PrimeComplete.Track0.hickerson_of_forced_exclusion
#print axioms PrimeComplete.Track0.nextPrime_1330
#print axioms PrimeComplete.Track0.not_universal_one_step
#print axioms PrimeComplete.Track2.square_discriminant_iff
#print axioms PrimeComplete.Track2.sqrt_squeeze_iff
#print axioms PrimeComplete.Track2.log_sqrt_squeeze_iff
#print axioms PrimeComplete.Track2.log_mean_gap_divisor_bound
#print axioms PrimeComplete.Track2.exponent_lattice_squeeze_iff
#print axioms PrimeComplete.Track2.normalizedGap_ge_sqrt_three
#print axioms PrimeComplete.Track2.logarithmic_unit_gap_iff
#print axioms PrimeComplete.Track2.log_energy_unit_gap_iff
#print axioms PrimeComplete.Track1.LatticeCounting.generating_function
#print axioms PrimeComplete.Track1.LatticeCounting.mass_region_finite
#print axioms PrimeComplete.Track1.LatticeCounting.rankin_inequality
#print axioms PrimeComplete.Track1.LatticeCounting.rankin_optimized
#print axioms PrimeComplete.Track1.LatticeCounting.prime_generating_function
#print axioms PrimeComplete.Track1.LatticeCounting.prime_rankin
#print axioms PrimeComplete.Track1.LatticeCounting.dimensional_recurrence
#print axioms PrimeComplete.Track1.LatticeCounting.targetBudget_strict_decrease
#print axioms PrimeComplete.Track1.LatticeCounting.targetBudget_superexponential
#print axioms PrimeComplete.Track1.LatticeCounting.log_targetBudget_bounds
#print axioms PrimeComplete.Track1.LatticeCounting.primorialLog_asymptotic
#print axioms PrimeComplete.Track1.LatticeCounting.targetBudget_log_asymptotic

-- External Sylvester–Schur and the project interface.
#print axioms Nat.exists_prime_gt_and_dvd_ascFactorial
#print axioms PrimeComplete.Track0.sylvester_schur_proved
#print axioms PrimeComplete.Track0.sylvester_schur_binomial_proved
#print axioms PrimeComplete.Track0.basic_composite_restrictions_proved

-- Order interoperability and wall-to-terminal spine.
#print axioms PrimeComplete.mem_primeSupport
#print axioms PrimeComplete.primeSupport_card
#print axioms PrimeComplete.two_mem_primeSupport
#print axioms PrimeComplete.smoothPairs_pos
#print axioms PrimeComplete.smoothPairs_iff
#print axioms PrimeComplete.primeComplete_iff_support
#print axioms PrimeComplete.primeComplete_order_pos
#print axioms PrimeComplete.exists_order_for_cutoff
#print axioms PrimeComplete.primeComplete_order_unique
#print axioms PrimeComplete.pairPrimeComplete_iff_exists_order
#print axioms PrimeComplete.pairPrimeComplete_iff_unique_order
#print axioms PrimeComplete.primorial_order_pos
#print axioms PrimeComplete.primeComplete_imp_admissible
#print axioms PrimeComplete.admissible_nonempty
#print axioms PrimeComplete.A118478_is_admissible
#print axioms PrimeComplete.A118478_le_of_admissible
#print axioms PrimeComplete.smoothPairs_nonempty
#print axioms PrimeComplete.A002072_is_smooth
#print axioms PrimeComplete.le_A002072_of_smooth
#print axioms PrimeComplete.primeComplete_squeeze
#print axioms PrimeComplete.wallAt_excludes_primeComplete
#print axioms PrimeComplete.terminalPairBound_of_wall
#print axioms PrimeComplete.smallOrderCertificate_of_terminal
#print axioms PrimeComplete.terminalPairBound_iff_smallOrderCertificate_of_wall

-- Full-support specialization of Størmer's exponent-code injection.
#print axioms PrimeComplete.primeComplete_code_ne_zero
#print axioms PrimeComplete.mem_oddCodeSupport
#print axioms PrimeComplete.oddCodeSupport_nonempty
#print axioms PrimeComplete.primeComplete_eq_of_oddCodeSupport_eq
#print axioms PrimeComplete.fullSupportCodeSpace_card
#print axioms PrimeComplete.oddCodeSupport_mem_codeSpace
#print axioms PrimeComplete.primeComplete_ncard_le
#print axioms PrimeComplete.fullSupportCodeBound_proved

-- Track 1 analytic interoperability and logarithmic separation.
#print axioms Track1.greatestPrimeFactor_zero
#print axioms Track1.greatestPrimeFactor_one
#print axioms Track1.greatestPrimeFactor_mem
#print axioms Track1.greatestPrimeFactor_prime
#print axioms Track1.greatestPrimeFactor_dvd
#print axioms Track1.le_greatestPrimeFactor
#print axioms Track1.primeComplete_iff_pc
#print axioms Track1.primeComplete_pair_iff_order
#print axioms Track1.x1z_of_xyz
#print axioms Track1.primorial_maxPrimeFac_dvd
#print axioms Track1.theta_maxPrimeFac_le
#print axioms Track1.log_mul_succ_le
#print axioms Track1.eventually_theta_ge
#print axioms Track1.exists_theta_ge_nat
#print axioms Track1.maxPrimeFac_le_log
#print axioms Track1.finite_of_x1z
#print axioms Track1.finite_of_xyz
#print axioms Track1.logSeparation_iff_logSeparationNat
#print axioms Track1.logSeparation_of_x1z
#print axioms Track1.finite_of_logSeparation
#print axioms Track1.finite_of_logSeparationNat
#print axioms Track1.finite_pairs_of_xyz

-- Small-order certificate soundness and finite pilot.
#print axioms PrimeComplete.PellCertificate.smoothPell_y_dvd
#print axioms PrimeComplete.PellCertificate.smoothPell_y_dvd_cap
#print axioms PrimeComplete.PellCertificate.rowValid_bounds_smooth_solution
#print axioms PrimeComplete.PellCertificate.actual_parameter_mem
#print axioms PrimeComplete.PellCertificate.cutoff_check
#print axioms PrimeComplete.PellCertificate.smallSupport_eq
#print axioms PrimeComplete.PellCertificate.orderBound_of_rows
#print axioms PrimeComplete.PellCertificate.smallOrderCertificate_of_rows
#print axioms PrimeComplete.PellCertificate.pilot_check
#print axioms PrimeComplete.PellCertificate.orderBound_six

-- Compact v7 certificate soundness and order-eight pilot.
#print axioms PrimeComplete.PellCertificate.Compact.mul_unit
#print axioms PrimeComplete.PellCertificate.Compact.reduce_congr
#print axioms PrimeComplete.PellCertificate.Compact.mul_congr
#print axioms PrimeComplete.PellCertificate.Compact.step_congr
#print axioms PrimeComplete.PellCertificate.Compact.fold_unit
#print axioms PrimeComplete.PellCertificate.Compact.exactPower_unit
#print axioms PrimeComplete.PellCertificate.Compact.fold_congr
#print axioms PrimeComplete.PellCertificate.Compact.modPower_congr
#print axioms PrimeComplete.PellCertificate.Compact.witness_of_modular_cap
#print axioms PrimeComplete.PellCertificate.Compact.divisor_mem_candidates
#print axioms PrimeComplete.PellCertificate.Compact.compactValid_bounds_smooth_solution
#print axioms PrimeComplete.PellCertificate.Compact.orderBound_of_compactRows
#print axioms PrimeComplete.PellCertificate.Compact.smallOrderCertificate_of_compactRows
#print axioms PrimeComplete.PellCertificate.Compact.compact_pilot_check
#print axioms PrimeComplete.PellCertificate.Compact.compact_orderBound_eight

-- Per-order and chunk assembly; no new computational trust.
#print axioms PrimeComplete.PellCertificate.orderBound_of_at
#print axioms PrimeComplete.PellCertificate.smallOrderCertificate_of_at
#print axioms PrimeComplete.PellCertificate.wallFrom_thirteen_iff
#print axioms PrimeComplete.PellCertificate.terminalPairBound_of_wallFrom
#print axioms PrimeComplete.PellCertificate.noPCFrom_of_wallFrom
#print axioms PrimeComplete.PellCertificate.terminalPairBound_of_noPCFrom
#print axioms PrimeComplete.PellCertificate.Compact.orderBoundAt_of_compactRows
#print axioms PrimeComplete.PellCertificate.Compact.parameterBounds_of_rows
#print axioms PrimeComplete.PellCertificate.Compact.parameterBounds_append
#print axioms PrimeComplete.PellCertificate.Compact.orderBoundAt_of_parameterBounds

-- Track 0 growth reductions, carrier capacity and binomial mass.
#print axioms PrimeComplete.Track0.eligible_positive
#print axioms PrimeComplete.Track0.run_step_ge
#print axioms PrimeComplete.Track0.advance_cross_iff_threshold
#print axioms PrimeComplete.Track0.first_cross_iff_threshold
#print axioms PrimeComplete.Track0.twoStep_iff_thresholdJump
#print axioms PrimeComplete.Track0.new_pc_of_same_G
#print axioms PrimeComplete.Track0.forced_iff_strictReachableGrowth
#print axioms PrimeComplete.Track0.reachable_G_bounds
#print axioms PrimeComplete.Track0.dvd_of_prime_le_G_of_pc
#print axioms PrimeComplete.Track0.large_prime_unique_carrier
#print axioms PrimeComplete.Track0.large_primes_distinct_carrier
#print axioms PrimeComplete.Track0.large_support_capacity
#print axioms PrimeComplete.Track0.pc_large_prime_capacity
#print axioms PrimeComplete.Track0.pc_large_primorial_dvd_choose
#print axioms PrimeComplete.Track0.pc_binomial_theta_mass
#print axioms PrimeComplete.Track0.log_choose_le_factorial_mass
#print axioms PrimeComplete.Track0.log_choose_le_entropy
#print axioms PrimeComplete.Track0.pc_binomial_entropy
#print axioms PrimeComplete.Track0.threshold_le_G_iff_carrier_missing
#print axioms PrimeComplete.Track0.missing_of_cofactor_gap
#print axioms PrimeComplete.Track0.advance_cross_of_cofactor_layers
#print axioms PrimeComplete.Track0.twoStep_of_cofactor_layers

-- Eventual Wall: symbolic, independent of production certificates.
#print axioms PrimeComplete.order_le_orderCeiling
#print axioms PrimeComplete.orderPrimorial_eq
#print axioms PrimeComplete.smooth_gpf_le_orderCeiling
#print axioms PrimeComplete.theta_orderCeiling_le_log_A118478
#print axioms PrimeComplete.eventualWall_of_logSeparation
#print axioms PrimeComplete.eventualWall_of_x1z
#print axioms PrimeComplete.eventualWall_of_xyz

-- Shared OEIS predicate and conditional existence of a greatest term.
#print axioms PrimeComplete.OEIS.A141399_nonempty
#print axioms PrimeComplete.OEIS.consecutivePrimeDivisors_iff_isPrimeComplete
#print axioms PrimeComplete.OEIS.mem_A141399_iff_consecutivePrimeDivisors
#print axioms PrimeComplete.OEIS.A141399_eq_consecutivePrimeDivisors
#print axioms PrimeComplete.OEIS.smoothPairs_mono_order
#print axioms PrimeComplete.OEIS.A141399_finite_of_eventualWall
#print axioms PrimeComplete.OEIS.A141399_finite_of_x1z
#print axioms PrimeComplete.OEIS.A141399_finite_of_xyz
#print axioms PrimeComplete.OEIS.A141399_has_greatest_of_finite
#print axioms PrimeComplete.OEIS.A141399_has_greatest_of_x1z
#print axioms PrimeComplete.OEIS.A141399_has_greatest_of_xyz

-- Reusable prime-completeness and standalone conditional Brocard proof.
#print axioms PrimeComplete.isPrimeComplete_two_dvd
#print axioms PrimeComplete.isPrimeComplete_ne_zero
#print axioms PrimeComplete.isPrimeComplete_one_lt
#print axioms PrimeComplete.not_isPrimeComplete_zero
#print axioms PrimeComplete.not_isPrimeComplete_one
#print axioms PrimeComplete.isPrimeComplete_iff_downward
#print axioms PrimeComplete.isPrimeComplete_congr
#print axioms PrimeComplete.isPrimeComplete_factorial
#print axioms PrimeComplete.isPrimeComplete_primorial
#print axioms PrimeComplete.isPrimeComplete_mul_iff
#print axioms PrimeComplete.OEIS.mem_A141399_iff
#print axioms PrimeComplete.OEIS.terminalPairBound_of_A141399_greatest
#print axioms PrimeComplete.OEIS.erdos_398_of_A141399_greatest
#print axioms PrimeComplete.OEIS.A141399Known_greatest
#print axioms PrimeComplete.OEIS.erdos_398_of_A141399_exact
#print axioms PrimeComplete.isPrimeComplete_iff_track0
#print axioms PrimeComplete.isPrimeComplete_iff_track1
#print axioms PrimeComplete.isPrimeComplete_pair_iff

-- Finiteness implications for Brocard's equation.
#print axioms PrimeComplete.OEIS.brocard_finite_of_A141399_finite
#print axioms PrimeComplete.OEIS.brocard_finite_of_eventualWall
#print axioms PrimeComplete.OEIS.brocard_finite_of_x1z
#print axioms PrimeComplete.OEIS.brocard_finite_of_xyz

-- Exact-integer support-deficit lemma (standard axioms only).
#print axioms PrimeComplete.prod_le_largestSubsetProduct
#print axioms PrimeComplete.largestSubsetProduct_zero
#print axioms PrimeComplete.suppliedComplement_dvd
#print axioms PrimeComplete.complementaryProduct_factor
#print axioms PrimeComplete.complementaryProduct_le_mul_largestSubsetProduct
#print axioms PrimeComplete.supportDeficit_ge_succ_of_mul_lt
#print axioms PrimeComplete.supportDeficit_pos_of_lt_complementaryProduct
#print axioms PrimeComplete.missingPrimes_eq_sdiff
#print axioms PrimeComplete.supportDeficit_eq_order_sub_card
#print axioms PrimeComplete.complementaryProduct_eq_primorial_div
#print axioms PrimeComplete.refined_support_deficit
#print axioms PrimeComplete.not_primeComplete_of_supportDeficit_pos
#print axioms PrimeComplete.not_primeComplete_of_sdl

-- Structural mask coverage.
#print axioms PrimeComplete.PellCertificate.Compact.exists_maskParameter
#print axioms PrimeComplete.PellCertificate.Compact.parameterSpace_exists_mask
#print axioms PrimeComplete.PellCertificate.Compact.maskPrimes_check
#print axioms PrimeComplete.PellCertificate.Compact.maskRangeBounds_of_parameters
#print axioms PrimeComplete.PellCertificate.Compact.maskRangeBounds_append
#print axioms PrimeComplete.PellCertificate.Compact.orderBoundAt_of_maskRangeBounds

-- Independent kernel sieve.
#print axioms PrimeComplete.Track0.KernelSieve.strip_spec
#print axioms PrimeComplete.Track0.KernelSieve.scan_spec
#print axioms PrimeComplete.Track0.KernelSieve.primes_nodup
#print axioms PrimeComplete.Track0.KernelSieve.primes_prime
#print axioms PrimeComplete.Track0.KernelSieve.cutoff_prefix
#print axioms PrimeComplete.Track0.KernelSieve.prefix_cutoff
#print axioms PrimeComplete.Track0.KernelSieve.cutoff_lt_37
#print axioms PrimeComplete.Track0.KernelSieve.scan_primeComplete_iff
#print axioms PrimeComplete.Track0.KernelSieve.pairSieve_spec
#print axioms PrimeComplete.Track0.KernelSieve.mem_chunk

-- Mathematical assembly of independent finite certificates.
#print axioms PrimeComplete.OEIS.primeComplete_order_eq_card
#print axioms PrimeComplete.OEIS.bounded_primeComplete_order_le_eleven
#print axioms PrimeComplete.OEIS.order_le_13_eq_catalogue_of_certificates
#print axioms PrimeComplete.OEIS.A141399_order_le_13_of_certificates
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_certificates
#print axioms PrimeComplete.OEIS.knownStarts_ncard
#print axioms PrimeComplete.OEIS.knownStarts_not_dvd_23
#print axioms PrimeComplete.OEIS.knownStarts_order_le_eight
#print axioms PrimeComplete.OEIS.A141399_order_gap_of_catalogue

-- Effective Track 1 closure (all constants and numerical bounds explicit).
#print axioms PrimeComplete.smooth_gpf_le_orderPrime
#print axioms PrimeComplete.log_A002072_le_envelope
#print axioms PrimeComplete.wallAt_of_effectiveEnvelope
#print axioms PrimeComplete.effectiveX1Z_envelope_mono
#print axioms PrimeComplete.wallAt_of_effectiveX1Z
#print axioms PrimeComplete.wallAt_of_effectiveX1Z_theta
#print axioms PrimeComplete.wall_of_effectiveX1Z
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_effectiveX1Z

-- Generalized monotone effective tail, including Mathlib specialization.
#print axioms PrimeComplete.orderPrime_mono
#print axioms PrimeComplete.orderPrime_le_orderCeiling
#print axioms PrimeComplete.normalizedTail_antitone
#print axioms PrimeComplete.normalizedTail_bounds
#print axioms PrimeComplete.normalizedTail_separation
#print axioms PrimeComplete.wallAt_of_normalizedTail
#print axioms PrimeComplete.wall_tail_of_normalized_error
#print axioms PrimeComplete.mathlibThetaError_antitone
#print axioms PrimeComplete.mathlibThetaError_lower_bound
#print axioms PrimeComplete.wall_tail_of_mathlibTheta
#print axioms PrimeComplete.wallAt_of_A118478_lower_bound
#print axioms PrimeComplete.wall_of_effectiveX1Z_regions
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_effectiveX1Z_regions

-- A118478 certification foundations.
#print axioms PrimeComplete.A118478Certificate.admissible_iff_prime_allocations
#print axioms PrimeComplete.A118478Certificate.lower_bound_of_exclusion
#print axioms PrimeComplete.A118478Certificate.exact_of_exclusion
#print axioms PrimeComplete.A118478Certificate.mod_eq_pred_of_dvd_succ
#print axioms PrimeComplete.A118478Certificate.sum_modEq_of_pointwise
#print axioms PrimeComplete.A118478Certificate.modEq_primorial_of_pointwise
#print axioms PrimeComplete.A118478Certificate.allocation_complete
#print axioms PrimeComplete.A118478Certificate.sum_rounding_bounds
#print axioms PrimeComplete.A118478Certificate.circular_filter_complete
#print axioms PrimeComplete.A118478Certificate.circular_filter_shift

-- Mixed direct exclusion and effective hypotheses.
#print axioms PrimeComplete.orderExcluded_of_wall
#print axioms PrimeComplete.primeComplete_gpf_eq_orderPrime
#print axioms PrimeComplete.tailEffectiveX1Z_of_global
#print axioms PrimeComplete.orderExcluded_of_tail_separation
#print axioms PrimeComplete.effectiveX1Z_necessary_parameter_bound
#print axioms PrimeComplete.not_effectiveX1Z_of_counterexample
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_exclusion
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_effectiveX1Z_exclusion_regions
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_tail_separation

-- Hypothesis-independent separation and tail regions.
#print axioms PrimeComplete.separation_of_theta
#print axioms PrimeComplete.separation_of_A118478_lower_bound
#print axioms PrimeComplete.separation_of_normalizedTail
#print axioms PrimeComplete.separation_tail_of_mathlibTheta
#print axioms PrimeComplete.separation_of_regions
#print axioms PrimeComplete.tailEffectiveX1Z_necessary_parameter_bound
#print axioms PrimeComplete.not_tailEffectiveX1Z_of_counterexample
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_tail_regions

-- A118478 monotone block cover.
#print axioms PrimeComplete.primeSupport_subset_of_le
#print axioms PrimeComplete.A118478_mono
#print axioms PrimeComplete.separation_of_A118478_block
#print axioms PrimeComplete.separation_of_block_cover
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_tail_block_regions

-- Exact integer threshold arithmetic.
#print axioms PrimeComplete.ExactThreshold.log_two_lower
#print axioms PrimeComplete.ExactThreshold.cubeTest_sound
#print axioms PrimeComplete.ExactThreshold.orderPrime_eq_of_count
#print axioms PrimeComplete.ExactThreshold.cubeTest_order_sound
#print axioms PrimeComplete.ExactThreshold.block_of_cubeTest
#print axioms PrimeComplete.ExactThreshold.primary_20_21_threshold
#print axioms PrimeComplete.ExactThreshold.primary_22_23_threshold
#print axioms PrimeComplete.ExactThreshold.primary_24_26_threshold
#print axioms PrimeComplete.ExactThreshold.primary_27_29_threshold
#print axioms PrimeComplete.ExactThreshold.primary_30_34_threshold
#print axioms PrimeComplete.ExactThreshold.primary_35_38_threshold
#print axioms PrimeComplete.ExactThreshold.primary_39_44_threshold
#print axioms PrimeComplete.ExactThreshold.primary_45_50_threshold
#print axioms PrimeComplete.ExactThreshold.primary_51_58_threshold

-- CRT threshold tree soundness and pilot controls.
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.allAlloc_of_Alloc
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.lift_lt
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.lift_complete
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.terminal_unique
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.terminal_sound
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.check_sound
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.exclusion_of_check
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.pilot_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.pilot_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.pilot_positive_control
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.pilot_exhaustion_control
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.pilot_exact

-- Complete CRT cuts and production pilot.
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.parent_excluded
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.frontier_length
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.cutModulus_pos
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.frontier_canonical
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.cut_sound
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.cut_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.bad_coefficients_control
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.repeated_prime_control
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.subset_order_control
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.cut_pilot
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block20_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block20_exclusion

-- Indexed cut soundness and block 22 comparison.
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.mem_frontier_iff_index
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.indexed_cut_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.indexChecks_append
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.indexChecks_singleton
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.indexed_range_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_pre_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_post_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_depth
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_chunk0
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_chunk1
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_chunk2
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_chunk3
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block22_indexed

-- Uniform indexed production certificates.
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.indexChecks_uniform
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.indexChecks_of_range
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_pre_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_post_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_depth
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk00
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk01
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk02
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk03
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk04
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk05
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk06
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk07
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk08
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk09
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk10
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk11
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk12
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk13
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk14
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_chunk15
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block24_indexed
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_pre_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_post_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_depth
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk00
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk01
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk02
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk03
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk04
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk05
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk06
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk07
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk08
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk09
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk10
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk11
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk12
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk13
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk14
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_chunk15
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block27_indexed

-- Block 30–34 production certificate.
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_pre_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_post_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_depth
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk00
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk01
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk02
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk03
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk04
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk05
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk06
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk07
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk08
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk09
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk10
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk11
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk12
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk13
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk14
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk15
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk16
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk17
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk18
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk19
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk20
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk21
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk22
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk23
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk24
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk25
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk26
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk27
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk28
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk29
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk30
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_chunk31
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.block30_indexed

-- R=17 arithmetic and conditional closure.
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.order18_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.order19_witness_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.order19_no_witness_control
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.order19_wrong_witness_control
#print axioms PrimeComplete.OEIS.A141399_eq_catalogue_of_R17_block_regions

-- Exact analytic region (also used by R13).
#print axioms PrimeComplete.R17.theta_59_539
#print axioms PrimeComplete.R17.tail_test_3907
#print axioms PrimeComplete.R17.separation_from_540
#print axioms PrimeComplete.R17.separation_from_59

-- R13 low-order arithmetic and conditional bridge.
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.primeComplete_gt_of_witnessListCheck
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_nextPrime
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_modulus
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_leaves
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_witnesses
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_check
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_omit_witness_0
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order14_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order15_nextPrime
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order15_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order15_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order15_modulus
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order15_leaves
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order15_check
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order15_allocation_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order15_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_nextPrime
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_modulus
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_leaves
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_witnesses
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_check
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_omit_witness_0
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_omit_witness_1
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_omit_witness_2
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order16_exclusion
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_nextPrime
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_support
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_valid
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_modulus
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_leaves
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_witnesses
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_check
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_omit_witness_0
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_omit_witness_1
#print axioms PrimeComplete.A118478Certificate.ThresholdTree.r13Order17_exclusion
#print axioms PrimeComplete.R13.order14_threshold
#print axioms PrimeComplete.R13.exclude14
#print axioms PrimeComplete.R13.order15_threshold
#print axioms PrimeComplete.R13.exclude15
#print axioms PrimeComplete.R13.order16_threshold
#print axioms PrimeComplete.R13.exclude16
#print axioms PrimeComplete.R13.order17_threshold
#print axioms PrimeComplete.R13.exclude17
#print axioms PrimeComplete.R13.exclude14_17

-- R13 complete mathematical spine (distributed bounds explicit here).
#print axioms PrimeComplete.R13.separation_20_58
#print axioms PrimeComplete.R13.exclude_above13
