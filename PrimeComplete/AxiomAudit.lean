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

-- Red Queen and actual signed exponent code interpretation.
#print axioms PrimeComplete.Track1.RedQueen.primeSupport_succ
#print axioms PrimeComplete.Track1.RedQueen.primorial_succ
#print axioms PrimeComplete.Track1.RedQueen.primorialLog_eq
#print axioms PrimeComplete.Track1.RedQueen.smoothPairs_mono
#print axioms PrimeComplete.Track1.RedQueen.smooth_ceiling_mono
#print axioms PrimeComplete.Track1.RedQueen.ceiling_pos
#print axioms PrimeComplete.Track1.RedQueen.deficit_pos_iff
#print axioms PrimeComplete.Track1.RedQueen.wallAt_of_deficit_pos
#print axioms PrimeComplete.Track1.RedQueen.deficit_excludes
#print axioms PrimeComplete.Track1.RedQueen.deficit_increment
#print axioms PrimeComplete.Track1.RedQueen.deficit_plateau
#print axioms PrimeComplete.Track1.RedQueen.deficit_monotone_from
#print axioms PrimeComplete.Track1.RedQueen.wallFrom_of_incrementDominance
#print axioms PrimeComplete.Track1.RedQueen.terminal_of_incrementDominance
#print axioms PrimeComplete.Track1.LatticeCounting.coord_ofCoords
#print axioms PrimeComplete.Track1.LatticeCounting.ofCoords_coord
#print axioms PrimeComplete.Track1.LatticeCounting.exponent_sum
#print axioms PrimeComplete.Track1.LatticeCounting.signedExponent_ne_zero
#print axioms PrimeComplete.Track1.LatticeCounting.mass_eq_sum
#print axioms PrimeComplete.Track1.LatticeCounting.primeAt_prime
#print axioms PrimeComplete.Track1.LatticeCounting.primeAt_injective
#print axioms PrimeComplete.Track1.LatticeCounting.primeSupport_eq_image
#print axioms PrimeComplete.Track1.LatticeCounting.factorA_pos
#print axioms PrimeComplete.Track1.LatticeCounting.factorB_pos
#print axioms PrimeComplete.Track1.LatticeCounting.log_factorA
#print axioms PrimeComplete.Track1.LatticeCounting.log_factorB
#print axioms PrimeComplete.Track1.LatticeCounting.mass_eq_log_factors
#print axioms PrimeComplete.Track1.LatticeCounting.imbalance_eq_log_ratio
#print axioms PrimeComplete.Track1.LatticeCounting.mass_ge_primorialLog
#print axioms PrimeComplete.Track1.LatticeCounting.code_unit_gap_iff
#print axioms PrimeComplete.Track1.LatticeCounting.imbalance_pos
#print axioms PrimeComplete.Track1.LatticeCounting.code_unit_gap_iff_width
#print axioms PrimeComplete.Track1.LatticeCounting.width_le_primorial_scale
#print axioms PrimeComplete.Track1.LatticeCounting.exists_code_of_primeComplete
#print axioms PrimeComplete.Track1.LatticeCounting.noPCFrom_of_quantizedSeparation
#print axioms PrimeComplete.Track1.LatticeCounting.terminal_of_quantizedSeparation
#print axioms PrimeComplete.Track1.LatticeCounting.noPCFrom_of_capped_separation
