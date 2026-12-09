import Char2Chowla

/-!
# Char2Chowla.AxiomsCheck

Verifies that all 137 headline theorems across Parts 1–9 depend ONLY on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero incomplete
proofs, zero custom axioms, zero unverified compiler reductions.

Parts 1–4 contribute 50 headline theorems (8 + 12 + 15 + 15); Part 5
(`Part5Char2PolyBridge`, the `Polynomial (ZMod 2)` bridge and the R2 audit
guards) contributes 23; Part 6 (`Part6StickelbergerDalens`, the Stickelberger–Dalén
parity bridge) contributes 18; Part 7 (`Part7EndToEndCosetChowla`, the end-to-end
coset decomposition and Dickson bound) contributes 8; Part 8
(`Part8WittHenselMod8`, Witt–Hensel mod-8 factorization, infinity-phase sign,
matrix determinant mod 8, block trace/`e₂`, and characteristic-2 exact-differential
cancellation) contributes 16; Part 9 (`Part9KernelMomentAndFullSpace`, extended
all-`c` kernel-moment bound, real-exponent divisor-moment bound, bulk+tail
assembly, Euler-product positivity, prime-count & Rankin bounds, `V₂` hypercube
moments, and exponent balancing) contributes 22.

The release gate `lean/verify_axioms.py` recompiles all parts together with
these commands and exits `0` only if there are zero errors, zero warnings, zero
occurrences of `sorryAx`, and every axiom set is a subset of the three standard
axioms above.
-/

-- Part 1: Frobenius-Split Quadratic Collapse, Dickson Evaluation & Symplectic Rank (8 headline theorems)
#print axioms Char2Chowla.Part1.frobenius_split_squarefree_iff_isCoprime
#print axioms Char2Chowla.Part1.frobenius_split_coset_pair_squarefree
#print axioms Char2Chowla.Part1.char2_cube_third_diff_eq_zero
#print axioms Char2Chowla.Part1.char2_cubic_trace_polar
#print axioms Char2Chowla.Part1.char2_cubic_trace_third_diff
#print axioms Char2Chowla.Part1.char2_hensel_derivative_identity
#print axioms Char2Chowla.Part1.dickson_char_sum_exact
#print axioms Char2Chowla.Part1.symplectic_rank_lower_bound

-- Part 2: Double-Frobenius Localization, Exact 2D Walsh Cubic-Root Theorem & CRT Factorization (12 headline theorems)
#print axioms Char2Chowla.Part2.double_frobenius_derivative
#print axioms Char2Chowla.Part2.four_way_frobenius_expansion
#print axioms Char2Chowla.Part2.double_frobenius_congruence_lift
#print axioms Char2Chowla.Part2.double_frobenius_perfect_square_collapse
#print axioms Char2Chowla.Part2.double_frobenius_recip_numerator
#print axioms Char2Chowla.Part2.frobenius_split_shift_T_plus_one
#print axioms Char2Chowla.Part2.f2_linear_coprime_obstruction
#print axioms Char2Chowla.Part2.exact_2d_walsh_master_identity
#print axioms Char2Chowla.Part2.exact_2d_walsh_trace_one_vanish
#print axioms Char2Chowla.Part2.exact_2d_walsh_abs_le_four_card
#print axioms Char2Chowla.Part2.crt_2d_walsh_factorization
#print axioms Char2Chowla.Part2.routeB_exponent_budget

-- Part 3: Even-Order 2s-Point Collapse, Partial-Fraction Roots & Rademacher Moments (15 headline theorems)
#print axioms Char2Chowla.Part3.even_sum_universal_cancel
#print axioms Char2Chowla.Part3.odd_sum_universal_retain
#print axioms Char2Chowla.Part3.even_sum_cubic_trace_polar
#print axioms Char2Chowla.Part3.even_sum_cubic_trace_third_diff
#print axioms Char2Chowla.Part3.even_sum_polar_alternating_bilinear
#print axioms Char2Chowla.Part3.pfCleared_ne_zero
#print axioms Char2Chowla.Part3.pfCleared_natDegree_le
#print axioms Char2Chowla.Part3.partial_fraction_root_card_le_2s
#print axioms Char2Chowla.Part3.partial_fraction_zero_root_card_le
#print axioms Char2Chowla.Part3.oddSupport_card_even
#print axioms Char2Chowla.Part3.prod_eq_prod_oddSupport
#print axioms Char2Chowla.Part3.even_power_sign_expansion
#print axioms Char2Chowla.Part3.rademacher_even_moment_sum
#print axioms Char2Chowla.Part3.even_moment_minus_rademacher_eq_even_correlations
#print axioms Char2Chowla.Part3.antipodal_sign_pattern_fourier

-- Part 4: Smooth-Factor L¹-Plancherel, General-Shift Shear & Odd-Degree M_{2m+1} Core (15 headline theorems)
#print axioms Char2Chowla.Part4.half_space_cauchy_schwarz_l1_bound
#print axioms Char2Chowla.Part4.half_space_parseval_normalized
#print axioms Char2Chowla.Part4.half_space_integrality_two_thirds_bound
#print axioms Char2Chowla.Part4.translation_invariant_walsh_annihilation
#print axioms Char2Chowla.Part4.char2_general_shift_shear_cancel
#print axioms Char2Chowla.Part4.surjective_addMonoidHom_fiber_average
#print axioms Char2Chowla.Part4.surjective_crt_product_average
#print axioms Char2Chowla.Part4.d1_d2_plancherel_l1_product_bound
#print axioms Char2Chowla.Part4.affine_subbox_codimension_and_h_cancellation
#print axioms Char2Chowla.Part4.exponent_balancing_core
#print axioms Char2Chowla.Part4.generating_function_euler_factor_identity
#print axioms Char2Chowla.Part4.odd_degree_monic_and_natDegree
#print axioms Char2Chowla.Part4.odd_degree_deriv_coeff_top
#print axioms Char2Chowla.Part4.odd_degree_box_dimensions
#print axioms Char2Chowla.Part4.char2_frobenius_split_squarefree_iff_isCoprime

-- Part 5: Polynomial (ZMod 2) bridge + R2 audit guards (23 headline theorems)
-- §1 polynomial Möbius on (ZMod 2)[X]
#print axioms Char2Chowla.Part5.mu_eq_pow_factors
#print axioms Char2Chowla.Part5.mu_of_not_squarefree
#print axioms Char2Chowla.Part5.mu_irreducible
#print axioms Char2Chowla.Part5.mu_mul_coprime
#print axioms Char2Chowla.Part5.mu_one
-- §2 M_n(F_2) enumeration
#print axioms Char2Chowla.Part5.card_monic_deg_zmod2
#print axioms Char2Chowla.Part5.card_even_split_box
-- §3 Frobenius splitting existence and uniqueness
#print axioms Char2Chowla.Part5.zmod2_sq
#print axioms Char2Chowla.Part5.expand_two_injective
#print axioms Char2Chowla.Part5.frobenius_split_exists
#print axioms Char2Chowla.Part5.frobenius_split_unique
#print axioms Char2Chowla.Part5.frobenius_split_exists_unique
-- §4 characteristic-2 c = 0 partial-fraction degree strengthening
#print axioms Char2Chowla.Part5.char2_derivative_coeff_eq_zero_of_odd
#print axioms Char2Chowla.Part5.char2_derivative_natDegree_le_2s_sub_2
#print axioms Char2Chowla.Part5.char2_pf_cleared_natDegree_le_2s_sub_2
#print axioms Char2Chowla.Part5.char2_pf_numerator_eq_derivative
-- §5 signed Witt–Hensel infinity-phase congruence (M1 guard)
#print axioms Char2Chowla.Part5.witt_inf_phase_signed_eq_one
#print axioms Char2Chowla.Part5.witt_inf_phase_unsigned_ne_one_of_odd
-- §6 C1 guard — dual-term K ≤ m/3 exponent comparison
#print axioms Char2Chowla.Part5.c1_exponent_comparison
#print axioms Char2Chowla.Part5.c1_two_term_exponent_domination
-- §7 C2 guard — monic degree-2m / degree-(2m+1) correspondence and window
#print axioms Char2Chowla.Part5.even_degree_split_monic
#print axioms Char2Chowla.Part5.odd_degree_split_monic
#print axioms Char2Chowla.Part5.c2_even_branch_window

-- Part 6: The Stickelberger–Dalén Parity Bridge (18 headline theorems)
#print axioms Char2Chowla.Part6.vanderDet_eq_even_sub_odd
#print axioms Char2Chowla.Part6.vander_split_identity
#print axioms Char2Chowla.Part6.odd_lift_disc_mod8_invariant
#print axioms Char2Chowla.Part6.char2_sq_eq_self_cases
#print axioms Char2Chowla.Part6.dalen_prod_sq_eq_self
#print axioms Char2Chowla.Part6.frobenius_cycle_dalen_invariant
#print axioms Char2Chowla.Part6.frobenius_cycle_dalen_fixed_nonvacuous
#print axioms Char2Chowla.Part6.frobenius_cycle_dalen_swap_realized
#print axioms Char2Chowla.Part6.exists_char2_field_prim_cube_root
#print axioms Char2Chowla.Part6.dalenInv_irreducible
#print axioms Char2Chowla.Part6.dalenInv_one
#print axioms Char2Chowla.Part6.dalenInv_mul_of_ne_zero
#print axioms Char2Chowla.Part6.dalen_multiplicativity_coprime
#print axioms Char2Chowla.Part6.natDegree_eq_sum_normalizedFactors
#print axioms Char2Chowla.Part6.dalenInv_eq_natDegree_add_card
#print axioms Char2Chowla.Part6.stickelberger_dalen_moebius_zmod2
#print axioms Char2Chowla.Part6.stickelberger_dalen_moebius_zmod2_monic
#print axioms Char2Chowla.Part6.muZMod2_of_not_squarefree

-- Part 7: End-to-End Coset Decomposition and Dickson Bound over (ZMod 2)[X] (8 headline theorems)
#print axioms Char2Chowla.Part7.coset_mobius_product_pm_one
#print axioms Char2Chowla.Part7.coset_mobius_product_eq_zero_of_not_coprime
#print axioms Char2Chowla.Part7.coset_mobius_sum_dickson_bound
#print axioms Char2Chowla.Part7.family_Fmd_card_exact
#print axioms Char2Chowla.Part7.family_Fmd_coset_decomposition
#print axioms Char2Chowla.Part7.coset_chowla_raw_bound
#print axioms Char2Chowla.Part7.theorem_1_3_i_zmod2_assembly
#print axioms Char2Chowla.Part7.theorem_m1_exact

-- Part 8: Witt-Hensel Mod-8 Factorization, Infinity Phase, Det Mod 8, Block e2 & Exact Differentials (16 headline theorems)
#print axioms Char2Chowla.Part8.coeff_mul_of_natDegree_le
#print axioms Char2Chowla.Part8.int_lift_deriv_splitting
#print axioms Char2Chowla.Part8.int_lift_G_coeff_top
#print axioms Char2Chowla.Part8.hensel_mod8_factorization_exists
#print axioms Char2Chowla.Part8.hensel_mod8_shift_invariance
#print axioms Char2Chowla.Part8.hensel_mod8_shift_degree_arith
#print axioms Char2Chowla.Part8.signed_infinity_phase_mod4
#print axioms Char2Chowla.Part8.unsigned_infinity_phase_mod4_odd
#print axioms Char2Chowla.Part8.e2Mat_eq_charpoly_coeff
#print axioms Char2Chowla.Part8.det_submatrix_add_two_smul_cast
#print axioms Char2Chowla.Part8.det_one_add_two_X_add_four_Y_mod8
#print axioms Char2Chowla.Part8.coeff_sq_top_char2
#print axioms Char2Chowla.Part8.block_lower_tri_same_diag_char2
#print axioms Char2Chowla.Part8.char2_exact_differential_cancel
#print axioms Char2Chowla.Part8.char2_exact_differential_cancel_R
#print axioms Char2Chowla.Part8.char2_squarefull_deriv_cube_vanish

-- Part 9: Kernel-Moment, Divisor-Moment, Bulk+Tail Assembly, Euler Positivity & Full-Space Analytic Core (22 headline theorems)
#print axioms Char2Chowla.Part9.quadratic_roots_card_le_two
#print axioms Char2Chowla.Part9.char2_prod_quadratic_roots_card_le_two
#print axioms Char2Chowla.Part9.sum_pow_two_sub_card_eq_three_pow
#print axioms Char2Chowla.Part9.kernel_moment_degree_exponent_le
#print axioms Char2Chowla.Part9.all_c_kernel_moment_bound
#print axioms Char2Chowla.Part9.rising_binom_ge_base
#print axioms Char2Chowla.Part9.omega_pow_le_rising_binom_prod
#print axioms Char2Chowla.Part9.le_choose_add_sub_one
#print axioms Char2Chowla.Part9.divisor_moment_weight_domination
#print axioms Char2Chowla.Part9.nat_divisor_moment_coeff_bound
#print axioms Char2Chowla.Part9.nat_divisor_moment_coeff_bound_fintype
#print axioms Char2Chowla.Part9.squarefull_pair_degree_count_bound
#print axioms Char2Chowla.Part9.coset_cauchy_schwarz_sqrt
#print axioms Char2Chowla.Part9.dickson_cs_kernel_moment_assembly
#print axioms Char2Chowla.Part9.admissible_euler_factor_pos
#print axioms Char2Chowla.Part9.admissible_euler_product_pos
#print axioms Char2Chowla.Part9.prime_count_upper_and_lower_from_mobius_sum
#print axioms Char2Chowla.Part9.harmonic_le_one_add_log
#print axioms Char2Chowla.Part9.rankin_exp_prime_sum_bound
#print axioms Char2Chowla.Part9.char2_V2_moment_vanishing_and_const
#print axioms Char2Chowla.Part9.hypercube_subspace_parseval_l1_bound
#print axioms Char2Chowla.Part9.full_space_exponent_balancing

-- Part 10: Companion-Matrix Resultant Calculus and Stickelberger–Swan–Dalén Mod-8 Bridge (27 headline theorems)
#print axioms Char2Chowla.Part10.companionMatAux_apply
#print axioms Char2Chowla.Part10.charmatrix_apply
#print axioms Char2Chowla.Part10.companionMat_charpoly_eq
#print axioms Char2Chowla.Part10.map_scalar_matrix
#print axioms Char2Chowla.Part10.map_aeval_matrix
#print axioms Char2Chowla.Part10.polyRes_mul_right
#print axioms Char2Chowla.Part10.polyRes_one_right
#print axioms Char2Chowla.Part10.polyRes_C_right
#print axioms Char2Chowla.Part10.polyRes_X_sub_C_right
#print axioms Char2Chowla.Part10.polyRes_modEq_of_modEq
#print axioms Char2Chowla.Part10.reindexAlgEquiv_apply_eq
#print axioms Char2Chowla.Part10.polyRes_cast_eq
#print axioms Char2Chowla.Part10.aeval_companionMat_self
#print axioms Char2Chowla.Part10.polyRes_add_mul_left
#print axioms Char2Chowla.Part10.polyRes_of_splits
#print axioms Char2Chowla.Part10.polyRes_eq_resultant_of_splits
#print axioms Char2Chowla.Part10.polyRes_eq_resultant_field
#print axioms Char2Chowla.Part10.polyRes_eq_resultant
#print axioms Char2Chowla.Part10.polyRes_mul_left
#print axioms Char2Chowla.Part10.polyRes_swap_monic
#print axioms Char2Chowla.Part10.polyRes_swap_even_deg
#print axioms Char2Chowla.Part10.signedDisc_mul
#print axioms Char2Chowla.Part10.polyRes_odd_of_isCoprime_zmod2
#print axioms Char2Chowla.Part10.disc_mul_mod8_of_coprime_zmod2
#print axioms Char2Chowla.Part10.signedDisc_of_natDegree_le_one
#print axioms Char2Chowla.Part10.stickelberger_swan_mod8_of_factorization
#print axioms Char2Chowla.Part10.dalenInv_moebius

-- Part 11: Companion-Matrix Euler Trace, Residues on P^1 & Theorem 3.1 Step 3 Collapse (44 headline theorems)
#print axioms Char2Chowla.Part11.coeff_finset_sum
#print axioms Char2Chowla.Part11.coeff_smul_eq
#print axioms Char2Chowla.Part11.nontrivial_of_one_le_natDegree
#print axioms Char2Chowla.Part11.ne_zero_of_one_le_natDegree
#print axioms Char2Chowla.Part11.ne_one_of_one_le_natDegree
#print axioms Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt
#print axioms Char2Chowla.Part11.redPow_eq_self
#print axioms Char2Chowla.Part11.coeff_redPow_of_lt
#print axioms Char2Chowla.Part11.coeff_redPow_self
#print axioms Char2Chowla.Part11.natDegree_redPow_lt
#print axioms Char2Chowla.Part11.redPow_add
#print axioms Char2Chowla.Part11.sum_coeff_redPow_eq_zero
#print axioms Char2Chowla.Part11.companionMat_apply
#print axioms Char2Chowla.Part11.companionMat_apply_ite
#print axioms Char2Chowla.Part11.sum_ite_subdiag
#print axioms Char2Chowla.Part11.sum_ite_last
#print axioms Char2Chowla.Part11.X_mul_modByMonic
#print axioms Char2Chowla.Part11.coeff_redPow_succ
#print axioms Char2Chowla.Part11.companionMat_pow_apply
#print axioms Char2Chowla.Part11.trace_companionMat_pow
#print axioms Char2Chowla.Part11.sum_range_add_coeff
#print axioms Char2Chowla.Part11.sum_diagSum_eq
#print axioms Char2Chowla.Part11.sum_derivTrace_eq
#print axioms Char2Chowla.Part11.diagSum_add
#print axioms Char2Chowla.Part11.derivTrace_add
#print axioms Char2Chowla.Part11.diagSum_eq_derivTrace
#print axioms Char2Chowla.Part11.derivTrace_eq_coeff
#print axioms Char2Chowla.Part11.euler_trace_formula_companion
#print axioms Char2Chowla.Part11.resInf_eq_coeff
#print axioms Char2Chowla.Part11.resInf_add
#print axioms Char2Chowla.Part11.resInf_smul
#print axioms Char2Chowla.Part11.resInf_zero
#print axioms Char2Chowla.Part11.resInf_eq_zero_of_natDegree_add_two_le
#print axioms Char2Chowla.Part11.coeff_mul_of_le
#print axioms Char2Chowla.Part11.derivative_derivative_eq_zero_char2
#print axioms Char2Chowla.Part11.sq_add_char2
#print axioms Char2Chowla.Part11.resInf_derivative_sq_eq_zero_char2
#print axioms Char2Chowla.Part11.local_residue_sum_partial_fraction
#print axioms Char2Chowla.Part11.char2_deriv_frob_coset
#print axioms Char2Chowla.Part11.dvd_pow_derivative_cube_of_sq
#print axioms Char2Chowla.Part11.char2_polar_cubic
#print axioms Char2Chowla.Part11.char2_third_diff_cubic
#print axioms Char2Chowla.Part11.coset_finite_place_quadratic_collapse_step3
#print axioms Char2Chowla.Part11.polar_form_eq_sum_local_residues

-- Part 12: Double-Frobenius Localization & Polynomial CRT 2D Walsh-Plancherel (66 headline theorems)
#print axioms Char2Chowla.Part12.natDegree_lt_of_mem_degreeLT
#print axioms Char2Chowla.Part12.eq_zero_of_dvd_of_mem_degreeLT
#print axioms Char2Chowla.Part12.dvd_of_mk_eq
#print axioms Char2Chowla.Part12.mk_injective_of_degreeLT_le
#print axioms Char2Chowla.Part12.mk_injective_on_degreeLT
#print axioms Char2Chowla.Part12.coeff_mul_eq_zero
#print axioms Char2Chowla.Part12.degree_mul_lt_of_mem_degreeLT
#print axioms Char2Chowla.Part12.mk_mkRep
#print axioms Char2Chowla.Part12.mk_modByMonic
#print axioms Char2Chowla.Part12.smul_mk
#print axioms Char2Chowla.Part12.mem_degreeLT_modByMonic
#print axioms Char2Chowla.Part12.resCoeff_add
#print axioms Char2Chowla.Part12.modByMonic_C_mul
#print axioms Char2Chowla.Part12.resCoeff_C_mul
#print axioms Char2Chowla.Part12.resCoeff_eq_of_dvd_sub
#print axioms Char2Chowla.Part12.resCoeff_eq_of_mk_eq
#print axioms Char2Chowla.Part12.pairQ_comm
#print axioms Char2Chowla.Part12.pairQ_mk_left
#print axioms Char2Chowla.Part12.pairQ_mk_mk
#print axioms Char2Chowla.Part12.pairQ_add_left
#print axioms Char2Chowla.Part12.pairQ_smul_left
#print axioms Char2Chowla.Part12.pairQ_add_right
#print axioms Char2Chowla.Part12.pairQ_smul_right
#print axioms Char2Chowla.Part12.pairQ_zero_right
#print axioms Char2Chowla.Part12.pairBilin_apply
#print axioms Char2Chowla.Part12.pairQ_nondegenerate
#print axioms Char2Chowla.Part12.finrank_degreeLT
#print axioms Char2Chowla.Part12.card_degreeLT
#print axioms Char2Chowla.Part12.subboxMap_apply
#print axioms Char2Chowla.Part12.invMulMap_apply
#print axioms Char2Chowla.Part12.subboxMap_injective
#print axioms Char2Chowla.Part12.exists_mul_inv_mk
#print axioms Char2Chowla.Part12.invMulMap_injective
#print axioms Char2Chowla.Part12.orthogonal_complement_subbox
#print axioms Char2Chowla.Part12.card_subbox_range
#print axioms Char2Chowla.Part12.finrank_subbox_range
#print axioms Char2Chowla.Part12.subbox_injective_and_card
#print axioms Char2Chowla.Part12.finrank_orthoSub_subbox
#print axioms Char2Chowla.Part12.orthogonal_complement_subbox_shift
#print axioms Char2Chowla.Part12.plancherel_2d_prefactor_exact_cancel
#print axioms Char2Chowla.Part12.plancherel_2d_prefactor_exact_cancel_nat
#print axioms Char2Chowla.Part12.freqMap_apply
#print axioms Char2Chowla.Part12.freqMap_surjective
#print axioms Char2Chowla.Part12.card_kernel_fiber
#print axioms Char2Chowla.Part12.card_fiber_freqMap
#print axioms Char2Chowla.Part12.crt_freq_projection_surjective
#print axioms Char2Chowla.Part12.card_fiber_freqMap2
#print axioms Char2Chowla.Part12.prod_le_prod_of_nonneg
#print axioms Char2Chowla.Part12.crt_product_local_l1_average
#print axioms Char2Chowla.Part12.toFr_add
#print axioms Char2Chowla.Part12.toFr_mul
#print axioms Char2Chowla.Part12.toFr_pow
#print axioms Char2Chowla.Part12.toFr_ne_zero
#print axioms Char2Chowla.Part12.char2_nat_cast_eq_zero
#print axioms Char2Chowla.Part12.derivative_pow_of_dvd_two
#print axioms Char2Chowla.Part12.div_eq_mul_div
#print axioms Char2Chowla.Part12.pow_dvd_of_pow_two_mul_dvd_sq
#print axioms Char2Chowla.Part12.double_frob_euler_numerator_split
#print axioms Char2Chowla.Part12.double_frob_euler_split_fraction
#print axioms Char2Chowla.Part12.double_frob_ibp_square
#print axioms Char2Chowla.Part12.double_frob_ibp_square_fraction
#print axioms Char2Chowla.Part12.double_frob_pure_cube_artin_schreier
#print axioms Char2Chowla.Part12.double_frob_pure_cube_law
#print axioms Char2Chowla.Part12.double_frob_local_residue_integrand_split
#print axioms Char2Chowla.Part12.double_frob_higher_multiplicity_even
#print axioms Char2Chowla.Part12.double_frob_higher_multiplicity_odd

-- Part 13: Unconditional Stickelberger–Swan–Dalén Mod-8 Discriminant Theorem (19 headline theorems)
#print axioms Char2Chowla.Part13.rename_vanderTerm
#print axioms Char2Chowla.Part13.rename_vanderSum
#print axioms Char2Chowla.Part13.rename_vanderEven
#print axioms Char2Chowla.Part13.rename_vanderOdd
#print axioms Char2Chowla.Part13.isSymmetric_vanderEven_add_vanderOdd
#print axioms Char2Chowla.Part13.isSymmetric_vanderEven_mul_vanderOdd
#print axioms Char2Chowla.Part13.vander_split_symm_poly
#print axioms Char2Chowla.Part13.eval_vanderEven_sub_vanderOdd
#print axioms Char2Chowla.Part13.eval_vanderEven_sub_vanderOdd_eq_prod
#print axioms Char2Chowla.Part13.signedDiscAux_prod_X_sub_C
#print axioms Char2Chowla.Part13.symmS_spec
#print axioms Char2Chowla.Part13.symmP_spec
#print axioms Char2Chowla.Part13.vander_split_sq
#print axioms Char2Chowla.Part13.signedDisc_eq_sq_sub_four_mul
#print axioms Char2Chowla.Part13.odd_signedDisc_of_squarefree_mod2
#print axioms Char2Chowla.Part13.signedDisc_mod8_lift_invariant
#print axioms Char2Chowla.Part13.stickelberger_irreducible_mod8
#print axioms Char2Chowla.Part13.stickelberger_swan_mod8_unconditional
#print axioms Char2Chowla.Part13.stickelberger_moebius_from_signedDisc_mod8

-- Part 14: Smooth-Factor Generating Function, Rankin Tail & Theorem 1.1 4-Region Assembly (6 headline theorems)
#print axioms Char2Chowla.Part14.prime_poly_reciprocal_sum_lower
#print axioms Char2Chowla.Part14.euler_coeff_domination_and_gen_fn_tail
#print axioms Char2Chowla.Part14.smooth_factor_average_bound
#print axioms Char2Chowla.Part14.rankin_smooth_squarefree_tail
#print axioms Char2Chowla.Part14.region_I_II_III_IV_weights_sum
#print axioms Char2Chowla.Part14.theorem_1_1_exponent_balancing_asymptotic

-- Part16EndToEndFullSpaceChowla (37)
#print axioms Char2Chowla.Part16.split0_monic_and_deg
#print axioms Char2Chowla.Part16.split1_mem_degreeLT
#print axioms Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT
#print axioms Char2Chowla.Part16.full_space_sum_frobenius_prod
#print axioms Char2Chowla.Part16.full_space_sum_frobenius
#print axioms Char2Chowla.Part16.fullSpaceCorr_even_frobenius
#print axioms Char2Chowla.Part16.four_region_split
#print axioms Char2Chowla.Part16.full_space_four_region_partition
#print axioms Char2Chowla.Part16.four_region_budget
#print axioms Char2Chowla.Part16.card_degreeLT_zmod2
#print axioms Char2Chowla.Part16.card_monic_deg_zmod2
#print axioms Char2Chowla.Part16.pure_square_tail_bound
#print axioms Char2Chowla.Part16.region_I_weight_bound
#print axioms Char2Chowla.Part16.region_II_weight_bound
#print axioms Char2Chowla.Part16.region_III_tail_bound
#print axioms Char2Chowla.Part16.region_IV_weight_bound
#print axioms Char2Chowla.Part16.plancherel_normalization_identity
#print axioms Char2Chowla.Part16.local_l1_two_thirds
#print axioms Char2Chowla.Part16.local_l1_parallelogram_half
#print axioms Char2Chowla.Part16.parallelogram_moment_certificate
#print axioms Char2Chowla.Part16.saving_exponents
#print axioms Char2Chowla.Part16.region_IV_crt_plancherel_fiber_bound
#print axioms Char2Chowla.Part16.smooth_factor_average_two_thirds
#print axioms Char2Chowla.Part16.smooth_factor_average_half
#print axioms Char2Chowla.Part16.rankin_squarefree_tail_bound
#print axioms Char2Chowla.Part16.four_region_assembly
#print axioms Char2Chowla.Part16.theorem_1_1_full_space_even_assembly
#print axioms Char2Chowla.Part16.theorem_1_1_full_space_odd_assembly
#print axioms Char2Chowla.Part16.theorem_1_2_parallelogram_assembly
#print axioms Char2Chowla.Part16.box_poly_squarefree
#print axioms Char2Chowla.Part16.affine_subbox_net_exponent
#print axioms Char2Chowla.Part16.local_2d_walsh_bound
#print axioms Char2Chowla.Part16.local_2d_walsh_crt_factorization
#print axioms Char2Chowla.Part16.box_congruence_lift
#print axioms Char2Chowla.Part16.squarefull_pair_degree_count
#print axioms Char2Chowla.Part16.plancherel_prefactor_cancel
#print axioms Char2Chowla.Part16.double_frob_pure_cube_law_certificate

-- Part 15a: Mod-8 Hensel factorization & infinity-place cancellation (43 headline theorems)
#print axioms Char2Chowla.Part15a.derivative_frobLift
#print axioms Char2Chowla.Part15a.frobG_decomp
#print axioms Char2Chowla.Part15a.henselA2_decomp
#print axioms Char2Chowla.Part15a.henselA_mul_henselB
#print axioms Char2Chowla.Part15a.henselA_mul_henselB_mod8
#print axioms Char2Chowla.Part15a.frobLift_monic
#print axioms Char2Chowla.Part15a.frobLift_natDegree
#print axioms Char2Chowla.Part15a.henselA1_natDegree_lt
#print axioms Char2Chowla.Part15a.henselA2_natDegree_lt
#print axioms Char2Chowla.Part15a.henselA_monic
#print axioms Char2Chowla.Part15a.henselA_natDegree
#print axioms Char2Chowla.Part15a.polyRes_derivative_frobLift_mod8
#print axioms Char2Chowla.Part15a.signedDisc_mod8_hensel_split
#print axioms Char2Chowla.Part15a.frobG_natDegree
#print axioms Char2Chowla.Part15a.frobG_coeff_top
#print axioms Char2Chowla.Part15a.henselB1_natDegree_le
#print axioms Char2Chowla.Part15a.henselB1_coeff_top
#print axioms Char2Chowla.Part15a.companionMat_eq
#print axioms Char2Chowla.Part15a.trace_aeval_companionMat
#print axioms Char2Chowla.Part15a.polyRes_henselB_mod4
#print axioms Char2Chowla.Part15a.trace_henselB1_mod2
#print axioms Char2Chowla.Part15a.infinity_place_phase_mod4
#print axioms Char2Chowla.Part15a.polyRes_henselB_odd
#print axioms Char2Chowla.Part15a.signedDisc13_eq_signedDisc10
#print axioms Char2Chowla.Part15a.signedDisc13_mod8_hensel_split
#print axioms Char2Chowla.Part15a.companionMatAux_pow_of_lt
#print axioms Char2Chowla.Part15a.companionMatAux_pow_entry_eq_of_top_coeff_eq
#print axioms Char2Chowla.Part15a.aeval_companionMatAux_entry_eq_of_top_coeff_eq
#print axioms Char2Chowla.Part15a.aeval_companionMatAux_eq_zero_of_gt
#print axioms Char2Chowla.Part15a.trace_aeval_companionMatAux_eq_of_top_coeff_eq
#print axioms Char2Chowla.Part15a.aeval_companionMatAux_entry_cast_eq_of_top_coeff_eq
#print axioms Char2Chowla.Part15a.e2Mat_aeval_companionMatAux_cast_eq
#print axioms Char2Chowla.Part15a.henselB2_natDegree_le
#print axioms Char2Chowla.Part15a.frobG_shift
#print axioms Char2Chowla.Part15a.frobG_shift_natDegree_lt
#print axioms Char2Chowla.Part15a.hensel_shift
#print axioms Char2Chowla.Part15a.henselB2_shift_natDegree_le
#print axioms Char2Chowla.Part15a.frobLift_shift_eq
#print axioms Char2Chowla.Part15a.frobLift_shift_coeff_eq
#print axioms Char2Chowla.Part15a.frobLift_shift_coeff_map_eq
#print axioms Char2Chowla.Part15a.polyRes_henselB_mod8
#print axioms Char2Chowla.Part15a.infinity_place_resultant_mod8_cancel
#print axioms Char2Chowla.Part15a.coset_signedDisc_prod_eq_finite_place_mod8

-- Part 15b: Finite-place Euler collapse, pure derivative cubic & polar rank (22 headline theorems)
#print axioms Char2Chowla.Part15b.frobLift_eq_hensel
#print axioms Char2Chowla.Part15b.derivative_frobLift
#print axioms Char2Chowla.Part15b.frobG_decomp
#print axioms Char2Chowla.Part15b.henselA2_decomp
#print axioms Char2Chowla.Part15b.henselA1_natDegree_lt
#print axioms Char2Chowla.Part15b.henselA2_natDegree_lt
#print axioms Char2Chowla.Part15b.henselA_monic
#print axioms Char2Chowla.Part15b.henselA_natDegree
#print axioms Char2Chowla.Part15b.henselA_map_zmod2
#print axioms Char2Chowla.Part15b.polyRes_A_mod8_trace_e2
#print axioms Char2Chowla.Part15b.blockLT_trace_and_e2_elimination
#print axioms Char2Chowla.Part15b.finite_place_polyRes_mod8_quadratic
#print axioms Char2Chowla.Part15b.finite_place_polar_rank_lower_bound
#print axioms Char2Chowla.Part15b.polarBilin_nontrivial_example
#print axioms Char2Chowla.Part15b.finite_place_trace_cubic_polar
#print axioms Char2Chowla.Part15b.cosetF0_monic
#print axioms Char2Chowla.Part15b.cosetF0h_monic
#print axioms Char2Chowla.Part15b.cosetF0_map_zmod2
#print axioms Char2Chowla.Part15b.cosetF0h_map_zmod2
#print axioms Char2Chowla.Part15b.cosetF0_isCoprime
#print axioms Char2Chowla.Part15b.cosetF0h_isCoprime
#print axioms Char2Chowla.Part15b.finite_place_polyRes_mod8_quadratic_coset_of_bridge

-- Part 15d: Unconditional hcos-free coset Chowla & Dickson sqrt-kernel rewrite (7 headline theorems)
#print axioms Char2Chowla.Part15d.exists_zmod2_sq_inv
#print axioms Char2Chowla.Part15d.polarBilin_alt
#print axioms Char2Chowla.Part15d.polarBilin_rank_eq_two_mul_halfRank
#print axioms Char2Chowla.Part15d.hcos_discharged_of_euler_bridge
#print axioms Char2Chowla.Part15d.theorem_1_3_i_zmod2_no_hcos_of_euler_bridge
#print axioms Char2Chowla.Part15d.two_pow_sub_halfRank_eq_sqrt
#print axioms Char2Chowla.Part15d.theorem_1_3_i_zmod2_sqrt_kernel_bound_of_euler_bridge

-- Part 15c & Unconditional Theorem 1.3(i) Glue (5 headline theorems -> 413 total)
#print axioms Char2Chowla.Part15c.finite_place_euler_factor_bridge
#print axioms Char2Chowla.Part15c.finite_place_polyRes_mod8_quadratic_coset
#print axioms Char2Chowla.Part15d.euler_factor_bridge_unconditional
#print axioms Char2Chowla.Part15d.theorem_1_3_i_zmod2_unconditional
#print axioms Char2Chowla.Part15d.theorem_1_3_i_zmod2_sqrt_kernel_bound_unconditional

-- Part 17b: Double-Frobenius local phase, pure-cube law & unconditional local L1 <= 2/3 (32 headline theorems -> 445 total)
#print axioms Char2Chowla.Part17b.resInf_mul_right
#print axioms Char2Chowla.Part17b.resInf_crt_split_two
#print axioms Char2Chowla.Part17b.resInf_modByMonic_eq
#print axioms Char2Chowla.Part17b.resInf_eq_zero_of_dvd
#print axioms Char2Chowla.Part17b.resInf_crt_split_finset
#print axioms Char2Chowla.Part17b.crt_idempotent_sum_eq_one_mod
#print axioms Char2Chowla.Part17b.resInf_eq_of_dvd_sub
#print axioms Char2Chowla.Part17b.double_frob_local_phase_congruence
#print axioms Char2Chowla.Part17b.trE_mk
#print axioms Char2Chowla.Part17b.trE_sq
#print axioms Char2Chowla.Part17b.trE_ne_zero
#print axioms Char2Chowla.Part17b.charP_adjoinRoot_zmod2
#print axioms Char2Chowla.Part17b.card_adjoinRoot_zmod2
#print axioms Char2Chowla.Part17b.sigmaRoot_pow_four
#print axioms Char2Chowla.Part17b.etaLocal_sq
#print axioms Char2Chowla.Part17b.etaLocal_ne_zero
#print axioms Char2Chowla.Part17b.dLocal_ne_zero
#print axioms Char2Chowla.Part17b.double_frob_simple_prime_pure_cube_trace
#print axioms Char2Chowla.Part17b.walsh2D_parseval
#print axioms Char2Chowla.Part17b.sum_localChi_sq
#print axioms Char2Chowla.Part17b.local_walsh_half_space_annihilation
#print axioms Char2Chowla.Part17b.local_walsh_abs_le_four_card
#print axioms Char2Chowla.Part17b.local_walsh_parseval
#print axioms Char2Chowla.Part17b.local_l1_two_thirds
#print axioms Char2Chowla.Part17b.double_frob_simple_prime_pure_cube
#print axioms Char2Chowla.Part17b.double_frob_simple_prime_half_space_annihilation
#print axioms Char2Chowla.Part17b.double_frob_simple_prime_local_linf
#print axioms Char2Chowla.Part17b.double_frob_simple_prime_local_parseval
#print axioms Char2Chowla.Part17b.double_frob_simple_prime_local_l1_two_thirds
#print axioms Char2Chowla.Part17b.euler_factor_prod_eq_one_iff
#print axioms Char2Chowla.Part17b.euler_factor_prod_eq
#print axioms Char2Chowla.Part17b.phase_sign_of_euler_factors

-- Part 17a: Polynomial stratification, irreducible count I2, Rankin tail & Regions I-II + Lemma 5.2 (68 headline theorems -> 513 total)
#print axioms Char2Chowla.Part17a.monic_of_ne_zero
#print axioms Char2Chowla.Part17a.normalize_zmod2
#print axioms Char2Chowla.Part17a.subsingleton_units_zmod2_poly
#print axioms Char2Chowla.Part17a.associated_eq_of_zmod2
#print axioms Char2Chowla.Part17a.prod_normalizedFactors_zmod2
#print axioms Char2Chowla.Part17a.pow_dvd_iff_mult_le
#print axioms Char2Chowla.Part17a.dvd_iff_mult_pos
#print axioms Char2Chowla.Part17a.mem_normalizedFactors_zmod2
#print axioms Char2Chowla.Part17a.prime_dvd_prime_eq
#print axioms Char2Chowla.Part17a.irreducible_iff_prime_zmod2
#print axioms Char2Chowla.Part17a.prime_dvd_finset_prod
#print axioms Char2Chowla.Part17a.prime_of_mem_irredSupp
#print axioms Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
#print axioms Char2Chowla.Part17a.eq_prod_irredSupp
#print axioms Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart
#print axioms Char2Chowla.Part17a.sqfreePart_eq_prod_filter
#print axioms Char2Chowla.Part17a.sqfullPart_eq_prod_filter
#print axioms Char2Chowla.Part17a.sqfreePart_ne_zero
#print axioms Char2Chowla.Part17a.sqfullPart_ne_zero
#print axioms Char2Chowla.Part17a.sqfreePart_squarefree
#print axioms Char2Chowla.Part17a.mult_eq_one_of_prime_dvd_sqfreePart
#print axioms Char2Chowla.Part17a.mult_ne_one_of_prime_dvd_sqfullPart
#print axioms Char2Chowla.Part17a.sqfullPart_isSquarefull
#print axioms Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart
#print axioms Char2Chowla.Part17a.prime_dvd_sqfreePart_iff
#print axioms Char2Chowla.Part17a.mult_mul
#print axioms Char2Chowla.Part17a.sqfree_sqfull_unique
#print axioms Char2Chowla.Part17a.mem_monicIrredFinset
#print axioms Char2Chowla.Part17a.derivative_X_pow_two_pow_sub_X
#print axioms Char2Chowla.Part17a.squarefree_X_pow_two_pow_sub_X
#print axioms Char2Chowla.Part17a.irreducible_dvd_X_pow_sub_X_iff
#print axioms Char2Chowla.Part17a.sum_divisors_mul_I2_eq_pow
#print axioms Char2Chowla.Part17a.I2_upper_bound
#print axioms Char2Chowla.Part17a.I2_lower_bound
#print axioms Char2Chowla.Part17a.mem_smoothPrimes
#print axioms Char2Chowla.Part17a.prime_of_mem_smoothPrimes
#print axioms Char2Chowla.Part17a.monic_of_mem_smoothPrimes
#print axioms Char2Chowla.Part17a.monic_prod_of_primes
#print axioms Char2Chowla.Part17a.smoothAllPart_dvd
#print axioms Char2Chowla.Part17a.pow_card_eq_sum_powerset
#print axioms Char2Chowla.Part17a.prod_primes_dvd_iff
#print axioms Char2Chowla.Part17a.omegaSmoothGood_pow_eq_sum
#print axioms Char2Chowla.Part17a.card_monicDeg_dvd
#print axioms Char2Chowla.Part17a.sum_ite_dvd_monicDeg
#print axioms Char2Chowla.Part17a.smoothSupp_subset_smoothPrimes
#print axioms Char2Chowla.Part17a.natDegree_smoothAllPart
#print axioms Char2Chowla.Part17a.smoothSupp_mem_tail
#print axioms Char2Chowla.Part17a.card_dvd_prod_le_rankinTerm
#print axioms Char2Chowla.Part17a.smoothTailCard_le_sum_card
#print axioms Char2Chowla.Part17a.rankin_smooth_squarefree_tail_zmod2
#print axioms Char2Chowla.Part17a.abs_muZMod2_le_one
#print axioms Char2Chowla.Part17a.abs_boxTerm_le_one
#print axioms Char2Chowla.Part17a.card_filter_degreeLT_le
#print axioms Char2Chowla.Part17a.region_I_real_bound
#print axioms Char2Chowla.Part17a.card_monicFinset
#print axioms Char2Chowla.Part17a.mem_monicFinset
#print axioms Char2Chowla.Part17a.squarefree_prod_of_primes
#print axioms Char2Chowla.Part17a.sqfull_decomp
#print axioms Char2Chowla.Part17a.sqfullA_monic
#print axioms Char2Chowla.Part17a.sqfullB_monic
#print axioms Char2Chowla.Part17a.geom_range_sum_le
#print axioms Char2Chowla.Part17a.sqfull_monic_card_bound
#print axioms Char2Chowla.Part17a.card_sqfullPolyFinset
#print axioms Char2Chowla.Part17a.mem_sqfullPolyFinset
#print axioms Char2Chowla.Part17a.card_nonzeroPolyFinset
#print axioms Char2Chowla.Part17a.mem_nonzeroPolyFinset
#print axioms Char2Chowla.Part17a.region_II_real_bound
#print axioms Char2Chowla.Part17a.smooth_factor_average_zmod2

-- Part 17d: Affine Frobenius box, orthogonal complement, unconditional Region III & resInf 2D Fourier engine (29 headline theorems -> 542 total)
#print axioms Char2Chowla.Part17d.coeff_sum_poly
#print axioms Char2Chowla.Part17d.coeff_split0_eq
#print axioms Char2Chowla.Part17d.coeff_split1_eq
#print axioms Char2Chowla.Part17d.two_eq_zero_poly
#print axioms Char2Chowla.Part17d.add_self_eq_zero_poly
#print axioms Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT
#print axioms Char2Chowla.Part17d.aShift_sq_add_bShift_sq
#print axioms Char2Chowla.Part17d.frobBox_eq
#print axioms Char2Chowla.Part17d.frobA_mem
#print axioms Char2Chowla.Part17d.frobB_mem
#print axioms Char2Chowla.Part17d.frobBox_monic_deg
#print axioms Char2Chowla.Part17d.sum_monicDeg_eq_sum_frobBox
#print axioms Char2Chowla.Part17d.boxTerm_eq_boxTermAB
#print axioms Char2Chowla.Part17d.sum_boxTerm_eq_sum_frobBox
#print axioms Char2Chowla.Part17d.orth_complement_degreeLT
#print axioms Char2Chowla.Part17d.sum_Icc_rpow_neg_two
#print axioms Char2Chowla.Part17d.sum_Icc_rpow_neg_two_le_one
#print axioms Char2Chowla.Part17d.region_III_real_bound
#print axioms Char2Chowla.Part17d.resChar_add
#print axioms Char2Chowla.Part17d.resChar_mul_self
#print axioms Char2Chowla.Part17d.resChar_eq_one_of_dvd
#print axioms Char2Chowla.Part17d.resChar_eq_neg_one_of_ne_zero
#print axioms Char2Chowla.Part17d.add_eq_zero_iff_eq_poly
#print axioms Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT
#print axioms Char2Chowla.Part17d.exists_resInf_ne_zero
#print axioms Char2Chowla.Part17d.sum_resChar_mul_eq
#print axioms Char2Chowla.Part17d.sum_sum_mul_mul
#print axioms Char2Chowla.Part17d.sum_resChar_add_eq
#print axioms Char2Chowla.Part17d.resChar_fourier_inversion

-- Part 17c: Involution shear Walsh bounds, char-2 integration by parts & global phiDF CRT split (68 headline theorems -> 610 total)
#print axioms Char2Chowla.Part17c.mk_modByMonic
#print axioms Char2Chowla.Part17c.mk_modByMonic_add
#print axioms Char2Chowla.Part17c.chiPaux_modByMonic
#print axioms Char2Chowla.Part17c.abs_chiPaux_le_one
#print axioms Char2Chowla.Part17c.chiP_modByMonic
#print axioms Char2Chowla.Part17c.abs_chiP_le_one
#print axioms Char2Chowla.Part17c.sum_degreeLT_adjoinRoot
#print axioms Char2Chowla.Part17c.chiPaux_eq_chiPfield
#print axioms Char2Chowla.Part17c.shearS_fst_add
#print axioms Char2Chowla.Part17c.shearS_involutive
#print axioms Char2Chowla.Part17c.shearT_involutive
#print axioms Char2Chowla.Part17c.resInf_mul_deriv_sq_eq_resInf_deriv
#print axioms Char2Chowla.Part17c.derivative_derivative_zmod2
#print axioms Char2Chowla.Part17c.resInf_eq_trE
#print axioms Char2Chowla.Part17c.resInf_sq_eq_trE
#print axioms Char2Chowla.Part17c.squarefree_frob_iff_isCoprime
#print axioms Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime
#print axioms Char2Chowla.Part17c.chiLocal_shearS
#print axioms Char2Chowla.Part17c.chiPfield_eq_shear
#print axioms Char2Chowla.Part17c.sum_double_eq_sum_prod
#print axioms Char2Chowla.Part17c.sum_double_equiv
#print axioms Char2Chowla.Part17c.shearS_adjoint
#print axioms Char2Chowla.Part17c.walshChiPfield_eq
#print axioms Char2Chowla.Part17c.walshChiPfield_abs_le
#print axioms Char2Chowla.Part17c.walshChiPfield_l1_two_thirds
#print axioms Char2Chowla.Part17c.chiP_eq_chiPfield
#print axioms Char2Chowla.Part17c.walshChiP_eq_walshChiPfield
#print axioms Char2Chowla.Part17c.walsh_chiP_abs_le
#print axioms Char2Chowla.Part17c.walsh_chiP_l1_two_thirds
#print axioms Char2Chowla.Part17c.walsh_chiP_abs_le_explicit
#print axioms Char2Chowla.Part17c.phiDF_eq_numDF
#print axioms Char2Chowla.Part17c.bezoutCof_spec
#print axioms Char2Chowla.Part17c.bezoutCof_modByMonic
#print axioms Char2Chowla.Part17c.isCoprime_finset_prod
#print axioms Char2Chowla.Part17c.resInf_crt_split_bezout
#print axioms Char2Chowla.Part17c.prod_crtFactor1
#print axioms Char2Chowla.Part17c.prod_crtFactor2
#print axioms Char2Chowla.Part17c.crtFactor1_monic
#print axioms Char2Chowla.Part17c.crtFactor2_monic
#print axioms Char2Chowla.Part17c.crtFactor1_natDegree_pos
#print axioms Char2Chowla.Part17c.crtFactor2_natDegree_pos
#print axioms Char2Chowla.Part17c.prime_isCoprime_of_ne
#print axioms Char2Chowla.Part17c.crtFactor1_isCoprime
#print axioms Char2Chowla.Part17c.crtFactor2_isCoprime
#print axioms Char2Chowla.Part17c.crtCof1_modByMonic
#print axioms Char2Chowla.Part17c.crtCof2_modByMonic
#print axioms Char2Chowla.Part17c.irredSupp_nonempty
#print axioms Char2Chowla.Part17c.resInf_crt_factor1
#print axioms Char2Chowla.Part17c.resInf_crt_factor2
#print axioms Char2Chowla.Part17c.irredSupp_sqfreePart
#print axioms Char2Chowla.Part17c.mem_irredSupp_sqfreePart
#print axioms Char2Chowla.Part17c.mult_eq_one_of_mem_irredSupp_sqfreePart
#print axioms Char2Chowla.Part17c.crtFactor1_sqfree
#print axioms Char2Chowla.Part17c.crtFactor2_sqfree
#print axioms Char2Chowla.Part17c.phiDF_crt_split
#print axioms Char2Chowla.Part17c.dvd_sub_mul
#print axioms Char2Chowla.Part17c.dvd_sub_add
#print axioms Char2Chowla.Part17c.dvd_sub_self
#print axioms Char2Chowla.Part17c.dvd_sub_pow_two
#print axioms Char2Chowla.Part17c.dvd_sub_modByMonic_char2
#print axioms Char2Chowla.Part17c.pow_dvd_sqfullPart
#print axioms Char2Chowla.Part17c.crtFactor1_dvd_sqfullPart_sq
#print axioms Char2Chowla.Part17c.crtFactor2_dvd_sqfullPart
#print axioms Char2Chowla.Part17c.numDF1_dvd_sub
#print axioms Char2Chowla.Part17c.numDF2_dvd_sub
#print axioms Char2Chowla.Part17c.split1_sq_dvd_of_sq_dvd
#print axioms Char2Chowla.Part17c.phiH_congr
#print axioms Char2Chowla.Part17c.phiH_modByMonic

-- Part 17e: CRT 2D product Walsh factorization & L1 product identity (34 headline theorems -> 644 total)
#print axioms Char2Chowla.Part17e.modByMonic_mem_degreeLT'
#print axioms Char2Chowla.Part17e.dvd_sub_of_modByMonic_eq
#print axioms Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd
#print axioms Char2Chowla.Part17e.resChar_eq_of_dvd_sub
#print axioms Char2Chowla.Part17e.resChar_mod
#print axioms Char2Chowla.Part17e.resChar_mul_mod
#print axioms Char2Chowla.Part17e.resChar_one
#print axioms Char2Chowla.Part17e.resChar_crt_split
#print axioms Char2Chowla.Part17e.resChar_crt_split'
#print axioms Char2Chowla.Part17e.crtTwoMap_injective
#print axioms Char2Chowla.Part17e.crtTwoMap_card
#print axioms Char2Chowla.Part17e.sum_crt_two
#print axioms Char2Chowla.Part17e.sum_crt_two_double
#print axioms Char2Chowla.Part17e.sum_prod_factor
#print axioms Char2Chowla.Part17e.sum_degreeLT_zero
#print axioms Char2Chowla.Part17e.dvd_modByMonic_sub
#print axioms Char2Chowla.Part17e.resChar_mul_mod'
#print axioms Char2Chowla.Part17e.modByMonic_mul_eq_one
#print axioms Char2Chowla.Part17e.sum_degreeLT_zero_double
#print axioms Char2Chowla.Part17e.sum_crt_two_double_factor
#print axioms Char2Chowla.Part17e.dvd_sub_comm'
#print axioms Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub
#print axioms Char2Chowla.Part17e.modByMonic_mul_left
#print axioms Char2Chowla.Part17e.modByMonic_mul_right
#print axioms Char2Chowla.Part17e.mul_modByMonic_of_dvd
#print axioms Char2Chowla.Part17e.natDegree_lt_of_mem_degreeLT'
#print axioms Char2Chowla.Part17e.dvd_sub_one_of_modByMonic_eq_one
#print axioms Char2Chowla.Part17e.sum_prod_type_mul
#print axioms Char2Chowla.Part17e.sum_mul_modByMonic_eq
#print axioms Char2Chowla.Part17e.sum_crt_two_factor
#print axioms Char2Chowla.Part17e.sum_prod_crt
#print axioms Char2Chowla.Part17e.localWalsh_congr
#print axioms Char2Chowla.Part17e.crt_product_walsh_factorization
#print axioms Char2Chowla.Part17e.crt_walsh_l1_sum

-- Part 17f: Global Double-Frobenius phase closure & unconditional DoubleFrobCRTFactorizationProp (28 headline theorems -> 672 total)
#print axioms Char2Chowla.Part17f.two_eq_zero_poly
#print axioms Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul
#print axioms Char2Chowla.Part17f.resInf_mul_of_dvd
#print axioms Char2Chowla.Part17f.two_mul_eq_zero
#print axioms Char2Chowla.Part17f.sq_add_three
#print axioms Char2Chowla.Part17f.sq_dvd_mul_W_sub_one
#print axioms Char2Chowla.Part17f.finTrace_eq_phiDF
#print axioms Char2Chowla.Part17f.derivative_numDF1
#print axioms Char2Chowla.Part17f.phiP_eq_localPhiSimple
#print axioms Char2Chowla.Part17f.exists_zmod2_sq_inv
#print axioms Char2Chowla.Part17f.phiDF_congr
#print axioms Char2Chowla.Part17f.muZMod2_prod_eq_phiDF
#print axioms Char2Chowla.Part17f.split_add
#print axioms Char2Chowla.Part17f.isCoprime_of_dvd_sub
#print axioms Char2Chowla.Part17f.exists_sq_inv_of_isCoprime
#print axioms Char2Chowla.Part17f.invHsq_spec
#print axioms Char2Chowla.Part17f.prod_signZ2
#print axioms Char2Chowla.Part17f.mk_split_sq
#print axioms Char2Chowla.Part17f.mk_split_eq_zero
#print axioms Char2Chowla.Part17f.mk_split_ne_zero
#print axioms Char2Chowla.Part17f.mk_split_add_eta_eq
#print axioms Char2Chowla.Part17f.mk_split_add_eta_eq_zero
#print axioms Char2Chowla.Part17f.mk_split_add_eta_ne_zero
#print axioms Char2Chowla.Part17f.chiP_eq_zero_of_dvd
#print axioms Char2Chowla.Part17f.chiP_eq_zero_of_dvd_add
#print axioms Char2Chowla.Part17f.chiP_eq_signZ2
#print axioms Char2Chowla.Part17f.exists_mem_irredSupp_sqfreePart_dvd
#print axioms Char2Chowla.Part17f.exists_double_frob_crt_factorization

-- Part 17g: Region IV Fiber Plancherel, Region III Cutoff R, and Region IV Real Bound (28 headline theorems -> 700 total)
#print axioms Char2Chowla.Part17g.mem_degreeLT_of_natDegree_lt
#print axioms Char2Chowla.Part17g.mem_degreeLT_mono
#print axioms Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT
#print axioms Char2Chowla.Part17g.modByMonic_eq_self_of_mem_degreeLT
#print axioms Char2Chowla.Part17g.divByMonic_mem_degreeLT
#print axioms Char2Chowla.Part17g.add_mul_mem_degreeLT
#print axioms Char2Chowla.Part17g.sum_prod_unit_modByMonic
#print axioms Char2Chowla.Part17g.sum_prod_unit_modByMonic_two
#print axioms Char2Chowla.Part17g.sum_swap3
#print axioms Char2Chowla.Part17g.sum_sum_mul_const
#print axioms Char2Chowla.Part17g.sum_mul_const_mul
#print axioms Char2Chowla.Part17g.sum_filter_mem_degreeLT
#print axioms Char2Chowla.Part17g.sum_resChar_subgroup
#print axioms Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier
#print axioms Char2Chowla.Part17g.derivative_ne_zero_of_irreducible
#print axioms Char2Chowla.Part17g.exists_inv_derivative
#print axioms Char2Chowla.Part17g.resInf_derivative_mul
#print axioms Char2Chowla.Part17g.localWalsh_eq_walshAdjoin
#print axioms Char2Chowla.Part17g.abs_localWalsh_le_four
#print axioms Char2Chowla.Part17g.sum_abs_localWalsh_le
#print axioms Char2Chowla.Part17g.abs_localWalsh_le_card_sq
#print axioms Char2Chowla.Part17g.prod_split_three
#print axioms Char2Chowla.Part17g.abs_resChar_eq_one
#print axioms Char2Chowla.Part17g.abs_sum_walsh2_phase_le
#print axioms Char2Chowla.Part17g.region_IV_fiber_plancherel_bound
#print axioms Char2Chowla.Part17g.region_III_real_bound_cutoff_R
#print axioms Char2Chowla.Part17g.region_IV_stratum_bound
#print axioms Char2Chowla.Part17g.region_IV_real_bound

-- Part 17h: Unconditional End-to-End Full-Space Theorem 1.1 (n = 2m) Closure (17 headline theorems -> 717 total)
#print axioms Char2Chowla.Part17h.half_lt_log_two
#print axioms Char2Chowla.Part17h.one_lt_log_four
#print axioms Char2Chowla.Part17h.sub_half_eq
#print axioms Char2Chowla.Part17h.mem_regionIVStratum
#print axioms Char2Chowla.Part17h.four_region_full_space_even_decomposition
#print axioms Char2Chowla.Part17h.paramEps0_pos
#print axioms Char2Chowla.Part17h.paramEps0_le_one
#print axioms Char2Chowla.Part17h.paramEps0_mul_log4_le
#print axioms Char2Chowla.Part17h.paramEps0_mul_log4_le_eps
#print axioms Char2Chowla.Part17h.le_paramThreshold_65536
#print axioms Char2Chowla.Part17h.le_paramThreshold_deg
#print axioms Char2Chowla.Part17h.le_paramThreshold_exp
#print axioms Char2Chowla.Part17h.le_paramThreshold_exp2
#print axioms Char2Chowla.Part17h.le_paramThreshold_exp3
#print axioms Char2Chowla.Part17h.inv_two_pow_mul
#print axioms Char2Chowla.Part17h.theorem_1_1_full_space_even_zmod2_unconditional
#print axioms Char2Chowla.Part17h.theorem_1_1_full_space_even_deg_zmod2_unconditional

-- Part 18a: Full-Modulus Parseval Unconditional Even-Degree Theorem 1.1 (-1/3+eps) (13 headline theorems -> 730 total)
#print axioms Char2Chowla.Part18a.sum_resChar_full
#print axioms Char2Chowla.Part18a.sum_walsh2_sq
#print axioms Char2Chowla.Part18a.sum_abs_localWalsh_le_cube
#print axioms Char2Chowla.Part18a.region_IV_fiber_plancherel_bound_fullModulus
#print axioms Char2Chowla.Part18a.region_IV_stratum_bound_fullModulus
#print axioms Char2Chowla.Part18a.region_IV_real_bound_fullModulus
#print axioms Char2Chowla.Part18a.region_III_tail_bound_36
#print axioms Char2Chowla.Part18a.region_III_real_bound_cutoff_R_full
#print axioms Char2Chowla.Part18a.four_region_full_space_even_decomposition_full
#print axioms Char2Chowla.Part18a.weight_sum_fullModulus
#print axioms Char2Chowla.Part18a.theorem_1_1_full_space_even_zmod2_oneThird
#print axioms Char2Chowla.Part18a.theorem_1_1_full_space_even_deg_zmod2_oneThird
#print axioms Char2Chowla.Part18a.theorem_1_1_full_space_even_zmod2_oneThird_two_m

-- Part 18b1: 54-scaled Moment Reduction & S_20/S_21 Classification (17 headline theorems -> 747 total)
#print axioms Char2Chowla.Part18b1.sum_card_TripSet_eq_USet
#print axioms Char2Chowla.Part18b1.USet_card_eq
#print axioms Char2Chowla.Part18b1.sum_phi54_eq_moments
#print axioms Char2Chowla.Part18b1.sum_phi54_eq_moments_of_013
#print axioms Char2Chowla.Part18b1.sum_phi54_eq_moments_lines
#print axioms Char2Chowla.Part18b1.sum_phi_le_five_ninths_lines
#print axioms Char2Chowla.Part18b1.cubic_third_root
#print axioms Char2Chowla.Part18b1.Nbc_values
#print axioms Char2Chowla.Part18b1.Nbc_zero_zero
#print axioms Char2Chowla.Part18b1.Nbc_zero_of_ne_zero
#print axioms Char2Chowla.Part18b1.sum_Nbc
#print axioms Char2Chowla.Part18b1.pair_root_eq
#print axioms Char2Chowla.Part18b1.pair_b_eq
#print axioms Char2Chowla.Part18b1.trip_key
#print axioms Char2Chowla.Part18b1.trip_u_ne
#print axioms Char2Chowla.Part18b1.sum_fall2Z_Nbc
#print axioms Char2Chowla.Part18b1.sum_fall2Z_mul_Nbc

-- Part 18b2: Parity-Free Walsh Bridge & Complete Odd-Degree 5/9 Local L^1 Bound (16 headline theorems -> 763 total)
#print axioms Char2Chowla.Part18b2.artin_schreier_surj_ker_tr
#print axioms Char2Chowla.Part18b2.walsh_abs_eq_q_mul_root_defect
#print axioms Char2Chowla.Part18b2.walsh_abs_eq_zero_off_half_space
#print axioms Char2Chowla.Part18b2.sum_abs_walsh_eq_q_mul_sum_phi
#print axioms Char2Chowla.Part18b2.trE_one_eq_one_of_odd_deg
#print axioms Char2Chowla.Part18b2.no_quad_root_of_tr_one
#print axioms Char2Chowla.Part18b2.pow_three_injective_of_no_quad_root
#print axioms Char2Chowla.Part18b2.sum_fall2Z_mul_fall2Z_ge
#print axioms Char2Chowla.Part18b2.lineDefect_le
#print axioms Char2Chowla.Part18b2.sum_phi_le_five_ninths_of_no_quad_root
#print axioms Char2Chowla.Part18b2.sum_abs_walsh_nine_le_five_cube
#print axioms Char2Chowla.Part18b2.local_l1_five_ninths_of_no_quad_root
#print axioms Char2Chowla.Part18b2.double_frob_simple_prime_local_l1_five_ninths_odd_deg
#print axioms Char2Chowla.Part18b2.double_frob_simple_prime_local_l1_five_ninths_odd_deg_unnorm
#print axioms Char2Chowla.Part18b2.walsh_chiP_l1_five_ninths_odd_deg
#print axioms Char2Chowla.Part18b2.sum_abs_localWalsh_five_ninths_odd_deg

-- Part 18b3: Real-Integer Even-Degree (O4) M_kappa & Parity-Free 5/9 Local L^1 Bound (13 headline theorems -> 776 total)
#print axioms Char2Chowla.Part18b3.sum_theta0_sq
#print axioms Char2Chowla.Part18b3.Gval_sq_eq_card
#print axioms Char2Chowla.Part18b3.six_lineDefect_even
#print axioms Char2Chowla.Part18b3.nine_cycCount_eq
#print axioms Char2Chowla.Part18b3.twelve_Mcount_closed_form
#print axioms Char2Chowla.Part18b3.sum_fall2Z_mul_fall2Z_even
#print axioms Char2Chowla.Part18b3.nine_sum_phi_even_exact
#print axioms Char2Chowla.Part18b3.sum_phi_le_five_ninths_sub_q_of_tr_zero
#print axioms Char2Chowla.Part18b3.double_frob_simple_prime_local_l1_five_ninths_even_deg
#print axioms Char2Chowla.Part18b3.double_frob_simple_prime_local_l1_five_ninths
#print axioms Char2Chowla.Part18b3.double_frob_simple_prime_local_l1_five_ninths_unnorm
#print axioms Char2Chowla.Part18b3.walsh_chiP_l1_five_ninths
#print axioms Char2Chowla.Part18b3.sum_abs_localWalsh_five_ninths

-- Part 18c: Unconditional Full-Space Even-Degree Theorem 1.1 (-4/9+eps) (8 headline theorems -> 784 total)
#print axioms Char2Chowla.Part18c.box_factorization_canonical
#print axioms Char2Chowla.Part18c.localWalsh_bounds_fiveNinths
#print axioms Char2Chowla.Part18c.region_IV_fiber_plancherel_bound_fiveNinths
#print axioms Char2Chowla.Part18c.region_IV_stratum_bound_fiveNinths
#print axioms Char2Chowla.Part18c.region_IV_real_bound_fiveNinths
#print axioms Char2Chowla.Part18c.theorem_1_1_full_space_even_zmod2_fourNinths
#print axioms Char2Chowla.Part18c.theorem_1_1_full_space_even_deg_zmod2_fourNinths
#print axioms Char2Chowla.Part18c.theorem_1_1_full_space_even_zmod2_fourNinths_two_m

-- Part 19a: W(8) Local Walsh Bound for Shifted Double-Frobenius Product (28 headline theorems -> 812 total)
#print axioms Char2Chowla.Part19a.rt2_sq
#print axioms Char2Chowla.Part19a.rt4_pow_four
#print axioms Char2Chowla.Part19a.rt8_pow_eight
#print axioms Char2Chowla.Part19a.rt2_mul
#print axioms Char2Chowla.Part19a.rt2_add
#print axioms Char2Chowla.Part19a.rt2_ne_zero
#print axioms Char2Chowla.Part19a.rt8_ne_zero
#print axioms Char2Chowla.Part19a.tr_rt2
#print axioms Char2Chowla.Part19a.tr_rt4
#print axioms Char2Chowla.Part19a.tr_mul_sq
#print axioms Char2Chowla.Part19a.tr_mul_pow_four
#print axioms Char2Chowla.Part19a.card_filter_eval_eq_zero_le
#print axioms Char2Chowla.Part19a.card_le_mul_of_fiber_bound
#print axioms Char2Chowla.Part19a.chiXY_shift_hbar
#print axioms Char2Chowla.Part19a.gXY_shift_hbar
#print axioms Char2Chowla.Part19a.abs_walshShift_eq_abs_walshXY
#print axioms Char2Chowla.Part19a.walshXY_abs_le_four_card_zero
#print axioms Char2Chowla.Part19a.walshShift_abs_le_four_card
#print axioms Char2Chowla.Part19a.linPoly_eq_prod
#print axioms Char2Chowla.Part19a.linPoly_ne_zero_iff
#print axioms Char2Chowla.Part19a.four_term_sheared_cube
#print axioms Char2Chowla.Part19a.tr_mul_linPoly
#print axioms Char2Chowla.Part19a.card_linAdj_cubic_le_twelve
#print axioms Char2Chowla.Part19a.walshShift_abs_le_eight_card_generic
#print axioms Char2Chowla.Part19a.walshShift_abs_le_eight_card
#print axioms Char2Chowla.Part19a.chiPShift_modByMonic
#print axioms Char2Chowla.Part19a.abs_chiPShift_le_one
#print axioms Char2Chowla.Part19a.abs_localWalsh_chiPShift_le_eight

-- Part 19b1: Fibre van der Corput (Proposition 3) & Divisor Moment at z = 5 (10 headline theorems -> 822 total)
#print axioms Char2Chowla.Part19b1.fibreSum_cast_eq
#print axioms Char2Chowla.Part19b1.abs_fibreSum_le_pow
#print axioms Char2Chowla.Part19b1.abs_corrSum_le_pow
#print axioms Char2Chowla.Part19b1.split_Fa_Fb_props
#print axioms Char2Chowla.Part19b1.fibre_vdc_cauchy_schwarz
#print axioms Char2Chowla.Part19b1.abs_corrSum_le_w8
#print axioms Char2Chowla.Part19b1.card_badShift_fiber_le
#print axioms Char2Chowla.Part19b1.proposition_3_fibre_vdc_sq
#print axioms Char2Chowla.Part19b1.proposition_3_fibre_vdc
#print axioms Char2Chowla.Part19b1.sum_five_pow_omega_monicDeg

-- Part 19b: Section 5 Assembly & Unconditional Exponent 1 Theorem A (NO eps) (4 headline theorems -> 826 total)
#print axioms Char2Chowla.Part19b.proposition_3_fibre_vdc
#print axioms Char2Chowla.Part19b.good_fibre_trichotomy
#print axioms Char2Chowla.Part19b.theorem_A_full_space_even_zmod2_expOne
#print axioms Char2Chowla.Part19b.theorem_A_full_space_even_deg_zmod2_expOne

-- Part 20a1: Odd-Degree Frobenius Parametrization & Double-Frobenius CRT Localization (7 headline theorems -> 833 total)
#print axioms Char2Chowla.Part20a1.fullSpaceCorr_odd_frobenius
#print axioms Char2Chowla.Part20a1.abs_oddFibreSum_le_pow
#print axioms Char2Chowla.Part20a1.odd_henselB_eq
#print axioms Char2Chowla.Part20a1.odd_signedDisc_prod_eq_finite_place_mod8
#print axioms Char2Chowla.Part20a1.odd_finite_place_euler_factor_bridge
#print axioms Char2Chowla.Part20a1.odd_muZMod2_prod_eq_phiDF
#print axioms Char2Chowla.Part20a1.odd_box_factorization_canonical

-- Part 20a2: Odd-Degree Fibre van der Corput Inequality (6 headline theorems -> 839 total)
#print axioms Char2Chowla.Part20a2.abs_oddCorrSum_le_pow
#print axioms Char2Chowla.Part20a2.odd_fibre_vdc_cauchy_schwarz
#print axioms Char2Chowla.Part20a2.abs_oddCorrSum_le_w8
#print axioms Char2Chowla.Part20a2.card_oddBadShift_fiber_le
#print axioms Char2Chowla.Part20a2.proposition_odd_fibre_vdc_sq
#print axioms Char2Chowla.Part20a2.proposition_odd_fibre_vdc

-- Part 20b: Case B Odd-Degree Exponent-1 Assembly & Combined All-Degree Square-Shift Theorem (8 headline theorems -> 847 total)
#print axioms Char2Chowla.Part20b.proposition_odd_fibre_vdc
#print axioms Char2Chowla.Part20b.odd_good_fibre_trichotomy
#print axioms Char2Chowla.Part20b.odd_region_II_bound
#print axioms Char2Chowla.Part20b.caseB_odd_fibre_l1_expOne
#print axioms Char2Chowla.Part20b.theorem_B_full_space_odd_zmod2_expOne
#print axioms Char2Chowla.Part20b.theorem_B_full_space_odd_deg_zmod2_expOne
#print axioms Char2Chowla.Part20b.theorem_all_degree_square_shift_zmod2_expOne
#print axioms Char2Chowla.Part20b.theorem_all_degree_square_shift_zmod2_expOne_all_pos

-- Part 21a1: T-Restricted Boxes, Fibre Sums & X-Twisted W(8) Completion (16 headline theorems -> 863 total)
#print axioms Char2Chowla.Part21a1.coeff_zero_aShift
#print axioms Char2Chowla.Part21a1.evenResBoxEquiv_split0_split1
#print axioms Char2Chowla.Part21a1.oddResBoxEquiv_split0_split1
#print axioms Char2Chowla.Part21a1.evenResFibreSum_eq_subtype
#print axioms Char2Chowla.Part21a1.oddResFibreSum_eq_subtype
#print axioms Char2Chowla.Part21a1.abs_evenResFibreSum_le_pow
#print axioms Char2Chowla.Part21a1.abs_oddResFibreSum_le_pow
#print axioms Char2Chowla.Part21a1.zmod2_ne_zero_iff_eq_one
#print axioms Char2Chowla.Part21a1.fibreSum_eq_add_evenRes
#print axioms Char2Chowla.Part21a1.oddFibreSum_eq_add_oddRes
#print axioms Char2Chowla.Part21a1.abs_resCorrSum_le_pow
#print axioms Char2Chowla.Part21a1.chiHcan_shift_eq
#print axioms Char2Chowla.Part21a1.chiP_shift_eq
#print axioms Char2Chowla.Part21a1.res_vdc_cauchy_schwarz_core
#print axioms Char2Chowla.Part21a1.walsh2_mul_X_eq
#print axioms Char2Chowla.Part21a1.abs_resCorrSum_le_w8

-- Part 21a2: T-Restricted Bad-Shift Counting & Fibre VdC Bounds prop:vdc-restricted (5 headline theorems -> 868 total)
#print axioms Char2Chowla.Part21a2.card_resBadShift_fiber_le
#print axioms Char2Chowla.Part21a2.proposition_even_restricted_vdc_sq
#print axioms Char2Chowla.Part21a2.proposition_even_restricted_vdc
#print axioms Char2Chowla.Part21a2.proposition_odd_restricted_vdc_sq
#print axioms Char2Chowla.Part21a2.proposition_odd_restricted_vdc

-- Part 21a3: Even-Degree Restricted Full-Fibre L1 Bound & Case A All-m Closure (9 headline theorems -> 877 total)
#print axioms Char2Chowla.Part21a3.choose_add_four_le
#print axioms Char2Chowla.Part21a3.sum_union_le_of_nonneg
#print axioms Char2Chowla.Part21a3.sum_biUnion_le_of_nonneg
#print axioms Char2Chowla.Part21a3.csf_pos
#print axioms Char2Chowla.Part21a3.sqfull_monic_filter_card_le
#print axioms Char2Chowla.Part21a3.param_inequalities_all
#print axioms Char2Chowla.Part21a3.even_fibre_l1_assembly_expOne
#print axioms Char2Chowla.Part21a3.caseA_even_fibre_l1_expOne_all_pos
#print axioms Char2Chowla.Part21a3.corollary_restricted_even_l1_expOne

-- Part 21a4: Odd-Degree Restricted Full-Fibre L1 Bound & Case B All-m Closure (2 headline theorems -> 879 total)
#print axioms Char2Chowla.Part21a4.corollary_restricted_odd_l1_expOne
#print axioms Char2Chowla.Part21a4.caseB_odd_fibre_l1_expOne_all_pos

-- Part 21b: Cases C & D (h = X h1^2), Affine Translates & Unified Theorem 1.1 (23 headline theorems -> 902 total)
#print axioms Char2Chowla.Part21b.fullSpaceCorr_eq_fullSpaceCorrShift
#print axioms Char2Chowla.Part21b.abs_fullSpaceCorrShift_le_one
#print axioms Char2Chowla.Part21b.X_dvd_iff_coeff_zero
#print axioms Char2Chowla.Part21b.muZMod2_X_mul
#print axioms Char2Chowla.Part21b.muZMod2_X_mul_prod
#print axioms Char2Chowla.Part21b.muZMod2_X_mul_prod_of_X_dvd_G0
#print axioms Char2Chowla.Part21b.caseC_integer_decomposition
#print axioms Char2Chowla.Part21b.theorem_C_full_space_odd_X_sq_expOne
#print axioms Char2Chowla.Part21b.caseD_integer_decomposition
#print axioms Char2Chowla.Part21b.theorem_D_full_space_even_X_sq_expOne
#print axioms Char2Chowla.Part21b.theorem_CD_all_degree_X_sq_expOne_all_pos
#print axioms Char2Chowla.Part21b.affineTranslate_apply
#print axioms Char2Chowla.Part21b.affineTranslate_self
#print axioms Char2Chowla.Part21b.affineTranslate_X
#print axioms Char2Chowla.Part21b.affineTranslate_X_add_C
#print axioms Char2Chowla.Part21b.affineTranslate_monic_and_deg
#print axioms Char2Chowla.Part21b.muZMod2_ringEquiv
#print axioms Char2Chowla.Part21b.muZMod2_affineTranslate
#print axioms Char2Chowla.Part21b.fullSpaceCorrShift_affineTranslate
#print axioms Char2Chowla.Part21b.theorem_affine_X_sq_expOne_all_pos
#print axioms Char2Chowla.Part21b.theorem_full_binary_chowla_casesAD_expOne_all_pos
#print axioms Char2Chowla.Part21b.theorem_full_binary_chowla_paper_form_expOne_all_pos
#print axioms Char2Chowla.Part21b.theorem_all_deg_le_one_shifts_expOne_all_pos

-- Part 22a1: Hypercube Subspaces, Good-Prime Lower Bound 2^d <= q_P & lem:hypercube-char (17 headline theorems -> 919 total)
#print axioms Char2Chowla.Part22a1.rt2Pow_pow_two_pow
#print axioms Char2Chowla.Part22a1.tr_mul_pow_two_pow
#print axioms Char2Chowla.Part22a1.card_subspaceFinset
#print axioms Char2Chowla.Part22a1.sum_signZ2_subspace
#print axioms Char2Chowla.Part22a1.chiHyper_W_invariant
#print axioms Char2Chowla.Part22a1.card_hypercubeFinset
#print axioms Char2Chowla.Part22a1.hypercubeBadPoly_ne_zero
#print axioms Char2Chowla.Part22a1.abs_fullSpaceHypercubeCorr_le_one
#print axioms Char2Chowla.Part22a1.fullSpaceHypercubeCorr_even_frobenius
#print axioms Char2Chowla.Part22a1.fullSpaceHypercubeCorr_odd_frobenius
#print axioms Char2Chowla.Part22a1.etaLinearMap_injOn
#print axioms Char2Chowla.Part22a1.finrank_localSubspace
#print axioms Char2Chowla.Part22a1.good_prime_card_ge_two_pow_d
#print axioms Char2Chowla.Part22a1.good_prime_deg_ge_d
#print axioms Char2Chowla.Part22a1.prod_chiP_eq_chiHyper
#print axioms Char2Chowla.Part22a1.even_hypercube_box_factorization
#print axioms Char2Chowla.Part22a1.odd_hypercube_box_factorization

-- Part 22a2: Coset Power Sums, Linearized Interpolant, Sheared Cube & Post-Shear Closed Form (14 headline theorems -> 933 total)
#print axioms Char2Chowla.Part22a2.exists_subspacePoly_linearized
#print axioms Char2Chowla.Part22a2.derivative_subspacePoly
#print axioms Char2Chowla.Part22a2.sum_inv_subspace_coset
#print axioms Char2Chowla.Part22a2.subspace_lagrange_sum
#print axioms Char2Chowla.Part22a2.lem_power_sums
#print axioms Char2Chowla.Part22a2.exists_linearized_interpolant
#print axioms Char2Chowla.Part22a2.unique_linearized_interpolant
#print axioms Char2Chowla.Part22a2.tr_mul_linEval
#print axioms Char2Chowla.Part22a2.tr_mul_linAdj_subspace_eq_zero
#print axioms Char2Chowla.Part22a2.lem_sheared_cube
#print axioms Char2Chowla.Part22a2.card_linAdj_cubic_le_three_pow
#print axioms Char2Chowla.Part22a2.lem_post_shear_closed_form
#print axioms Char2Chowla.Part22a2.lem_post_shear_integrality
#print axioms Char2Chowla.Part22a2.lem_post_shear_linf

-- Part 22a3: Shifted Local Hypercube Bound W_d (lem:Wd) & Polynomial-Ring Lift (5 headline theorems -> 938 total)
#print axioms Char2Chowla.Part22a3.lem_Wd_part_a
#print axioms Char2Chowla.Part22a3.lem_Wd_part_b
#print axioms Char2Chowla.Part22a3.lem_Wd_part_c_zero_freq
#print axioms Char2Chowla.Part22a3.lem_Wd_unified
#print axioms Char2Chowla.Part22a3.abs_localWalsh_chiPHyperShift_le

-- Part 22b1: Hypercube Fibre VdC (prop:vdc-hyper), lem:gamma-d & General Divisor Moment (10 headline theorems -> 948 total)
#print axioms Char2Chowla.Part22b1.hyperA_lt_hyperC
#print axioms Char2Chowla.Part22b1.lem_gamma_d
#print axioms Char2Chowla.Part22b1.sum_pow_omega_monicDeg
#print axioms Char2Chowla.Part22b1.abs_corrSumHyperBox_le_wd
#print axioms Char2Chowla.Part22b1.card_hyperBadShift_fiber_le
#print axioms Char2Chowla.Part22b1.hyper_powerset_sum_bounds
#print axioms Char2Chowla.Part22b1.prop_vdc_hyper_even_sq
#print axioms Char2Chowla.Part22b1.prop_vdc_hyper_even
#print axioms Char2Chowla.Part22b1.prop_vdc_hyper_odd_sq
#print axioms Char2Chowla.Part22b1.prop_vdc_hyper_odd

-- Part 22b2: General Good-Fibre Trichotomy & Even-Degree Hypercube L1 Assembly at Exponent 1 (3 headline theorems -> 951 total)
#print axioms Char2Chowla.Part22b2.good_fibre_trichotomy_general
#print axioms Char2Chowla.Part22b2.param_inequalities_d
#print axioms Char2Chowla.Part22b2.even_hypercube_l1_expOne

-- Part 22b3: Odd-Degree Hypercube L1 Assembly, Unified Theorem 1.2(i) (All d >= 1, All n >= 1) & d = 2 Parallelogram Corollary (6 headline theorems -> 957 total)
#print axioms Char2Chowla.Part22b3.odd_hypercube_l1_expOne
#print axioms Char2Chowla.Part22b3.theorem_1_2_even_expOne
#print axioms Char2Chowla.Part22b3.theorem_1_2_odd_expOne
#print axioms Char2Chowla.Part22b3.theorem_1_2_i_hypercube_expOne_all_pos
#print axioms Char2Chowla.Part22b3.theorem_1_2_i_hypercube_basis_expOne_all_pos
#print axioms Char2Chowla.Part22b3.corollary_1_2_i_parallelogram_4pt_expOne_all_pos

-- Part 23a1: Arbitrary Even-Order 2s Coset Collapse, M0/G0 Split & Dickson Slice Bound (16 headline theorems -> 973 total)
#print axioms Char2Chowla.Part23a1.sqfreePart_eq_M0_mul_G0
#print axioms Char2Chowla.Part23a1.isCoprime_M0_G0
#print axioms Char2Chowla.Part23a1.G0_dvd_shiftDelta
#print axioms Char2Chowla.Part23a1.G0_natDegree_le_shiftDelta
#print axioms Char2Chowla.Part23a1.not_dvd_shift_add_of_mem_irredSupp_M0
#print axioms Char2Chowla.Part23a1.sqfullPart_dvd_derivative_sq
#print axioms Char2Chowla.Part23a1.coset2s_signedDisc_prod_eq_finite_place_mod8
#print axioms Char2Chowla.Part23a1.coset_2s_quadratic_collapse
#print axioms Char2Chowla.Part23a1.polarBilin_2s_eq_sqfreePart
#print axioms Char2Chowla.Part23a1.polarBilin_2s_vanishes_of_sqfreePart_one
#print axioms Char2Chowla.Part23a1.polarBilin_2s_split_M0_G0
#print axioms Char2Chowla.Part23a1.polarBilin_2s_ker_card_le
#print axioms Char2Chowla.Part23a1.dickson_linear_twist_bound
#print axioms Char2Chowla.Part23a1.dickson_coeff_zero_slice_bound
#print axioms Char2Chowla.Part23a1.coset_2s_dickson_bound
#print axioms Char2Chowla.Part23a1.coset_2s_dickson_slice_bound

-- Part 23a2: Partial-Fraction Fibre Count & Concrete All-c Kernel-Moment Bound Lemma 3.1 (8 headline theorems -> 981 total)
#print axioms Char2Chowla.Part23a2.partial_fraction_zero_root_card_le_char2
#print axioms Char2Chowla.Part23a2.derivative_not_dvd_of_squarefree
#print axioms Char2Chowla.Part23a2.polarBilinMod_eq_pfModM0
#print axioms Char2Chowla.Part23a2.partial_fraction_mod_M0_fibre_card_le
#print axioms Char2Chowla.Part23a2.resInf_deriv_mul_sq
#print axioms Char2Chowla.Part23a2.exists_sq_mod_squarefree
#print axioms Char2Chowla.Part23a2.polarBilinMod_ker_exists_Z
#print axioms Char2Chowla.Part23a2.polarBilinMod_all_c_kernel_moment_bound

-- Part 23a3: Real-Exponent Divisor-Moment Bound Lemma 3.2 for Real A >= 1 (5 headline theorems -> 986 total)
#print axioms Char2Chowla.Part23a3.binomPoly_mul_coeff_eq
#print axioms Char2Chowla.Part23a3.prod_one_sub_irred_coeff_eq
#print axioms Char2Chowla.Part23a3.sum_rpow_omega_monicDeg_le_risingBinom
#print axioms Char2Chowla.Part23a3.risingBinom_le_exp_mul_rpow
#print axioms Char2Chowla.Part23a3.sum_rpow_omega_monicDeg

-- Part 23b1: Good-Fibre Cauchy-Schwarz Bound & Master Q(0)-Weighted Two-Term Bound (5 headline theorems -> 991 total)
#print axioms Char2Chowla.Part23b1.isEvenCosetInvariant_univ
#print axioms Char2Chowla.Part23b1.isEvenCosetInvariant_admissible
#print axioms Char2Chowla.Part23b1.good_fibre_2s_sum_bound
#print axioms Char2Chowla.Part23b1.sqfull_heavy_tail_count_bound
#print axioms Char2Chowla.Part23b1.master_2s_q0_weighted_two_term_bound

-- Part 23b2: Unconditional Theorem 1.3(i)-(ii) over (ZMod 2)[X] (7 headline theorems -> 998 total)
#print axioms Char2Chowla.Part23b2.even_coset_invariant_sum_decomp_nonzero
#print axioms Char2Chowla.Part23b2.family_Fmd_subfamily_card_exact
#print axioms Char2Chowla.Part23b2.family_Fmd_subfamily_density_exact
#print axioms Char2Chowla.Part23b2.theorem_1_3_ii_two_term
#print axioms Char2Chowla.Part23b2.theorem_1_3_ii_single_term
#print axioms Char2Chowla.Part23b2.theorem_1_3_i_exponential_saving
#print axioms Char2Chowla.Part23b2.theorem_1_3_i_two_thirds

-- Part 23b3: Unconditional Theorem 1.3(iii) Odd-Shift Dual F^{odd}_{m,d} (11 headline theorems -> 1009 total)
#print axioms Char2Chowla.Part23b3.family_FmdOdd_card_exact
#print axioms Char2Chowla.Part23b3.family_FmdOdd_subfamily_density_exact
#print axioms Char2Chowla.Part23b3.isOddCosetInvariant_univ
#print axioms Char2Chowla.Part23b3.isOddCosetInvariant_admissible
#print axioms Char2Chowla.Part23b3.muZMod2_X_mul_eq_neg
#print axioms Char2Chowla.Part23b3.muZMod2_X_mul_prod_even
#print axioms Char2Chowla.Part23b3.odd_dual_mul_branch_decomp
#print axioms Char2Chowla.Part23b3.odd_dual_div_branch_decomp
#print axioms Char2Chowla.Part23b3.theorem_1_3_iii_odd_dual_two_term
#print axioms Char2Chowla.Part23b3.theorem_1_3_iii_odd_dual_single_term
#print axioms Char2Chowla.Part23b3.theorem_1_3_iii_odd_dual_exponential_saving

-- Part 23c1: Unconditional Corollary 1.4(i) Admissible Density & Euler Product c_2(h) > 0 (5 headline theorems -> 1014 total)
#print axioms Char2Chowla.Part23c1.singularTerm_abs_le
#print axioms Char2Chowla.Part23c1.c2SingularSeries_eq_euler_limit
#print axioms Char2Chowla.Part23c1.c2SingularSeries_pos
#print axioms Char2Chowla.Part23c1.corollary_1_4_i_admissible_density
#print axioms Char2Chowla.Part23c1.eventually_admissible_density_ge_half

-- Part 23c2: Unconditional Corollary 1.4(ii)-(v) Rademacher Moments, Kurtosis, Antipodal & Sign Changes (11 headline theorems -> 1025 total)
#print axioms Char2Chowla.Part23c2.evenMomentCoeff_eq_zero_of_two_mul_lt
#print axioms Char2Chowla.Part23c2.corollary_1_4_ii_even_rademacher_moments
#print axioms Char2Chowla.Part23c2.rademacherEvenMoment_one
#print axioms Char2Chowla.Part23c2.rademacherEvenMoment_two
#print axioms Char2Chowla.Part23c2.rademacherEvenMoment_one_two
#print axioms Char2Chowla.Part23c2.corollary_1_4_ii_kurtosis_limit
#print axioms Char2Chowla.Part23c2.corollary_1_4_iii_antipodal_equidistribution
#print axioms Char2Chowla.Part23c2.corollary_1_4_iii_antipodal_realization_and_extremal
#print axioms Char2Chowla.Part23c2.corollary_1_4_iv_sign_change_half
#print axioms Char2Chowla.Part23c2.corollary_1_4_iv_mixed_sign_density
#print axioms Char2Chowla.Part23c2.corollary_1_4_v_singleton_exact

-- Part 24a1: 3-Step Cubic Annihilation & Global L1 Pole-Avoidance (Lemma 1.1) (9 headline theorems -> 1034 total)
#print axioms Char2Chowla.Part24a1.card_subBox
#print axioms Char2Chowla.Part24a1.card_frobNormSubspace
#print axioms Char2Chowla.Part24a1.card_subBox_filter_dvd
#print axioms Char2Chowla.Part24a1.cube_three_diff_eq_zero
#print axioms Char2Chowla.Part24a1.lem_3step_cubic_annihilation_local
#print axioms Char2Chowla.Part24a1.lem_3step_cubic_annihilation_local_plain
#print axioms Char2Chowla.Part24a1.lem_3step_cubic_annihilation_l1
#print axioms Char2Chowla.Part24a1.abs_one_sub_finset_prod_le
#print axioms Char2Chowla.Part24a1.lem_3step_cubic_annihilation_l1_multi

-- Part 24a2: Generalized (k+1)-Step Local Walsh Bound (Lemma 1.2) (7 headline theorems -> 1041 total)
#print axioms Char2Chowla.Part24a2.card_poleStab_le
#print axioms Char2Chowla.Part24a2.exists_mem_poleStab_of_iterSymmDiff_empty
#print axioms Char2Chowla.Part24a2.sum_bits_eq_sum_iterSymmDiff
#print axioms Char2Chowla.Part24a2.lem_gen_kplus1_walsh_general
#print axioms Char2Chowla.Part24a2.lem_gen_kplus1_walsh
#print axioms Char2Chowla.Part24a2.lem_gen_kplus1_walsh_cor
#print axioms Char2Chowla.Part24a2.abs_localWalsh_deltaList_chiMultiP_le

-- Part 24b1A: Iterated Subgroup Cauchy-Schwarz, Congruence Counts & Injective Fourier Completion (7 headline theorems -> 1048 total)
#print axioms Char2Chowla.Part24b1A.weightedSubgroupCS_step
#print axioms Char2Chowla.Part24b1A.iteratedSubgroupCS
#print axioms Char2Chowla.Part24b1A.weightedIteratedSubgroupCS
#print axioms Char2Chowla.Part24b1A.card_frobNorm_congr_le
#print axioms Char2Chowla.Part24b1A.card_rSubspace_congr_le
#print axioms Char2Chowla.Part24b1A.card_frobNorm_dvd_snd_le
#print axioms Char2Chowla.Part24b1A.abs_subBox_delta_chiProd_le

-- Part 24b1: Multi-Fibre Iterative Van der Corput Engine (Theorem 1.3 / prop:multifibre-vdc) (4 headline theorems -> 1052 total)
#print axioms Char2Chowla.Part24b1.card_subgroupR
#print axioms Char2Chowla.Part24b1.card_subgroupFN
#print axioms Char2Chowla.Part24b1.binSubgroupList_length
#print axioms Char2Chowla.Part24b1.prop_multifibre_vdc

-- Part 24b2A: Greedy Bin-Packing, Rankin Smooth Tail & Squarefull Tail (5 headline theorems -> 1057 total)
#print axioms Char2Chowla.Part24b2A.greedyBinPack_pairwise_gt
#print axioms Char2Chowla.Part24b2A.greedyBinPack_deg_sum
#print axioms Char2Chowla.Part24b2A.card_greedyBinPack_le_two_mul_s
#print axioms Char2Chowla.Part24b2A.rankin_j0_smooth_tail
#print axioms Char2Chowla.Part24b2A.sqfull_monicDeg_tail

-- Part 24b2B1: Two-Linear-Form Selberg Upper-Bound Sieve Core (5 headline theorems -> 1062 total)
#print axioms Char2Chowla.Part24b2B1.selbergG_union_eq
#print axioms Char2Chowla.Part24b2B1.selberg_optimal_form
#print axioms Char2Chowla.Part24b2B1.card_degreeLT_two_linear_dvd
#print axioms Char2Chowla.Part24b2B1.selberg_J_lower_bound
#print axioms Char2Chowla.Part24b2B1.selberg_two_linear_sieve

-- Part 24b2B2: Regime 2 Pairwise-Divisibility Density Bound (3 headline theorems -> 1065 total)
#print axioms Char2Chowla.Part24b2B2.eulerFacSq_nonneg
#print axioms Char2Chowla.Part24b2B2.sum_euler_factor_le
#print axioms Char2Chowla.Part24b2B2.regime2_density_bound

-- Part 24b2C: Arbitrary-Shift Multi-Fibre Frobenius Factorization & CRT Split (6 headline theorems -> 1071 total)
#print axioms Char2Chowla.Part24b2C.prod_muZMod2_eq_prod_fibres
#print axioms Char2Chowla.Part24b2C.muZMod2_frob_single_even
#print axioms Char2Chowla.Part24b2C.muZMod2_frob_single_odd
#print axioms Char2Chowla.Part24b2C.single_crt_split_of_sign
#print axioms Char2Chowla.Part24b2C.multi_fibre_crt_split
#print axioms Char2Chowla.Part24b2C.abs_sum_monicDeg_le_subBox_avg

-- Part 24b2CR: Prime-Divisor Counting, Window Lemma & Threshold Selection (6 headline theorems -> 1077 total)
#print axioms Char2Chowla.Part24b2CR.exists_divisor_in_window
#print axioms Char2Chowla.Part24b2CR.card_monicDeg_exists_prime_deg_le
#print axioms Char2Chowla.Part24b2CR.card_monicDeg_exists_two_primes_deg_le
#print axioms Char2Chowla.Part24b2CR.card_monicDeg_two_primes_sum_ge_le
#print axioms Char2Chowla.Part24b2CR.exists_rankin_regime0_threshold
#print axioms Char2Chowla.Part24b2CR.exists_large_m_params

-- Part 24b2CS: Admissible Splits, Greedy Bin-Packing & Regime 0-2/4B-i Bounds (5 headline theorems -> 1082 total)
#print axioms Char2Chowla.Part24b2CS.subBox_avg_le_splitVdCRhs
#print axioms Char2Chowla.Part24b2CS.smallBadMod_props
#print axioms Char2Chowla.Part24b2CS.splitVdCRhs_le_of_params
#print axioms Char2Chowla.Part24b2CS.greedyBinPack_largePrimes_bounds
#print axioms Char2Chowla.Part24b2CS.regime012_4bi_density_bounds

-- Part 24b2: Complete Arbitrary-Shift Characteristic-2 Chowla Conjecture at Exponent 1 (Theorem 1.4) (9 headline theorems -> 1091 total)
#print axioms Char2Chowla.Part24b2.abs_fullSpaceCorr_le_fullSpaceFibreL1
#print axioms Char2Chowla.Part24b2.even_avg_le_splitVdCRhs
#print axioms Char2Chowla.Part24b2.odd_avg_le_splitVdCRhs
#print axioms Char2Chowla.Part24b2.unified_regime_L1_bound
#print axioms Char2Chowla.Part24b2.thm_complete_char2_chowla_slice
#print axioms Char2Chowla.Part24b2.thm_complete_char2_chowla_even
#print axioms Char2Chowla.Part24b2.thm_complete_char2_chowla_odd
#print axioms Char2Chowla.Part24b2.thm_complete_char2_chowla_full
#print axioms Char2Chowla.Part24b2.thm_complete_char2_chowla_corr

-- Part 25. Crown Jewels A–D
#print axioms Char2Chowla.Part25a1.card_shortInterval
#print axioms Char2Chowla.Part25a1.card_anisoBox
#print axioms Char2Chowla.Part25a1.mem_shortInterval_iff
#print axioms Char2Chowla.Part25a1.isoShortInterval_equiv_anisoBox
#print axioms Char2Chowla.Part25a1.shortInterval_image_splitPair
#print axioms Char2Chowla.Part25a1.card_shortInterval_dvd
#print axioms Char2Chowla.Part25a1.card_shortInterval_dvd_le_one
#print axioms Char2Chowla.Part25a1.peelToD0_rankin_short_interval
#print axioms Char2Chowla.Part25a1.method1_squarefull_short_interval
#print axioms Char2Chowla.Part25a1.selberg_one_linear_sieve
#print axioms Char2Chowla.Part25a2A.shortInterval_monic_deg
#print axioms Char2Chowla.Part25a2A.card_shortInterval_div_irred_le
#print axioms Char2Chowla.Part25a2A.shortInterval_one_prime_density
#print axioms Char2Chowla.Part25a2A.shortInterval_two_prime_density
#print axioms Char2Chowla.Part25a2A.shortInterval_regime2_density
#print axioms Char2Chowla.Part25a2A.shortInterval_regime0_density
#print axioms Char2Chowla.Part25a2A.shortInterval_regime1_density
#print axioms Char2Chowla.Part25a2A.shortInterval_regime4bi_density
#print axioms Char2Chowla.Part25a2.obstruction_isotropic_wall_frob_kernel_trivial
#print axioms Char2Chowla.Part25a2.anisoFibreL1_le_one
#print axioms Char2Chowla.Part25a2.anisoFibre_le_splitVdCRhs
#print axioms Char2Chowla.Part25a2.shortInterval_greedy_4a_target
#print axioms Char2Chowla.Part25a2.exists_short_interval_params
#print axioms Char2Chowla.Part25a2.shortInterval_regime3_L1
#print axioms Char2Chowla.Part25a2.shortInterval_regime4_L1
#print axioms Char2Chowla.Part25a2.shortInterval_regime_assembly
#print axioms Char2Chowla.Part25a2.thm_isotropic_short_interval_chowla
#print axioms Char2Chowla.Part25a3.sameComponent_eps_tuned_4b
#print axioms Char2Chowla.Part25a3.thm_anisotropic_short_interval_chowla
#print axioms Char2Chowla.Part25b1.anf_diff_step_decreases_deg
#print axioms Char2Chowla.Part25b1.anf_mono
#print axioms Char2Chowla.Part25b1.anf_deg_zero_eq_const
#print axioms Char2Chowla.Part25b1.anf_comp_addHom
#print axioms Char2Chowla.Part25b1.anf_comp_add_const
#print axioms Char2Chowla.Part25b1.anf_const
#print axioms Char2Chowla.Part25b1.anf_add
#print axioms Char2Chowla.Part25b1.anf_addHom
#print axioms Char2Chowla.Part25b1.binWeight_zero
#print axioms Char2Chowla.Part25b1.binWeight_two_mul
#print axioms Char2Chowla.Part25b1.binWeight_two_mul_add_one
#print axioms Char2Chowla.Part25b1.binWeight_le
#print axioms Char2Chowla.Part25b1.polyMonomial_anfDegree_le_popcount
#print axioms Char2Chowla.Part25b2A.boolPhaseZ_cast
#print axioms Char2Chowla.Part25b2A.abs_boolPhaseZ
#print axioms Char2Chowla.Part25b2A.abs_boolPhase
#print axioms Char2Chowla.Part25b2A.boolPhaseZ_mul
#print axioms Char2Chowla.Part25b2A.deltaOne_boolPhaseZ
#print axioms Char2Chowla.Part25b2A.deltaList_boolPhaseZ_const
#print axioms Char2Chowla.Part25b2A.listProd_weight_mul_card_aux
#print axioms Char2Chowla.Part25b2A.prop_multifibre_vdc_twisted_extra
#print axioms Char2Chowla.Part25b2.prop_multifibre_vdc_deg_le_two
#print axioms Char2Chowla.Part25b2.pulledBack_anfDegreeLe
#print axioms Char2Chowla.Part25b2.abs_prod_mu_le_one
#print axioms Char2Chowla.Part25b2.evenMaxPhaseFibre_bounds
#print axioms Char2Chowla.Part25b2.oddMaxPhaseFibre_bounds
#print axioms Char2Chowla.Part25b2.subBox_twisted_le_extraStepVdCRHS
#print axioms Char2Chowla.Part25b2.subBox_twisted_le_splitVdCRhs
#print axioms Char2Chowla.Part25b2.abs_sum_monicDeg_real_le_subBox_avg
#print axioms Char2Chowla.Part25b2.avg_degreeLT_of_slice_bounds
#print axioms Char2Chowla.Part25b2.thm_sarnak_walsh_and_quad_disjointness
#print axioms Char2Chowla.Part25b2.abs_twistedAvg_le_fibreMaxPhaseL1
#print axioms Char2Chowla.Part25b2.cor_fullspace_walsh_linfty
#print axioms Char2Chowla.Part25b3A.kwise_smooth_tail_bound
#print axioms Char2Chowla.Part25b3A.geom_inv_le_three_mul
#print axioms Char2Chowla.Part25b3A.extraStepVdCRHS_le_of_params
#print axioms Char2Chowla.Part25b3A.exists_large_R_params_extra
#print axioms Char2Chowla.Part25b3.unified_regime_L1_bound_extra
#print axioms Char2Chowla.Part25b3.unconstrained_bot_step_stabilizer
#print axioms Char2Chowla.Part25b3.prop_multifibre_vdc_extra_steps
#print axioms Char2Chowla.Part25b3.thm_sarnak_bounded_anf_disjointness
#print axioms Char2Chowla.Part25b3.two_pow_binWeight_le_succ
#print axioms Char2Chowla.Part25b3.cor_additive_poly_phase_sarnak
#print axioms Char2Chowla.Part25c1.existsUnique_sq_mul_sqf
#print axioms Char2Chowla.Part25c1.sqPart_props
#print axioms Char2Chowla.Part25c1.frobNormConductor_monic
#print axioms Char2Chowla.Part25c1.frobNormConductor_natDegree
#print axioms Char2Chowla.Part25c1.sqrtXModSqf_spec
#print axioms Char2Chowla.Part25c1.sq_dvd_frobNorm_iff
#print axioms Char2Chowla.Part25c1.ap_frob_coset_equiv
#print axioms Char2Chowla.Part25c1.ap_fourier_completion_injective
#print axioms Char2Chowla.Part25c2ASub.dvd_iff_mult_le_zmod2
#print axioms Char2Chowla.Part25c2ASub.mult_prime_self_zmod2
#print axioms Char2Chowla.Part25c2ASub.mul_divByMonic_cancel_left_zmod2
#print axioms Char2Chowla.Part25c2ASub.qfnRem_monic
#print axioms Char2Chowla.Part25c2ASub.qfnRem_dvd_self
#print axioms Char2Chowla.Part25c2ASub.qfnRem_deg_le_sub_of_dvd
#print axioms Char2Chowla.Part25c2ASub.dvd_mul_sq_iff_qfnRem_dvd
#print axioms Char2Chowla.Part25c2ASub.card_GAP
#print axioms Char2Chowla.Part25c2ASub.card_subgroupAP_R
#print axioms Char2Chowla.Part25c2ASub.card_subgroupAP_FN
#print axioms Char2Chowla.Part25c2ASub.card_subgroupAP_R_congr_le
#print axioms Char2Chowla.Part25c2ASub.card_frobNorm_congr_le_any
#print axioms Char2Chowla.Part25c2ASub.abs_apSubBox_delta_chiProd_le
#print axioms Char2Chowla.Part25c2A.APFibreSplitData.maxBinInv_nonneg
#print axioms Char2Chowla.Part25c2A.APFibreSplitData.le_maxBinInv
#print axioms Char2Chowla.Part25c2A.prop_ap_multifibre_vdc_core
#print axioms Char2Chowla.Part25c2B.inv_one_sub_le_exp_two
#print axioms Char2Chowla.Part25c2B.sum_inv_Icc_le_log
#print axioms Char2Chowla.Part25c2B.sum_irredSupp_two_pow_neg_le
#print axioms Char2Chowla.Part25c2B.eulerInv_le_of_c
#print axioms Char2Chowla.Part25c2B.eulerInv_one_le
#print axioms Char2Chowla.Part25c2B.eulerInv_two_le
#print axioms Char2Chowla.Part25c2B.phiRatioInv_le_four_mul_eulerInv
#print axioms Char2Chowla.Part25c2B.phiRatioInv_le
#print axioms Char2Chowla.Part25c2B.phiRatioInv_pos
#print axioms Char2Chowla.Part25c2B.one_le_phiRatioInv
#print axioms Char2Chowla.Part25c2B.eulerFacSq_le_log
#print axioms Char2Chowla.Part25c2B.card_monicDeg_ap_dvd
#print axioms Char2Chowla.Part25c2B.selberg1_ap_sieve
#print axioms Char2Chowla.Part25c2B.sum_divisors_two_pow_neg_le
#print axioms Char2Chowla.Part25c2B.selberg1_ap_irred_le
#print axioms Char2Chowla.Part25c2B.card_monicDeg_coprime_le
#print axioms Char2Chowla.Part25c2C.ap_monic_deg_of_lt
#print axioms Char2Chowla.Part25c2C.ap_isCoprime_of_cop
#print axioms Char2Chowla.Part25c2C.card_monicDeg_ap_dvd_le_one
#print axioms Char2Chowla.Part25c2C.ap_sqfull_tail
#print axioms Char2Chowla.Part25c2C.ap_j0Smooth_tail
#print axioms Char2Chowla.Part25c2C.ap_prime_deg_density_le
#print axioms Char2Chowla.Part25c2C.ap_two_primes_deg_density_le
#print axioms Char2Chowla.Part25c2C.ap_div_irred_card_le
#print axioms Char2Chowla.Part25c2C.ap_prime_ge_density_le
#print axioms Char2Chowla.Part25c2C.ap_two_primes_sum_ge_le
#print axioms Char2Chowla.Part25c2C.ap_regime2_small_j0
#print axioms Char2Chowla.Part25c2C.ap_regime2_large_j0_fiber
#print axioms Char2Chowla.Part25c2D1.eulerFacSq_one
#print axioms Char2Chowla.Part25c2D1.eulerFacSq_of_dvd
#print axioms Char2Chowla.Part25c2D1.eulerFacSq_mul_le
#print axioms Char2Chowla.Part25c2D1.uniform_regime2_density_bound
#print axioms Char2Chowla.Part25c2D1.ap_regime2_sameS_density
#print axioms Char2Chowla.Part25c2D2.apSplitVdCRhs_nonneg
#print axioms Char2Chowla.Part25c2D2.ap_coset_avg_le_vdc
#print axioms Char2Chowla.Part25c2D2.sqfullPart_dvd_S2_mul_quot
#print axioms Char2Chowla.Part25c2D2.apSmallBadMod_props
#print axioms Char2Chowla.Part25c2D2.apSplitVdCRhs_le_of_params_raw
#print axioms Char2Chowla.Part25c2D2.apSplitVdCRhs_le_of_params
#print axioms Char2Chowla.Part25c2E.ap_gcd_shift_eq
#print axioms Char2Chowla.Part25c2E.ap_quot_shift_props
#print axioms Char2Chowla.Part25c2E.ap_greedyBinPack_bounds
#print axioms Char2Chowla.Part25c2E.nat_log_pow_le_m
#print axioms Char2Chowla.Part25c2E.ap_exists_large_m_params
#print axioms Char2Chowla.Part25c2E.ap_regime0_density
#print axioms Char2Chowla.Part25c2E.ap_regime1_and_4bi_density
#print axioms Char2Chowla.Part25c2E.ap_regime2_density
#print axioms Char2Chowla.Part25c2E.ap_regime3_L1
#print axioms Char2Chowla.Part25c2E.ap_regime4_case4a_pt
#print axioms Char2Chowla.Part25c2F.ap_regime4_L1
#print axioms Char2Chowla.Part25c2F.ap_unified_slice_L1
#print axioms Char2Chowla.Part25c2F.ap_odd_fibre_avg_le_vdc
#print axioms Char2Chowla.Part25c2F.ap_even_fibre_avg_le_vdc
#print axioms Char2Chowla.Part25c2.shared_prime_free_annihilation
#print axioms Char2Chowla.Part25c2.prop_ap_multifibre_vdc
#print axioms Char2Chowla.Part25c2.apFibreL1_nonneg
#print axioms Char2Chowla.Part25c2.apFibreL1_le_one
#print axioms Char2Chowla.Part25c2.thm_ap_char2_chowla_pointwise
#print axioms Char2Chowla.Part25c3A.multi_fibre_crt_split_unif
#print axioms Char2Chowla.Part25c3A.subBox_twisted_le_unifVdCRhs
#print axioms Char2Chowla.Part25c3A.unif_odd_fibre_avg_le_vdc
#print axioms Char2Chowla.Part25c3A.unif_even_fibre_avg_le_vdc
#print axioms Char2Chowla.Part25c3A.unifSmallBadMod_props
#print axioms Char2Chowla.Part25c3A.unifSplitVdCRhs_le_of_params_raw
#print axioms Char2Chowla.Part25c3A.unifSplitVdCRhs_le_of_params
#print axioms Char2Chowla.Part25c3B.basePoly_monic_deg
#print axioms Char2Chowla.Part25c3B.monicDeg_add_monic_and_degree_le
#print axioms Char2Chowla.Part25c3B.monicDeg_filter_card_eq_shortInterval
#print axioms Char2Chowla.Part25c3B.badShiftPoly_natDegree_le
#print axioms Char2Chowla.Part25c3B.unif_bad_shift_prime_density
#print axioms Char2Chowla.Part25c3B.unif_regime0_density
#print axioms Char2Chowla.Part25c3B.unif_regime2_pair_density
#print axioms Char2Chowla.Part25c3B.unif_one_prime_deg_density
#print axioms Char2Chowla.Part25c3B.unif_two_prime_deg_density
#print axioms Char2Chowla.Part25c3B.unif_regime1_and_4bi_density
#print axioms Char2Chowla.Part25c3C.unif_greedyBinPack_bounds
#print axioms Char2Chowla.Part25c3C.unif_regime3_L1
#print axioms Char2Chowla.Part25c3C.unif_regime4_L1
#print axioms Char2Chowla.Part25c3C.unif_exists_large_m_params
#print axioms Char2Chowla.Part25c3C.unif_slice_L1
#print axioms Char2Chowla.Part25c3.lem_uniform_large_shift_walsh_linfty
#print axioms Char2Chowla.Part25c3.bdh_variance_exact_identity
#print axioms Char2Chowla.Part25c3.thm_bdh_level_one
#print axioms Char2Chowla.Part25d1.gowers_inductive_u2_identity
#print axioms Char2Chowla.Part25d1.walshSign_zero
#print axioms Char2Chowla.Part25d1.walshSign_add
#print axioms Char2Chowla.Part25d1.walshSign_sq
#print axioms Char2Chowla.Part25d1.sum_primal_walshSign
#print axioms Char2Chowla.Part25d1.card_dual_eq_card
#print axioms Char2Chowla.Part25d1.abs_walshHat_le_walshLinfty
#print axioms Char2Chowla.Part25d1.walshLinfty_nonneg
#print axioms Char2Chowla.Part25d1.parseval_l2
#print axioms Char2Chowla.Part25d1.gowers_u2_eq_sum_walshHat_pow_four
#print axioms Char2Chowla.Part25d1.u2_parseval_linfty_bound
#print axioms Char2Chowla.Part25d1.linearly_dependent_tuple_density_le
#print axioms Char2Chowla.Part25d2.degreeLT_add_self
#print axioms Char2Chowla.Part25d2.thm_shifted_prod_gowers_us
#print axioms Char2Chowla.Part25d2.thm_mu_gowers_us_uniformity
#print axioms Char2Chowla.Part25d3.gowers_char_invariant
#print axioms Char2Chowla.Part25d3.gowersInner_const
#print axioms Char2Chowla.Part25d3.gowersNormPow_nonneg
#print axioms Char2Chowla.Part25d3.gowers_cauchy_schwarz
#print axioms Char2Chowla.Part25d3.subgroup_avg_fourier
#print axioms Char2Chowla.Part25d3.gowersNormPow_translate
#print axioms Char2Chowla.Part25d3.thm_poly_generalized_von_neumann
#print axioms Char2Chowla.Part25d3.cor_mu_finite_complexity_configs

-- Part 27*: Complete Arbitrary-Shift Characteristic-2 Chowla over Every F_{2^r}[T] (39 headline theorems)
#print axioms Char2Chowla.Part27a1.frobenius_split_exists_unique_K
#print axioms Char2Chowla.Part27a1.frobenius_split_squarefree_iff_isCoprime_K
#print axioms Char2Chowla.Part27a1.Iq_upper_bound
#print axioms Char2Chowla.Part27a1.Iq_lower_bound
#print axioms Char2Chowla.Part27a2A.lagrange_newton_residue_identity
#print axioms Char2Chowla.Part27a2A.oddInfResK_eq
#print axioms Char2Chowla.Part27a2A.evenInfResK_invariance
#print axioms Char2Chowla.Part27a2B.berlekamp_dalen_global_trace
#print axioms Char2Chowla.Part27a2B.muK_frob_single_odd
#print axioms Char2Chowla.Part27a2B.muK_frob_single_even
#print axioms Char2Chowla.Part27a3A.trK_phiPK_eq_localPhiSimpleK
#print axioms Char2Chowla.Part27a3A.lem_3step_cubic_annihilation_local_Fq
#print axioms Char2Chowla.Part27a3A.lem_3step_cubic_annihilation_l1_Fq
#print axioms Char2Chowla.Part27a3A.lem_3step_cubic_annihilation_l1_multi_Fq
#print axioms Char2Chowla.Part27a3B.lem_gen_kplus1_walsh_general_Fq
#print axioms Char2Chowla.Part27a3B.lem_gen_kplus1_walsh_cor_Fq
#print axioms Char2Chowla.Part27a3B.subBox_fourier_completion_K
#print axioms Char2Chowla.Part27a3B.abs_localWalshK_deltaList_chiMultiPK_le
#print axioms Char2Chowla.Part27b1A.weightedIteratedSubgroupCS
#print axioms Char2Chowla.Part27b1A.abs_subBoxK_delta_chiProdK_le
#print axioms Char2Chowla.Part27b1.prop_multifibre_vdc_Fq
#print axioms Char2Chowla.Part27b2A.rankin_j0_smooth_tail_K
#print axioms Char2Chowla.Part27b2A.sqfull_monicDegK_tail
#print axioms Char2Chowla.Part27b2B.selberg_optimal_form_K
#print axioms Char2Chowla.Part27b2B.selberg_two_linear_sieve_K
#print axioms Char2Chowla.Part27b2B.regime2_density_bound_K
#print axioms Char2Chowla.Part27b2C.multi_fibre_crt_split_K
#print axioms Char2Chowla.Part27b2C.abs_sum_monicDegK_le_subBox_avg_scaled
#print axioms Char2Chowla.Part27b2CS.subBox_avg_le_splitVdCRhs_K
#print axioms Char2Chowla.Part27b2CS.regime012_4bi_density_bounds_K
#print axioms Char2Chowla.Part27b2D.unified_regime_L1_bound_Fq
#print axioms Char2Chowla.Part27b2D.thm_complete_char2_chowla_slice_Fq
#print axioms Char2Chowla.Part27b2D.thm_complete_char2_chowla_even_Fq
#print axioms Char2Chowla.Part27b2D.thm_complete_char2_chowla_odd_Fq
#print axioms Char2Chowla.Part27b2D.thm_complete_char2_chowla_full_Fq
#print axioms Char2Chowla.Part27b2D.thm_complete_char2_chowla_corr_Fq
#print axioms Char2Chowla.Part27b2D.cor_complete_char2_chowla_full_GaloisField
#print axioms Char2Chowla.Part27b2D.cor_complete_char2_chowla_corr_GaloisField
#print axioms Char2Chowla.Part27b2D.qK_GaloisField_eq

/-! ## Part 26. Liouville -/
#print axioms Char2Chowla.Part26.monic_of_ne_zero
#print axioms Char2Chowla.Part26.lambdaZMod2
#print axioms Char2Chowla.Part26.lambda_zero
#print axioms Char2Chowla.Part26.lambda_mul
#print axioms Char2Chowla.Part26.abs_lambda_of_ne_zero
#print axioms Char2Chowla.Part26.abs_lambda_le_one
#print axioms Char2Chowla.Part26.lambda_mul_sq
#print axioms Char2Chowla.Part26.lambda_eq_mu_of_squarefree
#print axioms Char2Chowla.Part26.frobeniusSquareRoot
#print axioms Char2Chowla.Part26.frobeniusSquareRoot_ne_zero
#print axioms Char2Chowla.Part26.square_dvd_iff_dvd_frobeniusSquareRoot
#print axioms Char2Chowla.Part26.exists_frobenius_square_part
#print axioms Char2Chowla.Part26.squarefree_frobenius_quotient
#print axioms Char2Chowla.Part26.lambda_eq_mu_frobenius_quotient
#print axioms Char2Chowla.Part26.squareDivisorRoots
#print axioms Char2Chowla.Part26.mem_squareDivisorRoots
#print axioms Char2Chowla.Part26.squarefree_square_divisor_quotient_eq
#print axioms Char2Chowla.Part26.lambda_eq_sum_mu_squareDivisors
#print axioms Char2Chowla.Part26.sum_mu_squareDivisors_cutoff
#print axioms Char2Chowla.Part26.prod_lambda_eq_sum_prod_mu
#print axioms Char2Chowla.Part26.forall_square_dvd_iff_lcm_square_dvd
#print axioms Char2Chowla.Part26.square_divisor_class_iff
#print axioms Char2Chowla.Part26.quotient_on_square_divisor_class
#print axioms Char2Chowla.Part26.split_square_affine
#print axioms Char2Chowla.Part26.cross_mul_ne_of_ne_on_square_divisor_class
#print axioms Char2Chowla.Part26.monicClassEquiv
#print axioms Char2Chowla.Part26.card_monic_square_class
#print axioms Char2Chowla.Part26.weighted_lambda_sum_eq
#print axioms Char2Chowla.Part26.weighted_lambda_reciprocal_transfer
#print axioms Char2Chowla.Part26.normMulPair
#print axioms Char2Chowla.Part26.frobNormMap_normMulPair
#print axioms Char2Chowla.Part26.dilated_local_three_step_cube
#print axioms Char2Chowla.Part26.dilated_mu_odd_factorization
#print axioms Char2Chowla.Part26.dilated_mu_even_factorization
#print axioms Char2Chowla.Part26.dilated_periodic_factor
#print axioms Char2Chowla.Part26.crt_vertical_cross_identity
#print axioms Char2Chowla.Part26.dvd_vertical_shift_difference_of_dilated_collision
#print axioms Char2Chowla.Part26.anf_square_pullback
#print axioms Char2Chowla.Part26.thm_liouville_sarnak_bounded_anf
#print axioms Char2Chowla.Part26.cor_liouville_walsh_linfty
#print axioms Char2Chowla.Part26.thm_one_point_liouville_chowla_corr
#print axioms Char2Chowla.Part26.lambdaOnVn
#print axioms Char2Chowla.Part26.thm_liouville_gowers_u2
#print axioms Char2Chowla.Part26.thm_liouville_poly_generalized_von_neumann
#print axioms Char2Chowla.Part26.thm_liouville_additive_class
#print axioms Char2Chowla.Part26.thm_liouville_pointwise_ap
#print axioms Char2Chowla.Part26.crt_geometric_reciprocal_sum
#print axioms Char2Chowla.Part26.degreeLTClassEquiv
#print axioms Char2Chowla.Part26.card_frobenius_box_square_class
#print axioms Char2Chowla.Part26.gowers_power_extend_affine
#print axioms Char2Chowla.Part26.gowers_power_le_mean_abs
#print axioms Char2Chowla.Part26.gowers_power_sum_le
#print axioms Char2Chowla.Part26.squareMulHom
#print axioms Char2Chowla.Part26.squareMulHom_injective
#print axioms Char2Chowla.Part26.monicAff_base_mem
#print axioms Char2Chowla.Part26.monicAff
#print axioms Char2Chowla.Part26.monicAff_injective
#print axioms Char2Chowla.Part26.lambdaTrunc
#print axioms Char2Chowla.Part26.lambdaTrunc_eq_sum_extend
#print axioms Char2Chowla.Part26.lambda_tail_mean_abs_le
#print axioms Char2Chowla.Part26.lambda_gowers_tail_le
#print axioms Char2Chowla.Part26.squareRatio
#print axioms Char2Chowla.Part26.liouville_gowers_trunc_bound
#print axioms Char2Chowla.Part26.liouville_gowers_u3
#print axioms Char2Chowla.Part26.liouville_gowers_us
#print axioms Char2Chowla.Part26.liouville_gowers_all_orders
#print axioms Char2Chowla.Part26.lambdaMeanSq
#print axioms Char2Chowla.Part26.lambdaShiftCorr
#print axioms Char2Chowla.Part26.lambdaBdhVariance
#print axioms Char2Chowla.Part26.lambda_bdh_variance_exact_identity
#print axioms Char2Chowla.Part26.sum_lambdaShiftCorr_sq
#print axioms Char2Chowla.Part26.sum_monicDivisorCount_sq_le
#print axioms Char2Chowla.Part26.thm_liouville_bdh_level_one
#print axioms Char2Chowla.Part26.square_dvd_frobenius_form_iff
#print axioms Char2Chowla.Part26.square_dvd_iff_dvd_splits
#print axioms Char2Chowla.Part26.card_degreeLT_dvd
#print axioms Char2Chowla.Part26.card_frobenius_box_square_dvd

-- Part 28*: Complete General L >= 1 Global Dilated-Shift Mobius -> Liouville Chowla over (ZMod 2)[X] (29 headline theorems)
#print axioms Char2Chowla.Part28a1.lambdaZMod2_mul_sq
#print axioms Char2Chowla.Part28a1.lambdaZMod2_eq_sum_sqDiv
#print axioms Char2Chowla.Part28a1.compatible_class_iff
#print axioms Char2Chowla.Part28a1.sum_deg_le_lcm_deg_add_budget
#print axioms Char2Chowla.Part28a1.card_compatTupleFinset_le
#print axioms Char2Chowla.Part28a1.prod_lambda_eq_sum_tupleBox
#print axioms Char2Chowla.Part28b1.char2_cube_expand_div
#print axioms Char2Chowla.Part28b1.sum_bits3_dilQuadTerm_eq_zero
#print axioms Char2Chowla.Part28b1.dLocal_mul_of_dvd
#print axioms Char2Chowla.Part28b1.deltaList_three_dilQuadSign_eq_one
#print axioms Char2Chowla.Part28b1.chiDilSingleP_eq_undilated_mul_quad
#print axioms Char2Chowla.Part28b1.deltaList_three_chiDilSingleP_shared_eq_one
#print axioms Char2Chowla.Part28b1.chiSingleHcan_dil_periodic
#print axioms Char2Chowla.Part28b1.chiDilSingleP_periodic
#print axioms Char2Chowla.Part28b1.dilated_multi_fibre_crt_split
#print axioms Char2Chowla.Part28b2.deltaList_eq_one_of_three_eq_one
#print axioms Char2Chowla.Part28b2.prop_ap_multifibre_vdc_quad_twist
#print axioms Char2Chowla.Part28b2.dilated_ap_coset_avg_le_vdc
#print axioms Char2Chowla.Part28b3.sq_dvd_sub_iff_split
#print axioms Char2Chowla.Part28b3.dilated_div_eq_frob
#print axioms Char2Chowla.Part28b3.dilatedApFibreL1_le_one
#print axioms Char2Chowla.Part28b3.thm_global_dilated_ap_chowla
#print axioms Char2Chowla.Part28b3.thm_global_dilated_ap_chowla_corr
#print axioms Char2Chowla.Part28b3.thm_global_dilated_mobius_explicit
#print axioms Char2Chowla.Part28c.abs_liouvilleFullSpaceCorr_le_fullSpaceFibreL1
#print axioms Char2Chowla.Part28c.sum_pow_mul_half_pow_le
#print axioms Char2Chowla.Part28c.sum_crt_weight_le
#print axioms Char2Chowla.Part28c.thm_complete_char2_liouville_chowla_full
#print axioms Char2Chowla.Part28c.thm_complete_char2_liouville_chowla_corr

-- Part 29*–30a: Exponent-2 Char-2 Chowla, Prime-Fibre Average, Global Walsh L^infty, Gowers U^2 Doubling & Quadratic ANF over F_{2^r}[X] (23 headline theorems)
#print axioms Char2Chowla.Part29d.thm_exp2_fibreL1_char2_chowla_Fq
#print axioms Char2Chowla.Part29d.thm_exp2_corr_char2_chowla_Fq
#print axioms Char2Chowla.Part29d.cor_prime_fibre_char2_chowla_Fq
#print axioms Char2Chowla.Part29d.cor_exp2_fibreL1_GaloisField
#print axioms Char2Chowla.Part29d.cor_exp2_corr_GaloisField
#print axioms Char2Chowla.Part29d.cor_exp2_prime_fibre_GaloisField
#print axioms Char2Chowla.Part29d.cor_exp2_fibreL1_F2
#print axioms Char2Chowla.Part29d.cor_exp2_corr_F2
#print axioms Char2Chowla.Part29d.cor_exp2_prime_fibre_F2
#print axioms Char2Chowla.Part30a.thm_exp2_quad_anf_even_large_m_Fq
#print axioms Char2Chowla.Part30a.thm_exp2_quad_anf_odd_large_m_Fq
#print axioms Char2Chowla.Part30a.thm_exp2_quad_anf_fibreL1_Fq
#print axioms Char2Chowla.Part30a.thm_exp2_quad_anf_sarnak_Fq
#print axioms Char2Chowla.Part30a.thm_exp2_walsh_fibreL1_Fq
#print axioms Char2Chowla.Part30a.thm_exp2_walsh_linfty_Fq
#print axioms Char2Chowla.Part30a.thm_exp2_gowers_u2_pow4_Fq
#print axioms Char2Chowla.Part30a.thm_exp2_gowers_u2_Fq
#print axioms Char2Chowla.Part30a.cor_exp2_walsh_linfty_GaloisField
#print axioms Char2Chowla.Part30a.cor_exp2_walsh_linfty_ZMod2
#print axioms Char2Chowla.Part30a.cor_exp2_gowers_u2_GaloisField
#print axioms Char2Chowla.Part30a.cor_exp2_gowers_u2_ZMod2
#print axioms Char2Chowla.Part30a.cor_exp2_quad_anf_sarnak_GaloisField
#print axioms Char2Chowla.Part30a.cor_exp2_quad_anf_sarnak_ZMod2

-- Part 30b: Uniform Moving-Shift Exponent-2 Walsh L^infty, Quad ANF & Binary Goldbach Mobius Correlation over F_{2^r}[X] (13 headline theorems)
#print axioms Char2Chowla.Part30b.thm_exp2_uniform_moving_shift_quad_anf_fibreL1_Fq
#print axioms Char2Chowla.Part30b.thm_exp2_uniform_moving_shift_quad_anf_sarnak_Fq
#print axioms Char2Chowla.Part30b.thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq
#print axioms Char2Chowla.Part30b.thm_exp2_uniform_moving_shift_walsh_linfty_Fq
#print axioms Char2Chowla.Part30b.cor_exp2_binary_goldbach_mobius_fibreL1_Fq
#print axioms Char2Chowla.Part30b.cor_exp2_binary_goldbach_mobius_Fq
#print axioms Char2Chowla.Part30b.cor_exp2_binary_goldbach_mobius_walsh_Fq
#print axioms Char2Chowla.Part30b.cor_exp2_uniform_moving_shift_walsh_fibreL1_ZMod2
#print axioms Char2Chowla.Part30b.cor_exp2_uniform_moving_shift_walsh_linfty_ZMod2
#print axioms Char2Chowla.Part30b.cor_exp2_uniform_moving_shift_walsh_fibreL1_GaloisField
#print axioms Char2Chowla.Part30b.cor_exp2_uniform_moving_shift_walsh_linfty_GaloisField
#print axioms Char2Chowla.Part30b.cor_exp2_binary_goldbach_mobius_ZMod2
#print axioms Char2Chowla.Part30b.cor_exp2_binary_goldbach_mobius_GaloisField

-- Part 30c: Exponent-2 Level-1 BDH Variance, All-Order Gowers U^s & All-Degree Polynomial-Phase Sarnak over F_2[X] (13 headline theorems)
#print axioms Char2Chowla.Part30c.lem_exp2_uniform_large_shift_walsh_linfty_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_level1_bdh_variance_explicit_main_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_level1_bdh_variance_ZMod2
#print axioms Char2Chowla.Part30c.cor_exp2_level1_bdh_variance_mu_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_uniform_moving_shift_gowers_Us_pow_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_uniform_moving_shift_gowers_Us_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_shifted_prod_gowers_Us_pow_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_shifted_prod_gowers_Us_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_gowers_Us_pow_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_gowers_Us_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_finite_complexity_configs_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_shifted_prod_poly_sarnak_all_deg_ZMod2
#print axioms Char2Chowla.Part30c.thm_exp2_poly_sarnak_all_deg_ZMod2

-- Part 31a-31e: Exponent-2 Liouville lambda Chowla O_q((log n)^2 / n^2) over every F_{2^r}[X] (18 headline theorems)
#print axioms Char2Chowla.Part31a.lamK_eq_sum_sqDiv_K
#print axioms Char2Chowla.Part31a.regionB_tail_bound_K
#print axioms Char2Chowla.Part31a.thm_liouville_corr_of_regionA_bound_Fq
#print axioms Char2Chowla.Part31b.prop_multifibre_vdc_twisted_Fq
#print axioms Char2Chowla.Part31b.subBoxTwistedSumK_avg_le_pow
#print axioms Char2Chowla.Part31b.anf2_dilQuadPhaseK
#print axioms Char2Chowla.Part31b.dilated_subbox_avg_le_pow
#print axioms Char2Chowla.Part31c1.dil_good_row_odd_avg_le_pow
#print axioms Char2Chowla.Part31c1.dil_good_row_even_avg_le_pow
#print axioms Char2Chowla.Part31c2.dil_gram_l2_even_le_pow
#print axioms Char2Chowla.Part31c2.dil_gram_l2_odd_le_pow
#print axioms Char2Chowla.Part31d.selberg_irred_ap_density_le
#print axioms Char2Chowla.Part31d.density_isBadDilBandsK_monic
#print axioms Char2Chowla.Part31d.card_badDilCrossGcd_even_le
#print axioms Char2Chowla.Part31d.card_badDilCrossGcd_odd_le
#print axioms Char2Chowla.Part31e.dil_even_fibreL1_le_of_params
#print axioms Char2Chowla.Part31e.dil_odd_fibreL1_le_of_params
#print axioms Char2Chowla.Part31e.thm_exp2_liouville_chowla_Fq
