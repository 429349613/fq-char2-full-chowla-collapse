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
