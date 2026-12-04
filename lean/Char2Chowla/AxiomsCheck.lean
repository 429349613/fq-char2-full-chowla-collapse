import Char2Chowla

/-!
# Char2Chowla.AxiomsCheck

Verifies that all 115 headline theorems across Parts 1–8 depend ONLY on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero incomplete
proofs, zero custom axioms, zero unverified compiler reductions.

Parts 1–4 contribute 50 headline theorems (8 + 12 + 15 + 15); Part 5
(`Part5Char2PolyBridge`, the `Polynomial (ZMod 2)` bridge and the R2 audit
guards) contributes 23; Part 6 (`Part6StickelbergerDalens`, the Stickelberger–Dalén
parity bridge) contributes 18; Part 7 (`Part7EndToEndCosetChowla`, the end-to-end
coset decomposition and Dickson bound) contributes 8; Part 8
(`Part8WittHenselMod8`, Witt–Hensel mod-8 factorization, infinity-phase sign,
matrix determinant mod 8, block trace/`e₂`, and characteristic-2 exact-differential
cancellation) contributes 16.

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
