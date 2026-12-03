import Char2Chowla

/-!
# Char2Chowla.AxiomsCheck

Verifies that all 73 headline theorems across Parts 1–5 depend ONLY on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero incomplete
proofs, zero custom axioms, zero unverified compiler reductions.

Parts 1–4 contribute 50 headline theorems (8 + 12 + 15 + 15); Part 5
(`Part5Char2PolyBridge`, the `Polynomial (ZMod 2)` bridge and the R2 audit
guards) contributes 23.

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
