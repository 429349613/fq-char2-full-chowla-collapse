/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Smooth-factor generating function, Rankin tail and the four-region assembly

This module formalizes, unconditionally, the analytic smooth-factor machinery and the
four-region quantitative assembly of the full-space binary Chowla theorem over `𝔽_q[T]`.

## Main results

* `prime_poly_reciprocal_sum_lower`: the reciprocal prime-polynomial sum satisfies
  `∑_{j=1}^{y} I(j) q^{−j} ≥ ∑_{j=1}^{y} (1/j − 2 q^{−j/2}/j) ≥ ln y + 2 ln(1 − q^{−1/2})`,
  and consequently `exp(−(1−c) ∑ I(j) q^{−j}) ≤ (1 − q^{−1/2})^{−2(1−c)} y^{−(1−c)}`.
* `euler_coeff_domination_and_gen_fn_tail`: the truncated generating-function coefficient
  identity `E(d₁) = ∑_{j ≤ d₁} b_j = B(1) − ∑_{j > d₁} b_j` together with the Rankin tail bound
  `∑_{j > d₁} |b_j| ≤ exp(−α d₁) ∏_{deg P ≤ y} (1 + e^{α deg P} q^{−deg P})
  ≤ e^e · y · exp(−α d₁ + e · e^{α y})`.
* `smooth_factor_average_bound`: the weighted smooth-factor average bound
  `E(d₁) ≤ c^{−deg h₀} (1 − q^{−1/2})^{−2(1−c)} y^{−(1−c)} + e^e y exp(−α d₁ + e e^{α y})`.
* `rankin_smooth_squarefree_tail`: the Rankin tail bound for `y`-smooth squarefree divisors of
  degree `> L`.
* `region_I_II_III_IV_weights_sum`: the deterministic four-region error budget.
* `theorem_1_1_exponent_balancing_asymptotic`: the asymptotic exponent balancing
  `O(m^{−(1−c)/2 + ε})`, specializing to `m^{−1/6 + ε}` at `c = 2/3` and `m^{−1/4 + ε}` at
  `c = 1/2`.
-/

namespace Char2Chowla.Part14

/-! ## S0. Elementary helpers -/

/-- Monotone finite sums along a subset inclusion, for nonnegative summands. -/
private lemma sum_le_sum_of_subset_nonneg {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (h : s ⊆ t) (hf : ∀ x ∈ t, 0 ≤ f x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ t, f x := by
  have h1 : 0 ≤ ∑ x ∈ t \ s, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.sdiff_subset hx)
  have h2 : (∑ x ∈ t \ s, f x) + (∑ x ∈ s, f x) = ∑ x ∈ t, f x := Finset.sum_sdiff h
  linarith

/-- `ln y ≤ ∑_{j=1}^{y} 1/j` for `1 ≤ y`. -/
private lemma harmonic_sum_ge_log (y : ℕ) (hy : 1 ≤ y) :
    Real.log (y : ℝ) ≤ ∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ) := by
  have h1 : Real.log (((y - 1 : ℕ) + 1 : ℕ) : ℝ) ≤ ((harmonic (y - 1) : ℚ) : ℝ) := by
    exact_mod_cast log_add_one_le_harmonic (y - 1)
  have hy' : ((y - 1 : ℕ) + 1 : ℕ) = y := by omega
  rw [hy'] at h1
  have h2 : ((harmonic (y - 1) : ℚ) : ℝ) = ∑ j ∈ Finset.Icc 1 (y - 1), (1 : ℝ) / (j : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [Rat.cast_sum, one_div]
  have hsub : Finset.Icc 1 (y - 1) ⊆ Finset.Icc 1 y := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨hj1, by omega⟩
  have h3 : (∑ j ∈ Finset.Icc 1 (y - 1), (1 : ℝ) / (j : ℝ))
      ≤ ∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ) :=
    sum_le_sum_of_subset_nonneg hsub (fun j _ => by positivity)
  linarith

/-- `∑_{j=1}^{y} 1/j ≤ 1 + ln y` for `1 ≤ y`. -/
private lemma harmonic_sum_le_one_add_log (y : ℕ) :
    (∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ)) ≤ 1 + Real.log (y : ℝ) := by
  have h : ((harmonic y : ℚ) : ℝ) ≤ 1 + Real.log (y : ℝ) := by
    exact_mod_cast harmonic_le_one_add_log y
  have h2 : ((harmonic y : ℚ) : ℝ) = ∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp [Rat.cast_sum, one_div]
  linarith

/-- Reindexing between `Icc 1 y` and `range y` for the logarithmic power series. -/
private lemma icc_pow_sum_eq_range (x : ℝ) (y : ℕ) :
    (∑ j ∈ Finset.Icc 1 y, x ^ j / (j : ℝ))
      = ∑ n ∈ Finset.range y, x ^ (n + 1) / ((n : ℝ) + 1) := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.sum_Icc_succ_top (by omega) (fun j => x ^ j / (j : ℝ)),
      Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The truncated logarithm series is bounded by the full series: for `0 ≤ x < 1`,
`∑_{j=1}^{y} x^j / j ≤ −ln(1 − x)`. -/
private lemma log_series_partial_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (y : ℕ) :
    (∑ j ∈ Finset.Icc 1 y, x ^ j / (j : ℝ)) ≤ -Real.log (1 - x) := by
  have hhas : HasSum (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hx0]; exact hx1)
  have hle : (∑ n ∈ Finset.range y, x ^ (n + 1) / ((n : ℝ) + 1)) ≤ -Real.log (1 - x) := by
    rw [← hhas.tsum_eq]
    exact hhas.summable.sum_le_tsum (Finset.range y) (fun _ _ => by positivity)
  rwa [← icc_pow_sum_eq_range] at hle

/-- Secant bound for the exponential on `[0, 1]`: `e^t ≤ 1 + (e − 1) t`. -/
private lemma exp_le_secant {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + (Real.exp 1 - 1) * t := by
  have h : Real.exp ((1 - t) • (0 : ℝ) + t • (1 : ℝ))
      ≤ (1 - t) • Real.exp 0 + t • Real.exp 1 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) ht0 (by ring)
  simp only [smul_eq_mul, Real.exp_zero, mul_one, mul_zero, zero_add] at h
  linarith

/-! ## S1. The reciprocal prime-polynomial sum -/

/-- Pointwise form of the prime-polynomial lower bound: from
`q^j − 2 q^{j/2} ≤ j · I(j)` one gets `1/j − 2 q^{−j/2}/j ≤ I(j) q^{−j}`. -/
private lemma prime_reciprocal_pointwise {q : ℝ} (hq : 1 ≤ q) {j : ℕ} (hj : 1 ≤ j)
    {I : ℝ} (hI : q ^ (j : ℝ) - 2 * q ^ ((j : ℝ) / 2) ≤ (j : ℝ) * I) :
    (1 : ℝ) / (j : ℝ) - 2 * q ^ (-(j : ℝ) / 2) / (j : ℝ) ≤ I * q ^ (-(j : ℝ)) := by
  have hqpos : 0 < q := by linarith
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hqj : 0 < q ^ (j : ℝ) := Real.rpow_pos_of_pos hqpos _
  have hqj2 : 0 < q ^ ((j : ℝ) / 2) := Real.rpow_pos_of_pos hqpos _
  have hhalf : q ^ ((j : ℝ) / 2) * q ^ ((j : ℝ) / 2) = q ^ (j : ℝ) := by
    rw [← Real.rpow_add hqpos]
    congr 1
    ring
  have hrew1 : (1 : ℝ) / (j : ℝ) - 2 * q ^ (-(j : ℝ) / 2) / (j : ℝ)
      = (q ^ (j : ℝ) - 2 * q ^ ((j : ℝ) / 2)) / ((j : ℝ) * q ^ (j : ℝ)) := by
    rw [show -(j : ℝ) / 2 = -((j : ℝ) / 2) by ring, Real.rpow_neg hqpos.le, ← hhalf]
    field_simp [hjpos.ne', hqj2.ne']
  have hrew2 : I * q ^ (-(j : ℝ)) = ((j : ℝ) * I) / ((j : ℝ) * q ^ (j : ℝ)) := by
    rw [Real.rpow_neg hqpos.le]
    field_simp [hjpos.ne', hqj.ne']
  rw [hrew1, hrew2]
  exact div_le_div_of_nonneg_right hI (by positivity)

/-- **Reciprocal prime-polynomial sum lower bound** (`lem:gen-fn`).

For a real `q ≥ 2`, an integer `y ≥ 1` and an arithmetic prime-count sequence `I(j)` satisfying
`j · I(j) ≥ q^j − 2 q^{j/2}` for `1 ≤ j ≤ y`, the reciprocal sum satisfies
`∑_{j=1}^{y} I(j) q^{−j} ≥ ∑_{j=1}^{y} (1/j − 2 q^{−j/2}/j) ≥ ln y + 2 ln(1 − q^{−1/2})`.

Consequently, using `1 − x ≤ exp(−x)`, for every `c ∈ [0, 1]`,
`exp(−(1−c) ∑_{j=1}^{y} I(j) q^{−j}) ≤ (1 − q^{−1/2})^{−2(1−c)} y^{−(1−c)}`. -/
theorem prime_poly_reciprocal_sum_lower
    (I : ℕ → ℕ) {q : ℝ} (hq : 2 ≤ q) {y : ℕ} (hy : 1 ≤ y) {c : ℝ} (hc : 0 ≤ c ∧ c ≤ 1)
    (hI : ∀ j, 1 ≤ j → j ≤ y →
      q ^ (j : ℝ) - 2 * q ^ ((j : ℝ) / 2) ≤ (j : ℝ) * (I j : ℝ)) :
    (∑ j ∈ Finset.Icc 1 y, ((1 : ℝ) / (j : ℝ) - 2 * q ^ (-(j : ℝ) / 2) / (j : ℝ)))
      ≤ ∑ j ∈ Finset.Icc 1 y, (I j : ℝ) * q ^ (-(j : ℝ))
    ∧ Real.log (y : ℝ) + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ)))
      ≤ ∑ j ∈ Finset.Icc 1 y, ((1 : ℝ) / (j : ℝ) - 2 * q ^ (-(j : ℝ) / 2) / (j : ℝ))
    ∧ Real.exp (-(1 - c) * ∑ j ∈ Finset.Icc 1 y, (I j : ℝ) * q ^ (-(j : ℝ)))
      ≤ (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) * (y : ℝ) ^ (-(1 - c)) := by
  have hq1 : 1 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hsqrt_gt : 1 < q ^ ((1 / 2 : ℝ)) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hx_eq : q ^ (-(1 / 2 : ℝ)) = (q ^ ((1 / 2 : ℝ)))⁻¹ := Real.rpow_neg hqpos.le _
  have hx0 : 0 ≤ q ^ (-(1 / 2 : ℝ)) := by rw [hx_eq]; positivity
  have hx1 : q ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [hx_eq]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt
  have h1m : 0 < 1 - q ^ (-(1 / 2 : ℝ)) := by linarith
  have hA : (∑ j ∈ Finset.Icc 1 y, ((1 : ℝ) / (j : ℝ) - 2 * q ^ (-(j : ℝ) / 2) / (j : ℝ)))
      ≤ ∑ j ∈ Finset.Icc 1 y, (I j : ℝ) * q ^ (-(j : ℝ)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    obtain ⟨hj1, hjy⟩ := Finset.mem_Icc.mp hj
    exact prime_reciprocal_pointwise hq1 hj1 (hI j hj1 hjy)
  have hB : Real.log (y : ℝ) + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ)))
      ≤ ∑ j ∈ Finset.Icc 1 y, ((1 : ℝ) / (j : ℝ) - 2 * q ^ (-(j : ℝ) / 2) / (j : ℝ)) := by
    have hsplit : (∑ j ∈ Finset.Icc 1 y, ((1 : ℝ) / (j : ℝ) - 2 * q ^ (-(j : ℝ) / 2) / (j : ℝ)))
        = (∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ))
          - 2 * (∑ j ∈ Finset.Icc 1 y, q ^ (-(j : ℝ) / 2) / (j : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => by ring
    have hser : (∑ j ∈ Finset.Icc 1 y, q ^ (-(j : ℝ) / 2) / (j : ℝ))
        ≤ -Real.log (1 - q ^ (-(1 / 2 : ℝ))) := by
      have hpow : (∑ j ∈ Finset.Icc 1 y, q ^ (-(j : ℝ) / 2) / (j : ℝ))
          = ∑ j ∈ Finset.Icc 1 y, (q ^ (-(1 / 2 : ℝ))) ^ j / (j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpt : q ^ (-(j : ℝ) / 2) = (q ^ (-(1 / 2 : ℝ))) ^ j := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
          congr 1
          ring
        rw [hpt]
      rw [hpow]
      exact log_series_partial_le _ hx0 hx1 y
    have hharm := harmonic_sum_ge_log y hy
    linarith
  refine ⟨hA, hB, ?_⟩
  set S : ℝ := ∑ j ∈ Finset.Icc 1 y, (I j : ℝ) * q ^ (-(j : ℝ))
  set L : ℝ := Real.log (y : ℝ) + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ)))
  have hLS : L ≤ S := le_trans hB hA
  have hc1c : 0 ≤ 1 - c := by linarith [hc.2]
  have hexp_le : Real.exp (-(1 - c) * S) ≤ Real.exp (-(1 - c) * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hLexp : Real.exp (-(1 - c) * L)
      = (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) * (y : ℝ) ^ (-(1 - c)) := by
    have hrew : -(1 - c) * L = Real.log (y : ℝ) * (-(1 - c))
        + Real.log (1 - q ^ (-(1 / 2 : ℝ))) * (-(2 * (1 - c))) := by
      simp only [L]
      ring
    rw [hrew, Real.exp_add, ← Real.rpow_def_of_pos hypos, ← Real.rpow_def_of_pos h1m, mul_comm]
  rwa [hLexp] at hexp_le

/-! ## S2. Euler-product coefficients and the Rankin tail -/

/-- **Rankin's trick over subsets.** For nonnegative weights `w` on a finite prime set `s` and
`α > 0`, the total weight of the subsets of total degree `> L` is bounded by
`e^{−αL} ∏_{P ∈ s} (1 + w_P e^{α deg P})`. -/
private lemma rankin_subset_tail {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ)
    (w : ι → ℝ) (hw : ∀ P ∈ s, 0 ≤ w P) {α : ℝ} (hα : 0 < α) (L : ℕ) :
    (∑ S ∈ s.powerset.filter (fun S => L < ∑ P ∈ S, deg P), ∏ P ∈ S, w P)
      ≤ Real.exp (-α * (L : ℝ)) * ∏ P ∈ s, (1 + w P * Real.exp (α * (deg P : ℝ))) := by
  have hprod : ∏ P ∈ s, (1 + w P * Real.exp (α * (deg P : ℝ)))
      = ∑ T ∈ s.powerset, (∏ P ∈ T, w P) * Real.exp (α * ((∑ P ∈ T, deg P : ℕ) : ℝ)) := by
    have hcomm : ∏ P ∈ s, (1 + w P * Real.exp (α * (deg P : ℝ)))
        = ∏ P ∈ s, (w P * Real.exp (α * (deg P : ℝ)) + 1) :=
      Finset.prod_congr rfl fun P _ => add_comm _ _
    rw [hcomm, Finset.prod_add (fun P => w P * Real.exp (α * (deg P : ℝ))) (fun _ => (1 : ℝ)) s]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const_one, mul_one, ← Real.exp_sum, ← Finset.mul_sum]
    push_cast
    rfl
  set F := s.powerset.filter (fun S => L < ∑ P ∈ S, deg P)
  have hsub : F ⊆ s.powerset := Finset.filter_subset _ _
  have hnn : ∀ T ∈ s.powerset, 0 ≤ ∏ P ∈ T, w P := by
    intro T hT
    exact Finset.prod_nonneg fun P hP => hw P (Finset.mem_powerset.mp hT hP)
  have hF : (∑ S ∈ F, ∏ P ∈ S, w P)
      ≤ Real.exp (-α * (L : ℝ)) * ∑ T ∈ s.powerset,
          (∏ P ∈ T, w P) * Real.exp (α * ((∑ P ∈ T, deg P : ℕ) : ℝ)) := by
    calc (∑ S ∈ F, ∏ P ∈ S, w P)
        ≤ ∑ S ∈ F, (∏ P ∈ S, w P)
            * (Real.exp (-α * (L : ℝ)) * Real.exp (α * ((∑ P ∈ S, deg P : ℕ) : ℝ))) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hD : L < ∑ P ∈ S, deg P := (Finset.mem_filter.mp hS).2
            have hDR : (L : ℝ) < ((∑ P ∈ S, deg P : ℕ) : ℝ) := by exact_mod_cast hD
            have hexp : 1 ≤ Real.exp (-α * (L : ℝ)) * Real.exp (α * ((∑ P ∈ S, deg P : ℕ) : ℝ)) := by
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith)
            have h0 : 0 ≤ ∏ P ∈ S, w P := hnn S (Finset.mem_filter.mp hS).1
            nlinarith
      _ ≤ ∑ T ∈ s.powerset, (∏ P ∈ T, w P)
            * (Real.exp (-α * (L : ℝ)) * Real.exp (α * ((∑ P ∈ T, deg P : ℕ) : ℝ))) :=
            sum_le_sum_of_subset_nonneg hsub
              (fun T hT => mul_nonneg (hnn T hT) (by positivity))
      _ = Real.exp (-α * (L : ℝ)) * ∑ T ∈ s.powerset,
            (∏ P ∈ T, w P) * Real.exp (α * ((∑ P ∈ T, deg P : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ => by ring
  rw [hprod]
  exact hF

/-- The degree-`j` coefficient sums over `J` are dominated by the subset tail of degree `> L`,
whenever every `j ∈ J` is `> L`. -/
private lemma sum_coeff_le_subset_tail {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (deg : ι → ℕ) (w : ι → ℝ) (hw : ∀ P ∈ s, 0 ≤ w P) (J : Finset ℕ) (L : ℕ)
    (hJ : ∀ j ∈ J, L < j) :
    (∑ j ∈ J, ∑ S ∈ s.powerset.filter (fun S => ∑ P ∈ S, deg P = j), ∏ P ∈ S, w P)
      ≤ ∑ S ∈ s.powerset.filter (fun S => L < ∑ P ∈ S, deg P), ∏ P ∈ S, w P := by
  set F := s.powerset.filter (fun S => L < ∑ P ∈ S, deg P)
  set F' := F.filter (fun S => (∑ P ∈ S, deg P) ∈ J)
  have hfilt : ∀ j ∈ J, F'.filter (fun S => ∑ P ∈ S, deg P = j)
      = s.powerset.filter (fun S => ∑ P ∈ S, deg P = j) := by
    intro j hj
    ext S
    simp only [F', F, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, _⟩, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨⟨h1, by rw [h3]; exact hJ j hj⟩, by rw [h3]; exact hj⟩, h3⟩
  have hfib : (∑ j ∈ J, ∑ S ∈ F'.filter (fun S => ∑ P ∈ S, deg P = j), ∏ P ∈ S, w P)
      = ∑ S ∈ F', ∏ P ∈ S, w P :=
    Finset.sum_fiberwise_of_maps_to (fun S hS => (Finset.mem_filter.mp hS).2)
      (fun S => ∏ P ∈ S, w P)
  have hnn : ∀ S ∈ F, 0 ≤ ∏ P ∈ S, w P := by
    intro S hS
    exact Finset.prod_nonneg fun P hP =>
      hw P (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hP)
  calc (∑ j ∈ J, ∑ S ∈ s.powerset.filter (fun S => ∑ P ∈ S, deg P = j), ∏ P ∈ S, w P)
      = ∑ j ∈ J, ∑ S ∈ F'.filter (fun S => ∑ P ∈ S, deg P = j), ∏ P ∈ S, w P := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hfilt j hj]
    _ = ∑ S ∈ F', ∏ P ∈ S, w P := hfib
    _ ≤ ∑ S ∈ F, ∏ P ∈ S, w P := sum_le_sum_of_subset_nonneg (Finset.filter_subset _ _) hnn

/-- A product of nonnegative factors is monotone in each factor. -/
private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have h0s : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have h1a : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have h1s : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i
        ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right h1a h0s
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left h1s (le_trans h0a h1a)

/-- A product of `1 + x_P` with nonnegative `x_P` is bounded by `exp (∑ x_P)`. -/
private lemma euler_prod_le_exp_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ P ∈ s, 0 ≤ x P) :
    ∏ P ∈ s, (1 + x P) ≤ Real.exp (∑ P ∈ s, x P) := by
  have h1 : ∏ P ∈ s, (1 + x P) ≤ ∏ P ∈ s, Real.exp (x P) := by
    refine prod_le_prod_of_nonneg s _ _ (fun P hP => by linarith [hx P hP]) (fun P _ => ?_)
    have h := Real.add_one_le_exp (x P)
    linarith
  rwa [← Real.exp_sum] at h1

/-- **Degree grouping.** If every `P ∈ s` has `1 ≤ deg P ≤ y` and there are at most `q^j / j`
elements of degree `j`, then `∑_{P ∈ s} q^{−deg P} e^{α deg P} ≤ ∑_{j=1}^{y} e^{α j}/j`. -/
private lemma degree_group_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ)
    {q : ℝ} (hq : 1 ≤ q) (α : ℝ) {y : ℕ}
    (hdeg1 : ∀ P ∈ s, 1 ≤ deg P) (hdegy : ∀ P ∈ s, deg P ≤ y)
    (hcard : ∀ j, 1 ≤ j → j ≤ y →
      ((s.filter (fun P => deg P = j)).card : ℝ) * (j : ℝ) ≤ q ^ (j : ℝ)) :
    (∑ P ∈ s, q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
      ≤ ∑ j ∈ Finset.Icc 1 y, Real.exp (α * (j : ℝ)) / (j : ℝ) := by
  have hmap : ∀ P ∈ s, deg P ∈ Finset.Icc 1 y := fun P hP =>
    Finset.mem_Icc.mpr ⟨hdeg1 P hP, hdegy P hP⟩
  have hfib : (∑ P ∈ s, q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
      = ∑ j ∈ Finset.Icc 1 y, ∑ P ∈ s.filter (fun P => deg P = j),
          q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)) :=
    (Finset.sum_fiberwise_of_maps_to hmap
      (fun P => q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))).symm
  rw [hfib]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hj1, hjy⟩ := Finset.mem_Icc.mp hj
  have hcongr : (∑ P ∈ s.filter (fun P => deg P = j),
        q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
      = ((s.filter (fun P => deg P = j)).card : ℝ) * (q ^ (-(j : ℝ)) * Real.exp (α * (j : ℝ))) := by
    have h1 : (∑ P ∈ s.filter (fun P => deg P = j),
        q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
        = ∑ _P ∈ s.filter (fun P => deg P = j), q ^ (-(j : ℝ)) * Real.exp (α * (j : ℝ)) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.mp hP).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hcongr]
  have hqpos : 0 < q := by linarith
  have hqp : 0 < q ^ (j : ℝ) := Real.rpow_pos_of_pos hqpos _
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hkey : ((s.filter (fun P => deg P = j)).card : ℝ) * q ^ (-(j : ℝ)) ≤ 1 / (j : ℝ) := by
    have hcj : ((s.filter (fun P => deg P = j)).card : ℝ) ≤ q ^ (j : ℝ) / (j : ℝ) := by
      rw [le_div_iff₀ hjpos]
      exact hcard j hj1 hjy
    have hneg : q ^ (-(j : ℝ)) = (q ^ (j : ℝ))⁻¹ := Real.rpow_neg hqpos.le _
    rw [hneg, ← div_eq_mul_inv]
    calc ((s.filter (fun P => deg P = j)).card : ℝ) / q ^ (j : ℝ)
        ≤ (q ^ (j : ℝ) / (j : ℝ)) / q ^ (j : ℝ) := div_le_div_of_nonneg_right hcj hqp.le
      _ = 1 / (j : ℝ) := by field_simp [hqp.ne']
  have hexp_nn : 0 ≤ Real.exp (α * (j : ℝ)) := by positivity
  calc ((s.filter (fun P => deg P = j)).card : ℝ) * (q ^ (-(j : ℝ)) * Real.exp (α * (j : ℝ)))
      = (((s.filter (fun P => deg P = j)).card : ℝ) * q ^ (-(j : ℝ))) * Real.exp (α * (j : ℝ)) := by
          ring
    _ ≤ (1 / (j : ℝ)) * Real.exp (α * (j : ℝ)) := mul_le_mul_of_nonneg_right hkey hexp_nn
    _ = Real.exp (α * (j : ℝ)) / (j : ℝ) := by ring

/-- **Rankin exponential prime-sum bound.**

For `0 < α ≤ 1` and `2 ≤ y`,
`∑_{j=1}^{y} e^{α j}/j ≤ ln y + e + e · e^{α y}`. -/
private lemma rankin_exp_prime_sum_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {y : ℕ}
    (hy : 2 ≤ y) :
    (∑ j ∈ Finset.Icc 1 y, Real.exp (α * (j : ℝ)) / (j : ℝ))
      ≤ Real.log (y : ℝ) + Real.exp 1 + Real.exp 1 * Real.exp (α * (y : ℝ)) := by
  set N : ℕ := ⌊1 / α⌋₊
  set m : ℕ := min N y
  have hN1 : 1 ≤ N := Nat.le_floor ((one_le_div hα0).mpr hα1)
  have hm1 : 1 ≤ m := by omega
  have hmy : m ≤ y := by omega
  have hmN : m ≤ N := by omega
  have hfloor : (N : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
  have hhead : (∑ j ∈ (Finset.Icc 1 y).filter (fun j => j ≤ m),
        Real.exp (α * (j : ℝ)) / (j : ℝ))
      ≤ 1 + Real.log (y : ℝ) + (Real.exp 1 - 1) := by
    have hsub : (Finset.Icc 1 y).filter (fun j => j ≤ m) = Finset.Icc 1 m := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsub]
    have hpt : ∀ j ∈ Finset.Icc 1 m,
        Real.exp (α * (j : ℝ)) / (j : ℝ) ≤ 1 / (j : ℝ) + (Real.exp 1 - 1) * α := by
      intro j hj
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      have hjy : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j ≤ N)
      have hαj : α * (j : ℝ) ≤ 1 := by
        calc α * (j : ℝ) ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left hjy hα0.le
          _ ≤ α * (1 / α) := mul_le_mul_of_nonneg_left hfloor hα0.le
          _ = 1 := mul_one_div_cancel hα0.ne'
      have hexp : Real.exp (α * (j : ℝ)) ≤ 1 + (Real.exp 1 - 1) * (α * (j : ℝ)) :=
        exp_le_secant (by positivity) hαj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hdiv : Real.exp (α * (j : ℝ)) / (j : ℝ)
          ≤ (1 + (Real.exp 1 - 1) * (α * (j : ℝ))) / (j : ℝ) :=
        div_le_div_of_nonneg_right hexp hjpos.le
      have hsimp : (1 + (Real.exp 1 - 1) * (α * (j : ℝ))) / (j : ℝ)
          = 1 / (j : ℝ) + (Real.exp 1 - 1) * α := by
        field_simp
      linarith
    calc (∑ j ∈ Finset.Icc 1 m, Real.exp (α * (j : ℝ)) / (j : ℝ))
        ≤ ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ) + (Real.exp 1 - 1) * α) := Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)) + (m : ℝ) * ((Real.exp 1 - 1) * α) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp
      _ ≤ (1 + Real.log (m : ℝ)) + (m : ℝ) * ((Real.exp 1 - 1) * α) :=
          add_le_add (harmonic_sum_le_one_add_log m) (le_refl _)
      _ ≤ (1 + Real.log (y : ℝ)) + (Real.exp 1 - 1) := by
          have hlogm : Real.log (m : ℝ) ≤ Real.log (y : ℝ) :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmy)
          have hαm : α * (m : ℝ) ≤ 1 := by
            calc α * (m : ℝ) ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left
                  (by exact_mod_cast hmN) hα0.le
              _ ≤ α * (1 / α) := mul_le_mul_of_nonneg_left hfloor hα0.le
              _ = 1 := mul_one_div_cancel hα0.ne'
          have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hprod : (m : ℝ) * ((Real.exp 1 - 1) * α) ≤ Real.exp 1 - 1 := by
            have : (m : ℝ) * ((Real.exp 1 - 1) * α) = (Real.exp 1 - 1) * (α * (m : ℝ)) := by ring
            rw [this]
            calc (Real.exp 1 - 1) * (α * (m : ℝ)) ≤ (Real.exp 1 - 1) * 1 :=
                  mul_le_mul_of_nonneg_left hαm he1
              _ = Real.exp 1 - 1 := mul_one _
          linarith
  have htail : (∑ j ∈ (Finset.Icc 1 y).filter (fun j => ¬ j ≤ m),
        Real.exp (α * (j : ℝ)) / (j : ℝ))
      ≤ Real.exp 1 * Real.exp (α * (y : ℝ)) := by
    have hpt : ∀ j ∈ (Finset.Icc 1 y).filter (fun j => ¬ j ≤ m),
        Real.exp (α * (j : ℝ)) / (j : ℝ) ≤ α * Real.exp (α * (j : ℝ)) := by
      intro j hj
      obtain ⟨hjI, hjnm⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj1, hjy⟩ := Finset.mem_Icc.mp hjI
      have hNj : N + 1 ≤ j := by omega
      have hlt : (1 : ℝ) / α < (j : ℝ) := by
        have h1 : (1 : ℝ) / α < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
        have h2 : (N : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hNj
        linarith
      have hαj : 1 < α * (j : ℝ) := by
        have := (div_lt_iff₀ hα0).mp hlt
        linarith
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hinv : 1 / (j : ℝ) ≤ α := by
        rw [div_le_iff₀ hjpos]
        linarith
      calc Real.exp (α * (j : ℝ)) / (j : ℝ)
          = Real.exp (α * (j : ℝ)) * (1 / (j : ℝ)) := by ring
        _ ≤ Real.exp (α * (j : ℝ)) * α :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = α * Real.exp (α * (j : ℝ)) := by ring
    have hexpα1 : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα0
    have hden : 0 < Real.exp α - 1 := by linarith
    have hnn : (0 : ℝ) ≤ α / (Real.exp α - 1) := by positivity
    calc (∑ j ∈ (Finset.Icc 1 y).filter (fun j => ¬ j ≤ m), Real.exp (α * (j : ℝ)) / (j : ℝ))
        ≤ ∑ j ∈ (Finset.Icc 1 y).filter (fun j => ¬ j ≤ m), α * Real.exp (α * (j : ℝ)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ j ∈ Finset.range (y + 1), α * Real.exp (α * (j : ℝ)) := by
          refine sum_le_sum_of_subset_nonneg (fun j hj => ?_) (fun j _ => by positivity)
          have hjy : j ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
          exact Finset.mem_range.mpr (by omega)
      _ = α * ∑ j ∈ Finset.range (y + 1), (Real.exp α) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : Real.exp (α * (j : ℝ)) = (Real.exp α) ^ j := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          rw [this]
      _ = α * ((Real.exp α) ^ (y + 1) - 1) / (Real.exp α - 1) := by
          rw [geom_sum_eq hexpα1.ne' (y + 1)]
          ring
      _ ≤ α * (Real.exp α) ^ (y + 1) / (Real.exp α - 1) := by
          have heq1 : α * ((Real.exp α) ^ (y + 1) - 1) / (Real.exp α - 1)
              = (α / (Real.exp α - 1)) * ((Real.exp α) ^ (y + 1) - 1) := by ring
          have heq2 : α * (Real.exp α) ^ (y + 1) / (Real.exp α - 1)
              = (α / (Real.exp α - 1)) * (Real.exp α) ^ (y + 1) := by ring
          rw [heq1, heq2]
          exact mul_le_mul_of_nonneg_left (by linarith) hnn
      _ ≤ (Real.exp α) ^ (y + 1) := by
          have hle : α ≤ Real.exp α - 1 := by linarith [Real.add_one_le_exp α]
          have hpos : (0 : ℝ) ≤ (Real.exp α) ^ (y + 1) := by positivity
          have heq : α * (Real.exp α) ^ (y + 1) / (Real.exp α - 1)
              = (Real.exp α) ^ (y + 1) * (α / (Real.exp α - 1)) := by ring
          have hratio : α / (Real.exp α - 1) ≤ 1 := by
            rw [div_le_one hden]
            exact hle
          rw [heq]
          calc (Real.exp α) ^ (y + 1) * (α / (Real.exp α - 1))
              ≤ (Real.exp α) ^ (y + 1) * 1 := mul_le_mul_of_nonneg_left hratio hpos
            _ = (Real.exp α) ^ (y + 1) := mul_one _
      _ = Real.exp (α * ((y : ℝ) + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ = Real.exp α * Real.exp (α * (y : ℝ)) := by
          rw [mul_add, mul_one, Real.exp_add, mul_comm]
      _ ≤ Real.exp 1 * Real.exp (α * (y : ℝ)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hα1) (by positivity)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 y) (fun j => j ≤ m)
    (fun j => Real.exp (α * (j : ℝ)) / (j : ℝ))).symm
  linarith

/-- **Rankin tail bound for the Euler product.** For `q ≥ 1`, `2 ≤ y`, `0 < α ≤ 1` and a prime
set `s` with at most `q^j/j` elements of degree `j`,
`∑_{deg > L} ∏ q^{−deg P} ≤ e^e · y · exp(−α L + e · e^{α y})`. -/
private lemma euler_tail_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ)
    {q α : ℝ} (hq : 1 ≤ q) {y : ℕ} (hy : 2 ≤ y) (hα0 : 0 < α) (hα1 : α ≤ 1) (L : ℕ)
    (hdeg1 : ∀ P ∈ s, 1 ≤ deg P) (hdegy : ∀ P ∈ s, deg P ≤ y)
    (hcard : ∀ j, 1 ≤ j → j ≤ y →
      ((s.filter (fun P => deg P = j)).card : ℝ) * (j : ℝ) ≤ q ^ (j : ℝ)) :
    (∑ S ∈ s.powerset.filter (fun S => L < ∑ P ∈ S, deg P), ∏ P ∈ S, q ^ (-(deg P : ℝ)))
      ≤ Real.exp (Real.exp 1) * (y : ℝ)
        * Real.exp (-α * (L : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
  have hqpos : 0 < q := by linarith
  have hw : ∀ P ∈ s, 0 ≤ q ^ (-(deg P : ℝ)) := fun P _ => Real.rpow_nonneg hqpos.le _
  have h1 := rankin_subset_tail s deg (fun P => q ^ (-(deg P : ℝ))) hw hα0 L
  have h2 : ∏ P ∈ s, (1 + q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
      ≤ Real.exp (∑ P ∈ s, q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ))) :=
    euler_prod_le_exp_sum s _ (fun P _ => by positivity)
  have h3 := degree_group_sum_le s deg hq α hdeg1 hdegy hcard
  have h4 := rankin_exp_prime_sum_bound hα0 hα1 hy
  have hprod_le : ∏ P ∈ s, (1 + q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
      ≤ Real.exp (Real.log (y : ℝ) + Real.exp 1 + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
    refine le_trans h2 ?_
    exact Real.exp_le_exp.mpr (le_trans h3 h4)
  have h5 : Real.exp (-α * (L : ℝ))
      * ∏ P ∈ s, (1 + q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
      ≤ Real.exp (-α * (L : ℝ))
        * Real.exp (Real.log (y : ℝ) + Real.exp 1 + Real.exp 1 * Real.exp (α * (y : ℝ))) :=
    mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hfinal : Real.exp (-α * (L : ℝ))
      * Real.exp (Real.log (y : ℝ) + Real.exp 1 + Real.exp 1 * Real.exp (α * (y : ℝ)))
      = Real.exp (Real.exp 1) * (y : ℝ)
        * Real.exp (-α * (L : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
    have hsplit : -α * (L : ℝ) + (Real.log (y : ℝ) + Real.exp 1 + Real.exp 1 * Real.exp (α * (y : ℝ)))
        = (Real.exp 1 + (-α * (L : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) + Real.log (y : ℝ) := by
      ring
    rw [← Real.exp_add, hsplit, Real.exp_add, Real.exp_add, Real.exp_log hypos]
    ring
  exact le_trans h1 (hfinal ▸ h5)

/-- **Generating-function coefficient identity and Rankin tail** (`lem:gen-fn`).

For a finite truncated power series `B(z) = ∑_{j=0}^{N} b_j z^j` and `d₁ ≤ N`,
`∑_{j=0}^{d₁} b_j = B(1) − ∑_{j > d₁} b_j`.

Moreover, if `|b_j|` is dominated by the `j`-th coefficient of the Euler product
`∏_{deg P ≤ y} (1 + q^{−deg P} z^{deg P})`, then for `0 < α ≤ 1`,
`∑_{j > d₁} |b_j| ≤ e^{−α d₁} ∏_{deg P ≤ y} (1 + e^{α deg P} q^{−deg P})
≤ e^e · y · exp(−α d₁ + e · e^{α y})`. -/
theorem euler_coeff_domination_and_gen_fn_tail
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ) {q : ℝ} (hq : 2 ≤ q)
    {y : ℕ} (hy : 2 ≤ y) (b : ℕ → ℝ) (N d₁ : ℕ) (hd₁ : d₁ ≤ N)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hdeg1 : ∀ P ∈ s, 1 ≤ deg P) (hdegy : ∀ P ∈ s, deg P ≤ y)
    (hcard : ∀ j, 1 ≤ j → j ≤ y →
      ((s.filter (fun P => deg P = j)).card : ℝ) * (j : ℝ) ≤ q ^ (j : ℝ))
    (hdom : ∀ j, |b j| ≤
      ∑ S ∈ s.powerset.filter (fun S => ∑ P ∈ S, deg P = j), ∏ P ∈ S, q ^ (-(deg P : ℝ))) :
    (∑ j ∈ Finset.range (d₁ + 1), b j) =
        (∑ j ∈ Finset.range (N + 1), b j) - ∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), b j
    ∧ (∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), |b j|)
        ≤ Real.exp (-α * (d₁ : ℝ))
          * ∏ P ∈ s, (1 + q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
    ∧ (∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), |b j|)
        ≤ Real.exp (Real.exp 1) * (y : ℝ)
          * Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
  have hq1 : 1 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hident : (∑ j ∈ Finset.range (d₁ + 1), b j) =
      (∑ j ∈ Finset.range (N + 1), b j) - ∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), b j := by
    have h := Finset.sum_range_add_sum_Ico b (by omega : d₁ + 1 ≤ N + 1)
    linarith
  have hw : ∀ P ∈ s, 0 ≤ q ^ (-(deg P : ℝ)) := fun P _ => Real.rpow_nonneg hqpos.le _
  have hcoeff : (∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), |b j|)
      ≤ ∑ S ∈ s.powerset.filter (fun S => d₁ < ∑ P ∈ S, deg P), ∏ P ∈ S, q ^ (-(deg P : ℝ)) := by
    refine le_trans (Finset.sum_le_sum fun j _ => hdom j) ?_
    exact sum_coeff_le_subset_tail s deg _ hw (Finset.Ico (d₁ + 1) (N + 1)) d₁
      (fun j hj => by have := (Finset.mem_Ico.mp hj).1; omega)
  have hrank := rankin_subset_tail s deg (fun P => q ^ (-(deg P : ℝ))) hw hα0 d₁
  have htail := euler_tail_bound s deg hq1 hy hα0 hα1 d₁ hdeg1 hdegy hcard
  refine ⟨hident, le_trans hcoeff hrank, le_trans hcoeff htail⟩

/-! ## S3. The weighted smooth-factor average (Lemma 5.2) -/

/-- **Weighted smooth-factor average bound** (`lem:gen-fn`).

Let `s` be the set of irreducible polynomials of degree at most `y` and `bad ⊆ s` the set of
primes dividing the shift `h₀`, with `deg h₀ = degh0`.  Writing the generating function
`B_{h₀}(z) = ∏_{P ∈ s \ bad} (1 − (1 − c) q^{−deg P} z^{deg P}) = ∑_{j ≤ N} b_j z^j`, the
truncated average `E(d₁) = ∑_{j ≤ d₁} b_j` satisfies

`E(d₁) ≤ c^{−deg h₀} (1 − q^{−1/2})^{−2(1−c)} y^{−(1−c)}
        + e^e · y · exp(−α d₁ + e · e^{α y})`. -/
theorem smooth_factor_average_bound
    {ι : Type*} [DecidableEq ι] (s bad : Finset ι) (deg : ι → ℕ) {q : ℝ} (hq : 2 ≤ q)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {y : ℕ} (hy : 2 ≤ y)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (I : ℕ → ℕ) (degh0 : ℕ) (b : ℕ → ℝ) (N d₁ : ℕ) (hd₁ : d₁ ≤ N)
    (hbad : bad ⊆ s)
    (hdeg1 : ∀ P ∈ s, 1 ≤ deg P) (hdegy : ∀ P ∈ s, deg P ≤ y)
    (hIc : ∀ j, 1 ≤ j → j ≤ y → ((s.filter (fun P => deg P = j)).card : ℝ) = (I j : ℝ))
    (hIlo : ∀ j, 1 ≤ j → j ≤ y →
      q ^ (j : ℝ) - 2 * q ^ ((j : ℝ) / 2) ≤ (j : ℝ) * (I j : ℝ))
    (hIup : ∀ j, 1 ≤ j → j ≤ y → (j : ℝ) * (I j : ℝ) ≤ q ^ (j : ℝ))
    (hbadsum : (∑ P ∈ bad, q ^ (-(deg P : ℝ))) ≤ (degh0 : ℝ))
    (hdom : ∀ j, |b j| ≤
      ∑ S ∈ s.powerset.filter (fun S => ∑ P ∈ S, deg P = j), ∏ P ∈ S, q ^ (-(deg P : ℝ)))
    (hB : (∑ j ∈ Finset.range (N + 1), b j)
      = ∏ P ∈ s \ bad, (1 - (1 - c) * q ^ (-(deg P : ℝ)))) :
    (∑ j ∈ Finset.range (d₁ + 1), b j) ≤
      c ^ (-(degh0 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) * (y : ℝ) ^ (-(1 - c))
        + Real.exp (Real.exp 1) * (y : ℝ)
          * Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
  have hq1 : 1 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hy1 : 1 ≤ y := by omega
  have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hsqrt_gt : 1 < q ^ ((1 / 2 : ℝ)) := Real.one_lt_rpow (by linarith) (by norm_num)
  have hx_eq : q ^ (-(1 / 2 : ℝ)) = (q ^ ((1 / 2 : ℝ)))⁻¹ := Real.rpow_neg hqpos.le _
  have hx1 : q ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [hx_eq]
    exact inv_lt_one_of_one_lt₀ hsqrt_gt
  have h1m : 0 < 1 - q ^ (-(1 / 2 : ℝ)) := by linarith
  have hc1c : 0 ≤ 1 - c := by linarith
  have hcard : ∀ j, 1 ≤ j → j ≤ y →
      ((s.filter (fun P => deg P = j)).card : ℝ) * (j : ℝ) ≤ q ^ (j : ℝ) := by
    intro j hj1 hjy
    rw [hIc j hj1 hjy]
    linarith [hIup j hj1 hjy]
  have htail := (euler_coeff_domination_and_gen_fn_tail s deg hq hy b N d₁ hd₁ hα0 hα1
    hdeg1 hdegy hcard hdom).2.2
  have hident := (euler_coeff_domination_and_gen_fn_tail s deg hq hy b N d₁ hd₁ hα0 hα1
    hdeg1 hdegy hcard hdom).1
  have hneg : -(∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), b j)
      ≤ ∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), |b j| := by
    have h1 : (∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), -b j)
        ≤ ∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), |b j| :=
      Finset.sum_le_sum fun j _ => neg_le_abs (b j)
    rwa [Finset.sum_neg_distrib] at h1
  -- the main term `B_{h₀}(1)`
  have hIcc : (∑ P ∈ s, q ^ (-(deg P : ℝ)))
      = ∑ j ∈ Finset.Icc 1 y, (I j : ℝ) * q ^ (-(j : ℝ)) := by
    have hmap : ∀ P ∈ s, deg P ∈ Finset.Icc 1 y := fun P hP =>
      Finset.mem_Icc.mpr ⟨hdeg1 P hP, hdegy P hP⟩
    have hfib : (∑ P ∈ s, q ^ (-(deg P : ℝ)))
        = ∑ j ∈ Finset.Icc 1 y, ∑ P ∈ s.filter (fun P => deg P = j), q ^ (-(deg P : ℝ)) :=
      (Finset.sum_fiberwise_of_maps_to hmap (fun P => q ^ (-(deg P : ℝ)))).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨hj1, hjy⟩ := Finset.mem_Icc.mp hj
    have h1 : (∑ P ∈ s.filter (fun P => deg P = j), q ^ (-(deg P : ℝ)))
        = ∑ _P ∈ s.filter (fun P => deg P = j), q ^ (-(j : ℝ)) := by
      refine Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.mp hP).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul, hIc j hj1 hjy]
  have hlow := prime_poly_reciprocal_sum_lower I hq hy1 ⟨hc0.le, hc1.le⟩ hIlo
  have hSge : Real.log (y : ℝ) + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ)))
      ≤ ∑ P ∈ s, q ^ (-(deg P : ℝ)) := by
    rw [hIcc]
    exact le_trans hlow.2.1 hlow.1
  have hsdiff : (∑ P ∈ s \ bad, q ^ (-(deg P : ℝ))) + (∑ P ∈ bad, q ^ (-(deg P : ℝ)))
      = ∑ P ∈ s, q ^ (-(deg P : ℝ)) := Finset.sum_sdiff hbad
  have hSb : Real.log (y : ℝ) + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ))) - (degh0 : ℝ)
      ≤ ∑ P ∈ s \ bad, q ^ (-(deg P : ℝ)) := by linarith
  have hfac_nn : ∀ P ∈ s \ bad, 0 ≤ 1 - (1 - c) * q ^ (-(deg P : ℝ)) := by
    intro P hP
    have hqp : q ^ (-(deg P : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg hqpos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hq1 (by positivity))
    have hmul : (1 - c) * q ^ (-(deg P : ℝ)) ≤ 1 := by nlinarith
    linarith
  have hprod : (∏ P ∈ s \ bad, (1 - (1 - c) * q ^ (-(deg P : ℝ))))
      ≤ Real.exp (-(1 - c) * ∑ P ∈ s \ bad, q ^ (-(deg P : ℝ))) := by
    have h1 : (∏ P ∈ s \ bad, (1 - (1 - c) * q ^ (-(deg P : ℝ))))
        ≤ ∏ P ∈ s \ bad, Real.exp (-(1 - c) * q ^ (-(deg P : ℝ))) := by
      refine prod_le_prod_of_nonneg _ _ _ hfac_nn fun P _ => ?_
      have h := Real.add_one_le_exp (-(1 - c) * q ^ (-(deg P : ℝ)))
      linarith
    rw [← Real.exp_sum] at h1
    have h2 : (∑ P ∈ s \ bad, -(1 - c) * q ^ (-(deg P : ℝ)))
        = -(1 - c) * ∑ P ∈ s \ bad, q ^ (-(deg P : ℝ)) := by
      rw [Finset.mul_sum]
    rwa [h2] at h1
  have hexp_le : Real.exp (-(1 - c) * ∑ P ∈ s \ bad, q ^ (-(deg P : ℝ)))
      ≤ Real.exp (-(1 - c) * (Real.log (y : ℝ)
          + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ))) - (degh0 : ℝ))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hSb (by linarith))
  have hval : Real.exp (-(1 - c) * (Real.log (y : ℝ)
        + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ))) - (degh0 : ℝ)))
      = (y : ℝ) ^ (-(1 - c)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c)))
        * Real.exp ((1 - c) * (degh0 : ℝ)) := by
    have hrew : -(1 - c) * (Real.log (y : ℝ)
          + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ))) - (degh0 : ℝ))
        = (Real.log (y : ℝ) * (-(1 - c))
            + Real.log (1 - q ^ (-(1 / 2 : ℝ))) * (-(2 * (1 - c))))
          + (1 - c) * (degh0 : ℝ) := by ring
    rw [hrew, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hypos,
      ← Real.rpow_def_of_pos h1m]
  have hcd : Real.exp ((1 - c) * (degh0 : ℝ)) ≤ c ^ (-(degh0 : ℝ)) := by
    have hlog : 1 - c ≤ -Real.log c := by linarith [Real.log_le_sub_one_of_pos hc0]
    have hmul : (1 - c) * (degh0 : ℝ) ≤ Real.log c * (-(degh0 : ℝ)) := by
      have h1 : (1 - c) * (degh0 : ℝ) ≤ (-Real.log c) * (degh0 : ℝ) :=
        mul_le_mul_of_nonneg_right hlog (by positivity)
      have h2 : (-Real.log c) * (degh0 : ℝ) = Real.log c * (-(degh0 : ℝ)) := by ring
      linarith
    calc Real.exp ((1 - c) * (degh0 : ℝ))
        ≤ Real.exp (Real.log c * (-(degh0 : ℝ))) := Real.exp_le_exp.mpr hmul
      _ = c ^ (-(degh0 : ℝ)) := (Real.rpow_def_of_pos hc0 _).symm
  have hB1 : (∑ j ∈ Finset.range (N + 1), b j)
      ≤ c ^ (-(degh0 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) * (y : ℝ) ^ (-(1 - c)) := by
    rw [hB]
    calc (∏ P ∈ s \ bad, (1 - (1 - c) * q ^ (-(deg P : ℝ))))
        ≤ Real.exp (-(1 - c) * ∑ P ∈ s \ bad, q ^ (-(deg P : ℝ))) := hprod
      _ ≤ Real.exp (-(1 - c) * (Real.log (y : ℝ)
            + 2 * Real.log (1 - q ^ (-(1 / 2 : ℝ))) - (degh0 : ℝ))) := hexp_le
      _ = (y : ℝ) ^ (-(1 - c)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c)))
            * Real.exp ((1 - c) * (degh0 : ℝ)) := hval
      _ ≤ (y : ℝ) ^ (-(1 - c)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c)))
            * c ^ (-(degh0 : ℝ)) := mul_le_mul_of_nonneg_left hcd (by positivity)
      _ = c ^ (-(degh0 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c)))
            * (y : ℝ) ^ (-(1 - c)) := by ring
  calc (∑ j ∈ Finset.range (d₁ + 1), b j)
      = (∑ j ∈ Finset.range (N + 1), b j) - ∑ j ∈ Finset.Ico (d₁ + 1) (N + 1), b j := hident
    _ ≤ c ^ (-(degh0 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) * (y : ℝ) ^ (-(1 - c))
          + Real.exp (Real.exp 1) * (y : ℝ)
            * Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
        linarith

/-! ## S4. The Rankin tail for smooth squarefree divisors (Lemma 5.3) -/

/-- **Rankin tail bound for smooth squarefree degree** (`lem:rankin-tail`).

For `q ≥ 2`, `y ≥ 2`, `0 < α ≤ 1` and `L ≥ 0`, the total weight of the `y`-smooth squarefree
divisors of degree `> L` satisfies

`∑_{deg D > L} q^{−deg D} ≤ e^{−αL} ∏_{deg P ≤ y} (1 + e^{α deg P} q^{−deg P})
                     ≤ e^e · y · exp(−αL + e · e^{α y})`. -/
theorem rankin_smooth_squarefree_tail
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ) {q : ℝ} (hq : 2 ≤ q)
    {y : ℕ} (hy : 2 ≤ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (L : ℕ)
    (hdeg1 : ∀ P ∈ s, 1 ≤ deg P) (hdegy : ∀ P ∈ s, deg P ≤ y)
    (hcard : ∀ j, 1 ≤ j → j ≤ y →
      ((s.filter (fun P => deg P = j)).card : ℝ) * (j : ℝ) ≤ q ^ (j : ℝ)) :
    (∑ S ∈ s.powerset.filter (fun S => L < ∑ P ∈ S, deg P), ∏ P ∈ S, q ^ (-(deg P : ℝ)))
      ≤ Real.exp (-α * (L : ℝ))
        * ∏ P ∈ s, (1 + q ^ (-(deg P : ℝ)) * Real.exp (α * (deg P : ℝ)))
    ∧ (∑ S ∈ s.powerset.filter (fun S => L < ∑ P ∈ S, deg P), ∏ P ∈ S, q ^ (-(deg P : ℝ)))
      ≤ Real.exp (Real.exp 1) * (y : ℝ)
        * Real.exp (-α * (L : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
  have hq1 : 1 ≤ q := by linarith
  have hqpos : 0 < q := by linarith
  have hw : ∀ P ∈ s, 0 ≤ q ^ (-(deg P : ℝ)) := fun P _ => Real.rpow_nonneg hqpos.le _
  exact ⟨rankin_subset_tail s deg _ hw hα0 L,
    euler_tail_bound s deg hq1 hy hα0 hα1 L hdeg1 hdegy hcard⟩

/-! ## S5. The four-region deterministic budget -/

/-- A geometric sum with ratio `0 ≤ r < 1` is bounded by `(1 − r)⁻¹`. -/
private lemma geom_range_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq (by linarith : r ≠ 1) n]
  have h1 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
    have hne : r - 1 ≠ 0 := by linarith
    have hne2 : 1 - r ≠ 0 := by linarith
    field_simp [hne, hne2]
    ring
  rw [h1]
  have h2 : 1 - r ^ n ≤ 1 := by
    have : 0 ≤ r ^ n := pow_nonneg hr0 n
    linarith
  have h3 : (1 - r ^ n) / (1 - r) ≤ 1 / (1 - r) :=
    div_le_div_of_nonneg_right h2 (by linarith : 0 ≤ 1 - r)
  rwa [one_div] at h3

/-- `log u ≤ 2 √u` for `u > 0`. -/
private lemma log_le_two_sqrt {u : ℝ} (hu : 0 < u) : Real.log u ≤ 2 * Real.sqrt u := by
  have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have h1 : Real.log (Real.sqrt u) ≤ Real.sqrt u - 1 := Real.log_le_sub_one_of_pos hsqrt
  have h2 : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt hu.le
  linarith

/-- Factorization of a double sum of products. -/
private lemma sum_sum_mul {α β : Type*} (s : Finset α) (t : Finset β) (f : α → ℝ) (g : β → ℝ)
    (c : ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, f a * g b * c) = ((∑ a ∈ s, f a) * (∑ b ∈ t, g b)) * c := by
  have h1 : ∀ a, (∑ b ∈ t, f a * g b * c) = (f a * c) * ∑ b ∈ t, g b := by
    intro a
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  calc (∑ a ∈ s, ∑ b ∈ t, f a * g b * c)
      = ∑ a ∈ s, (f a * c) * ∑ b ∈ t, g b := Finset.sum_congr rfl fun a _ => h1 a
    _ = (∑ a ∈ s, f a * c) * (∑ b ∈ t, g b) := (Finset.sum_mul s _ _).symm
    _ = ((∑ a ∈ s, f a) * c) * (∑ b ∈ t, g b) := by rw [← Finset.sum_mul]
    _ = ((∑ a ∈ s, f a) * (∑ b ∈ t, g b)) * c := by ring

/-- Explicit threshold beyond which the Region III tail `e^e m exp(−0.49 R log R + e R)`,
with `R = ε₀ log m`, is at most `m⁻¹`. -/
private noncomputable def regionIIICutoff (ε₀ : ℝ) : ℝ :=
  max (Real.exp 1)
    (Real.exp (Real.exp ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀))

/-- Explicit threshold beyond which the exponent balancing of Theorem 1.1 applies. -/
private noncomputable def balancingCutoff (c ε ε₀ : ℝ) : ℝ :=
  max 16 (max (Real.exp (1 / ε₀)) (Real.exp ((2 * (1 - c) / ε) ^ 2)))

/-- **The four-region deterministic budget** (`thm:full-binary`, Regions I–IV).

* **Region I.** With `K₀ = ⌈2 log m / log q⌉`, `q^{−K₀} ≤ m^{−2}`.
* **Region II.** Summing `q^{−h/2}` over `h > h^*` gives `≤ (1 − q^{−1/2})^{−1} q^{−h^*/2}`.
* **Region III.** With `L_k = m/2 − k`, `R`, `y` and `α` satisfying `α y = log R`, `y ≤ m/R`
  and `α k ≤ R log R / 100`, the Rankin tail `e^e y exp(−α L_k + e e^{α y})` is at most
  `e^e m exp(−0.49 R log R + e R)`; with `R = ε₀ log m` the latter is `≤ m^{−1}` for all
  `m ≥ regionIIICutoff ε₀`.
* **Region IV.** Summing the net weight `q^{−2k + h/2} · 4^R · A` over `1 ≤ k ≤ K` and
  `0 ≤ h ≤ h^*` gives `≤ (1 − q^{−1/2})^{−1} (1 − q^{−2})^{−1} q^{h^*/2} 4^R A`.

The last conjunct records the Plancherel normalization `q^{d+h} q^{d−h} / q^{2m} = q^{−2k}`
for `d = m − k`, i.e. the identical cancellation of the factors `q^{+h}` and `q^{−h}`. -/
theorem region_I_II_III_IV_weights_sum {q : ℝ} (hq : 1 < q) :
    (∀ {m : ℝ}, 0 < m → q ^ (-(⌈2 * Real.log m / Real.log q⌉₊ : ℝ)) ≤ m ^ (-(2 : ℝ)))
    ∧ (∀ (hstar n : ℕ),
        (∑ h ∈ Finset.Ico (hstar + 1) (hstar + 1 + n), q ^ (-(h : ℝ) / 2))
          ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * q ^ (-(hstar : ℝ) / 2))
    ∧ (∀ {m R α : ℝ} {y k : ℕ}, 0 < m → 1 ≤ R → 1 ≤ y → α * (y : ℝ) = Real.log R →
        (y : ℝ) ≤ m / R → α * (k : ℝ) ≤ R * Real.log R / 100 →
        Real.exp (Real.exp 1) * (y : ℝ)
          * Real.exp (-α * (m / 2 - (k : ℝ)) + Real.exp 1 * Real.exp (α * (y : ℝ)))
          ≤ Real.exp (Real.exp 1) * m
            * Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R))
    ∧ (∀ {ε₀ : ℝ}, 0 < ε₀ → ∀ m : ℝ, regionIIICutoff ε₀ ≤ m →
        Real.exp (Real.exp 1) * m
          * Real.exp (-(49 / 100 : ℝ) * (ε₀ * Real.log m) * Real.log (ε₀ * Real.log m)
              + Real.exp 1 * (ε₀ * Real.log m)) ≤ m⁻¹)
    ∧ (∀ (K hstar : ℕ) {R A : ℝ}, 0 ≤ A →
        (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            q ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) * (4 : ℝ) ^ R * A)
          ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * q ^ ((hstar : ℝ) / 2)
              * (4 : ℝ) ^ R * A)
    ∧ (∀ {m k h : ℕ}, 1 ≤ k → k ≤ m → h ≤ m - k →
        (q : ℝ) ^ ((m - k) + h) * (q : ℝ) ^ ((m - k) - h) / (q : ℝ) ^ (2 * m)
          = q ^ (-(2 * (k : ℝ)))) := by
  have hqpos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  set r : ℝ := q ^ (-(1 / 2 : ℝ))
  set r2 : ℝ := q ^ (-(2 : ℝ))
  have hr_eq : r = (q ^ ((1 / 2 : ℝ)))⁻¹ := Real.rpow_neg hqpos.le _
  have hr0 : 0 ≤ r := by rw [hr_eq]; positivity
  have hr1 : r < 1 := by
    rw [hr_eq]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq (by norm_num))
  have hr2_eq : r2 = (q ^ (2 : ℝ))⁻¹ := Real.rpow_neg hqpos.le _
  have hr2_0 : 0 ≤ r2 := by rw [hr2_eq]; positivity
  have hr2_1 : r2 < 1 := by
    rw [hr2_eq]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq (by norm_num))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Region I
    intro m hm
    set K : ℕ := ⌈2 * Real.log m / Real.log q⌉₊
    have hK : 2 * Real.log m / Real.log q ≤ (K : ℝ) := Nat.le_ceil _
    have hmul : 2 * Real.log m ≤ (K : ℝ) * Real.log q := (div_le_iff₀ hlogq).mp hK
    have hm2 : m ^ (2 : ℝ) ≤ q ^ (K : ℝ) := by
      rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos hqpos]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.rpow_neg hqpos.le, Real.rpow_neg hm.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hm _) hm2
  · -- Region II
    intro hstar n
    have hre : (∑ h ∈ Finset.Ico (hstar + 1) (hstar + 1 + n), q ^ (-(h : ℝ) / 2))
        = ∑ k ∈ Finset.range n, q ^ (-((k + (hstar + 1) : ℕ) : ℝ) / 2) := by
      have h1 := (Finset.sum_Ico_add' (fun h : ℕ => q ^ (-(h : ℝ) / 2)) 0 n (hstar + 1)).symm
      have h2 : Finset.Ico (0 + (hstar + 1)) (n + (hstar + 1))
          = Finset.Ico (hstar + 1) (hstar + 1 + n) := by
        ext x
        simp only [Finset.mem_Ico]
        omega
      rw [h2] at h1
      rw [Finset.range_eq_Ico]
      exact h1
    rw [hre]
    have hpt : ∀ k : ℕ, q ^ (-((k + (hstar + 1) : ℕ) : ℝ) / 2)
        = q ^ (-(hstar : ℝ) / 2) * r ^ (k + 1) := by
      intro k
      have hexp : -((k + (hstar + 1) : ℕ) : ℝ) / 2
          = -(hstar : ℝ) / 2 + (-(1 / 2 : ℝ)) * ((k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp, Real.rpow_add hqpos, Real.rpow_mul hqpos.le, Real.rpow_natCast]
    have hsum : (∑ k ∈ Finset.range n, q ^ (-((k + (hstar + 1) : ℕ) : ℝ) / 2))
        = q ^ (-(hstar : ℝ) / 2) * (r * ∑ k ∈ Finset.range n, r ^ k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hpt k, pow_succ]
      ring
    rw [hsum]
    have hgeo : (∑ k ∈ Finset.range n, r ^ k) ≤ (1 - r)⁻¹ := geom_range_sum_le hr0 hr1 n
    calc q ^ (-(hstar : ℝ) / 2) * (r * ∑ k ∈ Finset.range n, r ^ k)
        ≤ q ^ (-(hstar : ℝ) / 2) * (r * (1 - r)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hqpos.le _)
            exact mul_le_mul_of_nonneg_left hgeo hr0
      _ ≤ q ^ (-(hstar : ℝ) / 2) * (1 * (1 - r)⁻¹) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hqpos.le _)
            exact mul_le_mul_of_nonneg_right (by linarith : r ≤ 1) (by positivity)
      _ = (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * q ^ (-(hstar : ℝ) / 2) := by ring
  · -- Region III, algebraic reduction
    intro m R α y k hm hR1 hy1 hαy hyR hαk
    have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
    have hRpos : 0 < R := by linarith
    have hRy0 : (y : ℝ) * R ≤ m := (le_div_iff₀ hRpos).mp hyR
    have hRy : R * (y : ℝ) ≤ m := by rw [mul_comm]; exact hRy0
    have hym : (y : ℝ) ≤ m := by
      have : (y : ℝ) ≤ R * (y : ℝ) := by nlinarith
      linarith
    have hαeq : α = Real.log R / (y : ℝ) := by
      rw [eq_div_iff hypos.ne']
      linarith
    have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg hR1
    have hαm : R * Real.log R / 2 ≤ α * (m / 2) := by
      rw [hαeq]
      have h1 : (Real.log R / (y : ℝ)) * (m / 2) = Real.log R * (m / (2 * (y : ℝ))) := by ring
      have h2 : R * Real.log R / 2 = Real.log R * (R / 2) := by ring
      rw [h1, h2]
      refine mul_le_mul_of_nonneg_left ?_ hlogR0
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hexp_y : Real.exp (α * (y : ℝ)) = R := by
      rw [hαy, Real.exp_log hRpos]
    have hexp_le : -α * (m / 2 - (k : ℝ)) + Real.exp 1 * Real.exp (α * (y : ℝ))
        ≤ -(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R := by
      rw [hexp_y]
      have h5 : (49 / 100 : ℝ) * R * Real.log R ≤ α * (m / 2 - (k : ℝ)) := by
        have h6 : α * (m / 2 - (k : ℝ)) = α * (m / 2) - α * (k : ℝ) := by ring
        rw [h6]
        linarith
      linarith
    have hfinal : Real.exp (Real.exp 1) * (y : ℝ)
        * Real.exp (-α * (m / 2 - (k : ℝ)) + Real.exp 1 * Real.exp (α * (y : ℝ)))
        ≤ Real.exp (Real.exp 1) * m
          * Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hym (by positivity))
        (Real.exp_le_exp.mpr hexp_le) (by positivity) (by positivity)
    exact hfinal
  · -- Region III, asymptotic `O(m^{-1})`
    intro ε₀ hε₀ m hm
    set T : ℝ := (2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)
    have hexp1 : Real.exp 1 ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : 2 ≤ m := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hmpos : 0 < m := by linarith
    have hlogm1 : 1 ≤ Real.log m := by
      have h := Real.log_le_log (by positivity) hexp1
      rwa [Real.log_exp] at h
    have hm_exp : Real.exp (Real.exp T / ε₀) ≤ m := le_trans (le_max_right _ _) hm
    have hlog_ge : Real.exp T / ε₀ ≤ Real.log m := by
      have h := Real.log_le_log (by positivity) hm_exp
      rwa [Real.log_exp] at h
    set R : ℝ := ε₀ * Real.log m
    have hR_ge : Real.exp T ≤ R := by
      have h := (div_le_iff₀ hε₀).mp hlog_ge
      linarith
    have hlogR : T ≤ Real.log R := by
      have h := Real.log_le_log (by positivity) hR_ge
      rwa [Real.log_exp] at h
    have hRpos : 0 < R := by
      have : 0 < Real.exp T := by positivity
      linarith
    have hmain : 2 * Real.log m + Real.exp 1 * R + Real.exp 1
        ≤ (49 / 100 : ℝ) * R * Real.log R := by
      have h1 : (49 / 100 : ℝ) * R * T ≤ (49 / 100 : ℝ) * R * Real.log R := by
        have : 0 ≤ (49 / 100 : ℝ) * R := by positivity
        nlinarith
      have h2 : (49 / 100 : ℝ) * R * T = (2 + Real.exp 1 * ε₀ + Real.exp 1) * Real.log m := by
        simp only [T, R]
        field_simp [hε₀.ne']
      have h3 : (2 + Real.exp 1 * ε₀ + Real.exp 1) * Real.log m
          = 2 * Real.log m + Real.exp 1 * R + Real.exp 1 * Real.log m := by
        simp only [R]
        ring
      have h4 : Real.exp 1 ≤ Real.exp 1 * Real.log m := by
        have h4' := mul_le_mul_of_nonneg_left hlogm1 (Real.exp_pos 1).le
        linarith
      linarith
    have hrew : Real.exp (Real.exp 1) * m
        * Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R)
        = Real.exp (Real.exp 1 + Real.log m
            + (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R)) := by
      calc Real.exp (Real.exp 1) * m
            * Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R)
          = Real.exp (Real.exp 1) * Real.exp (Real.log m)
              * Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) := by
              rw [Real.exp_log hmpos]
        _ = Real.exp (Real.exp 1 + Real.log m
              + (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R)) := by
              rw [← Real.exp_add, ← Real.exp_add]
    rw [hrew]
    have hexp_le : Real.exp 1 + Real.log m
        + (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) ≤ -Real.log m := by linarith
    calc Real.exp (Real.exp 1 + Real.log m
            + (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R))
        ≤ Real.exp (-Real.log m) := Real.exp_le_exp.mpr hexp_le
      _ = m⁻¹ := by rw [Real.exp_neg, Real.exp_log hmpos]
  · -- Region IV
    intro K hstar R A hA
    have hpt : ∀ h ∈ Finset.range (hstar + 1),
        q ^ ((h : ℝ) / 2) = q ^ ((hstar : ℝ) / 2) * r ^ (hstar - h) := by
      intro h hh
      have hle : h ≤ hstar := by
        have := Finset.mem_range.mp hh
        omega
      have hcast : ((hstar - h : ℕ) : ℝ) = (hstar : ℝ) - (h : ℝ) := Nat.cast_sub hle
      have hrpow : r ^ (hstar - h) = q ^ (-(1 / 2 : ℝ) * ((hstar - h : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
      rw [hrpow, ← Real.rpow_add hqpos]
      congr 1
      rw [hcast]
      ring
    have hsumh : (∑ h ∈ Finset.range (hstar + 1), q ^ ((h : ℝ) / 2))
        ≤ q ^ ((hstar : ℝ) / 2) * (1 - r)⁻¹ := by
      have h1 : (∑ h ∈ Finset.range (hstar + 1), q ^ ((h : ℝ) / 2))
          = q ^ ((hstar : ℝ) / 2) * ∑ h ∈ Finset.range (hstar + 1), r ^ (hstar - h) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h hh => hpt h hh
      rw [h1]
      have hrefl : (∑ h ∈ Finset.range (hstar + 1), r ^ (hstar - h))
          = ∑ j ∈ Finset.range (hstar + 1), r ^ j := by
        have h2 := Finset.sum_range_reflect (fun j => r ^ j) (hstar + 1)
        simpa [Nat.add_sub_cancel] using h2
      rw [hrefl]
      exact mul_le_mul_of_nonneg_left (geom_range_sum_le hr0 hr1 (hstar + 1))
        (Real.rpow_nonneg hqpos.le _)
    have hsumk : (∑ k ∈ Finset.Icc 1 K, q ^ (-(2 * (k : ℝ)))) ≤ (1 - r2)⁻¹ := by
      have hsub : Finset.Icc 1 K ⊆ Finset.range (K + 1) := by
        intro k hk
        have := (Finset.mem_Icc.mp hk).2
        exact Finset.mem_range.mpr (by omega)
      calc (∑ k ∈ Finset.Icc 1 K, q ^ (-(2 * (k : ℝ))))
          = ∑ k ∈ Finset.Icc 1 K, r2 ^ k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
              congr 1
              ring
        _ ≤ ∑ k ∈ Finset.range (K + 1), r2 ^ k :=
              sum_le_sum_of_subset_nonneg hsub (fun k _ => pow_nonneg hr2_0 k)
        _ ≤ (1 - r2)⁻¹ := geom_range_sum_le hr2_0 hr2_1 (K + 1)
    have hcongr : (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          q ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) * (4 : ℝ) ^ R * A)
        = ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          q ^ (-(2 * (k : ℝ))) * q ^ ((h : ℝ) / 2) * ((4 : ℝ) ^ R * A) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
      rw [Real.rpow_add hqpos]
      ring
    rw [hcongr, sum_sum_mul]
    calc ((∑ k ∈ Finset.Icc 1 K, q ^ (-(2 * (k : ℝ))))
            * (∑ h ∈ Finset.range (hstar + 1), q ^ ((h : ℝ) / 2))) * ((4 : ℝ) ^ R * A)
        ≤ ((1 - r2)⁻¹ * (q ^ ((hstar : ℝ) / 2) * (1 - r)⁻¹)) * ((4 : ℝ) ^ R * A) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hsumk hsumh
            (Finset.sum_nonneg fun k _ => Real.rpow_nonneg hqpos.le _) (by positivity)
      _ = (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * q ^ ((hstar : ℝ) / 2)
            * (4 : ℝ) ^ R * A := by ring
  · -- Plancherel normalization `q^{d+h} q^{d-h} / q^{2m} = q^{-2k}`
    intro m k h _ hkm hhm
    have h1 : ((m - k) + h) + ((m - k) - h) = 2 * (m - k) := by omega
    have h2 : (q : ℝ) ^ ((m - k) + h) * (q : ℝ) ^ ((m - k) - h) = (q : ℝ) ^ (2 * (m - k)) := by
      rw [← pow_add, h1]
    rw [h2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hqpos]
    congr 1
    push_cast
    rw [Nat.cast_sub hkm]
    ring

/-! ## S6. Theorem 1.1: the asymptotic exponent balancing -/

/-- **Region II / Region IV balancing.** With `X = ((1 − c) log y − R log 4)/log q`,
`h^* = ⌊X⌋` and `0 ≤ X`, both `q^{−h^*/2}` and `q^{h^*/2} 4^R y^{−(1−c)}` are bounded by
`q^{1/2} 4^{R/2} y^{−(1−c)/2}`. -/
private lemma balancing_region_bounds
    {c q R : ℝ} {y hstar : ℕ} (hq : 1 < q) (hy_pos : 0 < (y : ℝ))
    (hstar_eq : hstar = ⌊((1 - c) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q⌋₊)
    (hX0 : 0 ≤ ((1 - c) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q) :
    q ^ (-(hstar : ℝ) / 2)
      ≤ q ^ ((1 / 2 : ℝ)) * (4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2)
    ∧ q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (y : ℝ) ^ (-(1 - c))
      ≤ q ^ ((1 / 2 : ℝ)) * (4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2) := by
  have hqpos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  set X : ℝ := ((1 - c) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q
  have hX0' : 0 ≤ X := hX0
  have hfloor : hstar = ⌊X⌋₊ := hstar_eq
  have hX_le : (hstar : ℝ) ≤ X := by rw [hfloor]; exact Nat.floor_le hX0'
  have hX_lt : X < (hstar : ℝ) + 1 := by rw [hfloor]; exact Nat.lt_floor_add_one X
  have hX1 : Real.log q * (X / 2)
      = Real.log (y : ℝ) * ((1 - c) / 2) + Real.log 4 * (-(R / 2)) := by
    simp only [X]
    field_simp [hlogq.ne']
    ring
  have hqX : q ^ (X / 2) = (y : ℝ) ^ ((1 - c) / 2) * (4 : ℝ) ^ (-(R / 2)) := by
    rw [Real.rpow_def_of_pos hqpos, hX1, Real.exp_add, ← Real.rpow_def_of_pos hy_pos,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hX2 : Real.log q * (-X / 2)
      = Real.log (y : ℝ) * (-(1 - c) / 2) + Real.log 4 * (R / 2) := by
    simp only [X]
    field_simp [hlogq.ne']
    ring
  have hqXn : q ^ (-X / 2) = (y : ℝ) ^ (-(1 - c) / 2) * (4 : ℝ) ^ (R / 2) := by
    rw [Real.rpow_def_of_pos hqpos, hX2, Real.exp_add, ← Real.rpow_def_of_pos hy_pos,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine ⟨?_, ?_⟩
  · calc q ^ (-(hstar : ℝ) / 2)
        ≤ q ^ ((1 - X) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = q ^ ((1 / 2 : ℝ)) * q ^ (-X / 2) := by
            rw [show (1 - X) / 2 = (1 / 2 : ℝ) + (-X / 2) by ring, Real.rpow_add hqpos]
      _ = q ^ ((1 / 2 : ℝ)) * ((y : ℝ) ^ (-(1 - c) / 2) * (4 : ℝ) ^ (R / 2)) := by rw [hqXn]
      _ = q ^ ((1 / 2 : ℝ)) * (4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2) := by ring
  · have hstep : q ^ ((hstar : ℝ) / 2)
        ≤ q ^ ((1 / 2 : ℝ)) * ((y : ℝ) ^ ((1 - c) / 2) * (4 : ℝ) ^ (-(R / 2))) := by
      calc q ^ ((hstar : ℝ) / 2)
          ≤ q ^ ((X + 1) / 2) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = q ^ ((1 / 2 : ℝ)) * q ^ (X / 2) := by
              rw [show (X + 1) / 2 = (1 / 2 : ℝ) + X / 2 by ring, Real.rpow_add hqpos]
        _ = q ^ ((1 / 2 : ℝ)) * ((y : ℝ) ^ ((1 - c) / 2) * (4 : ℝ) ^ (-(R / 2))) := by rw [hqX]
    calc q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (y : ℝ) ^ (-(1 - c))
        ≤ (q ^ ((1 / 2 : ℝ)) * ((y : ℝ) ^ ((1 - c) / 2) * (4 : ℝ) ^ (-(R / 2))))
            * (4 : ℝ) ^ R * (y : ℝ) ^ (-(1 - c)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg (by norm_num) _))
            (Real.rpow_nonneg hy_pos.le _)
      _ = q ^ ((1 / 2 : ℝ)) * ((4 : ℝ) ^ (-(R / 2)) * (4 : ℝ) ^ R)
            * ((y : ℝ) ^ ((1 - c) / 2) * (y : ℝ) ^ (-(1 - c))) := by ring
      _ = q ^ ((1 / 2 : ℝ)) * (4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2) := by
            have h4 : (4 : ℝ) ^ (-(R / 2)) * (4 : ℝ) ^ R = (4 : ℝ) ^ (R / 2) := by
              rw [← Real.rpow_add (by norm_num)]
              congr 1
              ring
            have hy2 : (y : ℝ) ^ ((1 - c) / 2) * (y : ℝ) ^ (-(1 - c))
                = (y : ℝ) ^ (-(1 - c) / 2) := by
              rw [← Real.rpow_add hy_pos]
              congr 1
              ring
            rw [h4, hy2]

/-- `4^{R/2} ≤ m^{ε/2}` for `R = ε₀ log m` and `ε₀ log 4 ≤ ε`. -/
private lemma four_pow_le_m_pow {m ε ε₀ : ℝ} (hmpos : 0 < m) (hlogm : 0 < Real.log m)
    (hε₀ε : ε₀ * Real.log 4 ≤ ε) :
    (4 : ℝ) ^ ((ε₀ * Real.log m) / 2) ≤ m ^ (ε / 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hmpos]
  refine Real.exp_le_exp.mpr ?_
  have h1 : Real.log 4 * ((ε₀ * Real.log m) / 2) = (ε₀ * Real.log 4) * Real.log m / 2 := by ring
  have h2 : Real.log m * (ε / 2) = ε * Real.log m / 2 := by ring
  rw [h1, h2]
  have h3 : ε₀ * Real.log 4 * Real.log m ≤ ε * Real.log m :=
    mul_le_mul_of_nonneg_right hε₀ε hlogm.le
  linarith

/-- `R^{(1−c)/2} ≤ m^{ε/2}` for `R = ε₀ log m`, provided `log m ≥ (2(1−c)/ε)²`. -/
private lemma R_pow_le_m_pow {m c ε ε₀ : ℝ} (hmpos : 0 < m) (hc1 : c < 1)
    (hε : 0 < ε) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hlog_e2 : (2 * (1 - c) / ε) ^ 2 ≤ Real.log m) :
    (ε₀ * Real.log m) ^ ((1 - c) / 2) ≤ m ^ (ε / 2) := by
  have hlogm_pos : 0 < Real.log m := by
    have h1 : 0 ≤ (2 * (1 - c) / ε) ^ 2 := sq_nonneg _
    have h2 : 0 < (2 * (1 - c) / ε) ^ 2 := by
      have : 0 < 2 * (1 - c) / ε := by positivity
      positivity
    linarith
  have hRpos : 0 < ε₀ * Real.log m := by positivity
  rw [Real.rpow_def_of_pos hRpos, Real.rpow_def_of_pos hmpos]
  refine Real.exp_le_exp.mpr ?_
  have hlogR : Real.log (ε₀ * Real.log m) = Real.log ε₀ + Real.log (Real.log m) :=
    Real.log_mul hε₀0.ne' hlogm_pos.ne'
  have hlogε₀ : Real.log ε₀ ≤ 0 := Real.log_nonpos hε₀0.le hε₀1
  have hloglog : Real.log (Real.log m) ≤ 2 * Real.sqrt (Real.log m) :=
    log_le_two_sqrt hlogm_pos
  have hsqrt_ge : 2 * (1 - c) / ε ≤ Real.sqrt (Real.log m) := by
    have h1 : Real.sqrt ((2 * (1 - c) / ε) ^ 2) ≤ Real.sqrt (Real.log m) :=
      Real.sqrt_le_sqrt hlog_e2
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hkey : (1 - c) * Real.sqrt (Real.log m) ≤ (ε / 2) * Real.log m := by
    have h2 : (2 * (1 - c) / ε) * Real.sqrt (Real.log m) ≤ Real.log m := by
      calc (2 * (1 - c) / ε) * Real.sqrt (Real.log m)
          ≤ Real.sqrt (Real.log m) * Real.sqrt (Real.log m) :=
            mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)
        _ = Real.log m := Real.mul_self_sqrt hlogm_pos.le
    have h4 : ε / 2 * ((2 * (1 - c) / ε) * Real.sqrt (Real.log m))
        ≤ ε / 2 * Real.log m := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : ε / 2 * ((2 * (1 - c) / ε) * Real.sqrt (Real.log m))
        = (1 - c) * Real.sqrt (Real.log m) := by
      field_simp [hε.ne']
    linarith
  have hlogR_le : Real.log (ε₀ * Real.log m) ≤ 2 * Real.sqrt (Real.log m) := by linarith
  have hfin : Real.log (ε₀ * Real.log m) * ((1 - c) / 2) ≤ Real.log m * (ε / 2) := by
    have h6 : Real.log (ε₀ * Real.log m) * ((1 - c) / 2)
        ≤ 2 * Real.sqrt (Real.log m) * ((1 - c) / 2) :=
      mul_le_mul_of_nonneg_right hlogR_le (by positivity)
    linarith
  linarith

/-- `y^{−(1−c)/2} ≤ 2^{(1−c)/2} R^{(1−c)/2} m^{−(1−c)/2}` whenever `y ≥ m/(2R)`. -/
private lemma y_pow_le {m c R : ℝ} {y : ℕ} (hc1 : c ≤ 1) (hmpos : 0 < m) (hRpos : 0 < R)
    (hy_ge : m / (2 * R) ≤ (y : ℝ)) :
    (y : ℝ) ^ (-(1 - c) / 2)
      ≤ (2 : ℝ) ^ ((1 - c) / 2) * R ^ ((1 - c) / 2) * m ^ (-(1 - c) / 2) := by
  have hy_pos : 0 < (y : ℝ) := by
    have : 0 < m / (2 * R) := by positivity
    linarith
  have h1 : (y : ℝ) ^ (-(1 - c) / 2) = ((y : ℝ)⁻¹) ^ ((1 - c) / 2) := by
    rw [Real.inv_rpow hy_pos.le, ← Real.rpow_neg hy_pos.le]
    congr 1
    ring
  have h2 : (y : ℝ)⁻¹ ≤ (2 * R) / m := by
    have h3 : (y : ℝ)⁻¹ ≤ (m / (2 * R))⁻¹ := inv_anti₀ (by positivity) hy_ge
    rwa [inv_div] at h3
  have h4 : ((y : ℝ)⁻¹) ^ ((1 - c) / 2) ≤ ((2 * R) / m) ^ ((1 - c) / 2) :=
    Real.rpow_le_rpow (inv_nonneg.mpr hy_pos.le) h2 (by positivity)
  have h5 : ((2 * R) / m) ^ ((1 - c) / 2)
      = (2 : ℝ) ^ ((1 - c) / 2) * R ^ ((1 - c) / 2) * m ^ (-(1 - c) / 2) := by
    have hexp : -((1 - c) / 2) = -(1 - c) / 2 := by ring
    rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hmpos.le,
      ← Real.rpow_neg hmpos.le, hexp]
  rw [h1]
  exact le_trans h4 (le_of_eq h5)

/-- The final combination `q^{1/2} 4^{R/2} y^{−(1−c)/2} ≤ q^{1/2} 2^{(1−c)/2} m^{−(1−c)/2+ε}`. -/
private lemma combine_final {q m c ε R : ℝ} {y : ℕ} (hq : 0 < q) (hmpos : 0 < m)
    (hy_pos : 0 < (y : ℝ))
    (h4R : (4 : ℝ) ^ (R / 2) ≤ m ^ (ε / 2))
    (hybound : (y : ℝ) ^ (-(1 - c) / 2)
      ≤ (2 : ℝ) ^ ((1 - c) / 2) * R ^ ((1 - c) / 2) * m ^ (-(1 - c) / 2))
    (hRpow : R ^ ((1 - c) / 2) ≤ m ^ (ε / 2)) :
    q ^ ((1 / 2 : ℝ)) * (4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2)
      ≤ (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2)) * m ^ (-(1 - c) / 2 + ε) := by
  calc q ^ ((1 / 2 : ℝ)) * (4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2)
      = q ^ ((1 / 2 : ℝ)) * ((4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2)) := by ring
    _ ≤ q ^ ((1 / 2 : ℝ)) * (m ^ (ε / 2)
          * ((2 : ℝ) ^ ((1 - c) / 2) * R ^ ((1 - c) / 2) * m ^ (-(1 - c) / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hq.le _)
          exact mul_le_mul h4R hybound (Real.rpow_nonneg hy_pos.le _) (by positivity)
    _ = (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2))
          * (m ^ (ε / 2) * R ^ ((1 - c) / 2) * m ^ (-(1 - c) / 2)) := by ring
    _ ≤ (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2))
          * (m ^ (ε / 2) * m ^ (ε / 2) * m ^ (-(1 - c) / 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hRpow (by positivity)) (by positivity)
    _ = (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2)) * m ^ (-(1 - c) / 2 + ε) := by
          have hm2 : m ^ (ε / 2) * m ^ (ε / 2) * m ^ (-(1 - c) / 2)
              = m ^ (-(1 - c) / 2 + ε) := by
            rw [← Real.rpow_add hmpos, ← Real.rpow_add hmpos]
            congr 1
            ring
          rw [hm2]

/-- **Theorem 1.1 exponent balancing** (`thm:full-binary`, `thm:full-parallelogram`).

For `c ∈ (0, 1)`, `ε > 0` and `ε₀ ∈ (0, 1]` with `ε₀ log 4 < ε`, set
`R = ε₀ log m`, `y = ⌊m / R⌋` and `h^* = ⌊((1 − c) log y − R log 4) / log q⌋`.  Assume moreover
that the cutoff `h^*` is in the meaningful range `(1 − c) log y ≥ R log 4` (which holds for all
sufficiently large `m`).

Then for every `m ≥ balancingCutoff c ε ε₀` both the Region II contribution `q^{−h^*/2}` and the
Region IV contribution `q^{h^*/2} 4^R y^{−(1−c)}` are bounded by
`(q^{1/2} 2^{(1−c)/2}) · m^{−(1−c)/2 + ε} = O_q(m^{−(1−c)/2 + ε})`.

The recorded exponents are `−(1 − 2/3)/2 = −1/6` (binary, `c = 2/3`) and `−(1 − 1/2)/2 = −1/4`
(four-point parallelogram, `c = 1/2`).  The third and fourth conjuncts record the Case C/D
normalized box-factor accounting: division by `q^n` multiplies the target sum by `q^{−1}` for
`F ↦ T F` and by `q` for `F ↦ F / T`. -/
theorem theorem_1_1_exponent_balancing_asymptotic
    {c : ℝ} (hc : 0 < c ∧ c < 1) {ε : ℝ} (hε : 0 < ε)
    {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hε₀ε : ε₀ * Real.log 4 < ε)
    {q : ℝ} (hq : 1 < q) :
    (-(1 - (2 / 3 : ℝ)) / 2 = -(1 / 6 : ℝ))
    ∧ (-(1 - (1 / 2 : ℝ)) / 2 = -(1 / 4 : ℝ))
    ∧ (∀ n : ℕ, (q : ℝ) ^ n / (q : ℝ) ^ (n + 1) = (q : ℝ) ^ (-1 : ℝ))
    ∧ (∀ n : ℕ, (q : ℝ) ^ (n + 1) / (q : ℝ) ^ n = q)
    ∧ (∀ (m R : ℝ) (y hstar : ℕ), balancingCutoff c ε ε₀ ≤ m → R = ε₀ * Real.log m →
        y = ⌊m / R⌋₊ →
        hstar = ⌊((1 - c) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q⌋₊ →
        0 ≤ ((1 - c) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q →
        q ^ (-(hstar : ℝ) / 2)
          ≤ q ^ ((1 / 2 : ℝ)) * (4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2)
        ∧ q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (y : ℝ) ^ (-(1 - c))
          ≤ q ^ ((1 / 2 : ℝ)) * (4 : ℝ) ^ (R / 2) * (y : ℝ) ^ (-(1 - c) / 2)
        ∧ q ^ (-(hstar : ℝ) / 2)
          ≤ (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2)) * m ^ (-(1 - c) / 2 + ε)
        ∧ q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (y : ℝ) ^ (-(1 - c))
          ≤ (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2)) * m ^ (-(1 - c) / 2 + ε)) := by
  have hqpos : 0 < q := by linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro n
    rw [pow_succ, div_mul_eq_div_div, div_self (pow_ne_zero n hqpos.ne'), one_div,
      Real.rpow_neg_one]
  · intro n
    rw [pow_succ]
    exact mul_div_cancel_left₀ q (pow_ne_zero n hqpos.ne')
  · intro m R y hstar hm hR hy hstar_eq hX0
    have hm16 : 16 ≤ m := le_trans (le_max_left _ _) hm
    have hmpos : 0 < m := by linarith
    have hlogm_pos : 0 < Real.log m := Real.log_pos (by linarith)
    have hm_e2 : Real.exp ((2 * (1 - c) / ε) ^ 2) ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hlog_e2 : (2 * (1 - c) / ε) ^ 2 ≤ Real.log m := by
      have h := Real.log_le_log (by positivity) hm_e2
      rwa [Real.log_exp] at h
    have hRpos : 0 < R := by rw [hR]; positivity
    have hsqrt4 : 4 ≤ Real.sqrt m := by
      have h1 : Real.sqrt 16 ≤ Real.sqrt m := Real.sqrt_le_sqrt hm16
      have h2 : Real.sqrt 16 = 4 := by
        have h3 : (4 : ℝ) ^ 2 = 16 := by norm_num
        rw [← h3, Real.sqrt_sq (by norm_num)]
      linarith
    have h4sqrt : 4 * Real.sqrt m ≤ m := by
      have h1 : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hmpos.le
      have h2 : 4 * Real.sqrt m ≤ Real.sqrt m * Real.sqrt m :=
        mul_le_mul_of_nonneg_right hsqrt4 (Real.sqrt_nonneg m)
      linarith
    have h2R : 2 * R ≤ m := by
      have h1 : R ≤ 2 * Real.sqrt m := by
        have h2 : ε₀ * Real.log m ≤ 1 * (2 * Real.sqrt m) :=
          mul_le_mul hε₀1 (log_le_two_sqrt hmpos) (by positivity) (by norm_num)
        rw [hR]
        linarith
      linarith
    have hy_lt : m / R - 1 < (y : ℝ) := by
      have h := Nat.lt_floor_add_one (m / R)
      rw [hy]
      linarith
    have hy_ge : m / (2 * R) ≤ (y : ℝ) := by
      have h1 : m / (2 * R) = (m / R) / 2 := by ring
      have h2 : 2 ≤ m / R := (le_div_iff₀ hRpos).mpr h2R
      linarith
    have hy_pos : 0 < (y : ℝ) := by
      have h1 : 0 < m / (2 * R) := by positivity
      linarith
    have hb := balancing_region_bounds hq hy_pos hstar_eq hX0
    have h4R' : (4 : ℝ) ^ (R / 2) ≤ m ^ (ε / 2) := by
      rw [hR]
      exact four_pow_le_m_pow hmpos hlogm_pos hε₀ε.le
    have hRpow' : R ^ ((1 - c) / 2) ≤ m ^ (ε / 2) := by
      rw [hR]
      exact R_pow_le_m_pow hmpos hc.2 hε hε₀0 hε₀1 hlog_e2
    have hyb := y_pow_le hc.2.le hmpos hRpos hy_ge
    have hcomb := combine_final hqpos hmpos hy_pos h4R' hyb hRpow'
    exact ⟨hb.1, hb.2, le_trans hb.1 hcomb, le_trans hb.2 hcomb⟩

end Char2Chowla.Part14
