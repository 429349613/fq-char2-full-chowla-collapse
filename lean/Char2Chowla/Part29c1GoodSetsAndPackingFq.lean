/-
Released under the MIT license.
Depends on upstream `CappuChira/fq-char2-full-chowla-collapse` (MIT license).
-/
import Char2Chowla.Part27b2DCompleteChowlaFq
import Char2Chowla.Part29aTDualLocalAndVdCFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 29c1: Generalized Arbitrary-Power VdC Bounds, 3-Case `Q_*` Selector, Bad-Set Densities,
Step-1 Good-Row `O(m^{-A})` Bounds & Abstract `2 × 2` Quadrant / Prime-Fibre `L²` Inequalities

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = qK K`):
1. **§1**: Generalized arbitrary-exponent (`1 / m^A`) VdC RHS bounds (`vdc_rhs_le_const_div_pow`),
   instantiated both to `Part27b2CS.splitVdCRhsK` (`splitVdCRhsK_le_of_params_pow`, for Step 1)
   and `Part29a.TDualFibreSplitDataK` (`tdual_vdc_avg_le_of_params_pow`, for Step 2).
2. **§2**: Selberg-free **3-case `Q_*` selector** (`exists_three_case_target_K`: Case 2 `ω_* = 1`,
   Case 4 `ω_* = 2`, Case 3 `exists_divisor_in_window_K`) and generalized greedy bin packing
   `t ≤ 2 * M_cnt` (`card_greedyBinPackK_le_two_mul_M`, handling both `t₁ ≤ 2L` and `t₂ ≤ 4L`).
3. **§3**: Scalar-scaling invariance of `irredSuppK`/`sqfullPartK`/`j0SmoothSqfK`, exact
   degree-drop tail on `Polynomial.degreeLT K D`, slice-lifting lemma
   `card_degreeLTK_filter_le_of_monic_slices`, and prime-band / squarefull / Rankin density bounds
   on `MonicDegK K d` and `Polynomial.degreeLT K D`.
4. **§4**: Bad-row (`isBadRowOddK`, `isBadRowEvenK`) and bad-column (`isBadColEvenK`,
   `isBadColOddK`) predicates, explicit `O_{q,h}((log m) / m)` density bounds, and Step-1 good-row
   uniform `O_{q,h}(1 / m^A)` bounds (`good_row_odd_avg_le_pow`, `good_row_even_avg_le_pow`).
5. **§5**: Pure Finset/Real `2 × 2` quadrant `L²` splitting (`quadrant_l1_le_of_good_and_l2`),
   prime-fibre `L²` splitting (`prime_fibre_l1_le_of_l2`), exact Gram swap-of-summation
   (`gram_l2_expand_eq`), and leading-coefficient Cauchy–Schwarz split (`leading_coeff_l2_cs_le`).

Every declaration depends only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Char2Chowla.Part29c1

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS
open Char2Chowla.Part27b2D
open Char2Chowla.Part29a
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Generalized Arbitrary-Power VdC RHS Bounds (`O(1 / m^A)`) -/

/-- Explicit exponent threshold `E_A = 2 * A * 2^(3 * t_max + 1) + 8` guaranteeing `O(m^{-A})`
after taking the `2^(3 * t + 1)`-th (resp. `2^(3 * t + 2)`-th) root. -/
def vdcExpThreshold (t_max A : ℕ) : ℕ :=
  2 * A * 2 ^ (3 * t_max + 1) + 8

/-- Explicit tail constant `3 * 2^(3 * t_max + 1) * L_eff * M_cnt` for arbitrary-power VdC bounds. -/
def vdcTailConst (t_max L_eff M_cnt : ℕ) : ℝ :=
  3 * (2 : ℝ) ^ (3 * t_max + 1) * (L_eff : ℝ) * (M_cnt : ℝ)

/-- Explicit Walsh constant `1 + (2^(3 * t_max + 2) * L_eff)^2` covering both `ω ≤ 2` and Case 3. -/
def vdcWalshConst (t_max L_eff : ℕ) : ℝ :=
  1 + ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ 2

/-- Combined constant `C_pow = vdcTailConst + vdcWalshConst` for the unified `C_pow / m^A` bound. -/
def vdcPowConst (t_max L_eff M_cnt : ℕ) : ℝ :=
  vdcTailConst t_max L_eff M_cnt + vdcWalshConst t_max L_eff

omit [Fintype K] [CharP K 2] in
private theorem vdc_tail_root_le_pow {t_max L_eff M_cnt A E_A m k : ℕ}
    (hL : 1 ≤ L_eff) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    (hk_le : k ≤ 3 * t_max + 1) (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A) :
    let X : ℝ := (2 : ℝ) ^ (3 * t_max + 1) * (L_eff : ℝ) * (M_cnt : ℝ)
    let A_tail : ℝ := X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) +
      Real.sqrt (4 * X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)))
    A_tail ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ vdcTailConst t_max L_eff M_cnt / (m : ℝ) ^ A := by
  intro X A_tail
  have h2k_le : 2 ^ k ≤ 2 ^ (3 * t_max + 1) := Nat.pow_le_pow_right (by norm_num) hk_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hX1 : (1 : ℝ) ≤ X := by
    dsimp only [X]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * t_max + 1) := by exact_mod_cast Nat.one_le_two_pow
    have h2 : (1 : ℝ) ≤ (L_eff : ℝ) := by exact_mod_cast hL
    have h3 : (1 : ℝ) ≤ (M_cnt : ℝ) := by exact_mod_cast hM
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
  have hm_exp : (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) ≤ (m : ℝ) ^ (-((2 * A * 2 ^ k : ℕ) : ℤ)) := by
    rw [show (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) = (m : ℝ) ^ (1 + -(E_A : ℤ)) by
      rw [zpow_add₀ hm_pos.ne', zpow_one], ← Real.rpow_intCast, ← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le hm1R ?_
    have hle : 2 * A * 2 ^ k + 1 ≤ E_A := by
      have hmul : 2 * A * 2 ^ k ≤ 2 * A * 2 ^ (3 * t_max + 1) :=
        Nat.mul_le_mul_left (2 * A) h2k_le
      omega
    have hleR : ((2 * A * 2 ^ k + 1 : ℕ) : ℝ) ≤ (E_A : ℝ) := by exact_mod_cast hle
    push_cast at hleR ⊢; linarith
  have hsq_m : Real.sqrt ((m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) ≤ (m : ℝ) ^ (-((A * 2 ^ k : ℕ) : ℤ)) := by
    refine (Real.sqrt_le_sqrt hm_exp).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have hpart1 : X * ((m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) ≤ X * (m : ℝ) ^ (-((A * 2 ^ k : ℕ) : ℤ)) := by
    refine mul_le_mul_of_nonneg_left (hm_exp.trans ?_) (by positivity)
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le hm1R ?_
    have hleR : ((A * 2 ^ k : ℕ) : ℝ) ≤ ((2 * A * 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (show A * 2 ^ k ≤ 2 * A * 2 ^ k by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide))
    push_cast at hleR ⊢; linarith
  have hsq_X : Real.sqrt (4 * X) ≤ 2 * X := by
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hpart2 : Real.sqrt (4 * X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) ≤
      2 * X * (m : ℝ) ^ (-((A * 2 ^ k : ℕ) : ℤ)) := by
    rw [mul_assoc (4 * X), Real.sqrt_mul (by positivity)]
    exact mul_le_mul hsq_X hsq_m (Real.sqrt_nonneg _) (by positivity)
  have hAtail : A_tail ≤ vdcTailConst t_max L_eff M_cnt * (m : ℝ) ^ (-((A * 2 ^ k : ℕ) : ℤ)) := by
    have hCeq : vdcTailConst t_max L_eff M_cnt = 3 * X := by unfold vdcTailConst; dsimp only [X]; ring
    rw [hCeq]; dsimp only [A_tail]; linarith
  have hC1 : (1 : ℝ) ≤ vdcTailConst t_max L_eff M_cnt := by
    have hCeq : vdcTailConst t_max L_eff M_cnt = 3 * X := by unfold vdcTailConst; dsimp only [X]; ring
    linarith
  calc A_tail ^ (1 / ((2 ^ k : ℕ) : ℝ))
      ≤ (vdcTailConst t_max L_eff M_cnt * (m : ℝ) ^ (-((A * 2 ^ k : ℕ) : ℤ))) ^
          (1 / ((2 ^ k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hAtail (by positivity)
    _ = vdcTailConst t_max L_eff M_cnt ^ (1 / ((2 ^ k : ℕ) : ℝ)) *
          ((m : ℝ) ^ (-((A * 2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ vdcTailConst t_max L_eff M_cnt * (1 / (m : ℝ) ^ A) := mul_le_mul
        ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
          (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _))
        (by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
          conv_rhs => rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hm_pos.le]
          refine le_of_eq (congrArg ((m : ℝ) ^ ·) ?_)
          have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [h2k_ne])
        (by positivity) (by positivity)
    _ = vdcTailConst t_max L_eff M_cnt / (m : ℝ) ^ A := by ring

/-- Core algebraic VdC arbitrary-power bound valid for BOTH `AdmissibleSplitK` (Step 1) and
`TDualFibreSplitDataK` (Step 2): splits the root into `vdcTailConst / m^A` plus the `Q_*`
Walsh/diagonal root term. -/
theorem vdc_rhs_split_le_pow {t_max L_eff M_cnt A E_A m mBox j₀ t ω r Rdeg : ℕ}
    (hL : 1 ≤ L_eff) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    (ht : t ≤ t_max) (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hωm : ω ≤ M_cnt * m) (h2R : 2 * Rdeg ≤ mBox)
    {E_ind maxB : ℝ}
    (hE_nn : 0 ≤ E_ind) (hmaxB_nn : 0 ≤ maxB)
    (hE_le : E_ind ≤ (2 : ℝ) ^ (3 * t_max + 1) * (L_eff : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)))
    (hmaxB_le : maxB ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((mBox - 2 * Rdeg : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) :
    let k := 3 * t + 1
    let diagT := (qK K : ℝ) ^ (-(r : ℤ))
    let divT := (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
    let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L_eff : ℝ) *
      ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * Rdeg : ℤ)) + maxB)
    let walshT := ((2 : ℝ) ^ (k + 1) * (L_eff : ℝ)) ^ ω * (qK K : ℝ) ^ (-(r : ℤ))
    (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      vdcTailConst t_max L_eff M_cnt / (m : ℝ) ^ A +
        ((1 + ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ))) ^
          (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ)) := by
  intro k diagT divT stabT walshT
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hk_le : k ≤ 3 * t_max + 1 := by dsimp only [k]; omega
  set X : ℝ := (2 : ℝ) ^ (3 * t_max + 1) * (L_eff : ℝ) * (M_cnt : ℝ)
  have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
    pow_le_pow_right₀ (by norm_num) hk_le
  have hωR : (ω : ℝ) ≤ (M_cnt : ℝ) * (m : ℝ) := by exact_mod_cast hωm
  have hRsub : (-(↑mBox - 2 * ↑Rdeg : ℤ)) = -((mBox - 2 * Rdeg : ℕ) : ℤ) := by omega
  have hdiv_stab : divT + stabT ≤ 4 * X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    have h1 : divT ≤ (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
      mul_le_mul hωR hj0 (by positivity) (by positivity)
    have h2 : stabT ≤ ((M_cnt : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (3 * t_max + 1) * (L_eff : ℝ) *
        (3 * (m : ℝ) ^ (-(E_A : ℤ))) := by
      dsimp only [stabT]; rw [hRsub]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul hωR h2k_le (by positivity) (by positivity)) (by positivity))
        (by linarith) (by linarith [show (0 : ℝ) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) by positivity,
          show (0 : ℝ) ≤ (qK K : ℝ) ^ (-((mBox - 2 * Rdeg : ℕ) : ℤ)) by positivity]) (by positivity)
    have h2kL1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * t_max + 1) * (L_eff : ℝ) := by
      have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * t_max + 1) := by exact_mod_cast Nat.one_le_two_pow
      have h2' : (1 : ℝ) ≤ (L_eff : ℝ) := by exact_mod_cast hL
      nlinarith
    have h1' : (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) ≤ X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      have hnn : 0 ≤ (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by positivity
      calc (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))
          = 1 * ((M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) := (one_mul _).symm
        _ ≤ ((2 : ℝ) ^ (3 * t_max + 1) * (L_eff : ℝ)) * ((M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
            mul_le_mul_of_nonneg_right h2kL1 hnn
        _ = X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by dsimp only [X]; ring
    have h2eq : ((M_cnt : ℝ) * (m : ℝ)) * (2 : ℝ) ^ (3 * t_max + 1) * (L_eff : ℝ) *
        (3 * (m : ℝ) ^ (-(E_A : ℤ))) = 3 * X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      dsimp only [X]; ring
    linarith
  have hdiag_walsh : diagT + walshT ≤
      (1 + ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ)) := by
    dsimp only [diagT, walshT]
    rw [show (qK K : ℝ) ^ (-(r : ℤ)) + ((2 : ℝ) ^ (k + 1) * (L_eff : ℝ)) ^ ω * (qK K : ℝ) ^ (-(r : ℤ)) =
      (1 + ((2 : ℝ) ^ (k + 1) * (L_eff : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ)) by ring]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) ?_ ω)) (by positivity)
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 1 ≤ 3 * t_max + 2 by omega)) (by positivity)
  set A_tail : ℝ := X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) +
    Real.sqrt (4 * X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)))
  set B_main : ℝ := Real.sqrt ((1 + ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ)))
  have hbase_nn : 0 ≤ E_ind + Real.sqrt (diagT + divT + stabT + walshT) :=
    add_nonneg hE_nn (Real.sqrt_nonneg _)
  have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
    fun a b ha hb => by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have hrad_le : ((E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))) ^ (2 ^ k) ≤
      A_tail + B_main := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, one_div_mul_cancel h2k_ne, Real.rpow_one]
    have hsq_split : Real.sqrt (diagT + divT + stabT + walshT) ≤
        Real.sqrt (4 * X * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) + B_main :=
      (Real.sqrt_le_sqrt (by linarith)).trans (hsqrt_add _ _ (by positivity) (by positivity))
    dsimp only [A_tail]; linarith
  have hroot := vdc_root_le_sum_K (k := k) (Real.rpow_nonneg hbase_nn _)
    (by positivity) (by positivity) hrad_le
  have hB_eq : B_main ^ (1 / ((2 ^ k : ℕ) : ℝ)) =
      ((1 + ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ))) ^
        (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ)) := by
    dsimp only [B_main]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; dsimp only [k]; rw [pow_succ]; push_cast; ring
  have hA_le := vdc_tail_root_le_pow hL hM hm1 hk_le hE
  linarith

/-- Unified bound on the Walsh/diagonal root term under EITHER:
- **Branch A (`ω ≤ 2`)**: `K_gap ≤ r` with `q^{-K_gap} ≤ m^{-E_A}`; OR
- **Branch B (Case 3, general `ω`)**: `ω * j₀ ≤ mBox`, `48 ≤ mBox`, `mBox / 6 - 1 ≤ r`,
  `(2^(3*t_max+2) * L_eff)^16 ≤ q^{j₀}`, and `q^{-(mBox / 16)} ≤ m^{-E_A}`. -/
theorem vdc_walsh_root_le_const_div_pow {t_max L_eff A E_A m mBox j₀ K_gap t ω r : ℕ}
    (hL : 1 ≤ L_eff) (hm1 : 1 ≤ m) (ht : t ≤ t_max)
    (hE : A * 2 ^ (3 * t_max + 2) ≤ E_A)
    (hbranch :
      (ω ≤ 2 ∧ K_gap ≤ r ∧ (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (ω * j₀ ≤ mBox ∧ 48 ≤ mBox ∧ mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    ((1 + ((2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ))) ^
      (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ)) ≤ vdcWalshConst t_max L_eff / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  set W : ℝ := (2 : ℝ) ^ (3 * t_max + 2) * (L_eff : ℝ)
  have hW1 : (1 : ℝ) ≤ W := by
    dsimp only [W]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * t_max + 2) := by exact_mod_cast Nat.one_le_two_pow
    have h2 : (1 : ℝ) ≤ (L_eff : ℝ) := by exact_mod_cast hL
    nlinarith
  have hCw_ge2 : (2 : ℝ) ≤ vdcWalshConst t_max L_eff := by
    unfold vdcWalshConst; nlinarith [show (1 : ℝ) ≤ W ^ 2 by nlinarith]
  have h2t_le : 2 ^ (3 * t + 2) ≤ 2 ^ (3 * t_max + 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmE_le : (m : ℝ) ^ (-(E_A : ℤ)) ≤ (m : ℝ) ^ (-((A * 2 ^ (3 * t + 2) : ℕ) : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le hm1R ?_
    have hle : A * 2 ^ (3 * t + 2) ≤ E_A := le_trans (Nat.mul_le_mul_left A h2t_le) hE
    have hleR : ((A * 2 ^ (3 * t + 2) : ℕ) : ℝ) ≤ (E_A : ℝ) := by exact_mod_cast hle
    push_cast at hleR ⊢; linarith
  have hcore : (1 + W ^ ω) * (qK K : ℝ) ^ (-(r : ℤ)) ≤
      vdcWalshConst t_max L_eff * (m : ℝ) ^ (-((A * 2 ^ (3 * t + 2) : ℕ) : ℤ)) := by
    rcases hbranch with ⟨hω2, hKr, hqK⟩ | ⟨hωj, hmb48, hr6, hW16, hqmb16⟩
    · have h1W : 1 + W ^ ω ≤ vdcWalshConst t_max L_eff := by
        unfold vdcWalshConst; dsimp only [W]
        exact add_le_add le_rfl (pow_le_pow_right₀ hW1 hω2)
      have hqr : (qK K : ℝ) ^ (-(r : ℤ)) ≤ (qK K : ℝ) ^ (-(K_gap : ℤ)) := by
        rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hKr)
      exact mul_le_mul h1W (hqr.trans (hqK.trans hmE_le)) (by positivity) (by positivity)
    · have hWω : W ^ ω ≤ (qK K : ℝ) ^ ((mBox : ℝ) / 16) := by
        have hstep1 : (W ^ (16 : ℕ)) ^ ((ω : ℝ) / 16) ≤ ((qK K : ℝ) ^ j₀) ^ ((ω : ℝ) / 16) :=
          Real.rpow_le_rpow (by positivity) hW16 (by positivity)
        have hlhs : (W ^ (16 : ℕ)) ^ ((ω : ℝ) / 16) = W ^ ω := by
          rw [← Real.rpow_natCast W 16, ← Real.rpow_mul (by positivity),
            show ((16 : ℕ) : ℝ) * ((ω : ℝ) / 16) = (ω : ℝ) by norm_num; ring, Real.rpow_natCast]
        have hrhs : ((qK K : ℝ) ^ j₀) ^ ((ω : ℝ) / 16) ≤ (qK K : ℝ) ^ ((mBox : ℝ) / 16) := by
          rw [← Real.rpow_natCast (qK K : ℝ) j₀, ← Real.rpow_mul hqpos.le]
          refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
          have hωjR : (j₀ : ℝ) * (ω : ℝ) ≤ (mBox : ℝ) := by
            rw [mul_comm]; exact_mod_cast hωj
          linarith
        rw [← hlhs]; exact hstep1.trans hrhs
      have h1W : 1 + W ^ ω ≤ 2 * (qK K : ℝ) ^ ((mBox : ℝ) / 16) := by
        have h1le : (1 : ℝ) ≤ (qK K : ℝ) ^ ((mBox : ℝ) / 16) :=
          Real.one_le_rpow hqge1 (by positivity)
        linarith
      have hexp_gap : (mBox : ℝ) / 16 - (r : ℝ) ≤ -((mBox / 16 : ℕ) : ℝ) := by
        have hdiv6 : 6 * (mBox / 6) + mBox % 6 = mBox := Nat.div_add_mod mBox 6
        have hmod6 : mBox % 6 < 6 := Nat.mod_lt mBox (by norm_num)
        have hnat1 : 3 * mBox ≤ 24 * (mBox / 6 - 1) := by omega
        have hnat2 : 16 * (mBox / 16) ≤ mBox := Nat.mul_div_le mBox 16
        have hR1 : (3 : ℝ) * (mBox : ℝ) ≤ 24 * (r : ℝ) := by
          have : 3 * mBox ≤ 24 * r := le_trans hnat1 (Nat.mul_le_mul_left 24 hr6)
          exact_mod_cast this
        have hR2 : (16 : ℝ) * ((mBox / 16 : ℕ) : ℝ) ≤ (mBox : ℝ) := by exact_mod_cast hnat2
        linarith
      have hqcomb : (qK K : ℝ) ^ ((mBox : ℝ) / 16) * (qK K : ℝ) ^ (-(r : ℤ)) ≤
          (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) := by
        rw [← Real.rpow_intCast (qK K : ℝ) (-(r : ℤ)), ← Real.rpow_intCast (qK K : ℝ),
          ← Real.rpow_add hqpos]
        refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
        simp only [Int.cast_neg, Int.cast_natCast]; linarith
      calc (1 + W ^ ω) * (qK K : ℝ) ^ (-(r : ℤ))
          ≤ (2 * (qK K : ℝ) ^ ((mBox : ℝ) / 16)) * (qK K : ℝ) ^ (-(r : ℤ)) :=
            mul_le_mul_of_nonneg_right h1W (by positivity)
        _ = 2 * ((qK K : ℝ) ^ ((mBox : ℝ) / 16) * (qK K : ℝ) ^ (-(r : ℤ))) := by ring
        _ ≤ vdcWalshConst t_max L_eff * (m : ℝ) ^ (-((A * 2 ^ (3 * t + 2) : ℕ) : ℤ)) :=
            mul_le_mul hCw_ge2 (hqcomb.trans (hqmb16.trans hmE_le)) (by positivity) (by positivity)
  have hCw1 : (1 : ℝ) ≤ vdcWalshConst t_max L_eff := by linarith
  calc ((1 + W ^ ω) * (qK K : ℝ) ^ (-(r : ℤ))) ^ (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ))
      ≤ (vdcWalshConst t_max L_eff * (m : ℝ) ^ (-((A * 2 ^ (3 * t + 2) : ℕ) : ℤ))) ^
          (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hcore (by positivity)
    _ = vdcWalshConst t_max L_eff ^ (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ)) *
          ((m : ℝ) ^ (-((A * 2 ^ (3 * t + 2) : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ vdcWalshConst t_max L_eff * (1 / (m : ℝ) ^ A) := mul_le_mul
        ((Real.rpow_le_rpow_of_exponent_le hCw1 (div_le_one_of_le₀
          (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _))
        (by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
          conv_rhs => rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hm_pos.le]
          refine le_of_eq (congrArg ((m : ℝ) ^ ·) ?_)
          have hne : ((2 ^ (3 * t + 2) : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast; field_simp [hne])
        (by positivity) (by positivity)
    _ = vdcWalshConst t_max L_eff / (m : ℝ) ^ A := by ring

omit [Fintype K] [CharP K 2] in
/-- For any monic polynomial `Q` whose irreducible factors all have degree `> j₀`,
`(irredSuppK Q).card * j₀ ≤ Q.natDegree`. -/
theorem card_irredSuppK_mul_le_natDegree {Q : K[X]} {j₀ : ℕ}
    (hQm : Q.Monic) (hgt : ∀ P ∈ irredSuppK Q, j₀ < P.natDegree) :
    (irredSuppK Q).card * j₀ ≤ Q.natDegree := by
  have hdvd : (∏ P ∈ irredSuppK Q, P) ∣ Q :=
    (prod_monic_primes_dvd_iff_K
      (fun _ hP => monic_of_mem_irredSuppK hP)
      (fun _ hP => prime_of_mem_irredSuppK hP) Q).mpr
      (fun _ hP => ((mem_irredSuppK_iff hQm.ne_zero).mp hP).2.2)
  have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hQm.ne_zero
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hdeg_le
  have hsum_ge : (irredSuppK Q).card * j₀ ≤ ∑ P ∈ irredSuppK Q, P.natDegree := by
    calc (irredSuppK Q).card * j₀
        = ∑ _P ∈ irredSuppK Q, j₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ irredSuppK Q, P.natDegree := Finset.sum_le_sum (fun P hP => le_of_lt (hgt P hP))
  exact hsum_ge.trans hdeg_le

/-- **Generalized arbitrary-power `splitVdCRhsK` bound (`splitVdCRhsK_le_of_params_pow`)** for Step 1:
for ANY exponent `A : ℕ` (in particular `A = 3` with `t_max = 2 * L`), gives
`splitVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A`. -/
theorem splitVdCRhsK_le_of_params_pow {L t_max M_cnt A E_A m mBox j₀ K_gap : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {F₁ : K[X]} (S : AdmissibleSplitK h F₁ mBox j₀)
    (ht : S.Bs.length ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ M_cnt * m)
    (hωm : (irredSuppK S.Qstar).card ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    splitVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set t := S.Bs.length
  set k := 3 * t + 1
  set r := mBox - S.Qstar.natDegree
  have hE_ind : (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    have hsum_le : (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ i : Fin t, ∑ _P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := S.hB_large _ (List.getElem_mem i.2) P hP
              rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin t, (irredSuppK (S.Bs[i.1])).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [k, t]; omega)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  have hmaxB_nn : (0 : ℝ) ≤ (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := by
    have aux : ∀ s : Finset (Fin t), (0 : ℝ) ≤ s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    exact aux Finset.univ
  have hmaxB_le : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd := S.hBs_deg _ (List.getElem_mem a.2)
        have hsub : (-(↑mBox - ↑(S.Bs[a.1]).natDegree : ℤ)) = -((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ) := by omega
        rw [hsub]
        have h1 : (qK K : ℝ) ^ (-((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑mBox - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by
    have := S.hQdeg_lt; dsimp only [r]; omega
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (t := t)
    (ω := (irredSuppK S.Qstar).card) (r := r) (Rdeg := S.R.natDegree)
    hL hM hm1 ht hE hωm (by have := S.hRdeg; omega)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _))))
    hmaxB_nn hE_ind hmaxB_le hj0 hRterm
  have hEq : splitVdCRhsK S =
      ((2 : ℝ) ^ (k - 3) * (L : ℝ) *
        (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ (irredSuppK S.Qstar).card * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ k : ℕ) : ℝ)) := by
    unfold splitVdCRhsK; dsimp only [t, k]; simp only [hQsub]
  have hE' : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    omega
  have hbr : ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ r ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      ((irredSuppK S.Qstar).card * j₀ ≤ mBox ∧ 48 ≤ mBox ∧ mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hbranch with h1 | ⟨h48, hr6, hW16, hq16⟩
    · exact Or.inl h1
    · exact Or.inr ⟨(card_irredSuppK_mul_le_natDegree S.hQmon S.hQ_large).trans (le_of_lt S.hQdeg_lt),
        h48, hr6, hW16, hq16⟩
  have hw := vdc_walsh_root_le_const_div_pow (K := K) (t_max := t_max) (L_eff := L)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (K_gap := K_gap)
    (t := t) (ω := (irredSuppK S.Qstar).card) (r := r) hL hm1 ht hE' hbr
  rw [hEq]
  calc _ ≤ vdcTailConst t_max L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max L / (m : ℝ) ^ A :=
        hsplit.trans (add_le_add le_rfl hw)
    _ = vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by unfold vdcPowConst; ring

/-- **Generalized arbitrary-power T-dual VdC bound (`tdual_vdc_avg_le_of_params_pow`)** for Step 2:
directly bounds `|subBoxSumK_tdual data| / q^{data.mBox} ≤ vdcPowConst t_max data.L M_cnt / m^A`
(e.g. `t_max = 4 * L`, `data.L = 2 * L`, `M_cnt = 2 * L`, `A = 4`). -/
theorem tdual_vdc_avg_le_of_params_pow {t_max M_cnt A E_A m K_gap : ℕ}
    (data : TDualFibreSplitDataK K)
    (hL : 1 ≤ data.L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    (ht : data.t ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hB_large : ∀ r : Fin data.t, ∀ P ∈ irredSuppK (data.B r), data.j₀ < P.natDegree)
    (hsumB : (∑ r : Fin data.t, (irredSuppK (data.B r)).card) ≤ M_cnt * m)
    (hωm : data.omegaStar ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(data.j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      (data.omegaStar ≤ 2 ∧ K_gap ≤ data.mBox - data.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ data.mBox ∧ data.mBox / 6 - 1 ≤ data.mBox - data.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
        (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    |(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      vdcPowConst t_max data.L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hbase := subBoxSumK_tdual_avg_le data
  set r := data.mBox - data.Qstar.natDegree
  have hE_ind : data.E_ind ≤
      (2 : ℝ) ^ (3 * t_max + 1) * (data.L : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    unfold TDualFibreSplitDataK.E_ind
    have hsum_le : (∑ i : Fin data.t, ∑ P ∈ irredSuppK (data.B i), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ i : Fin data.t, ∑ _P ∈ irredSuppK (data.B i), (qK K : ℝ) ^ (-(data.j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := hB_large i P hP
              rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin data.t, (irredSuppK (data.B i)).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (data.kSteps - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by unfold TDualFibreSplitDataK.kSteps; omega)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (data.L : ℝ) * (((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  have hmaxB_le : data.maxBinInv ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    unfold TDualFibreSplitDataK.maxBinInv
    have aux : ∀ s : Finset (Fin data.t), s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(data.mBox - (data.B i).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd : (data.B a).natDegree + data.j₀ ≤ data.mBox := data.hBdeg a
        have hsub : (-(↑data.mBox - ↑(data.B a).natDegree : ℤ)) =
            -((data.mBox - (data.B a).natDegree : ℕ) : ℤ) := by omega
        rw [hsub]
        have h1 : (qK K : ℝ) ^ (-((data.mBox - (data.B a).natDegree : ℕ) : ℤ)) ≤
            (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -(r : ℤ) := by
    have : data.Qstar.natDegree < data.mBox := data.hQdeg_lt
    dsimp only [r]; omega
  have h2R : 2 * data.R.natDegree ≤ data.mBox := by
    unfold TDualFibreSplitDataK.mBox; have := data.hRdegA; have := data.hRdegB; omega
  have hE_nn : 0 ≤ data.E_ind := by
    unfold TDualFibreSplitDataK.E_ind
    exact mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _)))
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := data.L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := data.mBox) (j₀ := data.j₀) (t := data.t)
    (ω := data.omegaStar) (r := r) (Rdeg := data.R.natDegree)
    hL hM hm1 ht hE hωm h2R hE_nn data.maxBinInv_nonneg hE_ind hmaxB_le hj0 hRterm
  have hE' : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    omega
  have hbr : (data.omegaStar ≤ 2 ∧ K_gap ≤ r ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (data.omegaStar * data.j₀ ≤ data.mBox ∧ 48 ≤ data.mBox ∧ data.mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (data.L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ data.j₀ ∧
        (qK K : ℝ) ^ (-((data.mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hbranch with h1 | ⟨h48, hr6, hW16, hq16⟩
    · exact Or.inl h1
    · have hQ_large : ∀ P ∈ irredSuppK data.Qstar, data.j₀ < P.natDegree := fun P hP =>
        (data.hQ_good P hP).2.2.1
      exact Or.inr ⟨(card_irredSuppK_mul_le_natDegree data.hQmon hQ_large).trans (le_of_lt data.hQdeg_lt),
        h48, hr6, hW16, hq16⟩
  have hw := vdc_walsh_root_le_const_div_pow (K := K) (t_max := t_max) (L_eff := data.L)
    (A := A) (E_A := E_A) (m := m) (mBox := data.mBox) (j₀ := data.j₀) (K_gap := K_gap)
    (t := data.t) (ω := data.omegaStar) (r := r) hL hm1 ht hE' hbr
  have hEq : (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
      (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) =
      (data.E_ind + Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        (data.omegaStar : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (data.omegaStar : ℝ) * (2 : ℝ) ^ (3 * data.t + 1) * (data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) +
            data.maxBinInv) +
        ((2 : ℝ) ^ ((3 * data.t + 1) + 1) * (data.L : ℝ)) ^ data.omegaStar * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ (3 * data.t + 1) : ℕ) : ℝ)) := by
    unfold TDualFibreSplitDataK.diagTerm TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm
      TDualFibreSplitDataK.walshTerm TDualFibreSplitDataK.kSteps
    simp only [hQsub]
  rw [hEq] at hbase
  calc _ ≤ vdcTailConst t_max data.L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max data.L / (m : ℝ) ^ A :=
        hbase.trans (hsplit.trans (add_le_add le_rfl hw))
    _ = vdcPowConst t_max data.L M_cnt / (m : ℝ) ^ A := by unfold vdcPowConst; ring

/-! ## §2. Three-Case `Q_*` Selector & Generalized Greedy Bin Packing (`t ≤ 2 * M_cnt`) -/

omit [Fintype K] [CharP K 2] in
/-- **Three-case `Q_*` selector (ZERO Selberg sieve!)**:
Given a finite set `S` of polynomials of degree `≤ m` with total degree `≥ (mBox + 1) / 2`
that avoids both `I_top = [mBox - K_gap, m]` and `I_mid = [(mBox - K_gap) / 2, (mBox + 1) / 2]`,
constructs `T ⊆ S` falling into one of the three exhaustive regimes:
- **Case 2**: `T = {P}` (`T.card = 1 ≤ 2`, `∑_T + K_gap ≤ mBox`);
- **Case 4**: `T = {P₁, P₂}` (`T.card = 2 ≤ 2`, `∑_T + K_gap ≤ mBox`);
- **Case 3**: `exists_divisor_in_window_K` (`(mBox + 1) / 2 ≤ ∑_T ≤ 5 * mBox / 6 + 1`). -/
theorem exists_three_case_target_K {S : Finset K[X]} {mBox K_gap m : ℕ}
    (hmBox : 18 ≤ mBox) (hK1 : 1 ≤ K_gap)
    (hsum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S, P.natDegree)
    (hdeg_le : ∀ P ∈ S, P.natDegree ≤ m)
    (hno_top : ∀ P ∈ S, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m))
    (hno_mid : ∀ P ∈ S, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2)) :
    ∃ T ⊆ S,
      (mBox + 1) / 2 ≤ (∑ P ∈ T, P.natDegree) ∧
      (∑ P ∈ T, P.natDegree) < mBox ∧
      1 ≤ (∑ P ∈ T, P.natDegree) ∧
      ((T.card ≤ 2 ∧ (∑ P ∈ T, P.natDegree) + K_gap ≤ mBox) ∨
        (∑ P ∈ T, P.natDegree) ≤ 5 * mBox / 6 + 1) := by
  by_cases hcase2 : ∃ P ∈ S, (mBox + 1) / 2 ≤ P.natDegree
  · obtain ⟨P, hPS, hPge⟩ := hcase2
    have hPle : P.natDegree ≤ m := hdeg_le P hPS
    have hPnt : P.natDegree < mBox - K_gap := by
      have hnt := hno_top P hPS; omega
    refine ⟨{P}, Finset.singleton_subset_iff.mpr hPS, by simpa using hPge,
      by simp only [Finset.sum_singleton]; omega,
      by simp only [Finset.sum_singleton]; omega,
      Or.inl ⟨by simp, by simp only [Finset.sum_singleton]; omega⟩⟩
  · push Not at hcase2
    by_cases hcase4 : 2 ≤ (S.filter (fun P => mBox / 3 < P.natDegree)).card
    · obtain ⟨P₁, hP₁m, P₂, hP₂m, hne⟩ :=
        Finset.one_lt_card.mp (lt_of_lt_of_le (by decide : 1 < 2) hcase4)
      have hP₁S := (Finset.mem_filter.mp hP₁m).1
      have hP₁gt := (Finset.mem_filter.mp hP₁m).2
      have hP₂S := (Finset.mem_filter.mp hP₂m).1
      have hP₂gt := (Finset.mem_filter.mp hP₂m).2
      have hP₁lt := hcase2 P₁ hP₁S
      have hP₂lt := hcase2 P₂ hP₂S
      have hP₁nm : P₁.natDegree < (mBox - K_gap) / 2 := by
        have := hno_mid P₁ hP₁S; omega
      have hP₂nm : P₂.natDegree < (mBox - K_gap) / 2 := by
        have := hno_mid P₂ hP₂S; omega
      have hsub : ({P₁, P₂} : Finset K[X]) ⊆ S := by
        intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · exact hP₁S
        · rw [Finset.mem_singleton.mp hQ']; exact hP₂S
      have hsum_pair : (∑ P ∈ ({P₁, P₂} : Finset K[X]), P.natDegree) = P₁.natDegree + P₂.natDegree := by
        rw [Finset.sum_pair hne]
      refine ⟨{P₁, P₂}, hsub, by rw [hsum_pair]; omega, by rw [hsum_pair]; omega,
        by rw [hsum_pair]; omega, Or.inl ⟨by rw [Finset.card_pair hne], by rw [hsum_pair]; omega⟩⟩
    · have hatmost1 : (S.filter (fun P => mBox / 3 < P.natDegree)).card ≤ 1 := by omega
      have hcap : ∀ P ∈ S, P.natDegree ≤ (mBox + 1) / 2 := fun P hP => le_of_lt (hcase2 P hP)
      obtain ⟨T, hTS, hTge, hTle⟩ := exists_divisor_in_window_K hmBox hsum_ge hcap hatmost1
      exact ⟨T, hTS, hTge, by omega, by omega, Or.inr hTle⟩

omit [Fintype K] [CharP K 2] in
/-- Automatic complement capacity bound when `I_top` is excluded and `j₀ ≤ K_gap`:
every `P ∈ S \ T` satisfies `P.natDegree + j₀ ≤ mBox`. -/
theorem rest_cap_of_no_top_K {S T : Finset K[X]} {mBox j₀ K_gap m : ℕ}
    (hjK : j₀ ≤ K_gap) (hKmBox : K_gap ≤ mBox)
    (hdeg_le : ∀ P ∈ S, P.natDegree ≤ m)
    (hno_top : ∀ P ∈ S, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m)) :
    ∀ P ∈ S \ T, P.natDegree + j₀ ≤ mBox := by
  intro P hP
  have hPS := (Finset.mem_sdiff.mp hP).1
  have := hdeg_le P hPS
  have := hno_top P hPS
  omega

omit [Fintype K] [CharP K 2] in
/-- **Generalized greedy bin-packing bound `t ≤ 2 * M_cnt`** (handles both Step 1 `M_cnt = L`,
`t₁ ≤ 2 * L` and Step 2 `M_cnt = 2 * L`, `t₂ ≤ 4 * L`):
whenever `∑_{P ∈ S} deg P ≤ M_cnt * m`, `∑_{P ∈ T} deg P ≥ (mBox + 1) / 2`, and
`(2 * M_cnt + 1) * (m - mBox + j₀) ≤ m`, greedy bin packing of `S \ T` into capacity `mBox - j₀`
uses at most `2 * M_cnt` bins. -/
theorem card_greedyBinPackK_le_two_mul_M {S T : Finset K[X]} {m mBox j₀ M_cnt : ℕ}
    (hM : 1 ≤ M_cnt) (hTsub : T ⊆ S) (hj : j₀ ≤ mBox)
    (hmon : ∀ P ∈ S, P.Monic)
    (hsum_le : (∑ P ∈ S, P.natDegree) ≤ M_cnt * m)
    (hTge : (mBox + 1) / 2 ≤ ∑ P ∈ T, P.natDegree)
    (hfit : (2 * M_cnt + 1) * (m - mBox + j₀) ≤ m) :
    (greedyBinPackK (mBox - j₀) (S \ T).toList).length ≤ 2 * M_cnt := by
  have hPs_mon : ∀ P ∈ (S \ T).toList, P.Monic := fun P hP =>
    hmon P (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
  have hrem_sum : (((S \ T).toList).map Polynomial.natDegree).sum =
      ∑ P ∈ S \ T, P.natDegree := by
    rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
  have hsplit : (∑ P ∈ S \ T, P.natDegree) + (∑ P ∈ T, P.natDegree) = ∑ P ∈ S, P.natDegree :=
    Finset.sum_sdiff hTsub
  have hdeg_lt : 2 * (((S \ T).toList).map Polynomial.natDegree).sum <
      (2 * M_cnt + 1) * ((mBox - j₀) + 1) := by
    rw [hrem_sum]
    have h2Mm : 2 * (M_cnt * m) = 2 * M_cnt * m := by ring
    have h2rem : 2 * (∑ P ∈ S \ T, P.natDegree) + mBox ≤ 2 * M_cnt * m := by omega
    by_cases hmb : mBox ≤ m
    · set Δ := m - mBox
      have hmBox_eq : mBox + Δ = m := by dsimp only [Δ]; omega
      have hΔle : Δ ≤ m := Nat.sub_le m mBox
      have hmul : (2 * M_cnt + 1) * (mBox - j₀ + 1) + mBox =
          2 * M_cnt * m + (2 * m - ((2 * M_cnt + 1) * (Δ + j₀) + Δ)) + (2 * M_cnt + 1) := by
        have h1 : (2 * M_cnt + 1) * (Δ + j₀) + Δ ≤ 2 * m := by omega
        have h2 : (2 * M_cnt + 1) * (mBox - j₀ + 1) + (2 * M_cnt + 1) * (Δ + j₀) =
            (2 * M_cnt + 1) * (m + 1) := by
          rw [← mul_add]; congr 1; omega
        zify [h1] at h2 ⊢
        have hmBoxZ : (mBox : ℤ) + (Δ : ℤ) = (m : ℤ) := by exact_mod_cast hmBox_eq
        linarith
      omega
    · have hsub0 : m - mBox = 0 := by omega
      rw [hsub0, zero_add] at hfit
      have hj_le_m : j₀ ≤ m := le_trans (Nat.le_mul_of_pos_left j₀ (by omega)) hfit
      have hge1 : (2 * M_cnt + 1) * (m - j₀ + 1) ≤ (2 * M_cnt + 1) * (mBox - j₀ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul : (2 * M_cnt + 1) * (m - j₀ + 1) + (2 * M_cnt + 1) * j₀ =
          (2 * M_cnt + 1) * (m + 1) := by
        rw [← mul_add]; congr 1; omega
      have hmul2 : (2 * M_cnt + 1) * (m + 1) = 2 * M_cnt * m + m + (2 * M_cnt + 1) := by ring
      omega
  exact card_greedyBinPackK_le_two_mul_s hM hPs_mon hdeg_lt

omit [Fintype K] [CharP K 2] in
/-- Total irreducible-support cardinality across all greedy bins is bounded by `∑_{P ∈ S} deg P`. -/
theorem sum_irredSuppK_greedyBinPackK_le {W : ℕ} {S T : Finset K[X]}
    (hmon : ∀ P ∈ S, P.Monic) :
    let Bs := greedyBinPackK W (S \ T).toList
    (∑ r : Fin Bs.length, (irredSuppK (Bs[r.1])).card) ≤ ∑ P ∈ S, P.natDegree := by
  intro Bs
  have hPs_mon : ∀ P ∈ (S \ T).toList, P.Monic := fun P hP =>
    hmon P (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
  have hB_mon : ∀ r : Fin Bs.length, (Bs[r.1]).Monic := fun r =>
    greedyBinPackK_monic hPs_mon _ (List.getElem_mem r.2)
  have hcard_le_deg : ∀ r : Fin Bs.length, (irredSuppK (Bs[r.1])).card ≤ (Bs[r.1]).natDegree := fun r => by
    have h1 := card_irredSuppK_mul_le_natDegree (j₀ := 0) (hB_mon r) (fun P hP =>
      Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
    -- Wait: j₀ = 0 gives * 0 ≤ deg; use direct sum ≥ card since each deg ≥ 1
    have hdvd : (∏ P ∈ irredSuppK (Bs[r.1]), P) ∣ Bs[r.1] :=
      (prod_monic_primes_dvd_iff_K
        (fun _ hP => monic_of_mem_irredSuppK hP)
        (fun _ hP => prime_of_mem_irredSuppK hP) _).mpr
        (fun _ hP => ((mem_irredSuppK_iff (hB_mon r).ne_zero).mp hP).2.2)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd (hB_mon r).ne_zero
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hdeg
    calc (irredSuppK (Bs[r.1])).card = ∑ _P ∈ irredSuppK (Bs[r.1]), 1 := by simp
      _ ≤ ∑ P ∈ irredSuppK (Bs[r.1]), P.natDegree :=
          Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
      _ ≤ (Bs[r.1]).natDegree := hdeg
  calc (∑ r : Fin Bs.length, (irredSuppK (Bs[r.1])).card)
      ≤ ∑ r : Fin Bs.length, (Bs[r.1]).natDegree := Finset.sum_le_sum (fun r _ => hcard_le_deg r)
    _ = (Bs.map Polynomial.natDegree).sum := by
        rw [← List.sum_ofFn]; congr 1
        apply List.ext_getElem (by simp) (fun i hi _ => by simp)
    _ = (((S \ T).toList).map Polynomial.natDegree).sum := greedyBinPackK_deg_sum hPs_mon
    _ = ∑ P ∈ S \ T, P.natDegree := by
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    _ ≤ ∑ P ∈ S, P.natDegree := Finset.sum_le_sum_of_subset Finset.sdiff_subset

/-! ## §3. Scalar Invariance, `degreeLT` Stratification & Shifted Bad-Set Density Bounds -/

omit [Fintype K] [CharP K 2] in
theorem normalizedFactors_C_mul {c : K} (hc : c ≠ 0) (F : K[X]) :
    UniqueFactorizationMonoid.normalizedFactors (Polynomial.C c * F) =
      UniqueFactorizationMonoid.normalizedFactors F := by
  by_cases hF : F = 0
  · simp [hF]
  · have hu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hu.ne_zero hF,
      UniqueFactorizationMonoid.normalizedFactors_of_isUnit hu, zero_add]

omit [Fintype K] [CharP K 2] in
theorem irredSuppK_C_mul {c : K} (hc : c ≠ 0) (F : K[X]) :
    irredSuppK (Polynomial.C c * F) = irredSuppK F := by
  unfold irredSuppK; rw [normalizedFactors_C_mul hc]

omit [Fintype K] [CharP K 2] in
theorem multK_C_mul {c : K} (hc : c ≠ 0) (F P : K[X]) :
    multK (Polynomial.C c * F) P = multK F P := by
  unfold multK; rw [normalizedFactors_C_mul hc]

omit [Fintype K] [CharP K 2] in
theorem sqfreePartK_C_mul {c : K} (hc : c ≠ 0) (F : K[X]) :
    sqfreePartK (Polynomial.C c * F) = sqfreePartK F := by
  unfold sqfreePartK; simp_rw [irredSuppK_C_mul hc, multK_C_mul hc]

omit [Fintype K] [CharP K 2] in
theorem sqfullPartK_C_mul {c : K} (hc : c ≠ 0) (F : K[X]) :
    sqfullPartK (Polynomial.C c * F) = sqfullPartK F := by
  unfold sqfullPartK; simp_rw [irredSuppK_C_mul hc, multK_C_mul hc]

omit [Fintype K] [CharP K 2] in
theorem j0SmoothSqfK_C_mul {c : K} (hc : c ≠ 0) (j₀ : ℕ) (F : K[X]) :
    j0SmoothSqfK j₀ (Polynomial.C c * F) = j0SmoothSqfK j₀ F := by
  unfold j0SmoothSqfK; rw [sqfreePartK_C_mul hc]

/-- **Exact degree-drop tail on `Polynomial.degreeLT K D`**:
`#{F ∈ degreeLT K D : F = 0 ∨ F.natDegree < D - κ₀} / q^D = q^{-κ₀}` whenever `κ₀ ≤ D`. -/
theorem card_degreeLTK_degDrop_div {D κ₀ : ℕ} (hκ : κ₀ ≤ D) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => F.1 = 0 ∨ F.1.natDegree < D - κ₀)).card : ℝ) / (qK K : ℝ) ^ D =
      (qK K : ℝ) ^ (-(κ₀ : ℤ)) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  let _ : Fintype (Polynomial.degreeLT K (D - κ₀)) := fintypeDegreeLTK K (D - κ₀)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hcard : ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => F.1 = 0 ∨ F.1.natDegree < D - κ₀)).card = qK K ^ (D - κ₀) := by
    rw [← card_degreeLTK (K := K) (D - κ₀), ← Finset.card_univ]
    refine Finset.card_bij (fun F hF => ⟨F.1, ?_⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (by injection h)) ?_
    · rcases (Finset.mem_filter.mp hF).2 with h0 | hlt
      · rw [h0]; exact Polynomial.mem_degreeLT.mpr (by simp)
      · exact mem_degreeLTK_of_natDegree_lt hlt
    · intro G _
      have hGD : G.1 ∈ Polynomial.degreeLT K D :=
        Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp G.2)
          (WithBot.coe_le_coe.mpr (Nat.sub_le D κ₀)))
      refine ⟨⟨G.1, hGD⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      by_cases h0 : G.1 = 0
      · exact Or.inl h0
      · exact Or.inr (natDegree_lt_of_mem_degreeLTK G.2 h0)
  rw [hcard, _root_.zpow_neg, zpow_natCast, Nat.cast_pow,
    show (qK K : ℝ) ^ D = (qK K : ℝ) ^ (D - κ₀) * (qK K : ℝ) ^ κ₀ by
      rw [← pow_add, Nat.sub_add_cancel hκ]]
  field_simp [hqpos.ne']

/-- Helper: cardinality of the monic slice `M ∈ MonicDegK K d` satisfying `P (C c * M)`. -/
private noncomputable def monicSliceCardK (d : ℕ) (P : K[X] → Prop) (c : Kˣ) : ℕ :=
  letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P (Polynomial.C (c : K) * M.1))).card

/-- **Sub-probability slice-lifting lemma on `Polynomial.degreeLT K D`**:
if every monic slice `(c : Kˣ, κ ∈ 1..κ₀)` has density `≤ B` for predicate `P`, then the density
of `{F ∈ degreeLT K D : F ≠ 0 ∧ D - κ₀ ≤ F.natDegree ∧ P F}` is also `≤ B` (zero constant loss!). -/
theorem card_degreeLTK_filter_le_of_monic_slices {D κ₀ : ℕ} (hκ : κ₀ ≤ D)
    (P : K[X] → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hslice : ∀ (c : Kˣ), ∀ κ ∈ Finset.Icc 1 κ₀,
      letI : Fintype (MonicDegK K (D - κ)) := fintypeMonicDegK K (D - κ)
      (((Finset.univ : Finset (MonicDegK K (D - κ))).filter
          (fun M => P (Polynomial.C (c : K) * M.1))).card : ℝ) /
        (qK K : ℝ) ^ (D - κ) ≤ B) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => F.1 ≠ 0 ∧ D - κ₀ ≤ F.1.natDegree ∧ P F.1)).card : ℝ) / (qK K : ℝ) ^ D ≤ B := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set S_flt := (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
    (fun F => F.1 ≠ 0 ∧ D - κ₀ ≤ F.1.natDegree ∧ P F.1)
  have hcard_eq : (S_flt.card : ℝ) =
      ∑ c : Kˣ, ∑ κ ∈ Finset.Icc 1 κ₀, (monicSliceCardK (D - κ) P c : ℝ) := by
    have hnat : S_flt.card = ∑ c : Kˣ, ∑ κ ∈ Finset.Icc 1 κ₀, monicSliceCardK (D - κ) P c := by
      set Sig := ((Finset.univ : Finset Kˣ) ×ˢ Finset.Icc 1 κ₀).sigma (fun ck =>
        letI : Fintype (MonicDegK K (D - ck.2)) := fintypeMonicDegK K (D - ck.2)
        (Finset.univ : Finset (MonicDegK K (D - ck.2))).filter
          (fun M => P (Polynomial.C (ck.1 : K) * M.1)))
      have hsig : Sig.card = ∑ c : Kˣ, ∑ κ ∈ Finset.Icc 1 κ₀, monicSliceCardK (D - κ) P c := by
        rw [Finset.card_sigma, Finset.sum_product]; rfl
      rw [← hsig]; symm
      refine Finset.card_bij
        (fun p hp => ⟨Polynomial.C (p.1.1 : K) * p.2.1, by
          have hκm := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp).1).2
          exact mem_degreeLTK_of_natDegree_lt
            (by rw [Polynomial.natDegree_C_mul p.1.1.ne_zero, p.2.2.2]; omega)⟩)
        ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
        have hκm := Finset.mem_Icc.mp (Finset.mem_product.mp hp1).2
        have hPp := (Finset.mem_filter.mp hp2).2
        have hne0 : Polynomial.C (p.1.1 : K) * p.2.1 ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr p.1.1.ne_zero) p.2.2.1.ne_zero
        have hdeg : (Polynomial.C (p.1.1 : K) * p.2.1).natDegree = D - p.1.2 := by
          rw [Polynomial.natDegree_C_mul p.1.1.ne_zero, p.2.2.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0, by dsimp only; rw [hdeg]; omega, hPp⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hval : Polynomial.C (p₁.1.1 : K) * p₁.2.1 = Polynomial.C (p₂.1.1 : K) * p₂.2.1 :=
          congrArg Subtype.val heq
        have hκ1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).1).2
        have hκ2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).1).2
        have hlc : (p₁.1.1 : K) = (p₂.1.1 : K) := by
          have h := congrArg Polynomial.leadingCoeff hval
          rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
            Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, p₁.2.2.1.leadingCoeff,
            p₂.2.2.1.leadingCoeff, mul_one, mul_one] at h
        have hceq : p₁.1.1 = p₂.1.1 := Units.ext hlc
        have hMeq : p₁.2.1 = p₂.2.1 :=
          mul_left_cancel₀ (Polynomial.C_ne_zero.mpr p₁.1.1.ne_zero) (hceq ▸ hval)
        have hκeq : p₁.1.2 = p₂.1.2 := by
          have hd : D - p₁.1.2 = D - p₂.1.2 := by rw [← p₁.2.2.2, ← p₂.2.2.2, hMeq]
          omega
        rcases p₁ with ⟨⟨c₁, k₁⟩, M₁⟩; rcases p₂ with ⟨⟨c₂, k₂⟩, M₂⟩
        dsimp only at hceq hκeq hMeq; subst hceq; subst hκeq
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hMeq))
      · intro F hF
        obtain ⟨hne0, hge, hPF⟩ := (Finset.mem_filter.mp hF).2
        have hlt := natDegree_lt_of_mem_degreeLTK F.2 hne0
        set c : Kˣ := Units.mk0 F.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hne0)
        set κ := D - F.1.natDegree
        have hκmem : κ ∈ Finset.Icc 1 κ₀ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        set M : K[X] := Polynomial.C (c : K)⁻¹ * F.1
        have hMm : M.Monic := by
          rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
          exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne0)
        have hMd : M.natDegree = D - κ := by
          rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; dsimp only [κ]; omega
        have hmul : Polynomial.C (c : K) * M = F.1 := by
          dsimp only [M]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
        let _ : Fintype (MonicDegK K (D - κ)) := fintypeMonicDegK K (D - κ)
        refine ⟨⟨(c, κ), ⟨M, hMm, hMd⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ c, hκmem⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hmul] using hPF⟩⟩,
          Subtype.ext hmul⟩
    exact_mod_cast hnat
  have hsum_weight : (∑ _c : Kˣ, ∑ κ ∈ Finset.Icc 1 κ₀, (qK K : ℝ) ^ (D - κ)) ≤ (qK K : ℝ) ^ D := by
    have hnat : (∑ _c : Kˣ, ∑ κ ∈ Finset.Icc 1 κ₀, qK K ^ (D - κ)) ≤ qK K ^ D := by
      have hgeom : ∀ k : ℕ, k ≤ D → (qK K - 1) * (∑ κ ∈ Finset.Icc 1 k, qK K ^ (D - κ)) + qK K ^ (D - k) =
          qK K ^ D := by
        intro k; induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
          have hstep : (qK K - 1) * qK K ^ (D - (k + 1)) + qK K ^ (D - (k + 1)) = qK K ^ (D - k) := by
            have hq1 : 1 ≤ qK K := le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K))
            have hsub : D - k = (D - (k + 1)) + 1 := by omega
            rw [hsub, pow_succ', ← Nat.add_one_mul, Nat.sub_add_cancel hq1]
          rw [hIcc, Finset.sum_insert hnot, mul_add]
          calc (qK K - 1) * qK K ^ (D - (k + 1)) + (qK K - 1) * (∑ κ ∈ Finset.Icc 1 k, qK K ^ (D - κ)) +
                qK K ^ (D - (k + 1))
              = (qK K - 1) * (∑ κ ∈ Finset.Icc 1 k, qK K ^ (D - κ)) +
                ((qK K - 1) * qK K ^ (D - (k + 1)) + qK K ^ (D - (k + 1))) := by ring
            _ = (qK K - 1) * (∑ κ ∈ Finset.Icc 1 k, qK K ^ (D - κ)) + qK K ^ (D - k) := by rw [hstep]
            _ = qK K ^ D := ih (by omega)
      have hcardK : Fintype.card Kˣ = qK K - 1 := Fintype.card_units K
      rw [Finset.sum_const, Finset.card_univ, hcardK, smul_eq_mul]
      have hg := hgeom κ₀ hκ; omega
    exact_mod_cast hnat
  rw [hcard_eq, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ D)]
  calc ∑ c : Kˣ, ∑ κ ∈ Finset.Icc 1 κ₀, (monicSliceCardK (D - κ) P c : ℝ)
      ≤ ∑ _c : Kˣ, ∑ κ ∈ Finset.Icc 1 κ₀, B * (qK K : ℝ) ^ (D - κ) :=
        Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun κ hκm => by
          have hs := hslice c κ hκm
          change (monicSliceCardK (D - κ) P c : ℝ) / (qK K : ℝ) ^ (D - κ) ≤ B at hs
          rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ (D - κ))] at hs))
    _ = B * ∑ _c : Kˣ, ∑ κ ∈ Finset.Icc 1 κ₀, (qK K : ℝ) ^ (D - κ) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ B * (qK K : ℝ) ^ D := mul_le_mul_of_nonneg_left hsum_weight hB

/-- Shifted prime-band density on `MonicDegK K d`:
`#{M ∈ MonicDegK K d : ∃ P ∈ irredSuppK (M + v), a ≤ deg P ≤ b} / q^d ≤ (b + 1 - a) / a`. -/
theorem card_monicDegK_exists_prime_band_le {d a b : ℕ} {v : K[X]}
    (hv : v.natDegree < d) (ha1 : 1 ≤ a) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (M.1 + v), a ≤ P.natDegree ∧ P.natDegree ≤ b)).card : ℝ) /
      (qK K : ℝ) ^ d ≤ ((b + 1 - a : ℕ) : ℝ) / (a : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P ∈ irredSuppK (M.1 + v), a ≤ P.natDegree ∧ P.natDegree ≤ b) ⊆
      (Finset.Icc a (min b d)).biUnion (fun p => (Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (M.1 + v), P.natDegree = p)) := by
    intro M hM
    obtain ⟨P, hP, hPa, hPb⟩ := (Finset.mem_filter.mp hM).2
    have hMdeg : (M.1 + v).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hv), M.2.2]
    have hM0 : M.1 + v ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hMdeg; omega
    have hPd : P.natDegree ≤ d := hMdeg ▸ Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hM0).mp hP).2.2 hM0
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hPa, le_min hPb hPd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M, ⟨P, hP, rfl⟩⟩⟩
  calc _ ≤ (∑ p ∈ Finset.Icc a (min b d), (((Finset.univ : Finset (MonicDegK K d)).filter
            (fun M => ∃ P ∈ irredSuppK (M.1 + v), P.natDegree = p)).card : ℝ)) / (qK K : ℝ) ^ d := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ = ∑ p ∈ Finset.Icc a (min b d), (((Finset.univ : Finset (MonicDegK K d)).filter
          (fun M => ∃ P ∈ irredSuppK (M.1 + v), P.natDegree = p)).card : ℝ) / (qK K : ℝ) ^ d :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _p ∈ Finset.Icc a (min b d), (1 : ℝ) / (a : ℝ) := Finset.sum_le_sum (fun p hp => by
        have hm := Finset.mem_Icc.mp hp
        refine (card_monicDegK_exists_prime_deg_le hv (by omega) (le_trans hm.2 (min_le_right _ _))).trans ?_
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm.1))
    _ = ((min b d + 1 - a : ℕ) : ℝ) / (a : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
    _ ≤ ((b + 1 - a : ℕ) : ℝ) / (a : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (show min b d + 1 - a ≤ b + 1 - a by omega)

/-- Shifted squarefull tail on `MonicDegK K d`. -/
theorem card_monicDegK_sqfull_shift_le {d hstar : ℕ} {v : K[X]} (hv : v.natDegree < d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => hstar < (sqfullPartK (M.1 + v)).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  set e := monicDegShiftEquivK hv
  have hcard : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => hstar < (sqfullPartK (M.1 + v)).natDegree)).card =
      ((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => hstar < (sqfullPartK M.1).natDegree)).card := by
    refine Finset.card_bij (fun F _ => e F) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro F hF
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, e, monicDegShiftEquivK, Equiv.coe_fn_mk] using hF
    · intro M hM
      refine ⟨e.symm M, ?_, e.apply_symm_apply M⟩
      have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
      have hM' : hstar < (sqfullPartK M.1).natDegree := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hM
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, heq] using hM'
  rw [hcard]; exact sqfull_monicDegK_tail d hstar

/-- Shifted Rankin `j₀`-smooth tail on `MonicDegK K d`. -/
theorem card_monicDegK_rankin_shift_le {d j₀ D₀ : ℕ} {v : K[X]} (hv : v.natDegree < d)
    {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => D₀ < (j0SmoothSqfK j₀ (M.1 + v)).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  set e := monicDegShiftEquivK hv
  have hcard : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => D₀ < (j0SmoothSqfK j₀ (M.1 + v)).natDegree)).card =
      ((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => D₀ < (j0SmoothSqfK j₀ M.1).natDegree)).card := by
    refine Finset.card_bij (fun F _ => e F) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro F hF
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, e, monicDegShiftEquivK, Equiv.coe_fn_mk] using hF
    · intro M hM
      refine ⟨e.symm M, ?_, e.apply_symm_apply M⟩
      have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
      have hM' : D₀ < (j0SmoothSqfK j₀ M.1).natDegree := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hM
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, heq] using hM'
  rw [hcard]; exact rankin_j0_smooth_tail_K d j₀ D₀ hα0

/-- Shifted prime-band density on `Polynomial.degreeLT K D` (outside degree-drop `κ > κ₀`). -/
theorem card_degreeLTK_exists_prime_band_le {D κ₀ a b : ℕ} {v : K[X]}
    (hκ : κ₀ ≤ D) (hv : v.natDegree < D - κ₀) (ha1 : 1 ≤ a) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => F.1 ≠ 0 ∧ D - κ₀ ≤ F.1.natDegree ∧
          ∃ P ∈ irredSuppK (F.1 + v), a ≤ P.natDegree ∧ P.natDegree ≤ b)).card : ℝ) /
      (qK K : ℝ) ^ D ≤ ((b + 1 - a : ℕ) : ℝ) / (a : ℝ) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  set Pred : K[X] → Prop := fun F => ∃ P ∈ irredSuppK (F + v), a ≤ P.natDegree ∧ P.natDegree ≤ b
  have hmain := card_degreeLTK_filter_le_of_monic_slices (K := K) (D := D) (κ₀ := κ₀) hκ Pred
    (B := ((b + 1 - a : ℕ) : ℝ) / (a : ℝ)) (by positivity) (fun c κ hκm => by
      have hκle := (Finset.mem_Icc.mp hκm).2
      have hv_sc : (Polynomial.C (c : K)⁻¹ * v).natDegree < D - κ :=
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
      have hpred : ∀ M : MonicDegK K (D - κ),
          irredSuppK (Polynomial.C (c : K) * M.1 + v) = irredSuppK (M.1 + Polynomial.C (c : K)⁻¹ * v) := fun M => by
        have heq : Polynomial.C (c : K) * M.1 + v =
            Polynomial.C (c : K) * (M.1 + Polynomial.C (c : K)⁻¹ * v) := by
          rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
        rw [heq, irredSuppK_C_mul c.ne_zero]
      refine le_trans (le_of_eq ?_) (card_monicDegK_exists_prime_band_le (d := D - κ) (a := a) (b := b) hv_sc ha1)
      congr 3; ext M; simp [Pred, hpred M])
  refine le_trans (le_of_eq ?_) hmain
  congr 3; ext F; simp [Pred]

/-- Shifted squarefull tail on `Polynomial.degreeLT K D` (outside degree-drop `κ > κ₀`). -/
theorem card_degreeLTK_sqfull_shift_le {D κ₀ hstar : ℕ} {v : K[X]}
    (hκ : κ₀ ≤ D) (hv : v.natDegree < D - κ₀) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => F.1 ≠ 0 ∧ D - κ₀ ≤ F.1.natDegree ∧
          hstar < (sqfullPartK (F.1 + v)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Pred : K[X] → Prop := fun F => hstar < (sqfullPartK (F + v)).natDegree
  have hmain := card_degreeLTK_filter_le_of_monic_slices (K := K) (D := D) (κ₀ := κ₀) hκ Pred
    (B := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2))
    (by positivity) (fun c κ hκm => by
      have hκle := (Finset.mem_Icc.mp hκm).2
      have hv_sc : (Polynomial.C (c : K)⁻¹ * v).natDegree < D - κ :=
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
      have hpred : ∀ M : MonicDegK K (D - κ),
          sqfullPartK (Polynomial.C (c : K) * M.1 + v) = sqfullPartK (M.1 + Polynomial.C (c : K)⁻¹ * v) := fun M => by
        have heq : Polynomial.C (c : K) * M.1 + v =
            Polynomial.C (c : K) * (M.1 + Polynomial.C (c : K)⁻¹ * v) := by
          rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
        rw [heq, sqfullPartK_C_mul c.ne_zero]
      refine le_trans (le_of_eq ?_) (card_monicDegK_sqfull_shift_le (d := D - κ) (hstar := hstar) hv_sc)
      congr 3; ext M; simp [Pred, hpred M])
  refine le_trans (le_of_eq ?_) hmain
  congr 3; ext F; simp [Pred]

/-- Shifted Rankin `j₀`-smooth tail on `Polynomial.degreeLT K D` (outside degree-drop `κ > κ₀`). -/
theorem card_degreeLTK_rankin_shift_le {D κ₀ j₀ D₀ : ℕ} {v : K[X]}
    (hκ : κ₀ ≤ D) (hv : v.natDegree < D - κ₀) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => F.1 ≠ 0 ∧ D - κ₀ ≤ F.1.natDegree ∧
          D₀ < (j0SmoothSqfK j₀ (F.1 + v)).natDegree)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Pred : K[X] → Prop := fun F => D₀ < (j0SmoothSqfK j₀ (F + v)).natDegree
  have hmain := card_degreeLTK_filter_le_of_monic_slices (K := K) (D := D) (κ₀ := κ₀) hκ Pred
    (B := (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))))
    (by positivity) (fun c κ hκm => by
      have hκle := (Finset.mem_Icc.mp hκm).2
      have hv_sc : (Polynomial.C (c : K)⁻¹ * v).natDegree < D - κ :=
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by omega)
      have hpred : ∀ M : MonicDegK K (D - κ),
          j0SmoothSqfK j₀ (Polynomial.C (c : K) * M.1 + v) =
            j0SmoothSqfK j₀ (M.1 + Polynomial.C (c : K)⁻¹ * v) := fun M => by
        have heq : Polynomial.C (c : K) * M.1 + v =
            Polynomial.C (c : K) * (M.1 + Polynomial.C (c : K)⁻¹ * v) := by
          rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
        rw [heq, j0SmoothSqfK_C_mul c.ne_zero]
      refine le_trans (le_of_eq ?_) (card_monicDegK_rankin_shift_le (d := D - κ) (j₀ := j₀) (D₀ := D₀) hv_sc hα0)
      congr 3; ext M; simp [Pred, hpred M])
  refine le_trans (le_of_eq ?_) hmain
  congr 3; ext F; simp [Pred]

/-! ## §4. Bad-Row / Bad-Column Sets (`E₁`, `E₀`), Density Bounds & Step-1 Good-Row `O(m^{-A})` Bounds -/

/-- Distinct even-part shifts `u = split0K (h i)` for `i : Fin L` (column conductors in Step 2). -/
noncomputable def evenShiftsK {L : ℕ} (h : Fin L → K[X]) : Finset K[X] :=
  Finset.univ.image (fun i => split0K (h i))

theorem evenShiftsK_card_le {L : ℕ} (h : Fin L → K[X]) : (evenShiftsK h).card ≤ L := by
  unfold evenShiftsK
  simpa using (Finset.card_image_le (f := fun i => split0K (h i)) (s := Finset.univ))

theorem evenShiftsK_deg_le {L : ℕ} (h : Fin L → K[X]) {u : K[X]} (hu : u ∈ evenShiftsK h) :
    u.natDegree ≤ shiftMaxDegK h := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact (splitK_deg_le_shiftMaxDegK h i).1

/-- Generic bad-polynomial predicate for a shift set `U : Finset K[X]`, squarefull cap `hstar`,
`j₀`-smooth cap `D₀`, top prime band `[aTop, bTop]`, and mid prime band `[aMid, bMid]`. -/
def isBadPolyBandsK (U : Finset K[X]) (j₀ hstar D₀ aTop bTop aMid bMid : ℕ) (F : K[X]) : Prop :=
  ∃ v ∈ U,
    hstar < (sqfullPartK (F + v)).natDegree ∨
    D₀ < (j0SmoothSqfK j₀ (F + v)).natDegree ∨
    (∃ P ∈ irredSuppK (F + v), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop) ∨
    (∃ P ∈ irredSuppK (F + v), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)

/-- Bad-row predicate for odd degree `n = 2m + 1` (`F₁ ∈ MonicDegK K m`, `mBox = m + 1`). -/
def isBadRowOddK {L : ℕ} (h : Fin L → K[X]) (m j₁ K_gap hstar D₀ : ℕ) (F₁ : K[X]) : Prop :=
  isBadPolyBandsK (fibreShiftsK h) j₁ hstar D₀
    ((m + 1) - K_gap) m (((m + 1) - K_gap) / 2) ((m + 2) / 2) F₁

/-- Bad-row predicate for even degree `n = 2m` (`F₁ ∈ degreeLT K m`, degree-drop cutoff `κ₀`,
uniformly covering `mBox = m - (2 * Kcod - 1)` for all `1 ≤ Kcod ≤ κ₀`). -/
def isBadRowEvenK {L : ℕ} (h : Fin L → K[X]) (m κ₀ j₁ K_gap hstar D₀ : ℕ) (F₁ : K[X]) : Prop :=
  (F₁ = 0 ∨ F₁.natDegree < m - κ₀) ∨
  isBadPolyBandsK (fibreShiftsK h) j₁ hstar D₀
    (m - (2 * κ₀ + K_gap)) m ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) F₁

/-- Bad-column predicate for even degree `n = 2m` (`F₀ ∈ MonicDegK K m`, Step 2 `mBox = m - 1`). -/
def isBadColEvenK {L : ℕ} (h : Fin L → K[X]) (m j₂ K_gap hstar D₀ : ℕ) (F₀ : K[X]) : Prop :=
  isBadPolyBandsK (evenShiftsK h) j₂ hstar D₀
    (m - 1 - K_gap) m ((m - 1 - K_gap) / 2) (m / 2) F₀

/-- Bad-column predicate for odd degree `n = 2m + 1` (`F₀ ∈ degreeLT K (m + 1)`, degree-drop
cutoff `κ₀`, uniformly covering `mBox = m - 2 * κ_max` for all `1 ≤ κ_max ≤ κ₀`). -/
def isBadColOddK {L : ℕ} (h : Fin L → K[X]) (m κ₀ j₂ K_gap hstar D₀ : ℕ) (F₀ : K[X]) : Prop :=
  (F₀ = 0 ∨ F₀.natDegree < (m + 1) - κ₀) ∨
  isBadPolyBandsK (evenShiftsK h) j₂ hstar D₀
    (m - (2 * κ₀ + K_gap)) (m + 1) ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) F₀

/-- Unified density bound for `isBadPolyBandsK` on `MonicDegK K d`. -/
theorem density_isBadPolyBandsK_monic {d j₀ hstar D₀ aTop bTop aMid bMid : ℕ}
    {U : Finset K[X]} (hUdeg : ∀ v ∈ U, v.natDegree < d)
    (haTop : 1 ≤ aTop) (haMid : 1 ≤ aMid) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => isBadPolyBandsK U j₀ hstar D₀ aTop bTop aMid bMid M.1)).card : ℝ) /
      (qK K : ℝ) ^ d ≤
      (U.card : ℝ) *
        ((1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ)) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Bad := (Finset.univ : Finset (MonicDegK K d)).filter
    (fun M => isBadPolyBandsK U j₀ hstar D₀ aTop bTop aMid bMid M.1)
  have hcov : Bad ⊆ U.biUnion (fun v =>
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (M.1 + v)).natDegree)) ∪
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (M.1 + v)).natDegree)) ∪
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)) ∪
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid))) := by
    intro M hM
    obtain ⟨v, hv, hdisj⟩ := (Finset.mem_filter.mp hM).2
    refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    rcases hdisj with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h3⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h4⟩)
  have hcard_le : (Bad.card : ℝ) ≤ ∑ v ∈ U,
      ((((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (M.1 + v)).natDegree)).card : ℝ) +
       (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (M.1 + v)).natDegree)).card : ℝ) +
       (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)).card : ℝ) +
       (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)).card : ℝ)) := by
    have hnat : Bad.card ≤ ∑ v ∈ U,
        (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (M.1 + v)).natDegree)).card +
         ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (M.1 + v)).natDegree)).card +
         ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)).card +
         ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)).card) := by
      refine ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun v _ => ?_))
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
    exact_mod_cast hnat
  calc (Bad.card : ℝ) / (qK K : ℝ) ^ d
      ≤ (∑ v ∈ U,
          ((((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (M.1 + v)).natDegree)).card : ℝ) +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (M.1 + v)).natDegree)).card : ℝ) +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)).card : ℝ) +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)).card : ℝ))) /
          (qK K : ℝ) ^ d := div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ v ∈ U,
          ((((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (M.1 + v)).natDegree)).card : ℝ) / (qK K : ℝ) ^ d +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (M.1 + v)).natDegree)).card : ℝ) / (qK K : ℝ) ^ d +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)).card : ℝ) / (qK K : ℝ) ^ d +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (M.1 + v), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)).card : ℝ) / (qK K : ℝ) ^ d) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ ∑ _v ∈ U,
          ((1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
           (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
           ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
           ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ)) :=
        Finset.sum_le_sum (fun v hv =>
          add_le_add (add_le_add (add_le_add
            (card_monicDegK_sqfull_shift_le (hUdeg v hv))
            (card_monicDegK_rankin_shift_le (hUdeg v hv) hα0))
            (card_monicDegK_exists_prime_band_le (hUdeg v hv) haTop))
            (card_monicDegK_exists_prime_band_le (hUdeg v hv) haMid))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Unified density bound for `(degDrop ∨ isBadPolyBandsK)` on `Polynomial.degreeLT K D`. -/
theorem density_degDrop_or_isBadPolyBandsK_degreeLT {D κ₀ j₀ hstar D₀ aTop bTop aMid bMid : ℕ}
    {U : Finset K[X]} (hκ : κ₀ ≤ D) (hUdeg : ∀ v ∈ U, v.natDegree < D - κ₀)
    (haTop : 1 ≤ aTop) (haMid : 1 ≤ aMid) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => (F.1 = 0 ∨ F.1.natDegree < D - κ₀) ∨
          isBadPolyBandsK U j₀ hstar D₀ aTop bTop aMid bMid F.1)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (qK K : ℝ) ^ (-(κ₀ : ℤ)) +
      (U.card : ℝ) *
        ((1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Drop := (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
    (fun F => F.1 = 0 ∨ F.1.natDegree < D - κ₀)
  set Good := (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
    (fun F => F.1 ≠ 0 ∧ D - κ₀ ≤ F.1.natDegree ∧
      isBadPolyBandsK U j₀ hstar D₀ aTop bTop aMid bMid F.1)
  have hsub : (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => (F.1 = 0 ∨ F.1.natDegree < D - κ₀) ∨
        isBadPolyBandsK U j₀ hstar D₀ aTop bTop aMid bMid F.1) ⊆ Drop ∪ Good := by
    intro F hF
    rcases (Finset.mem_filter.mp hF).2 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, h1⟩)
    · by_cases hd : F.1 = 0 ∨ F.1.natDegree < D - κ₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hd⟩)
      · push Not at hd
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hd.1, hd.2, h2⟩)
  have hGood_le : (Good.card : ℝ) / (qK K : ℝ) ^ D ≤
      (U.card : ℝ) *
        ((1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ)) := by
    refine card_degreeLTK_filter_le_of_monic_slices hκ _ (by positivity) (fun c κ hκm => ?_)
    have hκle := (Finset.mem_Icc.mp hκm).2
    set Uc := U.image (fun v => Polynomial.C (c : K)⁻¹ * v)
    have hUc_deg : ∀ w ∈ Uc, w.natDegree < D - κ := fun w hw => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by have := hUdeg v hv; omega)
    have hpred : ∀ M : MonicDegK K (D - κ),
        isBadPolyBandsK U j₀ hstar D₀ aTop bTop aMid bMid (Polynomial.C (c : K) * M.1) ↔
        isBadPolyBandsK Uc j₀ hstar D₀ aTop bTop aMid bMid M.1 := fun M => by
      constructor
      · rintro ⟨v, hv, hdisj⟩
        have heq : Polynomial.C (c : K) * M.1 + v =
            Polynomial.C (c : K) * (M.1 + Polynomial.C (c : K)⁻¹ * v) := by
          rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
        rw [heq, sqfullPartK_C_mul c.ne_zero, j0SmoothSqfK_C_mul c.ne_zero, irredSuppK_C_mul c.ne_zero] at hdisj
        exact ⟨Polynomial.C (c : K)⁻¹ * v, Finset.mem_image.mpr ⟨v, hv, rfl⟩, hdisj⟩
      · rintro ⟨w, hw, hdisj⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        have heq : Polynomial.C (c : K) * M.1 + v =
            Polynomial.C (c : K) * (M.1 + Polynomial.C (c : K)⁻¹ * v) := by
          rw [mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
        refine ⟨v, hv, ?_⟩
        rw [heq, sqfullPartK_C_mul c.ne_zero, j0SmoothSqfK_C_mul c.ne_zero, irredSuppK_C_mul c.ne_zero]
        exact hdisj
    simp_rw [hpred]
    refine (density_isBadPolyBandsK_monic hUc_deg haTop haMid hα0).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_image_le) (by positivity)
  have hcard_un : (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => (F.1 = 0 ∨ F.1.natDegree < D - κ₀) ∨
        isBadPolyBandsK U j₀ hstar D₀ aTop bTop aMid bMid F.1)).card : ℝ) ≤
      (Drop.card : ℝ) + (Good.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc _ ≤ ((Drop.card : ℝ) + (Good.card : ℝ)) / (qK K : ℝ) ^ D :=
        div_le_div_of_nonneg_right hcard_un (by positivity)
    _ = (Drop.card : ℝ) / (qK K : ℝ) ^ D + (Good.card : ℝ) / (qK K : ℝ) ^ D := add_div _ _ _
    _ ≤ _ := by rw [card_degreeLTK_degDrop_div hκ]; linarith

/-- Explicit density bound for `isBadRowOddK` on `MonicDegK K m`. -/
theorem density_isBadRowOddK {L m j₁ K_gap hstar D₀ : ℕ} {h : Fin L → K[X]}
    (hmH : shiftMaxDegK h < m) (hKtop : 2 * K_gap ≤ m) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddK h m j₁ K_gap hstar D₀ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
      (L : ℝ) *
        ((1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) +
         ((K_gap : ℝ) / ((m + 1 - K_gap : ℕ) : ℝ)) +
         (((m + 2) / 2 + 1 - ((m + 1) - K_gap) / 2 : ℕ) : ℝ) / ((((m + 1) - K_gap) / 2 : ℕ) : ℝ)) := by
  have hm2 : 2 ≤ m + 1 - K_gap := by omega
  have hUdeg : ∀ v ∈ fibreShiftsK h, v.natDegree < m := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h i).2 hmH
  have hmain := density_isBadPolyBandsK_monic (K := K) (d := m) (j₀ := j₁) (hstar := hstar) (D₀ := D₀)
    (aTop := (m + 1) - K_gap) (bTop := m) (aMid := ((m + 1) - K_gap) / 2) (bMid := (m + 2) / 2)
    hUdeg (by omega) (by omega) hα0
  have htop_eq : ((m + 1 - (m + 1 - K_gap) : ℕ) : ℝ) = (K_gap : ℝ) := by
    exact_mod_cast (by omega : m + 1 - (m + 1 - K_gap) = K_gap)
  rw [htop_eq] at hmain
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (show ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) by exact_mod_cast fibreShiftsK_card_le h) (by positivity))

/-- Explicit density bound for `isBadRowEvenK` on `Polynomial.degreeLT K m`. -/
theorem density_isBadRowEvenK {L m κ₀ j₁ K_gap hstar D₀ : ℕ} {h : Fin L → K[X]}
    (hκ : κ₀ ≤ m) (hmH : shiftMaxDegK h < m - κ₀) (hKtop : 2 * (2 * κ₀ + K_gap) + 2 ≤ m)
    {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenK h m κ₀ j₁ K_gap hstar D₀ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
      (qK K : ℝ) ^ (-(κ₀ : ℤ)) +
      (L : ℝ) *
        ((1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₁ : ℝ) * (qK K : ℝ) ^ (α * (j₁ : ℝ))) +
         (((2 * κ₀ + K_gap + 1 : ℕ) : ℝ) / ((m - (2 * κ₀ + K_gap) : ℕ) : ℝ)) +
         (((m + 1) / 2 + 1 - (m - (2 * κ₀ + K_gap)) / 2 : ℕ) : ℝ) / (((m - (2 * κ₀ + K_gap)) / 2 : ℕ) : ℝ)) := by
  have hUdeg : ∀ v ∈ fibreShiftsK h, v.natDegree < m - κ₀ := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h i).2 hmH
  have hmain := density_degDrop_or_isBadPolyBandsK_degreeLT (K := K) (D := m) (κ₀ := κ₀)
    (j₀ := j₁) (hstar := hstar) (D₀ := D₀)
    (aTop := m - (2 * κ₀ + K_gap)) (bTop := m)
    (aMid := (m - (2 * κ₀ + K_gap)) / 2) (bMid := (m + 1) / 2)
    hκ hUdeg (by omega) (by omega) hα0
  have htop_eq : ((m + 1 - (m - (2 * κ₀ + K_gap)) : ℕ) : ℝ) = ((2 * κ₀ + K_gap + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 1 - (m - (2 * κ₀ + K_gap)) = 2 * κ₀ + K_gap + 1)
  rw [htop_eq] at hmain
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hfeq : (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun F₁ => isBadRowEvenK h m κ₀ j₁ K_gap hstar D₀ F₁.1) =
      (Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun F => (F.1 = 0 ∨ F.1.natDegree < m - κ₀) ∨
        isBadPolyBandsK (fibreShiftsK h) j₁ hstar D₀
          (m - (2 * κ₀ + K_gap)) m ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) F.1) := by
    ext F; simp [isBadRowEvenK]
  rw [hfeq]
  exact hmain.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right
      (show ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) by exact_mod_cast fibreShiftsK_card_le h) (by positivity)))

/-- Explicit density bound for `isBadColEvenK` on `MonicDegK K m`. -/
theorem density_isBadColEvenK {L m j₂ K_gap hstar D₀ : ℕ} {h : Fin L → K[X]}
    (hmH : shiftMaxDegK h < m) (hKtop : 2 * (K_gap + 1) + 2 ≤ m) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
      (L : ℝ) *
        ((1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₂ : ℝ) * (qK K : ℝ) ^ (α * (j₂ : ℝ))) +
         (((K_gap + 2 : ℕ) : ℝ) / ((m - 1 - K_gap : ℕ) : ℝ)) +
         ((m / 2 + 1 - (m - 1 - K_gap) / 2 : ℕ) : ℝ) / (((m - 1 - K_gap) / 2 : ℕ) : ℝ)) := by
  have hUdeg : ∀ u ∈ evenShiftsK h, u.natDegree < m := fun u hu =>
    lt_of_le_of_lt (evenShiftsK_deg_le h hu) hmH
  have hmain := density_isBadPolyBandsK_monic (K := K) (d := m) (j₀ := j₂) (hstar := hstar) (D₀ := D₀)
    (aTop := m - 1 - K_gap) (bTop := m) (aMid := (m - 1 - K_gap) / 2) (bMid := m / 2)
    hUdeg (by omega) (by omega) hα0
  have htop_eq : ((m + 1 - (m - 1 - K_gap) : ℕ) : ℝ) = ((K_gap + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : m + 1 - (m - 1 - K_gap) = K_gap + 2)
  rw [htop_eq] at hmain
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  exact hmain.trans (mul_le_mul_of_nonneg_right
    (show ((evenShiftsK h).card : ℝ) ≤ (L : ℝ) by exact_mod_cast evenShiftsK_card_le h) (by positivity))

/-- Explicit density bound for `isBadColOddK` on `Polynomial.degreeLT K (m + 1)`. -/
theorem density_isBadColOddK {L m κ₀ j₂ K_gap hstar D₀ : ℕ} {h : Fin L → K[X]}
    (hκ : κ₀ ≤ m + 1) (hmH : shiftMaxDegK h < (m + 1) - κ₀) (hKtop : 2 * (2 * κ₀ + K_gap) + 2 ≤ m)
    {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      (qK K : ℝ) ^ (-(κ₀ : ℤ)) +
      (L : ℝ) *
        ((1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₂ : ℝ) * (qK K : ℝ) ^ (α * (j₂ : ℝ))) +
         (((2 * κ₀ + K_gap + 2 : ℕ) : ℝ) / ((m - (2 * κ₀ + K_gap) : ℕ) : ℝ)) +
         (((m + 1) / 2 + 1 - (m - (2 * κ₀ + K_gap)) / 2 : ℕ) : ℝ) / (((m - (2 * κ₀ + K_gap)) / 2 : ℕ) : ℝ)) := by
  have hUdeg : ∀ u ∈ evenShiftsK h, u.natDegree < (m + 1) - κ₀ := fun u hu =>
    lt_of_le_of_lt (evenShiftsK_deg_le h hu) hmH
  have hmain := density_degDrop_or_isBadPolyBandsK_degreeLT (K := K) (D := m + 1) (κ₀ := κ₀)
    (j₀ := j₂) (hstar := hstar) (D₀ := D₀)
    (aTop := m - (2 * κ₀ + K_gap)) (bTop := m + 1)
    (aMid := (m - (2 * κ₀ + K_gap)) / 2) (bMid := (m + 1) / 2)
    hκ hUdeg (by omega) (by omega) hα0
  have htop_eq : (((m + 1) + 1 - (m - (2 * κ₀ + K_gap)) : ℕ) : ℝ) = ((2 * κ₀ + K_gap + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (m + 1) + 1 - (m - (2 * κ₀ + K_gap)) = 2 * κ₀ + K_gap + 2)
  rw [htop_eq] at hmain
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hfeq : (Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
      (fun F₀ => isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1) =
      (Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
      (fun F => (F.1 = 0 ∨ F.1.natDegree < (m + 1) - κ₀) ∨
        isBadPolyBandsK (evenShiftsK h) j₂ hstar D₀
          (m - (2 * κ₀ + K_gap)) (m + 1) ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) F.1) := by
    ext F; simp [isBadColOddK]
  rw [hfeq]
  exact hmain.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right
      (show ((evenShiftsK h).card : ℝ) ≤ (L : ℝ) by exact_mod_cast evenShiftsK_card_le h) (by positivity)))

/-! ### Step 1 Good-Row Uniform `O_{q,h}(1 / m^A)` Bounds -/

private theorem largePrimesK_sum_le {L d j₀ : ℕ} (h : Fin L → K[X]) {M : K[X]}
    (hM_mon : ∀ v ∈ fibreShiftsK h, (M + v).Monic ∧ (M + v).natDegree = d) :
    (∑ P ∈ largePrimesK h M j₀, P.natDegree) ≤ L * d := by
  have hsum_biUnion : ∀ (s : Finset K[X]) (t : K[X] → Finset K[X]),
      (∑ x ∈ s.biUnion t, x.natDegree) ≤ ∑ i ∈ s, ∑ x ∈ t i, x.natDegree := fun s t => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := Polynomial.natDegree); omega
  calc (∑ P ∈ largePrimesK h M j₀, P.natDegree)
      ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (M + v))).filter
          (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h)), P.natDegree :=
        hsum_biUnion _ _
    _ ≤ ∑ _v ∈ fibreShiftsK h, d := Finset.sum_le_sum (fun v hv => by
        set Ssf := irredSuppK (sqfreePartK (M + v))
        calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (sqfreePartK (M + v)).natDegree := by
              rw [sqfreePartK_eq_prod_irredSuppK,
                Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
          _ ≤ d := by
              rw [← (hM_mon v hv).2]
              exact Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK (M + v), monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v hv).1⟩
                (hM_mon v hv).1.ne_zero)
    _ = (fibreShiftsK h).card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L * d := Nat.mul_le_mul_right d (fibreShiftsK_card_le h)

private theorem largePrimesK_sum_ge_of_one_fibre {L d mBox j₀ hstar D₀ : ℕ} (hL : 1 ≤ L)
    (h : Fin L → K[X]) {M : K[X]}
    (hM_mon : ∀ v ∈ fibreShiftsK h, (M + v).Monic ∧ (M + v).natDegree = d)
    (hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (M + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₀ (M + v)).natDegree ≤ D₀)
    (hR_le : (badShiftPolyK h).natDegree + hstar + D₀ + (mBox + 1) / 2 ≤ d) :
    (mBox + 1) / 2 ≤ ∑ P ∈ largePrimesK h M j₀, P.natDegree := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
  set Ssf := irredSuppK (sqfreePartK (M + v₀))
  set S₁ := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h))
  have htot : d = (sqfullPartK (M + v₀)).natDegree + ∑ P ∈ Ssf, P.natDegree := by
    have h1 := monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v₀ hv₀).1
    have h2 : (M + v₀).natDegree = (sqfreePartK (M + v₀)).natDegree + (sqfullPartK (M + v₀)).natDegree := by
      conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
    have h3 : (sqfreePartK (M + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      rw [sqfreePartK_eq_prod_irredSuppK]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
    rw [(hM_mon v₀ hv₀).2] at h2; omega
  have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPolyK h), P.natDegree) ≤ (badShiftPolyK h).natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
      (S := Ssf.filter (fun P => P ∣ badShiftPolyK h))
      (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1) (badShiftPolyK h)).mpr
      (fun _ hP => (Finset.mem_filter.mp hP).2)) (badShiftPolyK_ne_zero h)
    rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
  have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) ≤ D₀ := by
    have hdeg : (j0SmoothSqfK j₀ (M + v₀)).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
      unfold j0SmoothSqfK
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    rw [← hdeg]; exact hsm v₀ hv₀
  have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪ Ssf.filter (fun P => P ∣ badShiftPolyK h) :=
    fun P hP => by
      by_cases h1 : P.natDegree ≤ j₀
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
      · by_cases h2 : P ∣ badShiftPolyK h
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
  have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPolyK h), P.natDegree) := by
    have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
    have h2 := Finset.sum_union_inter (s₁ := S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀))
      (s₂ := Ssf.filter (fun P => P ∣ badShiftPolyK h)) (f := Polynomial.natDegree)
    have h3 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₀)) (f := Polynomial.natDegree)
    omega
  have hS1_sub : S₁ ⊆ largePrimesK h M j₀ := fun P hP =>
    Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  have hS1_le := Finset.sum_le_sum_of_subset hS1_sub (f := Polynomial.natDegree)
  have := hsqf v₀ hv₀
  omega

/-- Maximum degree of `badShiftPolyK` across all unit scalings `c : Kˣ`
(`h_c i = C (c⁻¹ ^ 2) * h i`). Depends only on `(K, L, h)`, independent of `m`. -/
noncomputable def badShiftDegMaxK {L : ℕ} (h : Fin L → K[X]) : ℕ :=
  (Finset.univ : Finset Kˣ).sup
    (fun c => (badShiftPolyK (fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i)).natDegree)

theorem badShiftPolyK_scaled_natDegree_le_max {L : ℕ} (h : Fin L → K[X]) (c : Kˣ) :
    (badShiftPolyK (fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i)).natDegree ≤ badShiftDegMaxK h :=
  Finset.le_sup (f := fun u : Kˣ => (badShiftPolyK (fun i => Polynomial.C ((u : K)⁻¹ ^ 2) * h i)).natDegree)
    (Finset.mem_univ c)

theorem badShiftPolyK_natDegree_le_max {L : ℕ} (h : Fin L → K[X]) :
    (badShiftPolyK h).natDegree ≤ badShiftDegMaxK h := by
  have h1 := badShiftPolyK_scaled_natDegree_le_max h 1
  simpa using h1

/-- **Step 1 Odd Good-Row `O_{q,h}(1 / m^A)` Bound** (used with `A = 3`):
every good row `F₁ : MonicDegK K m` (not in `isBadRowOddK`) satisfies
`|oddFibreSumK h m F₁| / q^{m + 1} ≤ vdcPowConst (2 * L) L L / m^A`. -/
theorem good_row_odd_avg_le_pow {L A E_A m j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm48 : 48 ≤ m) (hmH : shiftMaxDegK h + 1 ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : K_gap ≤ m + 1)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ (m + 1) / 6)
    (hpack_fit : (2 * L + 1) * j₁ ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : MonicDegK K m}
    (hgood : ¬ isBadRowOddK h m j₁ K_gap hstar D₀ F₁.1) :
    (|oddFibreSumK h m F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hM_mon : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := by have := (splitK_deg_le_shiftMaxDegK h i).2; omega
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  unfold isBadRowOddK isBadPolyBandsK at hgood; push Not at hgood
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar :=
    fun v hv => (hgood v hv).1
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (F₁.1 + v)).natDegree ≤ D₀ :=
    fun v hv => (hgood v hv).2.1
  set S_lp := largePrimesK h F₁.1 j₁
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [← (hM_mon v hv).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hM_mon v hv).1.ne_zero).mp hPsf).2.2
      (hM_mon v hv).1.ne_zero
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m + 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood v hv).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m + 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m + 2) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood v hv).2.2.2 P hPsf h1; omega
  have hS_sum_ge : (m + 1 + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    largePrimesK_sum_ge_of_one_fibre hL h hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
      omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m + 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ m + 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildSplitOfTargetK h (fun v hv => (hM_mon v hv).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := largePrimesK_sum_le h hM_mon
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have : m - (m + 1) = 0 := by omega
      rw [this, zero_add]; exact hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRgap : (m + 1) / 16 ≤ (m + 1) - 2 * S.R.natDegree := by
    have hRp := (smallBadModK_props h (fun v hv => (hM_mon v hv).1) hsqf hsm).2.1
    change (m + 1) / 16 ≤ (m + 1) - 2 * (smallBadModK h F₁.1 j₁).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-(((m + 1) - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ (m + 1) - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ m + 1 ∧ (m + 1) / 6 - 1 ≤ (m + 1) - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega, by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16⟩
  exact (odd_avg_le_splitVdCRhs_K hinj hmH S).trans
    (splitVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)

/-- **Step 1 Even Good-Row `O_{q,h}(1 / m^A)` Bound** (used with `A = 3`):
every good row `F₁ : Polynomial.degreeLT K m` (not in `isBadRowEvenK`) satisfies
`|evenFibreSumK h m F₁| / q^m ≤ vdcPowConst (2 * L) L L / m^A`. -/
theorem good_row_even_avg_le_pow {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : 2 * κ₀ + 2 + shiftMaxDegK h ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : badShiftDegMaxK h + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadRowEvenK h m κ₀ j₁ K_gap hstar D₀ F₁.1) :
    (|evenFibreSumK h m F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadRowEvenK isBadPolyBandsK at hgood; push Not at hgood
  obtain ⟨⟨hne0, hdeg_ge⟩, hgood_v⟩ := hgood
  have hdeg_lt : F₁.1.natDegree < m := natDegree_lt_of_mem_degreeLTK F₁.2 hne0
  set c : Kˣ := Units.mk0 F₁.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hne0)
  set Kcod := m - F₁.1.natDegree
  have hKcod1 : 1 ≤ Kcod := by omega
  have hKcod_le : Kcod ≤ κ₀ := by omega
  set M_poly : K[X] := Polynomial.C (c : K)⁻¹ * F₁.1
  have hMm : M_poly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne0)
  have hMd : M_poly.natDegree = m - Kcod := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; omega
  set M : MonicDegK K (m - Kcod) := ⟨M_poly, hMm, hMd⟩
  have hF1_eq : F₁.1 = Polynomial.C (c : K) * M.1 := by
    dsimp only [M, M_poly]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  set hc_fn : Fin L → K[X] := fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i
  set mBox := m - (2 * Kcod - 1)
  have hmBox_ge : m - 2 * κ₀ ≤ mBox := by dsimp only [mBox]; omega
  have hsp_c : ∀ i : Fin L, split1K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split1K (h i) := fun i => by
    have := frobenius_split_unique_K (F₀ := split0K (hc_fn i)) (F₁ := split1K (hc_fn i))
      (G₀ := Polynomial.C (c : K)⁻¹ * split0K (h i)) (G₁ := Polynomial.C (c : K)⁻¹ * split1K (h i)) (by
        rw [← frobenius_split_exists_K (hc_fn i), mul_pow, mul_pow, ← Polynomial.C_pow]
        dsimp only [hc_fn]
        conv_lhs => rw [frobenius_split_exists_K (h i)]
        ring)
    exact this.2
  have hM_mon : ∀ w ∈ fibreShiftsK hc_fn, (M.1 + w).Monic ∧ (M.1 + w).natDegree = m - Kcod := by
    intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    have hwd : (split1K (hc_fn i)).natDegree < m - Kcod := by
      rw [hsp_c i]
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (by have := (splitK_deg_le_shiftMaxDegK h i).2; omega)
    have hlt : (split1K (hc_fn i)).degree < M.1.degree := by
      rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hwd)
    exact ⟨M.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hwd), M.2.2]⟩
  have hlift : ∀ w ∈ fibreShiftsK hc_fn, ∃ v ∈ fibreShiftsK h,
      F₁.1 + v = Polynomial.C (c : K) * (M.1 + w) := fun w hw => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨split1K (h i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
    rw [hF1_eq, hsp_c i, mul_add]
    congr 1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  have hsqf : ∀ w ∈ fibreShiftsK hc_fn, (sqfullPartK (M.1 + w)).natDegree ≤ hstar := fun w hw => by
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have := (hgood_v v hv).1; rwa [heq, sqfullPartK_C_mul c.ne_zero] at this
  have hsm : ∀ w ∈ fibreShiftsK hc_fn, (j0SmoothSqfK j₁ (M.1 + w)).natDegree ≤ D₀ := fun w hw => by
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have := (hgood_v v hv).2.1; rwa [heq, j0SmoothSqfK_C_mul c.ne_zero] at this
  set S_lp := largePrimesK hc_fn M.1 j₁
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have hle := Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hM_mon w hw).1.ne_zero).mp hPsf).2.2
      (hM_mon w hw).1.ne_zero
    rw [(hM_mon w hw).2] at hle; omega
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
      rw [heq, irredSuppK_C_mul c.ne_zero]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood_v v hv).2.2.1 P hPsf (by omega); omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨v, hv, heq⟩ := hlift w hw
      have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
        rw [heq, irredSuppK_C_mul c.ne_zero]
        exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood_v v hv).2.2.2 P hPsf (by omega); omega
  have hbad_c : (badShiftPolyK hc_fn).natDegree ≤ badShiftDegMaxK h :=
    badShiftPolyK_scaled_natDegree_le_max h c
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    largePrimesK_sum_ge_of_one_fibre hL hc_fn hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
      omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by omega) hS_deg_le hS_no_top
  let S := buildSplitOfTargetK hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m :=
    (largePrimesK_sum_le hc_fn hM_mon).trans (Nat.mul_le_mul_left L (Nat.sub_le m Kcod))
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have hsub : m - mBox + j₁ ≤ 2 * κ₀ + j₁ := by dsimp only [mBox]; omega
      exact le_trans (Nat.mul_le_mul_left _ hsub) hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRgap : (m - 2 * κ₀) / 16 ≤ mBox - 2 * S.R.natDegree := by
    have hRp := (smallBadModK_props hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm).2.1
    change (m - 2 * κ₀) / 16 ≤ mBox - 2 * (smallBadModK hc_fn M.1 j₁).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hqmBox16 : (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right hmBox_ge))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmBox16⟩
  rw [hF1_eq]
  exact (even_avg_le_splitVdCRhs_K hinj c hKcod1 (by omega) (by omega) S).trans
    (splitVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)

/-! ## §5. Abstract `2 × 2` Quadrant `L²` Splitting, Prime-Fibre Splitting & Gram Expansion -/

omit [Field K] [Fintype K] [CharP K 2] in
/-- **Abstract `2 × 2` Quadrant `L²` Splitting Inequality** (§2.1 of R4 v2):
for any finite index sets `S₁, S₀`, bad subsets `E₁ ⊆ S₁`, `E₀ ⊆ S₀`, and matrix `M : α → β → ℤ`
bounded by `|M x y| ≤ 1`:
`avg_{S₁} |avg_{S₀} M| ≤ Q₁ + δ₁ * δ₀ + √(δ₁ * B_L2)`. -/
theorem quadrant_l1_le_of_good_and_l2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S₁ : Finset α) (S₀ : Finset β) (E₁ : Finset α) (E₀ : Finset β)
    (hE₁ : E₁ ⊆ S₁) (hE₀ : E₀ ⊆ S₀) (hS₁ : S₁.Nonempty) (hS₀ : S₀.Nonempty)
    (M : α → β → ℤ) (hM : ∀ x ∈ S₁, ∀ y ∈ S₀, |M x y| ≤ 1) :
    let Q₁ := (∑ x ∈ S₁ \ E₁, |(∑ y ∈ S₀, (M x y : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ))
    let B_L2 := (∑ x ∈ S₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)
    (∑ x ∈ S₁, |(∑ y ∈ S₀, (M x y : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      Q₁ + ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) +
        Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) * B_L2) := by
  intro Q₁ B_L2
  have hS₁pos : (0 : ℝ) < (S₁.card : ℝ) := by exact_mod_cast hS₁.card_pos
  have hS₀pos : (0 : ℝ) < (S₀.card : ℝ) := by exact_mod_cast hS₀.card_pos
  have hsplit1 : (∑ x ∈ S₁, |(∑ y ∈ S₀, (M x y : ℝ))|) =
      (∑ x ∈ S₁ \ E₁, |(∑ y ∈ S₀, (M x y : ℝ))|) + ∑ x ∈ E₁, |(∑ y ∈ S₀, (M x y : ℝ))| :=
    (Finset.sum_sdiff hE₁).symm
  have hrow : ∀ x ∈ E₁, |(∑ y ∈ S₀, (M x y : ℝ))| ≤
      (E₀.card : ℝ) + |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))| := fun x hx => by
    have hsp : (∑ y ∈ S₀, (M x y : ℝ)) =
        (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) + ∑ y ∈ E₀, (M x y : ℝ) :=
      (Finset.sum_sdiff hE₀).symm
    have hA : |(∑ y ∈ E₀, (M x y : ℝ))| ≤ (E₀.card : ℝ) := by
      calc |(∑ y ∈ E₀, (M x y : ℝ))|
          ≤ ∑ y ∈ E₀, |(M x y : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ E₀, (1 : ℝ) := Finset.sum_le_sum (fun y hy => by
            exact_mod_cast hM x (hE₁ hx) y (hE₀ hy))
        _ = (E₀.card : ℝ) := by simp
    rw [hsp]
    have htri := abs_add_le (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) (∑ y ∈ E₀, (M x y : ℝ))
    linarith
  have hE1_sum : (∑ x ∈ E₁, |(∑ y ∈ S₀, (M x y : ℝ))|) ≤
      (E₁.card : ℝ) * (E₀.card : ℝ) + ∑ x ∈ E₁, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))| := by
    calc _ ≤ ∑ x ∈ E₁, ((E₀.card : ℝ) + |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) :=
          Finset.sum_le_sum hrow
      _ = (E₁.card : ℝ) * (E₀.card : ℝ) + ∑ x ∈ E₁, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hQ2 : (∑ x ∈ E₁, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) * B_L2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq E₁ (fun _ => (1 : ℝ))
      (fun x => |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsub : (∑ x ∈ E₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2) ≤
        ∑ x ∈ S₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hE₁ (fun _ _ _ => sq_nonneg _)
    have hsq : (∑ x ∈ E₁, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) ^ 2 ≤
        (E₁.card : ℝ) * ∑ x ∈ S₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
    rw [div_pow]
    calc _ ≤ ((E₁.card : ℝ) * ∑ x ∈ S₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2) /
            ((S₁.card : ℝ) * (S₀.card : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = ((E₁.card : ℝ) / (S₁.card : ℝ)) * B_L2 := by
          dsimp only [B_L2]; field_simp [hS₁pos.ne', hS₀pos.ne']
  rw [hsplit1, add_div]
  calc Q₁ + (∑ x ∈ E₁, |(∑ y ∈ S₀, (M x y : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ))
      ≤ Q₁ + ((E₁.card : ℝ) * (E₀.card : ℝ) + ∑ x ∈ E₁, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) /
          ((S₁.card : ℝ) * (S₀.card : ℝ)) :=
        add_le_add le_rfl (div_le_div_of_nonneg_right hE1_sum (by positivity))
    _ = Q₁ + ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) +
          (∑ x ∈ E₁, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
        rw [add_div, mul_div_mul_comm]; ring
    _ ≤ _ := add_le_add le_rfl hQ2

omit [Field K] [Fintype K] [CharP K 2] in
/-- **Abstract Prime-Fibre `L²` Splitting Inequality** (powers Corollary A2):
for any nonempty subset `I_m ⊆ S₁` (e.g. `monicIrredFinsetK K m`),
`avg_{I_m} |avg_{S₀} M| ≤ (E₀.card / S₀.card) + √((S₁.card / I_m.card) * B_L2)`. -/
theorem prime_fibre_l1_le_of_l2 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S₁ : Finset α) (S₀ : Finset β) (I_m : Finset α) (E₀ : Finset β)
    (hIm_sub : I_m ⊆ S₁) (hE₀ : E₀ ⊆ S₀) (hIm : I_m.Nonempty) (hS₀ : S₀.Nonempty)
    (M : α → β → ℤ) (hM : ∀ x ∈ I_m, ∀ y ∈ S₀, |M x y| ≤ 1) :
    let B_L2 := (∑ x ∈ S₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)
    (∑ x ∈ I_m, |(∑ y ∈ S₀, (M x y : ℝ))|) / ((I_m.card : ℝ) * (S₀.card : ℝ)) ≤
      (E₀.card : ℝ) / (S₀.card : ℝ) +
        Real.sqrt (((S₁.card : ℝ) / (I_m.card : ℝ)) * B_L2) := by
  intro B_L2
  have hIm_pos : (0 : ℝ) < (I_m.card : ℝ) := by exact_mod_cast hIm.card_pos
  have hS₁_pos : (0 : ℝ) < (S₁.card : ℝ) := by
    exact_mod_cast lt_of_lt_of_le hIm.card_pos (Finset.card_le_card hIm_sub)
  have hS₀_pos : (0 : ℝ) < (S₀.card : ℝ) := by exact_mod_cast hS₀.card_pos
  have hrow : ∀ x ∈ I_m, |(∑ y ∈ S₀, (M x y : ℝ))| ≤
      (E₀.card : ℝ) + |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))| := fun x hx => by
    have hsp : (∑ y ∈ S₀, (M x y : ℝ)) =
        (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) + ∑ y ∈ E₀, (M x y : ℝ) :=
      (Finset.sum_sdiff hE₀).symm
    have hA : |(∑ y ∈ E₀, (M x y : ℝ))| ≤ (E₀.card : ℝ) := by
      calc |(∑ y ∈ E₀, (M x y : ℝ))|
          ≤ ∑ y ∈ E₀, |(M x y : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ E₀, (1 : ℝ) := Finset.sum_le_sum (fun y hy => by
            exact_mod_cast hM x hx y (hE₀ hy))
        _ = (E₀.card : ℝ) := by simp
    rw [hsp]
    have htri := abs_add_le (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) (∑ y ∈ E₀, (M x y : ℝ))
    linarith
  have hsum : (∑ x ∈ I_m, |(∑ y ∈ S₀, (M x y : ℝ))|) ≤
      (I_m.card : ℝ) * (E₀.card : ℝ) + ∑ x ∈ I_m, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))| := by
    calc _ ≤ ∑ x ∈ I_m, ((E₀.card : ℝ) + |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) :=
          Finset.sum_le_sum hrow
      _ = (I_m.card : ℝ) * (E₀.card : ℝ) + ∑ x ∈ I_m, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hB : (∑ x ∈ I_m, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) / ((I_m.card : ℝ) * (S₀.card : ℝ)) ≤
      Real.sqrt (((S₁.card : ℝ) / (I_m.card : ℝ)) * B_L2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I_m (fun _ => (1 : ℝ))
      (fun x => |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsub : (∑ x ∈ I_m, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2) ≤
        ∑ x ∈ S₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hIm_sub (fun _ _ _ => sq_nonneg _)
    have hsq : (∑ x ∈ I_m, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) ^ 2 ≤
        (I_m.card : ℝ) * ∑ x ∈ S₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2 :=
      hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _))
    rw [div_pow]
    calc _ ≤ ((I_m.card : ℝ) * ∑ x ∈ S₁, (∑ y ∈ S₀ \ E₀, (M x y : ℝ)) ^ 2) /
            ((I_m.card : ℝ) * (S₀.card : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
      _ = ((S₁.card : ℝ) / (I_m.card : ℝ)) * B_L2 := by
          dsimp only [B_L2]; field_simp [hIm_pos.ne', hS₁_pos.ne', hS₀_pos.ne']
  calc _ ≤ ((I_m.card : ℝ) * (E₀.card : ℝ) + ∑ x ∈ I_m, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) /
          ((I_m.card : ℝ) * (S₀.card : ℝ)) :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = (E₀.card : ℝ) / (S₀.card : ℝ) +
          (∑ x ∈ I_m, |(∑ y ∈ S₀ \ E₀, (M x y : ℝ))|) / ((I_m.card : ℝ) * (S₀.card : ℝ)) := by
        rw [add_div]; congr 1; field_simp [hIm_pos.ne', hS₀_pos.ne']
    _ ≤ _ := add_le_add le_rfl hB

omit [Field K] [Fintype K] [CharP K 2] in
/-- **Exact Gram Swap-of-Summation Identity**:
`∑_{x ∈ S₁} (∑_{y ∈ G} M x y)^2 = ∑_{y ∈ G} ∑_{y' ∈ G} ∑_{x ∈ S₁} M x y * M x y'`. -/
theorem gram_l2_expand_eq {α β : Type*} (S₁ : Finset α) (G : Finset β) (M : α → β → ℤ) :
    (∑ x ∈ S₁, (∑ y ∈ G, (M x y : ℝ)) ^ 2) =
      ∑ y ∈ G, ∑ y' ∈ G, ∑ x ∈ S₁, (M x y : ℝ) * (M x y' : ℝ) := by
  calc (∑ x ∈ S₁, (∑ y ∈ G, (M x y : ℝ)) ^ 2)
      = ∑ x ∈ S₁, ∑ y ∈ G, ∑ y' ∈ G, (M x y : ℝ) * (M x y' : ℝ) :=
        Finset.sum_congr rfl (fun x _ => by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun y _ => Finset.mul_sum G _ _))
    _ = ∑ y ∈ G, ∑ x ∈ S₁, ∑ y' ∈ G, (M x y : ℝ) * (M x y' : ℝ) := Finset.sum_comm
    _ = ∑ y ∈ G, ∑ y' ∈ G, ∑ x ∈ S₁, (M x y : ℝ) * (M x y' : ℝ) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

omit [Field K] [Fintype K] [CharP K 2] in
/-- **Partition Cauchy–Schwarz Split** (powers the odd-degree leading-coefficient split
`B_L2 ≤ (q - 1) * ∑_{c ∈ Kˣ} B_c_L2`):
if `lc : β → γ` maps every `y ∈ G` into `C : Finset γ`, then
`∑_{x ∈ S₁} (∑_{y ∈ G} M x y)^2 ≤ C.card * ∑_{c ∈ C} ∑_{x ∈ S₁} (∑_{y ∈ G, lc y = c} M x y)^2`. -/
theorem leading_coeff_l2_cs_le {α β γ : Type*} [DecidableEq γ]
    (S₁ : Finset α) (G : Finset β) (C : Finset γ) (lc : β → γ)
    (hlc : ∀ y ∈ G, lc y ∈ C) (M : α → β → ℤ) :
    (∑ x ∈ S₁, (∑ y ∈ G, (M x y : ℝ)) ^ 2) ≤
      (C.card : ℝ) * ∑ c ∈ C, ∑ x ∈ S₁, (∑ y ∈ G.filter (fun y => lc y = c), (M x y : ℝ)) ^ 2 := by
  have hpt : ∀ x ∈ S₁, (∑ y ∈ G, (M x y : ℝ)) ^ 2 ≤
      (C.card : ℝ) * ∑ c ∈ C, (∑ y ∈ G.filter (fun y => lc y = c), (M x y : ℝ)) ^ 2 := fun x _ => by
    have hfib : (∑ y ∈ G, (M x y : ℝ)) =
        ∑ c ∈ C, ∑ y ∈ G.filter (fun y => lc y = c), (M x y : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hlc _).symm
    rw [hfib]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ))
      (fun c => ∑ y ∈ G.filter (fun y => lc y = c), (M x y : ℝ))
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using hcs
  calc (∑ x ∈ S₁, (∑ y ∈ G, (M x y : ℝ)) ^ 2)
      ≤ ∑ x ∈ S₁, ((C.card : ℝ) * ∑ c ∈ C, (∑ y ∈ G.filter (fun y => lc y = c), (M x y : ℝ)) ^ 2) :=
        Finset.sum_le_sum hpt
    _ = (C.card : ℝ) * ∑ x ∈ S₁, ∑ c ∈ C, (∑ y ∈ G.filter (fun y => lc y = c), (M x y : ℝ)) ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (C.card : ℝ) * ∑ c ∈ C, ∑ x ∈ S₁, (∑ y ∈ G.filter (fun y => lc y = c), (M x y : ℝ)) ^ 2 := by
        rw [Finset.sum_comm]

omit [CharP K 2] in
/-- Specialized leading-coefficient Cauchy–Schwarz split over `Kˣ` (`(q - 1) * ∑_{c : Kˣ} B_c_L2`). -/
theorem leading_coeff_units_l2_cs_le {α β : Type*}
    (S₁ : Finset α) (S₀ : Finset β) (G : Finset β) (lc : β → Kˣ) (M : α → β → ℤ) :
    (∑ x ∈ S₁, (∑ y ∈ G, (M x y : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      ((qK K - 1 : ℕ) : ℝ) *
        ∑ c : Kˣ,
          (∑ x ∈ S₁, (∑ y ∈ G.filter (fun y => lc y = c), (M x y : ℝ)) ^ 2) /
            ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) := by
  have h1 := leading_coeff_l2_cs_le S₁ G (Finset.univ : Finset Kˣ) lc (fun _ _ => Finset.mem_univ _) M
  have hcard : (Finset.univ : Finset Kˣ).card = qK K - 1 := by
    rw [Finset.card_univ]; exact Fintype.card_units K
  rw [hcard] at h1
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h1 (by positivity)

end Char2Chowla.Part29c1
