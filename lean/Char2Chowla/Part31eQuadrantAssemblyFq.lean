import Char2Chowla.Part31c2BDilatedStep2OddFq
import Char2Chowla.Part31d2TailsAndCrossGcdFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Copyright (c) 2026 CappuChira. MIT License.
-- 2x2 Quadrant Assembly for dilated Mobius correlations and global exponent-2 Liouville Chowla over K[X].

namespace Char2Chowla.Part31e

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS
open Char2Chowla.Part27b2D
open Char2Chowla.Part29a
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open Char2Chowla.Part29d
open Char2Chowla.Part31a
open Char2Chowla.Part31b
open Char2Chowla.Part31c1
open Char2Chowla.Part31c2
open Char2Chowla.Part31d
open scoped Classical

section DilatedQuadrantAssembly

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Dilated Frobenius Fibre Reduction -/

noncomputable def dilEvenFullSpaceFibreL1K {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) : ℝ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  (1 / (qK K : ℝ) ^ m) * ∑ G₁ : Polynomial.degreeLT K m, (|dilEvenFibreSumK c a m G₁.1| : ℝ) / (qK K : ℝ) ^ m

noncomputable def dilOddFullSpaceFibreL1K {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) : ℝ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  (1 / (qK K : ℝ) ^ m) * ∑ G₁ : MonicDegK K m, (|dilOddFibreSumK c a m G₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1)

private theorem frob_dilated_expand_K (ci ai G₀ G₁ : K[X]) :
    ci ^ 2 * (G₀ ^ 2 + Polynomial.X * G₁ ^ 2) + ai =
      (ci * G₀ + split0K ai) ^ 2 + Polynomial.X * (ci * G₁ + split1K ai) ^ 2 := by
  rw [CharTwo.add_sq, CharTwo.add_sq]
  conv_lhs => rw [frobenius_split_exists_K ai]
  ring

theorem abs_dilatedCorrK_even_le_fibreL1 {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) :
    |dilatedCorrK c a (2 * m)| ≤ dilEvenFullSpaceFibreL1K c a m := by
  let _ : Fintype (MonicDegK K (2 * m)) := fintypeMonicDegK K (2 * m)
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hsum : (∑ G : MonicDegK K (2 * m), ∏ i : Fin L, muK ((c i) ^ 2 * G.1 + a i)) =
      ∑ G₁ : Polynomial.degreeLT K m, dilEvenFibreSumK c a m G₁.1 := by
    have heq := Fintype.sum_equiv (frobSplitEquivEvenK (K := K) m)
      (fun G => ∏ i : Fin L, muK ((c i) ^ 2 * G.1 + a i))
      (fun p => ∏ i : Fin L, muK ((c i * p.1.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * p.2.1 + split1K (a i)) ^ 2))
      (fun G => Finset.prod_congr rfl (fun i _ => by
        simp only [frobSplitEquivEvenK, Equiv.coe_fn_mk]
        rw [← frob_dilated_expand_K, ← frobenius_split_exists_K G.1]))
    rw [heq, Fintype.sum_prod_type_right]; rfl
  unfold dilatedCorrK dilEvenFullSpaceFibreL1K
  rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m))]
  have hpow : (qK K : ℝ) ^ (2 * m) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ m := by rw [two_mul, pow_add]
  rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
    show (1 / (qK K : ℝ) ^ m) * ((∑ G₁ : Polynomial.degreeLT K m, (|dilEvenFibreSumK c a m G₁.1| : ℝ)) / (qK K : ℝ) ^ m) =
      (∑ G₁ : Polynomial.degreeLT K m, (|dilEvenFibreSumK c a m G₁.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ m) by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _

theorem abs_dilatedCorrK_odd_le_fibreL1 {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) :
    |dilatedCorrK c a (2 * m + 1)| ≤ dilOddFullSpaceFibreL1K c a m := by
  let _ : Fintype (MonicDegK K (2 * m + 1)) := fintypeMonicDegK K (2 * m + 1)
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hsum : (∑ G : MonicDegK K (2 * m + 1), ∏ i : Fin L, muK ((c i) ^ 2 * G.1 + a i)) =
      ∑ G₁ : MonicDegK K m, dilOddFibreSumK c a m G₁.1 := by
    have heq := Fintype.sum_equiv (frobSplitEquivOddK (K := K) m)
      (fun G => ∏ i : Fin L, muK ((c i) ^ 2 * G.1 + a i))
      (fun p => ∏ i : Fin L, muK ((c i * p.1.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * p.2.1 + split1K (a i)) ^ 2))
      (fun G => Finset.prod_congr rfl (fun i _ => by
        simp only [frobSplitEquivOddK, Equiv.coe_fn_mk]
        rw [← frob_dilated_expand_K, ← frobenius_split_exists_K G.1]))
    rw [heq, Fintype.sum_prod_type_right]; rfl
  unfold dilatedCorrK dilOddFullSpaceFibreL1K
  rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m + 1))]
  have hpow : (qK K : ℝ) ^ (2 * m + 1) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
    show (1 / (qK K : ℝ) ^ m) * ((∑ G₁ : MonicDegK K m, (|dilOddFibreSumK c a m G₁.1| : ℝ)) / (qK K : ℝ) ^ (m + 1)) =
      (∑ G₁ : MonicDegK K m, (|dilOddFibreSumK c a m G₁.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1)) by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _

/-! ## §2. Asymptotic Parameter Bundle for Dilated Regime A (`k = O(log m)`) -/

private theorem one_le_log_of_three_le_31e {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ (m : ℝ) by linarith)
  rwa [Real.log_exp] at this

private theorem log_le_four_rpow_quarter_31e {x : ℝ} (hx : 0 < x) : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
  rw [Real.log_rpow hx] at h1; linarith

private theorem exists_pow_le_exp_linear_31e (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (m : ℝ) ^ a ≤ Real.exp (c * (m : ℝ)) := by
  set M₀ : ℕ := max 1 (Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)))
  refine ⟨M₀, le_max_left _ _, fun m hm => ?_⟩
  have hexp := Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) (a + 1)
  have hm_ge : (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm_ge' : ((a + 1).factorial : ℝ) ≤ c ^ (a + 1) * (m : ℝ) := by
    rwa [div_le_iff₀ (pow_pos hc (a + 1)), mul_comm] at hm_ge
  have hle : (m : ℝ) ^ a ≤ (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((a + 1).factorial : ℝ)), mul_pow, pow_succ]
    calc (m : ℝ) ^ a * ((a + 1).factorial : ℝ) ≤ (m : ℝ) ^ a * (c ^ (a + 1) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_ge' (by positivity)
      _ = c ^ (a + 1) * ((m : ℝ) ^ a * (m : ℝ)) := by ring
  exact hle.trans hexp

private theorem ceil_E_log_inv_le_31e {E m : ℕ} (hm : 1 ≤ m) :
    let j := Nat.ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    (qK K : ℝ) ^ (-(j : ℤ)) ≤ (m : ℝ) ^ (-(E : ℤ)) := by
  intro j
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  refine inv_anti₀ (pow_pos hm_pos E) ?_
  have hce : (E : ℝ) * Real.log (m : ℝ) ≤ (j : ℝ) * Real.log (qK K : ℝ) := by
    have := Nat.le_ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ)); rwa [div_le_iff₀ hlogq] at this
  rw [← Real.exp_log (pow_pos hm_pos E), ← Real.exp_log (pow_pos hqpos j), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr hce

structure DilExp2LargeMParams (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (L H_h m k : ℕ) where
  κ₀ : ℕ
  j₁ : ℕ
  j₂ : ℕ
  hstar : ℕ
  D₀1 : ℕ
  D₀2 : ℕ
  hκ1 : 1 ≤ κ₀
  hj1_1 : 1 ≤ j₁
  hj2_1 : 1 ≤ j₂
  hm49 : 49 ≤ m
  hm_box48 : 48 + 2 * κ₀ ≤ m
  hkm : 2 * k + 4 ≤ m - κ₀
  hmH : max (2 * k) H_h + 2 * κ₀ + 2 < m
  h2κ_le : 2 * κ₀ ≤ m / 2
  hK1_le : 2 * (2 * κ₀ + j₁) + 2 ≤ m
  hK2_le : 2 * (2 * κ₀ + j₂) + 2 ≤ m
  hD01_fit : D₀1 + j₁ ≤ m - κ₀
  hD02_fit : D₀2 + j₂ ≤ m - κ₀
  hR1 : (1 + L * k + 2 * L ^ 2 * (k + max (2 * k) H_h)) + L * (2 * k + hstar) + L * (k + D₀1) ≤ (m - 2 * κ₀) / 6
  hR2 : (1 + L * k + 2 * L ^ 2 * (k + max (2 * k) H_h)) + L ^ 2 * κ₀ + 2 * L * (2 * k + hstar) + 2 * L * (k + D₀2) ≤ (m - 2 * κ₀) / 6
  hpack1 : (2 * L + 1) * (k + 2 * κ₀ + j₁) ≤ m + k
  hpack2 : (4 * L + 1) * (k + 2 * κ₀ + j₂) ≤ m + k
  hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4
  hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))
  hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))
  hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2
  hq_sqf2 : (qK K : ℝ) ^ (-((m - κ₀ - k : ℕ) : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2
  hq_cross_B : 1 / (qK K : ℝ) ^ (m - k) ≤ 1 / (m : ℝ) ^ 4
  hrk1 : (qK K : ℝ) ^ (-(1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ))) * (D₀1 : ℝ)) *
    Real.exp ((j₁ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ))) * (j₁ : ℝ))) ≤ 1 / (m : ℝ)
  hrk2 : (qK K : ℝ) ^ (-(1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ))) * (D₀2 : ℝ)) *
    Real.exp ((j₂ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ))) * (j₂ : ℝ))) ≤ 1 / (m : ℝ)
  hW16_1 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁
  hW16_2 : ((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂
  hqmb16_1 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))
  hqmb16_2 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))
  hκ_log : (κ₀ : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)
  hj1_log : (j₁ : ℝ) ≤ ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)
  hj2_log : (j₂ : ℝ) ≤ ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)

set_option maxHeartbeats 800000 in
theorem exists_dil_exp2_large_m_params {L : ℕ} (hL : 1 ≤ L) (H_h : ℕ) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ m k : ℕ, M₀ ≤ m →
      (k : ℝ) ≤ 8 * (Real.log (m : ℝ) / Real.log 2 + 2) →
      Nonempty (DilExp2LargeMParams K L H_h m k) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set E₁ := vdcExpThreshold (2 * L) 3
  set E₂ := vdcExpThreshold (4 * L) 4
  have hE1_pos : 1 ≤ E₁ := by unfold E₁ vdcExpThreshold; omega
  have hE2_pos : 1 ≤ E₂ := by unfold E₂ vdcExpThreshold; omega
  have hE1_le_E2 : E₁ ≤ E₂ := by
    unfold E₁ E₂ vdcExpThreshold
    have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨Mrk1, _, hrk1_spec⟩ := exists_rankin_regime0_threshold_K K E₁ L hE1_pos hL
  obtain ⟨Mrk2, _, hrk2_spec⟩ := exists_rankin_regime0_threshold_K K E₂ (2 * L) hE2_pos (by omega)
  obtain ⟨Mexp, _, hexp_spec⟩ := exists_pow_le_exp_linear_31e E₂ (c := Real.log (qK K : ℝ) / 36) (by positivity)
  set Clog : ℝ := 4 * ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) + 32 / Real.log 2 + 16
  set Ch : ℝ := 4 * (4 / Real.log (qK K : ℝ) + 2)
  set K_lin : ℝ := 96 * (12 * ((L ^ 2 : ℕ) : ℝ) + 12 * (L : ℝ) + 4) * (3 * Clog + Ch)
  set M_W : ℕ := Nat.ceil (((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16)
  set M_sq : ℕ := Nat.ceil (K_lin ^ 2)
  set M₀ : ℕ := max (200 + 96 * (1 + 2 * L ^ 2 * H_h + H_h)) (max Mrk1 (max Mrk2 (max Mexp (max M_W M_sq))))
  refine ⟨M₀, by omega, fun m k hm hk_log => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_31e (by omega)
  have hlog_q4 : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_31e hm_pos
  have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  set κ₀ := Nat.ceil (4 * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set j₁ := Nat.ceil ((E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set j₂ := Nat.ceil ((E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1)
  set D₀1 := (m - 2 * κ₀) / (12 * L)
  set D₀2 := (m - 2 * κ₀) / (12 * (2 * L))
  have hκ1 : 1 ≤ κ₀ := Nat.ceil_pos.mpr (by positivity)
  have hj1_1 : 1 ≤ j₁ := Nat.ceil_pos.mpr (by positivity)
  have hj2_1 : 1 ≤ j₂ := Nat.ceil_pos.mpr (by positivity)
  have hκ_log : (κ₀ : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
    have h2 : 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) = (4 / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj1_log : (j₁ : ℝ) ≤ ((E₁ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
    have h2 : (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₁ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj2_log : (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
    have h2 : (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₂ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hκ_le_j2 : κ₀ ≤ j₂ := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 ≤ E₂ by unfold E₂ vdcExpThreshold; omega)) (by positivity)) hlogq.le)
  have hj1_le_j2 : j₁ ≤ j₂ := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hE1_le_E2) (by positivity)) hlogq.le)
  have hj2_m14 : (j₂ : ℝ) ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by
    calc (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := hj2_log
      _ ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hlog_q4 (by positivity)
      _ ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Clog]; nlinarith [show (0 : ℝ) ≤ 32 / Real.log 2 + 16 by positivity]
  have hk_m14 : (k : ℝ) ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : 8 * (Real.log (m : ℝ) / Real.log 2 + 2) ≤ (32 / Real.log 2 + 16) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hdiv : Real.log (m : ℝ) / Real.log 2 ≤ (4 / Real.log 2) * (m : ℝ) ^ (1 / 4 : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2]; linarith
      have h16 : (16 : ℝ) ≤ 16 * (m : ℝ) ^ (1 / 4 : ℝ) := by linarith
      calc 8 * (Real.log (m : ℝ) / Real.log 2 + 2)
          = 8 * (Real.log (m : ℝ) / Real.log 2) + 16 := by ring
        _ ≤ 8 * ((4 / Real.log 2) * (m : ℝ) ^ (1 / 4 : ℝ)) + 16 * (m : ℝ) ^ (1 / 4 : ℝ) := add_le_add (by linarith) h16
        _ = (32 / Real.log 2 + 16) * (m : ℝ) ^ (1 / 4 : ℝ) := by ring
    exact hk_log.trans (h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [Clog]; linarith [show (0 : ℝ) ≤ 4 * ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) by positivity]) (by positivity)))
  have hst_m14 : (hstar : ℝ) ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Real.log (m : ℝ) / Real.log (qK K : ℝ))).le
    have h2 : Real.log (m : ℝ) / Real.log (qK K : ℝ) ≤ (4 / Real.log (qK K : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlogq]; linarith
    dsimp only [hstar, Ch]; push_cast; nlinarith
  have hKlin_root : K_lin ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : K_lin ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show M_sq ≤ m by omega))
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq (by dsimp only [K_lin]; positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hm34 : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1)).trans_eq (Real.rpow_one _)
  -- One master linear bound: `96 * ((12 * L^2 + 12 * L + 4) * (k + κ₀ + j₂ + hstar)) ≤ m`
  have hmaster_R : 96 * (12 * ((L ^ 2 : ℕ) : ℝ) + 12 * (L : ℝ) + 4) * ((k : ℝ) + (κ₀ : ℝ) + (j₂ : ℝ) + (hstar : ℝ)) ≤ (m : ℝ) := by
    have hsum : (k : ℝ) + (κ₀ : ℝ) + (j₂ : ℝ) + (hstar : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hκ_r : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      linarith
    calc _ ≤ 96 * (12 * ((L ^ 2 : ℕ) : ℝ) + 12 * (L : ℝ) + 4) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = K_lin * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [K_lin]; ring
      _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hKlin_root (by positivity)
      _ ≤ (m : ℝ) := hm34
  have hmaster : 96 * ((12 * L ^ 2 + 12 * L + 4) * (k + κ₀ + j₂ + hstar)) ≤ m := by
    exact_mod_cast (by push_cast at hmaster_R ⊢; linarith :
      ((96 * ((12 * L ^ 2 + 12 * L + 4) * (k + κ₀ + j₂ + hstar)) : ℕ) : ℝ) ≤ (m : ℝ))
  have hsmall_var : 96 * (k + κ₀ + j₂ + hstar) ≤ m := by
    have h1 : 1 ≤ 12 * L ^ 2 + 12 * L + 4 := by omega
    have h2 : k + κ₀ + j₂ + hstar ≤ (12 * L ^ 2 + 12 * L + 4) * (k + κ₀ + j₂ + hstar) := Nat.le_mul_of_pos_left _ h1
    omega
  have hmb_ge : m / 2 ≤ m - 2 * κ₀ := by omega
  have hD01_le : 12 * (L * D₀1) ≤ m - 2 * κ₀ := by rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * L)
  have hD02_le : 12 * (2 * L * D₀2) ≤ m - 2 * κ₀ := by rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * (2 * L))
  have hD01_m12 : D₀1 ≤ m / 12 := by
    dsimp only [D₀1]
    exact (Nat.div_le_div_left (by omega : 12 ≤ 12 * L) (by norm_num)).trans (Nat.div_le_div_right (Nat.sub_le m (2 * κ₀)))
  have hD02_m12 : D₀2 ≤ m / 12 := by
    dsimp only [D₀2]
    exact (Nat.div_le_div_left (by omega : 12 ≤ 12 * (2 * L)) (by norm_num)).trans (Nat.div_le_div_right (Nat.sub_le m (2 * κ₀)))
  have hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4 := by
    have h1 := ceil_E_log_inv_le_31e (K := K) (E := 4) (m := m) (by omega)
    rwa [show ((4 : ℕ) : ℤ) = 4 from rfl, zpow_neg, zpow_ofNat, ← one_div] at h1
  have hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) := ceil_E_log_inv_le_31e (K := K) (E := E₁) (m := m) (by omega)
  have hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := ceil_E_log_inv_le_31e (K := K) (E := E₂) (m := m) (by omega)
  have hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [neg_div, Real.rpow_neg hqpos.le, one_div]; refine inv_anti₀ (pow_pos hm_pos 2) ?_
    have hce : Real.log (m : ℝ) ≤ (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) * Real.log (qK K : ℝ) := by
      have := Nat.le_ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)); rwa [div_le_iff₀ hlogq] at this
    rw [← Real.exp_log (pow_pos hm_pos 2), Real.log_pow, Real.rpow_def_of_pos hqpos]
    refine Real.exp_le_exp.mpr ?_; dsimp only [hstar]; push_cast; nlinarith
  have hMW_le : ((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (m : ℝ) := by
    have hle : M_W ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm))))
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hle)
  have hW16_2 : ((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ := by
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E₂ := le_self_pow₀ hm1 (by omega)
    have h3 : (m : ℝ) ^ E₂ ≤ (qK K : ℝ) ^ j₂ := by
      have hinv := hqj2; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hinv
      exact (inv_le_inv₀ (pow_pos hqpos j₂) (pow_pos hm_pos E₂)).mp hinv
    exact hMW_le.trans (h2.trans h3)
  have hW16_1 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ := by
    have h0 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ ((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (by exact_mod_cast (by omega : L ≤ 2 * L)) (Nat.cast_nonneg _) (by positivity)) 16
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E₁ := le_self_pow₀ hm1 (by omega)
    have h3 : (m : ℝ) ^ E₁ ≤ (qK K : ℝ) ^ j₁ := by
      have hinv := hqj1; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hinv
      exact (inv_le_inv₀ (pow_pos hqpos j₁) (pow_pos hm_pos E₁)).mp hinv
    exact h0.trans (hMW_le.trans (h2.trans h3))
  have hqmb16_2 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos E₂) ?_
    have he := hexp_spec m (by omega)
    have hR : (m : ℝ) / 36 ≤ (((m - 2 * κ₀) / 16 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 36)]; exact_mod_cast (by omega : m ≤ ((m - 2 * κ₀) / 16) * 36)
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos hqpos _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      rw [show Real.log (qK K : ℝ) / 36 * (m : ℝ) = ((m : ℝ) / 36) * Real.log (qK K : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right hR hlogq.le)
  have hqmb16_1 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) := by
    refine hqmb16_2.trans ?_
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hm_pos E₁) (pow_le_pow_right₀ hm1 hE1_le_E2)
  have hq_sqf2 : (qK K : ℝ) ^ (-((m - κ₀ - k : ℕ) : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    have h1 : (qK K : ℝ) ^ (-((m - κ₀ - k : ℕ) : ℝ) / 2) ≤ (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) := by
      rw [← Real.rpow_intCast]
      refine Real.rpow_le_rpow_of_exponent_le hqgt1.le ?_
      have hnat : 2 * ((m - 2 * κ₀) / 16) ≤ m - κ₀ - k := by omega
      have hR : 2 * (((m - 2 * κ₀) / 16 : ℕ) : ℝ) ≤ ((m - κ₀ - k : ℕ) : ℝ) := by exact_mod_cast hnat
      simp only [Int.cast_neg, Int.cast_natCast]; linarith
    refine h1.trans (hqmb16_2.trans ?_)
    rw [zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (pow_pos hm_pos 2) (pow_le_pow_right₀ hm1 (by unfold E₂ vdcExpThreshold; omega))
  have hq_cross_B : 1 / (qK K : ℝ) ^ (m - k) ≤ 1 / (m : ℝ) ^ 4 := by
    have h1 : 1 / (qK K : ℝ) ^ (m - k) ≤ (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqgt1.le (by omega))
    refine h1.trans (hqmb16_2.trans ?_)
    rw [zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (pow_pos hm_pos 4) (pow_le_pow_right₀ hm1 (by unfold E₂ vdcExpThreshold; omega))
  have hmax_le : max (2 * k) H_h ≤ 2 * k + H_h := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hR_base : 1 + L * k + 2 * L ^ 2 * (k + max (2 * k) H_h) + L ^ 2 * κ₀ + 2 * L * (2 * k + hstar) + 2 * L * k ≤
      (1 + 2 * L ^ 2 * H_h) + (12 * L ^ 2 + 12 * L + 4) * (k + κ₀ + j₂ + hstar) := by
    have h1 : 2 * L ^ 2 * (k + max (2 * k) H_h) ≤ 2 * L ^ 2 * H_h + 6 * L ^ 2 * k := by
      have : k + max (2 * k) H_h ≤ 3 * k + H_h := by omega
      calc 2 * L ^ 2 * (k + max (2 * k) H_h) ≤ 2 * L ^ 2 * (3 * k + H_h) := Nat.mul_le_mul_left _ this
        _ = 2 * L ^ 2 * H_h + 6 * L ^ 2 * k := by ring
    have h2 : L * k + 6 * L ^ 2 * k + L ^ 2 * κ₀ + 2 * L * (2 * k + hstar) + 2 * L * k ≤
        (12 * L ^ 2 + 12 * L + 4) * (k + κ₀ + j₂ + hstar) := by
      nlinarith
    omega
  have hR2 : (1 + L * k + 2 * L ^ 2 * (k + max (2 * k) H_h)) + L ^ 2 * κ₀ + 2 * L * (2 * k + hstar) + 2 * L * (k + D₀2) ≤
      (m - 2 * κ₀) / 6 := by
    have h1 : 2 * L * (k + D₀2) = 2 * L * k + 2 * L * D₀2 := by ring
    omega
  have hR1 : (1 + L * k + 2 * L ^ 2 * (k + max (2 * k) H_h)) + L * (2 * k + hstar) + L * (k + D₀1) ≤
      (m - 2 * κ₀) / 6 := by
    have h1 : L * (2 * k + hstar) ≤ 2 * L * (2 * k + hstar) := Nat.mul_le_mul_right _ (by omega)
    have h2 : L * (k + D₀1) = L * k + L * D₀1 := by ring
    have h3 : L * k ≤ 2 * L * k := Nat.mul_le_mul_right k (by omega)
    omega
  have hpack2 : (4 * L + 1) * (k + 2 * κ₀ + j₂) ≤ m + k := by
    have h1 : (4 * L + 1) * (k + 2 * κ₀ + j₂) ≤ 2 * ((12 * L ^ 2 + 12 * L + 4) * (k + κ₀ + j₂ + hstar)) := by nlinarith
    omega
  have hpack1 : (2 * L + 1) * (k + 2 * κ₀ + j₁) ≤ m + k := by
    have h1 : (2 * L + 1) * (k + 2 * κ₀ + j₁) ≤ (4 * L + 1) * (k + 2 * κ₀ + j₂) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact ⟨{
    κ₀ := κ₀, j₁ := j₁, j₂ := j₂, hstar := hstar, D₀1 := D₀1, D₀2 := D₀2,
    hκ1 := hκ1, hj1_1 := hj1_1, hj2_1 := hj2_1,
    hm49 := by omega, hm_box48 := by omega, hkm := by omega, hmH := by omega,
    h2κ_le := by omega, hK1_le := by omega, hK2_le := by omega,
    hD01_fit := by omega, hD02_fit := by omega,
    hR1 := hR1, hR2 := hR2, hpack1 := hpack1, hpack2 := hpack2,
    hqκ := hqκ, hqj1 := hqj1, hqj2 := hqj2, hqhst := hqhst,
    hq_sqf2 := hq_sqf2, hq_cross_B := hq_cross_B,
    hrk1 := hrk1_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hrk2 := hrk2_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hW16_1 := hW16_1, hW16_2 := hW16_2,
    hqmb16_1 := hqmb16_1, hqmb16_2 := hqmb16_2,
    hκ_log := hκ_log, hj1_log := hj1_log, hj2_log := hj2_log }⟩

/-! ## §3. Unified Bad-Set Density Bounds `O((k + 1)^3 * log m / m)` & 2×2 Quadrant Assembly -/

private noncomputable def dilBadDensityConstK (K : Type*) [Field K] [Fintype K] [CharP K 2] (L : ℕ) : ℝ :=
  let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  let Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  1 + (L : ℝ) * (2 * Csqf + 1 + 10 * Cband + 1310)

private theorem dilBadDensityConstK_pos (L : ℕ) : 0 < dilBadDensityConstK K L := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  unfold dilBadDensityConstK; dsimp only; positivity

set_option maxHeartbeats 800000 in
private theorem dil_exp2_bad_densities_le {L H_h m k : ℕ} {c a : Fin L → K[X]} (hL : 1 ≤ L)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ max (2 * k) H_h)
    (P : DilExp2LargeMParams K L H_h m k) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let Cδ := dilBadDensityConstK K L
    ((((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun G₁ => isBadDilRowEvenK c a m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 k G₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
      Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun G₀ => isBadDilColEvenK c a m P.j₂ P.j₂ P.hstar P.D₀2 k G₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
      Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun G₁ => isBadDilRowOddK c a m P.j₁ P.j₁ P.hstar P.D₀1 k G₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
      Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun G₀ => isBadDilColOddK c a m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 k G₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_31e (by have := P.hm49; omega)
  have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk3_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hk1_ge1
  have hk_le_k3 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := by
    have h1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    exact h1.trans (le_self_pow₀ hk1_ge1 (by norm_num))
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (by nlinarith)).trans h1m_le
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))).trans h1m_le
  set baseR : ℝ := ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)
  have hbase_ge : Real.log (m : ℝ) / (m : ℝ) ≤ baseR := by
    dsimp only [baseR]; rw [mul_div_assoc]; nlinarith [show (0 : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) by positivity]
  have hsp_le : ∀ i, (split0K (a i)).natDegree ≤ max (2 * k) H_h ∧ (split1K (a i)).natDegree ≤ max (2 * k) H_h := fun i => by
    have h0 : (split0K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases hz : split0K (a i) = 0; · simp [hz]
      · have hle : 2 * (split0K (a i)).natDegree ≤ (a i).natDegree := by
          have hc0 : (a i).coeff (2 * (split0K (a i)).natDegree) ≠ 0 := by
            have := coeff_split0K (a i) (split0K (a i)).natDegree; intro h; rw [h, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr hz this
          exact Polynomial.le_natDegree_of_ne_zero hc0
        omega
    have h1 : (split1K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases hz : split1K (a i) = 0; · simp [hz]
      · have hle : 2 * (split1K (a i)).natDegree + 1 ≤ (a i).natDegree := by
          have hc1 : (a i).coeff (2 * (split1K (a i)).natDegree + 1) ≠ 0 := by
            have := coeff_split1K (a i) (split1K (a i)).natDegree; intro h; rw [h, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr hz this
          exact Polynomial.le_natDegree_of_ne_zero hc1
        omega
    exact ⟨h0.trans (ha i), h1.trans (ha i)⟩
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 3 * (2 * L) + 1 ≤ 3 * (4 * L) + 1 by omega); omega)
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) := by
      exact add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log; dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hband_k : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) + (k : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ (5 * Cband + 5) * baseR := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    have hnum' : (num : ℝ) ≤ (Cband + 1) * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) := by
      have h1 : Cband * Real.log (m : ℝ) ≤ Cband * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hk3_ge1 hCband_pos.le
        nlinarith [mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ Real.log (m : ℝ))]
      have h2 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) := by nlinarith
      linarith
    dsimp only [baseR]; rw [div_le_iff₀ hden_pos]
    have hmul : (num : ℝ) * (m : ℝ) ≤ (5 * Cband + 5) * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) * (den : ℝ) := by
      calc (num : ℝ) * (m : ℝ) ≤ ((Cband + 1) * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
            mul_le_mul hnum' hdenR hm_pos.le (by positivity)
        _ = _ := by ring
    rw [show (5 * Cband + 5) * (((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) * (den : ℝ) =
      ((5 * Cband + 5) * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) * (den : ℝ)) / (m : ℝ) by ring,
      le_div_iff₀ hm_pos]
    exact hmul
  have hsqf1 : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * baseR := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * baseR := mul_le_mul_of_nonneg_left (h1m2_le.trans hbase_ge) (sq_nonneg _)
  have hsqf2_of : ∀ d' : ℕ, m - P.κ₀ ≤ d' → Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d' - k : ℕ) : ℝ) / 2) ≤ Csqf * baseR := fun d' hd' => by
    have hq_le : (qK K : ℝ) ^ (-((d' - k : ℕ) : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hqgt1.le ?_).trans P.hq_sqf2
      have hle : ((m - P.κ₀ - k : ℕ) : ℝ) ≤ ((d' - k : ℕ) : ℝ) := by exact_mod_cast (show m - P.κ₀ - k ≤ d' - k by omega)
      linarith
    calc Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d' - k : ℕ) : ℝ) / 2)
        ≤ Csqf * ((k + 1 : ℕ) : ℝ) ^ 3 * (1 / (m : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk_le_k3 (sq_nonneg _)) hq_le (by positivity) (by positivity)
      _ ≤ Csqf * ((k + 1 : ℕ) : ℝ) ^ 3 * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (by positivity)
      _ = Csqf * baseR := by dsimp only [baseR]; ring
  have hsel_of : ∀ d' : ℕ, m ≤ 2 * d' → 1 ≤ d' → 648 * ((k + 1 : ℕ) : ℝ) ^ 3 / (d' : ℝ) ≤ 1296 * baseR := fun d' hd' hd1 => by
    have hd_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd1
    have hdR : (m : ℝ) ≤ 2 * (d' : ℝ) := by exact_mod_cast hd'
    dsimp only [baseR]; rw [div_le_iff₀ hd_pos,
      show 1296 * (((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) * (d' : ℝ) =
        1296 * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) * (d' : ℝ) / (m : ℝ) by ring, le_div_iff₀ hm_pos]
    calc 648 * ((k + 1 : ℕ) : ℝ) ^ 3 * (m : ℝ)
        ≤ 648 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 * (d' : ℝ)) := mul_le_mul_of_nonneg_left hdR (by positivity)
      _ = 1296 * ((k + 1 : ℕ) : ℝ) ^ 3 * 1 * (d' : ℝ) := by ring
      _ ≤ 1296 * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) * (d' : ℝ) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (by positivity)) hd_pos.le
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1; have hm49 := P.hm49
  have hK1 := P.hK1_le; have hK2 := P.hK2_le; have hkm := P.hkm; have hmH := P.hmH
  have h2κ := P.h2κ_le; have hD1 := P.hD01_fit; have hD2 := P.hD02_fit
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Row Even (`degreeLT K m`)
    have hd := density_degDrop_or_isBadDilBandsK_degreeLT (K := K) (D := m) (κ₀ := P.κ₀) (k := k)
      (j₀ := P.j₁) (hstar := P.hstar) (D₀ := P.D₀1)
      (aTop := m - 2 * P.κ₀ - P.j₁) (bTop := m + k) (aMid := (m - 2 * P.κ₀ - P.j₁) / 2) (bMid := (m + 1) / 2)
      (by omega) hc (fun i => lt_of_le_of_lt (hsp_le i).2 (by omega)) (by omega) (by omega) hkm hD1 hα1_pos
    have htop := hband_k (m + k + 1 - (m - 2 * P.κ₀ - P.j₁)) (m - 2 * P.κ₀ - P.j₁)
      (by have : (m + k + 1 - (m - 2 * P.κ₀ - P.j₁) : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 + k := by omega
          have hR : ((m + k + 1 - (m - 2 * P.κ₀ - P.j₁) : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) + (k : ℝ) := by exact_mod_cast this
          linarith) (by omega) (by omega)
    have hmid := hband_k ((m + 1) / 2 + 1 - (m - 2 * P.κ₀ - P.j₁) / 2) ((m - 2 * P.κ₀ - P.j₁) / 2)
      (by have : ((m + 1) / 2 + 1 - (m - 2 * P.κ₀ - P.j₁) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
          have hR : (((m + 1) / 2 + 1 - (m - 2 * P.κ₀ - P.j₁) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
          linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) (by omega) (by omega)
    have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ baseR := P.hqκ.trans (h1m4_le.trans hbase_ge)
    have hrkt := P.hrk1.trans (h1m_le.trans hbase_ge)
    have hsf2 := hsqf2_of (m - P.κ₀) le_rfl
    have hsel := hsel_of (m - P.κ₀) (by omega) (by omega)
    refine (le_of_eq (by unfold isBadDilRowEvenK; congr!)).trans (hd.trans ?_)
    calc _ ≤ baseR + (L : ℝ) * (Csqf * baseR + Csqf * baseR + baseR + (5 * Cband + 5) * baseR + (5 * Cband + 5) * baseR + 1296 * baseR) := by
          refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)); linarith
      _ = (1 + (L : ℝ) * (2 * Csqf + 1 + 10 * Cband + 1306)) * baseR := by ring
      _ ≤ Cδ * baseR := mul_le_mul_of_nonneg_right (by
          dsimp only [Cδ, dilBadDensityConstK, Csqf, Cband]; linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]) (by dsimp only [baseR]; positivity)
      _ = Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [baseR]; ring
  · -- Col Even (`MonicDegK K m`)
    have hd := density_isBadDilBandsK_monic (K := K) (d := m) (k := k) (j₀ := P.j₂) (hstar := P.hstar) (D₀ := P.D₀2)
      (aTop := m - 1 - P.j₂) (bTop := m + k) (aMid := (m - 1 - P.j₂) / 2) (bMid := m / 2)
      hc (fun i => lt_of_le_of_lt (hsp_le i).1 (by omega)) (by omega) (by omega) (by omega) (by omega) hα2_pos
    have htop := hband_k (m + k + 1 - (m - 1 - P.j₂)) (m - 1 - P.j₂)
      (by have : (m + k + 1 - (m - 1 - P.j₂) : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 + k := by omega
          have hR : ((m + k + 1 - (m - 1 - P.j₂) : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) + (k : ℝ) := by exact_mod_cast this
          linarith) (by omega) (by omega)
    have hmid := hband_k (m / 2 + 1 - (m - 1 - P.j₂) / 2) ((m - 1 - P.j₂) / 2)
      (by have : (m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
          have hR : ((m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
          linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) (by omega) (by omega)
    have hrkt := P.hrk2.trans (h1m_le.trans hbase_ge)
    have hsf2 := hsqf2_of m (by omega)
    have hsel := hsel_of m (by omega) (by omega)
    refine (le_of_eq (by unfold isBadDilColEvenK; congr!)).trans (hd.trans ?_)
    calc _ ≤ (L : ℝ) * (Csqf * baseR + Csqf * baseR + baseR + (5 * Cband + 5) * baseR + (5 * Cband + 5) * baseR + 1296 * baseR) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _); linarith
      _ = ((L : ℝ) * (2 * Csqf + 1 + 10 * Cband + 1306)) * baseR := by ring
      _ ≤ Cδ * baseR := mul_le_mul_of_nonneg_right (by
          dsimp only [Cδ, dilBadDensityConstK, Csqf, Cband]; linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]) (by dsimp only [baseR]; positivity)
      _ = Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [baseR]; ring
  · -- Row Odd (`MonicDegK K m`)
    have hd := density_isBadDilBandsK_monic (K := K) (d := m) (k := k) (j₀ := P.j₁) (hstar := P.hstar) (D₀ := P.D₀1)
      (aTop := (m + 1) - P.j₁) (bTop := m + k) (aMid := ((m + 1) - P.j₁) / 2) (bMid := (m + 2) / 2)
      hc (fun i => lt_of_le_of_lt (hsp_le i).2 (by omega)) (by omega) (by omega) (by omega) (by omega) hα1_pos
    have htop := hband_k (m + k + 1 - ((m + 1) - P.j₁)) ((m + 1) - P.j₁)
      (by have : (m + k + 1 - ((m + 1) - P.j₁) : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 + k := by omega
          have hR : ((m + k + 1 - ((m + 1) - P.j₁) : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) + (k : ℝ) := by exact_mod_cast this
          linarith) (by omega) (by omega)
    have hmid := hband_k ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2) (((m + 1) - P.j₁) / 2)
      (by have : ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
          have hR : (((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
          linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) (by omega) (by omega)
    have hrkt := P.hrk1.trans (h1m_le.trans hbase_ge)
    have hsf2 := hsqf2_of m (by omega)
    have hsel := hsel_of m (by omega) (by omega)
    refine (le_of_eq (by unfold isBadDilRowOddK; congr!)).trans (hd.trans ?_)
    calc _ ≤ (L : ℝ) * (Csqf * baseR + Csqf * baseR + baseR + (5 * Cband + 5) * baseR + (5 * Cband + 5) * baseR + 1296 * baseR) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _); linarith
      _ = ((L : ℝ) * (2 * Csqf + 1 + 10 * Cband + 1306)) * baseR := by ring
      _ ≤ Cδ * baseR := mul_le_mul_of_nonneg_right (by
          dsimp only [Cδ, dilBadDensityConstK, Csqf, Cband]; linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]) (by dsimp only [baseR]; positivity)
      _ = Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [baseR]; ring
  · -- Col Odd (`degreeLT K (m + 1)`)
    have hd := density_degDrop_or_isBadDilBandsK_degreeLT (K := K) (D := m + 1) (κ₀ := P.κ₀) (k := k)
      (j₀ := P.j₂) (hstar := P.hstar) (D₀ := P.D₀2)
      (aTop := m - 2 * P.κ₀ - P.j₂) (bTop := m + k) (aMid := (m - 2 * P.κ₀ - P.j₂) / 2) (bMid := (m + 1) / 2)
      (by omega) hc (fun i => lt_of_le_of_lt (hsp_le i).1 (by omega)) (by omega) (by omega) (by omega) (by omega) hα2_pos
    have htop := hband_k (m + k + 1 - (m - 2 * P.κ₀ - P.j₂)) (m - 2 * P.κ₀ - P.j₂)
      (by have : (m + k + 1 - (m - 2 * P.κ₀ - P.j₂) : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 + k := by omega
          have hR : ((m + k + 1 - (m - 2 * P.κ₀ - P.j₂) : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) + (k : ℝ) := by exact_mod_cast this
          linarith) (by omega) (by omega)
    have hmid := hband_k ((m + 1) / 2 + 1 - (m - 2 * P.κ₀ - P.j₂) / 2) ((m - 2 * P.κ₀ - P.j₂) / 2)
      (by have : ((m + 1) / 2 + 1 - (m - 2 * P.κ₀ - P.j₂) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
          have hR : (((m + 1) / 2 + 1 - (m - 2 * P.κ₀ - P.j₂) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
          linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) (by omega) (by omega)
    have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ baseR := P.hqκ.trans (h1m4_le.trans hbase_ge)
    have hrkt := P.hrk2.trans (h1m_le.trans hbase_ge)
    have hsf2 := hsqf2_of (m + 1 - P.κ₀) (by omega)
    have hsel := hsel_of (m + 1 - P.κ₀) (by omega) (by omega)
    refine (le_of_eq (by unfold isBadDilColOddK; congr!)).trans (hd.trans ?_)
    calc _ ≤ baseR + (L : ℝ) * (Csqf * baseR + Csqf * baseR + baseR + (5 * Cband + 5) * baseR + (5 * Cband + 5) * baseR + 1296 * baseR) := by
          refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)); linarith
      _ = (1 + (L : ℝ) * (2 * Csqf + 1 + 10 * Cband + 1306)) * baseR := by ring
      _ ≤ Cδ * baseR := mul_le_mul_of_nonneg_right (by
          dsimp only [Cδ, dilBadDensityConstK, Csqf, Cband]; linarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]) (by dsimp only [baseR]; positivity)
      _ = Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [baseR]; ring

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_le_one_31e {L : ℕ} (f : Fin L → K[X]) :
    |∏ i : Fin L, muK (f i)| ≤ 1 := by
  have aux : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, abs_mul]
      have h1 : |muK (f x)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f x)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact aux Finset.univ

/-- **2×2 Quadrant Bound for Dilated Even Fibre L¹**. -/
theorem dil_even_fibreL1_le_of_params {L H_h m k : ℕ} {c a : Fin L → K[X]} (hL : 1 ≤ L)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ max (2 * k) H_h)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    (P : DilExp2LargeMParams K L H_h m k) :
    let C₁ : ℝ := vdcPowConst (2 * L) L (2 * L)
    let Cδ : ℝ := dilBadDensityConstK K L
    let CL2 : ℝ := 3 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) (2 * L) (4 * L)
    dilEvenFullSpaceFibreL1K c a m ≤
      (C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)) * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro C₁ Cδ CL2
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_31e (by have := P.hm49; omega)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk6_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 6 := one_le_pow₀ hk1
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCδ_pos : 0 < Cδ := dilBadDensityConstK_pos L
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  set S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
  set S₀ : Finset (MonicDegK K m) := Finset.univ
  set E₁ := S₁.filter (fun G₁ => isBadDilRowEvenK c a m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 k G₁.1)
  set E₀ := S₀.filter (fun G₀ => isBadDilColEvenK c a m P.j₂ P.j₂ P.hstar P.D₀2 k G₀.1)
  let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
    fun G₁ G₀ => ∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hlhs_eq : dilEvenFullSpaceFibreL1K c a m =
      (∑ G₁ ∈ S₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold dilEvenFullSpaceFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div]
    congr 1; refine Finset.sum_congr rfl (fun G₁ _ => by unfold dilEvenFibreSumK M; rw [Int.cast_sum])
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun _ _ _ _ => abs_prod_muK_le_one_31e _)
  have hQ₁ : (∑ G₁ ∈ S₁ \ E₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ G₁ ∈ S₁ \ E₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))| / (qK K : ℝ) ^ m ≤ C₁ / (m : ℝ) ^ 3 := fun G₁ hG₁ => by
      have hg : ¬ isBadDilRowEvenK c a m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 k G₁.1 := fun hb =>
        (Finset.mem_sdiff.mp hG₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have heq : |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))| = (|dilEvenFibreSumK c a m G₁.1| : ℝ) := by
        unfold dilEvenFibreSumK M; rw [Int.cast_sum]
      rw [heq]
      exact dil_good_row_even_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) (H_a := max (2 * k) H_h)
        hL P.hκ1 hc ha hndeg P.hm_box48 (by have := P.hmH; omega) (by have := P.hkm; omega)
        P.hj1_1 le_rfl (by have := P.hK1_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
        P.hR1 P.hpack1 P.hqj1 P.hqj1 P.hW16_1 P.hqmb16_1 hg
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      rw [← hS₁card]; exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
    have hstep1 : (∑ G₁ ∈ S₁ \ E₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤ C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ G₁ ∈ S₁ \ E₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))| / (qK K : ℝ) ^ m) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _G₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1) (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul hk6_ge1 h1 (by positivity) (by positivity)
      simpa only [one_mul, mul_assoc] using h2
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * (((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = _ := by ring
  obtain ⟨hδ1, hδ0, _, _⟩ := dil_exp2_bad_densities_le hL hc ha P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ G₁ ∈ S₁, (∑ G₀ ∈ S₀ \ E₀, (M G₁ G₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤ CL2 / (m : ℝ) ^ 4 := by
    have hmb_le : (m - 2 * P.κ₀) / 16 ≤ (m - 1) / 16 := Nat.div_le_div_right (by have := P.hκ1; omega)
    have hqmb16' : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) := by
      refine le_trans ?_ P.hqmb16_2
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hmb_le)
    have hcross_d : (((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadDilCrossGcdK c a P.κ₀ p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤
        3 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have h1 := card_badDilCrossGcd_even_le (m := m) (k := k) (H_a := max (2 * k) H_h) (D_cr := P.κ₀) hc ha (by have := P.hmH; omega) (by have := P.hkm; omega)
      refine h1.trans ?_
      have h2 : 2 / (qK K : ℝ) ^ (P.κ₀ + 1) ≤ 2 / (m : ℝ) ^ 4 := by
        have hinv : 1 / (qK K : ℝ) ^ (P.κ₀ + 1) ≤ 1 / (m : ℝ) ^ 4 := by
          refine le_trans ?_ P.hqκ
          rw [zpow_neg, zpow_natCast, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ P.κ₀))
        have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [mul_one_div] using hmul
      have h3 := P.hq_cross_B
      calc (L : ℝ) ^ 2 * (2 / (qK K : ℝ) ^ (P.κ₀ + 1) + 1 / (qK K : ℝ) ^ (m - k))
          ≤ (L : ℝ) ^ 2 * (2 / (m : ℝ) ^ 4 + 1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (sq_nonneg _)
        _ = 3 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    exact dil_gram_l2_even_le_pow (E₂ := vdcExpThreshold (4 * L) 4) (H_a := max (2 * k) H_h)
      hL hc ha hndeg P.hm49 (by have := P.hmH; omega) (by have := P.hkm; omega)
      P.hj2_1 le_rfl (by have := P.hK2_le; have := P.hκ1; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      (P.hR2.trans (Nat.div_le_div_right (by have := P.hκ1; omega)))
      ((Nat.mul_le_mul_left (4 * L + 1) (by have := P.hκ1; omega)).trans P.hpack2)
      P.hqj2 P.hqj2 P.hW16_2 hqmb16' hcross_d
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) *
            (Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ G₁ ∈ S₁, (∑ G₀ ∈ S₀ \ E₀, (M G₁ G₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ G₁ ∈ S₁, (∑ G₀ ∈ S₀ \ E₀, (M G₁ G₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * (((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2 (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
        (Cδ * CL2) * (((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      have hk3_12 : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((k + 1 : ℕ) : ℝ) ^ 12 := pow_le_pow_right₀ hk1 (by norm_num)
      have hl1_4 : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 4 := le_self_pow₀ hlog1 (by norm_num)
      have hm4_5 : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := pow_le_pow_right₀ hm1R (by norm_num)
      exact mul_le_mul (mul_le_mul hk3_12 hl1_4 (by positivity) (by positivity)) hm4_5 (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * (((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * (((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = _ := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = _ := by ring

/-- **2×2 Quadrant Bound for Dilated Odd Fibre L¹**. -/
theorem dil_odd_fibreL1_le_of_params {L H_h m k : ℕ} {c a : Fin L → K[X]} (hL : 1 ≤ L)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ max (2 * k) H_h)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    (P : DilExp2LargeMParams K L H_h m k) :
    let C₁ : ℝ := vdcPowConst (2 * L) L (2 * L)
    let Cδ : ℝ := dilBadDensityConstK K L
    let CL2 : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (3 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) (2 * L) (4 * L))
    dilOddFullSpaceFibreL1K c a m ≤
      (C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)) * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro C₁ Cδ CL2
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_31e (by have := P.hm49; omega)
  have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
  have hk6_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 6 := one_le_pow₀ hk1
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCδ_pos : 0 < Cδ := dilBadDensityConstK_pos L
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  set S₁ : Finset (MonicDegK K m) := Finset.univ
  set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
  set E₁ := S₁.filter (fun G₁ => isBadDilRowOddK c a m P.j₁ P.j₁ P.hstar P.D₀1 k G₁.1)
  set E₀ := S₀.filter (fun G₀ => isBadDilColOddK c a m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 k G₀.1)
  let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
    fun G₁ G₀ => ∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
  have hlhs_eq : dilOddFullSpaceFibreL1K c a m =
      (∑ G₁ ∈ S₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold dilOddFullSpaceFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1))]
    congr 1; refine Finset.sum_congr rfl (fun G₁ _ => by unfold dilOddFibreSumK M; rw [Int.cast_sum])
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun _ _ _ _ => abs_prod_muK_le_one_31e _)
  have hQ₁ : (∑ G₁ ∈ S₁ \ E₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ G₁ ∈ S₁ \ E₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))| / (qK K : ℝ) ^ (m + 1) ≤ C₁ / (m : ℝ) ^ 3 := fun G₁ hG₁ => by
      have hg : ¬ isBadDilRowOddK c a m P.j₁ P.j₁ P.hstar P.D₀1 k G₁.1 := fun hb =>
        (Finset.mem_sdiff.mp hG₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have heq : |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))| = (|dilOddFibreSumK c a m G₁.1| : ℝ) := by
        unfold dilOddFibreSumK M; rw [Int.cast_sum]
      rw [heq]
      have hqmb16' : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) := by
        refine le_trans ?_ P.hqmb16_1
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by omega)))
      exact dil_good_row_odd_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) (H_a := max (2 * k) H_h)
        hL hc ha hndeg (by have := P.hm49; omega) (by have := P.hmH; omega) (by have := P.hkm; omega)
        P.hj1_1 le_rfl (by have := P.hK1_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
        (P.hR1.trans (Nat.div_le_div_right (by omega)))
        ((Nat.mul_le_mul_left (2 * L + 1) (by omega)).trans P.hpack1)
        P.hqj1 P.hqj1 P.hW16_1 hqmb16' hg
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      rw [← hS₁card]; exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
    have hstep1 : (∑ G₁ ∈ S₁ \ E₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤ C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ G₁ ∈ S₁ \ E₁, |(∑ G₀ ∈ S₀, (M G₁ G₀ : ℝ))| / (qK K : ℝ) ^ (m + 1)) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _G₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m := div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1) (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      have h2 := mul_le_mul hk6_ge1 h1 (by positivity) (by positivity)
      simpa only [one_mul, mul_assoc] using h2
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * (((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = _ := by ring
  obtain ⟨_, _, hδ1, hδ0⟩ := dil_exp2_bad_densities_le hL hc ha P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ G₁ ∈ S₁, (∑ G₀ ∈ S₀ \ E₀, (M G₁ G₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤ CL2 / (m : ℝ) ^ 4 := by
    have hcross_d : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
        (fun p => (∀ i : Fin L, copPartPolyK (c i) (split0K (a i)) p.1.1 ≠ 0 ∧ copPartPolyK (c i) (split0K (a i)) p.2.1 ≠ 0) ∧
          HasBadDilCrossGcdK c a P.κ₀ p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
        3 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have h1 := card_badDilCrossGcd_odd_le (m := m) (k := k) (H_a := max (2 * k) H_h) (D_cr := P.κ₀) hc ha (by have := P.hmH; omega) (by have := P.hkm; omega)
      refine h1.trans ?_
      have h2 : 2 / (qK K : ℝ) ^ (P.κ₀ + 1) ≤ 2 / (m : ℝ) ^ 4 := by
        have hinv : 1 / (qK K : ℝ) ^ (P.κ₀ + 1) ≤ 1 / (m : ℝ) ^ 4 := by
          refine le_trans ?_ P.hqκ
          rw [zpow_neg, zpow_natCast, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ P.κ₀))
        have hmul := mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [mul_one_div] using hmul
      have h3 : 1 / (qK K : ℝ) ^ (m + 1 - k) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ P.hq_cross_B
        rw [one_div, one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
      calc (L : ℝ) ^ 2 * (2 / (qK K : ℝ) ^ (P.κ₀ + 1) + 1 / (qK K : ℝ) ^ (m + 1 - k))
          ≤ (L : ℝ) ^ 2 * (2 / (m : ℝ) ^ 4 + 1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left (add_le_add h2 h3) (sq_nonneg _)
        _ = 3 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    exact dil_gram_l2_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) (H_a := max (2 * k) H_h)
      hL P.hκ1 hc ha hndeg P.hm_box48 (by have := P.hmH; omega) (by have := P.hkm; omega)
      P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hW16_2 P.hqmb16_2 hcross_d
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) *
            (Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ G₁ ∈ S₁, (∑ G₀ ∈ S₀ \ E₀, (M G₁ G₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ G₁ ∈ S₁, (∑ G₀ ∈ S₀ \ E₀, (M G₁ G₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * (((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2 (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * ((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
        (Cδ * CL2) * (((k + 1 : ℕ) : ℝ) ^ 3 * Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      have hk3_12 : ((k + 1 : ℕ) : ℝ) ^ 3 ≤ ((k + 1 : ℕ) : ℝ) ^ 12 := pow_le_pow_right₀ hk1 (by norm_num)
      have hl1_4 : Real.log (m : ℝ) ≤ (Real.log (m : ℝ)) ^ 4 := le_self_pow₀ hlog1 (by norm_num)
      have hm4_5 : (m : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := pow_le_pow_right₀ hm1R (by norm_num)
      exact mul_le_mul (mul_le_mul hk3_12 hl1_4 (by positivity) (by positivity)) hm4_5 (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * (((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * (((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = _ := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = _ := by ring

/-! ## §4. Region A Bound & Main Exponent-2 Liouville Chowla Theorem over `K[X]` -/

/-- **Main Theorem (Exponent-2 Liouville Chowla over `K[X]`)**:
    For every finite field `K` of characteristic `2`, `L ≥ 1`, and injective shifts `h : Fin L → K[X]`,
    there exists `C > 0` such that for all `n ≥ 2`,
    `|liouvilleFullSpaceCorrK K h n| ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_liouville_chowla_Fq {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X])
    (hinj : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |liouvilleFullSpaceCorrK K h n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_dil_exp2_large_m_params (K := K) hL (shiftMaxPolyDegK h)
  -- Choose `N_A` so that for all `n ≥ N_A`, `6 * kCut n + 12 ≤ n` and `n / 3 ≥ M₀`
  obtain ⟨N_log, _, hNlog⟩ := exists_pow_le_exp_linear_31e 1 (c := Real.log 2 / 48) (by positivity)
  set N_A : ℕ := max (3 * M₀ + 24) (max N_log 64)
  set C₁ : ℝ := vdcPowConst (2 * L) L (2 * L)
  set Cδ : ℝ := dilBadDensityConstK K L
  set CL2e : ℝ := 3 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) (2 * L) (4 * L)
  set CL2o : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (3 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) (2 * L) (4 * L))
  set Ce : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2e)
  set Co : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2o)
  set C_A : ℝ := 9 * (Ce + Co) + 1
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCδ_pos : 0 < Cδ := dilBadDensityConstK_pos L
  have hCe_nn : 0 ≤ Ce := by dsimp only [Ce]; positivity
  have hCo_nn : 0 ≤ Co := by dsimp only [Co]; positivity
  have hCA_pos : 0 < C_A := by dsimp only [C_A]; linarith
  refine thm_liouville_corr_of_regionA_bound_Fq (K := K) hL h hinj (A_pow := 6) (N_A := N_A) hCA_pos ?_
  intro n hn d hcomp hk_lt hk2_le D k r₀
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  -- Step 1: `kCut n` is small compared to `n`, specifically `6 * kCut n + 12 ≤ n`
  have hlogn_le : (Nat.log 2 n : ℝ) ≤ (n : ℝ) / 48 := by
    have hpow_le : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 := hNlog n (by omega)
    rw [pow_one] at h1
    have h2 : Real.exp ((Nat.log 2 n : ℝ) * Real.log 2) ≤ Real.exp (Real.log 2 / 48 * (n : ℝ)) := by
      have hlhs : Real.exp ((Nat.log 2 n : ℝ) * Real.log 2) = (2 : ℝ) ^ Nat.log 2 n := by
        rw [← Real.log_pow, Real.exp_log (by positivity)]
      rw [hlhs]; exact hpow_le.trans h1
    have h3 := Real.exp_le_exp.mp h2
    have h4 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ ((n : ℝ) / 48) * Real.log 2 := by linarith
    exact (mul_le_mul_iff_left₀ hlog2_pos).mp h4
  have hnat_log_le : 48 * Nat.log 2 n ≤ n := by
    have h1 : 48 * (Nat.log 2 n : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast (by push_cast; exact h1 : ((48 * Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ))
  have hkCut_le : 6 * kCut n + 12 ≤ n := by unfold kCut; omega
  have hk_lt' : k < kCut n := hk_lt
  set n' := n - 2 * k
  set m := n' / 2
  have hm_ge_n3 : n ≤ 3 * m := by dsimp only [m, n']; omega
  have hm_ge_M0 : M₀ ≤ m := by dsimp only [m, n']; omega
  have hm_le_n : m ≤ n := by dsimp only [m, n']; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
  have hlogm_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos (by exact_mod_cast hm_le_n)
  -- Verify `k ≤ 8 * (Real.log m / Real.log 2 + 2)`
  have hk_log : (k : ℝ) ≤ 8 * (Real.log (m : ℝ) / Real.log 2 + 2) := by
    have hpow2 : (2 : ℝ) ^ Nat.log 2 n ≤ 3 * (m : ℝ) := by
      have h1 : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2 : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hm_ge_n3
      exact h1.trans h2
    have hlog_step : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) + 2 * Real.log 2 := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) hpow2
      rw [Real.log_pow, Real.log_mul (by norm_num) hm_pos.ne'] at h1
      have hlog3 : Real.log 3 ≤ 2 * Real.log 2 := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 2 ^ 2)
        rwa [Real.log_pow] at this
      linarith
    have hlog2_div : (Nat.log 2 n : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 2 := by
      have : ((Nat.log 2 n : ℝ) - 2) * Real.log 2 ≤ Real.log (m : ℝ) := by linarith
      have hdiv : (Nat.log 2 n : ℝ) - 2 ≤ Real.log (m : ℝ) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr this
      linarith
    have hk_le_cut : (k : ℝ) ≤ 4 * ((Nat.log 2 n : ℝ) + 1) := by
      have h1 : k ≤ 4 * (Nat.log 2 n + 1) := le_of_lt hk_lt
      exact_mod_cast h1
    have hdiv_nn : 0 ≤ Real.log (m : ℝ) / Real.log 2 := div_nonneg hlogm_nn hlog2_pos.le
    linarith
  obtain ⟨P⟩ := hP_ex m k hm_ge_M0 hk_log
  have hprops := dilated_tuple_props hinj hcomp.1 (Classical.choose_spec hcomp.2)
  have hratio : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hn_pos 2)]
    have h1 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlogm_nn hlogm_le 2
    have h2 : (n : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
      have hnm : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hm_ge_n3
      nlinarith
    calc (Real.log (m : ℝ)) ^ 2 * (n : ℝ) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 * (9 * (m : ℝ) ^ 2) :=
          mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
      _ = 9 * (Real.log (n : ℝ)) ^ 2 * (m : ℝ) ^ 2 := by ring
  have hbound_m : |dilatedCorrK (fun i => D /ₘ d i) (fun i => (r₀ + h i) /ₘ (d i) ^ 2) n'| ≤
      (Ce + Co) * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    by_cases hev : Even n'
    · have hn'_eq : n' = 2 * m := by obtain ⟨t, ht⟩ := hev; dsimp only [m]; omega
      rw [hn'_eq]
      refine (abs_dilatedCorrK_even_le_fibreL1 _ _ m).trans ?_
      have h1 := dil_even_fibreL1_le_of_params hL hprops.1 hprops.2.1 hprops.2.2 P
      exact h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)) (sq_nonneg _))
    · have hn'_eq : n' = 2 * m + 1 := by
        obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hev; dsimp only [m]; omega
      rw [hn'_eq]
      refine (abs_dilatedCorrK_odd_le_fibreL1 _ _ m).trans ?_
      have h1 := dil_odd_fibreL1_le_of_params hL hprops.1 hprops.2.1 hprops.2.2 P
      exact h1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)) (sq_nonneg _))
  calc |dilatedCorrK (fun i => D /ₘ d i) (fun i => (r₀ + h i) /ₘ (d i) ^ 2) n'|
      ≤ (Ce + Co) * ((k + 1 : ℕ) : ℝ) ^ 6 * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
        simpa only [mul_div_assoc] using hbound_m
    _ ≤ (Ce + Co) * ((k + 1 : ℕ) : ℝ) ^ 6 * (9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 9 * (Ce + Co) * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
    _ ≤ C_A * ((k + 1 : ℕ) : ℝ) ^ 6 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_A]; linarith) (by positivity)) (sq_nonneg _))
          (sq_nonneg _)

end DilatedQuadrantAssembly

end Char2Chowla.Part31e
