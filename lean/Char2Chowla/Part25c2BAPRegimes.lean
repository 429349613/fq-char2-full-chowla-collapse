/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c1ModulusDecompAndInjectivity
import Char2Chowla.Part25a1AffineFibreSlicing
import Char2Chowla.Part24b2CompleteChar2Chowla

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c2B: Universal Euler-Product Bounds, AP 1-Variable Selberg Sieve, and AP Regimes

Provides:
1. Universal Euler-product rearrangement bounds `eulerInv_one_le`, `eulerInv_two_le`,
   `phiRatioInv_le`, `eulerFacSq_le_log`, and `sum_divisors_two_pow_neg_le` (reused in BOTH
   Crown C2 pointwise AP Chowla and Crown C3 uniform large-shift Regime 2).
2. General 1-variable polynomial Selberg sieve `selberg1_ap_sieve` over any finite prime set `Pset`
   on an affine progression `c + S' * G`, yielding BOTH:
   - `selberg1_ap_irred_le`: irreducible count `≤ 2^{dG} * phiRatioInv S' / (z + 1)`, and
   - `card_monicDeg_coprime_le`: coprime count `≤ 6 * 2^b / phiRatioInv S'` for `b ≥ 8 k_S`,
     canceling `phiRatioInv S'` completely with **zero log loss** in AP Regime 1 & Regime 4b-i.
3. Exact divisibility, squarefull, smooth, 1-prime, 2-prime, Regime 1, Regime 2, and Regime 4b-i
   densities on `G ∈ MonicDeg dG`.
-/

namespace Char2Chowla.Part25c2B

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B1
open Char2Chowla.Part24b2B2
open Char2Chowla.Part25a1
open scoped Classical

/-! ## §1. Universal Euler-Product Rearrangement Bounds -/

private theorem two_zpow_neg_le_half {d : ℕ} (hd : 1 ≤ d) :
    (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 / 2 :=
  (zpow_le_zpow_right₀ (by norm_num) (by omega : -(d : ℤ) ≤ -(1 : ℤ))).trans_eq (by norm_num)

private theorem two_zpow_neg_le_quarter {d : ℕ} (hd : 2 ≤ d) :
    (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 / 4 :=
  (zpow_le_zpow_right₀ (by norm_num) (by omega : -(d : ℤ) ≤ -(2 : ℤ))).trans_eq (by norm_num)

private theorem one_sub_two_zpow_neg_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < 1 - (2 : ℝ) ^ (-(d : ℤ)) := by linarith [two_zpow_neg_le_half hd]

noncomputable def eulerInv (c : ℝ) (N : (ZMod 2)[X]) : ℝ :=
  ∏ P ∈ (irredSupp N).filter (fun P => 2 ≤ P.natDegree),
    (1 - c * (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹

noncomputable def phiRatioInv (N : (ZMod 2)[X]) : ℝ :=
  ∏ P ∈ irredSupp N, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹

theorem inv_one_sub_le_exp_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have hpos : 0 < 1 - x := by linarith
  have hmul : 1 ≤ (1 - x) * (1 + 2 * x) := by nlinarith
  have h1 : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀' hpos]; exact hmul
  exact h1.trans (by linarith [Real.add_one_le_exp (2 * x)])

theorem sum_inv_Icc_le_log (k : ℕ) (hk : 2 ≤ k) :
    (∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / (j : ℝ)) ≤ Real.log (k : ℝ) := by
  have hstep : ∀ j ∈ Finset.Icc 2 k,
      (1 : ℝ) / (j : ℝ) ≤ Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ) := fun j hj => by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hjmpos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < j - 1)
    have hrat : ((j - 1 : ℕ) : ℝ) / (j : ℝ) = 1 - 1 / (j : ℝ) := by
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
      rw [hcast, sub_div, div_self hjpos.ne']
    have hexp : ((j - 1 : ℕ) : ℝ) / (j : ℝ) ≤ Real.exp (-(1 / (j : ℝ))) := by
      rw [hrat]; linarith [Real.add_one_le_exp (-(1 / (j : ℝ)))]
    have hlog := Real.log_le_log (div_pos hjmpos hjpos) hexp
    rw [Real.log_div hjmpos.ne' hjpos.ne', Real.log_exp] at hlog
    linarith
  have htelesc : ∀ n : ℕ, 2 ≤ n →
      (∑ j ∈ Finset.Icc 2 n, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ))) =
        Real.log (n : ℝ) - Real.log ((1 : ℕ) : ℝ) := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [show Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]
      ring
  calc (∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / (j : ℝ))
      ≤ ∑ j ∈ Finset.Icc 2 k, (Real.log (j : ℝ) - Real.log ((j - 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = Real.log (k : ℝ) - Real.log ((1 : ℕ) : ℝ) := htelesc k hk
    _ = Real.log (k : ℝ) := by simp

theorem sum_irredSupp_two_pow_neg_le {N : (ZMod 2)[X]} (hN : N ≠ 0) (k : ℕ) (hk : 2 ≤ k)
    (hNk : N.natDegree < (k + 1) * 2 ^ k) :
    (∑ P ∈ (irredSupp N).filter (fun P => 2 ≤ P.natDegree), (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      Real.log (k : ℝ) + 1 / 2 := by
  set S := (irredSupp N).filter (fun P => 2 ≤ P.natDegree)
  set Slo := S.filter (fun P => P.natDegree ≤ k)
  set Shi := S.filter (fun P => ¬ P.natDegree ≤ k)
  have hsplit : (∑ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℤ))) =
      (∑ P ∈ Slo, (2 : ℝ) ^ (-(P.natDegree : ℤ))) + (∑ P ∈ Shi, (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
    (Finset.sum_filter_add_sum_filter_not S (fun P => P.natDegree ≤ k) _).symm
  have hlo : (∑ P ∈ Slo, (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤ Real.log (k : ℝ) := by
    have hsub : Slo ⊆ (Finset.Icc 2 k).biUnion monicIrredFinset := fun P hP => by
      have hm := Finset.mem_filter.mp hP; have hs := Finset.mem_filter.mp hm.1
      have hPr := prime_of_mem_irredSupp hs.1
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hs.2, hm.2⟩,
        mem_monicIrredFinset.mpr ⟨hPr.irreducible, rfl⟩⟩
    calc (∑ P ∈ Slo, (2 : ℝ) ^ (-(P.natDegree : ℤ)))
        ≤ ∑ P ∈ (Finset.Icc 2 k).biUnion monicIrredFinset, (2 : ℝ) ^ (-(P.natDegree : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ j ∈ Finset.Icc 2 k, ∑ P ∈ monicIrredFinset j, (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
          rw [Finset.sum_biUnion]
          intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
          exact hne ((mem_monicIrredFinset.mp h1).2.symm.trans (mem_monicIrredFinset.mp h2).2)
      _ ≤ ∑ j ∈ Finset.Icc 2 k, (1 : ℝ) / (j : ℝ) := Finset.sum_le_sum (fun j hj => by
          have hj1 : 1 ≤ j := le_trans (by norm_num) (Finset.mem_Icc.mp hj).1
          have hterm : (∑ P ∈ monicIrredFinset j, (2 : ℝ) ^ (-(P.natDegree : ℤ))) =
              (I2 j : ℝ) * (2 : ℝ) ^ (-(j : ℤ)) := by
            rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinset.mp hP).2]),
              Finset.sum_const, nsmul_eq_mul]; rfl
          rw [hterm, _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv,
            div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < j) : (0 : ℝ) < (j : ℝ)), one_mul]
          have hI2 := I2_upper_bound hj1; rw [Real.rpow_natCast] at hI2; linarith)
      _ ≤ Real.log (k : ℝ) := sum_inv_Icc_le_log k hk
  have hhi : (∑ P ∈ Shi, (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤ 1 / 2 := by
    have hprod_dvd : (∏ P ∈ Shi, P) ∣ N := by
      rw [prod_primes_dvd_iff Shi (fun P hP => prime_of_mem_irredSupp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1)]
      intro P hP
      have hPs := (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1
      exact (dvd_iff_mult_pos (prime_of_mem_irredSupp hPs) hN).mpr (mult_pos_of_mem_irredSupp hPs)
    have hsum_deg : (∑ P ∈ Shi, P.natDegree) ≤ N.natDegree := by
      have hmon : ∀ P ∈ Shi, P.Monic := fun P hP =>
        monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1).ne_zero
      rw [← Polynomial.natDegree_prod_of_monic Shi _ hmon]
      exact Polynomial.natDegree_le_of_dvd hprod_dvd hN
    have hcard_mul : Shi.card * (k + 1) ≤ N.natDegree := by
      calc Shi.card * (k + 1) = ∑ _P ∈ Shi, (k + 1) := by simp
        _ ≤ ∑ P ∈ Shi, P.natDegree := Finset.sum_le_sum (fun P hP => by
            have := (Finset.mem_filter.mp hP).2; omega)
        _ ≤ N.natDegree := hsum_deg
    have hcard_lt : Shi.card ≤ 2 ^ k := by
      by_contra hgt; push Not at hgt
      have : (k + 1) * 2 ^ k < Shi.card * (k + 1) := by
        rw [mul_comm (k + 1)]; exact Nat.mul_lt_mul_of_pos_right hgt (by omega)
      omega
    calc (∑ P ∈ Shi, (2 : ℝ) ^ (-(P.natDegree : ℤ)))
        ≤ ∑ _P ∈ Shi, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := Finset.sum_le_sum (fun P hP => by
            have := (Finset.mem_filter.mp hP).2
            exact zpow_le_zpow_right₀ (by norm_num) (by omega))
      _ = (Shi.card : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by simp
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt) (by positivity)
      _ = 1 / 2 := by
          rw [_root_.zpow_neg, zpow_natCast, pow_succ]; field_simp
  linarith

theorem eulerInv_le_of_c {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c ≤ 2) {N : (ZMod 2)[X]} (hN : N ≠ 0) :
    eulerInv c N ≤ Real.exp c * ((Nat.log 2 (N.natDegree + 2) + 1 : ℕ) : ℝ) ^ (2 * c) := by
  set k := Nat.log 2 (N.natDegree + 2) + 1
  have hk2 : 2 ≤ k := by
    have : 1 ≤ Nat.log 2 (N.natDegree + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hNk : N.natDegree < (k + 1) * 2 ^ k := by
    have hlt : N.natDegree + 2 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) (N.natDegree + 2)
    have h1 : 1 * 2 ^ k ≤ (k + 1) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
    omega
  have hsum := sum_irredSupp_two_pow_neg_le hN k hk2 hNk
  have hpt : ∀ P ∈ (irredSupp N).filter (fun P => 2 ≤ P.natDegree),
      (1 - c * (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ ≤ Real.exp (2 * c * (2 : ℝ) ^ (-(P.natDegree : ℤ))) := fun P hP => by
    have hpow := two_zpow_neg_le_quarter (Finset.mem_filter.mp hP).2
    have hlehalf : c * (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ 1 / 2 := by nlinarith
    exact (inv_one_sub_le_exp_two (by positivity) hlehalf).trans_eq (by ring_nf)
  have hpt_nn : ∀ P ∈ (irredSupp N).filter (fun P => 2 ≤ P.natDegree),
      0 ≤ (1 - c * (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ := fun P hP => by
    have hpow := two_zpow_neg_le_quarter (Finset.mem_filter.mp hP).2
    have : 0 < 1 - c * (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by nlinarith
    positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  calc eulerInv c N
      ≤ ∏ P ∈ (irredSupp N).filter (fun P => 2 ≤ P.natDegree),
          Real.exp (2 * c * (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
        Finset.prod_le_prod₀ hpt_nn hpt
    _ = Real.exp (2 * c * ∑ P ∈ (irredSupp N).filter (fun P => 2 ≤ P.natDegree), (2 : ℝ) ^ (-(P.natDegree : ℤ))) := by
        rw [← Real.exp_sum, ← Finset.mul_sum]
    _ ≤ Real.exp (2 * c * (Real.log (k : ℝ) + 1 / 2)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by positivity))
    _ = Real.exp c * Real.exp (Real.log (k : ℝ) * (2 * c)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp c * (k : ℝ) ^ (2 * c) := by
        rw [← Real.rpow_def_of_pos hkpos]

theorem eulerInv_one_le {N : (ZMod 2)[X]} (hN : N ≠ 0) :
    eulerInv 1 N ≤ 3 * ((Nat.log 2 (N.natDegree + 2) + 1 : ℕ) : ℝ) ^ 2 := by
  have h := eulerInv_le_of_c (c := 1) (by norm_num) (by norm_num) hN
  rw [show (2 : ℝ) * 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  have he : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  exact h.trans (mul_le_mul_of_nonneg_right he (by positivity))

theorem eulerInv_two_le {N : (ZMod 2)[X]} (hN : N ≠ 0) :
    eulerInv 2 N ≤ 9 * ((Nat.log 2 (N.natDegree + 2) + 1 : ℕ) : ℝ) ^ 4 := by
  have h := eulerInv_le_of_c (c := 2) (by norm_num) (by norm_num) hN
  rw [show (2 : ℝ) * 2 = (4 : ℕ) by norm_num, Real.rpow_natCast] at h
  have he2 : Real.exp 2 ≤ 9 := by
    have he1 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  exact h.trans (mul_le_mul_of_nonneg_right he2 (by positivity))

theorem phiRatioInv_le_four_mul_eulerInv (N : (ZMod 2)[X]) :
    phiRatioInv N ≤ 4 * eulerInv 1 N := by
  unfold phiRatioInv eulerInv
  rw [← Finset.prod_filter_mul_prod_filter_not (irredSupp N) (fun P => 2 ≤ P.natDegree)]
  have hnn : 0 ≤ ∏ P ∈ (irredSupp N).filter (fun P => 2 ≤ P.natDegree),
      (1 - 1 * (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ :=
    Finset.prod_nonneg (fun P hP => by
      have := two_zpow_neg_le_quarter (Finset.mem_filter.mp hP).2
      have : 0 < 1 - 1 * (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by linarith
      positivity)
  have hdeg1_sub : (irredSupp N).filter (fun P => ¬ 2 ≤ P.natDegree) ⊆ monicIrredFinset 1 := fun P hP => by
    have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSupp hm.1
    have hpos := Irreducible.natDegree_pos hPr.irreducible
    exact mem_monicIrredFinset.mpr ⟨hPr.irreducible, by omega⟩
  have hdeg1_card : ((irredSupp N).filter (fun P => ¬ 2 ≤ P.natDegree)).card ≤ 2 := by
    calc _ ≤ (monicIrredFinset 1).card := Finset.card_le_card hdeg1_sub
      _ = I2 1 := rfl
      _ ≤ 2 := by
        have h1 := I2_upper_bound (j := 1) le_rfl; rw [Real.rpow_natCast] at h1
        norm_num at h1; exact h1
  have hdeg1_prod : (∏ P ∈ (irredSupp N).filter (fun P => ¬ 2 ≤ P.natDegree),
      (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹) ≤ 4 := by
    have hterm : ∀ P ∈ (irredSupp N).filter (fun P => ¬ 2 ≤ P.natDegree),
        (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ = 2 := fun P hP => by
      have h1 := (mem_monicIrredFinset.mp (hdeg1_sub hP)).2; rw [h1]; norm_num
    rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    exact (pow_le_pow_right₀ (by norm_num) hdeg1_card).trans (by norm_num)
  simp_rw [one_mul] at hnn ⊢
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left hdeg1_prod hnn

theorem phiRatioInv_le {N : (ZMod 2)[X]} (hN : N ≠ 0) :
    phiRatioInv N ≤ 12 * ((Nat.log 2 (N.natDegree + 2) + 1 : ℕ) : ℝ) ^ 2 := by
  linarith [phiRatioInv_le_four_mul_eulerInv N, eulerInv_one_le hN]

theorem phiRatioInv_pos (N : (ZMod 2)[X]) : 0 < phiRatioInv N :=
  Finset.prod_pos (fun _P hP =>
    inv_pos.mpr (one_sub_two_zpow_neg_pos (Irreducible.natDegree_pos (prime_of_mem_irredSupp hP).irreducible)))

theorem one_le_phiRatioInv (N : (ZMod 2)[X]) : 1 ≤ phiRatioInv N := by
  unfold phiRatioInv
  refine Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun P hP => ?_)
  have hpos := one_sub_two_zpow_neg_pos (Irreducible.natDegree_pos (prime_of_mem_irredSupp hP).irreducible)
  have hlt1 : 1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ 1 := by linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(P.natDegree : ℤ)) by positivity]
  exact (one_le_inv₀ hpos).mpr hlt1

theorem eulerFacSq_le_log {N : (ZMod 2)[X]} (hN : N ≠ 0) :
    eulerFacSq N ≤ 9 * ((Nat.log 2 (N.natDegree + 2) + 1 : ℕ) : ℝ) ^ 4 := by
  have hle : (∏ P ∈ (irredSupp N).filter (fun P => 2 ≤ P.natDegree),
      (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤ eulerInv 1 N := by
    unfold eulerInv
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => ?_)
    have hx := two_zpow_neg_le_quarter (Finset.mem_filter.mp hP).2
    have hpos : 0 < 1 - 1 * (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by linarith
    rw [← one_div, le_div_iff₀ hpos]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by positivity
    nlinarith
  have h1 := eulerInv_one_le hN
  unfold eulerFacSq
  have hsq := pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) (hle.trans h1) 2
  exact hsq.trans_eq (by ring)

/-! ## §2. Exact Divisibility Density & General 1-Variable AP Selberg Sieve -/

theorem card_monicDeg_ap_dvd {dG : ℕ} {c S' D : (ZMod 2)[X]}
    (hDm : D.Monic) (hcop : IsCoprime D S') (hDd : D.natDegree ≤ dG) :
    ((Finset.univ : Finset (MonicDeg dG)).filter (fun G => D ∣ (c + S' * G.1))).card =
      2 ^ (dG - D.natDegree) := by
  obtain ⟨u, v, huv⟩ := hcop
  have hiff : ∀ G : MonicDeg dG, D ∣ (c + S' * G.1) ↔ D ∣ (G.1 + v * c) := fun G => by
    constructor
    · intro ⟨q, hq⟩
      refine ⟨v * q + u * G.1, ?_⟩
      have hmul : v * (c + S' * G.1) = D * (v * q) := by rw [hq]; ring
      have h1 : (v * S') * G.1 = (1 + u * D) * G.1 := by
        have : v * S' + u * D = 1 := by rw [add_comm]; exact huv
        have heq : v * S' = 1 + u * D := by
          calc v * S' = (v * S' + u * D) + u * D := by
                rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
            _ = 1 + u * D := by rw [this]
        rw [heq]
      calc G.1 + v * c = v * (c + S' * G.1) + u * D * G.1 := by
            have : v * (c + S' * G.1) = v * c + (v * S') * G.1 := by ring
            rw [this, h1]
            calc G.1 + v * c = v * c + G.1 + (u * D * G.1 + u * D * G.1) := by
                  rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]; ring
              _ = v * c + (1 + u * D) * G.1 + u * D * G.1 := by ring
        _ = D * (v * q + u * G.1) := by rw [hmul]; ring
    · intro ⟨q, hq⟩
      refine ⟨S' * q + u * c, ?_⟩
      have h1 : S' * (v * c) = (1 + u * D) * c := by
        have : v * S' + u * D = 1 := by rw [add_comm]; exact huv
        have heq : v * S' = 1 + u * D := by
          calc v * S' = (v * S' + u * D) + u * D := by
                rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
            _ = 1 + u * D := by rw [this]
        calc S' * (v * c) = (v * S') * c := by ring
          _ = (1 + u * D) * c := by rw [heq]
      calc c + S' * G.1 = S' * (G.1 + v * c) + u * D * c := by
            rw [mul_add, h1]
            calc c + S' * G.1 = S' * G.1 + c + (u * D * c + u * D * c) := by
                  rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]; ring
              _ = S' * G.1 + (1 + u * D) * c + u * D * c := by ring
        _ = D * (S' * q + u * c) := by rw [hq]; ring
  set r := (v * c) %ₘ D
  have hiff2 : ∀ G : MonicDeg dG, D ∣ (c + S' * G.1) ↔ D ∣ (G.1 + r) := fun G => by
    rw [hiff G]
    have hdv : D ∣ (v * c + r) := by
      have hdiv := Polynomial.modByMonic_add_div (v * c) D
      refine ⟨(v * c) /ₘ D, ?_⟩
      calc v * c + r = (r + D * ((v * c) /ₘ D)) + r := by conv_lhs => rw [← hdiv]
        _ = D * ((v * c) /ₘ D) + (r + r) := by ring
        _ = D * ((v * c) /ₘ D) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    have heq : G.1 + v * c = (G.1 + r) + (v * c + r) := by
      calc G.1 + v * c = G.1 + v * c + (r + r) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = (G.1 + r) + (v * c + r) := by ring
    constructor
    · intro h; rw [heq] at h
      have hadd := dvd_add h hdv
      have hcancel : (G.1 + r) + (v * c + r) + (v * c + r) = G.1 + r := by
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact hcancel ▸ hadd
    · intro h; rw [heq]; exact dvd_add h hdv
  have hcard_eq : ((Finset.univ : Finset (MonicDeg dG)).filter (fun G => D ∣ (c + S' * G.1))).card =
      ((shortInterval (Polynomial.X ^ dG + r) dG).filter (fun F => D ∣ F)).card := by
    refine Finset.card_bij (fun G _ => G.1 + r) (fun G hG => ?_) (fun G₁ _ G₂ _ heq => Subtype.ext (add_right_cancel heq)) (fun F hF => ?_)
    · have hm := Finset.mem_filter.mp hG
      have hmem : G.1 + r ∈ shortInterval (Polynomial.X ^ dG + r) dG := by
        rw [mem_shortInterval_iff]
        have hrew : (G.1 + r) + (Polynomial.X ^ dG + r) = G.1 + Polynomial.X ^ dG := by
          calc (G.1 + r) + (Polynomial.X ^ dG + r) = G.1 + Polynomial.X ^ dG + (r + r) := by ring
            _ = G.1 + Polynomial.X ^ dG := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        rw [hrew, Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
        by_cases hkd : k = dG
        · subst hkd; simp [← G.2.2, G.2.1.coeff_natDegree, CharTwo.add_self_eq_zero]
        · rw [ite_eq_right hkd, add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G.2.2]; omega)]
      exact Finset.mem_filter.mpr ⟨hmem, (hiff2 G).mp hm.2⟩
    · have hm := Finset.mem_filter.mp hF
      have hlt : F + (Polynomial.X ^ dG + r) ∈ Polynomial.degreeLT (ZMod 2) dG := mem_shortInterval_iff.mp hm.1
      have hGmon : (F + r).Monic ∧ (F + r).natDegree = dG := by
        have hrew : F + r = Polynomial.X ^ dG + (F + (Polynomial.X ^ dG + r)) := by
          calc F + r = (F + r) + (Polynomial.X ^ dG + Polynomial.X ^ dG) := by
                rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
            _ = Polynomial.X ^ dG + (F + (Polynomial.X ^ dG + r)) := by ring
        rw [hrew]
        have hdeg_lt : (F + (Polynomial.X ^ dG + r)).degree < (Polynomial.X ^ dG : (ZMod 2)[X]).degree := by
          rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp hlt
        refine ⟨(Polynomial.monic_X_pow dG).add_of_left hdeg_lt, ?_⟩
        have hnat : (F + (Polynomial.X ^ dG + r)).natDegree < (Polynomial.X ^ dG : (ZMod 2)[X]).natDegree ∨ dG = 0 := by
          by_cases hd0 : dG = 0
          · exact Or.inr hd0
          · left; rw [Polynomial.natDegree_X_pow]
            by_cases h0 : F + (Polynomial.X ^ dG + r) = 0
            · rw [h0, Polynomial.natDegree_zero]; omega
            · have := Polynomial.mem_degreeLT.mp hlt; rw [Polynomial.degree_eq_natDegree h0] at this
              exact WithBot.coe_lt_coe.mp this
        rcases hnat with hlt' | rfl
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt', Polynomial.natDegree_X_pow]
        · have h0 : F + (Polynomial.X ^ 0 + r) = 0 := by
            by_contra hne; have := Polynomial.mem_degreeLT.mp hlt; rw [Polynomial.degree_eq_natDegree hne] at this
            exact absurd (WithBot.coe_lt_coe.mp this) (Nat.not_lt_zero _)
          rw [h0, add_zero, pow_zero, Polynomial.natDegree_one]
      refine ⟨⟨F + r, hGmon⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff2 ⟨F + r, hGmon⟩).mpr ?_⟩, ?_⟩
      · simpa [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly] using hm.2
      · simp [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly]
  rw [hcard_eq, card_shortInterval_dvd (Polynomial.X ^ dG + r) dG hDm hDd]

noncomputable def selbergG1 (S : Finset (ZMod 2)[X]) : ℝ :=
  ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℤ))

noncomputable def selbergH1 (E : Finset (ZMod 2)[X]) : ℝ :=
  ∏ P ∈ E, ((2 : ℝ) ^ P.natDegree - 1)

private theorem selberg1P_mobius_inv (z : ℕ) (Pset : Finset (ZMod 2)[X]) (y : Finset (ZMod 2)[X] → ℝ) :
    let U := Pset.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)
    let lam : Finset (ZMod 2)[X] → ℝ := fun S =>
      (selbergG1 S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
    ∀ E₀ ∈ U, ∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * selbergG1 S = y E₀ := by
  intro U lam E₀ hE₀
  have hGpos : ∀ S : Finset (ZMod 2)[X], 0 < selbergG1 S := fun _ => Finset.prod_pos (fun _ _ => by positivity)
  have hsimp : ∀ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * selbergG1 S =
      ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := fun S _ => by
    dsimp only [lam]; field_simp [(hGpos S).ne']
  rw [Finset.sum_congr rfl hsimp]
  have hswap : (∑ S ∈ U.filter (fun S => E₀ ⊆ S), ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E) =
      ∑ E ∈ U.filter (fun E => E₀ ⊆ E), (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) * y E := by
    have h1 : ∀ S ∈ U.filter (fun S => E₀ ⊆ S),
        (∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E) =
        ∑ E ∈ U.filter (fun E => E₀ ⊆ E), if S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := fun S hS => by
      rw [← Finset.sum_filter]; refine Finset.sum_congr (by
        ext E; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hE, hSE⟩ => ⟨⟨hE, (Finset.mem_filter.mp hS).2.trans hSE⟩, hSE⟩, fun ⟨⟨hE, _⟩, hSE⟩ => ⟨hE, hSE⟩⟩) (fun _ _ => rfl)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun E _ => ?_)
    rw [Finset.sum_mul, ← Finset.sum_filter]; exact Finset.sum_congr (by ext S; simp only [Finset.mem_filter]; tauto) (fun _ _ => rfl)
  rw [hswap]
  have hinner : ∀ E ∈ U.filter (fun E => E₀ ⊆ E),
      (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) = if E = E₀ then 1 else 0 := fun E hE => by
    have hEm := Finset.mem_filter.mp hE
    have hfilt : U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E) = (E \ E₀).powerset.image (fun A => E₀ ∪ A) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨S \ E₀, Finset.sdiff_subset_sdiff h2 Subset.rfl, Finset.union_sdiff_of_subset h1⟩
      · rintro ⟨A, hA, rfl⟩
        have hsubE : E₀ ∪ A ⊆ E := Finset.union_subset hEm.2 (hA.trans Finset.sdiff_subset)
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsubE.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hEm.1).1)),
          (Finset.sum_le_sum_of_subset hsubE).trans (Finset.mem_filter.mp hEm.1).2⟩, Finset.subset_union_left, hsubE⟩
    rw [hfilt, Finset.sum_image (fun A₁ h1 A₂ h2 heq => by
      have hd1 : Disjoint E₀ A₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp h1)
      have hd2 : Disjoint E₀ A₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp h2)
      rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq])]
    have hcard : ∀ A ∈ (E \ E₀).powerset, E.card - (E₀ ∪ A).card = ((E \ E₀) \ A).card := fun A hA => by
      have hsubE : E₀ ∪ A ⊆ E := Finset.union_subset hEm.2 ((Finset.mem_powerset.mp hA).trans Finset.sdiff_subset)
      have heqS : E \ (E₀ ∪ A) = (E \ E₀) \ A := by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      rw [← heqS, Finset.card_sdiff, Finset.inter_eq_left.mpr hsubE]
    have hbij : (∑ A ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ A).card)) =
        ∑ B ∈ (E \ E₀).powerset, (-1 : ℝ) ^ B.card :=
      Finset.sum_bij (fun A _ => (E \ E₀) \ A) (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
        (fun A₁ h1 A₂ h2 heq => by
          rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h1),
            ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp h2), heq])
        (fun B hB => ⟨(E \ E₀) \ B, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hB)⟩)
        (fun A hA => by rw [hcard A hA])
    rw [hbij]
    by_cases hEE : E = E₀
    · subst hEE; simp
    · rw [ite_eq_right hEE]
      obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr (fun h => hEE (Finset.Subset.antisymm h hEm.2))
      have hprod : (∑ B ∈ (E \ E₀).powerset, (-1 : ℝ) ^ B.card) = ∏ _x ∈ E \ E₀, (1 + (-1 : ℝ)) := by
        rw [Finset.prod_one_add]; exact Finset.sum_congr rfl (fun _ _ => by simp)
      rw [hprod, Finset.prod_eq_zero hx (by norm_num)]
  rw [Finset.sum_congr rfl (fun E hE => by rw [hinner E hE]), Finset.sum_eq_single E₀]
  · simp
  · intro E _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hE₀, Subset.rfl⟩) hnot

private theorem selberg1P_optimal_form (z : ℕ) (Pset : Finset (ZMod 2)[X])
    (hP : ∀ P ∈ Pset, Prime P) :
    let U := Pset.powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)
    let J : ℝ := ∑ E ∈ U, (selbergH1 E)⁻¹
    0 < J ∧ ∃ lam : Finset (ZMod 2)[X] → ℝ, lam ∅ = 1 ∧
      ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG1 (S₁ ∪ S₂) = J⁻¹ := by
  intro U J
  have hHpos : ∀ E ∈ U, 0 < selbergH1 E := fun E hE => Finset.prod_pos (fun P hPm => by
    have hPr := hP P (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1 hPm)
    have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hPr.irreducible
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h1)
    linarith)
  have hGpos : ∀ S : Finset (ZMod 2)[X], 0 < selbergG1 S := fun _ => Finset.prod_pos (fun _ _ => by positivity)
  have hEmpty : ∅ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  have hJpos : 0 < J := lt_of_lt_of_le (inv_pos.mpr (hHpos ∅ hEmpty))
    (Finset.single_le_sum (fun E hE => inv_nonneg.mpr (hHpos E hE).le) hEmpty)
  let y : Finset (ZMod 2)[X] → ℝ := fun E => (-1 : ℝ) ^ E.card / (selbergH1 E * J)
  let lam : Finset (ZMod 2)[X] → ℝ := fun S =>
    (selbergG1 S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  have hmob := selberg1P_mobius_inv z Pset y
  refine ⟨hJpos, lam, ?_, ?_⟩
  · dsimp only [lam, y]
    have hG0 : selbergG1 ∅ = 1 := rfl
    rw [hG0, inv_one, one_mul, show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset (ZMod 2)[X]).card) *
        ((-1 : ℝ) ^ E.card / (selbergH1 E * J)) = (selbergH1 E)⁻¹ / J := fun E _ => by
      simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (selbergH1 E * J))
          = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (selbergH1 E * J) := by ring
        _ = (selbergH1 E)⁻¹ / J := by rw [hsq]; field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hJpos.ne']
  · have hGH : ∀ S₁ S₂ : Finset (ZMod 2)[X],
        selbergG1 (S₁ ∪ S₂) = selbergG1 S₁ * selbergG1 S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH1 E := fun S₁ S₂ => by
      have hinv : (selbergG1 (S₁ ∩ S₂))⁻¹ = ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH1 E := by
        unfold selbergG1 selbergH1; rw [← Finset.prod_inv_distrib]
        simp_rw [_root_.zpow_neg, zpow_natCast, inv_inv]
        rw [Finset.prod_congr rfl (fun P _ => (by ring : (2 : ℝ) ^ P.natDegree = 1 + ((2 : ℝ) ^ P.natDegree - 1))),
          Finset.prod_one_add]
      rw [← hinv]
      have hprod : selbergG1 (S₁ ∪ S₂) * selbergG1 (S₁ ∩ S₂) = selbergG1 S₁ * selbergG1 S₂ := Finset.prod_union_inter
      have hpos := (hGpos (S₁ ∩ S₂)).ne'
      field_simp [hpos]; linarith
    have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG1 (S₁ ∪ S₂)) =
        ∑ E ∈ U, selbergH1 E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * selbergG1 S) ^ 2 := by
      simp_rw [hGH]
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * (selbergG1 S₁ * selbergG1 S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH1 E) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH1 E * (lam S₁ * selbergG1 S₁) * (lam S₂ * selbergG1 S₂) else 0 := by
        intro S₁ hS₁ S₂ _; rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        have hsub : (S₁ ∩ S₂).powerset ⊆ U := fun E hE => by
          have hm1 := Finset.mem_filter.mp hS₁
          have hES₁ : E ⊆ S₁ := (Finset.mem_powerset.mp hE).trans Finset.inter_subset_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hES₁.trans (Finset.mem_powerset.mp hm1.1)),
            (Finset.sum_le_sum_of_subset hES₁).trans hm1.2⟩
        have hfeq : U.filter (fun E => E ⊆ S₁ ∧ E ⊆ S₂) = (S₁ ∩ S₂).powerset := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub (Finset.mem_powerset.mpr (Finset.subset_inter h.1 h.2)), h⟩⟩
        rw [hfeq]; exact Finset.sum_congr rfl (fun E _ => by ring)
      calc _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, ∑ E ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH1 E * (lam S₁ * selbergG1 S₁) * (lam S₂ * selbergG1 S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH1 E * (lam S₁ * selbergG1 S₁) * (lam S₂ * selbergG1 S₂) else 0 := by
            rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        _ = _ := Finset.sum_congr rfl (fun E _ => by
            rw [sq, Finset.sum_mul, Finset.mul_sum]; conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S₁ _ => ?_)
            by_cases h1 : E ⊆ S₁
            · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum]; conv_rhs => rw [Finset.sum_filter]
              exact Finset.sum_congr rfl (fun S₂ _ => by by_cases h2 : E ⊆ S₂; simp [h1, h2]; ring; simp [h1, h2])
            · rw [ite_eq_right h1]; exact Finset.sum_eq_zero (fun S₂ _ => by simp [h1]))
    rw [hdiag]
    have hterm : ∀ E ∈ U, selbergH1 E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * selbergG1 S) ^ 2 =
        (selbergH1 E)⁻¹ / J ^ 2 := fun E hE => by
      rw [hmob E hE]; dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, hsq]; field_simp [(hHpos E hE).ne', hJpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    change J / J ^ 2 = J⁻¹; field_simp [hJpos.ne']

/-- **General 1-variable polynomial Selberg sieve** on `c + S' * G` over any prime set `Pset`
disjoint from `irredSupp S'`. -/
theorem selberg1_ap_sieve {dG z : ℕ} {c S' : (ZMod 2)[X]} (hzN : 2 * z ≤ dG)
    (Pset : Finset (ZMod 2)[X]) (hP : ∀ P ∈ Pset, Prime P ∧ ¬ (P ∣ S')) :
    let U := Pset.powerset.filter (fun E => (∑ P ∈ E, P.natDegree) ≤ z)
    (((Finset.univ : Finset (MonicDeg dG)).filter
        (fun G => ∀ P ∈ Pset, ¬ (P ∣ (c + S' * G.1)))).card : ℝ) ≤
      (2 : ℝ) ^ dG * (∑ E ∈ U, (selbergH1 E)⁻¹)⁻¹ := by
  intro U
  set J : ℝ := ∑ E ∈ U, (selbergH1 E)⁻¹
  obtain ⟨_, lam, hlam0, hquad⟩ := selberg1P_optimal_form z Pset (fun P hPm => (hP P hPm).1)
  set Good := (Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∀ P ∈ Pset, ¬ (P ∣ (c + S' * G.1)))
  have hpt : ∀ G ∈ Good, (1 : ℝ) ≤ (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (c + S' * G.1) then lam S else 0) ^ 2 := fun G hG => by
    have hno := (Finset.mem_filter.mp hG).2
    have honly : ∀ S ∈ U, (∏ P ∈ S, P) ∣ (c + S' * G.1) → S = ∅ := fun S hS hd => by
      by_contra hne; obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hno P (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hPS)
        (dvd_trans (Finset.dvd_prod_of_mem (fun Q => Q) hPS) hd)
    have hsum1 : (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (c + S' * G.1) then lam S else 0) = 1 := by
      rw [Finset.sum_eq_single ∅]
      · simp [hlam0]
      · intro S hS hne; rw [ite_eq_right (fun hd => hne (honly S hS hd))]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩) hnot
    rw [hsum1]; norm_num
  calc (Good.card : ℝ) = ∑ _G ∈ Good, (1 : ℝ) := by simp
    _ ≤ ∑ G : MonicDeg dG, (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (c + S' * G.1) then lam S else 0) ^ 2 :=
        (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
    _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
          (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => (∏ P ∈ S₁ ∪ S₂, P) ∣ (c + S' * G.1))).card : ℝ) := by
        have hsq : ∀ G : MonicDeg dG,
            (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (c + S' * G.1) then lam S else 0) ^ 2 =
            ∑ S₁ ∈ U, ∑ S₂ ∈ U, if (∏ P ∈ S₁ ∪ S₂, P) ∣ (c + S' * G.1) then lam S₁ * lam S₂ else 0 := fun G => by
          rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hpr : ∀ S ∈ U, ∀ P ∈ S, Prime P := fun S hS P hPm => (hP P (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hPm)).1
          have hiff : ((∏ P ∈ S₁, P) ∣ (c + S' * G.1) ∧ (∏ P ∈ S₂, P) ∣ (c + S' * G.1)) ↔
              (∏ P ∈ S₁ ∪ S₂, P) ∣ (c + S' * G.1) := by
            rw [prod_primes_dvd_iff S₁ (hpr S₁ hS₁), prod_primes_dvd_iff S₂ (hpr S₂ hS₂),
              prod_primes_dvd_iff (S₁ ∪ S₂) (fun P hPm => (Finset.mem_union.mp hPm).elim (hpr S₁ hS₁ P) (hpr S₂ hS₂ P))]
            exact ⟨fun ⟨h1, h2⟩ P hPm => (Finset.mem_union.mp hPm).elim (h1 P) (h2 P),
              fun h => ⟨fun P hPm => h P (Finset.mem_union_left _ hPm), fun P hPm => h P (Finset.mem_union_right _ hPm)⟩⟩
          by_cases h1 : (∏ P ∈ S₁, P) ∣ (c + S' * G.1)
          · by_cases h2 : (∏ P ∈ S₂, P) ∣ (c + S' * G.1)
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
            · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun hu => h2 (hiff.mpr hu).2)]
          · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hu => h1 (hiff.mpr hu).1)]
        simp_rw [hsq]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun S₁ _ => ?_); rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun S₂ _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm])
    _ = (2 : ℝ) ^ dG * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG1 (S₁ ∪ S₂) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
        have hpr : ∀ P ∈ S₁ ∪ S₂, Prime P ∧ ¬ (P ∣ S') := fun P hPm => (Finset.mem_union.mp hPm).elim
          (fun h => hP P (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1 h))
          (fun h => hP P (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1 h))
        have hmon : ∀ P ∈ S₁ ∪ S₂, P.Monic := fun P hPm => monic_of_ne_zero (hpr P hPm).1.ne_zero
        have hDm : (∏ P ∈ S₁ ∪ S₂, P).Monic := Polynomial.monic_prod_of_monic _ _ hmon
        have hDd : (∏ P ∈ S₁ ∪ S₂, P).natDegree = ∑ P ∈ S₁ ∪ S₂, P.natDegree := Polynomial.natDegree_prod_of_monic _ _ hmon
        have hcop : IsCoprime (∏ P ∈ S₁ ∪ S₂, P) S' :=
          IsCoprime.prod_left (fun P hPm => (hpr P hPm).1.irreducible.coprime_iff_not_dvd.mpr (hpr P hPm).2)
        have hdeg_le : (∏ P ∈ S₁ ∪ S₂, P).natDegree ≤ dG := by
          rw [hDd]; have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
          have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree); omega
        rw [card_monicDeg_ap_dvd hDm hcop hdeg_le]
        have hGeq : ((2 ^ (dG - (∏ P ∈ S₁ ∪ S₂, P).natDegree) : ℕ) : ℝ) = (2 : ℝ) ^ dG * selbergG1 (S₁ ∪ S₂) := by
          unfold selbergG1; simp_rw [_root_.zpow_neg, zpow_natCast]
          rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hDd]; push_cast
          rw [show (2 : ℝ) ^ dG = (2 : ℝ) ^ (dG - (∏ P ∈ S₁ ∪ S₂, P).natDegree) * (2 : ℝ) ^ (∏ P ∈ S₁ ∪ S₂, P).natDegree by
            rw [← pow_add, Nat.sub_add_cancel hdeg_le]]
          field_simp
        rw [hGeq]; ring
    _ = (2 : ℝ) ^ dG * J⁻¹ := by rw [hquad]

private theorem sum_badPolys_le_phiRatioInv (z : ℕ) {S' : (ZMod 2)[X]} :
    let AllPolys := (Finset.range (z + 1)).biUnion (fun d => (Finset.univ : Finset (MonicDeg d)).image Subtype.val)
    let BadPolys := AllPolys.filter (fun A => irredSupp A ⊆ irredSupp S')
    (∑ A ∈ BadPolys, (2 : ℝ) ^ (-(A.natDegree : ℤ))) ≤ phiRatioInv S' := by
  intro AllPolys BadPolys
  set SS := irredSupp S'
  let box : Finset (∀ P : SS, ℕ) := Fintype.piFinset (fun _ : SS => Finset.range (z + 1))
  let φ : (ZMod 2)[X] → (∀ P : SS, ℕ) := fun A P => mult A P.1
  have hmaps : ∀ A ∈ BadPolys, φ A ∈ box := fun A hA => by
    obtain ⟨d, hd, hAm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hA).1
    obtain ⟨Am, _, rfl⟩ := Finset.mem_image.mp hAm
    refine Fintype.mem_piFinset.mpr (fun P => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_))
    have hPr := prime_of_mem_irredSupp P.2
    have hle := Polynomial.natDegree_le_of_dvd ((pow_dvd_iff_mult_le hPr Am.2.1.ne_zero _).mpr le_rfl) Am.2.1.ne_zero
    rw [Polynomial.natDegree_pow, Am.2.2] at hle
    have hP1 := Irreducible.natDegree_pos hPr.irreducible; have := Finset.mem_range.mp hd
    nlinarith
  have hAeq : ∀ A ∈ BadPolys, A = ∏ P ∈ SS.attach, P.1 ^ φ A P := fun A hA => by
    obtain ⟨_, _, hAm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hA).1
    obtain ⟨Am, _, rfl⟩ := Finset.mem_image.mp hAm
    conv_lhs => rw [eq_prod_irredSupp Am.2.1.ne_zero]
    rw [Finset.prod_attach SS (fun P => P ^ mult Am.1 P)]
    refine Finset.prod_subset (Finset.mem_filter.mp hA).2 (fun P _ hnot => ?_)
    unfold mult; rw [Multiset.count_eq_zero.mpr (fun hmem => hnot (Multiset.mem_toFinset.mpr hmem)), pow_zero]
  have hinj : ∀ A₁ ∈ BadPolys, ∀ A₂ ∈ BadPolys, φ A₁ = φ A₂ → A₁ = A₂ := fun A₁ h1 A₂ h2 heq => by
    rw [hAeq A₁ h1, hAeq A₂ h2]; exact Finset.prod_congr rfl (fun P _ => by rw [congrFun heq P])
  have hdeg : ∀ A ∈ BadPolys, (2 : ℝ) ^ (-(A.natDegree : ℤ)) =
      ∏ P : SS, (2 : ℝ) ^ (-((φ A P * P.1.natDegree : ℕ) : ℤ)) := fun A hA => by
    have hmon : ∀ P ∈ SS.attach, (P.1 ^ φ A P).Monic := fun P _ =>
      (monic_of_ne_zero (prime_of_mem_irredSupp P.2).ne_zero).pow _
    have hd : A.natDegree = ∑ P : SS, φ A P * P.1.natDegree := by
      conv_lhs => rw [hAeq A hA]
      rw [Polynomial.natDegree_prod_of_monic SS.attach _ hmon]
      exact Finset.sum_congr rfl (fun P _ => Polynomial.natDegree_pow _ _)
    rw [hd]; simp_rw [_root_.zpow_neg, zpow_natCast]; rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  calc (∑ A ∈ BadPolys, (2 : ℝ) ^ (-(A.natDegree : ℤ)))
      = ∑ e ∈ BadPolys.image φ, ∏ P : SS, (2 : ℝ) ^ (-((e P * P.1.natDegree : ℕ) : ℤ)) := by
        rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hdeg
    _ ≤ ∑ e ∈ box, ∏ P : SS, (2 : ℝ) ^ (-((e P * P.1.natDegree : ℕ) : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    _ = ∏ P : SS, ∑ e ∈ Finset.range (z + 1), (2 : ℝ) ^ (-((e * P.1.natDegree : ℕ) : ℤ)) :=
        (Finset.prod_univ_sum (t := fun _ : SS => Finset.range (z + 1))
          (f := fun (P : SS) (e : ℕ) => (2 : ℝ) ^ (-((e * P.1.natDegree : ℕ) : ℤ)))).symm
    _ ≤ ∏ P : SS, (1 - (2 : ℝ) ^ (-(P.1.natDegree : ℤ)))⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun P _ => by
          have hr1 : (2 : ℝ) ^ (-(P.1.natDegree : ℤ)) < 1 := by
            linarith [two_zpow_neg_le_half (Irreducible.natDegree_pos (prime_of_mem_irredSupp P.2).irreducible)]
          have hrew : ∀ e : ℕ, (2 : ℝ) ^ (-((e * P.1.natDegree : ℕ) : ℤ)) = ((2 : ℝ) ^ (-(P.1.natDegree : ℤ))) ^ e := fun e => by
            rw [← zpow_natCast ((2 : ℝ) ^ _), ← _root_.zpow_mul]; congr 1; push_cast; ring
          simp_rw [hrew]; exact geom_range_sum_le (by positivity) hr1 _)
    _ = phiRatioInv S' := by
        unfold phiRatioInv; dsimp only [SS]
        exact Finset.prod_coe_sort (irredSupp S') (fun P => (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹)

theorem sum_divisors_two_pow_neg_le {N : (ZMod 2)[X]} (hN : N ≠ 0) :
    (∑ G ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N.natDegree + 1))).filter
        (fun G => G.1 ≠ 0 ∧ G.1 ∣ N), (2 : ℝ) ^ (-(G.1.natDegree : ℤ))) ≤ phiRatioInv N := by
  set D := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N.natDegree + 1))).filter
    (fun G => G.1 ≠ 0 ∧ G.1 ∣ N)
  set AllPolys := (Finset.range (N.natDegree + 1)).biUnion (fun d => (Finset.univ : Finset (MonicDeg d)).image Subtype.val)
  set BadPolys := AllPolys.filter (fun A => irredSupp A ⊆ irredSupp N)
  have hsub : D.image Subtype.val ⊆ BadPolys := fun A hA => by
    obtain ⟨G, hG, rfl⟩ := Finset.mem_image.mp hA
    have hm := (Finset.mem_filter.mp hG).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨G.1.natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hm.2 hN)),
      Finset.mem_image.mpr ⟨⟨G.1, monic_of_ne_zero hm.1, rfl⟩, Finset.mem_univ _, rfl⟩⟩, fun P hP => ?_⟩
    have hPr := prime_of_mem_irredSupp hP
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hN).mp
      (dvd_trans ((dvd_iff_mult_pos hPr hm.1).mpr (mult_pos_of_mem_irredSupp hP)) hm.2)))
  calc (∑ G ∈ D, (2 : ℝ) ^ (-(G.1.natDegree : ℤ)))
      = ∑ A ∈ D.image Subtype.val, (2 : ℝ) ^ (-(A.natDegree : ℤ)) :=
        (Finset.sum_image (f := fun A : (ZMod 2)[X] => (2 : ℝ) ^ (-(A.natDegree : ℤ)))
          (g := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)).symm
    _ ≤ ∑ A ∈ BadPolys, (2 : ℝ) ^ (-(A.natDegree : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ phiRatioInv N := sum_badPolys_le_phiRatioInv N.natDegree

private theorem sum_copPolys_le_J (z : ℕ) (S' : (ZMod 2)[X]) :
    let Pset := (smoothPrimes z).filter (fun P => ¬ (P ∣ S'))
    let U := Pset.powerset.filter (fun E => (∑ P ∈ E, P.natDegree) ≤ z)
    let AllPolys := (Finset.range (z + 1)).biUnion (fun d => (Finset.univ : Finset (MonicDeg d)).image Subtype.val)
    let CopPolys := AllPolys.filter (fun B => IsCoprime B S')
    (∑ B ∈ CopPolys, (2 : ℝ) ^ (-(B.natDegree : ℤ))) ≤ ∑ E ∈ U, (selbergH1 E)⁻¹ := by
  intro Pset U AllPolys CopPolys
  have hmaps_U : ∀ B ∈ CopPolys, irredSupp B ∈ U := fun B hB => by
    obtain ⟨d, hd, hBm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hB).1
    obtain ⟨Bm, _, rfl⟩ := Finset.mem_image.mp hBm
    have hcop := (Finset.mem_filter.mp hB).2
    have hsubP : irredSupp Bm.1 ⊆ Pset := fun P hPm => by
      have hPr := prime_of_mem_irredSupp hPm
      have hPB := (dvd_iff_mult_pos hPr Bm.2.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hPm)
      have hPdeg := Polynomial.natDegree_le_of_dvd hPB Bm.2.1.ne_zero
      have hdle := Finset.mem_range.mp hd
      refine Finset.mem_filter.mpr ⟨mem_smoothPrimes.mpr ⟨hPr.irreducible, by rw [Bm.2.2] at hPdeg; omega⟩, fun hPS => ?_⟩
      exact hPr.not_isUnit (hcop.isUnit_of_dvd' hPB hPS)
    have hsum_d : (∑ P ∈ irredSupp Bm.1, P.natDegree) ≤ z := by
      have hprod_dvd : (∏ P ∈ irredSupp Bm.1, P) ∣ Bm.1 := by
        rw [prod_primes_dvd_iff _ (fun _ hPm => prime_of_mem_irredSupp hPm)]
        intro P hPm; exact (dvd_iff_mult_pos (prime_of_mem_irredSupp hPm) Bm.2.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hPm)
      have hmon : ∀ P ∈ irredSupp Bm.1, P.Monic := fun _ hPm => monic_of_ne_zero (prime_of_mem_irredSupp hPm).ne_zero
      rw [← Polynomial.natDegree_prod_of_monic _ _ hmon]
      have := Polynomial.natDegree_le_of_dvd hprod_dvd Bm.2.1.ne_zero; rw [Bm.2.2] at this
      have := Finset.mem_range.mp hd; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsubP, hsum_d⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_U]
  refine Finset.sum_le_sum (fun E hE => ?_)
  set Fib := CopPolys.filter (fun B => irredSupp B = E)
  let box : Finset (∀ P : E, ℕ) := Fintype.piFinset (fun _ : E => Finset.Icc 1 (z + 1))
  let φ : (ZMod 2)[X] → (∀ P : E, ℕ) := fun B P => mult B P.1
  have hmaps : ∀ B ∈ Fib, φ B ∈ box := fun B hB => by
    have hm := Finset.mem_filter.mp hB
    obtain ⟨d, hd, hBm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hm.1).1
    obtain ⟨Bm, _, rfl⟩ := Finset.mem_image.mp hBm
    refine Fintype.mem_piFinset.mpr (fun P => ?_)
    have hPmem : P.1 ∈ irredSupp Bm.1 := by rw [hm.2]; exact P.2
    refine Finset.mem_Icc.mpr ⟨mult_pos_of_mem_irredSupp hPmem, ?_⟩
    have hPr := prime_of_mem_irredSupp hPmem
    have hle := Polynomial.natDegree_le_of_dvd ((pow_dvd_iff_mult_le hPr Bm.2.1.ne_zero _).mpr le_rfl) Bm.2.1.ne_zero
    rw [Polynomial.natDegree_pow, Bm.2.2] at hle
    have hP1 := Irreducible.natDegree_pos hPr.irreducible; have := Finset.mem_range.mp hd; nlinarith
  have hBeq : ∀ B ∈ Fib, B = ∏ P ∈ E.attach, P.1 ^ φ B P := fun B hB => by
    have hm := Finset.mem_filter.mp hB
    obtain ⟨_, _, hBm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hm.1).1
    obtain ⟨Bm, _, rfl⟩ := Finset.mem_image.mp hBm
    conv_lhs => rw [eq_prod_irredSupp Bm.2.1.ne_zero, hm.2]
    rw [Finset.prod_attach E (fun P => P ^ mult Bm.1 P)]
  have hinj : ∀ B₁ ∈ Fib, ∀ B₂ ∈ Fib, φ B₁ = φ B₂ → B₁ = B₂ := fun B₁ h1 B₂ h2 heq => by
    rw [hBeq B₁ h1, hBeq B₂ h2]; exact Finset.prod_congr rfl (fun P _ => by rw [congrFun heq P])
  have hdeg : ∀ B ∈ Fib, (2 : ℝ) ^ (-(B.natDegree : ℤ)) =
      ∏ P : E, (2 : ℝ) ^ (-((φ B P * P.1.natDegree : ℕ) : ℤ)) := fun B hB => by
    have hmon : ∀ P ∈ E.attach, (P.1 ^ φ B P).Monic := fun P _ =>
      (monic_of_ne_zero (prime_of_mem_smoothPrimes (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1 P.2)).1).ne_zero).pow _
    have hd : B.natDegree = ∑ P : E, φ B P * P.1.natDegree := by
      conv_lhs => rw [hBeq B hB]
      rw [Polynomial.natDegree_prod_of_monic E.attach _ hmon]
      exact Finset.sum_congr rfl (fun P _ => Polynomial.natDegree_pow _ _)
    rw [hd]; simp_rw [_root_.zpow_neg, zpow_natCast]; rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  calc (∑ B ∈ Fib, (2 : ℝ) ^ (-(B.natDegree : ℤ)))
      = ∑ e ∈ Fib.image φ, ∏ P : E, (2 : ℝ) ^ (-((e P * P.1.natDegree : ℕ) : ℤ)) := by
        rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hdeg
    _ ≤ ∑ e ∈ box, ∏ P : E, (2 : ℝ) ^ (-((e P * P.1.natDegree : ℕ) : ℤ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
    _ = ∏ P : E, ∑ e ∈ Finset.Icc 1 (z + 1), (2 : ℝ) ^ (-((e * P.1.natDegree : ℕ) : ℤ)) :=
        (Finset.prod_univ_sum (t := fun _ : E => Finset.Icc 1 (z + 1))
          (f := fun (P : E) (e : ℕ) => (2 : ℝ) ^ (-((e * P.1.natDegree : ℕ) : ℤ)))).symm
    _ ≤ ∏ P : E, ((2 : ℝ) ^ P.1.natDegree - 1)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun P _ => by
          have hPr := prime_of_mem_smoothPrimes (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1 P.2)).1
          have h1 := Irreducible.natDegree_pos hPr.irreducible
          have hr1 : (2 : ℝ) ^ (-(P.1.natDegree : ℤ)) < 1 := by linarith [two_zpow_neg_le_half h1]
          have hshift : (∑ e ∈ Finset.Icc 1 (z + 1), (2 : ℝ) ^ (-((e * P.1.natDegree : ℕ) : ℤ))) =
              (2 : ℝ) ^ (-(P.1.natDegree : ℤ)) * ∑ k ∈ Finset.range (z + 1), ((2 : ℝ) ^ (-(P.1.natDegree : ℤ))) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun e _ => e - 1) (fun e he => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp he; omega))
              (fun e₁ h1 e₂ h2 heq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
              (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega), by omega⟩)
              (fun e he => by
                have hge := (Finset.mem_Icc.mp he).1
                rw [← zpow_natCast ((2 : ℝ) ^ _), ← _root_.zpow_mul, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                congr 1
                have heqZ : (e : ℤ) = 1 + ((e - 1 : ℕ) : ℤ) := by omega
                push_cast; rw [heqZ]; ring)
          rw [hshift]
          have hprod_le := mul_le_mul_of_nonneg_left (geom_range_sum_le (by positivity) hr1 (z + 1))
            (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.1.natDegree : ℤ)))
          refine hprod_le.trans_eq ?_; rw [_root_.zpow_neg, zpow_natCast]
          have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ P.1.natDegree := (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h1)
          field_simp [show (2 : ℝ) ^ P.1.natDegree ≠ 0 by positivity, show (2 : ℝ) ^ P.1.natDegree - 1 ≠ 0 by linarith])
    _ = (selbergH1 E)⁻¹ := by
        unfold selbergH1; rw [Finset.prod_inv_distrib]; congr 1
        exact Finset.prod_coe_sort E (fun P => (2 : ℝ) ^ P.natDegree - 1)

/-- **AP 1-variable Selberg sieve for irreducibles**: for any monic `S'`, `2 * z ≤ dG`,
at most `2^{dG} * phiRatioInv S' / (z + 1)` values `G ∈ MonicDeg dG` have `c + S' * G` irreducible of degree `> z`. -/
theorem selberg1_ap_irred_le {dG z : ℕ} {c S' : (ZMod 2)[X]} (hSm : S'.Monic) (hzN : 2 * z ≤ dG) :
    (((Finset.univ : Finset (MonicDeg dG)).filter
        (fun G => Irreducible (c + S' * G.1) ∧ z < (c + S' * G.1).natDegree)).card : ℝ) ≤
      (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) := by
  set Pset := (smoothPrimes z).filter (fun P => ¬ (P ∣ S'))
  set U := Pset.powerset.filter (fun E => (∑ P ∈ E, P.natDegree) ≤ z)
  set J : ℝ := ∑ E ∈ U, (selbergH1 E)⁻¹
  have hsub : ((Finset.univ : Finset (MonicDeg dG)).filter
        (fun G => Irreducible (c + S' * G.1) ∧ z < (c + S' * G.1).natDegree)) ⊆
      ((Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∀ P ∈ Pset, ¬ (P ∣ (c + S' * G.1)))) := fun G hG => by
    obtain ⟨hIrr, hd⟩ := (Finset.mem_filter.mp hG).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hPm hdvd => ?_⟩
    have hsm := (Finset.mem_filter.mp hPm).1
    have heq := prime_dvd_prime_eq (prime_of_mem_smoothPrimes hsm) (irreducible_iff_prime_zmod2.mp hIrr) hdvd
    have hPdeg := (mem_smoothPrimes.mp hsm).2; rw [heq] at hPdeg; omega
  have hsieve := selberg1_ap_sieve (c := c) (S' := S') hzN Pset (fun P hPm =>
    ⟨prime_of_mem_smoothPrimes (Finset.mem_filter.mp hPm).1, (Finset.mem_filter.mp hPm).2⟩)
  set AllPolys := (Finset.range (z + 1)).biUnion (fun d => (Finset.univ : Finset (MonicDeg d)).image Subtype.val)
  set CopPolys := AllPolys.filter (fun B => IsCoprime B S')
  set BadPolys := AllPolys.filter (fun A => irredSupp A ⊆ irredSupp S')
  have hAll_sum : (∑ F ∈ AllPolys, (2 : ℝ) ^ (-(F.natDegree : ℤ))) = ((z + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ d ∈ Finset.range (z + 1),
          (∑ F ∈ (Finset.univ : Finset (MonicDeg d)).image Subtype.val, (2 : ℝ) ^ (-(F.natDegree : ℤ))) = 1 := fun d _ => by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h),
          Finset.sum_congr rfl (fun F _ => by rw [F.2.2]), Finset.sum_const, Finset.card_univ,
          card_monic_deg_zmod2, nsmul_eq_mul, _root_.zpow_neg, zpow_natCast]; push_cast; field_simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro F h1 h2
      obtain ⟨F₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨F₂, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (F₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2').symm.trans F₂.2.2))
  have hAll_sub : AllPolys ⊆ (BadPolys ×ˢ CopPolys).image (fun p => p.1 * p.2) := fun F hF => by
    obtain ⟨d, hd, hFm⟩ := Finset.mem_biUnion.mp hF; obtain ⟨Fm, _, rfl⟩ := Finset.mem_image.mp hFm
    set A := ∏ P ∈ (irredSupp Fm.1).filter (fun P => P ∣ S'), P ^ mult Fm.1 P
    set B := ∏ P ∈ (irredSupp Fm.1).filter (fun P => ¬ (P ∣ S')), P ^ mult Fm.1 P
    have hAB : A * B = Fm.1 := by rw [Finset.prod_filter_mul_prod_filter_not, ← eq_prod_irredSupp Fm.2.1.ne_zero]
    have hAm : A.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hPm =>
      (monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).ne_zero).pow _)
    have hBm : B.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hPm =>
      (monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).ne_zero).pow _)
    have hAd : A.natDegree ≤ z := by
      have := Polynomial.natDegree_le_of_dvd ⟨B, hAB.symm⟩ Fm.2.1.ne_zero; rw [Fm.2.2] at this; have := Finset.mem_range.mp hd; omega
    have hBd : B.natDegree ≤ z := by
      have := Polynomial.natDegree_le_of_dvd ⟨A, by rw [mul_comm, hAB]⟩ Fm.2.1.ne_zero; rw [Fm.2.2] at this; have := Finset.mem_range.mp hd; omega
    have hAsupp : irredSupp A ⊆ irredSupp S' := fun P hPm => by
      have hPr := prime_of_mem_irredSupp hPm
      obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod hPr ((dvd_iff_mult_pos hPr hAm.ne_zero).mpr (mult_pos_of_mem_irredSupp hPm))
      have hQpr := prime_of_mem_irredSupp (Finset.mem_filter.mp hQm).1
      rw [prime_dvd_prime_eq hPr hQpr (hPr.dvd_of_dvd_pow hPQ)]
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hQpr hSm.ne_zero).mp (Finset.mem_filter.mp hQm).2))
    have hBcop : IsCoprime B S' := IsCoprime.prod_left (fun P hPm =>
      ((prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible.coprime_iff_not_dvd.mpr
        (Finset.mem_filter.mp hPm).2).pow_left)
    exact Finset.mem_image.mpr ⟨(A, B), Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A.natDegree, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨⟨A, hAm, rfl⟩, Finset.mem_univ _, rfl⟩⟩, hAsupp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B.natDegree, Finset.mem_range.mpr (by omega),
        Finset.mem_image.mpr ⟨⟨B, hBm, rfl⟩, Finset.mem_univ _, rfl⟩⟩, hBcop⟩⟩, hAB⟩
  have hJ_lb : ((z + 1 : ℕ) : ℝ) ≤ phiRatioInv S' * J := by
    calc ((z + 1 : ℕ) : ℝ) = ∑ F ∈ AllPolys, (2 : ℝ) ^ (-(F.natDegree : ℤ)) := hAll_sum.symm
      _ ≤ ∑ F ∈ (BadPolys ×ˢ CopPolys).image (fun p => p.1 * p.2), (2 : ℝ) ^ (-(F.natDegree : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hAll_sub (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ BadPolys ×ˢ CopPolys, (2 : ℝ) ^ (-((p.1 * p.2).natDegree : ℤ)) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = (∑ A ∈ BadPolys, (2 : ℝ) ^ (-(A.natDegree : ℤ))) * (∑ B ∈ CopPolys, (2 : ℝ) ^ (-(B.natDegree : ℤ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun A hA => ?_); rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun B hB => ?_)
          obtain ⟨_, _, hAm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hA).1; obtain ⟨Am, _, rfl⟩ := Finset.mem_image.mp hAm
          obtain ⟨_, _, hBm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hB).1; obtain ⟨Bm, _, rfl⟩ := Finset.mem_image.mp hBm
          rw [Polynomial.natDegree_mul Am.2.1.ne_zero Bm.2.1.ne_zero, Nat.cast_add, neg_add, zpow_add₀ (by norm_num)]
      _ ≤ phiRatioInv S' * J := mul_le_mul (sum_badPolys_le_phiRatioInv z) (sum_copPolys_le_J z S')
          (Finset.sum_nonneg (fun _ _ => by positivity)) (phiRatioInv_pos S').le
  have hJpos : 0 < J := by
    have hphi := phiRatioInv_pos S'
    have hzpos : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hJinv : J⁻¹ ≤ phiRatioInv S' / ((z + 1 : ℕ) : ℝ) := by
    rw [inv_le_iff_one_le_mul₀ hJpos, div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
  calc (((Finset.univ : Finset (MonicDeg dG)).filter
          (fun G => Irreducible (c + S' * G.1) ∧ z < (c + S' * G.1).natDegree)).card : ℝ)
      ≤ (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∀ P ∈ Pset, ¬ (P ∣ (c + S' * G.1)))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (2 : ℝ) ^ dG * J⁻¹ := hsieve
    _ ≤ (2 : ℝ) ^ dG * (phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hJinv (by positivity)
    _ = _ := by ring

private theorem selberg_rankin_tail_le_half {S' : (ZMod 2)[X]} {kS zB : ℕ}
    (hkS2 : 2 ≤ kS) (hzB : 4 * kS ≤ zB) :
    let T := (irredSupp S').filter (fun P => P.natDegree ≤ kS)
    let PT : ℝ := ∏ P ∈ T, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹
    (∑ E ∈ T.powerset.filter (fun E => ¬ (∑ P ∈ E, P.natDegree) ≤ zB), (selbergH1 E)⁻¹) ≤ (1 / 2) * PT := by
  intro T PT
  have hPT_pos : 0 < PT := Finset.prod_pos (fun P hPm =>
    inv_pos.mpr (one_sub_two_zpow_neg_pos (Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible)))
  set σ : ℝ := 1 / (2 * (kS : ℝ))
  have hpt : ∀ E ∈ T.powerset.filter (fun E => ¬ (∑ P ∈ E, P.natDegree) ≤ zB),
      (selbergH1 E)⁻¹ ≤ Real.exp (-(σ * (zB : ℝ))) * (Real.exp (σ * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) * (selbergH1 E)⁻¹) := fun E hE => by
    have hgt : zB < ∑ P ∈ E, P.natDegree := Nat.lt_of_not_le (Finset.mem_filter.mp hE).2
    have hHnn : 0 ≤ (selbergH1 E)⁻¹ := inv_nonneg.mpr (Finset.prod_nonneg (fun P hPm => by
      have h1 := Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1 hPm)).1).irreducible
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h1)
      linarith))
    have h1 : (1 : ℝ) ≤ Real.exp (-(σ * (zB : ℝ))) * Real.exp (σ * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by
        have hleR : (zB : ℝ) ≤ ((∑ P ∈ E, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt hgt
        have hσ : 0 < σ := by positivity
        nlinarith)
    nlinarith
  have hprod_id : (∑ E ∈ T.powerset, Real.exp (σ * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) * (selbergH1 E)⁻¹) =
      ∏ P ∈ T, (1 + Real.exp (σ * (P.natDegree : ℝ)) * ((2 : ℝ) ^ P.natDegree - 1)⁻¹) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun E _ => ?_)
    unfold selbergH1; rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, Nat.cast_sum, Finset.prod_inv_distrib]
  have hratio : (∏ P ∈ T, (1 + Real.exp (σ * (P.natDegree : ℝ)) * ((2 : ℝ) ^ P.natDegree - 1)⁻¹)) ≤ Real.exp 1 * PT := by
    have hfac : ∀ P ∈ T, 1 + Real.exp (σ * (P.natDegree : ℝ)) * ((2 : ℝ) ^ P.natDegree - 1)⁻¹ ≤
        Real.exp ((P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ))) * (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ := fun P hPm => by
      have hPd := (Finset.mem_filter.mp hPm).2
      have h1 := Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h1)
      have hx : σ * (P.natDegree : ℝ) ≤ 1 / 2 := by
        dsimp only [σ]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast (show P.natDegree * 2 ≤ 1 * (2 * kS) by omega)
      have hexp_le : Real.exp (σ * (P.natDegree : ℝ)) ≤ 1 + 2 * (σ * (P.natDegree : ℝ)) := by
        have h1s : 1 - σ * (P.natDegree : ℝ) ≤ Real.exp (-(σ * (P.natDegree : ℝ))) := by linarith [Real.add_one_le_exp (-(σ * (P.natDegree : ℝ)))]
        have hpos : 0 < 1 - σ * (P.natDegree : ℝ) := by linarith
        have hinv : Real.exp (σ * (P.natDegree : ℝ)) ≤ (1 - σ * (P.natDegree : ℝ))⁻¹ := by
          rw [← inv_inv (Real.exp _), ← Real.exp_neg]; exact inv_anti₀ hpos h1s
        have h12 : (1 - σ * (P.natDegree : ℝ))⁻¹ ≤ 1 + 2 * (σ * (P.natDegree : ℝ)) := by
          rw [inv_le_iff_one_le_mul₀' hpos]; nlinarith [show (0 : ℝ) ≤ σ * (P.natDegree : ℝ) by positivity]
        exact hinv.trans h12
      have h2σ : 2 * (σ * (P.natDegree : ℝ)) = (P.natDegree : ℝ) / (kS : ℝ) := by
        dsimp only [σ]; field_simp [show (kS : ℝ) ≠ 0 by positivity]
      have halg : 1 + (1 + (P.natDegree : ℝ) / (kS : ℝ)) * ((2 : ℝ) ^ P.natDegree - 1)⁻¹ =
          (1 + (P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ))) * (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ := by
        rw [_root_.zpow_neg, zpow_natCast]
        field_simp [show (2 : ℝ) ^ P.natDegree ≠ 0 by positivity, show (2 : ℝ) ^ P.natDegree - 1 ≠ 0 by linarith, show (kS : ℝ) ≠ 0 by positivity]
        ring
      have hstep1 : 1 + Real.exp (σ * (P.natDegree : ℝ)) * ((2 : ℝ) ^ P.natDegree - 1)⁻¹ ≤
          (1 + (P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ))) * (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ := by
        rw [← halg, ← h2σ]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr (by linarith)))
      exact hstep1.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ)))])
        (inv_nonneg.mpr (one_sub_two_zpow_neg_pos h1).le))
    have hsumT : (∑ P ∈ T, (P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤ 1 := by
      have hsubT : T ⊆ (Finset.Icc 1 kS).biUnion monicIrredFinset := fun P hPm => by
        have hm := Finset.mem_filter.mp hPm; have hPr := prime_of_mem_irredSupp hm.1
        exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨Irreducible.natDegree_pos hPr.irreducible, hm.2⟩,
          mem_monicIrredFinset.mpr ⟨hPr.irreducible, rfl⟩⟩
      calc (∑ P ∈ T, (P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ)))
          ≤ ∑ P ∈ (Finset.Icc 1 kS).biUnion monicIrredFinset, (P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubT (fun _ _ _ => by positivity)
        _ = ∑ j ∈ Finset.Icc 1 kS, ∑ P ∈ monicIrredFinset j, (P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
            rw [Finset.sum_biUnion]; intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
            exact hne ((mem_monicIrredFinset.mp h1).2.symm.trans (mem_monicIrredFinset.mp h2).2)
        _ ≤ ∑ _j ∈ Finset.Icc 1 kS, (1 : ℝ) / (kS : ℝ) := Finset.sum_le_sum (fun j hj => by
            have hj1 := (Finset.mem_Icc.mp hj).1
            have hterm : (∑ P ∈ monicIrredFinset j, (P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ))) =
                (I2 j : ℝ) * (j : ℝ) / (2 : ℝ) ^ j * (1 / (kS : ℝ)) := by
              rw [Finset.sum_congr rfl (fun P hPm => by rw [(mem_monicIrredFinset.mp hPm).2]),
                Finset.sum_const, nsmul_eq_mul]
              change (I2 j : ℝ) * ((j : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(j : ℤ))) = _
              rw [_root_.zpow_neg, zpow_natCast]; ring
            rw [hterm]
            have hI2 : (I2 j : ℝ) * (j : ℝ) / (2 : ℝ) ^ j ≤ 1 := by
              rw [div_le_one (by positivity)]; have h1 := I2_upper_bound hj1; rw [Real.rpow_natCast] at h1; linarith
            have := mul_le_mul_of_nonneg_right hI2 (by positivity : (0 : ℝ) ≤ 1 / (kS : ℝ)); linarith)
        _ = 1 := by rw [Finset.sum_const, Nat.card_Icc, show kS + 1 - 1 = kS by omega, nsmul_eq_mul]; field_simp [show (kS : ℝ) ≠ 0 by positivity]
    calc (∏ P ∈ T, (1 + Real.exp (σ * (P.natDegree : ℝ)) * ((2 : ℝ) ^ P.natDegree - 1)⁻¹))
        ≤ ∏ P ∈ T, (Real.exp ((P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ))) * (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹) :=
          Finset.prod_le_prod₀ (fun P hPm => by
            have h1 := Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible
            have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h1)
            have : 0 ≤ ((2 : ℝ) ^ P.natDegree - 1)⁻¹ := inv_nonneg.mpr (by linarith)
            positivity) hfac
      _ = Real.exp (∑ P ∈ T, (P.natDegree : ℝ) / (kS : ℝ) * (2 : ℝ) ^ (-(P.natDegree : ℤ))) * PT := by rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ Real.exp 1 * PT := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsumT) hPT_pos.le
  have hexp_half : Real.exp (-(σ * (zB : ℝ))) * Real.exp 1 ≤ 1 / 2 := by
    rw [← Real.exp_add]
    have hge2 : (2 : ℝ) ≤ σ * (zB : ℝ) := by
      dsimp only [σ]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      exact_mod_cast (show 2 * (2 * kS) ≤ zB by omega)
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.exp (-(σ * (zB : ℝ)) + 1) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2e
  calc (∑ E ∈ T.powerset.filter (fun E => ¬ (∑ P ∈ E, P.natDegree) ≤ zB), (selbergH1 E)⁻¹)
      ≤ Real.exp (-(σ * (zB : ℝ))) * ∑ E ∈ T.powerset.filter (fun E => ¬ (∑ P ∈ E, P.natDegree) ≤ zB),
          Real.exp (σ * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) * (selbergH1 E)⁻¹ := by rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ ≤ Real.exp (-(σ * (zB : ℝ))) * ∑ E ∈ T.powerset, Real.exp (σ * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) * (selbergH1 E)⁻¹ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun E hE _ => mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (Finset.prod_nonneg (fun P hPm => by
            have h1 := Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp (Finset.mem_powerset.mp hE hPm)).1).irreducible
            have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h1)
            linarith))))) (Real.exp_pos _).le
    _ = Real.exp (-(σ * (zB : ℝ))) * ∏ P ∈ T, (1 + Real.exp (σ * (P.natDegree : ℝ)) * ((2 : ℝ) ^ P.natDegree - 1)⁻¹) := by rw [hprod_id]
    _ ≤ Real.exp (-(σ * (zB : ℝ))) * (Real.exp 1 * PT) := mul_le_mul_of_nonneg_left hratio (Real.exp_pos _).le
    _ = (Real.exp (-(σ * (zB : ℝ))) * Real.exp 1) * PT := by ring
    _ ≤ (1 / 2) * PT := mul_le_mul_of_nonneg_right hexp_half hPT_pos.le

private theorem phiRatioInv_le_three_mul_lo {S' : (ZMod 2)[X]} (hSm : S'.Monic) :
    let kS := Nat.log 2 (S'.natDegree + 2) + 1
    let T := (irredSupp S').filter (fun P => P.natDegree ≤ kS)
    phiRatioInv S' ≤ 3 * ∏ P ∈ T, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ := by
  intro kS T
  have hPT_pos : 0 < ∏ P ∈ T, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ := Finset.prod_pos (fun P hPm =>
    inv_pos.mpr (one_sub_two_zpow_neg_pos (Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible)))
  unfold phiRatioInv
  rw [← Finset.prod_filter_mul_prod_filter_not (irredSupp S') (fun P => P.natDegree ≤ kS)]
  set Thi := (irredSupp S').filter (fun P => ¬ P.natDegree ≤ kS)
  have hThi_prod : (∏ P ∈ Thi, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹) ≤ 3 := by
    have hcard_lt : Thi.card ≤ 2 ^ kS := by
      have hprod_dvd : (∏ P ∈ Thi, P) ∣ S' := by
        rw [prod_primes_dvd_iff Thi (fun _ hPm => prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1)]
        intro P hPm; exact (dvd_iff_mult_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1) hSm.ne_zero).mpr
          (mult_pos_of_mem_irredSupp (Finset.mem_filter.mp hPm).1)
      have hmon : ∀ P ∈ Thi, P.Monic := fun _ hPm => monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).ne_zero
      have hsum_d : (∑ P ∈ Thi, P.natDegree) ≤ S'.natDegree := by
        rw [← Polynomial.natDegree_prod_of_monic Thi _ hmon]; exact Polynomial.natDegree_le_of_dvd hprod_dvd hSm.ne_zero
      have hcm : Thi.card * (kS + 1) ≤ S'.natDegree := by
        calc Thi.card * (kS + 1) = ∑ _P ∈ Thi, (kS + 1) := by simp
          _ ≤ ∑ P ∈ Thi, P.natDegree := Finset.sum_le_sum (fun P hPm => by have := (Finset.mem_filter.mp hPm).2; omega)
          _ ≤ S'.natDegree := hsum_d
      have hlt : S'.natDegree + 2 < 2 ^ kS := Nat.lt_pow_succ_log_self (by norm_num) (S'.natDegree + 2)
      by_contra hgt; push Not at hgt
      have : (kS + 1) * 2 ^ kS < Thi.card * (kS + 1) := by rw [mul_comm (kS + 1)]; exact Nat.mul_lt_mul_of_pos_right hgt (by omega)
      have : 1 * 2 ^ kS ≤ (kS + 1) * 2 ^ kS := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsum_hi : (∑ P ∈ Thi, (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤ 1 / 2 := by
      calc (∑ P ∈ Thi, (2 : ℝ) ^ (-(P.natDegree : ℤ)))
          ≤ ∑ _P ∈ Thi, (2 : ℝ) ^ (-((kS + 1 : ℕ) : ℤ)) :=
            Finset.sum_le_sum (fun P hPm => zpow_le_zpow_right₀ (by norm_num) (by have := (Finset.mem_filter.mp hPm).2; omega))
        _ = (Thi.card : ℝ) * (2 : ℝ) ^ (-((kS + 1 : ℕ) : ℤ)) := by simp
        _ ≤ (2 : ℝ) ^ kS * (2 : ℝ) ^ (-((kS + 1 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lt) (by positivity)
        _ = 1 / 2 := by
            rw [_root_.zpow_neg, zpow_natCast, show (2 : ℝ) ^ (kS + 1) = (2 : ℝ) ^ kS * 2 from pow_succ _ _]
            have h2k : (2 : ℝ) ^ kS ≠ 0 := by positivity
            field_simp [h2k]
    have hpt_hi : ∀ P ∈ Thi, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ ≤ Real.exp (2 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) := fun P hPm =>
      inv_one_sub_le_exp_two (by positivity)
        (two_zpow_neg_le_half (Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible))
    calc (∏ P ∈ Thi, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹)
        ≤ ∏ P ∈ Thi, Real.exp (2 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
          Finset.prod_le_prod₀ (fun P hPm =>
            inv_nonneg.mpr (one_sub_two_zpow_neg_pos (Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible)).le) hpt_hi
      _ = Real.exp (2 * ∑ P ∈ Thi, (2 : ℝ) ^ (-(P.natDegree : ℤ))) := by rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
  rw [mul_comm 3]; exact mul_le_mul_of_nonneg_left hThi_prod hPT_pos.le

/-- **Zero-log-loss coprime polynomial count**: for `k_S := Nat.log 2 (deg S' + 2) + 1` and
`8 * k_S ≤ b`, `#{B ∈ MonicDeg b : IsCoprime B S'} ≤ 6 * 2^b / phiRatioInv S'`. -/
theorem card_monicDeg_coprime_le {b : ℕ} {S' : (ZMod 2)[X]} (hSm : S'.Monic)
    (hb : 8 * (Nat.log 2 (S'.natDegree + 2) + 1) ≤ b) :
    (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ) ≤
      6 * (2 : ℝ) ^ b / phiRatioInv S' := by
  set kS := Nat.log 2 (S'.natDegree + 2) + 1
  have hkS2 : 2 ≤ kS := by
    have : 1 ≤ Nat.log 2 (S'.natDegree + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  set T := (irredSupp S').filter (fun P => P.natDegree ≤ kS)
  set zB := b / 2
  have hsub : ((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')) ⊆
      ((Finset.univ : Finset (MonicDeg b)).filter (fun B => ∀ P ∈ T, ¬ (P ∣ (0 + 1 * B.1)))) := fun B hB => by
    have hcop := (Finset.mem_filter.mp hB).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun P hPm hd => ?_⟩
    rw [zero_add, one_mul] at hd
    have hP0 := (Finset.mem_filter.mp hPm).1; have hPr := prime_of_mem_irredSupp hP0
    exact hPr.not_isUnit (hcop.isUnit_of_dvd' hd ((dvd_iff_mult_pos hPr hSm.ne_zero).mpr (mult_pos_of_mem_irredSupp hP0)))
  have hsieve := selberg1_ap_sieve (dG := b) (z := zB) (c := 0) (S' := 1) (by omega) T
    (fun P hPm => ⟨prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1,
      fun hd1 => (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).not_isUnit (isUnit_of_dvd_one hd1)⟩)
  set UT := T.powerset.filter (fun E => (∑ P ∈ E, P.natDegree) ≤ zB)
  set JT : ℝ := ∑ E ∈ UT, (selbergH1 E)⁻¹
  set PT : ℝ := ∏ P ∈ T, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹
  have hPT_pos : 0 < PT := Finset.prod_pos (fun P hPm =>
    inv_pos.mpr (one_sub_two_zpow_neg_pos (Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible)))
  have hPT_eq : PT = ∑ E ∈ T.powerset, (selbergH1 E)⁻¹ := by
    have hterm : ∀ P ∈ T, (1 - (2 : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹ = 1 + ((2 : ℝ) ^ P.natDegree - 1)⁻¹ := fun P hPm => by
      have h1 := Irreducible.natDegree_pos (prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).irreducible
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := (pow_one (2 : ℝ)).symm.trans_le (pow_le_pow_right₀ (by norm_num) h1)
      rw [_root_.zpow_neg, zpow_natCast]; field_simp [show (2 : ℝ) ^ P.natDegree ≠ 0 by positivity, show (2 : ℝ) ^ P.natDegree - 1 ≠ 0 by linarith]; ring
    unfold PT; rw [Finset.prod_congr rfl hterm, Finset.prod_one_add]
    exact Finset.sum_congr rfl (fun E _ => by unfold selbergH1; rw [Finset.prod_inv_distrib])
  have hTail := selberg_rankin_tail_le_half (S' := S') hkS2 (by omega : 4 * kS ≤ zB)
  have hJT_ge : (1 / 2) * PT ≤ JT := by
    have hsum_all := Finset.sum_filter_add_sum_filter_not T.powerset (fun E => (∑ P ∈ E, P.natDegree) ≤ zB) (fun E => (selbergH1 E)⁻¹)
    rw [← hPT_eq] at hsum_all; change JT + _ = PT at hsum_all; linarith
  have hPhi_le := phiRatioInv_le_three_mul_lo hSm
  have hJT_pos : 0 < JT := by linarith
  have hJT_inv : JT⁻¹ ≤ 6 / phiRatioInv S' := by
    rw [inv_le_iff_one_le_mul₀ hJT_pos, div_mul_eq_mul_div, one_le_div (phiRatioInv_pos S')]; linarith
  calc (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ)
      ≤ (((Finset.univ : Finset (MonicDeg b)).filter (fun B => ∀ P ∈ T, ¬ (P ∣ (0 + 1 * B.1)))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (2 : ℝ) ^ b * JT⁻¹ := hsieve
    _ ≤ (2 : ℝ) ^ b * (6 / phiRatioInv S') := mul_le_mul_of_nonneg_left hJT_inv (by positivity)
    _ = 6 * (2 : ℝ) ^ b / phiRatioInv S' := by ring

end Char2Chowla.Part25c2B
