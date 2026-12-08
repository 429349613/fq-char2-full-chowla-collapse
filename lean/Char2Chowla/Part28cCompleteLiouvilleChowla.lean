/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part28b3GlobalDilatedMobius

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 28c: Complete Unconditional General `L ≥ 1` Liouville `λ` Chowla Over `(ZMod 2)[X]`

Author: nap

Closes the **Complete Unconditional General `L ≥ 1` Arbitrary-Shift Liouville `λ` Chowla Conjecture**
over `(ZMod 2)[X]` with explicit exponent `1` (`O_{L,h}(1 / n)`):
1. `liouvilleFullSpaceFibreL1` and `liouvilleFullSpaceCorr` on `MonicDeg n`.
2. Elementary convergent CRT series lemma `sum_pow_mul_half_pow_le`:
   `∑_{k < N} (k + 1)^m * (1/2)^k ≤ A(m)` uniformly in `N`.
3. Three-region global square-divisor decomposition (`k ≤ n/6`, `n/6 < k ≤ n/2`, and `k > n/2`)
   combining `Part28a1.card_compatTupleFinset_le` with `Part28b3.thm_global_dilated_ap_chowla`.
4. Headline theorems:
   - `thm_complete_char2_liouville_chowla_full`:
     `∃ C > 0, ∀ n ≥ 1, liouvilleFullSpaceFibreL1 h n ≤ C / n`.
   - `thm_complete_char2_liouville_chowla_corr`:
     `∃ C > 0, ∀ n ≥ 1, |liouvilleFullSpaceCorr h n| ≤ C / n`.

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part28c

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24b2C
open Char2Chowla.Part25c1
open Char2Chowla.Part25c2B
open Char2Chowla.Part28a1
open Char2Chowla.Part28b3
open scoped Classical

/-! ## §1. Full-Space Liouville Fibre `L¹` & Ordinary Correlation -/

/-- Full-space Liouville fibre `L¹` average over `MonicDeg n` sliced by `F₁ = split1 F`. -/
noncomputable def liouvilleFullSpaceFibreL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
          ((∏ i : Fin L, lambdaZMod2 (F.1 + h i) : ℤ) : ℝ))|

/-- Full-space ordinary Liouville correlation average over `MonicDeg n`. -/
noncomputable def liouvilleFullSpaceCorr {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ F : MonicDeg n, ((∏ i : Fin L, lambdaZMod2 (F.1 + h i) : ℤ) : ℝ)

theorem liouvilleFullSpaceFibreL1_nonneg {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) :
    0 ≤ liouvilleFullSpaceFibreL1 h n :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

private theorem abs_prod_lambda_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F : (ZMod 2)[X]) :
    |((∏ i : Fin L, lambdaZMod2 (F + h i) : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]; exact_mod_cast (by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => abs_lambdaZMod2_le_one (F + h i))).trans_eq
      Finset.prod_const_one : |∏ i : Fin L, lambdaZMod2 (F + h i)| ≤ 1)

private theorem sum_monicDeg_eq_sum_fibres {n : ℕ} (g : MonicDeg n → ℝ) :
    (∑ F : MonicDeg n, g F) =
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
        ∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1), g F := by
  rw [← Finset.sum_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr (fun F h1 h2 =>
    hxy (Subtype.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))))]
  refine Finset.sum_congr (by
    ext F; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    have hlt : (Char2Chowla.Part5.split1 F.1).degree < ((n / 2 + 1 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
      rw [Char2Chowla.Part17d.coeff_split1_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
    exact ⟨⟨Char2Chowla.Part5.split1 F.1, Polynomial.mem_degreeLT.mpr hlt⟩, rfl⟩) (fun _ _ => rfl)

/-- Ordinary Liouville correlation is dominated by the full-space fibre `L¹` average. -/
theorem abs_liouvilleFullSpaceCorr_le_fullSpaceFibreL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) :
    |liouvilleFullSpaceCorr h n| ≤ liouvilleFullSpaceFibreL1 h n := by
  unfold liouvilleFullSpaceCorr liouvilleFullSpaceFibreL1
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sum_monicDeg_eq_sum_fibres]; exact Finset.abs_sum_le_sum_abs _ _

theorem liouvilleFullSpaceFibreL1_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) :
    liouvilleFullSpaceFibreL1 h n ≤ 1 := by
  unfold liouvilleFullSpaceFibreL1
  calc _ ≤ (1 / (2 : ℝ) ^ n) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
          ∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F _ => abs_prod_lambda_le_one h F.1)))) (by positivity)
    _ = (1 / (2 : ℝ) ^ n) * ∑ _F : MonicDeg n, (1 : ℝ) := by rw [← sum_monicDeg_eq_sum_fibres]
    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, card_monic_deg_zmod2, nsmul_eq_mul, mul_one]; push_cast; field_simp

/-! ## §2. Convergent CRT Series & Elementary Exponential Tail Lemmas -/

private theorem succ_pow_sub_le (m k : ℕ) :
    ((k + 1 : ℕ) : ℝ) ^ (m + 1) - (k : ℝ) ^ (m + 1) ≤ ((m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ m := by
  have h1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
  have hgeom : ((k + 1 : ℕ) : ℝ) ^ (m + 1) - (k : ℝ) ^ (m + 1) =
      ∑ j ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ j * (k : ℝ) ^ (m - j) := by
    have := geom_sum₂_mul ((k + 1 : ℕ) : ℝ) (k : ℝ) (m + 1)
    rw [h1, mul_one] at this
    exact this.symm.trans (Finset.sum_congr rfl (fun j _ => by simp))
  rw [hgeom]
  calc ∑ j ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ j * (k : ℝ) ^ (m - j)
      ≤ ∑ j ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ j * ((k + 1 : ℕ) : ℝ) ^ (m - j) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) _) (by positivity))
    _ = ∑ _j ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℝ) ^ m :=
        Finset.sum_congr rfl (fun j hj => by
          rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))])
    _ = ((m + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ m := by simp

/-- Elementary convergent polynomial-geometric series bound:
for every `m : ℕ`, there exists `A > 0` such that `∀ N, ∑_{k < N} (k + 1)^m * (1/2)^k ≤ A`. -/
theorem sum_pow_mul_half_pow_le (m : ℕ) :
    ∃ A > 0, ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ k ≤ A := by
  induction m with
  | zero =>
    refine ⟨2, by norm_num, fun N => ?_⟩
    simp only [pow_zero, one_mul]
    rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
    linarith
  | succ m ih =>
    obtain ⟨A, hApos, hA⟩ := ih
    refine ⟨2 + 2 * ((m + 1 : ℕ) : ℝ) * A, by positivity, fun N => ?_⟩
    cases N with
    | zero => simp; positivity
    | succ N =>
      set S := ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ k
      have hshift : (1 / 2 : ℝ) * S =
          ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (k + 1) +
            ((N + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
        dsimp only [S]; rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl (fun k _ => by rw [pow_succ]; ring)
        · rw [pow_succ]; ring
      have hhead : S = 1 + ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
        dsimp only [S]; rw [Finset.sum_range_succ', add_comm]; simp [Nat.add_assoc]
      have hdiff : (1 / 2 : ℝ) * S ≤
          1 + ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by
        have hsub : S - (1 / 2 : ℝ) * S =
            1 + (∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ (k + 1)) -
              ((N + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
          rw [hshift, hhead]
          have hmerge : (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (k + 1)) -
              (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (k + 1)) =
              ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ (k + 1) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun k _ => by ring)
          linarith
        have htail_nn : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (m + 1) * (1 / 2 : ℝ) ^ (N + 1) := by positivity
        linarith
      have hstep_le : ∑ k ∈ Finset.range N, (((k + 2 : ℕ) : ℝ) ^ (m + 1) - ((k + 1 : ℕ) : ℝ) ^ (m + 1)) * (1 / 2 : ℝ) ^ (k + 1) ≤
          ((m + 1 : ℕ) : ℝ) * A := by
        calc _ ≤ ∑ k ∈ Finset.range N, (((m + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ) ^ m) * (1 / 2 : ℝ) ^ (k + 1) :=
              Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (succ_pow_sub_le m (k + 1)) (by positivity))
          _ = ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ (k + 1) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => by ring)
          _ ≤ ((m + 1 : ℕ) : ℝ) * ∑ k ∈ Finset.range (N + 1), ((k + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ k := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.sum_range_succ']
              have h1_nn : (0 : ℝ) ≤ ((0 + 1 : ℕ) : ℝ) ^ m * (1 / 2 : ℝ) ^ 0 := by positivity
              linarith
          _ ≤ ((m + 1 : ℕ) : ℝ) * A := mul_le_mul_of_nonneg_left (hA (N + 1)) (by positivity)
      linarith

/-- Convergent CRT series bound with shift budget `B`:
`∃ A > 0, ∀ N, ∑_{k < N} (k + B + 1)^L * (k + 1) * (1/2)^k ≤ A`. -/
theorem sum_crt_weight_le (L B : ℕ) :
    ∃ A > 0, ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + B + 1 : ℕ) : ℝ) ^ L * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ A := by
  obtain ⟨A₀, hA₀pos, hA₀⟩ := sum_pow_mul_half_pow_le (L + 1)
  refine ⟨((B + 1 : ℕ) : ℝ) ^ L * A₀, by positivity, fun N => ?_⟩
  calc _ ≤ ∑ k ∈ Finset.range N, ((B + 1 : ℕ) : ℝ) ^ L * (((k + 1 : ℕ) : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ k) :=
        Finset.sum_le_sum (fun k _ => by
          have hkB : ((k + B + 1 : ℕ) : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
            have : k + B + 1 ≤ (B + 1) * (k + 1) := by nlinarith
            exact_mod_cast this
          have hpow : ((k + B + 1 : ℕ) : ℝ) ^ L ≤ ((B + 1 : ℕ) : ℝ) ^ L * ((k + 1 : ℕ) : ℝ) ^ L := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hkB L
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)))
            (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
          refine h1.trans_eq ?_; rw [pow_succ]; ring)
    _ = ((B + 1 : ℕ) : ℝ) ^ L * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (L + 1) * (1 / 2 : ℝ) ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ ((B + 1 : ℕ) : ℝ) ^ L * A₀ := mul_le_mul_of_nonneg_left (hA₀ N) (by positivity)

/-! ## §3. Three-Region Decomposition of `liouvilleFullSpaceFibreL1` -/

private theorem half_pow_Icc_tail_le {L n : ℕ} (hL : 1 ≤ L) (hn : 1 ≤ n) :
    (L : ℝ) * ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), (1 / 2 : ℝ) ^ j ≤ (4 * (L : ℝ) ^ 2) / (n : ℝ) := by
  set J0 := n / (2 * L)
  have hgeom_tail : ∑ j ∈ Finset.Icc (J0 + 1) (n / 2), (1 / 2 : ℝ) ^ j ≤ (1 / 2 : ℝ) ^ J0 := by
    by_cases hlt : n / 2 < J0 + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · push Not at hlt
      have hre : ∑ j ∈ Finset.Icc (J0 + 1) (n / 2), (1 / 2 : ℝ) ^ j =
          (1 / 2 : ℝ) ^ (J0 + 1) * ∑ t ∈ Finset.range (n / 2 - J0), (1 / 2 : ℝ) ^ t := by
        rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun t _ => J0 + 1 + t) (fun t ht => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ht; omega))
          (fun _ _ _ _ heq => by omega) (fun j hj => ⟨j - (J0 + 1), Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
          (fun t _ => by rw [← pow_add])
      rw [hre, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n / 2 - J0) := by positivity
      have heq2 : ((1 / 2 : ℝ) ^ (n / 2 - J0) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (n / 2 - J0) := by ring
      have h2 : ((1 / 2 : ℝ) ^ (n / 2 - J0) - 1) / (1 / 2 - 1) ≤ 2 := by linarith
      calc _ ≤ (1 / 2 : ℝ) ^ (J0 + 1) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 / 2 : ℝ) ^ J0 := by rw [pow_succ]; ring
  have hpow_inv : (1 / 2 : ℝ) ^ J0 ≤ (2 * (L : ℝ)) / (n : ℝ) := by
    have h2J : J0 + 1 ≤ 2 ^ J0 := Nat.lt_two_pow_self
    have hn_le : n ≤ 2 * L * (J0 + 1) := by
      have := Nat.div_add_mod n (2 * L); have := Nat.mod_lt n (by omega : 0 < 2 * L); dsimp only [J0]; nlinarith
    have hn_le2 : (n : ℝ) ≤ 2 * (L : ℝ) * (2 : ℝ) ^ J0 := by
      have : n ≤ 2 * L * 2 ^ J0 := hn_le.trans (Nat.mul_le_mul_left (2 * L) h2J)
      exact_mod_cast this
    rw [_root_.one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  calc (L : ℝ) * ∑ j ∈ Finset.Icc (J0 + 1) (n / 2), (1 / 2 : ℝ) ^ j
      ≤ (L : ℝ) * (1 / 2 : ℝ) ^ J0 := mul_le_mul_of_nonneg_left hgeom_tail (Nat.cast_nonneg L)
    _ ≤ (L : ℝ) * ((2 * (L : ℝ)) / (n : ℝ)) := mul_le_mul_of_nonneg_left hpow_inv (Nat.cast_nonneg L)
    _ ≤ (4 * (L : ℝ) ^ 2) / (n : ℝ) := by
        rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

private theorem abs_prod_dilated_mu_le_one_c {L : ℕ} (h d : Fin L → (ZMod 2)[X]) (F : (ZMod 2)[X]) :
    |((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]; exact_mod_cast (by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
      unfold Char2Chowla.Part5.muZMod2; simp only [UniqueFactorizationMonoid.moebius]; split_ifs <;> simp)).trans_eq
      Finset.prod_const_one : |∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F + h i) /ₘ (d i) ^ 2)| ≤ 1)

private theorem regionC_tail_bound {L n : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hn : 2 * shiftMaxDeg h + 4 ≤ n) :
    let BigD := (tupleBoxFinset L (n / 2)).filter (fun d => n / 2 < (tupleLcm d).natDegree)
    (1 / (2 : ℝ) ^ n) *
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
            ∑ d ∈ BigD,
              if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
              then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)
              else 0)| ≤
      (4 * (L : ℝ) ^ 2) / (n : ℝ) := by
  intro BigD
  have hFhi_mon : ∀ (F : MonicDeg n) (i : Fin L), (F.1 + h i).Monic ∧ (F.1 + h i).natDegree = n := fun F i => by
    have hhi_le : (h i).natDegree ≤ 2 * shiftMaxDeg h + 1 := by
      have hsp := Char2Chowla.Part5.frobenius_split_exists (h i)
      have h0 := (split_deg_le_shiftMaxDeg h i).1; have h1 := (split_deg_le_shiftMaxDeg h i).2
      rw [hsp]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_pow_le).trans (by omega)
      · exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X]; exact (Nat.add_le_add_left Polynomial.natDegree_pow_le _).trans (by omega))
    have hlt : (h i).degree < F.1.degree := by
      rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : (h i).natDegree < n))
    exact ⟨F.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F.2.2]; omega), F.2.2]⟩
  have hpt : ∀ F : MonicDeg n,
      |∑ d ∈ BigD,
          if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)
          else 0| ≤
      ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), ∑ p : MonicDeg j,
        if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0 := fun F => by
    let dF : Fin L → (ZMod 2)[X] := fun i => sqPart (F.1 + h i) (hFhi_mon F i).1
    have hzero : ∀ d ∈ BigD, d ≠ dF →
        (if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
         then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)
         else 0) = 0 := fun d hd hne => by
      by_cases hall : ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
      · rw [ite_eq_left hall]
        have hdm : ∀ i, (d i).Monic := fun i => (mem_tupleBoxFinset.mp (Finset.mem_filter.mp hd).1 i).1
        have hex : ∃ i : Fin L, d i ≠ dF i := by
          by_contra hall_eq; push Not at hall_eq; exact hne (funext hall_eq)
        obtain ⟨i₀, hi₀⟩ := hex
        have hnsq : ¬ Squarefree ((F.1 + h i₀) /ₘ (d i₀) ^ 2) := fun hsq => by
          have hdiv := Polynomial.modByMonic_add_div (F.1 + h i₀) ((d i₀) ^ 2)
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd ((hdm i₀).pow 2)).mpr (hall i₀), zero_add] at hdiv
          obtain ⟨hSm, hQsfm, hQsf, hfac⟩ := sqPart_props (F.1 + h i₀) (hFhi_mon F i₀).1
          have huniq := (existsUnique_sq_mul_sqf (F.1 + h i₀) (hFhi_mon F i₀).1).unique
            (y₁ := (d i₀, (F.1 + h i₀) /ₘ (d i₀) ^ 2)) (y₂ := (dF i₀, sqfPart (F.1 + h i₀) (hFhi_mon F i₀).1))
            ⟨hdm i₀, monic_of_ne_zero hsq.ne_zero, hsq, hdiv.symm⟩ ⟨hSm, hQsfm, hQsf, hfac⟩
          exact hi₀ (congrArg Prod.fst huniq)
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (Char2Chowla.Part5.mu_of_not_squarefree _ hnsq)]; simp
      · simp only [hall, ↓reduceIte]
    by_cases hmem : dF ∈ BigD
    · rw [Finset.sum_eq_single dF (fun d hd hne => hzero d hd hne) (fun hnot => absurd hmem hnot)]
      have hle1 : |(if ∀ i : Fin L, (dF i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (dF i) ^ 2) : ℤ) : ℝ)
            else 0)| ≤ 1 := by
        split_ifs
        · exact abs_prod_dilated_mu_le_one_c h dF F.1
        · simp
      have hdF_mon : ∀ i, (dF i).Monic := fun i => (sqPart_props (F.1 + h i) (hFhi_mon F i).1).1
      have hdeg_gt : n / 2 < (tupleLcm dF).natDegree := (Finset.mem_filter.mp hmem).2
      have hsum_gt : n / 2 < ∑ i : Fin L, (dF i).natDegree := lt_of_lt_of_le hdeg_gt (natDegree_tupleLcm_le_sum hdF_mon)
      have hex_i : ∃ i : Fin L, n / (2 * L) < (dF i).natDegree := by
        by_contra hall_le; push Not at hall_le
        have hle_sum : (∑ i : Fin L, (dF i).natDegree) ≤ L * (n / (2 * L)) := by
          calc _ ≤ ∑ _i : Fin L, (n / (2 * L)) := Finset.sum_le_sum (fun i _ => hall_le i)
            _ = L * (n / (2 * L)) := by simp
        have hmul_le : 2 * (L * (n / (2 * L))) ≤ n := by
          rw [← mul_assoc]; exact Nat.mul_div_le n (2 * L)
        omega
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hi₀_le : (dF i₀).natDegree ≤ n / 2 := (mem_tupleBoxFinset.mp (Finset.mem_filter.mp hmem).1 i₀).2
      have hdF_dvd : (dF i₀) ^ 2 ∣ F.1 + h i₀ := ⟨sqfPart (F.1 + h i₀) (hFhi_mon F i₀).1, (sqPart_props _ _).2.2.2⟩
      have h1_le : (1 : ℝ) ≤ ∑ p : MonicDeg (dF i₀).natDegree, if p.1 ^ 2 ∣ F.1 + h i₀ then (1 : ℝ) else 0 := by
        have h := Finset.single_le_sum
          (f := fun p : MonicDeg (dF i₀).natDegree => if p.1 ^ 2 ∣ F.1 + h i₀ then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨dF i₀, hdF_mon i₀, rfl⟩ : MonicDeg (dF i₀).natDegree))
        rwa [ite_eq_left hdF_dvd] at h
      have h2_le := h1_le.trans (Finset.single_le_sum
        (s := Finset.Icc (n / (2 * L) + 1) (n / 2))
        (f := fun j => ∑ p : MonicDeg j, if p.1 ^ 2 ∣ F.1 + h i₀ then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
        (Finset.mem_Icc.mpr ⟨by omega, hi₀_le⟩))
      exact (hle1.trans h2_le).trans (Finset.single_le_sum
        (f := fun i => ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), ∑ p : MonicDeg j, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
        (Finset.mem_univ i₀))
    · rw [Finset.sum_eq_zero (fun d hd => hzero d hd (fun heq => hmem (heq ▸ hd))), abs_zero]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  have hsum_le : (1 / (2 : ℝ) ^ n) *
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
          |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
              ∑ d ∈ BigD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
                then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)| ≤
      (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), ∑ p : MonicDeg j,
        if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0 := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_monicDeg_eq_sum_fibres]
    exact Finset.sum_le_sum (fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F _ => hpt F)))
  refine hsum_le.trans ?_
  have hswap : (∑ F : MonicDeg n, ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), ∑ p : MonicDeg j,
        if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) =
      ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), ∑ p : MonicDeg j,
        ∑ F : MonicDeg n, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  rw [hswap]
  have hinner : ∀ (i : Fin L) (j : ℕ), j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2) → ∀ (p : MonicDeg j),
      (∑ F : MonicDeg n, if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) = (2 : ℝ) ^ (n - 2 * j) := fun i j hj p => by
    have hj_le := (Finset.mem_Icc.mp hj).2
    have hp2m : (p.1 ^ 2).Monic := p.2.1.pow 2
    have hp2d : (p.1 ^ 2).natDegree = 2 * j := by rw [Polynomial.natDegree_pow, p.2.2]
    have hcnt : ((Finset.univ : Finset (MonicDeg n)).filter (fun F => p.1 ^ 2 ∣ F.1 + h i)).card = 2 ^ (n - 2 * j) := by
      have hrew : ((Finset.univ : Finset (MonicDeg n)).filter (fun F => p.1 ^ 2 ∣ F.1 + h i)) =
          (Finset.univ : Finset (MonicDeg n)).filter (fun F => p.1 ^ 2 ∣ h i + 1 * F.1) := by
        ext F; simp [add_comm]
      rw [hrew, ← hp2d]; exact card_monicDeg_ap_dvd hp2m isCoprime_one_right (by omega)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, hcnt]; push_cast; rfl
  have heval : (1 / (2 : ℝ) ^ n) *
        ∑ i : Fin L, ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), ∑ p : MonicDeg j,
          ∑ F : MonicDeg n, (if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) =
      (L : ℝ) * ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    have hper_i : ∀ i : Fin L, (1 / (2 : ℝ) ^ n) *
        ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), ∑ p : MonicDeg j,
          ∑ F : MonicDeg n, (if p.1 ^ 2 ∣ F.1 + h i then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.Icc (n / (2 * L) + 1) (n / 2), (1 / 2 : ℝ) ^ j := fun i => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [Finset.sum_congr rfl (fun p _ => hinner i j hj p), Finset.sum_const, Finset.card_univ, card_monic_deg_zmod2, nsmul_eq_mul]
      push_cast; have hj_le := (Finset.mem_Icc.mp hj).2
      rw [_root_.one_div_pow, show (2 : ℝ) ^ n = (2 : ℝ) ^ j * ((2 : ℝ) ^ j * (2 : ℝ) ^ (n - 2 * j)) by
        rw [← pow_add, ← pow_add]; congr 1; omega]
      field_simp
    simp_rw [hper_i]; simp
  rw [heval]
  exact half_pow_Icc_tail_le hL (by omega)

private theorem smallD_term_eq_dilatedL1 {L n : ℕ} (h : Fin L → (ZMod 2)[X]) (d : Fin L → (ZMod 2)[X])
    (hd : ∀ i, (d i).Monic) (hDle : 2 * (tupleLcm d).natDegree ≤ n) :
    (1 / (2 : ℝ) ^ n) *
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
            if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)
            else 0)| =
      if hcomp : isCompatibleTuple h d then
        (1 / (2 : ℝ) ^ (2 * (tupleLcm d).natDegree)) * dilatedApFibreL1 h d n (tupleLcm d) (Classical.choose hcomp.2)
      else 0 := by
  by_cases hcomp : isCompatibleTuple h d
  · rw [dite_eq_left hcomp]
    set r := Classical.choose hcomp.2
    have hr : ∀ i, (d i) ^ 2 ∣ r + h i := Classical.choose_spec hcomp.2
    unfold dilatedApFibreL1
    have hD2d : ((tupleLcm d) ^ 2).natDegree = 2 * (tupleLcm d).natDegree := Polynomial.natDegree_pow _ 2
    have hpow : (1 / (2 : ℝ) ^ n) =
        (1 / (2 : ℝ) ^ (2 * (tupleLcm d).natDegree)) * (1 / (2 : ℝ) ^ (n - ((tupleLcm d) ^ 2).natDegree)) := by
      rw [one_div_mul_one_div, ← pow_add, hD2d]; congr 2; omega
    rw [hpow, mul_assoc]; congr 2
    refine Finset.sum_congr rfl (fun F₁ _ => congrArg abs ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
    refine Finset.sum_congr (by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [compatible_class_iff hd hr F.1, and_comm]) (fun _ _ => rfl)
  · rw [dite_eq_right hcomp]
    have hnone : ∀ F : MonicDeg n, ¬ (∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i) := fun F hall =>
      hcomp ⟨hd, F.1, hall⟩
    have h0 : ∀ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
            if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)| = 0 := fun F₁ => by
      rw [Finset.sum_eq_zero (fun F _ => ite_eq_right (hnone F)), abs_zero]
    rw [Finset.sum_eq_zero (fun F₁ _ => h0 F₁), mul_zero]

/-! ## §4. Headline Theorems: Complete General `L ≥ 1` Liouville `λ` Chowla -/

/-- **Theorem (Complete Unconditional General `L ≥ 1` Liouville `λ` Chowla — Full-Space Fibre `L¹`)**:
for ALL `L ≥ 1`, ANY injective shifts `h : Fin L → (ZMod 2)[X]`, and ALL `n ≥ 1`:
`liouvilleFullSpaceFibreL1 h n ≤ C / n` with explicit exponent `1` (`C` depending only on `L, h`). -/
theorem thm_complete_char2_liouville_chowla_full (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → liouvilleFullSpaceFibreL1 h n ≤ C / (n : ℝ) := by
  obtain ⟨C₀, hC₀pos, hdil⟩ := thm_global_dilated_ap_chowla L hL h hinj
  set B := pairOverlapBudget h
  obtain ⟨A, hApos, hA⟩ := sum_crt_weight_le L B
  set N₀ := 2 * shiftMaxDeg h + 4
  set C : ℝ := (C₀ + 6) * (2 : ℝ) ^ B * A + 4 * (L : ℝ) ^ 2 + (N₀ : ℝ) + 1
  have hCpos : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hCpos, fun n hn => ?_⟩
  by_cases hsm : n < N₀
  · refine (liouvilleFullSpaceFibreL1_le_one h n).trans ?_
    rw [one_le_div (by exact_mod_cast (by omega : 0 < n))]
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hsm
    dsimp only [C]
    have h1 : (0 : ℝ) ≤ (C₀ + 6) * (2 : ℝ) ^ B * A + 4 * (L : ℝ) ^ 2 := by positivity
    linarith
  · push Not at hsm
    have hFhi_mon : ∀ (F : MonicDeg n) (i : Fin L), (F.1 + h i).Monic ∧ (F.1 + h i).natDegree = n := fun F i => by
      have hhi_le : (h i).natDegree ≤ 2 * shiftMaxDeg h + 1 := by
        have hsp := Char2Chowla.Part5.frobenius_split_exists (h i)
        have h0 := (split_deg_le_shiftMaxDeg h i).1; have h1 := (split_deg_le_shiftMaxDeg h i).2
        rw [hsp]; refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (Polynomial.natDegree_pow_le).trans (by omega)
        · exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X]; exact (Nat.add_le_add_left Polynomial.natDegree_pow_le _).trans (by omega))
      have hlt : (h i).degree < F.1.degree := by
        rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast (by omega : (h i).natDegree < n))
      exact ⟨F.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F.2.2]; omega), F.2.2]⟩
    set SmallD := (tupleBoxFinset L (n / 2)).filter (fun d => (tupleLcm d).natDegree ≤ n / 2)
    set BigD := (tupleBoxFinset L (n / 2)).filter (fun d => n / 2 < (tupleLcm d).natDegree)
    have hsplit_F : ∀ F : MonicDeg n, ((∏ i : Fin L, lambdaZMod2 (F.1 + h i) : ℤ) : ℝ) =
        (∑ d ∈ SmallD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0) +
        (∑ d ∈ BigD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0) := fun F => by
      have hexp := prod_lambda_eq_sum_tupleBox (N := n / 2) h (fun i => (hFhi_mon F i).1) (fun i => by rw [(hFhi_mon F i).2])
      rw [hexp, Int.cast_sum]
      have hcast : ∀ d : Fin L → (ZMod 2)[X], ((if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
            then ∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) else 0 : ℤ) : ℝ) =
          if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
          then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0 := fun d => by
        split_ifs <;> simp
      simp_rw [hcast]
      have hbig_eq : BigD = (tupleBoxFinset L (n / 2)).filter (fun d => ¬ (tupleLcm d).natDegree ≤ n / 2) := by
        ext d; simp only [BigD, Finset.mem_filter, not_le]
      rw [hbig_eq, Finset.sum_filter_add_sum_filter_not]
    have htri_global : liouvilleFullSpaceFibreL1 h n ≤
        (∑ d ∈ SmallD, (1 / (2 : ℝ) ^ n) *
          ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
            |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
                if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
                then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)|) +
        (1 / (2 : ℝ) ^ n) *
          ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
            |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
                ∑ d ∈ BigD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
                  then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)| := by
      unfold liouvilleFullSpaceFibreL1
      have hperF1 : ∀ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
          |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
              ((∏ i : Fin L, lambdaZMod2 (F.1 + h i) : ℤ) : ℝ))| ≤
          (∑ d ∈ SmallD, |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
              if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
              then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)|) +
          |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
              ∑ d ∈ BigD, if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
                then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)| := fun F₁ => by
        simp_rw [hsplit_F, Finset.sum_add_distrib]
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [Finset.sum_comm]; exact Finset.abs_sum_le_sum_abs _ _
      calc _ ≤ (1 / (2 : ℝ) ^ n) * (∑ F₁, ((∑ d ∈ SmallD, _) + _)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hperF1 F₁)) (by positivity)
        _ = _ := by rw [Finset.sum_add_distrib, mul_add, Finset.sum_comm, Finset.mul_sum]
    have hSmall_le : (∑ d ∈ SmallD, (1 / (2 : ℝ) ^ n) *
          ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
            |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
                if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
                then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)|) ≤
        ((C₀ + 6) * (2 : ℝ) ^ B * A) / (n : ℝ) := by
      have hrew_d : ∀ d ∈ SmallD, (1 / (2 : ℝ) ^ n) *
          ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
            |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Char2Chowla.Part5.split1 F.1 = F₁.1),
                if ∀ i : Fin L, (d i) ^ 2 ∣ F.1 + h i
                then ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) else 0)| ≤
          if isCompatibleTuple h d then
            (1 / (2 : ℝ) ^ (2 * (tupleLcm d).natDegree)) * ((C₀ + 6) * (((tupleLcm d).natDegree + 1 : ℕ) : ℝ) / (n : ℝ))
          else 0 := fun d hd => by
        have hm := Finset.mem_filter.mp hd
        have hdm : ∀ i, (d i).Monic := fun i => (mem_tupleBoxFinset.mp hm.1 i).1
        rw [smallD_term_eq_dilatedL1 h d hdm (by omega)]
        by_cases hcomp : isCompatibleTuple h d
        · rw [dite_eq_left hcomp, ite_eq_left hcomp]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          by_cases h3k : 3 * (tupleLcm d).natDegree ≤ n / 2
          · have hb := hdil n hn d hcomp h3k (Classical.choose hcomp.2) (Classical.choose_spec hcomp.2)
            refine hb.trans ?_; push_cast
            rw [mul_div_assoc']; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
          · push Not at h3k
            refine (dilatedApFibreL1_le_one h d (tupleLcm_monic d) (by omega)).trans ?_
            have h6k : (n : ℝ) ≤ 6 * (((tupleLcm d).natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 6 * ((tupleLcm d).natDegree + 1))
            rw [one_le_div (by exact_mod_cast (by omega : 0 < n))]
            nlinarith [hC₀pos, Nat.cast_nonneg (α := ℝ) ((tupleLcm d).natDegree + 1)]
        · rw [dite_eq_right hcomp, ite_eq_right hcomp]
      have hsum_k : (∑ d ∈ SmallD, if isCompatibleTuple h d then
            (1 / (2 : ℝ) ^ (2 * (tupleLcm d).natDegree)) * ((C₀ + 6) * (((tupleLcm d).natDegree + 1 : ℕ) : ℝ) / (n : ℝ)) else 0) ≤
          ∑ k ∈ Finset.range (n / 2 + 1), ((compatTupleFinset h k).card : ℝ) *
            ((1 / (2 : ℝ) ^ (2 * k)) * ((C₀ + 6) * ((k + 1 : ℕ) : ℝ) / (n : ℝ))) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hsub : SmallD.filter (fun d => isCompatibleTuple h d) ⊆
            (Finset.range (n / 2 + 1)).biUnion (fun k => compatTupleFinset h k) := fun d hd => by
          have hm := Finset.mem_filter.mp hd
          exact Finset.mem_biUnion.mpr ⟨(tupleLcm d).natDegree,
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hm.1).2),
            (mem_compatTupleFinset hinj).mpr ⟨hm.2, rfl⟩⟩
        calc _ ≤ ∑ d ∈ (Finset.range (n / 2 + 1)).biUnion (fun k => compatTupleFinset h k),
                (1 / (2 : ℝ) ^ (2 * (tupleLcm d).natDegree)) * ((C₀ + 6) * (((tupleLcm d).natDegree + 1 : ℕ) : ℝ) / (n : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
          _ = ∑ k ∈ Finset.range (n / 2 + 1), ∑ d ∈ compatTupleFinset h k,
                (1 / (2 : ℝ) ^ (2 * (tupleLcm d).natDegree)) * ((C₀ + 6) * (((tupleLcm d).natDegree + 1 : ℕ) : ℝ) / (n : ℝ)) :=
              Finset.sum_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr (fun d h1 h2 =>
                hne (((mem_compatTupleFinset hinj).mp h1).2.symm.trans ((mem_compatTupleFinset hinj).mp h2).2)))
          _ = _ := Finset.sum_congr rfl (fun k _ => by
              rw [Finset.sum_congr rfl (fun d hd => by rw [((mem_compatTupleFinset hinj).mp hd).2]),
                Finset.sum_const, nsmul_eq_mul])
      calc _ ≤ ∑ k ∈ Finset.range (n / 2 + 1), ((compatTupleFinset h k).card : ℝ) *
              ((1 / (2 : ℝ) ^ (2 * k)) * ((C₀ + 6) * ((k + 1 : ℕ) : ℝ) / (n : ℝ))) :=
            (Finset.sum_le_sum hrew_d).trans hsum_k
        _ ≤ ∑ k ∈ Finset.range (n / 2 + 1), (((k + B + 1) ^ L * 2 ^ (k + B) : ℕ) : ℝ) *
              ((1 / (2 : ℝ) ^ (2 * k)) * ((C₀ + 6) * ((k + 1 : ℕ) : ℝ) / (n : ℝ))) :=
            Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (by exact_mod_cast card_compatTupleFinset_le hinj k) (by positivity))
        _ = ((C₀ + 6) * (2 : ℝ) ^ B / (n : ℝ)) *
              ∑ k ∈ Finset.range (n / 2 + 1), ((k + B + 1 : ℕ) : ℝ) ^ L * ((k + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => ?_)
            push_cast; rw [_root_.one_div_pow, pow_add, show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← pow_add]; congr 1; omega]
            field_simp
        _ ≤ ((C₀ + 6) * (2 : ℝ) ^ B / (n : ℝ)) * A := mul_le_mul_of_nonneg_left (hA (n / 2 + 1)) (by positivity)
        _ = ((C₀ + 6) * (2 : ℝ) ^ B * A) / (n : ℝ) := by ring
    have hBig_le := regionC_tail_bound hL h hsm
    refine htri_global.trans ((add_le_add hSmall_le hBig_le).trans ?_)
    rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    dsimp only [C]; linarith [Nat.cast_nonneg (α := ℝ) N₀]

/-- **Theorem (Complete Unconditional General `L ≥ 1` Liouville `λ` Chowla — Ordinary Correlation)**:
for ALL `L ≥ 1`, ANY injective shifts `h : Fin L → (ZMod 2)[X]`, and ALL `n ≥ 1`:
`|liouvilleFullSpaceCorr h n| ≤ C / n`. -/
theorem thm_complete_char2_liouville_chowla_corr (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |liouvilleFullSpaceCorr h n| ≤ C / (n : ℝ) := by
  obtain ⟨C, hCpos, hbd⟩ := thm_complete_char2_liouville_chowla_full L hL h hinj
  exact ⟨C, hCpos, fun n hn => (abs_liouvilleFullSpaceCorr_le_fullSpaceFibreL1 h n).trans (hbd n hn)⟩

end Char2Chowla.Part28c
