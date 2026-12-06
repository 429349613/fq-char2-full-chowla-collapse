/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part19bFibreVdCExponentOne
import Char2Chowla.Part20bCaseBAndAllDegExpOne
import Char2Chowla.Part21a2RestrictedVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 21a2: `T`-Restricted Full-Fibre `L¹` Bounds (`cor:restricted-L1`) & Case A/B `L¹` Closures

This module proves the unconditional exponent-`1` (NO `ε`) full-fibre `L¹` averages for ALL `m ≥ 1`:

1. **Abstract even-degree `L¹` fibre assembly** (`even_fibre_l1_assembly_expOne`):
   - `caseA_even_fibre_l1_expOne_all_pos`:
     `(1 / 2^(2m)) ∑_{F₁ ∈ degreeLT m} |S_even(F₁; m)| ≤ C / m` for all `m ≥ 1`.
   - `corollary_restricted_even_l1_expOne` (`cor:restricted-L1` even):
     `(1 / 2^(2m - 1)) ∑_{F₁ ∈ degreeLT m, ¬(X ∣ F₁)} |S_{even, a₀}(F₁; m)| ≤ C / m` for all `m ≥ 1`.
2. **Odd-degree restricted & unrestricted `L¹` fibre assemblies**:
   - `caseB_odd_fibre_l1_expOne_all_pos`:
     `(1 / 2^(2m + 1)) ∑_{F₁ ∈ MonicDeg m} |S_odd(F₁; m)| ≤ C / m` for all `m ≥ 1`.
   - `corollary_restricted_odd_l1_expOne` (`cor:restricted-L1` odd):
     `(1 / 2^(2m)) ∑_{F₁ ∈ MonicDeg m, ¬(X ∣ F₁)} |S_{odd, a₀}(F₁; m)| ≤ C / m` for all `m ≥ 1`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part21a3

open Polynomial Finset
open scoped Classical

/-! ## §1. Shared elementary helpers, squarefull cardinality bound, and parameters -/

section SharedHelpers

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1; linarith

theorem choose_add_four_le (d : ℕ) : (Nat.choose (d + 4) d : ℝ) ≤ ((d + 4 : ℕ) : ℝ) ^ 4 := by
  have hle : ∀ k n : ℕ, Nat.choose n k ≤ n ^ k := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ihk =>
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.choose_succ_succ]
        have hpow : n ^ k + n ^ (k + 1) ≤ (n + 1) ^ (k + 1) := by
          conv_rhs => rw [pow_succ', add_mul, one_mul]
          have h1 : n ^ (k + 1) ≤ n * (n + 1) ^ k := by
            rw [pow_succ']; exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) k)
          have h2 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
          omega
        exact (Nat.add_le_add (ihk n) ihn).trans hpow
  have h1 : Nat.choose (d + 4) d = Nat.choose (d + 4) 4 := by rw [← Nat.choose_symm_add]
  exact_mod_cast (show Nat.choose (d + 4) d ≤ (d + 4) ^ 4 by rw [h1]; exact hle 4 (d + 4))

private lemma sum_Icc_two_neg_pow_le_one (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ k)⁻¹) ≤ 1 := by
  have hsub : Finset.Icc 1 K ⊆ (Finset.range K).image (· + 1) := by
    intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  calc ∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ k)⁻¹
      ≤ ∑ k ∈ (Finset.range K).image (· + 1), ((2 : ℝ) ^ k)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ, mul_inv, one_div, inv_pow, mul_comm])
    _ ≤ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (Char2Chowla.Part17a.geom_range_sum_le (by norm_num) (by norm_num) K) (by norm_num)
    _ = 1 := by norm_num

theorem sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  linarith [Finset.sum_nonneg (s := A ∩ B) (f := f) (fun x _ => hf x)]

theorem sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add (le_refl _) ih)

theorem csf_pos : 0 < (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  refine inv_pos.mpr ?_
  have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  linarith

theorem sqfull_monic_filter_card_le {d hstar : ℕ} (hhs : hstar ≤ d) :
    let S := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
      hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    (S.card : ℝ) ≤ ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2 * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
  intro S
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hCsf_nn : 0 ≤ Csf := csf_pos.le
  have hfib_card : ∀ h ∈ Finset.Ioc hstar d,
      ((S.filter (fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h)).card : ℝ) ≤
        Csf * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
    intro h hh
    have hhd : h ≤ d := (Finset.mem_Ioc.mp hh).2
    set Sh := S.filter (fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h)
    set SqfH := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
      (fun H => Char2Chowla.Part17a.IsSquarefull H.1)
    set Target := Char2Chowla.Part17a.monicFinset (d - h) ×ˢ SqfH
    let f : Char2Chowla.Part16.MonicDeg d → (ZMod 2)[X] × Char2Chowla.Part16.MonicDeg h := fun F₁ =>
      if hEq : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h then
        (Char2Chowla.Part17a.sqfreePart F₁.1,
         ⟨Char2Chowla.Part17a.sqfullPart F₁.1,
          Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1), hEq⟩)
      else (0, ⟨Polynomial.X ^ h, Polynomial.monic_X_pow h, Polynomial.natDegree_X_pow h⟩)
    have hmaps : ∀ F₁ ∈ Sh, f F₁ ∈ Target := by
      intro F₁ hF₁; have hEq := (Finset.mem_filter.mp hF₁).2
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEq)]
      have hM0 := Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1
      have hH0 := Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1
      have hdegM : (Char2Chowla.Part17a.sqfreePart F₁.1).natDegree = d - h := by
        have h1 := congrArg Polynomial.natDegree (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero)
        rw [Polynomial.natDegree_mul hM0 hH0, F₁.2.2, hEq] at h1; omega
      exact Finset.mem_product.mpr
        ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨Char2Chowla.Part17a.monic_of_ne_zero hM0, hdegM⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Char2Chowla.Part17a.sqfullPart_isSquarefull F₁.1⟩⟩
    have hinj : ((Sh : Set _)).InjOn f := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have he1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2
      have he2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2
      dsimp only [f] at hEq
      rw [dite_eq_left_of_eq_true (eq_true he1), dite_eq_left_of_eq_true (eq_true he2)] at hEq
      have h1 := congrArg (fun p : (ZMod 2)[X] × Char2Chowla.Part16.MonicDeg h => p.1 * p.2.1) hEq
      dsimp only at h1
      exact Subtype.ext (by
        rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero,
          Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart F₂.2.1.ne_zero]; exact h1)
    have hc : (Sh.card : ℝ) ≤ (2 : ℝ) ^ (d - h) * (SqfH.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
        (by rw [Finset.card_product, Char2Chowla.Part17a.card_monicFinset])
    calc (Sh.card : ℝ) ≤ (2 : ℝ) ^ (d - h) * (Csf * (2 : ℝ) ^ ((h : ℝ) / 2)) :=
          hc.trans (mul_le_mul_of_nonneg_left (Char2Chowla.Part17a.sqfull_monic_card_bound h) (by positivity))
      _ = Csf * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
          have hdh : (2 : ℝ) ^ (d - h) * (2 : ℝ) ^ ((h : ℝ) / 2) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
            rw [← Real.rpow_natCast 2 (d - h), ← Real.rpow_natCast 2 d,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; rw [Nat.cast_sub hhd]; ring
          calc _ = Csf * ((2 : ℝ) ^ (d - h) * (2 : ℝ) ^ ((h : ℝ) / 2)) := by ring
            _ = _ := by rw [hdh]; ring
  have hmaps_h : ∀ F₁ ∈ S, (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ∈ Finset.Ioc hstar d := by
    intro F₁ hF₁
    have hle : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ d := by
      have h1 := congrArg Polynomial.natDegree (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero)
      rw [Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
        (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1), F₁.2.2] at h1; omega
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_filter.mp hF₁).2, hle⟩
  have hsum_card : (S.card : ℝ) = ∑ h ∈ Finset.Ioc hstar d,
      ((S.filter (fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h)).card : ℝ) := by
    have hnat : S.card = ∑ h ∈ Finset.Ioc hstar d,
        (S.filter (fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps_h]
      exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.card_eq_sum_ones])
    exact_mod_cast hnat
  have hgeom : (∑ h ∈ Finset.Ioc hstar d, (2 : ℝ) ^ (-(h : ℝ) / 2)) ≤ Csf * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
    have hsub : Finset.Ioc hstar d ⊆ (Finset.range (d - hstar)).image (fun j => hstar + 1 + j) := by
      intro h hh; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hh
      exact Finset.mem_image.mpr ⟨h - hstar - 1, Finset.mem_range.mpr (by omega), by omega⟩
    calc ∑ h ∈ Finset.Ioc hstar d, (2 : ℝ) ^ (-(h : ℝ) / 2)
        ≤ ∑ h ∈ (Finset.range (d - hstar)).image (fun j => hstar + 1 + j), (2 : ℝ) ^ (-(h : ℝ) / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = (2 : ℝ) ^ (-((hstar + 1 : ℕ) : ℝ) / 2) * ∑ j ∈ Finset.range (d - hstar), ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
          rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; push_cast; ring
      _ ≤ (2 : ℝ) ^ (-(hstar : ℝ) / 2) * Csf :=
          mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith))
            (Char2Chowla.Part17a.geom_range_sum_le (by positivity) (by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
              exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))) _)
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = Csf * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by ring
  calc (S.card : ℝ) ≤ ∑ h ∈ Finset.Ioc hstar d, (Csf * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(h : ℝ) / 2)) := by
        rw [hsum_card]; exact Finset.sum_le_sum hfib_card
    _ = Csf * (2 : ℝ) ^ d * ∑ h ∈ Finset.Ioc hstar d, (2 : ℝ) ^ (-(h : ℝ) / 2) := by rw [← Finset.mul_sum]
    _ ≤ Csf * (2 : ℝ) ^ d * (Csf * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = Csf ^ 2 * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by ring

theorem param_inequalities_all (h₀ : (ZMod 2)[X]) :
    ∃ M₀ : ℕ, 1000 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      1 ≤ Char2Chowla.Part19b.K0 m ∧ Char2Chowla.Part19b.K0 m < m ∧
      1 ≤ Char2Chowla.Part19b.j0 m ∧
      2 * Char2Chowla.Part19b.K0 m + h₀.natDegree ≤ m ∧
      Char2Chowla.Part19b.hStar m + h₀.natDegree < Char2Chowla.Part19b.Lambda m ∧
      m - 1 < 3 * (Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m + 1) ∧
      2 * (Char2Chowla.Part19b.K0 m + Char2Chowla.Part19b.j0 m + 1) ≤ m ∧
      Char2Chowla.Part19b.j0 m ≤ Char2Chowla.Part19b.Lambda m ∧
      Char2Chowla.Part19b.j0 m ≤ m / 3 ∧
      m / 4 ≤ Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m ∧
      Char2Chowla.Part19b.Lambda m < m - Char2Chowla.Part19b.K0 m ∧
      Char2Chowla.Part19b.hStar m < m - Char2Chowla.Part19b.K0 m ∧
      h₀.natDegree < m ∧
      Char2Chowla.Part19b.hStar m + h₀.natDegree < Char2Chowla.Part20b.LambdaOdd m ∧
      m < 3 * (Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m + 1) ∧
      Char2Chowla.Part19b.j0 m ≤ Char2Chowla.Part20b.LambdaOdd m ∧
      m / 4 ≤ Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m ∧
      Char2Chowla.Part20b.LambdaOdd m < m ∧
      (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) ≤ 1 / (m : ℝ) ∧
      (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹ ∧
      (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤ 64 / (m : ℝ) ∧
      (Char2Chowla.Part19b.j0 m : ℝ) *
          (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2) ≤
        40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by
  set M₀ : ℕ := max 10000000 (100 * h₀.natDegree + 10000000)
  refine ⟨M₀, by omega, fun m hm => ?_⟩
  have hm_big : 10000000 ≤ m := le_trans (le_max_left _ _) hm
  have hm_deg : 100 * h₀.natDegree + 10000000 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := Char2Chowla.Part17h.half_lt_log_two
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_lin : Real.log (m : ℝ) ≤ (m : ℝ) / 2000 + 2000 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 2000)
    rw [Real.log_div hm_pos.ne' (by norm_num : (2000 : ℝ) ≠ 0)] at h1
    have h2 : Real.log 2000 ≤ 2000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hlog_q : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hm1
  have hdiv_log : Real.log (m : ℝ) / Real.log 2 ≤ 2 * Real.log (m : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]
    have hmul := mul_lt_mul_of_pos_left hlog2_half (by positivity : (0 : ℝ) < 2 * Real.log (m : ℝ))
    linarith
  have hK0_le_lin : Char2Chowla.Part19b.K0 m ≤ m / 100 := by
    have hceil : (Char2Chowla.Part19b.K0 m : ℝ) < 2 * Real.log (m : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : 2 * Real.log (m : ℝ) / Real.log 2 ≤ 4 * Real.log (m : ℝ) := by rw [mul_div_assoc]; linarith
    have h3 : Char2Chowla.Part19b.K0 m * 100 < m := by
      have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
      exact_mod_cast (show (Char2Chowla.Part19b.K0 m : ℝ) * 100 < (m : ℝ) by linarith)
    omega
  have hj0_le_lin : Char2Chowla.Part19b.j0 m ≤ m / 50 := by
    have hceil : (Char2Chowla.Part19b.j0 m : ℝ) < 12 * Real.log (m : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : 12 * Real.log (m : ℝ) / Real.log 2 ≤ 24 * Real.log (m : ℝ) := by rw [mul_div_assoc]; linarith
    have h3 : Char2Chowla.Part19b.j0 m * 50 < m := by
      have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
      exact_mod_cast (show (Char2Chowla.Part19b.j0 m : ℝ) * 50 < (m : ℝ) by linarith)
    omega
  have hK0_pos : 1 ≤ Char2Chowla.Part19b.K0 m := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have h := Nat.le_ceil (2 * Real.log (m : ℝ) / Real.log 2)
    change 2 * Real.log (m : ℝ) / Real.log 2 ≤ (Char2Chowla.Part19b.K0 m : ℝ) at h
    rw [h0, Nat.cast_zero] at h; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hlog_pos) hlog2_pos])
  have hj0_pos : 1 ≤ Char2Chowla.Part19b.j0 m := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have h := Nat.le_ceil (12 * Real.log (m : ℝ) / Real.log 2)
    change 12 * Real.log (m : ℝ) / Real.log 2 ≤ (Char2Chowla.Part19b.j0 m : ℝ) at h
    rw [h0, Nat.cast_zero] at h; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 12) hlog_pos) hlog2_pos])
  have h2K : (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) ≤ 1 / (m : ℝ) := by
    have hceilK : 2 * Real.log (m : ℝ) / Real.log 2 ≤ (Char2Chowla.Part19b.K0 m : ℝ) := Nat.le_ceil _
    have h2 : Real.log (m : ℝ) ≤ (Char2Chowla.Part19b.K0 m : ℝ) * Real.log 2 := by
      have := (div_le_iff₀ hlog2_pos).mp hceilK; linarith
    have h3 : (m : ℝ) ≤ (2 : ℝ) ^ (Char2Chowla.Part19b.K0 m : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hm_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]; exact inv_anti₀ hm_pos h3
  have h2j : (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹ := by
    have hceilJ : 12 * Real.log (m : ℝ) / Real.log 2 ≤ (Char2Chowla.Part19b.j0 m : ℝ) := Nat.le_ceil _
    have h2 : 6 * Real.log (m : ℝ) ≤ ((Char2Chowla.Part19b.j0 m : ℝ) / 2) * Real.log 2 := by
      have := (div_le_iff₀ hlog2_pos).mp hceilJ; linarith
    have h3 : (m : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ ((Char2Chowla.Part19b.j0 m : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (pow_pos hm_pos 6), Real.log_pow]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [show -(Char2Chowla.Part19b.j0 m : ℝ) / 2 = -((Char2Chowla.Part19b.j0 m : ℝ) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (pow_pos hm_pos 6) h3
  have h2hs : (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤ 64 / (m : ℝ) := by
    have h3 : (m : ℝ) / 64 ≤ (2 : ℝ) ^ ((Char2Chowla.Part19b.hStar m : ℝ) / 2) := by
      have hexp : Real.log 2 * ((Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤
          Real.exp (Real.log 2 * ((Char2Chowla.Part19b.hStar m : ℝ) / 2)) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
      have hhs_ge : (m : ℝ) / 16 ≤ (Char2Chowla.Part19b.hStar m : ℝ) := by
        have h8r : (m : ℝ) ≤ 8 * ((m / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast (by omega : m ≤ 8 * (m / 8) + 7)
        have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
        dsimp only [Char2Chowla.Part19b.hStar]; linarith
      have hmul := mul_le_mul_of_nonneg_right hlog2_half.le
        (by positivity : (0 : ℝ) ≤ (Char2Chowla.Part19b.hStar m : ℝ) / 2)
      linarith
    rw [show -(Char2Chowla.Part19b.hStar m : ℝ) / 2 = -((Char2Chowla.Part19b.hStar m : ℝ) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) / 64) h3
  have hprod_jK : (Char2Chowla.Part19b.j0 m : ℝ) *
      (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2) ≤
      40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hmq1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hK_q : (Char2Chowla.Part19b.K0 m : ℝ) ≤ 17 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hceil : (Char2Chowla.Part19b.K0 m : ℝ) < 2 * Real.log (m : ℝ) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hdiv : 2 * Real.log (m : ℝ) / Real.log 2 ≤ 4 * Real.log (m : ℝ) := by rw [mul_div_assoc]; linarith
      linarith
    have hj_q : (Char2Chowla.Part19b.j0 m : ℝ) ≤ 97 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hceil : (Char2Chowla.Part19b.j0 m : ℝ) < 12 * Real.log (m : ℝ) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hdiv : 12 * Real.log (m : ℝ) / Real.log 2 ≤ 24 * Real.log (m : ℝ) := by rw [mul_div_assoc]; linarith
      linarith
    have hsq : ((m : ℝ) ^ (1 / 4 : ℝ)) * ((m : ℝ) ^ (1 / 4 : ℝ)) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    calc _ ≤ (97 * (m : ℝ) ^ (1 / 4 : ℝ)) * (327 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hj_q (by linarith) (by positivity) (by positivity)
      _ = 31719 * (((m : ℝ) ^ (1 / 4 : ℝ)) * ((m : ℝ) ^ (1 / 4 : ℝ))) := by ring
      _ = 31719 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [hsq]
      _ ≤ 40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by linarith [show (0 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) by positivity]
  refine ⟨hK0_pos, by omega, hj0_pos, by omega, ?_, ?_, by omega, ?_, by omega, ?_, ?_, ?_,
    by omega, ?_, ?_, ?_, ?_, ?_, h2K, h2j, h2hs, hprod_jK⟩ <;>
    dsimp only [Char2Chowla.Part19b.Lambda, Char2Chowla.Part20b.LambdaOdd, Char2Chowla.Part19b.hStar] <;> omega

end SharedHelpers

/-! ## §2. Abstract Even-Degree `L¹` Fibre Assembly & `cor:restricted-L1` (Even) -/

section EvenL1Assembly

private lemma even_l1_region_I {m : ℕ} (P : (ZMod 2)[X] → Prop) (S : (ZMod 2)[X] → ℤ)
    (hKm : Char2Chowla.Part19b.K0 m < m)
    (htriv : ∀ F₁ : (ZMod 2)[X], P F₁ → |S F₁| ≤ (2 : ℤ) ^ m)
    (h2K : (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) ≤ 1 / (m : ℝ)) :
    let S_I := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - Char2Chowla.Part19b.K0 m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_I, |(S F₁.1 : ℝ)| ≤ 1 / (m : ℝ) := by
  intro S_I
  let emb : {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ S_I} →
      Polynomial.degreeLT (ZMod 2) (m - Char2Chowla.Part19b.K0 m) := fun x =>
    ⟨x.1.1, by
      have hlt := (Finset.mem_filter.mp x.2).2.2.2
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (Finset.mem_filter.mp x.2).2.2.1]
      exact WithBot.coe_lt_coe.mpr hlt⟩
  have hcard : S_I.card ≤ 2 ^ (m - Char2Chowla.Part19b.K0 m) := by
    calc S_I.card = Fintype.card {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ S_I} := (Fintype.card_coe S_I).symm
      _ ≤ Fintype.card (Polynomial.degreeLT (ZMod 2) (m - Char2Chowla.Part19b.K0 m)) :=
          Fintype.card_le_of_injective emb (fun a b h => Subtype.ext (Subtype.ext
            (congrArg (fun z : Polynomial.degreeLT (ZMod 2) (m - Char2Chowla.Part19b.K0 m) => z.1) h)))
      _ = 2 ^ (m - Char2Chowla.Part19b.K0 m) := Char2Chowla.Part16.card_degreeLT_zmod2 _
  calc (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_I, |(S F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (S_I.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _F₁ ∈ S_I, (2 : ℝ) ^ m := Finset.sum_le_sum (fun F₁ hF₁ => by
              exact_mod_cast htriv F₁.1 (Finset.mem_filter.mp hF₁).2.1)
          _ = (2 : ℝ) ^ m * (S_I.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (m - Char2Chowla.Part19b.K0 m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) := by
        rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m - Char2Chowla.Part19b.K0 m) *
          (2 : ℝ) ^ (Char2Chowla.Part19b.K0 m) by rw [← pow_add, ← pow_add]; congr 1; omega]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]; field_simp
    _ ≤ 1 / (m : ℝ) := h2K

private lemma even_l1_region_II {m : ℕ} (P : (ZMod 2)[X] → Prop) (S : (ZMod 2)[X] → ℤ)
    (hm : 16 ≤ m) (hKm : Char2Chowla.Part19b.K0 m < m)
    (hhs : Char2Chowla.Part19b.hStar m < m - Char2Chowla.Part19b.K0 m)
    (htriv : ∀ F₁ : (ZMod 2)[X], P F₁ → |S F₁| ≤ (2 : ℤ) ^ m)
    (h2hs : (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤ 64 / (m : ℝ)) :
    let S_II := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
        Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_II, |(S F₁.1 : ℝ)| ≤
      64 * ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2 / (m : ℝ) := by
  intro S_II
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hfib : ∀ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
      ((S_II.filter (fun F₁ => m - F₁.1.natDegree = k)).card : ℝ) ≤
        Csf ^ 2 * (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) := by
    intro k hk
    have hkK := (Finset.mem_Icc.mp hk).2
    set Sk := S_II.filter (fun F₁ => m - F₁.1.natDegree = k)
    set T := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg (m - k))).filter (fun F₁ =>
      Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    let emb : {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ Sk} → {F : Char2Chowla.Part16.MonicDeg (m - k) // F ∈ T} :=
      fun x =>
        ⟨⟨x.1.1, Char2Chowla.Part17a.monic_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.2.1, by
          have hlt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT x.1.2 (by omega)
          have hkeq := (Finset.mem_filter.mp x.2).2; omega⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.2.2.2.2⟩⟩
    have hc : Sk.card ≤ T.card := by
      rw [← Fintype.card_coe Sk, ← Fintype.card_coe T]
      exact Fintype.card_le_of_injective emb (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) h)))
    exact (by exact_mod_cast hc : (Sk.card : ℝ) ≤ (T.card : ℝ)).trans (sqfull_monic_filter_card_le (by omega))
  have hcard : (S_II.card : ℝ) ≤ Csf ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) := by
    have hnat : S_II.card = ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
        (S_II.filter (fun F₁ => m - F₁.1.natDegree = k)).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := fun F₁ : Polynomial.degreeLT (ZMod 2) m => m - F₁.1.natDegree)
        (fun F₁ hF₁ => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hF₁).2.2.2.1, (Finset.mem_filter.mp hF₁).2.2.2.2.1⟩)]
      exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.card_eq_sum_ones])
    have hr : (S_II.card : ℝ) = ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
        ((S_II.filter (fun F₁ => m - F₁.1.natDegree = k)).card : ℝ) := by exact_mod_cast hnat
    rw [hr]
    calc _ ≤ ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
            Csf ^ 2 * (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) := Finset.sum_le_sum hfib
      _ = Csf ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) *
            ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 hKm.le
          rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k by rw [← pow_add]; congr 1; omega]; field_simp
      _ ≤ Csf ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left (sum_Icc_two_neg_pow_le_one _) (by positivity)
      _ = _ := mul_one _
  calc (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_II, |(S F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (S_II.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _F₁ ∈ S_II, (2 : ℝ) ^ m := Finset.sum_le_sum (fun F₁ hF₁ => by
              exact_mod_cast htriv F₁.1 (Finset.mem_filter.mp hF₁).2.1)
          _ = (2 : ℝ) ^ m * (S_II.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (Csf ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
    _ = Csf ^ 2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) := by
        rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]; field_simp
    _ ≤ Csf ^ 2 * (64 / (m : ℝ)) := mul_le_mul_of_nonneg_left h2hs (by positivity)
    _ = 64 * Csf ^ 2 / (m : ℝ) := by ring

private lemma even_l1_case_i {m : ℕ} {h₀ : (ZMod 2)[X]} (P : (ZMod 2)[X] → Prop) (S : (ZMod 2)[X] → ℤ)
    (hm : 16 ≤ m) (hKm : Char2Chowla.Part19b.K0 m < m)
    (hC1 : 2 * Char2Chowla.Part19b.K0 m + h₀.natDegree ≤ m)
    (hC4 : 2 * (Char2Chowla.Part19b.K0 m + Char2Chowla.Part19b.j0 m + 1) ≤ m)
    (h2j : (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹)
    (hvdc : ∀ F₁ : (ZMod 2)[X], P F₁ → F₁ ≠ 0 → 1 ≤ F₁.natDegree → F₁.natDegree < m →
      m + h₀.natDegree ≤ 2 * F₁.natDegree →
      ∀ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter (fun Q => ¬ (Q ∣ h₀)),
        (m + 1) / 2 ≤ (∏ Q ∈ S_b, Q).natDegree →
        |(S F₁ : ℝ)| ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
          ((2 : ℝ) ^ (-(((m - F₁.natDegree + (F₁.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) / 2)) +
           (2 : ℝ) ^ (-(((m - 2 * (F₁.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) / 2)))) :
    let S_i := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun Q => ¬ (Q ∣ h₀)),
        Char2Chowla.Part19b.j0 m ≤ F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree ∧
        F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree ≤ Char2Chowla.Part19b.Lambda m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_i, |(S F₁.1 : ℝ)| ≤ 64 / (m : ℝ) := by
  intro S_i
  have hpt : ∀ F₁ ∈ S_i, |(S F₁.1 : ℝ)| ≤
      4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) := by
    intro F₁ hF₁
    obtain ⟨hPF, hF₁0, hk1, hkK, S_b, hSb, hlo, hhi⟩ := (Finset.mem_filter.mp hF₁).2
    have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
    have hdb_ge : (m + 1) / 2 ≤ (∏ Q ∈ S_b, Q).natDegree := by dsimp only [Char2Chowla.Part19b.Lambda] at hhi; omega
    have hv := hvdc F₁.1 hPF hF₁0 (by omega) hF₁lt (by omega) S_b hSb hdb_ge
    have h24_5 : (24 : ℝ) ^ ((S_b.card : ℝ) / 2) ≤ (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
      have hcard_le : S_b.card ≤ (Char2Chowla.Part17a.irredSupp F₁.1).card :=
        Finset.card_le_card (fun Q hQ =>
          (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hSb hQ)).1).1)
      have hsqrt : (24 : ℝ) ^ ((S_b.card : ℝ) / 2) ≤ (5 : ℝ) ^ S_b.card := by
        rw [show (S_b.card : ℝ) / 2 = (1 / 2 : ℝ) * (S_b.card : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24), Real.rpow_natCast]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have hsq : ((24 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 24 := by
          rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ (1 / 2 : ℝ) by positivity]
      exact hsqrt.trans (pow_le_pow_right₀ (by norm_num) hcard_le)
    have he1 : (2 : ℝ) ^ (-(((m - F₁.1.natDegree + (F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (Char2Chowla.Part19b.j0 m : ℝ) ≤
            ((m - F₁.1.natDegree + (F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Char2Chowla.Part19b.j0 m ≤ m - F₁.1.natDegree + (F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree))
        linarith)
    have he2 : (2 : ℝ) ^ (-(((m - 2 * (F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (Char2Chowla.Part19b.j0 m : ℝ) ≤ ((m - 2 * (F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) := by
          dsimp only [Char2Chowla.Part19b.Lambda] at hhi
          exact_mod_cast (by omega : Char2Chowla.Part19b.j0 m ≤ m - 2 * (F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree))
        linarith)
    calc |(S F₁.1 : ℝ)|
        ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
            ((2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) + (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
          hv.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
      _ ≤ 4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) := by
          rw [← two_mul]
          calc _ ≤ 2 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m *
                (2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h24_5 (by norm_num)) (by positivity)) (by positivity)
            _ = _ := by ring
  have hfiber : (∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
      ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), (2 : ℝ) ^ (m - k) * ((m + 4 : ℕ) : ℝ) ^ 4 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun F₁ : Polynomial.degreeLT (ZMod 2) m => m - F₁.1.natDegree)
      (t := Finset.Icc 1 (Char2Chowla.Part19b.K0 m))
      (fun F₁ hF₁ => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hF₁).2.2.2.1, (Finset.mem_filter.mp hF₁).2.2.2.2.1⟩)]
    refine Finset.sum_le_sum (fun k hk => ?_)
    set Sk := S_i.filter (fun F₁ => m - F₁.1.natDegree = k)
    let emb : {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ Sk} → Char2Chowla.Part16.MonicDeg (m - k) :=
      fun x => ⟨x.1.1, Char2Chowla.Part17a.monic_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.2.1, by
        have hlt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT x.1.2 (by omega)
        have hkeq := (Finset.mem_filter.mp x.2).2; omega⟩
    have hsum_eq : (∑ F₁ ∈ Sk, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
        ∑ F : Char2Chowla.Part16.MonicDeg (m - k), (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card := by
      rw [← Finset.sum_coe_sort Sk, ← Finset.sum_image (f := fun F : Char2Chowla.Part16.MonicDeg (m - k) =>
        (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card) (g := emb)
        (fun a _ b _ h => Subtype.ext (Subtype.ext (congrArg (fun x : Char2Chowla.Part16.MonicDeg (m - k) => x.1) h)))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have hdm : (∑ F : Char2Chowla.Part16.MonicDeg (m - k), (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card) ≤
        (2 : ℝ) ^ (m - k) * (Nat.choose (m - k + 4) (m - k) : ℝ) := by
      exact_mod_cast Char2Chowla.Part19b1.sum_five_pow_omega_monicDeg (m - k)
    have hch : (Nat.choose (m - k + 4) (m - k) : ℝ) ≤ ((m + 4 : ℕ) : ℝ) ^ 4 :=
      (choose_add_four_le (m - k)).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : m - k + 4 ≤ m + 4)) 4)
    exact hsum_eq.trans (hdm.trans (mul_le_mul_of_nonneg_left hch (by positivity)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : ((m + 4 : ℕ) : ℝ) ^ 4 ≤ 16 * (m : ℝ) ^ 4 := by
    calc ((m + 4 : ℕ) : ℝ) ^ 4 ≤ (2 * (m : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m + 4 ≤ 2 * m)) 4
      _ = 16 * (m : ℝ) ^ 4 := by ring
  calc (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_i, |(S F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_i,
          (4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) * (1 / (2 : ℝ) ^ m) *
          ∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
        have hpull : (∑ F₁ ∈ S_i, 4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) =
            (4 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) *
              ∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hpull, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]; field_simp
    _ ≤ 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) * ((m + 4 : ℕ) : ℝ) ^ 4 *
          ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹ := by
        have hsum2 : (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
            (2 : ℝ) ^ (m - k) * ((m + 4 : ℕ) : ℝ) ^ 4 =
            ((m + 4 : ℕ) : ℝ) ^ 4 * ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 hKm.le
          rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k by rw [← pow_add]; congr 1; omega]; field_simp
        calc _ ≤ 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) * ((1 / (2 : ℝ) ^ m) *
                ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), (2 : ℝ) ^ (m - k) * ((m + 4 : ℕ) : ℝ) ^ 4) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hfiber (by positivity)
          _ = _ := by rw [hsum2]; ring
    _ ≤ 4 * ((m : ℝ) ^ (6 : ℕ))⁻¹ * (16 * (m : ℝ) ^ 4) * 1 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2j (by norm_num)) hm4
          (by positivity) (by positivity)) (sum_Icc_two_neg_pow_le_one _)
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ ≤ 64 / (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [show (m : ℝ) ^ (6 : ℕ) = (m : ℝ) ^ 4 * (m : ℝ) * (m : ℝ) by ring]
        field_simp; nlinarith [pow_pos hm_pos 4]

private lemma even_l1_case_iia_stratum_card {m k i : ℕ} {h₀ : (ZMod 2)[X]} (P : (ZMod 2)[X] → Prop)
    (hm : 16 ≤ m) (hkK : k ≤ Char2Chowla.Part19b.K0 m) (hilt : i < Char2Chowla.Part19b.j0 m)
    (hC4 : 2 * (Char2Chowla.Part19b.K0 m + Char2Chowla.Part19b.j0 m + 1) ≤ m) :
    let strat := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = k ∧
      ∃ R Q : (ZMod 2)[X], F₁.1 = R * Q ∧ R.Monic ∧
        Q ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun D => ¬ (D ∣ h₀)) ∧
        R.natDegree = i)
    (strat.card : ℝ) ≤ (2 : ℝ) ^ (m - k) / ((m : ℝ) / 2) := by
  intro strat
  set d := m - k
  set Target := Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset (d - i)
  let f : Polynomial.degreeLT (ZMod 2) m → (ZMod 2)[X] × (ZMod 2)[X] := fun F₁ =>
    if h : ∃ R Q : (ZMod 2)[X], F₁.1 = R * Q ∧ R.Monic ∧
        Q ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun D => ¬ (D ∣ h₀)) ∧
        R.natDegree = i then (Classical.choose h, Classical.choose (Classical.choose_spec h)) else (0, 0)
  have hmaps : ∀ F₁ ∈ strat, f F₁ ∈ Target := by
    intro F₁ hF₁
    have hEx := (Finset.mem_filter.mp hF₁).2.2.2.2; have hkeq := (Finset.mem_filter.mp hF₁).2.2.2.1
    have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
    dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
    set R' := Classical.choose hEx
    set Q' := Classical.choose (Classical.choose_spec hEx)
    obtain ⟨hRQ, hRm, hQG, hRd⟩ := Classical.choose_spec (Classical.choose_spec hEx)
    have hQp := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hQG).1
    have hQd : Q'.natDegree = d - i := by
      have h1 := congrArg Polynomial.natDegree hRQ
      rw [Polynomial.natDegree_mul hRm.ne_zero hQp.ne_zero] at h1
      change F₁.1.natDegree = R'.natDegree + Q'.natDegree at h1
      change R'.natDegree = i at hRd
      omega
    exact Finset.mem_product.mpr ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRd⟩,
      Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hQp.irreducible, hQd⟩⟩
  have hinj : ((strat : Set _)).InjOn f := by
    intro F₁ hF₁ F₂ hF₂ hEq
    have hEx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2.2.2.2
    have hEx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2.2.2.2
    dsimp only [f] at hEq
    rw [dite_eq_left_of_eq_true (eq_true hEx1), dite_eq_left_of_eq_true (eq_true hEx2)] at hEq
    have hmul := congrArg (fun p : (ZMod 2)[X] × (ZMod 2)[X] => p.1 * p.2) hEq
    exact Subtype.ext (by
      rw [(Classical.choose_spec (Classical.choose_spec hEx1)).1,
        (Classical.choose_spec (Classical.choose_spec hEx2)).1]; exact hmul)
  have hc : strat.card ≤ 2 ^ i * Char2Chowla.Part17a.I2 (d - i) :=
    (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
      (by rw [Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl)
  have hI := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ d - i); rw [Real.rpow_natCast] at hI
  have hdi_ge : (m : ℝ) / 2 ≤ ((d - i : ℕ) : ℝ) := by
    have : (m : ℝ) ≤ 2 * ((d - i : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (d - i))
    linarith
  have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hI' : (Char2Chowla.Part17a.I2 (d - i) : ℝ) ≤ (2 : ℝ) ^ (d - i) / ((m : ℝ) / 2) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) / 2)).mpr (by
      calc (Char2Chowla.Part17a.I2 (d - i) : ℝ) * ((m : ℝ) / 2)
          ≤ ((d - i : ℕ) : ℝ) * (Char2Chowla.Part17a.I2 (d - i) : ℝ) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdi_ge (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (d - i) := hI)
  calc (strat.card : ℝ) ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 (d - i) : ℝ) := by exact_mod_cast hc
    _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ (d - i) / ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left hI' (by positivity)
    _ = (2 : ℝ) ^ d / ((m : ℝ) / 2) := by rw [← mul_div_assoc, ← pow_add]; congr 2; omega

private lemma even_l1_case_iia {m : ℕ} {h₀ : (ZMod 2)[X]} (P : (ZMod 2)[X] → Prop) (S : (ZMod 2)[X] → ℤ)
    (hm : 16 ≤ m) (hKm : Char2Chowla.Part19b.K0 m < m)
    (hC1 : 2 * Char2Chowla.Part19b.K0 m + h₀.natDegree ≤ m)
    (hC4 : 2 * (Char2Chowla.Part19b.K0 m + Char2Chowla.Part19b.j0 m + 1) ≤ m)
    (hj3 : Char2Chowla.Part19b.j0 m ≤ m / 3)
    (hvdc : ∀ F₁ : (ZMod 2)[X], P F₁ → F₁ ≠ 0 → 1 ≤ F₁.natDegree → F₁.natDegree < m →
      m + h₀.natDegree ≤ 2 * F₁.natDegree →
      ∀ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter (fun Q => ¬ (Q ∣ h₀)),
        (m + 1) / 2 ≤ (∏ Q ∈ S_b, Q).natDegree →
        |(S F₁ : ℝ)| ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
          ((2 : ℝ) ^ (-(((m - F₁.natDegree + (F₁.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) / 2)) +
           (2 : ℝ) ^ (-(((m - 2 * (F₁.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) / 2)))) :
    let S_iia := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ R Q : (ZMod 2)[X], F₁.1 = R * Q ∧ R.Monic ∧
        Q ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun D => ¬ (D ∣ h₀)) ∧
        R.natDegree < Char2Chowla.Part19b.j0 m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iia, |(S F₁.1 : ℝ)| ≤
      40 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by
  intro S_iia
  set pairs := Finset.Icc 1 (Char2Chowla.Part19b.K0 m) ×ˢ Finset.range (Char2Chowla.Part19b.j0 m)
  let stratum : ℕ × ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun ki =>
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = ki.1 ∧
      ∃ R Q : (ZMod 2)[X], F₁.1 = R * Q ∧ R.Monic ∧
        Q ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun D => ¬ (D ∣ h₀)) ∧
        R.natDegree = ki.2)
  have hstratum : ∀ ki ∈ pairs,
      (∑ F₁ ∈ stratum ki, |(S F₁.1 : ℝ)|) ≤
        ((2 : ℝ) ^ (m - ki.1) / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(ki.2 : ℝ) / 2)) := by
    rintro ⟨k, i⟩ hki
    have hk1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hki).1).1
    have hkK := (Finset.mem_Icc.mp (Finset.mem_product.mp hki).1).2
    have hilt := Finset.mem_range.mp (Finset.mem_product.mp hki).2
    set d := m - k
    have hpt : ∀ F₁ ∈ stratum (k, i), |(S F₁.1 : ℝ)| ≤ 20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
      intro F₁ hF₁
      obtain ⟨hPF, hF₁0, hkeq, R, Q, hRQ, hRm, hQG, hRdeg⟩ := (Finset.mem_filter.mp hF₁).2
      have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
      have hQmon := Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hQG).1).ne_zero
      have hQdeg : Q.natDegree = d - i := by
        have := congrArg Polynomial.natDegree hRQ
        rw [Polynomial.natDegree_mul hRm.ne_zero hQmon.ne_zero, hRdeg] at this; omega
      have hv := hvdc F₁.1 hPF hF₁0 (by omega) hF₁lt (by omega) {Q} (Finset.singleton_subset_iff.mpr hQG)
        (by rw [Finset.prod_singleton, hQdeg]; omega)
      rw [Finset.prod_singleton, Finset.card_singleton, hQdeg, show F₁.1.natDegree - (d - i) = i by omega] at hv
      have he1 : (2 : ℝ) ^ (-(((m - F₁.1.natDegree + i : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ ((m - F₁.1.natDegree + i : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ m - F₁.1.natDegree + i)
          linarith)
      have he2 : (2 : ℝ) ^ (-(((m - 2 * i : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ ((m - 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ m - 2 * i)
          linarith)
      have h4sqrt : 4 * (24 : ℝ) ^ ((1 : ℝ) / 2) ≤ 20 := by
        have hsq : ((24 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 24 := by
          rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
      calc |(S F₁.1 : ℝ)|
          ≤ 2 * (24 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ m * ((2 : ℝ) ^ (-(i : ℝ) / 2) + (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
            hv.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
        _ = (4 * (24 : ℝ) ^ ((1 : ℝ) / 2)) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2) := by push_cast; ring
        _ ≤ 20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4sqrt (by positivity)) (by positivity)
    have hcard : ((stratum (k, i)).card : ℝ) ≤ (2 : ℝ) ^ d / ((m : ℝ) / 2) :=
      even_l1_case_iia_stratum_card (h₀ := h₀) P hm hkK hilt hC4
    calc ∑ F₁ ∈ stratum (k, i), |(S F₁.1 : ℝ)|
        ≤ ((stratum (k, i)).card : ℝ) * (20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hcover : S_iia ⊆ pairs.biUnion stratum := by
    intro F₁ hF₁
    obtain ⟨hPF, hF₁0, hk1, hkK, R, Q, hRQ, hRm, hQG, hRlt⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨(m - F₁.1.natDegree, R.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩, Finset.mem_range.mpr hRlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPF, hF₁0, rfl, R, Q, hRQ, hRm, hQG, rfl⟩⟩
  have hsum_i : (∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have hr : ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ) / 2) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i := fun i => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    simp_rw [hr]
    refine Char2Chowla.Part17a.geom_range_sum_le (by positivity) ?_ _
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hbi : (∑ F₁ ∈ S_iia, |(S F₁.1 : ℝ)|) ≤ ∑ ki ∈ pairs, ∑ F₁ ∈ stratum ki, |(S F₁.1 : ℝ)| :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => abs_nonneg _)).trans
      (sum_biUnion_le_of_nonneg pairs stratum _ (fun _ => abs_nonneg _))
  calc (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iia, |(S F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ∑ ki ∈ pairs,
          ((2 : ℝ) ^ (m - ki.1) / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(ki.2 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hbi.trans (Finset.sum_le_sum hstratum)) (by positivity)
    _ = (40 / (m : ℝ)) * (∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹) *
          (∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2)) := by
        have hR : (40 / (m : ℝ)) * (∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹) *
            (∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2)) =
            ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
              ∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m),
                (40 / (m : ℝ)) * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
          rw [Finset.mul_sum (s := Finset.Icc 1 (Char2Chowla.Part19b.K0 m)), Finset.sum_mul]
          refine Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _)
        rw [hR, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 hKm.le
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k * (2 : ℝ) ^ m by
          rw [← pow_add, ← pow_add]; congr 1; omega]
        field_simp; ring
    _ ≤ (40 / (m : ℝ)) * 1 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (sum_Icc_two_neg_pow_le_one _) (by positivity))
          hsum_i (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = 40 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by ring

private lemma even_l1_case_iib_stratum_card {m k i r : ℕ}
    (hm : 16 ≤ m) (hLm4 : m / 4 ≤ Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m)
    (hr : Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m + 1 ≤ r) :
    let strat := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      m - F₁.1.natDegree = k ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = i ∧ P₁.natDegree = r ∧
        Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m < P₂.natDegree)
    (strat.card : ℝ) ≤ (2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2) := by
  intro strat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  by_cases hne : strat.Nonempty
  · obtain ⟨F0, hF0⟩ := hne
    obtain ⟨hk0, R0, P10, P20, hRP0, hRm0, hP10, hP20, hR0deg, hP10deg, hP20gt⟩ := (Finset.mem_filter.mp hF0).2
    have hF0lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F0.2 (by omega)
    set d := m - k
    have hdeg0 : d = i + r + P20.natDegree := by
      have := congrArg Polynomial.natDegree hRP0
      rw [Polynomial.natDegree_mul (hRm0.mul (Char2Chowla.Part17a.monic_of_ne_zero hP10.ne_zero)).ne_zero
        (Char2Chowla.Part17a.monic_of_ne_zero hP20.ne_zero).ne_zero,
        Polynomial.natDegree_mul hRm0.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hP10.ne_zero).ne_zero,
        hR0deg, hP10deg] at this; omega
    set r2 := d - i - r
    set Target := (Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset r) ×ˢ
      Char2Chowla.Part17a.monicIrredFinset r2
    let f : Polynomial.degreeLT (ZMod 2) m → ((ZMod 2)[X] × (ZMod 2)[X]) × (ZMod 2)[X] := fun F₁ =>
      if h : ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
          Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = i ∧ P₁.natDegree = r ∧
          Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m < P₂.natDegree then
        ((Classical.choose h, Classical.choose (Classical.choose_spec h)),
         Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
      else ((0, 0), 0)
    have hmaps : ∀ F₁ ∈ strat, f F₁ ∈ Target := by
      intro F₁ hF₁
      have hEx := (Finset.mem_filter.mp hF₁).2.2; have hkeq := (Finset.mem_filter.mp hF₁).2.1
      have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
      set R' := Classical.choose hEx
      set P1' := Classical.choose (Classical.choose_spec hEx)
      set P2' := Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))
      obtain ⟨hRP, hRm, hP1, hP2, hRd, hP1d, _⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
      have hP2d : P2'.natDegree = r2 := by
        have h1 := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul (hRm.mul (Char2Chowla.Part17a.monic_of_ne_zero hP1.ne_zero)).ne_zero
          (Char2Chowla.Part17a.monic_of_ne_zero hP2.ne_zero).ne_zero,
          Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hP1.ne_zero).ne_zero] at h1
        change F₁.1.natDegree = R'.natDegree + P1'.natDegree + P2'.natDegree at h1
        change R'.natDegree = i at hRd
        change P1'.natDegree = r at hP1d
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRd⟩,
         Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP1, hP1d⟩⟩,
        Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP2, hP2d⟩⟩
    have hinj : ((strat : Set _)).InjOn f := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hEx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2.2
      have hEx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2.2
      dsimp only [f] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hEx1), dite_eq_left_of_eq_true (eq_true hEx2)] at hEq
      have hmul := congrArg (fun p : ((ZMod 2)[X] × (ZMod 2)[X]) × (ZMod 2)[X] => p.1.1 * p.1.2 * p.2) hEq
      exact Subtype.ext (by
        rw [(Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx1))).1,
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx2))).1]; exact hmul)
    have hc : strat.card ≤ 2 ^ i * Char2Chowla.Part17a.I2 r * Char2Chowla.Part17a.I2 r2 :=
      (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
        (by rw [Finset.card_product, Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl)
    have hI_bound : ∀ t : ℕ, m / 4 < t → (Char2Chowla.Part17a.I2 t : ℝ) ≤ (2 : ℝ) ^ t * (4 / (m : ℝ)) := by
      intro t ht; have h := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ t); rw [Real.rpow_natCast] at h
      have ht_ge : (m : ℝ) / 4 ≤ (t : ℝ) := by
        have : (m : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * t)
        linarith
      rw [show (2 : ℝ) ^ t * (4 / (m : ℝ)) = (2 : ℝ) ^ t / ((m : ℝ) / 4) by field_simp]
      exact (le_div_iff₀ (by positivity)).mpr (by
        calc (Char2Chowla.Part17a.I2 t : ℝ) * ((m : ℝ) / 4) ≤ (t : ℝ) * (Char2Chowla.Part17a.I2 t : ℝ) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right ht_ge (Nat.cast_nonneg _)
          _ ≤ (2 : ℝ) ^ t := h)
    calc (strat.card : ℝ)
        ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 r : ℝ) * (Char2Chowla.Part17a.I2 r2 : ℝ) := by exact_mod_cast hc
      _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ r * (4 / (m : ℝ))) * ((2 : ℝ) ^ r2 * (4 / (m : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hI_bound r (by omega)) (by positivity))
            (hI_bound r2 (by omega)) (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ d * (16 / (m : ℝ) ^ 2) := by
          have hd' : (2 : ℝ) ^ i * (2 : ℝ) ^ r * (2 : ℝ) ^ r2 = (2 : ℝ) ^ d := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc _ = ((2 : ℝ) ^ i * (2 : ℝ) ^ r * (2 : ℝ) ^ r2) * (16 / (m : ℝ) ^ 2) := by ring
            _ = _ := by rw [hd']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma even_l1_case_iib {m : ℕ} (P : (ZMod 2)[X] → Prop) (S : (ZMod 2)[X] → ℤ)
    (hm : 16 ≤ m) (hKm : Char2Chowla.Part19b.K0 m < m)
    (hLm4 : m / 4 ≤ Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m)
    (hprod : (Char2Chowla.Part19b.j0 m : ℝ) *
        (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2) ≤
      40000 * (m : ℝ) ^ (1 / 2 : ℝ))
    (htriv : ∀ F₁ : (ZMod 2)[X], P F₁ → |S F₁| ≤ (2 : ℤ) ^ m) :
    let S_iib := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < Char2Chowla.Part19b.j0 m ∧
        Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m < P₁.natDegree ∧
        Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m < P₂.natDegree ∧
        P₁.natDegree ≤ F₁.1.natDegree - Char2Chowla.Part19b.Lambda m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iib, |(S F₁.1 : ℝ)| ≤ 640000 / (m : ℝ) := by
  intro S_iib
  set rSet := Finset.Icc (Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m + 1)
    (m - Char2Chowla.Part19b.Lambda m)
  set triples := (Finset.Icc 1 (Char2Chowla.Part19b.K0 m) ×ˢ Finset.range (Char2Chowla.Part19b.j0 m)) ×ˢ rSet
  let strat : (ℕ × ℕ) × ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun kir =>
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      m - F₁.1.natDegree = kir.1.1 ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = kir.1.2 ∧ P₁.natDegree = kir.2 ∧
        Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m < P₂.natDegree)
  have hcover : S_iib ⊆ triples.biUnion strat := by
    intro F₁ hF₁
    obtain ⟨_, _, hk1, hkK, R, P₁, P₂, hRP, hRm, hP1, hP2, hRlt, hP1gt, hP2gt, hP1le⟩ := (Finset.mem_filter.mp hF₁).2
    have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
    exact Finset.mem_biUnion.mpr ⟨((m - F₁.1.natDegree, R.natDegree), P₁.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩,
        Finset.mem_range.mpr hRlt⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, R, P₁, P₂, hRP, hRm, hP1, hP2, rfl, rfl, hP2gt⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hrSet_card : (rSet.card : ℝ) ≤
      2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2 := by
    have hc : rSet.card ≤ 2 * Char2Chowla.Part19b.K0 m + 3 * Char2Chowla.Part19b.j0 m + 2 := by
      dsimp only [rSet, Char2Chowla.Part19b.Lambda]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  have hbi : (∑ F₁ ∈ S_iib, |(S F₁.1 : ℝ)|) ≤ (2 : ℝ) ^ m * ∑ kir ∈ triples, ((strat kir).card : ℝ) := by
    calc _ ≤ ∑ _F₁ ∈ S_iib, (2 : ℝ) ^ m := Finset.sum_le_sum (fun F₁ hF₁ => by
          exact_mod_cast htriv F₁.1 (Finset.mem_filter.mp hF₁).2.1)
      _ = (2 : ℝ) ^ m * (S_iib.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le) (by positivity)
  calc (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iib, |(S F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * ∑ kir ∈ triples, (2 : ℝ) ^ (m - kir.1.1) * (16 / (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbi.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun ⟨⟨k, i⟩, r⟩ hkir =>
            even_l1_case_iib_stratum_card hm hLm4 (Finset.mem_Icc.mp (Finset.mem_product.mp hkir).2).1))
          (by positivity))) (by positivity)
    _ = (16 / (m : ℝ) ^ 2) * (Char2Chowla.Part19b.j0 m : ℝ) * (rSet.card : ℝ) *
          ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹ := by
        rw [Finset.sum_product, Finset.sum_product]
        have hinner : ∀ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
            (∑ _i ∈ Finset.range (Char2Chowla.Part19b.j0 m), ∑ _r ∈ rSet, (2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2)) =
              (Char2Chowla.Part19b.j0 m : ℝ) * (rSet.card : ℝ) * ((2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2)) :=
          fun k _ => by simp [mul_assoc]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        have hpull : (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m *
            ((Char2Chowla.Part19b.j0 m : ℝ) * (rSet.card : ℝ) *
              ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), (2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2))) =
            ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
              (16 / (m : ℝ) ^ 2) * (Char2Chowla.Part19b.j0 m : ℝ) * (rSet.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 hKm.le
          rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k by
            rw [← pow_add, ← pow_add]; congr 1; omega]; field_simp
        rw [← Finset.mul_sum] at hpull; exact hpull
    _ ≤ (16 / (m : ℝ) ^ 2) * ((Char2Chowla.Part19b.j0 m : ℝ) *
          (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2)) * 1 := by
        have h1 : (16 / (m : ℝ) ^ 2) * (Char2Chowla.Part19b.j0 m : ℝ) * (rSet.card : ℝ) ≤
            (16 / (m : ℝ) ^ 2) * ((Char2Chowla.Part19b.j0 m : ℝ) *
              (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrSet_card (by positivity)) (by positivity)
        exact mul_le_mul h1 (sum_Icc_two_neg_pow_le_one _)
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ ≤ (16 / (m : ℝ) ^ 2) * (40000 * (m : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 640000 / (m : ℝ) := by
        have hsqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        rw [show (16 / (m : ℝ) ^ 2) * (40000 * (m : ℝ) ^ (1 / 2 : ℝ)) =
          640000 * (m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * (m : ℝ)) by ring,
          div_le_div_iff₀ (mul_pos hm_pos hm_pos) hm_pos]
        nlinarith

/-- **Abstract even-degree `L¹` fibre assembly at exponent `1` (all `m ≥ 1`, NO `ε`)**. -/
theorem even_fibre_l1_assembly_expOne
    {h₀ : (ZMod 2)[X]} (hh₀ : h₀ ≠ 0)
    (P : (ZMod 2)[X] → Prop) (S : ℕ → (ZMod 2)[X] → ℤ)
    (hzero : ∀ m, 1 ≤ m → P 0 → S m 0 = 0)
    (htriv : ∀ m, 1 ≤ m → ∀ F₁ : (ZMod 2)[X], P F₁ → |S m F₁| ≤ (2 : ℤ) ^ m)
    (hvdc : ∀ m, 1 ≤ m → ∀ F₁ : (ZMod 2)[X], P F₁ → F₁ ≠ 0 → 1 ≤ F₁.natDegree → F₁.natDegree < m →
      m + h₀.natDegree ≤ 2 * F₁.natDegree →
      ∀ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter (fun Q => ¬ (Q ∣ h₀)),
        (m + 1) / 2 ≤ (∏ Q ∈ S_b, Q).natDegree →
        |(S m F₁ : ℝ)| ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
          ((2 : ℝ) ^ (-(((m - F₁.natDegree + (F₁.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) / 2)) +
           (2 : ℝ) ^ (-(((m - 2 * (F₁.natDegree - (∏ Q ∈ S_b, Q).natDegree) : ℕ) : ℝ) / 2)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1),
          |(S m F₁.1 : ℝ)| ≤ C / (m : ℝ) := by
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hCsf_pos : 0 < Csf := csf_pos
  set C0 : ℝ := 1 + 64 * Csf ^ 2 + 64 + 40 * Csf + 640000
  obtain ⟨M₀, hM₀_ge, hparams⟩ := param_inequalities_all h₀
  refine ⟨max C0 (M₀ : ℝ), lt_of_lt_of_le (by positivity : 0 < C0) (le_max_left _ _), fun m hm1 => ?_⟩
  by_cases hmM : M₀ ≤ m
  · obtain ⟨_, hKm, _, hC1, hC2, hC3, hC4, hC5, hj3, hLm4, hLm, hhs_lt, _, _, _, _, _, _, h2K, h2j, h2hs, hprod⟩ :=
      hparams m hmM
    have hm16 : 16 ≤ m := by omega
    set S_I := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - Char2Chowla.Part19b.K0 m)
    set S_II := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
        Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    set S_i := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun Q => ¬ (Q ∣ h₀)),
        Char2Chowla.Part19b.j0 m ≤ F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree ∧
        F₁.1.natDegree - (∏ Q ∈ S_b, Q).natDegree ≤ Char2Chowla.Part19b.Lambda m)
    set S_iia := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ R Q : (ZMod 2)[X], F₁.1 = R * Q ∧ R.Monic ∧
        Q ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun D => ¬ (D ∣ h₀)) ∧
        R.natDegree < Char2Chowla.Part19b.j0 m)
    set S_iib := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      P F₁.1 ∧ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < Char2Chowla.Part19b.j0 m ∧
        Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m < P₁.natDegree ∧
        Char2Chowla.Part19b.Lambda m - Char2Chowla.Part19b.j0 m < P₂.natDegree ∧
        P₁.natDegree ≤ F₁.1.natDegree - Char2Chowla.Part19b.Lambda m)
    have hcover : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1)).filter
        (fun F₁ => F₁.1 ≠ 0) ⊆ S_I ∪ S_II ∪ S_i ∪ S_iia ∪ S_iib := by
      intro F₁ hF₁
      have hPF := (Finset.mem_filter.mp (Finset.mem_filter.mp hF₁).1).2
      have hF₁0 := (Finset.mem_filter.mp hF₁).2
      have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 hm1
      by_cases hI : F₁.1.natDegree < m - Char2Chowla.Part19b.K0 m
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPF, hF₁0, hI⟩))))
      · have hk1 : 1 ≤ m - F₁.1.natDegree := by omega
        have hkK : m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m := by omega
        by_cases hII : Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPF, hF₁0, hk1, hkK, hII⟩))))
        · rcases Char2Chowla.Part19b.good_fibre_trichotomy hF₁0 hh₀ hF₁lt hkK (Nat.le_of_not_lt hII) hC2 hC3 hC5 hLm with
            ⟨S_b, hSb, hlo, hhi⟩ | ⟨R, Q, hRQ, hRm, hQG, hRlt⟩ |
            ⟨R, P₁, P₂, hRP, hRm, hP1G, hP2G, hRlt, hP1gt, hP2gt, hP1le⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPF, hF₁0, hk1, hkK, S_b, hSb, hlo, hhi⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPF, hF₁0, hk1, hkK, R, Q, hRQ, hRm, hQG, hRlt⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPF, hF₁0, hk1, hkK, R, P₁, P₂,
              hRP, hRm, (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP1G).1).irreducible,
              (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP2G).1).irreducible,
              hRlt, hP1gt, hP2gt, hP1le⟩)
    have hsplit : (∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1),
        |(S m F₁.1 : ℝ)|) ≤
        (∑ F₁ ∈ S_I, |(S m F₁.1 : ℝ)|) + (∑ F₁ ∈ S_II, |(S m F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_i, |(S m F₁.1 : ℝ)|) + (∑ F₁ ∈ S_iia, |(S m F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_iib, |(S m F₁.1 : ℝ)|) := by
      have hfilt : (∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1),
          |(S m F₁.1 : ℝ)|) =
          ∑ F₁ ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1)).filter
            (fun F₁ => F₁.1 ≠ 0), |(S m F₁.1 : ℝ)| := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 ≠ 0)]
        have hz : (∑ F₁ ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1)).filter
            (fun F₁ => ¬ F₁.1 ≠ 0), |(S m F₁.1 : ℝ)|) = 0 :=
          Finset.sum_eq_zero (fun F₁ hF₁ => by
            have h0 : F₁.1 = 0 := not_not.mp (Finset.mem_filter.mp hF₁).2
            have hPF := (Finset.mem_filter.mp (Finset.mem_filter.mp hF₁).1).2
            rw [h0] at hPF ⊢; rw [hzero m hm1 hPF, Int.cast_zero, abs_zero])
        rw [hz, add_zero]
      rw [hfilt]
      have hU := Finset.sum_le_sum_of_subset_of_nonneg (f := fun F₁ : Polynomial.degreeLT (ZMod 2) m => |(S m F₁.1 : ℝ)|)
        hcover (fun _ _ _ => abs_nonneg _)
      have hle : ∀ A B : Finset (Polynomial.degreeLT (ZMod 2) m),
          (∑ F₁ ∈ A ∪ B, |(S m F₁.1 : ℝ)|) ≤ (∑ F₁ ∈ A, |(S m F₁.1 : ℝ)|) + ∑ F₁ ∈ B, |(S m F₁.1 : ℝ)| :=
        fun A B => sum_union_le_of_nonneg A B _ (fun _ => abs_nonneg _)
      linarith [hle (S_I ∪ S_II ∪ S_i ∪ S_iia) S_iib, hle (S_I ∪ S_II ∪ S_i) S_iia, hle (S_I ∪ S_II) S_i, hle S_I S_II]
    have hR1 := even_l1_region_I P (S m) hKm (htriv m hm1) h2K
    have hR2 := even_l1_region_II P (S m) hm16 hKm hhs_lt (htriv m hm1) h2hs
    have hRi := even_l1_case_i (h₀ := h₀) P (S m) hm16 hKm hC1 hC4 h2j (hvdc m hm1)
    have hRiia := even_l1_case_iia (h₀ := h₀) P (S m) hm16 hKm hC1 hC4 hj3 (hvdc m hm1)
    have hRiib := even_l1_case_iib P (S m) hm16 hKm hLm4 hprod (htriv m hm1)
    have hC0 : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1),
          |(S m F₁.1 : ℝ)| ≤ C0 / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsplit (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m))
      have : C0 / (m : ℝ) = 1 / (m : ℝ) + 64 * Csf ^ 2 / (m : ℝ) + 64 / (m : ℝ) +
          40 * Csf / (m : ℝ) + 640000 / (m : ℝ) := by dsimp only [C0]; ring
      linarith
    exact hC0.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : m ≤ M₀)
    have htriv_sum : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1),
          |(S m F₁.1 : ℝ)| ≤ 1 := by
      have hcard : (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1)).card : ℝ) ≤
          (2 : ℝ) ^ m := by
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (by rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2])
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1),
                    (2 : ℝ) ^ m := Finset.sum_le_sum (fun F₁ hF₁ => by
                  exact_mod_cast htriv m hm1 F₁.1 (Finset.mem_filter.mp hF₁).2)
              _ = (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => P F₁.1)).card : ℝ) *
                    (2 : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 := by rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]; field_simp
    calc _ ≤ 1 := htriv_sum
      _ ≤ (M₀ : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hm_le
      _ ≤ max C0 (M₀ : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le

/-- **Case A `L¹` fibre bound for all `m ≥ 1` (NO `ε`)**:
`(1 / 2^(2m)) ∑_{F₁ ∈ degreeLT m} |S_even(F₁; m)| ≤ C / m`. -/
theorem caseA_even_fibre_l1_expOne_all_pos (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| ≤
        C / (m : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := even_fibre_l1_assembly_expOne hh₀ (fun _ => True)
    (fun m F₁ => Char2Chowla.Part19b1.fibreSum m h₀ F₁)
    (fun m hm _ => by
      unfold Char2Chowla.Part19b1.fibreSum
      refine Finset.sum_eq_zero (fun F₀ _ => ?_)
      rw [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      have hnsq : ¬ Squarefree (F₀.1 ^ 2) := fun hsq => by
        have hdeg0 : F₀.1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (hsq F₀.1 (by rw [sq]))
        rw [F₀.2.2] at hdeg0; omega
      rw [Char2Chowla.Part5.mu_of_not_squarefree _ hnsq, zero_mul])
    (fun m _ F₁ _ => Char2Chowla.Part19b1.abs_fibreSum_le_pow m h₀ F₁)
    (fun m hm F₁ _ hF₁0 hd1 hdm hmh S_b hSb hdb =>
      Char2Chowla.Part19b1.proposition_3_fibre_vdc hm hF₁0 hd1 hdm hmh S_b hSb hdb)
  refine ⟨C, hC, fun m hm => ?_⟩
  simpa using hbound m hm

/-- **Corollary `cor:restricted-L1` (even-restricted full-fibre `L¹` bound, all `m ≥ 1`, NO `ε`)**:
`(1 / 2^(2m - 1)) ∑_{F₁ ∈ degreeLT m, ¬(X ∣ F₁)} |S_{even, a₀}(F₁; m)| ≤ C / m`. -/
theorem corollary_restricted_even_l1_expOne (a₀ : ZMod 2) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ (2 * m - 1)) *
        ∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => ¬ (Polynomial.X ∣ F₁.1)),
          |(Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
        C / (m : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := even_fibre_l1_assembly_expOne hh₀ (fun F₁ => ¬ (Polynomial.X ∣ F₁))
    (fun m F₁ => Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁)
    (fun _ _ h0 => absurd (dvd_zero Polynomial.X) h0)
    (fun m hm F₁ _ => (Char2Chowla.Part21a1.abs_evenResFibreSum_le_pow a₀ hm h₀ F₁).trans
      (pow_le_pow_right₀ (by decide) (by omega)))
    (fun m hm F₁ hXnotF hF₁0 hd1 hdm hmh S_b hSb hdb => by
      have hXnotSb : ∀ Q ∈ S_b, ¬ (Polynomial.X ∣ Q) := fun Q hQ hXQ => by
        have hQp := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hSb hQ)).1
        have hQF : Q ∣ F₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos hQp hF₁0).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
            (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hSb hQ)).1).1)
        exact hXnotF (dvd_trans hXQ hQF)
      exact Char2Chowla.Part21a2.proposition_even_restricted_vdc a₀ hm hF₁0 hd1 hdm hmh S_b hSb hXnotSb hdb)
  refine ⟨2 * C, by linarith, fun m hm => ?_⟩
  have h1 := hbound m hm
  have hpow : (1 / (2 : ℝ) ^ (2 * m - 1)) = 2 * (1 / (2 : ℝ) ^ (2 * m)) := by
    rw [show (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) by
      rw [← pow_succ']; congr 1; omega]; field_simp
  rw [hpow, mul_assoc]
  have h1' : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => ¬ (Polynomial.X ∣ F₁.1)),
        |(Char2Chowla.Part21a1.evenResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤ C / (m : ℝ) := by
    convert h1 using 2
    exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
  exact (mul_le_mul_of_nonneg_left h1' (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
    (show 2 * (C / (m : ℝ)) = 2 * C / (m : ℝ) by ring)

end EvenL1Assembly

end Char2Chowla.Part21a3
