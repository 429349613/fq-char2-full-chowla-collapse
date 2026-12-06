/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part21a3RestrictedEvenL1

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 21a4: Odd-Degree `T`-Restricted Full-Fibre `L¹` Bound (`cor:restricted-L1` Odd) & Case B All-`m` Closure

This module proves:
* `corollary_restricted_odd_l1_expOne`: `(1 / 2^(2m)) ∑_{F₁ ∈ MonicDeg m, ¬(X ∣ F₁)} |S_{odd, a₀}(F₁; m)| ≤ C / m` for all `m ≥ 1`.
* `caseB_odd_fibre_l1_expOne_all_pos`: `(1 / 2^(2m + 1)) ∑_{F₁ ∈ MonicDeg m} |S_odd(F₁; m)| ≤ C / m` for all `m ≥ 1`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part21a4

open Polynomial Finset
open scoped Classical

/-! ## §3. Odd-Degree Restricted & Unrestricted `L¹` Fibre Assemblies (`cor:restricted-L1` Odd) -/

section OddL1Assembly

private lemma odd_res_case_i (a₀ : ZMod 2) {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hh₀ : h₀.natDegree ≤ m) (hj1 : 1 ≤ Char2Chowla.Part19b.j0 m)
    (h2j : (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹)
    (S_i : Finset (Char2Chowla.Part16.MonicDeg m))
    (hS_i : ∀ F₁ ∈ S_i, ¬ (Polynomial.X ∣ F₁.1) ∧
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun P => ¬ (P ∣ h₀)),
        Char2Chowla.Part19b.j0 m ≤ m - (∏ P ∈ S_b, P).natDegree ∧
        m - (∏ P ∈ S_b, P).natDegree ≤ Char2Chowla.Part20b.LambdaOdd m) :
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_i, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
      64 / (m : ℝ) := by
  have hpt : ∀ F₁ ∈ S_i, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
      4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
        (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) := by
    intro F₁ hF₁
    obtain ⟨hXnotF, S_b, hSb, hlo, hhi⟩ := hS_i F₁ hF₁
    have hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree := by dsimp only [Char2Chowla.Part20b.LambdaOdd] at hhi; omega
    have hXnotSb : ∀ P ∈ S_b, ¬ (Polynomial.X ∣ P) := fun P hP hXP => by
      have hPp := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hSb hP)).1
      have hPF : P ∣ F₁.1 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPp F₁.2.1.ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
          (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hSb hP)).1).1)
      exact hXnotF (dvd_trans hXP hPF)
    have hvdc := Char2Chowla.Part21a2.proposition_odd_restricted_vdc a₀ (by omega) F₁ hh₀ S_b hSb hXnotSb hdb_ge
    have h24_5 : (24 : ℝ) ^ ((S_b.card : ℝ) / 2) ≤ (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
      have hcard_le : S_b.card ≤ (Char2Chowla.Part17a.irredSupp F₁.1).card :=
        Finset.card_le_card (fun P hP =>
          (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hSb hP)).1).1)
      have hsqrt : (24 : ℝ) ^ ((S_b.card : ℝ) / 2) ≤ (5 : ℝ) ^ S_b.card := by
        rw [show (S_b.card : ℝ) / 2 = (1 / 2 : ℝ) * (S_b.card : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24), Real.rpow_natCast]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have hsq : ((24 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 24 := by
          rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ (1 / 2 : ℝ) by positivity]
      exact hsqrt.trans (pow_le_pow_right₀ (by norm_num) hcard_le)
    have he1 : (2 : ℝ) ^ (-(((m - (∏ P ∈ S_b, P).natDegree + 1 : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (Char2Chowla.Part19b.j0 m : ℝ) ≤ ((m - (∏ P ∈ S_b, P).natDegree + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Char2Chowla.Part19b.j0 m ≤ m - (∏ P ∈ S_b, P).natDegree + 1)
        linarith)
    have he2 : (2 : ℝ) ^ (-(((m + 1 - 2 * (m - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (Char2Chowla.Part19b.j0 m : ℝ) ≤ ((m + 1 - 2 * (m - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) := by
          dsimp only [Char2Chowla.Part20b.LambdaOdd] at hhi
          exact_mod_cast (by omega : Char2Chowla.Part19b.j0 m ≤ m + 1 - 2 * (m - (∏ P ∈ S_b, P).natDegree))
        linarith)
    calc |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|
        ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
            ((2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) + (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
          hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
      _ ≤ 4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ (m + 1) *
            (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) := by
          rw [← two_mul]
          calc _ ≤ 2 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ (m + 1) *
                (2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h24_5 (by norm_num)) (by positivity)) (by positivity)
            _ = _ := by ring
  have hsum5 : (∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
      (2 : ℝ) ^ m * ((m + 4 : ℕ) : ℝ) ^ 4 := by
    have h1 : (∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have hdm : (∑ F₁ : Char2Chowla.Part16.MonicDeg m, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
        (2 : ℝ) ^ m * (Nat.choose (m + 4) m : ℝ) := by
      exact_mod_cast Char2Chowla.Part19b1.sum_five_pow_omega_monicDeg m
    exact h1.trans (hdm.trans (mul_le_mul_of_nonneg_left (Char2Chowla.Part21a3.choose_add_four_le m) (by positivity)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : ((m + 4 : ℕ) : ℝ) ^ 4 ≤ 16 * (m : ℝ) ^ 4 := by
    calc ((m + 4 : ℕ) : ℝ) ^ 4 ≤ (2 * (m : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m + 4 ≤ 2 * m)) 4
      _ = 16 * (m : ℝ) ^ 4 := by ring
  calc (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_i, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_i,
          (4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ (m + 1) *
            (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) * (1 / (2 : ℝ) ^ m) *
          ∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
        have hpull : (∑ F₁ ∈ S_i, 4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
            (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) =
            (4 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) *
              ∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hpull, show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
        field_simp
    _ ≤ 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) * ((m + 4 : ℕ) : ℝ) ^ 4 := by
        calc _ ≤ 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) *
                ((1 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * ((m + 4 : ℕ) : ℝ) ^ 4)) := by
              rw [mul_assoc (4 * _)]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum5 (by positivity)) (by positivity)
          _ = _ := by field_simp
    _ ≤ 4 * ((m : ℝ) ^ (6 : ℕ))⁻¹ * (16 * (m : ℝ) ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2j (by norm_num)) hm4 (by positivity) (by positivity)
    _ ≤ 64 / (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [show (m : ℝ) ^ (6 : ℕ) = (m : ℝ) ^ 4 * (m : ℝ) * (m : ℝ) by ring]
        field_simp; nlinarith [pow_pos hm_pos 4]

private lemma odd_res_case_iia (a₀ : ZMod 2) {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hh₀ : h₀.natDegree ≤ m) (hj3 : Char2Chowla.Part19b.j0 m ≤ m / 3) :
    let S_iia := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ¬ (Polynomial.X ∣ F₁.1) ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun Q => ¬ (Q ∣ h₀)) ∧
        R.natDegree < Char2Chowla.Part19b.j0 m)
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iia, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
      40 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by
  intro S_iia
  let stratum : ℕ → Finset (Char2Chowla.Part16.MonicDeg m) := fun i =>
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ¬ (Polynomial.X ∣ F₁.1) ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun Q => ¬ (Q ∣ h₀)) ∧
        R.natDegree = i)
  have hstratum : ∀ i ∈ Finset.range (Char2Chowla.Part19b.j0 m),
      (∑ F₁ ∈ stratum i, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) ≤
        ((2 : ℝ) ^ m / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2)) := by
    intro i hi; have hilt := Finset.mem_range.mp hi
    have hpt : ∀ F₁ ∈ stratum i,
        |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤ 20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
      intro F₁ hF₁
      obtain ⟨hXnotF, R, P, hRP, hRm, hPG, hRdeg⟩ := (Finset.mem_filter.mp hF₁).2
      have hPp := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
      have hPdeg : P.natDegree = m - i := by
        have := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hRm.ne_zero hPp.ne_zero, F₁.2.2, hRdeg] at this; omega
      have hXnotP : ∀ Q ∈ ({P} : Finset (ZMod 2)[X]), ¬ (Polynomial.X ∣ Q) := fun Q hQ hXQ => by
        rw [Finset.mem_singleton.mp hQ] at hXQ
        exact hXnotF (dvd_trans hXQ (by rw [hRP]; exact dvd_mul_left P R))
      have hv := Char2Chowla.Part21a2.proposition_odd_restricted_vdc a₀ (by omega) F₁ hh₀ {P}
        (Finset.singleton_subset_iff.mpr hPG) hXnotP (by rw [Finset.prod_singleton, hPdeg]; omega)
      dsimp only at hv
      rw [Finset.prod_singleton, Finset.card_singleton, hPdeg, show m - (m - i) = i by omega] at hv
      have he1 : (2 : ℝ) ^ (-(((i + 1 : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      have he2 : (2 : ℝ) ^ (-(((m + 1 - 2 * i : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ ((m + 1 - 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ m + 1 - 2 * i)
          linarith)
      have h4sqrt : 4 * (24 : ℝ) ^ ((1 : ℝ) / 2) ≤ 20 := by
        have hsq : ((24 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 24 := by
          rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
      calc |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|
          ≤ 2 * (24 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
              ((2 : ℝ) ^ (-(i : ℝ) / 2) + (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
            hv.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
        _ = (4 * (24 : ℝ) ^ ((1 : ℝ) / 2)) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2) := by push_cast; ring
        _ ≤ 20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4sqrt (by positivity)) (by positivity)
    set Target := Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset (m - i)
    let f : Char2Chowla.Part16.MonicDeg m → (ZMod 2)[X] × (ZMod 2)[X] := fun F₁ =>
      if h : ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
          P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun Q => ¬ (Q ∣ h₀)) ∧
          R.natDegree = i then (Classical.choose h, Classical.choose (Classical.choose_spec h)) else (0, 0)
    have hmaps : ∀ F₁ ∈ stratum i, f F₁ ∈ Target := by
      intro F₁ hF₁; have hEx := (Finset.mem_filter.mp hF₁).2.2
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
      set R' := Classical.choose hEx
      set P' := Classical.choose (Classical.choose_spec hEx)
      obtain ⟨hRP, hRm, hPG, hRd⟩ := Classical.choose_spec (Classical.choose_spec hEx)
      have hPp := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
      have hPd : P'.natDegree = m - i := by
        have h1 := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hRm.ne_zero hPp.ne_zero, F₁.2.2] at h1
        change m = R'.natDegree + P'.natDegree at h1
        change R'.natDegree = i at hRd
        omega
      exact Finset.mem_product.mpr ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRd⟩,
        Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hPp.irreducible, hPd⟩⟩
    have hinj : ((stratum i : Set _)).InjOn f := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hEx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2.2
      have hEx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2.2
      dsimp only [f] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hEx1), dite_eq_left_of_eq_true (eq_true hEx2)] at hEq
      have hmul := congrArg (fun p : (ZMod 2)[X] × (ZMod 2)[X] => p.1 * p.2) hEq
      exact Subtype.ext (by
        rw [(Classical.choose_spec (Classical.choose_spec hEx1)).1,
          (Classical.choose_spec (Classical.choose_spec hEx2)).1]; exact hmul)
    have hcard : ((stratum i).card : ℝ) ≤ (2 : ℝ) ^ m / ((m : ℝ) / 2) := by
      have hc : (stratum i).card ≤ 2 ^ i * Char2Chowla.Part17a.I2 (m - i) :=
        (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
          (by rw [Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl)
      have hI := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ m - i); rw [Real.rpow_natCast] at hI
      have hmi_ge : (m : ℝ) / 2 ≤ ((m - i : ℕ) : ℝ) := by
        have : (m : ℝ) ≤ 2 * ((m - i : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - i))
        linarith
      have hm_pos' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hI' : (Char2Chowla.Part17a.I2 (m - i) : ℝ) ≤ (2 : ℝ) ^ (m - i) / ((m : ℝ) / 2) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) / 2)).mpr (by
          calc (Char2Chowla.Part17a.I2 (m - i) : ℝ) * ((m : ℝ) / 2)
              ≤ ((m - i : ℕ) : ℝ) * (Char2Chowla.Part17a.I2 (m - i) : ℝ) := by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmi_ge (Nat.cast_nonneg _)
            _ ≤ (2 : ℝ) ^ (m - i) := hI)
      calc ((stratum i).card : ℝ) ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 (m - i) : ℝ) := by exact_mod_cast hc
        _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ (m - i) / ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left hI' (by positivity)
        _ = (2 : ℝ) ^ m / ((m : ℝ) / 2) := by rw [← mul_div_assoc, ← pow_add]; congr 2; omega
    calc ∑ F₁ ∈ stratum i, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|
        ≤ ((stratum i).card : ℝ) * (20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
          (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hcover : S_iia ⊆ (Finset.range (Char2Chowla.Part19b.j0 m)).biUnion stratum := by
    intro F₁ hF₁
    obtain ⟨hXnotF, R, P, hRP, hRm, hPG, hRlt⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨R.natDegree, Finset.mem_range.mpr hRlt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXnotF, R, P, hRP, hRm, hPG, rfl⟩⟩
  have hsum_i : (∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have hr : ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ) / 2) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i := fun i => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    simp_rw [hr]
    refine Char2Chowla.Part17a.geom_range_sum_le (by positivity) ?_ _
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hbi : (∑ F₁ ∈ S_iia, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) ≤
      ∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m),
        ∑ F₁ ∈ stratum i, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => abs_nonneg _)).trans
      (Char2Chowla.Part21a3.sum_biUnion_le_of_nonneg _ stratum _ (fun _ => abs_nonneg _))
  calc (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iia, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m),
          ((2 : ℝ) ^ m / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hbi.trans (Finset.sum_le_sum hstratum)) (by positivity)
    _ = (40 / (m : ℝ)) * ∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) by rw [← pow_add]; congr 1; omega]
        field_simp; ring
    _ ≤ (40 / (m : ℝ)) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := mul_le_mul_of_nonneg_left hsum_i (by positivity)
    _ = 40 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by ring

private lemma odd_res_case_iib (a₀ : ZMod 2) {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hLm4 : m / 4 ≤ Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m)
    (hprod : (Char2Chowla.Part19b.j0 m : ℝ) * (3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2) ≤
      40000 * (m : ℝ) ^ (1 / 2 : ℝ)) :
    let S_iib := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < Char2Chowla.Part19b.j0 m ∧
        Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m < P₁.natDegree ∧
        Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree ∧
        P₁.natDegree ≤ m - Char2Chowla.Part20b.LambdaOdd m)
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iib, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
      640000 / (m : ℝ) := by
  intro S_iib
  set rSet := Finset.Icc (Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m + 1)
    (m - Char2Chowla.Part20b.LambdaOdd m)
  set pairs := Finset.range (Char2Chowla.Part19b.j0 m) ×ˢ rSet
  let strat : ℕ × ℕ → Finset (Char2Chowla.Part16.MonicDeg m) := fun ir =>
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = ir.1 ∧ P₁.natDegree = ir.2 ∧
        Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree)
  have hstrat_card : ∀ ir ∈ pairs, ((strat ir).card : ℝ) ≤ (2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2) := by
    rintro ⟨i, r⟩ hir
    have hr := (Finset.mem_Icc.mp (Finset.mem_product.mp hir).2).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    by_cases hne : (strat (i, r)).Nonempty
    · obtain ⟨F0, hF0⟩ := hne
      obtain ⟨R0, P10, P20, hRP0, hRm0, hP10, hP20, hR0deg, hP10deg, hP20gt⟩ := (Finset.mem_filter.mp hF0).2
      have hdeg0 : m = i + r + P20.natDegree := by
        have := congrArg Polynomial.natDegree hRP0
        rw [Polynomial.natDegree_mul (hRm0.mul (Char2Chowla.Part17a.monic_of_ne_zero hP10.ne_zero)).ne_zero
          (Char2Chowla.Part17a.monic_of_ne_zero hP20.ne_zero).ne_zero,
          Polynomial.natDegree_mul hRm0.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hP10.ne_zero).ne_zero,
          F0.2.2, hR0deg, hP10deg] at this; omega
      set r2 := m - i - r
      set Target := (Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset r) ×ˢ
        Char2Chowla.Part17a.monicIrredFinset r2
      let f : Char2Chowla.Part16.MonicDeg m → ((ZMod 2)[X] × (ZMod 2)[X]) × (ZMod 2)[X] := fun F₁ =>
        if h : ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
            Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = i ∧ P₁.natDegree = r ∧
            Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree then
          ((Classical.choose h, Classical.choose (Classical.choose_spec h)),
           Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
        else ((0, 0), 0)
      have hmaps : ∀ F₁ ∈ strat (i, r), f F₁ ∈ Target := by
        intro F₁ hF₁; have hEx := (Finset.mem_filter.mp hF₁).2
        dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
        set R' := Classical.choose hEx
        set P1' := Classical.choose (Classical.choose_spec hEx)
        set P2' := Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))
        obtain ⟨hRP, hRm, hP1, hP2, hRd, hP1d, _⟩ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
        have hP2d : P2'.natDegree = r2 := by
          have h1 := congrArg Polynomial.natDegree hRP
          rw [Polynomial.natDegree_mul (hRm.mul (Char2Chowla.Part17a.monic_of_ne_zero hP1.ne_zero)).ne_zero
            (Char2Chowla.Part17a.monic_of_ne_zero hP2.ne_zero).ne_zero,
            Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hP1.ne_zero).ne_zero,
            F₁.2.2] at h1
          change m = R'.natDegree + P1'.natDegree + P2'.natDegree at h1
          change R'.natDegree = i at hRd
          change P1'.natDegree = r at hP1d
          omega
        exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
          ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRd⟩,
           Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP1, hP1d⟩⟩,
          Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP2, hP2d⟩⟩
      have hinj : ((strat (i, r) : Set _)).InjOn f := by
        intro F₁ hF₁ F₂ hF₂ hEq
        have hEx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2
        have hEx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2
        dsimp only [f] at hEq
        rw [dite_eq_left_of_eq_true (eq_true hEx1), dite_eq_left_of_eq_true (eq_true hEx2)] at hEq
        have hmul := congrArg (fun p : ((ZMod 2)[X] × (ZMod 2)[X]) × (ZMod 2)[X] => p.1.1 * p.1.2 * p.2) hEq
        exact Subtype.ext (by
          rw [(Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx1))).1,
            (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx2))).1]; exact hmul)
      have hc : (strat (i, r)).card ≤ 2 ^ i * Char2Chowla.Part17a.I2 r * Char2Chowla.Part17a.I2 r2 :=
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
      calc ((strat (i, r)).card : ℝ)
          ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 r : ℝ) * (Char2Chowla.Part17a.I2 r2 : ℝ) := by exact_mod_cast hc
        _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ r * (4 / (m : ℝ))) * ((2 : ℝ) ^ r2 * (4 / (m : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hI_bound r (by omega)) (by positivity))
              (hI_bound r2 (by omega)) (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2) := by
            have hd' : (2 : ℝ) ^ i * (2 : ℝ) ^ r * (2 : ℝ) ^ r2 = (2 : ℝ) ^ m := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc _ = ((2 : ℝ) ^ i * (2 : ℝ) ^ r * (2 : ℝ) ^ r2) * (16 / (m : ℝ) ^ 2) := by ring
              _ = _ := by rw [hd']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hcover : S_iib ⊆ pairs.biUnion strat := by
    intro F₁ hF₁
    obtain ⟨R, P₁, P₂, hRP, hRm, hP1, hP2, hRlt, hP1gt, hP2gt, hP1le⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨(R.natDegree, P₁.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hRlt, Finset.mem_Icc.mpr ⟨by omega, hP1le⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P₁, P₂, hRP, hRm, hP1, hP2, rfl, rfl, hP2gt⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hrSet_card : (rSet.card : ℝ) ≤ 3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2 := by
    have hc : rSet.card ≤ 3 * Char2Chowla.Part19b.j0 m + 2 := by
      dsimp only [rSet, Char2Chowla.Part20b.LambdaOdd]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  have hbi : (∑ F₁ ∈ S_iib, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) ≤
      (2 : ℝ) ^ (m + 1) * ∑ ir ∈ pairs, ((strat ir).card : ℝ) := by
    calc _ ≤ ∑ _F₁ ∈ S_iib, (2 : ℝ) ^ (m + 1) := Finset.sum_le_sum (fun F₁ _ => by
          have h1 := Char2Chowla.Part21a1.abs_oddResFibreSum_le_pow a₀ m h₀ F₁.1
          have h2 : (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (m + 1) := pow_le_pow_right₀ (by decide) (by omega)
          exact_mod_cast h1.trans h2)
      _ = (2 : ℝ) ^ (m + 1) * (S_iib.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le) (by positivity)
  calc (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iib, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (m + 1) * ∑ _ir ∈ pairs, (2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbi.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum hstrat_card) (by positivity))) (by positivity)
    _ = (16 / (m : ℝ) ^ 2) * ((Char2Chowla.Part19b.j0 m : ℝ) * (rSet.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range]
        rw [show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
        push_cast; field_simp
    _ ≤ (16 / (m : ℝ) ^ 2) * ((Char2Chowla.Part19b.j0 m : ℝ) * (3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrSet_card (by positivity)) (by positivity)
    _ ≤ (16 / (m : ℝ) ^ 2) * (40000 * (m : ℝ) ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 640000 / (m : ℝ) := by
        have hsqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        rw [show (16 / (m : ℝ) ^ 2) * (40000 * (m : ℝ) ^ (1 / 2 : ℝ)) =
          640000 * (m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * (m : ℝ)) by ring,
          div_le_div_iff₀ (mul_pos hm_pos hm_pos) hm_pos]
        nlinarith

/-- **Corollary `cor:restricted-L1` (odd-restricted full-fibre `L¹` bound, all `m ≥ 1`, NO `ε`)**:
`(1 / 2^(2m)) ∑_{F₁ ∈ MonicDeg m, ¬(X ∣ F₁)} |S_{odd, a₀}(F₁; m)| ≤ C / m`. -/
theorem corollary_restricted_odd_l1_expOne (a₀ : ZMod 2) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ => ¬ (Polynomial.X ∣ F₁.1)),
          |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
        C / (m : ℝ) := by
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hCsf_pos : 0 < Csf := Char2Chowla.Part21a3.csf_pos
  set C0 : ℝ := 2 * (64 * Csf ^ 2 + 64 + 40 * Csf + 640000)
  obtain ⟨M₀, hM₀_ge, hparams⟩ := Char2Chowla.Part21a3.param_inequalities_all h₀
  refine ⟨max C0 (M₀ : ℝ), lt_of_lt_of_le (by positivity : 0 < C0) (le_max_left _ _), fun m hm1 => ?_⟩
  by_cases hmM : M₀ ≤ m
  · obtain ⟨_, _, hj1, _, _, _, _, _, hj3, _, _, hhs_lt, hdeg, hC2, hC3, hC5, hLm4, hLm, _, h2j, h2hs, hprod_jK⟩ :=
      hparams m hmM
    have hm16 : 16 ≤ m := by omega
    have hprod : (Char2Chowla.Part19b.j0 m : ℝ) * (3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2) ≤
        40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      have hK_nn : (0 : ℝ) ≤ 2 * (Char2Chowla.Part19b.K0 m : ℝ) := by positivity
      have hj_nn : (0 : ℝ) ≤ (Char2Chowla.Part19b.j0 m : ℝ) := Nat.cast_nonneg _
      nlinarith
    set S_II := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    let P_i : Char2Chowla.Part16.MonicDeg m → Prop := fun F₁ =>
      ¬ (Polynomial.X ∣ F₁.1) ∧
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun P => ¬ (P ∣ h₀)),
        Char2Chowla.Part19b.j0 m ≤ m - (∏ P ∈ S_b, P).natDegree ∧
        m - (∏ P ∈ S_b, P).natDegree ≤ Char2Chowla.Part20b.LambdaOdd m
    set S_i := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter P_i
    set S_iia := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ¬ (Polynomial.X ∣ F₁.1) ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter (fun Q => ¬ (Q ∣ h₀)) ∧
        R.natDegree < Char2Chowla.Part19b.j0 m)
    set S_iib := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < Char2Chowla.Part19b.j0 m ∧
        Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m < P₁.natDegree ∧
        Char2Chowla.Part20b.LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree ∧
        P₁.natDegree ≤ m - Char2Chowla.Part20b.LambdaOdd m)
    have hcover : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ => ¬ (Polynomial.X ∣ F₁.1)) ⊆
        S_II ∪ S_i ∪ S_iia ∪ S_iib := by
      intro F₁ hF₁; have hXnotF := (Finset.mem_filter.mp hF₁).2
      by_cases hII : Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hII⟩)))
      · rcases Char2Chowla.Part20b.odd_good_fibre_trichotomy F₁ hh₀ (Nat.le_of_not_lt hII) hC2 hC3 hC5 hLm with
          ⟨S_b, hSb, hlo, hhi⟩ | ⟨R, P, hRP, hRm, hPG, hRlt⟩ |
          ⟨R, P₁, P₂, hRP, hRm, hP1G, hP2G, hRlt, hP1gt, hP2gt, hP1le⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXnotF, S_b, hSb, hlo, hhi⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXnotF, R, P, hRP, hRm, hPG, hRlt⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P₁, P₂, hRP, hRm,
            (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP1G).1).irreducible,
            (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP2G).1).irreducible,
            hRlt, hP1gt, hP2gt, hP1le⟩)
    have hsplit : (∑ F₁ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ => ¬ (Polynomial.X ∣ F₁.1)),
        |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) ≤
        (∑ F₁ ∈ S_II, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_i, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_iia, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_iib, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) := by
      have hU := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun F₁ : Char2Chowla.Part16.MonicDeg m => |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|)
        hcover (fun _ _ _ => abs_nonneg _)
      have hle : ∀ A B : Finset (Char2Chowla.Part16.MonicDeg m),
          (∑ F₁ ∈ A ∪ B, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) ≤
            (∑ F₁ ∈ A, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)|) +
            ∑ F₁ ∈ B, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| :=
        fun A B => Char2Chowla.Part21a3.sum_union_le_of_nonneg A B _ (fun _ => abs_nonneg _)
      linarith [hle (S_II ∪ S_i ∪ S_iia) S_iib, hle (S_II ∪ S_i) S_iia, hle S_II S_i]
    have hR2 : (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_II, |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
        64 * Csf ^ 2 / (m : ℝ) := by
      have hcard := Char2Chowla.Part21a3.sqfull_monic_filter_card_le (d := m) (hstar := Char2Chowla.Part19b.hStar m) (by omega)
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (m + 1) * (S_II.card : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _F₁ ∈ S_II, (2 : ℝ) ^ (m + 1) := Finset.sum_le_sum (fun F₁ _ => by
                  exact_mod_cast (Char2Chowla.Part21a1.abs_oddResFibreSum_le_pow a₀ m h₀ F₁.1).trans
                    (pow_le_pow_right₀ (by decide) (by omega)))
              _ = (2 : ℝ) ^ (m + 1) * (S_II.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (m + 1) * (Csf ^ 2 * (2 : ℝ) ^ m *
              (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard (by positivity)) (by positivity)
        _ = Csf ^ 2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) := by
            rw [show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
            field_simp
        _ ≤ Csf ^ 2 * (64 / (m : ℝ)) := mul_le_mul_of_nonneg_left h2hs (by positivity)
        _ = 64 * Csf ^ 2 / (m : ℝ) := by ring
    have hRi := odd_res_case_i a₀ (h₀ := h₀) hm16 hdeg.le hj1 h2j S_i (fun F₁ hF₁ => (Finset.mem_filter.mp hF₁).2)
    have hRiia := odd_res_case_iia a₀ (h₀ := h₀) hm16 hdeg.le hj3
    have hRiib := odd_res_case_iib a₀ (h₀ := h₀) hm16 hLm4 hprod
    have hhalf : (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ => ¬ (Polynomial.X ∣ F₁.1)),
          |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤
        (64 * Csf ^ 2 + 64 + 40 * Csf + 640000) / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsplit (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m + 1))
      have : (64 * Csf ^ 2 + 64 + 40 * Csf + 640000) / (m : ℝ) =
          64 * Csf ^ 2 / (m : ℝ) + 64 / (m : ℝ) + 40 * Csf / (m : ℝ) + 640000 / (m : ℝ) := by ring
      linarith
    have hpow : (1 / (2 : ℝ) ^ (2 * m)) = 2 * (1 / (2 : ℝ) ^ (2 * m + 1)) := by
      rw [pow_succ]; field_simp
    rw [hpow, mul_assoc]
    have hC0 := (mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (show 2 * ((64 * Csf ^ 2 + 64 + 40 * Csf + 640000) / (m : ℝ)) = C0 / (m : ℝ) by dsimp only [C0]; ring)
    exact hC0.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : m ≤ M₀)
    have htriv_sum : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ => ¬ (Polynomial.X ∣ F₁.1)),
          |(Char2Chowla.Part21a1.oddResFibreSum a₀ m h₀ F₁.1 : ℝ)| ≤ 1 := by
      have hcard : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter
          (fun F₁ => ¬ (Polynomial.X ∣ F₁.1))).card : ℝ) ≤ (2 : ℝ) ^ m := by
        exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (by rw [Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2])
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _F₁ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter
                    (fun F₁ => ¬ (Polynomial.X ∣ F₁.1)), (2 : ℝ) ^ m := Finset.sum_le_sum (fun F₁ _ => by
                  exact_mod_cast Char2Chowla.Part21a1.abs_oddResFibreSum_le_pow a₀ m h₀ F₁.1)
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 := by rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]; field_simp
    calc _ ≤ 1 := htriv_sum
      _ ≤ (M₀ : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hm_le
      _ ≤ max C0 (M₀ : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le

/-- **Case B `L¹` fibre bound for all `m ≥ 1` (NO `ε`)**:
`(1 / 2^(2m + 1)) ∑_{F₁ ∈ MonicDeg m} |S_odd(F₁; m)| ≤ C / m`. -/
theorem caseB_odd_fibre_l1_expOne_all_pos (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
        C / (m : ℝ) := by
  obtain ⟨C, M₀, hC, hM⟩ := Char2Chowla.Part20b.caseB_odd_fibre_l1_expOne h₀ hh₀
  refine ⟨max C (M₀ : ℝ), lt_of_lt_of_le hC (le_max_left _ _), fun m hm => ?_⟩
  by_cases hge : M₀ ≤ m
  · exact (hM m hge).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : m ≤ M₀)
    have htriv : (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤ 1 := by
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg m, (2 : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => by
              exact_mod_cast Char2Chowla.Part20a1.abs_oddFibreSum_le_pow m h₀ F₁.1)) (by positivity)
        _ = (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1)) := by
            rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]; simp
        _ = 1 := by rw [show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) by
            rw [← pow_add]; congr 1; omega]; field_simp
    calc _ ≤ 1 := htriv
      _ ≤ (M₀ : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hm_le
      _ ≤ max C (M₀ : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le

end OddL1Assembly

end Char2Chowla.Part21a4
