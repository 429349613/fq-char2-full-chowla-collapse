/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part22b2HypercubeEvenAssembly

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 22b3: Odd-Degree Hypercube L1 Assembly, All-Degree Theorem 1.2(i) & d = 2 Parallelogram Corollary

Completes Theorem 1.2(i) (all 2^d-point square hypercubes over (ZMod 2)[X] at exponent 1 for
all d >= 1 and all n >= 1, NO eps, NO Chebotarev/Weil) and the d = 2 4-point square parallelogram
corollary.

Every declaration depends only on propext, Classical.choice, and Quot.sound.
-/

namespace Char2Chowla.Part22b3

open Polynomial Finset
open Char2Chowla.Part22a1
open Char2Chowla.Part22b1
open Char2Chowla.Part22b2
/-! ## §3. Odd-degree hypercube `L¹` fibre assembly at exponent `1` -/

section OddHypercubeAssembly

open scoped Classical

private lemma odd_hyper_case_i {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hm : 16 ≤ m) (hHm : hypercubeMaxDeg V ≤ m) (hKmK : hyperK (Module.finrank (ZMod 2) V) ≤ m)
    (hj1 : 1 ≤ j0d (Module.finrank (ZMod 2) V) m)
    (h2j : (2 : ℝ) ^ (-(j0d (Module.finrank (ZMod 2) V) m : ℝ) / 2) ≤
      ((m : ℝ) ^ (hyperK (Module.finrank (ZMod 2) V) + 1))⁻¹) :
    let d := Module.finrank (ZMod 2) V
    let S_i := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
        (fun P => ¬ (P ∣ hypercubeBadPoly V)),
        j0d d m ≤ m - (∏ P ∈ S_b, P).natDegree ∧ m - (∏ P ∈ S_b, P).natDegree ≤ LambdaOddd d m)
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_i, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      4 * (2 : ℝ) ^ (hyperK d - 1) / (m : ℝ) := by
  intro d S_i
  change 1 ≤ j0d d m at hj1
  set K := hyperK d
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hpt : ∀ F₁ ∈ S_i, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      4 * (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) := by
    intro F₁ hF₁
    simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hF₁
    obtain ⟨S_b, hSb, hlo, hhi⟩ := hF₁
    have hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree := by
      dsimp only [LambdaOddd] at hhi; omega
    have hvdc := prop_vdc_hyper_odd V hd (by omega) F₁ hHm S_b hSb hdb_ge
    have hCK : (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) ≤ (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card :=
      (hyperC_rpow_half_le_hyperK d S_b.card).trans (pow_le_pow_right₀ (by exact_mod_cast hK1)
        (Finset.card_le_card (fun P hP => (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hSb hP)).1).1)))
    have he1 : (2 : ℝ) ^ (-(((m - (∏ P ∈ S_b, P).natDegree + 1 : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (j0d d m : ℝ) ≤ ((m - (∏ P ∈ S_b, P).natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        linarith)
    have he2 : (2 : ℝ) ^ (-(((m + 1 - 2 * (m - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (j0d d m : ℝ) ≤ ((m + 1 - 2 * (m - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) := by
          dsimp only [LambdaOddd] at hhi; exact_mod_cast (by omega)
        linarith)
    calc _ ≤ 2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
            ((2 : ℝ) ^ (-(j0d d m : ℝ) / 2) + (2 : ℝ) ^ (-(j0d d m : ℝ) / 2)) :=
          hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
      _ ≤ 4 * (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) := by
          rw [← two_mul]
          calc _ ≤ 2 * (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ (m + 1) *
                (2 * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hCK (by norm_num)) (by positivity)) (by positivity)
            _ = _ := by ring
  have hdm : (∑ F₁ ∈ S_i, (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
      (2 : ℝ) ^ m * ((2 * m : ℕ) : ℝ) ^ (K - 1) := by
    calc _ ≤ ∑ F₁ : Char2Chowla.Part16.MonicDeg m, (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ (2 : ℝ) ^ m * (Nat.choose (m + (K - 1)) m : ℝ) := by exact_mod_cast sum_pow_omega_monicDeg K m hK1
      _ ≤ (2 : ℝ) ^ m * ((m + (K - 1) : ℕ) : ℝ) ^ (K - 1) :=
          mul_le_mul_of_nonneg_left (choose_add_le_pow m (K - 1)) (by positivity)
      _ ≤ (2 : ℝ) ^ m * ((2 * m : ℕ) : ℝ) ^ (K - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast (by omega : m + (K - 1) ≤ 2 * m)) _) (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrat : ((2 * m : ℕ) : ℝ) ^ (K - 1) * ((m : ℝ) ^ (K + 1))⁻¹ ≤ (2 : ℝ) ^ (K - 1) / (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    have h1 : (m : ℝ) ^ (K + 1) = (m : ℝ) ^ (K - 1) * (m : ℝ) * (m : ℝ) := by
      rw [show K + 1 = K - 1 + 1 + 1 by omega, pow_succ, pow_succ]
    rw [h1]
    have h1le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    rw [show (2 : ℝ) ^ (K - 1) * (m : ℝ) ^ (K - 1) * ((m : ℝ) ^ (K - 1) * (m : ℝ) * (m : ℝ))⁻¹ =
        (2 : ℝ) ^ (K - 1) / ((m : ℝ) * (m : ℝ)) by field_simp [hm_pos.ne']]
    exact div_le_div_of_nonneg_left (by positivity) hm_pos (by nlinarith)
  have hpow : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * (4 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) *
          ∑ F₁ ∈ S_i, (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun F₁ hF₁ => (hpt F₁ hF₁).trans_eq (by ring))
    _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * (4 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) *
          ((2 : ℝ) ^ m * ((2 * m : ℕ) : ℝ) ^ (K - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdm (by positivity)) (by positivity)
    _ = 4 * (((2 * m : ℕ) : ℝ) ^ (K - 1) * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2)) := by rw [hpow]; field_simp
    _ ≤ 4 * (((2 * m : ℕ) : ℝ) ^ (K - 1) * ((m : ℝ) ^ (K + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2j (by positivity)) (by norm_num)
    _ ≤ 4 * ((2 : ℝ) ^ (K - 1) / (m : ℝ)) := mul_le_mul_of_nonneg_left hrat (by norm_num)
    _ = 4 * (2 : ℝ) ^ (K - 1) / (m : ℝ) := by ring

private lemma odd_hyper_case_iia {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hm : 16 ≤ m) (hHm : hypercubeMaxDeg V ≤ m)
    (hj3 : j0d (Module.finrank (ZMod 2) V) m ≤ m / 3) :
    let d := Module.finrank (ZMod 2) V
    let S_iia := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ hypercubeBadPoly V)) ∧ R.natDegree < j0d d m)
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iia, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      8 * (hyperK d : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by
  intro d S_iia
  change j0d d m ≤ m / 3 at hj3
  set K := hyperK d
  let stratum : ℕ → Finset (Char2Chowla.Part16.MonicDeg m) := fun i =>
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ hypercubeBadPoly V)) ∧ R.natDegree = i)
  have hcover : S_iia ⊆ (Finset.range (j0d d m)).biUnion stratum := by
    intro F₁ hF₁
    obtain ⟨R, P, hRP, hRm, hPG, hRlt⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨R.natDegree, Finset.mem_range.mpr hRlt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P, hRP, hRm, hPG, rfl⟩⟩
  have hstrat : ∀ i ∈ Finset.range (j0d d m),
      (∑ F₁ ∈ stratum i, |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) ≤
        ((2 : ℝ) ^ m / ((m : ℝ) / 2)) * (4 * (K : ℝ) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2)) := by
    intro i hi
    have hilt := Finset.mem_range.mp hi
    have hpt : ∀ F₁ ∈ stratum i, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤
        4 * (K : ℝ) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
      intro F₁ hF₁
      obtain ⟨R, P, hRP, hRm, hPG, hRdeg⟩ := (Finset.mem_filter.mp hF₁).2
      have hPprime := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
      have hPdeg : P.natDegree = m - i := by
        have hdeg := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hPprime.ne_zero).ne_zero,
          hRdeg, F₁.2.2] at hdeg; omega
      have hvdc := prop_vdc_hyper_odd V hd (by omega) F₁ hHm {P}
        (Finset.singleton_subset_iff.mpr hPG) (by rw [Finset.prod_singleton, hPdeg]; omega)
      simp only [Finset.card_singleton, Finset.prod_singleton, Nat.cast_one] at hvdc
      have hCK : (hyperC d : ℝ) ^ ((1 : ℝ) / 2) ≤ (K : ℝ) := by simpa using hyperC_rpow_half_le_hyperK d 1
      have he1 : (2 : ℝ) ^ (-(((m - P.natDegree + 1 : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ ((m - P.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith)
      have he2 : (2 : ℝ) ^ (-(((m + 1 - 2 * (m - P.natDegree) : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ ((m + 1 - 2 * (m - P.natDegree) : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith)
      calc _ ≤ 2 * (hyperC d : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
            ((2 : ℝ) ^ (-(i : ℝ) / 2) + (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
            hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
        _ ≤ 4 * (K : ℝ) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
            rw [← two_mul]
            calc _ ≤ 2 * (K : ℝ) * (2 : ℝ) ^ (m + 1) * (2 * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hCK (by norm_num)) (by positivity)) (by positivity)
              _ = _ := by ring
    have hcard : ((stratum i).card : ℝ) ≤ (2 : ℝ) ^ m / ((m : ℝ) / 2) := by
      set Target := Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset (m - i)
      have hc : (stratum i).card ≤ 2 ^ i * Char2Chowla.Part17a.I2 (m - i) := by
        have hsub : (stratum i).image Subtype.val ⊆ Target.image (fun p => p.1 * p.2) := by
          intro G hG
          obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hG
          obtain ⟨R, P, hRP, hRm, hPG, hRdeg⟩ := (Finset.mem_filter.mp hF₁).2
          have hPprime := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
          have hPdeg : P.natDegree = m - i := by
            have hdeg := congrArg Polynomial.natDegree hRP
            rw [Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hPprime.ne_zero).ne_zero, F₁.2.2] at hdeg
            omega
          exact Finset.mem_image.mpr ⟨(R, P),
            Finset.mem_product.mpr ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRdeg⟩,
              Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hPprime.irreducible, hPdeg⟩⟩, hRP.symm⟩
        calc (stratum i).card
            = ((stratum i).image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (Target.image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
          _ ≤ Target.card := Finset.card_image_le
          _ = 2 ^ i * Char2Chowla.Part17a.I2 (m - i) := by
                rw [Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl
      have hI2 := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ m - i)
      rw [Real.rpow_natCast] at hI2
      have hdi_r : (m : ℝ) / 2 ≤ ((m - i : ℕ) : ℝ) := by
        have : (m : ℝ) ≤ 2 * ((m - i : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - i))
        linarith
      have hI2_div : (Char2Chowla.Part17a.I2 (m - i) : ℝ) ≤ (2 : ℝ) ^ (m - i) / ((m : ℝ) / 2) := by
        have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by
          have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          linarith
        rw [le_div_iff₀ hm2]
        calc _ ≤ ((m - i : ℕ) : ℝ) * (Char2Chowla.Part17a.I2 (m - i) : ℝ) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdi_r (Nat.cast_nonneg _)
          _ ≤ (2 : ℝ) ^ (m - i) := hI2
      calc ((stratum i).card : ℝ) ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 (m - i) : ℝ) := by exact_mod_cast hc
        _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ (m - i) / ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left hI2_div (by positivity)
        _ = (2 : ℝ) ^ m / ((m : ℝ) / 2) := by rw [mul_div_assoc', ← pow_add]; congr 2; omega
    exact ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hsum_i : (∑ i ∈ Finset.range (j0d d m), (2 : ℝ) ^ (-(i : ℝ) / 2)) ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have hpow : ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ) / 2) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i := fun i => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    simp_rw [hpow]
    exact Char2Chowla.Part17a.geom_range_sum_le (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) _
  have hpow : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m := by rw [← pow_add]; congr 1; omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ i ∈ Finset.range (j0d d m), ∑ F₁ ∈ stratum i, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => abs_nonneg _)).trans
          (Char2Chowla.Part21a3.sum_biUnion_le_of_nonneg _ stratum _ (fun _ => abs_nonneg _))) (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ i ∈ Finset.range (j0d d m),
          ((2 : ℝ) ^ m / ((m : ℝ) / 2)) * (4 * (K : ℝ) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstrat) (by positivity)
    _ = (8 * (K : ℝ) / (m : ℝ)) * ∑ i ∈ Finset.range (j0d d m), (2 : ℝ) ^ (-(i : ℝ) / 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by rw [hpow]; field_simp [hm_pos.ne']; ring)
    _ ≤ (8 * (K : ℝ) / (m : ℝ)) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_i (by positivity)
    _ = 8 * (K : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by ring

private lemma odd_hyper_case_iib {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hm : 16 ≤ m)
    (hLm4 : m / 4 ≤ LambdaOddd (Module.finrank (ZMod 2) V) m - j0d (Module.finrank (ZMod 2) V) m)
    (hprod : (j0d (Module.finrank (ZMod 2) V) m : ℝ) *
      (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d (Module.finrank (ZMod 2) V) m : ℝ) + 2) ≤
      1000 * ((hyperGamma (Module.finrank (ZMod 2) V) + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ)) :
    let d := Module.finrank (ZMod 2) V
    let S_iib := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < j0d d m ∧
        LambdaOddd d m - j0d d m < P₁.natDegree ∧ LambdaOddd d m - j0d d m < P₂.natDegree ∧
        P₁.natDegree ≤ m - LambdaOddd d m)
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iib, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) := by
  intro d S_iib
  change m / 4 ≤ LambdaOddd d m - j0d d m at hLm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  set I_a := Finset.Icc (LambdaOddd d m - j0d d m + 1) (m - LambdaOddd d m)
  set pairs := Finset.range (j0d d m) ×ˢ I_a
  let strat : ℕ × ℕ → Finset (Char2Chowla.Part16.MonicDeg m) := fun ia =>
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = ia.1 ∧
        P₁.natDegree = ia.2 ∧ LambdaOddd d m - j0d d m < P₂.natDegree)
  have hcover : S_iib ⊆ pairs.biUnion strat := by
    intro F₁ hF₁
    obtain ⟨R, P₁, P₂, hRP, hRm, hI1, hI2, hRlt, hP1gt, hP2gt, hP1le⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨(R.natDegree, P₁.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hRlt, Finset.mem_Icc.mpr ⟨by omega, hP1le⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P₁, P₂, hRP, hRm, hI1, hI2, rfl, rfl, hP2gt⟩⟩
  have hcard_strat : ∀ ia ∈ pairs, ((strat ia).card : ℝ) ≤ (2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2) := by
    intro ⟨i, a⟩ hia
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hia).2).1
    by_cases hvalid : i + a + (LambdaOddd d m - j0d d m) < m
    · set b := m - i - a
      set Target := (Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset a) ×ˢ
        Char2Chowla.Part17a.monicIrredFinset b
      have hc : (strat (i, a)).card ≤ 2 ^ i * Char2Chowla.Part17a.I2 a * Char2Chowla.Part17a.I2 b := by
        have hsub : (strat (i, a)).image Subtype.val ⊆ Target.image (fun p => p.1.1 * p.1.2 * p.2) := by
          intro G hG
          obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hG
          obtain ⟨R, P₁, P₂, hRP, hRm, hI1, hI2, hRd, hP1d, _⟩ := (Finset.mem_filter.mp hF₁).2
          have hP2d : P₂.natDegree = b := by
            have hdeg := congrArg Polynomial.natDegree hRP
            rw [Polynomial.natDegree_mul (hRm.mul (Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero)).ne_zero
                (Char2Chowla.Part17a.monic_of_ne_zero hI2.ne_zero).ne_zero,
              Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero).ne_zero,
              F₁.2.2] at hdeg
            dsimp only [b] at *; omega
          exact Finset.mem_image.mpr ⟨((R, P₁), P₂),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRd⟩,
               Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hI1, hP1d⟩⟩,
              Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hI2, hP2d⟩⟩, hRP.symm⟩
        calc (strat (i, a)).card
            = ((strat (i, a)).image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (Target.image (fun p => p.1.1 * p.1.2 * p.2)).card := Finset.card_le_card hsub
          _ ≤ Target.card := Finset.card_image_le
          _ = 2 ^ i * Char2Chowla.Part17a.I2 a * Char2Chowla.Part17a.I2 b := by
                rw [Finset.card_product, Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl
      have hI2_div : ∀ r : ℕ, m / 4 < r → (Char2Chowla.Part17a.I2 r : ℝ) ≤ (2 : ℝ) ^ r * (4 / (m : ℝ)) := by
        intro r hr
        have hI := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ r)
        rw [Real.rpow_natCast] at hI
        have hr4 : (m : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * r)
        rw [show (2 : ℝ) ^ r * (4 / (m : ℝ)) = 4 * (2 : ℝ) ^ r / (m : ℝ) by ring, le_div_iff₀ hm_pos]
        calc _ ≤ (4 * (r : ℝ)) * (Char2Chowla.Part17a.I2 r : ℝ) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr4 (Nat.cast_nonneg _)
          _ = 4 * ((r : ℝ) * (Char2Chowla.Part17a.I2 r : ℝ)) := by ring
          _ ≤ 4 * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hI (by norm_num)
      calc ((strat (i, a)).card : ℝ)
          ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 a : ℝ) * (Char2Chowla.Part17a.I2 b : ℝ) := by exact_mod_cast hc
        _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ a * (4 / (m : ℝ))) * ((2 : ℝ) ^ b * (4 / (m : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hI2_div a (by omega)) (by positivity))
              (hI2_div b (by dsimp only [b]; omega)) (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2) := by
            have hp : (2 : ℝ) ^ i * (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ m := by
              rw [← pow_add, ← pow_add]; congr 1; dsimp only [b]; omega
            calc _ = ((2 : ℝ) ^ i * (2 : ℝ) ^ a * (2 : ℝ) ^ b) * ((4 / (m : ℝ)) * (4 / (m : ℝ))) := by ring
              _ = _ := by rw [hp]; ring
    · have hemp : strat (i, a) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun F₁ hF₁ => by
        obtain ⟨R, P₁, P₂, hRP, hRm, hI1, hI2, hRd, hP1d, hP2gt⟩ := (Finset.mem_filter.mp hF₁).2
        have hdeg := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul (hRm.mul (Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero)).ne_zero
            (Char2Chowla.Part17a.monic_of_ne_zero hI2.ne_zero).ne_zero,
          Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero).ne_zero,
          F₁.2.2] at hdeg
        omega)
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hIa_card : (I_a.card : ℝ) ≤ 2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d d m : ℝ) + 2 := by
    have h1 : I_a.card ≤ 2 * Char2Chowla.Part19b.K0 m + 3 * j0d d m + 2 := by
      dsimp only [I_a, LambdaOddd]; rw [Nat.card_Icc]; omega
    exact_mod_cast h1
  have hpow : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (m + 1) * (S_iib.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _F₁ ∈ S_iib, (2 : ℝ) ^ (m + 1) :=
              Finset.sum_le_sum (fun F₁ _ => by rw [← Int.cast_abs]; exact_mod_cast abs_oddHypercubeFibreSum_le_pow m V F₁.1)
          _ = (2 : ℝ) ^ (m + 1) * (S_iib.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (1 / (2 : ℝ) ^ m) * ∑ ia ∈ pairs, ((strat ia).card : ℝ) := by
        have hcard_u : (S_iib.card : ℝ) ≤ ∑ ia ∈ pairs, ((strat ia).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        rw [show (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (m + 1) * (S_iib.card : ℝ)) =
            (1 / (2 : ℝ) ^ m) * (S_iib.card : ℝ) by rw [hpow]; field_simp]
        exact mul_le_mul_of_nonneg_left hcard_u (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _ia ∈ pairs, ((2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcard_strat) (by positivity)
    _ = (16 / (m : ℝ) ^ 2) * ((j0d d m : ℝ) * (I_a.card : ℝ)) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast; field_simp
    _ ≤ (16 / (m : ℝ) ^ 2) * ((j0d d m : ℝ) * (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d d m : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIa_card (by positivity)) (by positivity)
    _ ≤ (16 / (m : ℝ) ^ 2) * (1000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) := by
        have hsqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        rw [show (16 / (m : ℝ) ^ 2) * (1000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ)) =
            16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * (m : ℝ)) by ring,
          div_le_div_iff₀ (mul_pos hm_pos hm_pos) hm_pos]
        nlinarith [show (0 : ℝ) ≤ 16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) by positivity]

/-- **Odd-degree hypercube `L¹` fibre bound for all `m ≥ 1` (NO `ε`)**:
`(1 / 2^(2m+1)) ∑_{F₁ ∈ M_m} |S_V^{odd}(F₁; m)| ≤ C / m`. -/
theorem odd_hypercube_l1_expOne (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤ C / (m : ℝ) := by
  set d := Module.finrank (ZMod 2) V
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hCsf_pos : 0 < Csf := Char2Chowla.Part21a3.csf_pos
  set C0 : ℝ := 64 * Csf ^ 2 + 4 * (2 : ℝ) ^ (hyperK d - 1) +
    8 * (hyperK d : ℝ) * Csf + 16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2
  obtain ⟨M₀, hM₀_ge, hparams⟩ := param_inequalities_d d (hypercubeMaxDeg V) (hypercubeBadPoly V).natDegree hd
  refine ⟨max C0 (M₀ : ℝ), lt_of_lt_of_le (by positivity : 0 < C0) (le_max_left _ _), fun m hm1 => ?_⟩
  by_cases hmM : M₀ ≤ m
  · obtain ⟨_, hKm, hj1, hKmK, _, hC2, hC3, _, hC5, hj3, hLm4, hLm, hhs_lt, hHm, _, h2j, h2hs, hprod⟩ :=
      hparams m hmM
    have hm16 : 16 ≤ m := by omega
    have hLam_le : Lambdad d m ≤ LambdaOddd d m := by dsimp only [Lambdad, LambdaOddd]; omega
    set S_II := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    set S_i := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
        (fun P => ¬ (P ∣ hypercubeBadPoly V)),
        j0d d m ≤ m - (∏ P ∈ S_b, P).natDegree ∧ m - (∏ P ∈ S_b, P).natDegree ≤ LambdaOddd d m)
    set S_iia := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ hypercubeBadPoly V)) ∧ R.natDegree < j0d d m)
    set S_iib := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < j0d d m ∧
        LambdaOddd d m - j0d d m < P₁.natDegree ∧ LambdaOddd d m - j0d d m < P₂.natDegree ∧
        P₁.natDegree ≤ m - LambdaOddd d m)
    have hcover : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)) ⊆ S_II ∪ S_i ∪ S_iia ∪ S_iib := by
      intro F₁ _
      by_cases hII : Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hII⟩)))
      · have htri := good_fibre_trichotomy_general (j0Val := j0d d m) (LamVal := LambdaOddd d m) F₁.2.1.ne_zero
          (hypercubeBadPoly_ne_zero V) (Nat.le_of_not_lt hII) (by omega) (by rw [F₁.2.2]; omega) (by omega)
          (by rw [F₁.2.2]; dsimp only [LambdaOddd]; omega)
        rw [F₁.2.2] at htri
        rcases htri with ⟨S_b, hSb, hlo, hhi⟩ | ⟨R, P, hRP, hRm, hPG, hRlt⟩ |
            ⟨R, P₁, P₂, hRP, hRm, hP1G, hP2G, hRlt, hP1gt, hP2gt, hP1le⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨S_b, hSb, hlo, hhi⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P, hRP, hRm, hPG, hRlt⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P₁, P₂, hRP, hRm,
            (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP1G).1).irreducible,
            (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP2G).1).irreducible,
            hRlt, hP1gt, hP2gt, hP1le⟩)
    have hsplit : (∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) ≤
        (∑ F₁ ∈ S_II, |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_i, |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_iia, |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_iib, |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) := by
      have hU := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun F₁ : Char2Chowla.Part16.MonicDeg m => |(oddHypercubeFibreSum m V F₁.1 : ℝ)|)
        hcover (fun _ _ _ => abs_nonneg _)
      have hle : ∀ A B : Finset (Char2Chowla.Part16.MonicDeg m),
          (∑ F₁ ∈ A ∪ B, |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) ≤
            (∑ F₁ ∈ A, |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) + ∑ F₁ ∈ B, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| :=
        fun A B => Char2Chowla.Part21a3.sum_union_le_of_nonneg A B
          (fun F₁ => |(oddHypercubeFibreSum m V F₁.1 : ℝ)|) (fun _ => abs_nonneg _)
      linarith [hle (S_II ∪ S_i ∪ S_iia) S_iib, hle (S_II ∪ S_i) S_iia, hle S_II S_i]
    have hR2 : (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_II, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤
        64 * Csf ^ 2 / (m : ℝ) := by
      have hpow : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m := by rw [← pow_add]; congr 1; omega
      have hcard := Char2Chowla.Part21a3.sqfull_monic_filter_card_le (d := m) (hstar := Char2Chowla.Part19b.hStar m) hhs_lt.le
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((S_II.card : ℝ) * (2 : ℝ) ^ (m + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _F₁ ∈ S_II, (2 : ℝ) ^ (m + 1) :=
                  Finset.sum_le_sum (fun F₁ _ => by rw [← Int.cast_abs]; exact_mod_cast abs_oddHypercubeFibreSum_le_pow m V F₁.1)
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (1 / (2 : ℝ) ^ m) * (S_II.card : ℝ) := by rw [hpow]; field_simp
        _ ≤ (1 / (2 : ℝ) ^ m) * (Csf ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = Csf ^ 2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) := by field_simp
        _ ≤ Csf ^ 2 * (64 / (m : ℝ)) := mul_le_mul_of_nonneg_left h2hs (by positivity)
        _ = 64 * Csf ^ 2 / (m : ℝ) := by ring
    have hRi := odd_hyper_case_i V hd hm16 hHm hKmK hj1 h2j
    have hRiia := odd_hyper_case_iia V hd hm16 hHm hj3
    have hRiib := odd_hyper_case_iib V hm16 (by change m / 4 ≤ LambdaOddd d m - j0d d m; omega) hprod
    have hC0 : (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤ C0 / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsplit (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m + 1))
      have : C0 / (m : ℝ) = 64 * Csf ^ 2 / (m : ℝ) + 4 * (2 : ℝ) ^ (hyperK d - 1) / (m : ℝ) +
          8 * (hyperK d : ℝ) * Csf / (m : ℝ) + 16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) := by
        dsimp only [C0]; ring
      linarith
    exact hC0.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : m ≤ M₀)
    have htriv : (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(oddHypercubeFibreSum m V F₁.1 : ℝ)| ≤ 1 := by
      have hpow : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) := by rw [← pow_add]; congr 1; omega
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _F₁ : Char2Chowla.Part16.MonicDeg m, (2 : ℝ) ^ (m + 1) :=
                  Finset.sum_le_sum (fun F₁ _ => by rw [← Int.cast_abs]; exact_mod_cast abs_oddHypercubeFibreSum_le_pow m V F₁.1)
              _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) := by
                  rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]; simp
        _ = 1 := by rw [hpow]; field_simp
    calc _ ≤ 1 := htriv
      _ ≤ (M₀ : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hm_le
      _ ≤ max C0 (M₀ : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le

end OddHypercubeAssembly

/-! ## §4. Theorem 1.2(i) (All `d ≥ 1`, All `n ≥ 1`) & `d = 2` 4-Point Parallelogram Corollary -/

section Theorem12Headline

open scoped Classical

/-- **Even-degree Theorem 1.2(i) (NO `ε`, NO Chebotarev/Weil)**:
for every `d ≥ 1` and `d`-dim `𝔽₂`-subspace `V`, `|fullSpaceHypercubeCorr (2 * m) V| ≤ C / (2 * m)`. -/
theorem theorem_1_2_even_expOne (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |fullSpaceHypercubeCorr (2 * m) V| ≤ C / ((2 * m : ℕ) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := even_hypercube_l1_expOne V hd
  refine ⟨2 * C, by linarith, fun m hm => ?_⟩
  rw [fullSpaceHypercubeCorr_even_frobenius m hm V, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m))]
  have h1 := (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans (hbound m hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  calc _ ≤ C / (m : ℝ) := h1
    _ = 2 * C / ((2 * m : ℕ) : ℝ) := by push_cast; field_simp [hm_pos.ne']

/-- **Odd-degree Theorem 1.2(i) (NO `ε`, NO Chebotarev/Weil)**:
for every `d ≥ 1` and `d`-dim `𝔽₂`-subspace `V`, `|fullSpaceHypercubeCorr (2 * m + 1) V| ≤ C / (2 * m + 1)`. -/
theorem theorem_1_2_odd_expOne (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      |fullSpaceHypercubeCorr (2 * m + 1) V| ≤ C / ((2 * m + 1 : ℕ) : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := odd_hypercube_l1_expOne V hd
  refine ⟨max (3 * C) 1, lt_of_lt_of_le (by linarith) (le_max_left _ _), fun m => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have h1 := abs_fullSpaceHypercubeCorr_le_one 1 V
    have hle : (1 : ℝ) ≤ max (3 * C) 1 := le_max_right _ _
    simpa using h1.trans hle
  · have hm1 : 1 ≤ m := by omega
    rw [fullSpaceHypercubeCorr_odd_frobenius m V, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m + 1))]
    have h1 := (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans (hbound m hm1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
    have hle3 : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ 3 * m)
    calc _ ≤ C / (m : ℝ) := h1
      _ ≤ 3 * C / ((2 * m + 1 : ℕ) : ℝ) := by rw [div_le_div_iff₀ hm_pos h2m1_pos]; nlinarith
      _ ≤ max (3 * C) 1 / ((2 * m + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) h2m1_pos.le

/-- **Unified All-Degree Theorem 1.2(i) (`thm:full-parallelogram(i)`)**:
for every `d ≥ 1`, every `d`-dimensional `𝔽₂`-subspace `V ⊆ (ZMod 2)[X]`, and **all `n ≥ 1`**
(both even and odd), there exists `C > 0` such that `|fullSpaceHypercubeCorr n V| ≤ C / n`
(completely elementary, NO `ε`, NO Chebotarev density theorem, NO Weil Riemann Hypothesis). -/
theorem theorem_1_2_i_hypercube_expOne_all_pos (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |fullSpaceHypercubeCorr n V| ≤ C / (n : ℝ) := by
  obtain ⟨Ce, hCe, he⟩ := theorem_1_2_even_expOne V hd
  obtain ⟨Co, hCo, ho⟩ := theorem_1_2_odd_expOne V hd
  refine ⟨max Ce Co, lt_of_lt_of_le hCe (le_max_left _ _), fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m] at hn ⊢
    exact (he m (by omega)).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · exact (ho m).trans (div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

/-- **Basis-form Theorem 1.2(i)**: for every `d ≥ 1` and every `𝔽₂`-linearly independent
tuple `v : Fin d → (ZMod 2)[X]`, the spanned `2^d`-point hypercube `V = span (range v)`
satisfies `|fullSpaceHypercubeCorr n V| ≤ C / n` for all `n ≥ 1`. -/
theorem theorem_1_2_i_hypercube_basis_expOne_all_pos {d : ℕ} (hd : 1 ≤ d)
    (v : Fin d → (ZMod 2)[X]) (hv : LinearIndependent (ZMod 2) v) :
    let V : Submodule (ZMod 2) (ZMod 2)[X] := Submodule.span (ZMod 2) (Set.range v)
    let _ : FiniteDimensional (ZMod 2) V := FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range v)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |fullSpaceHypercubeCorr n V| ≤ C / (n : ℝ) := by
  intro V _
  have hdim : Module.finrank (ZMod 2) V = d := by
    rw [finrank_span_eq_card hv, Fintype.card_fin]
  exact theorem_1_2_i_hypercube_expOne_all_pos V (by omega)

/-- **Corollary (`d = 2`, 4-point square parallelogram at exponent `1`, all `n ≥ 1`, NO `ε`)**:
for any `𝔽₂`-linearly independent `δ₁, δ₂ ∈ (ZMod 2)[X]` (i.e. `δ₁ ≠ 0`, `δ₂ ≠ 0`, `δ₁ ≠ δ₂`),
there exists `C > 0` such that for every `n ≥ 1`,
`(1 / 2^n) |∑_{F ∈ M_n} μ(F) μ(F + δ₁²) μ(F + δ₂²) μ(F + (δ₁ + δ₂)²)| ≤ C / n`. -/
theorem corollary_1_2_i_parallelogram_4pt_expOne_all_pos (δ₁ δ₂ : (ZMod 2)[X])
    (h1 : δ₁ ≠ 0) (h2 : δ₂ ≠ 0) (h12 : δ₁ ≠ δ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (1 / (2 : ℝ) ^ n) *
        |∑ F : Char2Chowla.Part16.MonicDeg n,
          ((Char2Chowla.Part5.muZMod2 F.1 *
            Char2Chowla.Part5.muZMod2 (F.1 + δ₁ ^ 2) *
            Char2Chowla.Part5.muZMod2 (F.1 + δ₂ ^ 2) *
            Char2Chowla.Part5.muZMod2 (F.1 + (δ₁ + δ₂) ^ 2) : ℤ) : ℝ)| ≤ C / (n : ℝ) := by
  let v : Fin 2 → (ZMod 2)[X] := ![δ₁, δ₂]
  have hv : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g 0 • δ₁ + g 1 • δ₂ = 0 := by simpa [v, Fin.sum_univ_two] using hg
    have hg0 : g 0 = 0 := by
      rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g 0)) with h0 | h0 <;>
      rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g 1)) with h1' | h1'
      · exact h0
      · exact h0
      · rw [h0, h1', one_smul, zero_smul, add_zero] at hsum; exact absurd hsum h1
      · rw [h0, h1', one_smul, one_smul] at hsum
        exact absurd ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp hsum) h12
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_smul, zero_add] at hsum
      rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (g 1)) with h1' | h1'
      · exact h1'
      · rw [h1', one_smul] at hsum; exact absurd hsum h2
    fin_cases i
    · exact hg0
    · exact hg1
  let V : Submodule (ZMod 2) (ZMod 2)[X] := Submodule.span (ZMod 2) (Set.range v)
  have _ : FiniteDimensional (ZMod 2) V := FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range v)
  have hVfin : hypercubeFinset V = {0, δ₁, δ₂, δ₁ + δ₂} := by
    ext ν
    rw [mem_hypercubeFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    have hspan : ν ∈ V ↔ ∃ a b : ZMod 2, a • δ₁ + b • δ₂ = ν := by
      dsimp only [V]
      rw [Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨c, hc⟩; exact ⟨c 0, c 1, by simpa [v, Fin.sum_univ_two] using hc⟩
      · rintro ⟨a, b, hab⟩; exact ⟨![a, b], by simpa [v, Fin.sum_univ_two] using hab⟩
    rw [hspan]
    constructor
    · rintro ⟨a, b, rfl⟩
      rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) a) with rfl | rfl <;>
      rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) b) with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, by simp⟩
      · exact ⟨1, 0, by simp⟩
      · exact ⟨0, 1, by simp⟩
      · exact ⟨1, 1, by simp⟩
  have h12ne : δ₁ + δ₂ ≠ 0 := fun h => h12 ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h)
  have hprod_eq : ∀ F : (ZMod 2)[X],
      ∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F + ν ^ 2) =
        Char2Chowla.Part5.muZMod2 F * Char2Chowla.Part5.muZMod2 (F + δ₁ ^ 2) *
        Char2Chowla.Part5.muZMod2 (F + δ₂ ^ 2) * Char2Chowla.Part5.muZMod2 (F + (δ₁ + δ₂) ^ 2) := by
    intro F
    rw [hVfin]
    have h01 : (0 : (ZMod 2)[X]) ∉ ({δ₁, δ₂, δ₁ + δ₂} : Finset (ZMod 2)[X]) := by
      simp [h1.symm, h2.symm, h12ne.symm]
    have h12' : δ₁ ∉ ({δ₂, δ₁ + δ₂} : Finset (ZMod 2)[X]) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, fun h => h2 (add_left_cancel (by rw [← h, add_zero]))⟩
    have h23 : δ₂ ∉ ({δ₁ + δ₂} : Finset (ZMod 2)[X]) := by
      simp only [Finset.mem_singleton]
      exact fun h => h1 (add_right_cancel (by rw [← h, zero_add]))
    rw [Finset.prod_insert h01, Finset.prod_insert h12', Finset.prod_insert h23, Finset.prod_singleton,
      zero_pow (by decide : 2 ≠ 0), add_zero]; ring
  obtain ⟨C, hC, hbound⟩ := theorem_1_2_i_hypercube_basis_expOne_all_pos (by decide : 1 ≤ 2) v hv
  refine ⟨C, hC, fun n hn => ?_⟩
  have hb := hbound n hn
  unfold fullSpaceHypercubeCorr at hb
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)] at hb
  have hsum_eq : (∑ F : Char2Chowla.Part16.MonicDeg n,
      ((∏ ν ∈ @hypercubeFinset (Submodule.span (ZMod 2) (Set.range v))
          (FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range v)),
        Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)) =
      ∑ F : Char2Chowla.Part16.MonicDeg n,
        ((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + δ₁ ^ 2) *
          Char2Chowla.Part5.muZMod2 (F.1 + δ₂ ^ 2) * Char2Chowla.Part5.muZMod2 (F.1 + (δ₁ + δ₂) ^ 2) : ℤ) : ℝ) :=
    Finset.sum_congr rfl (fun F _ => by
      have hinst : @hypercubeFinset (Submodule.span (ZMod 2) (Set.range v))
          (FiniteDimensional.span_of_finite (ZMod 2) (Set.finite_range v)) = hypercubeFinset V := by
        ext x; simp [mem_hypercubeFinset, V]
      rw [hinst, hprod_eq F.1])
  rw [← hsum_eq]; exact hb

end Theorem12Headline

end Char2Chowla.Part22b3
