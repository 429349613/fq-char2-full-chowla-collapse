/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25b3AKwiseSmoothAndVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25b3B. Extra-step regime densities and fibre averages
-/

namespace Char2Chowla.Part25b3

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25b1
open Char2Chowla.Part25b2A
open Char2Chowla.Part25b2
open Char2Chowla.Part25b3A
open scoped Classical

private def reg0P {L : ℕ} (h : Fin L → (ZMod 2)[X]) (j₀ hstar D₀ : ℕ) (F₁ : (ZMod 2)[X]) : Prop :=
  ∃ v ∈ fibreShifts h, hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ∨
    D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree

private def reg1P {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m_box : ℕ) (F₁ : (ZMod 2)[X]) : Prop :=
  ∃ v ∈ fibreShifts h, ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), m_box ≤ P.natDegree

private def reg2P {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m_box j₀ : ℕ) (F₁ : (ZMod 2)[X]) : Prop :=
  ∃ v₁ ∈ fibreShifts h, ∃ v₂ ∈ fibreShifts h, v₁ ≠ v₂ ∧
    (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
    (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₂), m_box - j₀ ≤ P₂.natDegree)

private def reg4biP (v₀ : (ZMod 2)[X]) (m_box : ℕ) (F₁ : (ZMod 2)[X]) : Prop :=
  ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
    P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree

private def reg3P {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m_box j₀ hstar D₀ : ℕ) (F₁ : (ZMod 2)[X]) : Prop :=
  (∀ v ∈ fibreShifts h, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧
      (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀) ∧
  (∀ v ∈ fibreShifts h, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree < m_box) ∧
  (∀ v₁ ∈ fibreShifts h, ∀ v₂ ∈ fibreShifts h, v₁ ≠ v₂ →
    ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
       (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
  (∃ P ∈ largePrimes h F₁ j₀, (m_box + 1) / 2 ≤ P.natDegree)

private def reg4P {L : ℕ} (h : Fin L → (ZMod 2)[X]) (v₀ : (ZMod 2)[X]) (m_box j₀ hstar D₀ : ℕ) (F₁ : (ZMod 2)[X]) : Prop :=
  (∀ v ∈ fibreShifts h, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧
      (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀) ∧
  ¬ reg4biP v₀ m_box F₁ ∧
  (∀ P ∈ largePrimes h F₁ j₀, P.natDegree < (m_box + 1) / 2)

private theorem regime2_extra_density {L m d m_box K_eff j₀ R : ℕ}
    (hL : 1 ≤ L) (hK1 : 1 ≤ K_eff) (hR : 2 ≤ R) (hRm : R ≤ m) (hm100 : 100 * L + 100 ≤ m)
    (hKm : 20 * L * K_eff ≤ m) (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1)
    (hgap : d + 1 - m_box ≤ 2 * K_eff) (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (hj0_R : ((j₀ + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (12 * L + 17) / (R : ℝ))
    {h : Fin L → (ZMod 2)[X]} (hv_lt_d : ∀ v ∈ fibreShifts h, v.natDegree < d) :
    let V := fibreShifts h
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
        (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg2P h m_box j₀ F₁.1)).card : ℝ) / (2 : ℝ) ^ d ≤
      (2048 + 512 * (2 : ℝ) ^ (12 * L + 17)) * Creg2 * (K_eff : ℝ) / (R : ℝ) := by
  intro V Creg2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hRmR : (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast hRm
  set Bcap := d + j₀ - m_box
  have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg2P h m_box j₀ F₁.1) ⊆
      ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
        (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
          (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))) := fun F₁ hF₁ => by
    obtain ⟨v₁, hv₁, v₂, hv₂, hne, ⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨(v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨P₁, hP₁, by dsimp only [Bcap]; omega⟩, ⟨P₂, hP₂, by dsimp only [Bcap]; omega⟩⟩⟩
  have hj0_12 : 3 * j₀ ≤ m_box / 4 := le_trans (Nat.mul_le_mul_right j₀ (by omega : 3 ≤ 2 * L + 1)) hj0_cap
  have hK20 : 20 * K_eff ≤ m := by nlinarith
  have hden_pos : (0 : ℝ) < (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) := by exact_mod_cast (by dsimp only [Bcap]; omega : 0 < (d - 2 * Bcap) / 4 - 1)
  have hfrac : ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 ≤
      (2048 + 512 * (2 : ℝ) ^ (12 * L + 17)) * (K_eff : ℝ) / (R : ℝ) := by
    have hden : (m : ℝ) / 16 ≤ (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]; exact_mod_cast (by dsimp only [Bcap]; omega : m ≤ ((d - 2 * Bcap) / 4 - 1) * 16)
    have hden_sq : (m : ℝ) ^ 2 / 256 ≤ (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hden 2; rw [div_pow] at h1; norm_num at h1; exact h1
    have hnum : ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ 8 * (K_eff : ℝ) ^ 2 + 2 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : ((Bcap + 1 : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) + ((j₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by dsimp only [Bcap]; omega : Bcap + 1 ≤ 2 * K_eff + (j₀ + 1))
      have h1sq := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [sq_nonneg (2 * (K_eff : ℝ) - ((j₀ + 1 : ℕ) : ℝ))]
    have hK_le : (K_eff : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ (K_eff : ℝ) / (R : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hR_pos]
      have hKmR : (K_eff : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : K_eff ≤ m)
      have h1 : (K_eff : ℝ) * (R : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hKmR, hRmR, hm_pos, hR_pos]
      nlinarith only [h1, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
    have hj_K : ((j₀ + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (12 * L + 17) * (K_eff : ℝ) / (R : ℝ) := by
      have hK1R : (1 : ℝ) ≤ (K_eff : ℝ) := by exact_mod_cast hK1
      exact hj0_R.trans (div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (12 * L + 17) by positivity]) hR_pos.le)
    calc ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2
        ≤ ((Bcap + 1 : ℕ) : ℝ) ^ 2 / ((m : ℝ) ^ 2 / 256) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_sq
      _ = 256 * (((Bcap + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2) := by ring
      _ ≤ 256 * (8 * ((K_eff : ℝ) ^ 2 / (m : ℝ) ^ 2) + 2 * (((j₀ + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
          exact div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 256 * (8 * ((K_eff : ℝ) / (R : ℝ)) + 2 * ((2 : ℝ) ^ (12 * L + 17) * (K_eff : ℝ) / (R : ℝ))) := by linarith
      _ = _ := by ring
  have hcard_le2 : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg2P h m_box j₀ F₁.1)).card : ℝ) ≤
      ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
        (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
          (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ) := by
    have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Nat.cast_sum] at hcast
    exact hcast.trans_eq (Finset.sum_congr rfl (fun _ _ => by congr 2; ext F₁; simp only [Finset.mem_filter]))
  calc _ ≤ (∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
            (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
            (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ)) / (2 : ℝ) ^ d :=
        div_le_div_of_nonneg_right hcard_le2 (by positivity)
    _ = ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
            (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
            (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ d := Finset.sum_div _ _ _
    _ ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
            (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)) *
            ((2048 + 512 * (2 : ℝ) ^ (12 * L + 17)) * (K_eff : ℝ) / (R : ℝ)) :=
        Finset.sum_le_sum (fun p hp => by
          have hpm := Finset.mem_filter.mp hp; have hpp := Finset.mem_product.mp hpm.1
          have hreg := regime2_density_bound hpm.2 (hv_lt_d p.1 hpp.1) (hv_lt_d p.2 hpp.2) (Bcap := Bcap) (by dsimp only [Bcap]; omega)
          have hceq : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
              (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
              (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ d ≤
              (64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
                (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)) *
                ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
            convert hreg using 3
          refine hceq.trans ?_
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfrac (by have := eulerFacSq_nonneg (p.1 + p.2); positivity))
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [Creg2]; ring

private theorem regime012_4bi_extra_bounds {L m d m_box K_eff j₀ hstar D₀ R : ℕ}
    (hL : 1 ≤ L) (hK1 : 1 ≤ K_eff) (hR : 2 ≤ R) (hRm : R ≤ m) (hm100 : 100 * L + 100 ≤ m)
    (hKm : 20 * L * K_eff ≤ m) (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (_hdm : d ≤ m)
    (hgap : d + 1 - m_box ≤ 2 * K_eff) (hj0_pos : 1 ≤ j₀) (h2j_D0 : 2 * j₀ ≤ D₀) (h2D0_d : 2 * D₀ ≤ d)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (h2hst : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (R : ℝ))
    (hkwise : 8 * (2 : ℝ) ^ (-((D₀ / (2 * j₀) : ℕ) : ℤ)) ≤ 8 / (R : ℝ))
    (hj0_R : ((j₀ + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (12 * L + 17) / (R : ℝ))
    {h : Fin L → (ZMod 2)[X]} (hv_lt_d : ∀ v ∈ fibreShifts h, v.natDegree < d)
    {v₀ : (ZMod 2)[X]} (hv₀ : v₀ ∈ fibreShifts h) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
        (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg0P h j₀ hstar D₀ F₁.1)).card : ℝ) / (2 : ℝ) ^ d ≤
      (L : ℝ) * (Csqf + 8) / (R : ℝ) ∧
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg1P h m_box F₁.1)).card : ℝ) / (2 : ℝ) ^ d ≤
      6 * (L : ℝ) * (K_eff : ℝ) / (R : ℝ) ∧
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg2P h m_box j₀ F₁.1)).card : ℝ) / (2 : ℝ) ^ d ≤
      (2048 + 512 * (2 : ℝ) ^ (12 * L + 17)) * Creg2 * (K_eff : ℝ) / (R : ℝ) ∧
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg4biP v₀ m_box F₁.1)).card : ℝ) / (2 : ℝ) ^ d ≤
      72 * (K_eff : ℝ) / (R : ℝ) := by
  intro V Csqf Creg2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hRmR : (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast hRm
  have hmb_pos : (0 : ℝ) < (m_box : ℝ) := by exact_mod_cast (by omega : 0 < m_box)
  have hmb3_pos : (0 : ℝ) < ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box / 3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg0P h j₀ hstar D₀ F₁.1) ⊆
        V.biUnion (fun v =>
          ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree)) ∪
          ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree))) := fun F₁ hF₁ => by
      obtain ⟨v, hv, h1 | h2⟩ := (Finset.mem_filter.mp hF₁).2
      · exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)⟩
    have hper : ∀ v ∈ V, ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree)).card : ℝ) +
        (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree)).card : ℝ)) / (2 : ℝ) ^ d ≤ (Csqf + 8) / (R : ℝ) := fun v hv => by
      set e := monicDegShiftEquiv (hv_lt_d v hv)
      have hsh : ∀ (P : (ZMod 2)[X] → Prop) [DecidablePred P],
          ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => P (F₁.1 + v))).card =
          ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun M => P M.1)).card := fun P _ =>
        Finset.card_bij (fun F₁ _ => e F₁) (fun F₁ hF₁ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF₁).2⟩)
          (fun _ _ _ _ h' => e.injective h') (fun M hM => ⟨e.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
            rw [heq]; exact (Finset.mem_filter.mp hM).2⟩, e.apply_symm_apply M⟩)
      rw [add_div, hsh (fun M => hstar < (Char2Chowla.Part17a.sqfullPart M).natDegree),
        hsh (fun M => D₀ < (j0SmoothSqf j₀ M).natDegree)]
      have h1 := (sqfull_monicDeg_tail d hstar).trans (mul_le_mul_of_nonneg_left h2hst (sq_nonneg _))
      have h2 := (kwise_smooth_tail_bound hj0_pos (by omega : D₀ ≤ d) h2j_D0).trans hkwise
      dsimp only [Csqf] at h1 ⊢; rw [add_div, show Csqf / (R : ℝ) = Csqf * (1 / (R : ℝ)) by ring]; linarith
    calc _ ≤ ∑ v ∈ V, ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree)).card : ℝ) +
          (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree)).card : ℝ)) / (2 : ℝ) ^ d := by
          rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_union_le _ _)))
      _ ≤ (V.card : ℝ) * ((Csqf + 8) / (R : ℝ)) := (Finset.sum_le_sum hper).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (L : ℝ) * (Csqf + 8) / (R : ℝ) := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)
  · have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg1P h m_box F₁.1) ⊆
        V.biUnion (fun v => (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)) := fun F₁ hF₁ => by
      obtain ⟨v, hv, P, hP, hPm⟩ := (Finset.mem_filter.mp hF₁).2
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P, hP, hPm⟩⟩
    have hcard_le : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg1P h m_box F₁.1)).card : ℝ) ≤
        ∑ v ∈ V, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) := by
      have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
      rw [Nat.cast_sum] at hcast
      exact hcast.trans_eq (Finset.sum_congr rfl (fun _ _ => by congr 2; ext F₁; simp only [Finset.mem_filter]))
    calc _ ≤ (∑ v ∈ V, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ)) / (2 : ℝ) ^ d :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
      _ = ∑ v ∈ V, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) / (2 : ℝ) ^ d := Finset.sum_div _ _ _
      _ ≤ (V.card : ℝ) * (6 * (K_eff : ℝ) / (R : ℝ)) := by
          refine (Finset.sum_le_sum (fun v hv => (card_monicDeg_exists_prime_ge_le (hv_lt_d v hv) (by omega)).trans ?_)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
          have h1 : ((d + 1 - m_box : ℕ) : ℝ) / (m_box : ℝ) ≤ 6 * (K_eff : ℝ) / (m : ℝ) := by
            rw [div_le_div_iff₀ hmb_pos hm_pos]
            have ha : ((d + 1 - m_box : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) := by exact_mod_cast hgap
            have hb : (m : ℝ) ≤ 3 * (m_box : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * m_box)
            nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
          exact h1.trans (div_le_div_of_nonneg_left (by positivity) hR_pos hRmR)
      _ ≤ 6 * (L : ℝ) * (K_eff : ℝ) / (R : ℝ) := by
          rw [show 6 * (L : ℝ) * (K_eff : ℝ) / (R : ℝ) = (L : ℝ) * (6 * (K_eff : ℝ) / (R : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)
  · exact regime2_extra_density hL hK1 hR hRm hm100 hKm hmb hmd hgap hj0_cap hj0_R hv_lt_d
  · have hcard_eq : ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg4biP v₀ m_box F₁.1)).card =
        ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
          ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
            P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree)).card :=
      congrArg Finset.card (by ext F₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
    rw [hcard_eq]
    refine (card_monicDeg_two_primes_sum_ge_le (hv_lt_d v₀ hv₀) (by omega)).trans ?_
    have h1 : ((d + 1 - m_box : ℕ) : ℝ) * (d : ℝ) / ((m_box / 3 : ℕ) : ℝ) ^ 2 ≤ 72 * (K_eff : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hmb3_pos 2) hm_pos]
      have hK20 : 20 * K_eff ≤ m := by nlinarith only [hL, hKm]
      have ha : ((d + 1 - m_box : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) := by exact_mod_cast hgap
      have h5d : 5 * (d : ℝ) ≤ 6 * (m_box : ℝ) := by exact_mod_cast (by omega : 5 * d ≤ 6 * m_box)
      have h5m : 5 * (m : ℝ) ≤ 11 * (m_box : ℝ) := by exact_mod_cast (by omega : 5 * m ≤ 11 * m_box)
      have h3mb : 3 * (m_box : ℝ) ≤ 10 * ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * m_box ≤ 10 * (m_box / 3))
      have hdm_prod : 25 * ((d : ℝ) * (m : ℝ)) ≤ 66 * (m_box : ℝ) ^ 2 := by nlinarith only [h5d, h5m, hmb_pos, hm_pos]
      have hmb_sq : 9 * (m_box : ℝ) ^ 2 ≤ 100 * ((m_box / 3 : ℕ) : ℝ) ^ 2 := by nlinarith only [h3mb, hmb_pos, hmb3_pos]
      have hdm_le : (d : ℝ) * (m : ℝ) ≤ 36 * ((m_box / 3 : ℕ) : ℝ) ^ 2 := by
        linarith only [hdm_prod, hmb_sq, sq_nonneg ((m_box / 3 : ℕ) : ℝ)]
      have hprod : ((d + 1 - m_box : ℕ) : ℝ) * ((d : ℝ) * (m : ℝ)) ≤ (2 * (K_eff : ℝ)) * (36 * ((m_box / 3 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul ha hdm_le (by positivity) (by positivity)
      linarith only [hprod]
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) hR_pos hRmR)

private theorem regime3_extra_L1 {L m d m_box K_eff j₀ hstar D₀ D R : ℕ}
    {h : Fin L → (ZMod 2)[X]}
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hR : 2 ≤ R) (_hK1 : 1 ≤ K_eff) (hm100 : 100 * L + 100 ≤ m)
    (hKm : 20 * L * K_eff ≤ m) (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m)
    (hgap : d + 1 - m_box ≤ 2 * K_eff) (hmR : m ≤ 2 * R * 2 ^ D)
    (hv_lt : ∀ v ∈ fibreShifts h, v.natDegree < d)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (hj0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (R : ℝ) ^ (-((8 * 2 ^ (6 * L + 2 + D) : ℕ) : ℤ)))
    (hmb14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (R : ℝ) ^ (-((8 * 2 ^ (6 * L + 2 + D) : ℕ) : ℤ)))
    (avg : Char2Chowla.Part16.MonicDeg d → ℝ)
    (hvdc : ∀ F₁ : Char2Chowla.Part16.MonicDeg d, ∀ S : AdmissibleSplit h F₁.1 m_box j₀, avg F₁ ≤ splitVdCRhsD S D) :
    let E_D : ℕ := 2 ^ (6 * L + 2 + D)
    let CtailD : ℝ := 64 * (L : ℝ) ^ 2 + 256 * (L : ℝ)
    let R3 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg3P h m_box j₀ hstar D₀ F₁.1)
    (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, avg F₁ ≤ CtailD / (R : ℝ) + 30 * (L : ℝ) * (1 + 2 * (L : ℝ)) * (E_D : ℝ) / (m : ℝ) := by
  intro E_D CtailD R3
  set V := fibreShifts h
  have hG3 : (∑ r ∈ Finset.Icc 1 (m_box / 2), (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ))) ≤ 3 * (E_D : ℝ) :=
    (geom_sum_rpow_half_le (6 * L + 2 + D) (m_box / 2)).trans (geom_inv_le_three_mul Nat.one_le_two_pow)
  have hM_mon : ∀ (F₁ : Char2Chowla.Part16.MonicDeg d), ∀ v ∈ V, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d := fun F₁ v hv => by
    have hlt : v.degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hv_lt v hv))
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv_lt v hv), F₁.2.2]⟩
  have hcard_le1 : (R3.card : ℝ) / (2 : ℝ) ^ d ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (Finset.card_le_univ R3).trans_eq (Char2Chowla.Part16.card_monic_deg_zmod2 d)
  have hpt : ∀ F₁ ∈ R3, avg F₁ ≤ CtailD / (R : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
      if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r
      then 2 * (1 + 2 * (L : ℝ)) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) else 0 := by
    intro F₁ hF₁
    obtain ⟨hn0, hlt_mb, hn2, ⟨P₀', hP₀'L, hP₀'ge⟩⟩ := (Finset.mem_filter.mp hF₁).2
    obtain ⟨P₀, hP₀L, hP₀max⟩ := Finset.exists_max_image (largePrimes h F₁.1 j₀) Polynomial.natDegree ⟨P₀', hP₀'L⟩
    have hP₀ge : (m_box + 1) / 2 ≤ P₀.natDegree := le_trans hP₀'ge (hP₀max P₀' hP₀'L)
    obtain ⟨v₁, hv₁, hP₀f⟩ := Finset.mem_biUnion.mp hP₀L
    have hP₀sf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP₀f).1).1
    have hP₀lt : P₀.natDegree < m_box := hlt_mb v₁ hv₁ P₀ hP₀sf
    have hK20 : 20 * K_eff ≤ m := by nlinarith only [hL, hKm]
    have hj0_12 : 3 * j₀ ≤ m_box / 4 := le_trans (Nat.mul_le_mul_right j₀ (by omega : 3 ≤ 2 * L + 1)) hj0_cap
    set S := buildSplitOfTarget h (F₁ := F₁.1) (m_box := m_box) (j₀ := j₀)
      (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
      (by omega) (T := {P₀}) (Finset.singleton_subset_iff.mpr hP₀L)
      (by simpa using hP₀ge) (by simpa using hP₀lt) (by simpa using (by omega : 1 ≤ P₀.natDegree))
      (fun Q hQ => by
        have hQm := Finset.mem_sdiff.mp hQ; obtain ⟨v₂, hv₂, hQf⟩ := Finset.mem_biUnion.mp hQm.1
        by_cases heqv : v₂ = v₁
        · subst heqv
          have hne : Q ≠ P₀ := fun h => hQm.2 (Finset.mem_singleton.mpr h)
          have hQsf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hQf).1).1
          have hcop := (Char2Chowla.Part17a.prime_of_mem_irredSupp hQsf).irreducible.coprime_iff_not_dvd.mpr
            (fun hd => hne (Char2Chowla.Part17a.prime_dvd_prime_eq (Char2Chowla.Part17a.prime_of_mem_irredSupp hQsf)
              (Char2Chowla.Part17a.prime_of_mem_irredSupp hP₀sf) hd))
          have hdvd : Q * P₀ ∣ F₁.1 + v₂ := hcop.mul_dvd
            ((Char2Chowla.Part17a.dvd_iff_mult_pos (Char2Chowla.Part17a.prime_of_mem_irredSupp hQsf) (hM_mon F₁ v₂ hv₂).1.ne_zero).mpr
              (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hQsf))
            ((Char2Chowla.Part17a.dvd_iff_mult_pos (Char2Chowla.Part17a.prime_of_mem_irredSupp hP₀sf) (hM_mon F₁ v₂ hv₂).1.ne_zero).mpr
              (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₀sf))
          have hle := Polynomial.natDegree_le_of_dvd hdvd (hM_mon F₁ v₂ hv₂).1.ne_zero
          rw [Polynomial.natDegree_mul (Char2Chowla.Part17a.prime_of_mem_irredSupp hQsf).ne_zero
            (Char2Chowla.Part17a.prime_of_mem_irredSupp hP₀sf).ne_zero, (hM_mon F₁ v₂ hv₂).2] at hle
          omega
        · by_contra hbig; push Not at hbig
          have hQsf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hQf).1).1
          have hQle := hP₀max Q hQm.1
          exact hn2 v₁ hv₁ v₂ hv₂ (Ne.symm heqv) ⟨⟨P₀, hP₀sf, by omega⟩, ⟨Q, hQsf, by omega⟩⟩)
    have ⟨hBs_len, hBs_sum⟩ := greedyBinPack_largePrimes_bounds hL hKm hmb hdm hgap hj0_cap h F₁ (hM_mon F₁) {P₀}
    have hRdeg := (smallBadMod_props h (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2.1
    have hω1 : (Char2Chowla.Part17a.irredSupp S.Qstar).card = 1 := by
      show (Char2Chowla.Part17a.irredSupp (∏ P ∈ ({P₀} : Finset (ZMod 2)[X]), P)).card = 1
      rw [irredSupp_prod_primes_aux _ (fun P hP => by rw [Finset.mem_singleton.mp hP]; exact Char2Chowla.Part17a.prime_of_mem_irredSupp hP₀sf), Finset.card_singleton]
    have hQdeg : S.Qstar.natDegree = P₀.natDegree := by show (∏ P ∈ ({P₀} : Finset (ZMod 2)[X]), P).natDegree = _; simp
    have hbound := (hvdc F₁ S).trans (extraStepVdCRHS_le_of_params hL hD hR hmR S hBs_len hBs_sum (by omega)
      (by show m_box / 14 + 2 * (smallBadMod h F₁.1 j₀).natDegree ≤ m_box; omega) hj0 hmb14)
    rw [hω1, pow_one, hQdeg] at hbound
    set r := m_box - P₀.natDegree
    have hsingle := Finset.single_le_sum (f := fun r' => if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), P.natDegree = m_box - r'
        then 2 * (1 + 2 * (L : ℝ)) * (2 : ℝ) ^ (-(r' : ℝ) / (E_D : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr (show 1 ≤ r ∧ r ≤ m_box / 2 by dsimp only [r]; omega))
    rw [ite_eq_left ⟨P₀, hP₀sf, by dsimp only [r]; omega⟩] at hsingle
    have houter := hsingle.trans (Finset.single_le_sum (f := fun v => ∑ r' ∈ Finset.Icc 1 (m_box / 2),
        if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r'
        then 2 * (1 + 2 * (L : ℝ)) * (2 : ℝ) ^ (-(r' : ℝ) / (E_D : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) hv₁)
    linarith
  calc (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, avg F₁
      ≤ (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, (CtailD / (R : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
          if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r
          then 2 * (1 + 2 * (L : ℝ)) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ ≤ CtailD / (R : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
          (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
            ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r)).card : ℝ) / (2 : ℝ) ^ d *
          (2 * (1 + 2 * (L : ℝ)) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc, one_div_mul_eq_div]
        refine add_le_add ((mul_le_mul_of_nonneg_right hcard_le1 (by positivity)).trans_eq (one_mul _)) ?_
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum (fun v _ => ?_)
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum (fun r _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_eq_div]
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (by positivity)
        exact_mod_cast Finset.card_le_card (fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2)
    _ ≤ CtailD / (R : ℝ) + ∑ _v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
          (5 / (m : ℝ)) * (2 * (1 + 2 * (L : ℝ)) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ))) :=
        add_le_add le_rfl (Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun r hr => by
          have hrm := Finset.mem_Icc.mp hr; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hmr_pos : (0 : ℝ) < ((m_box - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box - r)
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hstep := card_monicDeg_exists_prime_deg_le (hv_lt v hv) (by omega : 1 ≤ m_box - r) (by omega : m_box - r ≤ d)
          have h5 : (m : ℝ) ≤ 5 * ((m_box - r : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 5 * (m_box - r))
          have hdiv : 1 / ((m_box - r : ℕ) : ℝ) ≤ 5 / (m : ℝ) := (div_le_div_iff₀ hmr_pos hm_pos).mpr (by linarith only [h5])
          have hstep' : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
              (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r)).card : ℝ) / (2 : ℝ) ^ d ≤
              1 / ((m_box - r : ℕ) : ℝ) := by convert hstep using 3
          exact hstep'.trans hdiv)))
    _ = CtailD / (R : ℝ) + (V.card : ℝ) * ((5 / (m : ℝ)) * (2 * (1 + 2 * (L : ℝ))) *
          ∑ r ∈ Finset.Icc 1 (m_box / 2), (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ))) := by
        congr 1; simp_rw [← mul_assoc, ← Finset.mul_sum]; rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ CtailD / (R : ℝ) + (L : ℝ) * ((5 / (m : ℝ)) * (2 * (1 + 2 * (L : ℝ))) * (3 * (E_D : ℝ))) :=
        add_le_add le_rfl (mul_le_mul (by exact_mod_cast fibreShifts_card_le h)
          (mul_le_mul_of_nonneg_left hG3 (by positivity)) (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity))
    _ = _ := by ring

private theorem regime4a_main_bound {L R m_box j₀ ω r E_D : ℕ}
    (hL : 1 ≤ L) (hR : 2 ≤ R) (hED : 1 ≤ E_D) (hm196 : 196 ≤ m_box)
    (hωj : ω * j₀ ≤ m_box) (hj0_60 : 60 * L * E_D ≤ j₀) (hr14 : m_box / 14 ≤ r)
    (hmb14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) :
    2 * (1 + (2 * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) ≤ 4 / (R : ℝ) := by
  have hED_pos : (0 : ℝ) < (E_D : ℝ) := by exact_mod_cast hED
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have h4a_nat : 4 * L * E_D * ω ≤ m_box / 14 := by
    have h15 : 15 * (4 * L * E_D * ω) ≤ m_box := by
      calc 15 * (4 * L * E_D * ω) = ω * (60 * L * E_D) := by ring
        _ ≤ ω * j₀ := Nat.mul_le_mul_left ω hj0_60
        _ ≤ m_box := hωj
    have hdiv := Nat.div_add_mod m_box 14; have hmod := Nat.mod_lt m_box (by decide : 0 < 14)
    have hge14 : 14 ≤ m_box / 14 := (Nat.le_div_iff_mul_le (by decide : 0 < 14)).mpr hm196
    omega
  have h2L_le : (2 * (L : ℝ)) ^ ω ≤ (2 : ℝ) ^ ((r : ℝ) / (2 * (E_D : ℝ))) := by
    have h2L_pow : 2 * (L : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by exact_mod_cast (Nat.lt_two_pow_self.le : 2 * L ≤ 2 ^ (2 * L))
    calc (2 * (L : ℝ)) ^ ω ≤ ((2 : ℝ) ^ (2 * L)) ^ ω := pow_le_pow_left₀ (by positivity) h2L_pow ω
      _ = (2 : ℝ) ^ ((2 * L * ω : ℕ) : ℝ) := by rw [← pow_mul, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((r : ℝ) / (2 * (E_D : ℝ))) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast (by linarith : 2 * L * ω * (2 * E_D) ≤ r)
  have hhalf_le : (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) ≤ 1 / (R : ℝ) := by
    have h1 : (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) ≤ (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℝ) / (2 * (E_D : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (neg_le_neg (by exact_mod_cast hr14)) (by positivity))
    have h2 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℝ) / (2 * (E_D : ℝ))) =
        ((2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ))) ^ (1 / (2 * (E_D : ℝ))) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1
      simp only [Int.cast_neg, Int.cast_natCast]; ring
    have h3 : ((R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) ^ (1 / (2 * (E_D : ℝ))) = (R : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul hR_pos.le]; congr 1; push_cast; field_simp; ring
    have h4 : (R : ℝ) ^ (-4 : ℝ) ≤ 1 / (R : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hR_ge1 (by norm_num)
    exact h1.trans (h2.trans_le ((Real.rpow_le_rpow (by positivity) hmb14 (by positivity)).trans (h3.trans_le h4)))
  have hsplit : (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) =
      (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) * (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hprod1 : (2 * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) ≤ 1 := by
    calc _ ≤ (2 : ℝ) ^ ((r : ℝ) / (2 * (E_D : ℝ))) * (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) :=
          mul_le_mul_of_nonneg_right h2L_le (by positivity)
      _ = 1 := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show (r : ℝ) / (2 * (E_D : ℝ)) + -(r : ℝ) / (2 * (E_D : ℝ)) = 0 by ring, Real.rpow_zero]
  have hhalf_le1 : (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) ≤ 1 :=
    hhalf_le.trans (div_le_one_of_le₀ hR_ge1 hR_pos.le)
  rw [hsplit]
  have h1 : (1 + (2 * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) ≤ 2 := by linarith
  calc 2 * (1 + (2 * (L : ℝ)) ^ ω) * ((2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) * (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))))
      = 2 * ((1 + (2 * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ)))) * (2 : ℝ) ^ (-(r : ℝ) / (2 * (E_D : ℝ))) := by ring
    _ ≤ 2 * 2 * (1 / (R : ℝ)) := mul_le_mul (by linarith) hhalf_le (by positivity) (by norm_num)
    _ = 4 / (R : ℝ) := by ring

private theorem regime4_average_extra_bound {L m d m_box R E_D : ℕ}
    {v₀ : (ZMod 2)[X]} (hm400 : 400 * L + 400 ≤ m) (hmb : m / 2 ≤ m_box)
    (hmd : m_box ≤ d + 1) (hv₀deg : v₀.natDegree < d)
    (R4 : Finset (Char2Chowla.Part16.MonicDeg d)) (avg : Char2Chowla.Part16.MonicDeg d → ℝ)
    (CtailD : ℝ) (hconst : 0 ≤ (CtailD + 4) / (R : ℝ))
    (hG3 : (∑ r ∈ Finset.Icc 1 (m_box / 2), (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ))) ≤ 3 * (E_D : ℝ))
    (hpt : ∀ F₁ ∈ R4, avg F₁ ≤ (CtailD + 4) / (R : ℝ) + ∑ r ∈ Finset.Icc 1 (m_box / 2),
      ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
        if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
        then 2 * (1 + (2 * (L : ℝ)) ^ 2) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) else 0) :
    (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁ ≤ (CtailD + 4) / (R : ℝ) + 156 * (1 + (2 * (L : ℝ)) ^ 2) * (E_D : ℝ) / (m : ℝ) := by
  have hcard_le1 : (R4.card : ℝ) / (2 : ℝ) ^ d ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast (Finset.card_le_univ R4).trans_eq (Char2Chowla.Part16.card_monic_deg_zmod2 d)
  calc (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁
      ≤ (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, ((CtailD + 4) / (R : ℝ) + ∑ r ∈ Finset.Icc 1 (m_box / 2),
          ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
            if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
                P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
            then 2 * (1 + (2 * (L : ℝ)) ^ 2) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ ≤ (CtailD + 4) / (R : ℝ) + ∑ r ∈ Finset.Icc 1 (m_box / 2),
          ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
            (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
              ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
                P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁)).card : ℝ) / (2 : ℝ) ^ d *
            (2 * (1 + (2 * (L : ℝ)) ^ 2) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ))) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc, one_div_mul_eq_div]
        refine add_le_add ((mul_le_mul_of_nonneg_right hcard_le1 hconst).trans_eq (one_mul _)) ?_
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum (fun r _ => ?_)
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum (fun p₁ _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_eq_div]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)) (by positivity)) (by positivity)
    _ ≤ (CtailD + 4) / (R : ℝ) + ∑ r ∈ Finset.Icc 1 (m_box / 2),
          (26 / (m : ℝ)) * (2 * (1 + (2 * (L : ℝ)) ^ 2) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ))) := by
        refine add_le_add le_rfl (Finset.sum_le_sum (fun r hr => ?_))
        have hrm := Finset.mem_Icc.mp hr; rw [← Finset.sum_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hmb_pos : (0 : ℝ) < (m_box : ℝ) := by exact_mod_cast (by omega : 0 < m_box)
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        calc ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
              (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
                ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
                  P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁)).card : ℝ) / (2 : ℝ) ^ d
            ≤ ∑ _p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3), 26 / ((m : ℝ) * (m_box : ℝ)) :=
              Finset.sum_le_sum (fun p₁ hp₁ => by
                have hpm := Finset.mem_Icc.mp hp₁
                have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 0 < p₁)
                have hp2_pos : (0 : ℝ) < ((m_box - r - p₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box - r - p₁)
                exact (card_monicDeg_exists_two_primes_deg_le hv₀deg (by omega) (by omega) (by omega)).trans
                  ((div_le_div_iff₀ (mul_pos hp1_pos hp2_pos) (mul_pos hm_pos hmb_pos)).mpr (by
                    have hp1 : m_box / 3 ≤ p₁ := hpm.1
                    have hp2 : m_box / 3 ≤ m_box - r - p₁ := by omega
                    have h3 : m_box ≤ 3 * (m_box / 3) + 2 := by omega
                    have hsq : (m_box / 3) * (m_box / 3) ≤ p₁ * (m_box - r - p₁) := Nat.mul_le_mul hp1 hp2
                    have hnat : m * m_box ≤ 26 * (p₁ * (m_box - r - p₁)) := by
                      nlinarith only [hsq, h3, show m ≤ 2 * m_box + 1 by omega, show 200 ≤ m_box by omega]
                    have hR' : (m : ℝ) * (m_box : ℝ) ≤ 26 * ((p₁ : ℝ) * ((m_box - r - p₁ : ℕ) : ℝ)) := by exact_mod_cast hnat
                    linarith only [hR'])))
          _ = (((Finset.Icc (m_box / 3) (m_box - r - m_box / 3)).card : ℕ) : ℝ) * (26 / ((m : ℝ) * (m_box : ℝ))) := by simp
          _ ≤ (m_box : ℝ) * (26 / ((m : ℝ) * (m_box : ℝ))) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc (m_box / 3) (m_box - r - m_box / 3)).card ≤ m_box)) (by positivity)
          _ = 26 / (m : ℝ) := by field_simp [hmb_pos.ne', hm_pos.ne']
    _ = (CtailD + 4) / (R : ℝ) + (26 / (m : ℝ)) * (2 * (1 + (2 * (L : ℝ)) ^ 2)) *
          ∑ r ∈ Finset.Icc 1 (m_box / 2), (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) := by
        congr 1; simp_rw [← mul_assoc, ← Finset.mul_sum]
    _ ≤ (CtailD + 4) / (R : ℝ) + (26 / (m : ℝ)) * (2 * (1 + (2 * (L : ℝ)) ^ 2)) * (3 * (E_D : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hG3 (by positivity))
    _ = _ := by ring

private theorem regime4_extra_L1 {L m d m_box K_eff j₀ hstar D₀ D R : ℕ}
    {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hR : 2 ≤ R) (_hK1 : 1 ≤ K_eff) (hm400 : 400 * L + 400 ≤ m)
    (hKm : 20 * L * K_eff ≤ m) (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m)
    (hgap : d + 1 - m_box ≤ 2 * K_eff) (hmR : m ≤ 2 * R * 2 ^ D) (hv₀ : v₀ ∈ fibreShifts h)
    (hv_lt : ∀ v ∈ fibreShifts h, v.natDegree < d)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (hj0_60 : 60 * L * 2 ^ (6 * L + 2 + D) ≤ j₀)
    (hj0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (R : ℝ) ^ (-((8 * 2 ^ (6 * L + 2 + D) : ℕ) : ℤ)))
    (hmb14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (R : ℝ) ^ (-((8 * 2 ^ (6 * L + 2 + D) : ℕ) : ℤ)))
    (avg : Char2Chowla.Part16.MonicDeg d → ℝ)
    (hvdc : ∀ F₁ : Char2Chowla.Part16.MonicDeg d, ∀ S : AdmissibleSplit h F₁.1 m_box j₀, avg F₁ ≤ splitVdCRhsD S D) :
    let E_D : ℕ := 2 ^ (6 * L + 2 + D)
    let CtailD : ℝ := 64 * (L : ℝ) ^ 2 + 256 * (L : ℝ)
    let R4 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => reg4P h v₀ m_box j₀ hstar D₀ F₁.1)
    (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁ ≤ (CtailD + 4) / (R : ℝ) + 156 * (1 + (2 * (L : ℝ)) ^ 2) * (E_D : ℝ) / (m : ℝ) := by
  intro E_D CtailD R4
  set V := fibreShifts h
  have hG3 : (∑ r ∈ Finset.Icc 1 (m_box / 2), (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ))) ≤ 3 * (E_D : ℝ) :=
    (geom_sum_rpow_half_le (6 * L + 2 + D) (m_box / 2)).trans (geom_inv_le_three_mul Nat.one_le_two_pow)
  have hM_mon : ∀ (F₁ : Char2Chowla.Part16.MonicDeg d), ∀ v ∈ V, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d := fun F₁ v hv => by
    have hlt : v.degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hv_lt v hv))
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv_lt v hv), F₁.2.2]⟩
  have hpt : ∀ F₁ ∈ R4, avg F₁ ≤ (CtailD + 4) / (R : ℝ) + ∑ r ∈ Finset.Icc 1 (m_box / 2),
      ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
        if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
        then 2 * (1 + (2 * (L : ℝ)) ^ 2) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) else 0 := by
    intro F₁ hF₁
    obtain ⟨hn0, hn4bi, hall_lt⟩ := (Finset.mem_filter.mp hF₁).2
    set Ssf := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v₀))
    set S1 := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h))
    have hS1_sub : S1 ⊆ largePrimes h F₁.1 j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
    have hS1_sum : (m_box + 1) / 2 ≤ ∑ P ∈ S1, P.natDegree := by
      have hM0 := (hM_mon F₁ v₀ hv₀).1; have hMd := (hM_mon F₁ v₀ hv₀).2
      have hsf_deg : (Char2Chowla.Part17a.sqfreePart (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
        conv_lhs => rw [sqfreePart_eq_prod_irredSupp_aux (F₁.1 + v₀)]
        exact Polynomial.natDegree_prod_of_monic Ssf _ (fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero)
      have hfac : (F₁.1 + v₀).natDegree = (Char2Chowla.Part17a.sqfreePart (F₁.1 + v₀)).natDegree + (Char2Chowla.Part17a.sqfullPart (F₁.1 + v₀)).natDegree := by
        conv_lhs => rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hM0.ne_zero]
        exact Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero _) (Char2Chowla.Part17a.sqfullPart_ne_zero _)
      have hrest_le : (∑ P ∈ Ssf \ S1, P.natDegree) ≤ (badShiftPoly h).natDegree + D₀ := by
        have hsub : Ssf \ S1 ⊆ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪ Ssf.filter (fun P => P ∣ badShiftPoly h) := fun P hP => by
          have hm' := Finset.mem_sdiff.mp hP
          by_cases h1 : P.natDegree ≤ j₀
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm'.1, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm'.1, by by_contra hnb; exact hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, by omega, hnb⟩)⟩)
        have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), P.natDegree) ≤ (badShiftPoly h).natDegree := by
          have hpr : ∀ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), Prime P := fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
          have hdvd : (∏ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), P) ∣ badShiftPoly h := by
            rw [Char2Chowla.Part17a.prod_primes_dvd_iff _ hpr]; exact fun P hP => (Finset.mem_filter.mp hP).2
          have hle := Polynomial.natDegree_le_of_dvd hdvd (badShiftPoly_monic h).ne_zero
          rwa [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hpr P hP).ne_zero)] at hle
        have hsm_eq : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) = (j0SmoothSqf j₀ (F₁.1 + v₀)).natDegree := by
          unfold j0SmoothSqf; symm
          exact Polynomial.natDegree_prod_of_monic _ _ (fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
        have h1' := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub
        have h2' := Finset.sum_union_inter (s₁ := Ssf.filter (fun P => P.natDegree ≤ j₀)) (s₂ := Ssf.filter (fun P => P ∣ badShiftPoly h)) (f := Polynomial.natDegree)
        have hD0v := (hn0 v₀ hv₀).2; omega
      have hpart := Finset.sum_sdiff (show S1 ⊆ Ssf from Finset.filter_subset _ Ssf) (f := Polynomial.natDegree)
      have hsqv := (hn0 v₀ hv₀).1; have h1h : hstar ≤ L * hstar := Nat.le_mul_of_pos_left _ hL
      have h1d : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left _ hL; omega
    have hRdeg := (smallBadMod_props h (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2.1
    have hBs_all : ∀ T : Finset (ZMod 2)[X],
        (greedyBinPack (m_box - j₀) ((largePrimes h F₁.1 j₀ \ T).toList)).length ≤ 2 * L ∧
        (∑ r : Fin (greedyBinPack (m_box - j₀) ((largePrimes h F₁.1 j₀ \ T).toList)).length,
          (Char2Chowla.Part17a.irredSupp (greedyBinPack (m_box - j₀) ((largePrimes h F₁.1 j₀ \ T).toList))[r.1]).card) ≤ L * m :=
      fun T => greedyBinPack_largePrimes_bounds hL hKm hmb hdm hgap hj0_cap h F₁ (hM_mon F₁) T
    by_cases hgt1 : 1 < (S1.filter (fun P => m_box / 3 < P.natDegree)).card
    · obtain ⟨P₁, hP₁f, P₂, hP₂f, hne⟩ := Finset.one_lt_card.mp hgt1
      have hP₁S := (Finset.mem_filter.mp hP₁f).1; have hP₁ge : m_box / 3 ≤ P₁.natDegree := le_of_lt (Finset.mem_filter.mp hP₁f).2
      have hP₂S := (Finset.mem_filter.mp hP₂f).1; have hP₂ge : m_box / 3 ≤ P₂.natDegree := le_of_lt (Finset.mem_filter.mp hP₂f).2
      have hP1sf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP₁S).1).1
      have hP2sf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP₂S).1).1
      have hsum_lt : P₁.natDegree + P₂.natDegree < m_box := by
        by_contra hge; push Not at hge; exact hn4bi ⟨P₁, hP1sf, P₂, hP2sf, hne, hP₁ge, hP₂ge, hge⟩
      have hTsub : ({P₁, P₂} : Finset (ZMod 2)[X]) ⊆ largePrimes h F₁.1 j₀ := fun P hP => by
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hS1_sub hP₁S
        · rw [Finset.mem_singleton.mp hP']; exact hS1_sub hP₂S
      have hTdeg : (∑ P ∈ ({P₁, P₂} : Finset (ZMod 2)[X]), P.natDegree) = P₁.natDegree + P₂.natDegree := Finset.sum_pair hne
      set S := buildSplitOfTarget h (F₁ := F₁.1) (m_box := m_box) (j₀ := j₀)
        (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
        (by omega) hTsub (by rw [hTdeg]; omega) (by rw [hTdeg]; omega) (by rw [hTdeg]; omega)
        (fun Q hQ => by
          have := hall_lt Q (Finset.mem_sdiff.mp hQ).1
          have : j₀ ≤ m_box / 4 := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * L + 1)) hj0_cap; omega)
      have hω2 : (Char2Chowla.Part17a.irredSupp S.Qstar).card = 2 := by
        show (Char2Chowla.Part17a.irredSupp (∏ P ∈ ({P₁, P₂} : Finset (ZMod 2)[X]), P)).card = 2
        rw [irredSupp_prod_primes_aux _ (fun P hP => by
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · exact Char2Chowla.Part17a.prime_of_mem_irredSupp hP1sf
          · rw [Finset.mem_singleton.mp hP']; exact Char2Chowla.Part17a.prime_of_mem_irredSupp hP2sf), Finset.card_pair hne]
      have hQdeg : S.Qstar.natDegree = P₁.natDegree + P₂.natDegree := by
        show (∏ P ∈ ({P₁, P₂} : Finset (ZMod 2)[X]), P).natDegree = _
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => by
          rcases Finset.mem_insert.mp hP with rfl | hP'
          · exact Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP1sf).ne_zero
          · rw [Finset.mem_singleton.mp hP']; exact Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP2sf).ne_zero), hTdeg]
      have hbound := (hvdc F₁ S).trans (extraStepVdCRHS_le_of_params hL hD hR hmR S (hBs_all {P₁, P₂}).1 (hBs_all {P₁, P₂}).2 (by omega)
        (by show m_box / 14 + 2 * (smallBadMod h F₁.1 j₀).natDegree ≤ m_box; omega) hj0 hmb14)
      rw [hω2, hQdeg] at hbound
      set r := m_box - (P₁.natDegree + P₂.natDegree)
      have hterm1 := Finset.single_le_sum (s := Finset.Icc (m_box / 3) (m_box - r - m_box / 3))
        (a := P₁.natDegree) (f := fun p₁ =>
          if ∃ Q₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ Q₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
              Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = m_box - r - p₁
          then 2 * (1 + (2 * (L : ℝ)) ^ 2) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr (by dsimp only [r]; omega))
      rw [ite_eq_left ⟨P₁, hP1sf, P₂, hP2sf, hne, rfl, by omega⟩] at hterm1
      have hterm2 := hterm1.trans (Finset.single_le_sum (s := Finset.Icc 1 (m_box / 2)) (a := r)
        (f := fun r' =>
          ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r' - m_box / 3),
            if ∃ Q₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ Q₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
                Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = m_box - r' - p₁
            then 2 * (1 + (2 * (L : ℝ)) ^ 2) * (2 : ℝ) ^ (-(r' : ℝ) / (E_D : ℝ)) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) (Finset.mem_Icc.mpr (by dsimp only [r]; omega)))
      rw [add_div]; linarith [show (0 : ℝ) ≤ 4 / (R : ℝ) by positivity]
    · push Not at hgt1
      obtain ⟨T, hTS1, hTge, hTle⟩ := exists_divisor_in_window (by omega : 18 ≤ m_box) hS1_sum (fun P hP => le_of_lt (hall_lt P (hS1_sub hP))) hgt1
      set S := buildSplitOfTarget h (F₁ := F₁.1) (m_box := m_box) (j₀ := j₀)
        (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
        (by omega) (hTS1.trans hS1_sub) hTge (by omega) (by omega) (fun Q hQ => by
          have := hall_lt Q (Finset.mem_sdiff.mp hQ).1
          have : j₀ ≤ m_box / 4 := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * L + 1)) hj0_cap; omega)
      have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
        Polynomial.natDegree_prod_of_monic T _ (fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1).ne_zero)
      have hωeq : (Char2Chowla.Part17a.irredSupp S.Qstar).card = T.card := by
        show (Char2Chowla.Part17a.irredSupp (∏ P ∈ T, P)).card = T.card
        rw [irredSupp_prod_primes_aux T (fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1)]
      have hω_le : (Char2Chowla.Part17a.irredSupp S.Qstar).card ≤ m := by
        have hTcard : T.card ≤ ∑ P ∈ T, P.natDegree := by
          calc T.card = ∑ _P ∈ T, 1 := by simp
            _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1).irreducible)
        omega
      have hωj : (Char2Chowla.Part17a.irredSupp S.Qstar).card * j₀ ≤ m_box := by
        rw [hωeq]; calc T.card * j₀ = ∑ _P ∈ T, j₀ := by simp
          _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => le_of_lt (Finset.mem_filter.mp (hTS1 hP)).2.1)
          _ ≤ m_box := by omega
      have hbound := (hvdc F₁ S).trans (extraStepVdCRHS_le_of_params hL hD hR hmR S (hBs_all T).1 (hBs_all T).2 hω_le
        (by show m_box / 14 + 2 * (smallBadMod h F₁.1 j₀).natDegree ≤ m_box; omega) hj0 hmb14)
      have h4a := regime4a_main_bound hL hR Nat.one_le_two_pow (by omega : 196 ≤ m_box) hωj hj0_60 (r := m_box - S.Qstar.natDegree) (by rw [hQdeg]; omega) hmb14
      have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
          if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
              P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
          then 2 * (1 + (2 * (L : ℝ)) ^ 2) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) else 0 :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      rw [add_div]; linarith
  exact regime4_average_extra_bound hm400 hmb hmd (hv_lt v₀ hv₀) R4 avg CtailD (by positivity) hG3 hpt

private theorem degreeSlice_average_le_regimes {d : ℕ}
    (S0 S1 S2 S4bi R3 R4 : Finset (Char2Chowla.Part16.MonicDeg d))
    (avg : Char2Chowla.Part16.MonicDeg d → ℝ) (havg : ∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1) :
    let U := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d))
    (∀ F₁ ∈ U, F₁ ∈ S0 ∨ F₁ ∈ S1 ∨ F₁ ∈ S2 ∨ F₁ ∈ S4bi ∨ F₁ ∈ R3 ∨ F₁ ∈ R4) →
    (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ U, avg F₁ ≤
        (S0.card : ℝ) / (2 : ℝ) ^ d + (S1.card : ℝ) / (2 : ℝ) ^ d + (S2.card : ℝ) / (2 : ℝ) ^ d +
        (S4bi.card : ℝ) / (2 : ℝ) ^ d + (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, avg F₁ + (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁ := by
  intro U hcov_all
  have hcard_sum : ∀ S : Finset (Char2Chowla.Part16.MonicDeg d), (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ S, avg F₁ ≤ (S.card : ℝ) / (2 : ℝ) ^ d := fun S => by
    calc _ ≤ (1 / (2 : ℝ) ^ d) * ∑ _F₁ ∈ S, (1 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (havg F₁).2)) (by positivity)
      _ = (S.card : ℝ) / (2 : ℝ) ^ d := by simp [div_eq_mul_inv, mul_comm]
  have hpt_sum : ∑ F₁ ∈ U, avg F₁ ≤ ∑ F₁ ∈ S0, avg F₁ + ∑ F₁ ∈ S1, avg F₁ + ∑ F₁ ∈ S2, avg F₁ +
      ∑ F₁ ∈ S4bi, avg F₁ + ∑ F₁ ∈ R3, avg F₁ + ∑ F₁ ∈ R4, avg F₁ := by
    have hsub : ∀ S : Finset (Char2Chowla.Part16.MonicDeg d), ∑ F₁ ∈ S, avg F₁ = ∑ F₁ ∈ U, if F₁ ∈ S then avg F₁ else 0 := fun S => by
      rw [← Finset.sum_filter]; refine Finset.sum_congr (by ext x; simp [U]) (fun _ _ => rfl)
    rw [hsub S0, hsub S1, hsub S2, hsub S4bi, hsub R3, hsub R4]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun F₁ hF₁ => ?_)
    have hnn := (havg F₁).1
    have hnn0 : ∀ S : Finset (Char2Chowla.Part16.MonicDeg d), 0 ≤ if F₁ ∈ S then avg F₁ else 0 := fun S => by
      split_ifs <;> linarith only [hnn]
    rcases hcov_all F₁ hF₁ with h | h | h | h | h | h
    · rw [ite_eq_left h]; linarith only [hnn0 S1, hnn0 S2, hnn0 S4bi, hnn0 R3, hnn0 R4]
    · rw [ite_eq_left h]; linarith only [hnn0 S0, hnn0 S2, hnn0 S4bi, hnn0 R3, hnn0 R4]
    · rw [ite_eq_left h]; linarith only [hnn0 S0, hnn0 S1, hnn0 S4bi, hnn0 R3, hnn0 R4]
    · rw [ite_eq_left h]; linarith only [hnn0 S0, hnn0 S1, hnn0 S2, hnn0 R3, hnn0 R4]
    · rw [ite_eq_left h]; linarith only [hnn0 S0, hnn0 S1, hnn0 S2, hnn0 S4bi, hnn0 R4]
    · rw [ite_eq_left h]; linarith only [hnn0 S0, hnn0 S1, hnn0 S2, hnn0 S4bi, hnn0 R3]
  have hmul := mul_le_mul_of_nonneg_left hpt_sum (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ d)
  linarith only [hmul, hcard_sum S0, hcard_sum S1, hcard_sum S2, hcard_sum S4bi]

theorem unified_regime_L1_bound_extra {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) :
    ∃ C > 0, ∀ D m d m_box K_eff : ℕ, 1 ≤ D → 1 ≤ K_eff → 20 * L * K_eff ≤ m →
      m / 2 ≤ m_box → m_box ≤ d + 1 → d ≤ m → d + 1 - m_box ≤ 2 * K_eff →
      ∀ avg : Char2Chowla.Part16.MonicDeg d → ℝ,
        (∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1) →
        (∀ F₁ : Char2Chowla.Part16.MonicDeg d, ∀ j₀, ∀ S : AdmissibleSplit h F₁.1 m_box j₀, avg F₁ ≤ splitVdCRhsD S D) →
        (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁ ≤ C * (K_eff : ℝ) * (2 : ℝ) ^ D / (m : ℝ) := by
  set V := fibreShifts h
  have hVne : V.Nonempty := ⟨Char2Chowla.Part5.split1 (h ⟨0, by omega⟩),
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨v₀, hv₀⟩ := hVne
  obtain ⟨R₀, hR₀_lb, hR₀⟩ := exists_large_R_params_extra L (badShiftPoly h).natDegree (shiftMaxDeg h) hL
  set Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
    64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
      (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
  have hCreg2_nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have := eulerFacSq_nonneg (p.1 + p.2); positivity)
  set CtailD : ℝ := 64 * (L : ℝ) ^ 2 + 256 * (L : ℝ)
  set C_L : ℝ := (2 : ℝ) ^ (6 * L + 2)
  set C_R : ℝ := (L : ℝ) * (Csqf + 8) + 6 * (L : ℝ) + (2048 + 512 * (2 : ℝ) ^ (12 * L + 17)) * Creg2 + 72 +
    (2 * CtailD + 4) + (30 * (L : ℝ) * (1 + 2 * (L : ℝ)) + 156 * (1 + (2 * (L : ℝ)) ^ 2)) * C_L
  set C : ℝ := 2 * C_R + 4 * (R₀ : ℝ) + 400 * (L : ℝ) + 400
  have hCsqf_nn : 0 ≤ Csqf := sq_nonneg _
  have hCtail_nn : 0 ≤ CtailD := by dsimp only [CtailD]; positivity
  have hCL_nn : 0 ≤ C_L := by dsimp only [C_L]; positivity
  have hCR_nn : 0 ≤ C_R := by
    dsimp only [C_R]
    have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (12 * L + 17) := by positivity
    nlinarith only [hCsqf_nn, hCreg2_nn, hCtail_nn, hCL_nn, hLnn, h2nn]
  have hC_pos : 0 < C := by dsimp only [C]; linarith only [hCR_nn, Nat.cast_nonneg (α := ℝ) R₀, Nat.cast_nonneg (α := ℝ) L]
  refine ⟨C, hC_pos, fun D m d m_box K_eff hD hK1 hKm hmb hmd hdm hgap avg havg hvdc => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have htriv : (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁ ≤ 1 := by
    calc _ ≤ (1 / (2 : ℝ) ^ d) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg d, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (havg F₁).2)) (by positivity)
      _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
  set R := m / 2 ^ D
  by_cases hsmall : R < R₀ ∨ m < 400 * L + 400
  · refine htriv.trans ?_; rw [le_div_iff₀ hm_pos, one_mul]
    have hK1R : (1 : ℝ) ≤ (K_eff : ℝ) := by exact_mod_cast hK1
    have h2D1 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    rcases hsmall with hRlt | hmlt
    · have hm_lt : m < R₀ * 2 ^ D := by
        have hdiv := Nat.div_add_mod m (2 ^ D); have hmod := Nat.mod_lt m (by positivity : 0 < 2 ^ D)
        have h2Dn : 1 ≤ 2 ^ D := Nat.one_le_two_pow
        have h1 : m / 2 ^ D + 1 ≤ R₀ := hRlt
        nlinarith only [hdiv, hmod, h1, h2Dn]
      have hm_le : (m : ℝ) ≤ (R₀ : ℝ) * (2 : ℝ) ^ D := by exact_mod_cast le_of_lt hm_lt
      have hC_ge : (R₀ : ℝ) ≤ C := by dsimp only [C]; linarith only [hCR_nn, Nat.cast_nonneg (α := ℝ) R₀, Nat.cast_nonneg (α := ℝ) L]
      have h2D_nn : (0 : ℝ) ≤ (2 : ℝ) ^ D := by positivity
      have hCK : (R₀ : ℝ) ≤ C * (K_eff : ℝ) := by nlinarith only [hC_ge, hK1R, hC_pos]
      have hmul := mul_le_mul_of_nonneg_right hCK h2D_nn
      linarith only [hm_le, hmul]
    · have hm_le : (m : ℝ) ≤ 400 * (L : ℝ) + 400 := by exact_mod_cast le_of_lt hmlt
      have hC_ge : 400 * (L : ℝ) + 400 ≤ C := by dsimp only [C]; linarith only [hCR_nn, Nat.cast_nonneg (α := ℝ) R₀]
      have hK2D : (1 : ℝ) ≤ (K_eff : ℝ) * (2 : ℝ) ^ D := one_le_mul_of_one_le_of_one_le hK1R h2D1
      nlinarith only [hm_le, hC_ge, hK2D, hC_pos]
  · push Not at hsmall
    obtain ⟨hR0, hm400⟩ := hsmall
    have hR2 : 2 ≤ R := by omega
    have hRm : R ≤ m := Nat.div_le_self m (2 ^ D)
    have hmR : m ≤ 2 * R * 2 ^ D := by
      have hdiv := Nat.div_add_mod m (2 ^ D); have hmod := Nat.mod_lt m (by positivity : 0 < 2 ^ D)
      have h1 : 1 ≤ R := by omega
      dsimp only [R] at *; nlinarith
    have h2D_m : (2 : ℝ) ^ D / (m : ℝ) ≤ 1 / (R : ℝ) := by
      rw [div_le_div_iff₀ hm_pos (by exact_mod_cast (by omega : 0 < R) : (0 : ℝ) < (R : ℝ)), one_mul]
      exact_mod_cast (Nat.mul_div_le m (2 ^ D) : 2 ^ D * R ≤ m)
    have h1R_m : 1 / (R : ℝ) ≤ 2 * (2 : ℝ) ^ D / (m : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < R) : (0 : ℝ) < (R : ℝ)) hm_pos, one_mul]
      exact_mod_cast (by linarith : m ≤ 2 * 2 ^ D * R)
    obtain ⟨hj0_pos, h2j_D0, hj0_60, hR_sum, hj0_cap, hj0_R_pow, h2hst, hkwise, hmb14, hj0_sq⟩ :=
      hR₀ D m d m_box hD hR0 hmb hmd hdm
    set E_D := 2 ^ (6 * L + 2 + D)
    set j₀ := Nat.ceil ((8 * (E_D : ℝ)) * Real.log (R : ℝ) / Real.log 2)
    set hstar := 4 * (Nat.ceil (Real.log (R : ℝ) / Real.log 2) + 1)
    set D₀ := m_box / (12 * L)
    have hv_lt : ∀ v ∈ V, v.natDegree < d := fun v hv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      have h1 := (split_deg_le_shiftMaxDeg h i).2
      have hm_ge_H : 4 * shiftMaxDeg h ≤ m := by
        have h2D : 1 ≤ 2 ^ D := Nat.one_le_two_pow; have : R * 2 ^ D ≤ m := by rw [mul_comm]; exact Nat.mul_div_le m (2 ^ D)
        nlinarith
      omega
    have h2D0_d : 2 * D₀ ≤ d := by
      have : 12 * L * D₀ ≤ m_box := Nat.mul_div_le m_box (12 * L)
      have : 12 * D₀ ≤ m_box := le_trans (Nat.mul_le_mul_right D₀ (by nlinarith : 12 ≤ 12 * L)) this
      omega
    obtain ⟨hreg0, hreg1, hreg2, hreg4bi⟩ := regime012_4bi_extra_bounds hL hK1 hR2 hRm (by omega) hKm hmb hmd hdm hgap
      hj0_pos h2j_D0 h2D0_d hj0_cap h2hst hkwise hj0_sq hv_lt hv₀
    have hreg3 := regime3_extra_L1 hL hD hR2 hK1 (by omega) hKm hmb hmd hdm hgap hmR hv_lt hR_sum hj0_cap hj0_R_pow hmb14 avg (fun F₁ S => hvdc F₁ j₀ S)
    have hreg4 := regime4_extra_L1 hL hD hR2 hK1 hm400 hKm hmb hmd hdm hgap hmR hv₀ hv_lt hR_sum hj0_cap hj0_60 hj0_R_pow hmb14 avg (fun F₁ S => hvdc F₁ j₀ S)
    set U := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d))
    set S0 := U.filter (fun F₁ => reg0P h j₀ hstar D₀ F₁.1)
    set S1 := U.filter (fun F₁ => reg1P h m_box F₁.1)
    set S2 := U.filter (fun F₁ => reg2P h m_box j₀ F₁.1)
    set S4bi := U.filter (fun F₁ => reg4biP v₀ m_box F₁.1)
    set R3 := U.filter (fun F₁ => reg3P h m_box j₀ hstar D₀ F₁.1)
    set R4 := U.filter (fun F₁ => reg4P h v₀ m_box j₀ hstar D₀ F₁.1)
    have hcov_all : ∀ F₁ ∈ U, F₁ ∈ S0 ∨ F₁ ∈ S1 ∨ F₁ ∈ S2 ∨ F₁ ∈ S4bi ∨ F₁ ∈ R3 ∨ F₁ ∈ R4 := fun F₁ hF₁ => by
      by_cases h0 : F₁ ∈ S0; · exact Or.inl h0
      right; by_cases h1 : F₁ ∈ S1; · exact Or.inl h1
      right; by_cases h2 : F₁ ∈ S2; · exact Or.inl h2
      right; by_cases h4bi : F₁ ∈ S4bi; · exact Or.inl h4bi
      right
      have hn0 : ∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀ := fun v hv => by
        by_contra hbad; push Not at hbad
        refine h0 (Finset.mem_filter.mpr ⟨hF₁, v, hv, ?_⟩)
        by_cases ha : hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree
        · exact Or.inl ha
        · exact Or.inr (hbad (Nat.le_of_not_lt ha))
      have hn1 : ∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree < m_box := fun v hv P hP => by
        by_contra hge; push Not at hge; exact h1 (Finset.mem_filter.mpr ⟨hF₁, v, hv, P, hP, hge⟩)
      have hn2 : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree)) := fun v₁ hv₁ v₂ hv₂ hne hpair =>
        h2 (Finset.mem_filter.mpr ⟨hF₁, v₁, hv₁, v₂, hv₂, hne, hpair.1, hpair.2⟩)
      have hn4bi : ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
          P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) := fun hex =>
        h4bi (Finset.mem_filter.mpr ⟨hF₁, hex⟩)
      by_cases h3 : ∃ P ∈ largePrimes h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree
      · exact Or.inl (Finset.mem_filter.mpr ⟨hF₁, hn0, hn1, hn2, h3⟩)
      · push Not at h3; exact Or.inr (Finset.mem_filter.mpr ⟨hF₁, hn0, hn4bi, h3⟩)
    have hsum_split := degreeSlice_average_le_regimes S0 S1 S2 S4bi R3 R4 avg havg hcov_all
    have hED_m : (E_D : ℝ) / (m : ℝ) ≤ C_L / (R : ℝ) := by
      have hED_eq : (E_D : ℝ) = C_L * (2 : ℝ) ^ D := by dsimp only [E_D, C_L]; rw [pow_add]; push_cast; ring
      rw [hED_eq, mul_div_assoc]; exact (mul_le_mul_of_nonneg_left h2D_m (by positivity)).trans_eq (by ring)
    have hK1R : (1 : ℝ) ≤ (K_eff : ℝ) := by exact_mod_cast hK1
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    have htot_R : (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ U, avg F₁ ≤ C_R * (K_eff : ℝ) / (R : ℝ) := by
      have h1 : (L : ℝ) * (Csqf + 8) / (R : ℝ) ≤ (L : ℝ) * (Csqf + 8) * (K_eff : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hK1R (by positivity)).trans_eq' (mul_one _)) hR_pos.le
      have h2 : (2 * CtailD + 4) / (R : ℝ) ≤ (2 * CtailD + 4) * (K_eff : ℝ) / (R : ℝ) :=
        div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hK1R (by positivity)).trans_eq' (mul_one _)) hR_pos.le
      have h3 : (30 * (L : ℝ) * (1 + 2 * (L : ℝ)) + 156 * (1 + (2 * (L : ℝ)) ^ 2)) * ((E_D : ℝ) / (m : ℝ)) ≤
          (30 * (L : ℝ) * (1 + 2 * (L : ℝ)) + 156 * (1 + (2 * (L : ℝ)) ^ 2)) * C_L * (K_eff : ℝ) / (R : ℝ) := by
        have hcoef_nn : (0 : ℝ) ≤ 30 * (L : ℝ) * (1 + 2 * (L : ℝ)) + 156 * (1 + (2 * (L : ℝ)) ^ 2) := by positivity
        have ha : (30 * (L : ℝ) * (1 + 2 * (L : ℝ)) + 156 * (1 + (2 * (L : ℝ)) ^ 2)) * ((E_D : ℝ) / (m : ℝ)) ≤
            (30 * (L : ℝ) * (1 + 2 * (L : ℝ)) + 156 * (1 + (2 * (L : ℝ)) ^ 2)) * C_L / (R : ℝ) :=
          (mul_le_mul_of_nonneg_left hED_m hcoef_nn).trans_eq (mul_div_assoc _ _ _).symm
        exact ha.trans (div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hK1R (mul_nonneg hcoef_nn hCL_nn)).trans_eq' (mul_one _)) hR_pos.le)
      have hsum_rhs : C_R * (K_eff : ℝ) / (R : ℝ) = (L : ℝ) * (Csqf + 8) * (K_eff : ℝ) / (R : ℝ) +
          6 * (L : ℝ) * (K_eff : ℝ) / (R : ℝ) + (2048 + 512 * (2 : ℝ) ^ (12 * L + 17)) * Creg2 * (K_eff : ℝ) / (R : ℝ) +
          72 * (K_eff : ℝ) / (R : ℝ) + (2 * CtailD + 4) * (K_eff : ℝ) / (R : ℝ) +
          (30 * (L : ℝ) * (1 + 2 * (L : ℝ)) + 156 * (1 + (2 * (L : ℝ)) ^ 2)) * C_L * (K_eff : ℝ) / (R : ℝ) := by dsimp only [C_R]; ring
      have hreg34 : CtailD / (R : ℝ) + 30 * (L : ℝ) * (1 + 2 * (L : ℝ)) * (E_D : ℝ) / (m : ℝ) +
          ((CtailD + 4) / (R : ℝ) + 156 * (1 + (2 * (L : ℝ)) ^ 2) * (E_D : ℝ) / (m : ℝ)) =
          (2 * CtailD + 4) / (R : ℝ) + (30 * (L : ℝ) * (1 + 2 * (L : ℝ)) + 156 * (1 + (2 * (L : ℝ)) ^ 2)) * ((E_D : ℝ) / (m : ℝ)) := by ring
      linarith only [hsum_split, hreg0, hreg1, hreg2, hreg4bi, hreg3, hreg4, h1, h2, h3, hsum_rhs, hreg34]
    calc (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ U, avg F₁ ≤ C_R * (K_eff : ℝ) * (1 / (R : ℝ)) := by rw [← mul_div_assoc, mul_one]; exact htot_R
      _ ≤ C_R * (K_eff : ℝ) * (2 * (2 : ℝ) ^ D / (m : ℝ)) := mul_le_mul_of_nonneg_left h1R_m (mul_nonneg hCR_nn (Nat.cast_nonneg _))
      _ = (2 * C_R) * (K_eff : ℝ) * (2 : ℝ) ^ D / (m : ℝ) := by ring
      _ ≤ C * (K_eff : ℝ) * (2 : ℝ) ^ D / (m : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) (by positivity)) hm_pos.le
          have hC_def : C = 2 * C_R + 4 * (R₀ : ℝ) + 400 * (L : ℝ) + 400 := rfl
          have hR0_nn : (0 : ℝ) ≤ (R₀ : ℝ) := Nat.cast_nonneg _
          have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
          linarith only [hC_def, hR0_nn, hL_nn]

end Char2Chowla.Part25b3
