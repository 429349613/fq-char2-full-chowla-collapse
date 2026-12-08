/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c3AUniformSplit

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c3B: Shift-Uniform Regimes 0–4 & Unified Slice `L¹` Bound

Implements Pillars 1, 2, 3 of Crown Jewel C3 (`lem_uniform_large_shift_walsh_linfty`):
1. `monicDeg_add_bij_shortInterval`: for any `w` with `w.natDegree ≠ H1` and `w.natDegree ≤ m`,
   `G ↦ G.1 + w` bijects `MonicDeg H1` onto `shortInterval (w + X^{H1}) H1` of monic degree
   `d_w ∈ [H1, m]`, transferring ALL `Part25a1`/`Part25a2A` densities with ZERO shift-degree loss.
2. `unif_bad_shift_prime_density`: union bound `≤ 2 * L^4 * m * 2^{-j₀}` for large primes dividing
   `badShiftPoly h` (Pillar 1, eliminating `D_bad` from `R`).
3. `unif_regime2_density`: shift-uniform Regime 2 bound on `MonicDeg H1` with `Bcap = m - m_box + j₀`
   and **ZERO** dependence on `deg w₁, deg w₂` (Pillar 3).
4. `unif_regime3_L1`, `unif_regime4_L1`, and `unif_slice_L1`: complete 6-regime assembly over
   `MonicDeg H1` (`H1 = m` for odd `n = 2m + 1`, `H1 = m - K` for even `n = 2m`) with shift-independent
   constant `C(L) * K^2 / m`!
-/

namespace Char2Chowla.Part25c3B

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B1
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25a1
open Char2Chowla.Part25a2A
open Char2Chowla.Part25c2B
open Char2Chowla.Part25c2D1
open Char2Chowla.Part25c3A
open scoped Classical

/-! ## §1. Short-Interval Bijection & Shift-Uniform Regime 0 / Bad-Shift Prime Density -/

theorem basePoly_monic_deg {H1 m : ℕ} {w : (ZMod 2)[X]} (hH1m : H1 ≤ m) (hw_le : w.natDegree ≤ m)
    (hw_ne : w.natDegree ≠ H1) :
    (w + Polynomial.X ^ H1).Monic ∧ H1 ≤ (w + Polynomial.X ^ H1).natDegree ∧ (w + Polynomial.X ^ H1).natDegree ≤ m := by
  by_cases hlt : w.natDegree < H1
  · have hdl : w.degree < (Polynomial.X ^ H1 : (ZMod 2)[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
    refine ⟨(Polynomial.monic_X_pow H1).add_of_right hdl, ?_, ?_⟩
    · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hlt), Polynomial.natDegree_X_pow]
    · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hlt), Polynomial.natDegree_X_pow]; exact hH1m
  · have hgt : H1 < w.natDegree := by omega
    have hw0 : w ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
    have hdl : (Polynomial.X ^ H1 : (ZMod 2)[X]).degree < w.degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hw0]; exact WithBot.coe_lt_coe.mpr hgt
    refine ⟨(monic_of_ne_zero hw0).add_of_left hdl, ?_, ?_⟩
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hgt)]; omega
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hgt)]; exact hw_le

private theorem monicDeg_add_X_pow_mem {H1 : ℕ} (G : MonicDeg H1) :
    G.1 + Polynomial.X ^ H1 ∈ Polynomial.degreeLT (ZMod 2) H1 := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
  by_cases hke : k = H1
  · subst k
    simp only [ite_true]
    have hc : G.1.coeff H1 = 1 := by simpa only [G.2.2] using G.2.1.coeff_natDegree
    rw [hc]
    decide
  · simp only [ite_eq_right hke, add_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G.2.2]; omega)

private theorem monicDeg_add_mem_shortInterval {H1 : ℕ} (G : MonicDeg H1) (w : (ZMod 2)[X]) :
    G.1 + w ∈ shortInterval (w + Polynomial.X ^ H1) H1 := by
  unfold shortInterval
  let r : Polynomial.degreeLT (ZMod 2) H1 := ⟨G.1 + Polynomial.X ^ H1, monicDeg_add_X_pow_mem G⟩
  refine Finset.mem_image.mpr ⟨r, Finset.mem_univ _, ?_⟩
  change w + Polynomial.X ^ H1 + (G.1 + Polynomial.X ^ H1) = G.1 + w
  linear_combination Polynomial.X ^ H1 * Char2Chowla.Part17d.two_eq_zero_poly

theorem monicDeg_add_monic_and_degree_le {H1 m : ℕ} {w : (ZMod 2)[X]}
    (G : MonicDeg H1) (hH1m : H1 ≤ m) (hw : w.natDegree ≤ m ∧ w.natDegree ≠ H1) :
    (G.1 + w).Monic ∧ (G.1 + w).natDegree ≤ m := by
  rcases lt_or_gt_of_ne hw.2 with hlt | hgt
  · have hdeg : w.degree < G.1.degree := by
      rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]
      exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
    exact ⟨G.2.1.add_of_left hdeg, (Polynomial.natDegree_add_le _ _).trans (max_le (G.2.2.trans_le hH1m) hw.1)⟩
  · have hw0 : w ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
    have hdeg : G.1.degree < w.degree := by
      rw [Polynomial.degree_eq_natDegree hw0, Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]
      exact WithBot.coe_lt_coe.mpr hgt
    exact ⟨(monic_of_ne_zero hw0).add_of_right hdeg, (Polynomial.natDegree_add_le _ _).trans (max_le (G.2.2.trans_le hH1m) hw.1)⟩

theorem monicDeg_filter_card_eq_shortInterval {H1 : ℕ} (w : (ZMod 2)[X]) (P : (ZMod 2)[X] → Prop)
    [DecidablePred P] [DecidablePred (fun G : MonicDeg H1 => P (G.1 + w))] :
    ((Finset.univ : Finset (MonicDeg H1)).filter (fun G => P (G.1 + w))).card =
      ((shortInterval (w + Polynomial.X ^ H1) H1).filter P).card := by
  refine Finset.card_bij (fun G _ => G.1 + w) ?_ ?_ ?_
  · intro G hG; have hm := Finset.mem_filter.mp hG
    exact Finset.mem_filter.mpr ⟨monicDeg_add_mem_shortInterval G w, hm.2⟩
  · intro G₁ _ G₂ _ heq; exact Subtype.ext (add_right_cancel heq)
  · intro F hF; have hm := Finset.mem_filter.mp hF
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hm.1
    have hrm : (Polynomial.X ^ H1 + r.1).Monic := (Polynomial.monic_X_pow H1).add_of_left
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp r.2)
    have hrd : (Polynomial.X ^ H1 + r.1).natDegree = H1 := by
      have hlt : r.1.natDegree < H1 ∨ r.1 = 0 := by
        by_cases h0 : r.1 = 0; · exact Or.inr h0
        · left; have := Polynomial.mem_degreeLT.mp r.2; rw [Polynomial.degree_eq_natDegree h0] at this; exact WithBot.coe_lt_coe.mp this
      rcases hlt with hlt | hz
      · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hlt), Polynomial.natDegree_X_pow]
      · simp [hz]
    have heq : Polynomial.X ^ H1 + r.1 + w = w + Polynomial.X ^ H1 + r.1 := by ring
    exact ⟨⟨Polynomial.X ^ H1 + r.1, hrm, hrd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hm.2⟩, heq⟩

theorem badShiftPoly_natDegree_le {L m : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hdeg : ∀ i : Fin L, (h i).natDegree < 2 * m + 1) :
    (badShiftPoly h).natDegree ≤ 2 * L ^ 3 * (m + 1) := by
  have hsp : ∀ i : Fin L, (Char2Chowla.Part5.split0 (h i)).natDegree ≤ m ∧ (Char2Chowla.Part5.split1 (h i)).natDegree ≤ m := fun i => by
    have h1 := hdeg i
    refine ⟨?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have hnz : (Char2Chowla.Part5.split0 (h i)).coeff (Char2Chowla.Part5.split0 (h i)).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz, Polynomial.natDegree_zero] at hgt; omega)
      rw [Char2Chowla.Part17d.coeff_split0_eq] at hnz; exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    · by_contra hgt; push Not at hgt
      have hnz : (Char2Chowla.Part5.split1 (h i)).coeff (Char2Chowla.Part5.split1 (h i)).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz, Polynomial.natDegree_zero] at hgt; omega)
      rw [Char2Chowla.Part17d.coeff_split1_eq] at hnz; exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  unfold badShiftPoly
  have h1 : (∏ p ∈ (fibreShifts h ×ˢ fibreShifts h).filter (fun p => p.1 ≠ p.2), (p.1 + p.2)).natDegree ≤ L ^ 2 * (m + 1) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc _ ≤ ∑ _p ∈ (fibreShifts h ×ˢ fibreShifts h).filter (fun p => p.1 ≠ p.2), (m + 1) := Finset.sum_le_sum (fun p hp => by
          have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm.1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm.2
          rw [← hi, ← hj]
          exact ((Polynomial.natDegree_add_le _ _).trans (max_le (hsp i).2 (hsp j).2)).trans (Nat.le_succ m))
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (fibreShifts h ×ˢ fibreShifts h).card * (m + 1) := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ L ^ 2 * (m + 1) := by rw [Finset.card_product, sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (fibreShifts_card_le h) (fibreShifts_card_le h))
  have h2 : (∏ v ∈ fibreShifts h, ∏ p ∈ (uShiftsAt h v ×ˢ uShiftsAt h v).filter (fun p => p.1 ≠ p.2), (p.1 + p.2)).natDegree ≤ L ^ 3 * (m + 1) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc _ ≤ ∑ v ∈ fibreShifts h, ∑ _p ∈ (uShiftsAt h v ×ˢ uShiftsAt h v).filter (fun p => p.1 ≠ p.2), (m + 1) :=
          Finset.sum_le_sum (fun v _ => (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun p hp => by
            have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm.1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm.2
            rw [← hi, ← hj]
            exact ((Polynomial.natDegree_add_le _ _).trans (max_le (hsp i).1 (hsp j).1)).trans (Nat.le_succ m))))
      _ ≤ ∑ _v ∈ fibreShifts h, L ^ 2 * (m + 1) := Finset.sum_le_sum (fun v _ => by
          rw [Finset.sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans ?_)
          rw [Finset.card_product, sq]; exact Nat.mul_le_mul (uShiftsAt_card_le h v) (uShiftsAt_card_le h v))
      _ = (fibreShifts h).card * (L ^ 2 * (m + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * (L ^ 2 * (m + 1)) := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
      _ = L ^ 3 * (m + 1) := by ring
  have hL23 : L ^ 2 ≤ L ^ 3 := by
    rcases Nat.eq_zero_or_pos L with rfl | hpos
    · simp
    · calc L ^ 2 = L ^ 2 * 1 := (mul_one _).symm
        _ ≤ L ^ 2 * L := Nat.mul_le_mul_left _ hpos
        _ = L ^ 3 := by ring
  exact Polynomial.natDegree_mul_le.trans (by nlinarith)

theorem unif_bad_shift_prime_density {L m H1 j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hdeg : ∀ i : Fin L, (h i).natDegree < 2 * m + 1) (hj0_H1 : j₀ ≤ H1) :
    (((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
        ∃ v ∈ fibreShifts h, ∃ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)),
          j₀ < P.natDegree ∧ P ∣ badShiftPoly h)).card : ℝ) / (2 : ℝ) ^ H1 ≤
      2 * (L : ℝ) ^ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (-(j₀ : ℤ)) := by
  set V := fibreShifts h
  set BadP := (irredSupp (badShiftPoly h)).filter (fun P => j₀ < P.natDegree)
  have hcov : (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      ∃ v ∈ V, ∃ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree ∧ P ∣ badShiftPoly h) ⊆
      (V ×ˢ BadP).biUnion (fun vp => (Finset.univ : Finset (MonicDeg H1)).filter (fun G => vp.2 ∣ G.1 + v₀ + vp.1)) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨v, hv, P, hP, hj, hPb⟩ := hG
    have hPr := prime_of_mem_irredSupp hP
    have hM0 : G.1 + v₀ + v ≠ 0 := fun h0 => by
      rw [h0] at hP; exact absurd (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP).1) (by simp [mult])
    have hPM : P ∣ G.1 + v₀ + v := (dvd_iff_mult_pos hPr hM0).mpr (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP).1)
    have hcount : 0 < mult (badShiftPoly h) P := (dvd_iff_mult_pos hPr (badShiftPoly_monic h).ne_zero).mp hPb
    have hPB : P ∈ BadP := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hcount), hj⟩
    exact Finset.mem_biUnion.mpr ⟨(v, P), Finset.mem_product.mpr ⟨hv, hPB⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPM⟩⟩
  have hper : ∀ vp ∈ V ×ˢ BadP, ((Finset.univ : Finset (MonicDeg H1)).filter (fun G => vp.2 ∣ G.1 + v₀ + vp.1)).card ≤ 2 ^ (H1 - j₀) := fun vp hvp => by
    have hPm := Finset.mem_filter.mp (Finset.mem_product.mp hvp).2
    have hPpr := prime_of_mem_irredSupp hPm.1; have hPmon := monic_of_ne_zero hPpr.ne_zero
    simp only [add_assoc]
    rw [monicDeg_filter_card_eq_shortInterval (v₀ + vp.1) (fun F => vp.2 ∣ F)]
    by_cases hle : vp.2.natDegree ≤ H1
    · rw [card_shortInterval_dvd _ _ hPmon hle]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact (card_shortInterval_dvd_le_one _ _ hPmon (by omega)).trans Nat.one_le_two_pow
  have hBadP_card : BadP.card ≤ 2 * L ^ 3 * (m + 1) := by
    have hpr : ∀ P ∈ BadP, Prime P := fun P hP => prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
    have hdvd : (∏ P ∈ BadP, P) ∣ badShiftPoly h := (prod_primes_dvd_iff BadP hpr _).mpr (fun P hP =>
      (dvd_iff_mult_pos (hpr P hP) (badShiftPoly_monic h).ne_zero).mpr (mult_pos_of_mem_irredSupp (Finset.mem_filter.mp hP).1))
    have hdegB := Polynomial.natDegree_le_of_dvd hdvd (badShiftPoly_monic h).ne_zero
    rw [Polynomial.natDegree_prod_of_monic BadP _ (fun P hP => monic_of_ne_zero (hpr P hP).ne_zero)] at hdegB
    calc BadP.card = ∑ _P ∈ BadP, 1 := by simp
      _ ≤ ∑ P ∈ BadP, P.natDegree := Finset.sum_le_sum (fun P hP => Nat.one_le_of_lt (Finset.mem_filter.mp hP).2)
      _ ≤ (badShiftPoly h).natDegree := hdegB
      _ ≤ 2 * L ^ 3 * (m + 1) := badShiftPoly_natDegree_le hdeg
  have hnat : ((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      ∃ v ∈ V, ∃ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree ∧ P ∣ badShiftPoly h)).card ≤
      2 * L ^ 4 * (m + 1) * 2 ^ (H1 - j₀) := by
    calc _ ≤ ∑ vp ∈ V ×ˢ BadP, ((Finset.univ : Finset (MonicDeg H1)).filter (fun G => vp.2 ∣ G.1 + v₀ + vp.1)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _vp ∈ V ×ˢ BadP, 2 ^ (H1 - j₀) := Finset.sum_le_sum hper
      _ = V.card * BadP.card * 2 ^ (H1 - j₀) := by rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
      _ ≤ L * (2 * L ^ 3 * (m + 1)) * 2 ^ (H1 - j₀) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (fibreShifts_card_le h) hBadP_card)
      _ = 2 * L ^ 4 * (m + 1) * 2 ^ (H1 - j₀) := by ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1)]
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat
  push_cast at hR
  refine hR.trans_eq ?_
  have hpow : (2 : ℝ) ^ (-(j₀ : ℤ)) * (2 : ℝ) ^ H1 = (2 : ℝ) ^ (H1 - j₀) := by
    rw [← zpow_natCast (2 : ℝ) H1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_natCast (2 : ℝ) (H1 - j₀)]; congr 1; omega
  rw [← hpow]; ring

private theorem shortInterval_regime0_terms {m H1 hstar D₀ j₀ : ℕ}
    (hH1lo : 8 * m / 10 ≤ H1) (hj0_pos : 1 ≤ j₀) (hj0_D0 : j₀ ≤ D₀)
    (hD0_H1 : D₀ + j₀ ≤ H1) :
    let A : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    let C : ℝ := 16 * (2 * Real.sqrt 2 - 1) / (Real.sqrt 2 - 1) ^ 2
    A ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) + A ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) +
        (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) * Real.exp (2 * (1 + Real.log (j₀ : ℝ))) ≤
      C ^ 2 * (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) + C ^ 2 * (2 : ℝ) ^ (-((H1 / 4 : ℕ) : ℤ)) +
        (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) := by
  intro A C
  have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hroot_pos := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  have hroot_lo : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by nlinarith
  have hroot_hi : Real.sqrt 2 < 2 := by nlinarith
  have hAeq : A = (1 - (Real.sqrt 2)⁻¹)⁻¹ := by
    dsimp only [A]; rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  have hAlo : 0 ≤ A := by rw [hAeq]; exact inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
  have hAhi : A ≤ 4 := by
    have hi : (Real.sqrt 2)⁻¹ ≤ (3 : ℝ) / 4 := by
      rw [inv_le_iff_one_le_mul₀ hroot_pos]
      linarith
    rw [hAeq, inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (Real.sqrt 2)⁻¹)]
    linarith
  have hC : 4 ≤ C := by
    dsimp only [C]
    rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < Real.sqrt 2 - 1))]
    nlinarith
  have hAC := pow_le_pow_left₀ hAlo (hAhi.trans hC) 2
  have hstar_le : ((hstar / 2 : ℕ) : ℝ) * 2 ≤ hstar := by exact_mod_cast (show (hstar / 2) * 2 ≤ hstar by omega)
  have hH1_le : 2 * (H1 : ℝ) ≥ (m : ℝ) + 2 * ((H1 / 4 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * H1 ≥ m + 2 * (H1 / 4) by omega)
  have h1 := mul_le_mul hAC (show (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) by
    rw [← Real.rpow_intCast]; simp only [Int.cast_neg, Int.cast_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity) (sq_nonneg C)
  have h2 := mul_le_mul hAC (show (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) ≤ (2 : ℝ) ^ (-((H1 / 4 : ℕ) : ℤ)) by
    rw [← Real.rpow_intCast]; simp only [Int.cast_neg, Int.cast_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity) (sq_nonneg C)
  have hj : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj0_pos
  have hpow : (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) =
      (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) := by
    rw [← Real.rpow_add (by norm_num), Nat.cast_sub hj0_D0]
    congr 1
    field_simp
    ring
  have heq : Real.exp (2 * (1 + Real.log (j₀ : ℝ))) = Real.exp 1 ^ 2 * (j₀ : ℝ) ^ 2 := by
    have hex : ∀ x : ℝ, Real.exp (2 * x) = Real.exp x ^ 2 := fun x => by simpa only [Nat.cast_ofNat] using Real.exp_nat_mul x 2
    rw [mul_add, Real.exp_add, hex, hex, Real.exp_log hj]
  have hj2 : (j₀ : ℝ) ≤ (2 : ℝ) ^ j₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := j₀)).le
  have h3coef : (2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp 1 ^ 2 * (j₀ : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) := by
    rw [← Real.sqrt_eq_rpow, show (2 : ℝ) * (j₀ : ℝ) + 10 = ((j₀ * 2 + 10 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_add, pow_mul]
    have hcoef : Real.sqrt 2 * Real.exp 1 ^ 2 ≤ (2 : ℝ) ^ 10 := by
      have he := Real.exp_pos 1
      calc _ ≤ 2 * (3 : ℝ) ^ 2 := mul_le_mul hroot_hi.le
            (pow_le_pow_left₀ he.le Real.exp_one_lt_three.le 2) (sq_nonneg _) (by norm_num)
        _ ≤ _ := by norm_num
    convert mul_le_mul hcoef (pow_le_pow_left₀ hj.le hj2 2) (sq_nonneg _) (by positivity : 0 ≤ (2 : ℝ) ^ 10) using 1
    ring
  have h3 := mul_le_mul_of_nonneg_right h3coef (show 0 ≤ (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) by positivity)
  rw [hpow, heq]
  linarith only [h1, h2, h3, show (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) *
      (Real.exp 1 ^ 2 * (j₀ : ℝ) ^ 2) = ((2 : ℝ) ^ (1 / 2 : ℝ) * Real.exp 1 ^ 2 * (j₀ : ℝ) ^ 2) *
      (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) by ring]

theorem unif_regime0_density {L m H1 hstar D₀ j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hdeg : ∀ i : Fin L, (h i).natDegree < 2 * m + 1) (hH1m : H1 ≤ m) (hH1lo : 8 * m / 10 ≤ H1)
    (hw : ∀ v ∈ fibreShifts h, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ H1)
    (hD0_H1 : D₀ + j₀ ≤ H1) (hj0_D0 : j₀ ≤ D₀) (hj0_pos : 1 ≤ j₀) :
    let V := fibreShifts h
    let Csqf : ℝ := 16 * (2 * Real.sqrt 2 - 1) / (Real.sqrt 2 - 1) ^ 2
    (((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
        (∃ v ∈ V, hstar < (sqfullPart (G.1 + v₀ + v)).natDegree ∨ D₀ < (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree) ∨
        (∃ v ∈ V, ∃ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree ∧ P ∣ badShiftPoly h))).card : ℝ) /
      (2 : ℝ) ^ H1 ≤
      (L : ℝ) * (Csqf ^ 2 * (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) +
        Csqf ^ 2 * (2 : ℝ) ^ (-((H1 / 4 : ℕ) : ℤ)) +
        (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ))))) +
      2 * (L : ℝ) ^ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (-(j₀ : ℤ)) := by
  intro V Csqf
  set Ua := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
    ∃ v ∈ V, hstar < (sqfullPart (G.1 + v₀ + v)).natDegree ∨ D₀ < (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree)
  set Ub := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
    ∃ v ∈ V, ∃ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree ∧ P ∣ badShiftPoly h)
  have hsub : ((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      (∃ v ∈ V, hstar < (sqfullPart (G.1 + v₀ + v)).natDegree ∨ D₀ < (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree) ∨
      (∃ v ∈ V, ∃ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree ∧ P ∣ badShiftPoly h))) ⊆ Ua ∪ Ub := fun G hG => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rcases hG with ha | hb
    · exact Finset.mem_union_left _ (by simpa only [Ua, Finset.mem_filter, Finset.mem_univ, true_and] using ha)
    · exact Finset.mem_union_right _ (by simpa only [Ub, Finset.mem_filter, Finset.mem_univ, true_and] using hb)
  have hsplit := div_le_div_of_nonneg_right
    ((Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hsub).trans (Finset.card_union_le Ua Ub)))
    (show 0 ≤ (2 : ℝ) ^ H1 by positivity)
  push_cast at hsplit
  rw [add_div] at hsplit
  have hUa : (Ua.card : ℝ) / (2 : ℝ) ^ H1 ≤
      (L : ℝ) * (Csqf ^ 2 * (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) +
        Csqf ^ 2 * (2 : ℝ) ^ (-((H1 / 4 : ℕ) : ℤ)) +
        (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ))))) := by
    have hcov : Ua ⊆ V.biUnion (fun v => (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
        hstar < (sqfullPart (G.1 + (v₀ + v))).natDegree ∨ D₀ < (j0SmoothSqf j₀ (G.1 + (v₀ + v))).natDegree)) := fun G hG => by
      obtain ⟨v, hv, hbad⟩ := (Finset.mem_filter.mp hG).2
      rw [add_assoc] at hbad; exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
    have hsum_le : (Ua.card : ℝ) / (2 : ℝ) ^ H1 ≤ ∑ v ∈ V,
        ((((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
          hstar < (sqfullPart (G.1 + (v₀ + v))).natDegree ∨ D₀ < (j0SmoothSqf j₀ (G.1 + (v₀ + v))).natDegree)).card : ℝ) / (2 : ℝ) ^ H1) := by
      rw [← Finset.sum_div]
      have hnat := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
      rw [Nat.cast_sum] at hnat
      exact div_le_div_of_nonneg_right hnat (by positivity)
    have hperv : ∀ v ∈ V,
        ((((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
          hstar < (sqfullPart (G.1 + (v₀ + v))).natDegree ∨ D₀ < (j0SmoothSqf j₀ (G.1 + (v₀ + v))).natDegree)).card : ℝ) / (2 : ℝ) ^ H1) ≤
        Csqf ^ 2 * (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) + Csqf ^ 2 * (2 : ℝ) ^ (-((H1 / 4 : ℕ) : ℤ)) +
        (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) := fun v hv => by
      rw [monicDeg_filter_card_eq_shortInterval (v₀ + v) (fun F => hstar < (sqfullPart F).natDegree ∨ D₀ < (j0SmoothSqf j₀ F).natDegree)]
      set Bv := (v₀ + v) + Polynomial.X ^ H1
      have hB := basePoly_monic_deg hH1m (hw v hv).1 (hw v hv).2
      set Ssq := (shortInterval Bv H1).filter (fun F => hstar < (sqfullPart F).natDegree)
      set Ssm := (shortInterval Bv H1).filter (fun F => D₀ < (j0SmoothSqf j₀ F).natDegree)
      have hun : (shortInterval Bv H1).filter (fun F => hstar < (sqfullPart F).natDegree ∨ D₀ < (j0SmoothSqf j₀ F).natDegree) ⊆ Ssq ∪ Ssm := fun F hF => by
        have hm := Finset.mem_filter.mp hF; rcases hm.2 with ha | hb
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, ha⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, hb⟩)
      have h1 := method1_squarefull_short_interval (Bstar := Bv) (H1 := H1) (hstar := hstar) hB.2.2 hH1m
      have h2 := peelToD0_rankin_short_interval (Bstar := Bv) (by omega : D₀ ≤ H1) hj0_D0 hj0_pos
      have hsp' := div_le_div_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hun).trans (Finset.card_union_le Ssq Ssm)))
        (show 0 ≤ (2 : ℝ) ^ H1 by positivity)
      push_cast at hsp'
      rw [add_div] at hsp'
      have hterms := shortInterval_regime0_terms (hstar := hstar) hH1lo hj0_pos hj0_D0 hD0_H1
      exact hsp'.trans ((add_le_add h1 h2).trans hterms)
    calc _ ≤ ∑ _v ∈ V, (Csqf ^ 2 * (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) + Csqf ^ 2 * (2 : ℝ) ^ (-((H1 / 4 : ℕ) : ℤ)) +
            (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ))))) :=
          hsum_le.trans (Finset.sum_le_sum hperv)
      _ = (V.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)
  have hUb := unif_bad_shift_prime_density (v₀ := v₀) (H1 := H1) (j₀ := j₀) hdeg (by omega)
  linarith only [hsplit, hUa, hUb]

/-! ## §2. Shift-Uniform Regime 2 Density on `MonicDeg H1` (Zero Shift-Degree Dependence) -/

private theorem unif_regime2_fiber_bound {H1 m Bcap : ℕ} {w₁ w₂ G₀ : (ZMod 2)[X]}
    (hne : w₁ ≠ w₂) (hH1m : H1 ≤ m) (hcap : 2 * Bcap + 12 ≤ H1)
    (hG0m : G₀.Monic) (hG0dvd : G₀ ∣ w₁ + w₂) {a₁ a₂ : ℕ}
    (ha₁ : G₀.natDegree + a₁ ≤ Bcap) (ha₂ : G₀.natDegree + a₂ ≤ Bcap)
    (A1' : MonicDeg a₁) (A2' : MonicDeg a₂) (hcpr : IsCoprime A1'.1 A2'.1) :
    let Δ := w₁ + w₂
    let Fib := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      ∃ P₁ P₂ : (ZMod 2)[X], G.1 + w₁ = G₀ * A1'.1 * P₁ ∧ G.1 + w₂ = G₀ * A2'.1 * P₂ ∧
        Irreducible P₁ ∧ m - Bcap ≤ P₁.natDegree ∧ Irreducible P₂ ∧ m - Bcap ≤ P₂.natDegree)
    (Fib.card : ℝ) ≤
      (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ (-(G₀.natDegree : ℤ)) * 64 *
        eulerFacSq Δ * eulerFacSq A1'.1 * eulerFacSq A2'.1 / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  intro Δ Fib
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  by_cases hemp : Fib.Nonempty
  · obtain ⟨G₁, hG₁⟩ := hemp
    obtain ⟨P₁₀, P₂₀, hE1, hE2, _, _, _, _⟩ := (Finset.mem_filter.mp hG₁).2
    set N := H1 - a₁ - a₂ - G₀.natDegree; set z := (H1 - 2 * Bcap) / 2
    have hNz : 2 * z ≤ N := by dsimp only [N, z]; omega
    have hlin : A1'.1 * P₁₀ + A2'.1 * P₂₀ = Δ /ₘ G₀ := by
      have hmul : G₀ * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = Δ := by
        calc G₀ * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = (G₁.1 + w₁) + (G₁.1 + w₂) := by rw [hE1, hE2]; ring
          _ = Δ := by dsimp only [Δ]; linear_combination G₁.1 * Char2Chowla.Part17d.two_eq_zero_poly
      have hd := Polynomial.modByMonic_add_div Δ G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add] at hd
      exact mul_left_cancel₀ hG0m.ne_zero (hmul.trans hd.symm)
    have hΔG0 : Δ /ₘ G₀ ≠ 0 := fun h0 => by
      have hd := Polynomial.modByMonic_add_div Δ G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add, h0, mul_zero] at hd; exact hΔ0 hd.symm
    have hA0 : A2'.1 * A1'.1 * (A2'.1 * P₂₀ + A1'.1 * P₁₀) ≠ 0 := by
      rw [add_comm (A2'.1 * P₂₀), hlin]
      exact mul_ne_zero (mul_ne_zero A2'.2.1.ne_zero A1'.2.1.ne_zero) hΔG0
    have hex_u : ∀ G ∈ Fib, ∃ u : Polynomial.degreeLT (ZMod 2) N,
        G.1 + w₁ = G₀ * A1'.1 * (A2'.1 * u.1 + P₁₀) ∧
        Irreducible (A2'.1 * u.1 + P₁₀) ∧ z < (A2'.1 * u.1 + P₁₀).natDegree ∧
        Irreducible (A1'.1 * u.1 + P₂₀) ∧ z < (A1'.1 * u.1 + P₂₀).natDegree := fun G hG => by
      obtain ⟨P₁, P₂, h1, h2, hI1, hd1, hI2, hd2⟩ := (Finset.mem_filter.mp hG).2
      have hd1' : G₀ * A1'.1 * (P₁ + P₁₀) = G.1 + G₁.1 := by
        calc G₀ * A1'.1 * (P₁ + P₁₀) = (G.1 + w₁) + (G₁.1 + w₁) := by rw [h1, hE1]; ring
          _ = G.1 + G₁.1 := by linear_combination w₁ * Char2Chowla.Part17d.two_eq_zero_poly
      have hd2' : G₀ * A2'.1 * (P₂ + P₂₀) = G.1 + G₁.1 := by
        calc G₀ * A2'.1 * (P₂ + P₂₀) = (G.1 + w₂) + (G₁.1 + w₂) := by rw [h2, hE2]; ring
          _ = G.1 + G₁.1 := by linear_combination w₂ * Char2Chowla.Part17d.two_eq_zero_poly
      have hAB : A1'.1 * (P₁ + P₁₀) = A2'.1 * (P₂ + P₂₀) := by
        apply mul_left_cancel₀ hG0m.ne_zero
        simpa only [mul_assoc] using hd1'.trans hd2'.symm
      obtain ⟨u, hu⟩ := hcpr.symm.dvd_of_dvd_mul_left ⟨P₂ + P₂₀, hAB⟩
      have hGu : G.1 + G₁.1 = G₀ * A1'.1 * A2'.1 * u := by rw [← hd1', hu]; ring
      have hu_mem : u ∈ Polynomial.degreeLT (ZMod 2) N := by
        rw [Polynomial.mem_degreeLT]; by_cases hu0 : u = 0
        · rw [hu0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hG0 : G.1 + G₁.1 ≠ 0 := by rw [hGu]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hG0m.ne_zero A1'.2.1.ne_zero) A2'.2.1.ne_zero) hu0
          have hlt : (G.1 + G₁.1).natDegree < H1 := by
            rw [Polynomial.natDegree_lt_iff_degree_lt hG0, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
            rw [Polynomial.coeff_add]
            by_cases hke : k = H1
            · subst k; have c1 : G.1.coeff H1 = 1 := by simpa [G.2.2] using G.2.1.coeff_natDegree
              have c2 : G₁.1.coeff H1 = 1 := by simpa [G₁.2.2] using G₁.2.1.coeff_natDegree
              rw [c1, c2]; decide
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G.2.2]; omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G₁.2.2]; omega), add_zero]
          have hdeg := congrArg Polynomial.natDegree hGu
          rw [Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hG0m.ne_zero A1'.2.1.ne_zero) A2'.2.1.ne_zero) hu0,
            Polynomial.natDegree_mul (mul_ne_zero hG0m.ne_zero A1'.2.1.ne_zero) A2'.2.1.ne_zero,
            Polynomial.natDegree_mul hG0m.ne_zero A1'.2.1.ne_zero, A1'.2.2, A2'.2.2] at hdeg
          rw [Polynomial.degree_eq_natDegree hu0]; exact_mod_cast (by dsimp only [N]; omega : u.natDegree < N)
      have hP1 : A2'.1 * u + P₁₀ = P₁ := by rw [← hu, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      have hP2 : A1'.1 * u + P₂₀ = P₂ := by
        have hs := mul_left_cancel₀ A2'.2.1.ne_zero (show A2'.1 * (P₂ + P₂₀) = A2'.1 * (A1'.1 * u) by rw [← hAB, hu]; ring)
        rw [← hs, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact ⟨⟨u, hu_mem⟩, by rw [hP1, h1], by rw [hP1]; exact hI1, by rw [hP1]; dsimp only [z]; omega,
        by rw [hP2]; exact hI2, by rw [hP2]; dsimp only [z]; omega⟩
    have hinj : Fib.card ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun u => Irreducible (A2'.1 * u.1 + P₁₀) ∧ z < (A2'.1 * u.1 + P₁₀).natDegree ∧
          Irreducible (A1'.1 * u.1 + P₂₀) ∧ z < (A1'.1 * u.1 + P₂₀).natDegree)).card := by
      let f : MonicDeg H1 → Polynomial.degreeLT (ZMod 2) N := fun G => if h : G ∈ Fib then Classical.choose (hex_u G h) else 0
      refine Finset.card_le_card_of_injOn f (fun G hG => ?_) (fun G₁ h1 G₂ h2 heq => ?_)
      · have hm := Finset.mem_coe.mp hG; refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [show f G = Classical.choose (hex_u G hm) from dite_eq_left hm]; exact (Classical.choose_spec (hex_u G hm)).2
      · have hm1 := Finset.mem_coe.mp h1; have hm2 := Finset.mem_coe.mp h2
        rw [show f G₁ = Classical.choose (hex_u G₁ hm1) from dite_eq_left hm1,
          show f G₂ = Classical.choose (hex_u G₂ hm2) from dite_eq_left hm2] at heq
        have h1' := (Classical.choose_spec (hex_u G₁ hm1)).1; have h2' := (Classical.choose_spec (hex_u G₂ hm2)).1
        rw [heq] at h1'; exact Subtype.ext (add_right_cancel (h1'.trans h2'.symm))
    have hstep : (Fib.card : ℝ) ≤ (2 : ℝ) ^ N * 64 * eulerFacSq (A2'.1 * A1'.1 * (A2'.1 * P₂₀ + A1'.1 * P₁₀)) / (((z / 2 - 1 : ℕ) : ℝ) ^ 2) := by
      rw [mul_comm A2'.1 A1'.1, add_comm (A2'.1 * P₂₀)]
      have hs := selberg_two_linear_sieve (A1 := A1'.1) (A2 := A2'.1) (r1 := P₁₀) (r2 := P₂₀)
        (by dsimp only [z]; omega) hNz
        (by simpa only [mul_comm A1'.1 A2'.1, add_comm (A1'.1 * P₁₀)] using hA0)
      exact ((Nat.cast_le (α := ℝ)).mpr hinj).trans hs
    have heul : eulerFacSq (A2'.1 * A1'.1 * (A2'.1 * P₂₀ + A1'.1 * P₁₀)) ≤ eulerFacSq Δ * eulerFacSq A1'.1 * eulerFacSq A2'.1 := by
      rw [add_comm (A2'.1 * P₂₀), hlin]
      have h1 := Char2Chowla.Part25c2D1.eulerFacSq_mul_le (mul_ne_zero A2'.2.1.ne_zero A1'.2.1.ne_zero) hΔG0
      have h2 := Char2Chowla.Part25c2D1.eulerFacSq_mul_le A2'.2.1.ne_zero A1'.2.1.ne_zero
      have h3 : eulerFacSq (Δ /ₘ G₀) ≤ eulerFacSq Δ := by
        have hd := Polynomial.modByMonic_add_div Δ G₀
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add] at hd
        exact eulerFacSq_of_dvd hΔG0 hΔ0 ⟨G₀, by rw [mul_comm, hd]⟩
      have h4 := h1.trans (mul_le_mul h2 h3 (eulerFacSq_nonneg _)
        (mul_nonneg (eulerFacSq_nonneg _) (eulerFacSq_nonneg _)))
      exact h4.trans_eq (by ring)
    have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ (-(G₀.natDegree : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) N, ← zpow_natCast (2 : ℝ) (H1 - a₁ - a₂), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; dsimp only [N]; omega
    have hz4 : z / 2 - 1 = (H1 - 2 * Bcap) / 4 - 1 := by dsimp only [z]; omega
    refine hstep.trans ?_; rw [h2N, hz4]
    exact div_le_div_of_nonneg_right (by
      have := mul_le_mul_of_nonneg_left heul (show (0 : ℝ) ≤ (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ (-(G₀.natDegree : ℤ)) * 64 by positivity)
      linarith) (sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have _ := eulerFacSq_nonneg Δ; have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; positivity

theorem unif_regime2_pair_density {H1 m Bcap : ℕ} {w₁ w₂ : (ZMod 2)[X]}
    (hne : w₁ ≠ w₂) (hH1m : H1 ≤ m) (hw1 : w₁.natDegree ≤ m ∧ w₁.natDegree ≠ H1)
    (hw2 : w₂.natDegree ≤ m ∧ w₂.natDegree ≠ H1) (hcap : 2 * Bcap + 12 ≤ H1) :
    (((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
        (∃ P₁ ∈ irredSupp (G.1 + w₁), m - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (G.1 + w₂), m - Bcap ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ H1 ≤
      6912 * Real.exp 3 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 *
        ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  set Δ := w₁ + w₂
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  have hΔdeg : Δ.natDegree ≤ m := (Polynomial.natDegree_add_le w₁ w₂).trans (max_le hw1.1 hw2.1)
  set DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter (fun G₀ => G₀.1 ≠ 0 ∧ G₀.1 ∣ Δ)
  let fib : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) → (a₁ a₂ : ℕ) → MonicDeg a₁ → MonicDeg a₂ → Finset (MonicDeg H1) :=
    fun G₀ a₁ a₂ A1' A2' =>
      if G₀.1.natDegree + a₁ ≤ Bcap ∧ G₀.1.natDegree + a₂ ≤ Bcap ∧ IsCoprime A1'.1 A2'.1 then
        (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
          ∃ P₁ P₂ : (ZMod 2)[X], G.1 + w₁ = G₀.1 * A1'.1 * P₁ ∧ G.1 + w₂ = G₀.1 * A2'.1 * P₂ ∧
            Irreducible P₁ ∧ m - Bcap ≤ P₁.natDegree ∧ Irreducible P₂ ∧ m - Bcap ≤ P₂.natDegree)
      else ∅
  have hcov : ((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      (∃ P₁ ∈ irredSupp (G.1 + w₁), m - Bcap ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ irredSupp (G.1 + w₂), m - Bcap ≤ P₂.natDegree))) ⊆
      DivΔ.biUnion (fun G₀ => (Finset.range (Bcap + 1)).biUnion (fun a₁ => (Finset.range (Bcap + 1)).biUnion (fun a₂ =>
        Finset.univ.biUnion (fun A1' : MonicDeg a₁ => Finset.univ.biUnion (fun A2' : MonicDeg a₂ => fib G₀ a₁ a₂ A1' A2'))))) := by
    intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
    obtain ⟨⟨P₁, hP1, hd1⟩, ⟨P₂, hP2, hd2⟩⟩ := hG
    have hM1 := monicDeg_add_monic_and_degree_le G hH1m hw1
    have hM2 := monicDeg_add_monic_and_degree_le G hH1m hw2
    have hPr1 := prime_of_mem_irredSupp hP1; have hPr2 := prime_of_mem_irredSupp hP2
    obtain ⟨A1, hA1⟩ := (dvd_iff_mult_pos hPr1 hM1.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hP1)
    obtain ⟨A2, hA2⟩ := (dvd_iff_mult_pos hPr2 hM2.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hP2)
    have hA10 : A1 ≠ 0 := fun h0 => hM1.1.ne_zero (by rw [hA1, h0, mul_zero])
    have hA20 : A2 ≠ 0 := fun h0 => hM2.1.ne_zero (by rw [hA2, h0, mul_zero])
    have hA1d : A1.natDegree ≤ Bcap := by have := congrArg Polynomial.natDegree hA1; rw [Polynomial.natDegree_mul hPr1.ne_zero hA10] at this; omega
    have hA2d : A2.natDegree ≤ Bcap := by have := congrArg Polynomial.natDegree hA2; rw [Polynomial.natDegree_mul hPr2.ne_zero hA20] at this; omega
    set G₀ := EuclideanDomain.gcd A1 A2
    have hG00 : G₀ ≠ 0 := fun h0 => hA10 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hG0m : G₀.Monic := monic_of_ne_zero hG00
    have hG0Δ : G₀ ∣ Δ := by
      have hsum : Δ = (G.1 + w₁) + (G.1 + w₂) := by dsimp only [Δ]; linear_combination -G.1 * Char2Chowla.Part17d.two_eq_zero_poly
      rw [hsum, hA1, hA2]; exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left A1 A2) _) (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right A1 A2) _)
    have hG0mem : G₀ ∈ Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hG00]
      exact_mod_cast Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hG0Δ hΔ0)
    set A1' := A1 /ₘ G₀; set A2' := A2 /ₘ G₀
    have hGA1 : A1 = G₀ * A1' := by
      have hd := Polynomial.modByMonic_add_div A1 G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr (EuclideanDomain.gcd_dvd_left _ _), zero_add] at hd; exact hd.symm
    have hGA2 : A2 = G₀ * A2' := by
      have hd := Polynomial.modByMonic_add_div A2 G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr (EuclideanDomain.gcd_dvd_right _ _), zero_add] at hd; exact hd.symm
    have hA1'0 : A1' ≠ 0 := fun h0 => hA10 (by rw [hGA1, h0, mul_zero])
    have hA2'0 : A2' ≠ 0 := fun h0 => hA20 (by rw [hGA2, h0, mul_zero])
    have hG1d : G₀.natDegree + A1'.natDegree ≤ Bcap := by have := congrArg Polynomial.natDegree hGA1; rw [Polynomial.natDegree_mul hG00 hA1'0] at this; omega
    have hG2d : G₀.natDegree + A2'.natDegree ≤ Bcap := by have := congrArg Polynomial.natDegree hGA2; rw [Polynomial.natDegree_mul hG00 hA2'0] at this; omega
    set u := EuclideanDomain.gcdA A1 A2
    set v := EuclideanDomain.gcdB A1 A2
    have hBezout : A1 * u + A2 * v = G₀ := (EuclideanDomain.gcd_eq_gcd_ab A1 A2).symm
    have hcpr : IsCoprime A1' A2' := ⟨u, v, mul_left_cancel₀ hG00 (by
      calc G₀ * (u * A1' + v * A2') = A1 * u + A2 * v := by rw [hGA1, hGA2]; ring
        _ = G₀ * 1 := hBezout.trans (mul_one _).symm)⟩
    refine Finset.mem_biUnion.mpr ⟨⟨G₀, hG0mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG00, hG0Δ⟩,
      Finset.mem_biUnion.mpr ⟨A1'.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨A2'.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨⟨A1', monic_of_ne_zero hA1'0, rfl⟩, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨⟨A2', monic_of_ne_zero hA2'0, rfl⟩, Finset.mem_univ _, ?_⟩⟩⟩⟩⟩
    dsimp only [fib]; rw [ite_eq_left ⟨hG1d, hG2d, hcpr⟩]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, P₁, P₂, by rw [hA1, hGA1]; ring, by rw [hA2, hGA2]; ring, hPr1.irreducible, hd1, hPr2.irreducible, hd2⟩
  have hcovR : (((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      (∃ P₁ ∈ irredSupp (G.1 + w₁), m - Bcap ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ irredSupp (G.1 + w₂), m - Bcap ≤ P₂.natDegree))).card : ℝ) ≤
      ∑ G₀ ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
        ∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂, ((fib G₀ a₁ a₂ A1' A2').card : ℝ) := by
    have hnat := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))))))))
    exact_mod_cast hnat
  have hinner : ∀ G₀ ∈ DivΔ, ∀ a₁ ∈ Finset.range (Bcap + 1), ∀ a₂ ∈ Finset.range (Bcap + 1),
      (∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂, ((fib G₀ a₁ a₂ A1' A2').card : ℝ)) ≤
      (2 : ℝ) ^ H1 * ((2 : ℝ) ^ (-(G₀.1.natDegree : ℤ)) * 64 * Real.exp 3 * eulerFacSq Δ / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) := by
    intro G₀ hG₀ a₁ ha₁ a₂ ha₂; have hGm := (Finset.mem_filter.mp hG₀).2
    have ha1le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁); have ha2le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
    set K := (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ (-(G₀.1.natDegree : ℤ)) * 64 * eulerFacSq Δ / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2
    have hKnn : 0 ≤ K := by have _ := eulerFacSq_nonneg Δ; positivity
    have hsum2 : (∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂, ((fib G₀ a₁ a₂ A1' A2').card : ℝ)) ≤
        K * (∑ A1' : MonicDeg a₁, eulerFacSq A1'.1) * (∑ A2' : MonicDeg a₂, eulerFacSq A2'.1) := by
      have hrew : K * (∑ A1' : MonicDeg a₁, eulerFacSq A1'.1) * (∑ A2' : MonicDeg a₂, eulerFacSq A2'.1) =
          ∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂, K * eulerFacSq A1'.1 * eulerFacSq A2'.1 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrew]; refine Finset.sum_le_sum (fun A1' _ => Finset.sum_le_sum (fun A2' _ => ?_))
      dsimp only [fib]; split_ifs with hc
      · exact (unif_regime2_fiber_bound hne hH1m hcap (monic_of_ne_zero hGm.1) hGm.2 hc.1 hc.2.1 A1' A2' hc.2.2).trans_eq (by dsimp only [K]; ring)
      · rw [Finset.card_empty, Nat.cast_zero]; have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; positivity
    have hE1 : (∑ A1' : MonicDeg a₁, eulerFacSq A1'.1) ≤ (2 : ℝ) ^ a₁ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₁; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₁)] at h
    have hE2 : (∑ A2' : MonicDeg a₂, eulerFacSq A2'.1) ≤ (2 : ℝ) ^ a₂ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₂; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₂)] at h
    have h2eq : (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ a₁ * (2 : ℝ) ^ a₂ = (2 : ℝ) ^ H1 := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hexp3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by rw [← Real.exp_add]; congr 1; norm_num
    calc _ ≤ K * ((2 : ℝ) ^ a₁ * Real.exp (3 / 2)) * ((2 : ℝ) ^ a₂ * Real.exp (3 / 2)) :=
          hsum2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hKnn) hE2 (Finset.sum_nonneg (fun _ _ => eulerFacSq_nonneg _)) (by positivity))
      _ = _ := by dsimp only [K]; rw [← hexp3, ← h2eq]; ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1)]
  have hlog_mono : ((Nat.log 2 (Δ.natDegree + 2) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hphi_le : phiRatioInv Δ ≤ 12 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2 :=
    (phiRatioInv_le hΔ0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_mono 2) (by norm_num))
  have heul_le : eulerFacSq Δ ≤ 9 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 4 :=
    (eulerFacSq_le_log hΔ0).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_mono 4) (by norm_num))
  calc _ ≤ ∑ G₀ ∈ DivΔ, ∑ _a₁ ∈ Finset.range (Bcap + 1), ∑ _a₂ ∈ Finset.range (Bcap + 1),
          (2 : ℝ) ^ H1 * ((2 : ℝ) ^ (-(G₀.1.natDegree : ℤ)) * 64 * Real.exp 3 * eulerFacSq Δ / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) :=
        hcovR.trans (Finset.sum_le_sum (fun G₀ hG₀ => Finset.sum_le_sum (fun a₁ ha₁ => Finset.sum_le_sum (fun a₂ ha₂ => hinner G₀ hG₀ a₁ ha₁ a₂ ha₂))))
    _ = (∑ G₀ ∈ DivΔ, (2 : ℝ) ^ (-(G₀.1.natDegree : ℤ))) *
          (64 * Real.exp 3 * eulerFacSq Δ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ H1) := by
        simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ phiRatioInv Δ * (64 * Real.exp 3 * eulerFacSq Δ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ H1) :=
        mul_le_mul_of_nonneg_right (sum_divisors_two_pow_neg_le hΔ0) (by have _ := eulerFacSq_nonneg Δ; positivity)
    _ ≤ (12 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 2) *
          (64 * Real.exp 3 * (9 * ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 4) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ H1) := by
        refine mul_le_mul hphi_le ?_ (by have _ := eulerFacSq_nonneg Δ; positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heul_le (by positivity)) (sq_nonneg _)) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-! ## §3. Shift-Uniform Regime 1, Regime 4bi & One/Two-Prime Degree Densities on `MonicDeg H1` -/

theorem unif_one_prime_deg_density {H1 m dP : ℕ} {w : (ZMod 2)[X]}
    (hH1m : H1 ≤ m) (hw : w.natDegree ≤ m ∧ w.natDegree ≠ H1)
    (hdP_ge : 2 ≤ dP) (hsl : 2 ≤ H1 - (m - dP)) :
    (((Finset.univ : Finset (MonicDeg H1)).filter (fun G => ∃ P ∈ irredSupp (G.1 + w), P.natDegree = dP)).card : ℝ) / (2 : ℝ) ^ H1 ≤
      1 / ((min ((H1 - (m - dP)) / 2) (dP - 1) + 1 : ℕ) : ℝ) := by
  let P : (ZMod 2)[X] → Prop := fun F => ∃ P ∈ irredSupp F, P.natDegree = dP
  have hleft : (Finset.univ : Finset (MonicDeg H1)).filter (fun G => ∃ P ∈ irredSupp (G.1 + w), P.natDegree = dP) =
      (Finset.univ : Finset (MonicDeg H1)).filter (fun G => P (G.1 + w)) := by
    ext G
    simp only [Finset.mem_filter, P]
  rw [hleft, monicDeg_filter_card_eq_shortInterval w P]
  have hright : (shortInterval (w + Polynomial.X ^ H1) H1).filter P =
      (shortInterval (w + Polynomial.X ^ H1) H1).filter (fun F => ∃ P ∈ irredSupp F, P.natDegree = dP) := by
    ext F
    simp only [Finset.mem_filter, P]
  rw [hright]
  set B := w + Polynomial.X ^ H1
  have hB := basePoly_monic_deg hH1m hw.1 hw.2
  by_cases hdle : dP ≤ B.natDegree
  · have hBmax : B.natDegree ≤ m := hB.2.2
    have h := shortInterval_one_prime_density hB.1 rfl hB.2.1 (v := 0) (by rw [Polynomial.natDegree_zero]; omega) hdle (by omega) (by omega)
    simp only [add_zero] at h
    refine h.trans (one_div_le_one_div_of_le (by exact_mod_cast Nat.succ_pos _) ?_)
    exact_mod_cast (by omega : min ((H1 - (m - dP)) / 2) (dP - 1) + 1 ≤ min ((H1 - (B.natDegree - dP)) / 2) (dP - 1) + 1)
  · have hemp : (shortInterval B H1).filter (fun F => ∃ P ∈ irredSupp F, P.natDegree = dP) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
      have hm := Finset.mem_filter.mp hF; obtain ⟨P, hP, hPd⟩ := hm.2
      have hmd := shortInterval_monic_deg hB.1 rfl hB.2.1 (v := 0) (by rw [Polynomial.natDegree_zero]; omega) hm.1
      rw [add_zero] at hmd
      have hle := Polynomial.natDegree_le_of_dvd ((dvd_iff_mult_pos (prime_of_mem_irredSupp hP) hmd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)) hmd.1.ne_zero
      rw [hmd.2, hPd] at hle
      exact hdle hle
    simp only [B] at hemp ⊢
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

theorem unif_two_prime_deg_density {H1 m d1 d2 : ℕ} {w : (ZMod 2)[X]}
    (hH1m : H1 ≤ m) (hw : w.natDegree ≤ m ∧ w.natDegree ≠ H1)
    (hd1 : 2 ≤ d1) (hd2 : 2 ≤ d2) (hsl : 2 ≤ H1 - (m - d2)) :
    (((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
        ∃ P₁ ∈ irredSupp (G.1 + w), ∃ P₂ ∈ irredSupp (G.1 + w), P₁ ≠ P₂ ∧ P₁.natDegree = d1 ∧ P₂.natDegree = d2)).card : ℝ) /
      (2 : ℝ) ^ H1 ≤
      1 / ((d1 : ℝ) * ((min ((H1 - (m - d2)) / 2) (d2 - 1) + 1 : ℕ) : ℝ)) := by
  let P : (ZMod 2)[X] → Prop := fun F => ∃ P₁ ∈ irredSupp F, ∃ P₂ ∈ irredSupp F, P₁ ≠ P₂ ∧ P₁.natDegree = d1 ∧ P₂.natDegree = d2
  have hleft : (Finset.univ : Finset (MonicDeg H1)).filter (fun G => ∃ P₁ ∈ irredSupp (G.1 + w), ∃ P₂ ∈ irredSupp (G.1 + w), P₁ ≠ P₂ ∧ P₁.natDegree = d1 ∧ P₂.natDegree = d2) =
      (Finset.univ : Finset (MonicDeg H1)).filter (fun G => P (G.1 + w)) := by
    ext G
    simp only [Finset.mem_filter, P]
  rw [hleft, monicDeg_filter_card_eq_shortInterval w P]
  have hright : (shortInterval (w + Polynomial.X ^ H1) H1).filter P =
      (shortInterval (w + Polynomial.X ^ H1) H1).filter (fun F => ∃ P₁ ∈ irredSupp F, ∃ P₂ ∈ irredSupp F, P₁ ≠ P₂ ∧ P₁.natDegree = d1 ∧ P₂.natDegree = d2) := by
    ext F
    simp only [Finset.mem_filter, P]
  rw [hright]
  set B := w + Polynomial.X ^ H1
  have hB := basePoly_monic_deg hH1m hw.1 hw.2
  by_cases hsum : d1 + d2 ≤ B.natDegree
  · have hBmax : B.natDegree ≤ m := hB.2.2
    have h := shortInterval_two_prime_density hB.1 rfl hB.2.1 (v := 0) (by rw [Polynomial.natDegree_zero]; omega) hsum (by omega) hd2 (by omega)
    simp only [add_zero] at h
    refine h.trans (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
    exact_mod_cast (by omega : min ((H1 - (m - d2)) / 2) (d2 - 1) + 1 ≤ min ((H1 - (B.natDegree - d2)) / 2) (d2 - 1) + 1)
  · have hemp : (shortInterval B H1).filter (fun F => ∃ P₁ ∈ irredSupp F, ∃ P₂ ∈ irredSupp F, P₁ ≠ P₂ ∧ P₁.natDegree = d1 ∧ P₂.natDegree = d2) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
      have hm := Finset.mem_filter.mp hF; obtain ⟨P₁, h1, P₂, h2, hne, e1, e2⟩ := hm.2
      have hmd := shortInterval_monic_deg hB.1 rfl hB.2.1 (v := 0) (by rw [Polynomial.natDegree_zero]; omega) hm.1
      rw [add_zero] at hmd
      have hPr1 := prime_of_mem_irredSupp h1; have hPr2 := prime_of_mem_irredSupp h2
      have hcop : IsCoprime P₁ P₂ := hPr1.irreducible.coprime_iff_not_dvd.mpr (fun hd => hne (prime_dvd_prime_eq hPr1 hPr2 hd))
      have hdvd := hcop.mul_dvd ((dvd_iff_mult_pos hPr1 hmd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp h1))
        ((dvd_iff_mult_pos hPr2 hmd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp h2))
      have hle := Polynomial.natDegree_le_of_dvd hdvd hmd.1.ne_zero
      rw [Polynomial.natDegree_mul hPr1.ne_zero hPr2.ne_zero, hmd.2, e1, e2] at hle
      exact hsum hle
    simp only [B] at hemp ⊢
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

theorem unif_regime1_and_4bi_density {L m H1 m_box K : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (_hv₀ : v₀ ∈ fibreShifts h) (hm100 : 100 * L + 100 ≤ m)
    (hH1m : H1 ≤ m) (hH1_lo : 8 * m / 10 ≤ H1) (hmb_lo : 7 * m / 10 ≤ m_box)
    (hgap : m - m_box ≤ 2 * K) (hK1 : 1 ≤ K) (hKm : 20 * K ≤ m)
    (hw : ∀ v ∈ fibreShifts h, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ H1) :
    let V := fibreShifts h
    let U1 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      ∃ v ∈ V, ∃ P ∈ irredSupp (G.1 + v₀ + v), m_box ≤ P.natDegree)
    let U4bi := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      ∃ P₁ ∈ irredSupp (G.1 + v₀ + v₀), ∃ P₂ ∈ irredSupp (G.1 + v₀ + v₀),
        P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
        P₁.natDegree < (m_box + 1) / 2 ∧ P₂.natDegree < (m_box + 1) / 2 ∧ m_box ≤ P₁.natDegree + P₂.natDegree)
    (U1.card : ℝ) / (2 : ℝ) ^ H1 ≤ 12 * (L : ℝ) * (K : ℝ) / (m : ℝ) ∧
    (U4bi.card : ℝ) / (2 : ℝ) ^ H1 ≤ 60 * (K : ℝ) / (m : ℝ) := by
  intro V U1 U4bi
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  constructor
  · let fibre (vp : (ZMod 2)[X] × ℕ) := (Finset.univ : Finset (MonicDeg H1)).filter
        (fun G => ∃ P ∈ irredSupp (G.1 + (v₀ + vp.1)), P.natDegree = vp.2)
    have hcov : U1 ⊆ (V ×ˢ Finset.Icc m_box m).biUnion fibre := by
      intro G hG
      simp only [U1, Finset.mem_filter, Finset.mem_univ, true_and] at hG
      obtain ⟨v, hv, P, hP, hge⟩ := hG
      have hM := monicDeg_add_monic_and_degree_le G hH1m (hw v hv)
      rw [add_assoc] at hP
      have hPle := (Polynomial.natDegree_le_of_dvd ((dvd_iff_mult_pos (prime_of_mem_irredSupp hP) hM.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)) hM.1.ne_zero).trans hM.2
      refine Finset.mem_biUnion.mpr ⟨(v, P.natDegree), Finset.mem_product.mpr ⟨hv, Finset.mem_Icc.mpr ⟨hge, hPle⟩⟩, ?_⟩
      simpa only [fibre, Finset.mem_filter, Finset.mem_univ, true_and] using
        (show ∃ Q ∈ irredSupp (G.1 + (v₀ + v)), Q.natDegree = P.natDegree from ⟨P, hP, rfl⟩)
    have hsum : (U1.card : ℝ) / (2 : ℝ) ^ H1 ≤ ∑ vp ∈ V ×ˢ Finset.Icc m_box m,
        ((fibre vp).card : ℝ) / (2 : ℝ) ^ H1 := by
      rw [← Finset.sum_div]
      have hnat := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
      rw [Nat.cast_sum] at hnat
      exact div_le_div_of_nonneg_right hnat (by positivity)
    calc _ ≤ ∑ _vp ∈ V ×ˢ Finset.Icc m_box m, 4 / (m : ℝ) := hsum.trans (Finset.sum_le_sum (fun vp hvp => by
            have hv := (Finset.mem_product.mp hvp).1; have hp := Finset.mem_Icc.mp (Finset.mem_product.mp hvp).2
            refine (unif_one_prime_deg_density hH1m (hw vp.1 hv) (by omega) (by omega)).trans ?_
            rw [div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) hm_pos]
            have : (m : ℝ) ≤ 4 * ((min ((H1 - (m - vp.2)) / 2) (vp.2 - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * (min ((H1 - (m - vp.2)) / 2) (vp.2 - 1) + 1))
            linarith))
      _ = (V.card : ℝ) * (((Finset.Icc m_box m).card : ℕ) : ℝ) * (4 / (m : ℝ)) := by rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
      _ ≤ (L : ℝ) * (3 * (K : ℝ)) * (4 / (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast fibreShifts_card_le h) ?_ (by positivity) (by positivity)) (by positivity)
            rw [Nat.card_Icc]; exact_mod_cast (by omega : m + 1 - m_box ≤ 3 * K)
      _ = 12 * (L : ℝ) * (K : ℝ) / (m : ℝ) := by ring
  · have hemp : U4bi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro G hG
      simp only [U4bi, Finset.mem_filter, Finset.mem_univ, true_and] at hG
      obtain ⟨P₁, _, P₂, _, _, _, _, h1, h2, hsum⟩ := hG
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

end Char2Chowla.Part25c3B

