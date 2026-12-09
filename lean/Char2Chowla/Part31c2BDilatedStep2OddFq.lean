import Char2Chowla.Part31c2ADilatedStep2EvenFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Copyright (c) 2026 CappuChira. MIT License.
-- Dilated Step 2 T-dual Gram L2 O(1 / m^4) bounds over finite fields K of characteristic 2.

namespace Char2Chowla.Part31c2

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
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open Char2Chowla.Part29d
open Char2Chowla.Part31a
open Char2Chowla.Part31b
open Char2Chowla.Part31c1
open scoped Classical

section DilatedStep2

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 800000 in
/-- **Dilated Step 2 Odd Good-Pair Gram Inner Product `O(1 / m^4)` Bound** over `K[X]`. -/
theorem dil_good_pair_gram_odd_le_pow {L E₂ m κ₀ k H_a j₂ K_gap D_cr hstar D₀ : ℕ}
    {c a : Fin L → K[X]} (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    (hm_box48 : 48 + 2 * κ₀ ≤ m) (hmH : H_a + 2 * κ₀ < m) (hkm : k ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L ^ 2 * D_cr + 2 * L * (2 * k + hstar) + 2 * L * (k + D₀) ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (k + 2 * κ₀ + j₂) ≤ m + k)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (c₀ : Kˣ) {G₀ G₀' : Polynomial.degreeLT K (m + 1)}
    (hG0_lc : G₀.1.leadingCoeff = (c₀ : K)) (hG0'_lc : G₀'.1.leadingCoeff = (c₀ : K))
    (hgood0 : ¬ isBadDilColOddK c a m κ₀ j₂ K_gap hstar D₀ k G₀.1)
    (hgood1 : ¬ isBadDilColOddK c a m κ₀ j₂ K_gap hstar D₀ k G₀'.1)
    (hncr : ¬ HasBadDilCrossGcdK c a D_cr G₀.1 G₀'.1) :
    |(dilGramInnerOddK c a m G₀.1 G₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadDilColOddK isBadDilBandsK at hgood0 hgood1; push Not at hgood0 hgood1
  obtain ⟨hG0_ne, hG0_deg, hgood0_i⟩ := hgood0
  obtain ⟨hG0'_ne, hG0'_deg, hgood1_i⟩ := hgood1
  have hG0_le : G₀.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK G₀.2 hG0_ne; omega
  have hG0'_le : G₀'.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK G₀'.2 hG0'_ne; omega
  have hsp_le : ∀ i, (split0K (a i)).natDegree ≤ H_a ∧ (split1K (a i)).natDegree ≤ H_a := fun i => by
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
  set mBox := m - 2 * κ₀
  let idx : Fin (2 * L) → Fin L := fun j => ⟨j.1 % L, Nat.mod_lt j.1 (by omega)⟩
  let Gj : Fin (2 * L) → K[X] := dilTwoSideCondK c a G₀.1 G₀'.1
  let M : Fin (2 * L) → K[X] := fun j => tdualModK (c₀ : K) (Gj j)
  have hGj_props : ∀ j : Fin (2 * L), (Gj j).leadingCoeff = (c₀ : K) ∧
      (c (idx j)).natDegree + (m + 1 - κ₀) ≤ (Gj j).natDegree ∧
      (Gj j).natDegree ≤ (c (idx j)).natDegree + m := fun j => by
    dsimp only [Gj, dilTwoSideCondK]
    have hside : (if j.1 < L then G₀.1 else G₀'.1).leadingCoeff = (c₀ : K) ∧
        m + 1 - κ₀ ≤ (if j.1 < L then G₀.1 else G₀'.1).natDegree ∧
        (if j.1 < L then G₀.1 else G₀'.1).natDegree ≤ m ∧
        (if j.1 < L then G₀.1 else G₀'.1) ≠ 0 := by
      split_ifs
      · exact ⟨hG0_lc, hG0_deg, hG0_le, hG0_ne⟩
      · exact ⟨hG0'_lc, hG0'_deg, hG0'_le, hG0'_ne⟩
    have hcm := (hc (idx j)).1
    have hCG_lc : (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1)).leadingCoeff = (c₀ : K) := by
      rw [Polynomial.leadingCoeff_mul, hcm.leadingCoeff, one_mul, hside.1]
    have hCG_deg : (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1)).natDegree =
        (c (idx j)).natDegree + (if j.1 < L then G₀.1 else G₀'.1).natDegree :=
      Polynomial.natDegree_mul hcm.ne_zero hside.2.2.2
    have hlt : (split0K (a (idx j))).natDegree < (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1)).natDegree := by
      have := (hsp_le (idx j)).1; omega
    have hp := add_leadingCoeff_and_natDegree_eq hlt
    exact ⟨by change ((c (idx j) * _) + _).leadingCoeff = _; rw [hp.1, hCG_lc],
      by change _ ≤ ((c (idx j) * _) + _).natDegree; rw [hp.2, hCG_deg]; omega,
      by change ((c (idx j) * _) + _).natDegree ≤ _; rw [hp.2, hCG_deg]; omega⟩
  have hGj_ne : ∀ j : Fin (2 * L), Gj j ≠ 0 := fun j h0 =>
    c₀.ne_zero (by rw [← (hGj_props j).1, h0, Polynomial.leadingCoeff_zero])
  have hM_props : ∀ j : Fin (2 * L), (M j).Monic ∧
      (M j).natDegree = if Polynomial.X ∣ Gj j then (Gj j).natDegree - 1 else (Gj j).natDegree := fun j =>
    ⟨tdualModK_monic c₀.ne_zero (hGj_props j).1, tdualModK_natDegree c₀.ne_zero (hGj_props j).1⟩
  set R := dilStep2BadModK c a (c₀ : K) G₀.1 G₀'.1 j₂
  have hBase := dilBaseBadModK_props hc ha
  have hCrossM := dilCrossGcdPolyK_monic c a G₀.1 G₀'.1
  have hCrossD := dilCrossGcdPolyK_natDegree_le hncr
  have hRmon : R.Monic := by
    unfold R dilStep2BadModK
    exact ((hBase.1.mul hCrossM).mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ (fun _ _ =>
        Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)))
  have hRdeg : R.natDegree ≤ (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L ^ 2 * D_cr +
      2 * L * (2 * k + hstar) + 2 * L * (k + D₀) := by
    unfold R dilStep2BadModK
    have h1 : (∏ j : Fin (2 * L), sqfullPartK (Polynomial.C (c₀ : K)⁻¹ * Gj j)).natDegree ≤ 2 * L * (2 * k + hstar) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _j : Fin (2 * L), (2 * k + hstar) := Finset.sum_le_sum (fun j _ => by
            rw [sqfullPartK_C_mul (inv_ne_zero c₀.ne_zero)]
            have hfac := dil_eq_gcd_mul_copPart (hc (idx j)).1 (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1)
            have hgp := dilGcdK_props (hc (idx j)).1 (split0K (a (idx j)))
            have hcop0 : copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1) ≠ 0 := fun h0 =>
              hGj_ne j (by change c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)) = 0; rw [hfac, h0, mul_zero])
            have hsq := sqfullPartK_mul_natDegree_le hgp.1.ne_zero hcop0
            rw [← hfac] at hsq
            have hgd : (sqfullPartK (copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1))).natDegree ≤ hstar := by
              split_ifs
              · exact (hgood0_i (idx j)).1
              · exact (hgood1_i (idx j)).1
            have := hgp.2.2.2.1; have := (hc (idx j)).2
            change (sqfullPartK (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)))).natDegree ≤ _
            omega)
        _ = 2 * L * (2 * k + hstar) := by simp
    have h2 : (∏ j : Fin (2 * L), j0SmoothSqfK j₂ (Polynomial.C (c₀ : K)⁻¹ * Gj j)).natDegree ≤ 2 * L * (k + D₀) := by
      rw [Polynomial.natDegree_prod_of_monic Finset.univ (fun j : Fin (2 * L) => j0SmoothSqfK j₂ (Polynomial.C (c₀ : K)⁻¹ * Gj j)) (fun _ _ =>
        Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1))]
      calc _ ≤ ∑ _j : Fin (2 * L), (k + D₀) := Finset.sum_le_sum (fun j _ => by
            rw [j0SmoothSqfK_C_mul (inv_ne_zero c₀.ne_zero)]
            have hfac := dil_eq_gcd_mul_copPart (hc (idx j)).1 (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1)
            have hgp := dilGcdK_props (hc (idx j)).1 (split0K (a (idx j)))
            have hcop0 : copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1) ≠ 0 := fun h0 =>
              hGj_ne j (by change c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)) = 0; rw [hfac, h0, mul_zero])
            have hsm := j0SmoothSqfK_mul_natDegree_le (j₀ := j₂) hgp.1.ne_zero hcop0
            rw [← hfac] at hsm
            have hgd : (j0SmoothSqfK j₂ (copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1))).natDegree ≤ D₀ := by
              split_ifs
              · exact (hgood0_i (idx j)).2.1
              · exact (hgood1_i (idx j)).2.1
            have := hgp.2.2.2.1; have := (hc (idx j)).2
            change (j0SmoothSqfK j₂ (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)))).natDegree ≤ _
            omega)
        _ = 2 * L * (k + D₀) := by simp
    have hm1 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a * dilCrossGcdPolyK c a G₀.1 G₀'.1 *
      ∏ j : Fin (2 * L), sqfullPartK (Polynomial.C (c₀ : K)⁻¹ * Gj j))
      (q := ∏ j : Fin (2 * L), j0SmoothSqfK j₂ (Polynomial.C (c₀ : K)⁻¹ * Gj j))
    have hm2 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a * dilCrossGcdPolyK c a G₀.1 G₀'.1)
      (q := ∏ j : Fin (2 * L), sqfullPartK (Polynomial.C (c₀ : K)⁻¹ * Gj j))
    have hm3 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a) (q := dilCrossGcdPolyK c a G₀.1 G₀'.1)
    have := hBase.2.1
    change (dilBaseBadModK c a * dilCrossGcdPolyK c a G₀.1 G₀'.1 *
      (∏ j : Fin (2 * L), sqfullPartK (Polynomial.C (c₀ : K)⁻¹ * Gj j)) *
      (∏ j : Fin (2 * L), j0SmoothSqfK j₂ (Polynomial.C (c₀ : K)⁻¹ * Gj j))).natDegree ≤ _
    omega
  have hBaseR : dilBaseBadModK c a ∣ R := by
    unfold R dilStep2BadModK; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hCrossR : dilCrossGcdPolyK c a G₀.1 G₀'.1 ∣ R := by
    unfold R dilStep2BadModK; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hsqfR : ∀ j : Fin (2 * L), sqfullPartK (M j) ∣ R := fun j => by
    have h1 := sqfullPartK_tdualModK_dvd (G := Gj j) c₀.ne_zero (hGj_ne j)
    refine dvd_trans h1 ?_
    unfold R dilStep2BadModK
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _
  have hsmallR : ∀ j : Fin (2 * L), ∀ P ∈ irredSuppK (sqfreePartK (M j)), P.natDegree ≤ j₂ → P ∣ R := fun j P hP hPle => by
    by_cases hPX : P = Polynomial.X
    · subst hPX; exact dvd_trans hBase.2.2.1 hBaseR
    · have hP' : P ∈ irredSuppK (sqfreePartK (Polynomial.C (c₀ : K)⁻¹ * Gj j)) :=
        (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X c₀.ne_zero (hGj_ne j) hPX).mp hP
      unfold R dilStep2BadModK
      refine dvd_mul_of_dvd_right (dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))) _
      unfold j0SmoothSqfK; exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hP', hPle⟩)
  set S_lp := (Finset.univ.biUnion (fun j : Fin (2 * L) => irredSuppK (sqfreePartK (M j)))).filter
    (fun P => j₂ < P.natDegree ∧ ¬ (P ∣ R))
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1; exact monic_of_mem_irredSuppK hPm
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1; exact prime_of_mem_irredSuppK hPm
  have hP_in_cop : ∀ (j : Fin (2 * L)) {P : K[X]}, P ∈ irredSuppK (sqfreePartK (M j)) → ¬ (P ∣ R) →
      P ∈ irredSuppK (copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1)) :=
    fun j P hP hPnR => by
      have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
      have hPdM : P ∣ M j := ((mem_irredSuppK_iff (hM_props j).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
      have hPdG : P ∣ Gj j := by
        have h1 : P ∣ Polynomial.C (c₀ : K)⁻¹ * Gj j := by rw [C_inv_mul_eq_tdualModK (c₀ : K)]; exact dvd_mul_of_dvd_right hPdM _
        have huC : IsUnit (Polynomial.C (c₀ : K)⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero c₀.ne_zero))
        exact huC.dvd_mul_left.mp h1
      have hfac := dil_eq_gcd_mul_copPart (hc (idx j)).1 (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1)
      have hgp := dilGcdK_props (hc (idx j)).1 (split0K (a (idx j)))
      have hcop0 : copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1) ≠ 0 := fun h0 =>
        hGj_ne j (by change c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)) = 0; rw [hfac, h0, mul_zero])
      change P ∣ c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)) at hPdG; rw [hfac] at hPdG
      have hPnd_g : ¬ (P ∣ dilGcdK (c (idx j)) (split0K (a (idx j)))) := fun hdg =>
        hPnR (dvd_trans (dvd_trans (dvd_trans hdg hgp.2.1) (hBase.2.2.2.1 (idx j))) hBaseR)
      exact (mem_irredSuppK_iff hcop0).mpr ⟨hPm, hPpr.irreducible, (hPpr.dvd_or_dvd hPdG).resolve_left hPnd_g⟩
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m + k := fun P hP => by
    obtain ⟨j, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hPd := ((mem_irredSuppK_iff (hM_props j).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hPm).1).2.2
    have hle := Polynomial.natDegree_le_of_dvd hPd (hM_props j).1.ne_zero
    rw [(hM_props j).2] at hle; have := (hGj_props j).2.2; have := (hc (idx j)).2; split_ifs at hle <;> omega
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m + k) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨j, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hcop := hP_in_cop j hPm (Finset.mem_filter.mp hP).2.2
    have h1' : m - (2 * κ₀ + K_gap) ≤ P.natDegree := by dsimp only [mBox] at h1; omega
    by_cases hs : j.1 < L
    · rw [ite_eq_left hs] at hcop; have := (hgood0_i (idx j)).2.2.1 P hcop h1; omega
    · rw [ite_eq_right hs] at hcop; have := (hgood1_i (idx j)).2.2.1 P hcop h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨j, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
      have hcop := hP_in_cop j hPm (Finset.mem_filter.mp hP).2.2
      have h2' : P.natDegree ≤ (m + 1) / 2 := by dsimp only [mBox] at h2; omega
      by_cases hs : j.1 < L
      · rw [ite_eq_left hs] at hcop; have := (hgood0_i (idx j)).2.2.2 P hcop h1; omega
      · rw [ite_eq_right hs] at hcop; have := (hgood1_i (idx j)).2.2.2 P hcop h1; omega
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    let j0 : Fin (2 * L) := ⟨0, by omega⟩
    have h1 := largePrimes_sum_ge_of_one_conductor (M₀ := M j0) (R := R) (S_lp := S_lp)
      (hM_props j0).1 hRmon (hsqfR j0) (fun P hP => by
        by_cases hPR : P ∣ R
        · exact Or.inl hPR
        · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ j0, hP⟩, ?_, hPR⟩)
          by_contra hle; push Not at hle; exact hPR (hsmallR j0 P hP hle))
    have hMd := (hM_props j0).2
    have hMd_ge : m - κ₀ ≤ (M j0).natDegree := by
      have := (hGj_props j0).2.1; split_ifs at hMd <;> omega
    dsimp only [mBox] at *; omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m + k)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by dsimp only [mBox]; omega) hS_deg_le hS_no_top
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ (2 * L) * (m + k) := by
    have h1 : (∑ P ∈ S_lp, P.natDegree) ≤ ∑ j : Fin (2 * L), ∑ P ∈ irredSuppK (sqfreePartK (M j)), P.natDegree := by
      refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
      have aux : ∀ s : Finset (Fin (2 * L)), (∑ P ∈ s.biUnion (fun j => irredSuppK (sqfreePartK (M j))), P.natDegree) ≤
          ∑ j ∈ s, ∑ P ∈ irredSuppK (sqfreePartK (M j)), P.natDegree := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hx]
          exact ((Nat.le_add_right _ _).trans_eq Finset.sum_union_inter).trans (Nat.add_le_add_left ih _)
      exact aux Finset.univ
    refine h1.trans ?_
    calc _ ≤ ∑ j : Fin (2 * L), (M j).natDegree := Finset.sum_le_sum (fun j _ => by
          have hdvd : (∏ P ∈ irredSuppK (sqfreePartK (M j)), P) ∣ M j := by
            have h1' : (∏ P ∈ irredSuppK (sqfreePartK (M j)), P) = sqfreePartK (M j) := by
              conv_rhs => unfold sqfreePartK
              refine Finset.prod_congr ?_ (fun _ _ => rfl); ext P
              rw [Finset.mem_filter]; exact mem_irredSuppK_sqfreePartK
            rw [h1']; exact ⟨sqfullPartK (M j), monic_eq_sqfreePartK_mul_sqfullPartK (hM_props j).1⟩
          have hle := Polynomial.natDegree_le_of_dvd hdvd (hM_props j).1.ne_zero
          rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hle)
      _ ≤ ∑ _j : Fin (2 * L), (m + k) := Finset.sum_le_sum (fun j _ => by
          rw [(hM_props j).2]; have := (hGj_props j).2.2; have := (hc (idx j)).2; split_ifs <;> omega)
      _ = (2 * L) * (m + k) := by simp
  have hS_sum_le_4Lm : (∑ P ∈ S_lp, P.natDegree) ≤ (4 * L) * m := hS_sum_le.trans (by nlinarith)
  set α := (mBox + 1) / 2; set β := mBox / 2
  have hαβ : α + β = mBox := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  -- Average over `G₁_base ∈ MonicDegK K m` shifted by `X * frobNormMapK x`
  let g_fn : K[X] → ℤ := fun G₁ =>
    (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁ + split1K (a i)) ^ 2)) *
    (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁ + split1K (a i)) ^ 2))
  have havg := abs_sum_monicDegK_le_X_subBox_avg_31c (K := K) (m := m) (mBox := mBox) (by omega)
    g_fn (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) (fun G₁_base => by
      have hCnn : 0 ≤ vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
        unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
      rw [← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ mBox)]
      by_cases hkill : ∃ j : Fin (2 * L), Polynomial.X ∣ Gj j ∧ Polynomial.X ∣ c (idx j) * G₁_base.1 + split1K (a (idx j))
      · obtain ⟨j, hXG, hXw⟩ := hkill
        have hzero : ∀ x ∈ subBoxK α β 0, g_fn (G₁_base.1 + Polynomial.X * frobNormMapK x) = 0 := fun x _ => by
          have hXtot : Polynomial.X ∣ c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j)) := by
            rw [show c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j)) =
              (c (idx j) * G₁_base.1 + split1K (a (idx j))) + Polynomial.X * (c (idx j) * frobNormMapK x) by ring]
            exact dvd_add hXw (dvd_mul_right _ _)
          have hmu0 : muK ((Gj j) ^ 2 + Polynomial.X * (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) ^ 2) = 0 := by
            have h1 := muK_tdual_star_dvd_K (G := Gj j) (F₁ := c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x))
              (w := split1K (a (idx j))) hXG one_ne_zero
            rw [ite_eq_left hXtot] at h1; exact h1
          dsimp only [g_fn]
          have hGj_eq : Gj j = c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)) := rfl
          rw [hGj_eq] at hmu0
          by_cases hs : j.1 < L
          · rw [ite_eq_left hs] at hmu0
            have hp1 : (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 +
                Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (idx j)) hmu0
            rw [hp1, zero_mul]
          · rw [ite_eq_right hs] at hmu0
            have hp2 : (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 +
                Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ (idx j)) hmu0
            rw [hp2, mul_zero]
        have hsum0 : (∑ x ∈ subBoxK α β 0, (g_fn (G₁_base.1 + Polynomial.X * frobNormMapK x) : ℝ)) = 0 := by
          rw [← Int.cast_sum, Finset.sum_eq_zero hzero, Int.cast_zero]
        change |∑ x ∈ subBoxK α β 0, (g_fn (G₁_base.1 + Polynomial.X * frobNormMapK x) : ℝ)| / (qK K : ℝ) ^ mBox ≤ _
        rw [hsum0, abs_zero, zero_div]; exact hCnn
      · push Not at hkill
        let s : Fin (2 * L) → K[X] := fun j =>
          if Polynomial.X ∣ Gj j then Polynomial.C (c₀ : K)⁻¹ * Polynomial.X * c (idx j)
          else Polynomial.C (c₀ : K)⁻¹ * Polynomial.X ^ 2 * c (idx j)
        let b : Fin (2 * L) → K[X] := fun j =>
          if Polynomial.X ∣ Gj j then Polynomial.C (c₀ : K)⁻¹ * (c (idx j) * G₁_base.1 + split1K (a (idx j)))
          else Polynomial.C (c₀ : K)⁻¹ * Polynomial.X * (c (idx j) * G₁_base.1 + split1K (a (idx j)))
        let F0_base_td : Fin (2 * L) → K[X] := fun j =>
          if Polynomial.X ∣ Gj j then c (idx j) * G₁_base.1 + split1K (a (idx j))
          else Polynomial.X * (c (idx j) * G₁_base.1 + split1K (a (idx j)))
        let F1_td : Fin (2 * L) → K[X] := fun j => Polynomial.C (c₀ : K) * M j
        have hterm_eq : ∀ x ∈ subBoxK α β 0,
            g_fn (G₁_base.1 + Polynomial.X * frobNormMapK x) =
            ∏ j : Fin (2 * L), muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) := fun x _ => by
          have hsplit2L : ∀ f : Fin (2 * L) → ℤ,
              (∏ j : Fin (2 * L), f j) =
                (∏ i : Fin L, f ⟨i.1, by omega⟩) * (∏ i : Fin L, f ⟨i.1 + L, by omega⟩) := fun f => by
            have hdisj : Disjoint (Finset.univ.image (fun i : Fin L => (⟨i.1, by omega⟩ : Fin (2 * L))))
                (Finset.univ.image (fun i : Fin L => (⟨i.1 + L, by omega⟩ : Fin (2 * L)))) := by
              rw [Finset.disjoint_left]; intro y hy1 hy2
              obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hy1
              obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp hy2
              have := congrArg Fin.val heq; dsimp only at this; omega
            have hunion : (Finset.univ : Finset (Fin (2 * L))) =
                Finset.univ.image (fun i : Fin L => (⟨i.1, by omega⟩ : Fin (2 * L))) ∪
                Finset.univ.image (fun i : Fin L => (⟨i.1 + L, by omega⟩ : Fin (2 * L))) := by
              ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff, true_and]
              by_cases hj : j.1 < L
              · exact Or.inl ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
              · exact Or.inr ⟨⟨j.1 - L, by omega⟩, Fin.ext (by dsimp only; omega)⟩
            rw [hunion, Finset.prod_union hdisj,
              Finset.prod_image (f := f) (g := fun i : Fin L => (⟨i.1, by omega⟩ : Fin (2 * L)))
                (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; exact this)),
              Finset.prod_image (f := f) (g := fun i : Fin L => (⟨i.1 + L, by omega⟩ : Fin (2 * L)))
                (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))]
          have hfactor : ∀ j : Fin (2 * L),
              muK ((Gj j) ^ 2 + Polynomial.X * (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) ^ 2) =
              - muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) := fun j => by
            by_cases hXG : Polynomial.X ∣ Gj j
            · have hXn : ¬ (Polynomial.X ∣ c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) := fun hd => by
                apply hkill j hXG
                have heq : c (idx j) * G₁_base.1 + split1K (a (idx j)) =
                    (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) -
                    Polynomial.X * (c (idx j) * frobNormMapK x) := by ring
                rw [heq]; exact dvd_sub hd (dvd_mul_right _ _)
              have h1 := muK_tdual_star_dvd_K (G := Gj j) (F₁ := c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x))
                (w := split1K (a (idx j))) hXG (inv_ne_zero c₀.ne_zero)
              rw [ite_eq_right hXn] at h1; rw [h1]; apply congrArg (fun p => - muK p)
              dsimp only [s, b, M, tdualModK]; rw [ite_eq_left hXG, ite_eq_left hXG, ite_eq_left hXG]; ring
            · have h1 := muK_tdual_sharp_K (G := Gj j) (F₁ := c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x))
                (w := split1K (a (idx j))) hXG (inv_ne_zero c₀.ne_zero)
              rw [h1]; apply congrArg (fun p => - muK p)
              dsimp only [s, b, M, tdualModK]; rw [ite_eq_right hXG, ite_eq_right hXG, ite_eq_right hXG]; ring
          have hLHS_eq : g_fn (G₁_base.1 + Polynomial.X * frobNormMapK x) =
              ∏ j : Fin (2 * L), muK ((Gj j) ^ 2 + Polynomial.X * (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) ^ 2) := by
            dsimp only [g_fn]; rw [hsplit2L]
            refine congrArg₂ HMul.hMul ?_ ?_
            · refine Finset.prod_congr rfl (fun i _ => ?_)
              have hmod : idx ⟨i.1, by omega⟩ = i := Fin.ext (Nat.mod_eq_of_lt i.2)
              have hG : Gj ⟨i.1, by omega⟩ = c i * G₀.1 + split0K (a i) := by
                change c (idx ⟨i.1, by omega⟩) * (if i.1 < L then G₀.1 else G₀'.1) + split0K (a (idx ⟨i.1, by omega⟩)) = _
                rw [hmod, ite_eq_left i.2]
              rw [hG, hmod]
            · refine Finset.prod_congr rfl (fun i _ => ?_)
              have hmod : idx ⟨i.1 + L, by omega⟩ = i := Fin.ext (by
                dsimp only [idx]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
              have hG : Gj ⟨i.1 + L, by omega⟩ = c i * G₀'.1 + split0K (a i) := by
                change c (idx ⟨i.1 + L, by omega⟩) * (if i.1 + L < L then G₀.1 else G₀'.1) + split0K (a (idx ⟨i.1 + L, by omega⟩)) = _
                rw [hmod, ite_eq_right (by omega)]
              rw [hG, hmod]
          rw [hLHS_eq]
          calc (∏ j : Fin (2 * L), muK ((Gj j) ^ 2 + Polynomial.X * (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) ^ 2))
              = ∏ j : Fin (2 * L), (-1 : ℤ) * muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) :=
                Finset.prod_congr rfl (fun j _ => by rw [hfactor j]; ring)
            _ = (-1 : ℤ) ^ (2 * L) * ∏ j : Fin (2 * L), muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ = ∏ j : Fin (2 * L), muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) := by
                rw [pow_mul]; norm_num
        let sys : DilatedSubBoxSystemK K :=
          { J := 2 * L
            hJ := by omega
            α := α
            β := β
            hbal := hbal
            j₀ := j₂
            M := M
            s := s
            b := b
            ε := fun j => evenInfSignK (F0_base_td j) (F1_td j)
            hMm := fun j => (hM_props j).1
            hε := fun j => by unfold evenInfSignK infSignK Char2Chowla.Part1.signZ2; dsimp only; split_ifs <;> simp
            hsingle := fun x hx j => by
              have hfn : frobNormMapK x ∈ Polynomial.degreeLT K mBox := by
                rw [← hαβ]; exact (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx
              have hCG1_m : (c (idx j) * G₁_base.1 + split1K (a (idx j))).Monic ∧
                  (c (idx j) * G₁_base.1 + split1K (a (idx j))).natDegree = (c (idx j)).natDegree + m := by
                have hcm := (hc (idx j)).1
                have hm1 : (c (idx j) * G₁_base.1).Monic := hcm.mul G₁_base.2.1
                have hd1 : (c (idx j) * G₁_base.1).natDegree = (c (idx j)).natDegree + m := by
                  rw [Polynomial.natDegree_mul hcm.ne_zero G₁_base.2.1.ne_zero, G₁_base.2.2]
                have hlt : (split1K (a (idx j))).natDegree < (c (idx j) * G₁_base.1).natDegree := by
                  have := (hsp_le (idx j)).2; omega
                have hlt_d : (split1K (a (idx j))).degree < (c (idx j) * G₁_base.1).degree := by
                  rw [Polynomial.degree_eq_natDegree hm1.ne_zero]
                  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
                exact ⟨hm1.add_of_left hlt_d, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hd1]⟩
              let δj : K[X] := if Polynomial.X ∣ Gj j then Polynomial.X * c (idx j) * frobNormMapK x
                else Polynomial.X ^ 2 * c (idx j) * frobNormMapK x
              have hCmul_eq : s j * frobNormMapK x + b j = Polynomial.C (c₀ : K)⁻¹ * (F0_base_td j + δj) := by
                dsimp only [s, b, F0_base_td, δj]; split_ifs <;> ring
              have hmu_eq : muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) =
                  muK ((F0_base_td j + δj) ^ 2 + Polynomial.X * (F1_td j) ^ 2) := by
                rw [hCmul_eq]
                have halg : (Polynomial.C (c₀ : K)⁻¹ * (F0_base_td j + δj)) ^ 2 + Polynomial.X * (M j) ^ 2 =
                    Polynomial.C ((c₀ : K)⁻¹ ^ 2) * ((F0_base_td j + δj) ^ 2 + Polynomial.X * (F1_td j) ^ 2) := by
                  dsimp only [F1_td]; rw [map_pow]
                  have hc1 : Polynomial.C (c₀ : K)⁻¹ * Polynomial.C (c₀ : K) = 1 := by
                    rw [← map_mul, inv_mul_cancel₀ c₀.ne_zero, map_one]
                  calc (Polynomial.C (c₀ : K)⁻¹ * (F0_base_td j + δj)) ^ 2 + Polynomial.X * (M j) ^ 2
                      = Polynomial.C (c₀ : K)⁻¹ ^ 2 * (F0_base_td j + δj) ^ 2 +
                        Polynomial.X * ((Polynomial.C (c₀ : K)⁻¹ * Polynomial.C (c₀ : K)) * M j) ^ 2 := by rw [hc1, one_mul]; ring
                    _ = _ := by ring
                rw [halg, muK_C_mul (pow_ne_zero 2 (inv_ne_zero c₀.ne_zero))]
              have hF0b_props : (F0_base_td j).Monic ∧
                  (F0_base_td j).natDegree = if Polynomial.X ∣ Gj j then (c (idx j)).natDegree + m else (c (idx j)).natDegree + m + 1 := by
                dsimp only [F0_base_td]; split_ifs
                · exact hCG1_m
                · exact ⟨Polynomial.monic_X.mul hCG1_m.1, by
                    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hCG1_m.1.ne_zero, Polynomial.natDegree_X, hCG1_m.2]; ring⟩
              have hdm : (M j).natDegree < (F0_base_td j).natDegree := by
                rw [(hM_props j).2, hF0b_props.2]
                have := (hGj_props j).2.2; have := (hGj_props j).2.1; split_ifs <;> omega
              have hδdeg : (F0_base_td j).natDegree + δj.natDegree ≤ 2 * (M j).natDegree := by
                rw [(hM_props j).2, hF0b_props.2]
                have hGge := (hGj_props j).2.1
                dsimp only [δj]; split_ifs
                · have hdle : (Polynomial.X * c (idx j) * frobNormMapK x).natDegree ≤ (c (idx j)).natDegree + mBox := by
                    by_cases hx0 : frobNormMapK x = 0
                    · rw [hx0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
                    · have hlt := natDegree_lt_of_mem_degreeLTK hfn hx0
                      exact Polynomial.natDegree_mul_le.trans (by
                        have := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := c (idx j))
                        rw [Polynomial.natDegree_X] at this; omega)
                  dsimp only [mBox] at hdle; omega
                · have hdle : (Polynomial.X ^ 2 * c (idx j) * frobNormMapK x).natDegree ≤ (c (idx j)).natDegree + mBox + 1 := by
                    by_cases hx0 : frobNormMapK x = 0
                    · rw [hx0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
                    · have hlt := natDegree_lt_of_mem_degreeLTK hfn hx0
                      exact Polynomial.natDegree_mul_le.trans (by
                        have := Polynomial.natDegree_mul_le (p := Polynomial.X ^ 2) (q := c (idx j))
                        rw [Polynomial.natDegree_X_pow] at this; omega)
                  dsimp only [mBox] at hdle; omega
              have h1 := single_crt_split_of_sign_K (M := M j) (u := 0) (hM_props j).1
                (splitPairK (s j * frobNormMapK x + b j)) (evenInfSignK (F0_base_td j) (F1_td j))
                (fun W hcop hW => by
                  rw [frobNormMapK_splitPairK, add_zero] at hcop hW ⊢
                  rw [hmu_eq]
                  have hcop' : IsCoprime (F0_base_td j + δj) (M j) := by
                    rw [hCmul_eq] at hcop
                    have hu : IsUnit (Polynomial.C (c₀ : K)⁻¹) :=
                      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero c₀.ne_zero))
                    exact (isCoprime_mul_unit_left_left hu _ _).mp hcop
                  rw [hCmul_eq] at hW ⊢
                  exact muK_frob_single_even hF0b_props.1 rfl c₀.ne_zero (hM_props j).1 rfl rfl hdm hδdeg hcop' hW)
              simpa only [frobNormMapK_splitPairK, add_zero, chiDilMulPK] using h1
            R := R
            hRm := hRmon
            hRdeg := by omega
            hsqfR := hsqfR
            hPR_s := fun j P _ hIrr hPnR hPs => by
              have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
              have huC : IsUnit (Polynomial.C (c₀ : K)⁻¹) :=
                Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero c₀.ne_zero))
              have hPnX : ¬ (P ∣ Polynomial.X) := fun hX => hPnR (dvd_trans hX (dvd_trans hBase.2.2.1 hBaseR))
              have hPnc : ¬ (P ∣ c (idx j)) := fun hc' => hPnR (dvd_trans hc' (dvd_trans (hBase.2.2.2.1 (idx j)) hBaseR))
              dsimp only [s] at hPs; split_ifs at hPs
              · rw [mul_assoc] at hPs
                rcases hPpr.dvd_or_dvd (huC.dvd_mul_left.mp hPs) with hX | hc'; exact hPnX hX; exact hPnc hc'
              · rw [mul_assoc] at hPs
                rcases hPpr.dvd_or_dvd (huC.dvd_mul_left.mp hPs) with hX2 | hc'; exact hPnX (hPpr.dvd_of_dvd_pow hX2); exact hPnc hc'
            hcompat := fun P hIrr hPm hPnR j₁ j₂ h1 h2 => by
              have hP1 : P ∣ M j₁ := ((mem_irredSuppK_iff (hM_props j₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h1).1).2.2
              have hP2 : P ∣ M j₂ := ((mem_irredSuppK_iff (hM_props j₂).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h2).1).2.2
              exact (dil_step2_compat_and_sep (fun i => (hc i).1) hndeg c₀.ne_zero G₀.1 G₀'.1 G₁_base.1
                hGj_ne hBaseR hCrossR hPm hIrr hPnR hP1 hP2).1
            hsep := fun P hPm hIrr hPnR j₁ j₂ hne h1 h2 => by
              have hP1 : P ∣ M j₁ := ((mem_irredSuppK_iff (hM_props j₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h1).1).2.2
              have hP2 : P ∣ M j₂ := ((mem_irredSuppK_iff (hM_props j₂).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h2).1).2.2
              exact (dil_step2_compat_and_sep (fun i => (hc i).1) hndeg c₀.ne_zero G₀.1 G₀'.1 G₁_base.1
                hGj_ne hBaseR hCrossR hPm hIrr hPnR hP1 hP2).2 hne
            T := T
            hTsub := hTsub
            hTge := by rwa [hαβ]
            hTlt := by rwa [hαβ]
            hT1 := hT1
            hrest_cap := by rwa [hαβ] }
        have ht_le : sys.Bs.length ≤ 4 * L := by
          change (greedyBinPackK (α + β - j₂) (S_lp \ T).toList).length ≤ 4 * L
          rw [hαβ]
          have h1 := card_greedyBinPackK_le_two_mul_M (m := m + k) (mBox := mBox) (j₀ := j₂) (M_cnt := 2 * L)
            (by omega) hTsub (by dsimp only [mBox]; omega) hS_mon hS_sum_le hTge (by
              have hsub : (m + k) - mBox + j₂ = k + 2 * κ₀ + j₂ := by dsimp only [mBox]; omega
              rw [hsub]; simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
          exact h1.trans_eq (by ring)
        have hsumB : (∑ r : Fin sys.Bs.length, (irredSuppK (sys.Bs[r.1])).card) ≤ (4 * L) * m :=
          (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le_4Lm
        have hQirred : irredSuppK sys.Qstar = T :=
          prod_monic_primes_irredSuppK_eq_31b T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
        have hQdeg : sys.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
          Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
        have hωm : (irredSuppK sys.Qstar).card ≤ (4 * L) * m := by
          rw [hQirred]
          calc T.card = ∑ _P ∈ T, 1 := by simp
            _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
            _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
            _ ≤ (4 * L) * m := hS_sum_le_4Lm
        have hRterm : (qK K : ℝ) ^ (-((α + β - 2 * R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
          refine le_trans ?_ hqmb16
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by
            dsimp only [mBox] at *; omega))
        have hbr : ((irredSuppK sys.Qstar).card ≤ 2 ∧ K_gap ≤ (α + β) - sys.Qstar.natDegree ∧
              (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
            (48 ≤ α + β ∧ (α + β) / 6 - 1 ≤ (α + β) - sys.Qstar.natDegree ∧
              ((2 : ℝ) ^ (3 * (4 * L) + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
              (qK K : ℝ) ^ (-(((α + β) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
          rcases hTcase with ⟨hTc, hTgap⟩ | hT56
          · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg, hαβ]; omega, hqK⟩
          · exact Or.inr ⟨by dsimp only [mBox] at *; omega,
              by rw [hQdeg, hαβ]; omega,
              by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16,
              by rw [hαβ]; exact hqmb16⟩
        have hmain := dilated_subbox_avg_le_pow (K := K) (t_max := 4 * L) (M_cnt := 4 * L) (A := 4)
          (E_A := E₂) (m := m) (K_gap := K_gap) sys hsmallR (by omega) (by omega) ht_le
          (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
          hsumB hωm hqj2 hRterm hbr
        have hsum_eq : (∑ x ∈ subBoxK α β 0, (g_fn (G₁_base.1 + Polynomial.X * frobNormMapK x) : ℝ)) =
            ∑ x ∈ subBoxK α β 0, ((∏ j : Fin (2 * L), muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) : ℤ) : ℝ) :=
          Finset.sum_congr rfl (fun x hx => by exact_mod_cast hterm_eq x hx)
        change |∑ x ∈ subBoxK α β 0, (g_fn (G₁_base.1 + Polynomial.X * frobNormMapK x) : ℝ)| / (qK K : ℝ) ^ mBox ≤ _
        rw [hsum_eq, ← hαβ]; exact hmain)
  unfold dilGramInnerOddK
  rw [Int.cast_sum]
  exact havg

/-! ## §4. Dilated Gram `L²` Bounds (Even & Odd) -/

private noncomputable def dilOddLeadingUnitK (m : ℕ) (G₀ : Polynomial.degreeLT K (m + 1)) : Kˣ :=
  if h0 : G₀.1 = 0 then 1 else Units.mk0 G₀.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr h0)


/-- **Dilated Odd Gram `L²` Bound** given a cross-GCD bad-pair density `B_cross / m^4`. -/
theorem dil_gram_l2_odd_le_pow {L E₂ m κ₀ k H_a j₂ K_gap D_cr hstar D₀ : ℕ}
    {c a : Fin L → K[X]} (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    (hm_box48 : 48 + 2 * κ₀ ≤ m) (hmH : H_a + 2 * κ₀ < m) (hkm : k ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L ^ 2 * D_cr + 2 * L * (2 * k + hstar) + 2 * L * (k + D₀) ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (k + 2 * κ₀ + j₂) ≤ m + k)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {B_cross : ℝ}
    (hcross_dens :
      letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
      (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
          (fun p => (∀ i : Fin L, copPartPolyK (c i) (split0K (a i)) p.1.1 ≠ 0 ∧ copPartPolyK (c i) (split0K (a i)) p.2.1 ≠ 0) ∧
            HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
        B_cross / (m : ℝ) ^ 4) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let S₁ : Finset (MonicDegK K m) := Finset.univ
    let S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    let E₀ := S₀.filter (fun G₀ => isBadDilColOddK c a m κ₀ j₂ K_gap hstar D₀ k G₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun G₁ G₀ => ∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)
    (∑ G₁ ∈ S₁, (∑ G₀ ∈ S₀ \ E₀, (M G₁ G₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      ((qK K - 1 : ℕ) : ℝ) ^ 2 * (B_cross + vdcPowConst (4 * L) (2 * L) (4 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hcs := leading_coeff_units_l2_cs_le (K := K) S₁ S₀ (S₀ \ E₀) (dilOddLeadingUnitK m) M
  have hsp0 : ∀ i, (split0K (a i)).natDegree ≤ H_a := fun i => by
    by_cases hz : split0K (a i) = 0; · simp [hz]
    · have hle : 2 * (split0K (a i)).natDegree ≤ (a i).natDegree := by
        have hc0 : (a i).coeff (2 * (split0K (a i)).natDegree) ≠ 0 := by
          have := coeff_split0K (a i) (split0K (a i)).natDegree; intro h; rw [h, map_zero] at this
          exact Polynomial.leadingCoeff_ne_zero.mpr hz this
        exact Polynomial.le_natDegree_of_ne_zero hc0
      have := ha i; omega
  have hgood_cop_ne : ∀ G₀ : Polynomial.degreeLT K (m + 1),
      ¬ isBadDilColOddK c a m κ₀ j₂ K_gap hstar D₀ k G₀.1 →
      ∀ i : Fin L, copPartPolyK (c i) (split0K (a i)) G₀.1 ≠ 0 := fun G₀ hg i hcop0 => by
    unfold isBadDilColOddK at hg; push Not at hg
    have hGne := hg.1; have hGdeg := hg.2.1
    have hfac := dil_eq_gcd_mul_copPart (hc i).1 (split0K (a i)) G₀.1
    rw [hcop0, mul_zero] at hfac
    have hCGd : (c i * G₀.1).natDegree = (c i).natDegree + G₀.1.natDegree :=
      Polynomial.natDegree_mul (hc i).1.ne_zero hGne
    have hlt : (split0K (a i)).natDegree < (c i * G₀.1).natDegree := by have := hsp0 i; omega
    have hnd := (add_leadingCoeff_and_natDegree_eq hlt).2
    rw [hfac, Polynomial.natDegree_zero] at hnd; omega
  have hslice : ∀ c₀ : Kˣ,
      (∑ G₁ ∈ S₁, (∑ G₀ ∈ (S₀ \ E₀).filter (fun y => dilOddLeadingUnitK m y = c₀), (M G₁ G₀ : ℝ)) ^ 2) /
        ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (B_cross + vdcPowConst (4 * L) (2 * L) (4 * L)) / (m : ℝ) ^ 4 := fun c₀ => by
    set Gc := (S₀ \ E₀).filter (fun y => dilOddLeadingUnitK m y = c₀)
    have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
    have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
    rw [gram_l2_expand_eq S₁ Gc M, hS₁card, hS₀card]
    have hinner_eq : ∀ G₀ G₀' : Polynomial.degreeLT K (m + 1),
        (∑ G₁ ∈ S₁, (M G₁ G₀ : ℝ) * (M G₁ G₀' : ℝ)) = (dilGramInnerOddK c a m G₀.1 G₀'.1 : ℝ) := fun G₀ G₀' => by
      unfold dilGramInnerOddK M; rw [Int.cast_sum]; refine Finset.sum_congr rfl (fun G₁ _ => by rw [Int.cast_mul])
    simp_rw [hinner_eq]; rw [← Finset.sum_product']
    set Pbad := (Gc ×ˢ Gc).filter (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)
    set Pgood := (Gc ×ˢ Gc).filter (fun p => ¬ HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)
    rw [(Finset.sum_filter_add_sum_filter_not (Gc ×ˢ Gc)
      (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)
      (fun p => (dilGramInnerOddK c a m p.1.1 p.2.1 : ℝ))).symm, add_div]
    have hbad_le : (∑ p ∈ Pbad, (dilGramInnerOddK c a m p.1.1 p.2.1 : ℝ)) /
        ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ B_cross / (m : ℝ) ^ 4 := by
      have hsum_le : (∑ p ∈ Pbad, (dilGramInnerOddK c a m p.1.1 p.2.1 : ℝ)) ≤ (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
        calc _ ≤ ∑ p ∈ Pbad, |(dilGramInnerOddK c a m p.1.1 p.2.1 : ℝ)| := Finset.sum_le_sum (fun p _ => le_abs_self _)
          _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
              have := abs_dilGramInnerOddK_div_le_one c a m p.1.1 p.2.1; rwa [div_le_one (by positivity)] at this)
          _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      have hPsub : Pbad ⊆ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
          (fun p => (∀ i : Fin L, copPartPolyK (c i) (split0K (a i)) p.1.1 ≠ 0 ∧ copPartPolyK (c i) (split0K (a i)) p.2.1 ≠ 0) ∧
            HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1) := fun p hp => by
        obtain ⟨hpm, hcr⟩ := Finset.mem_filter.mp hp
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpm
        have hg1 : ¬ isBadDilColOddK c a m κ₀ j₂ K_gap hstar D₀ k p.1.1 := fun hb =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hg2 : ¬ isBadDilColOddK c a m κ₀ j₂ K_gap hstar D₀ k p.2.1 := fun hb =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ⟨hgood_cop_ne p.1 hg1 i, hgood_cop_ne p.2 hg2 i⟩, hcr⟩
      calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
            div_le_div_of_nonneg_right hsum_le (by positivity)
        _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 := by field_simp [hqpos.ne']
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
        _ ≤ B_cross / (m : ℝ) ^ 4 := hcross_dens
    have hgood_le : (∑ p ∈ Pgood, (dilGramInnerOddK c a m p.1.1 p.2.1 : ℝ)) /
        ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
      have hterm : ∀ p ∈ Pgood, (dilGramInnerOddK c a m p.1.1 p.2.1 : ℝ) ≤
          (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
        obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
        obtain ⟨hp1G, hlc1⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hp2G, hlc2⟩ := Finset.mem_filter.mp hp2
        have hg1 : ¬ isBadDilColOddK c a m κ₀ j₂ K_gap hstar D₀ k p.1.1 := fun hb =>
          (Finset.mem_sdiff.mp hp1G).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hg2 : ¬ isBadDilColOddK c a m κ₀ j₂ K_gap hstar D₀ k p.2.1 := fun hb =>
          (Finset.mem_sdiff.mp hp2G).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hne1 : p.1.1 ≠ 0 := by unfold isBadDilColOddK at hg1; push Not at hg1; exact hg1.1
        have hne2 : p.2.1 ≠ 0 := by unfold isBadDilColOddK at hg2; push Not at hg2; exact hg2.1
        have hlc1' : p.1.1.leadingCoeff = (c₀ : K) := by
          have := congrArg Units.val hlc1
          simp only [dilOddLeadingUnitK, dite_eq_right hne1, Units.val_mk0] at this; exact this
        have hlc2' : p.2.1.leadingCoeff = (c₀ : K) := by
          have := congrArg Units.val hlc2
          simp only [dilOddLeadingUnitK, dite_eq_right hne2, Units.val_mk0] at this; exact this
        have havg := dil_good_pair_gram_odd_le_pow hL hκ1 hc ha hndeg hm_box48 hmH hkm hK1 hjK hKm hE
          hR_sum hpack_fit hqj2 hqK hW16 hqmb16 c₀ hlc1' hlc2' hg1 hg2 hncr
        rw [div_le_iff₀ (by positivity)] at havg; exact (le_abs_self _).trans havg
      have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ (m + 1)) ^ 2 := by
        have h1 : Pgood.card ≤ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).card :=
          Finset.card_le_univ Pgood
        rw [Finset.card_univ, Fintype.card_prod, card_degreeLTK, ← sq] at h1; exact_mod_cast h1
      have hCnn : 0 ≤ vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
        unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
      calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
              ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
        _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2) * (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
        _ ≤ 1 * (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
        _ = vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := one_mul _
    calc _ ≤ B_cross / (m : ℝ) ^ 4 + vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := add_le_add hbad_le hgood_le
      _ = (B_cross + vdcPowConst (4 * L) (2 * L) (4 * L)) / (m : ℝ) ^ 4 := by ring
  calc _ ≤ ((qK K - 1 : ℕ) : ℝ) * ∑ c₀ : Kˣ,
          (∑ G₁ ∈ S₁, (∑ G₀ ∈ (S₀ \ E₀).filter (fun y => dilOddLeadingUnitK m y = c₀), (M G₁ G₀ : ℝ)) ^ 2) /
            ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) := hcs
    _ ≤ ((qK K - 1 : ℕ) : ℝ) * ∑ _c₀ : Kˣ, (B_cross + vdcPowConst (4 * L) (2 * L) (4 * L)) / (m : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c₀ _ => hslice c₀)) (Nat.cast_nonneg _)
    _ = ((qK K - 1 : ℕ) : ℝ) ^ 2 * (B_cross + vdcPowConst (4 * L) (2 * L) (4 * L)) / (m : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul]
        change ((qK K - 1 : ℕ) : ℝ) * (((qK K - 1 : ℕ) : ℝ) * _) = _; ring

end DilatedStep2

end Char2Chowla.Part31c2
