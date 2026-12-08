/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c2EAPRegimeAssembly

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c2F: AP Regime 4, Unified Slice L¹, and Odd/Even Coset Bijections

Splits the Regime 4 L¹ bound, unified slice assembly (`ap_unified_slice_L1`), and odd/even
Frobenius-norm coset bijections (`ap_odd_fibre_avg_le_vdc`, `ap_even_fibre_avg_le_vdc`) so
every module is `≤ 950` lines and every declaration is `≤ 145` lines.
-/

namespace Char2Chowla.Part25c2F

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24a1
open Char2Chowla.Part24b1A
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25a2
open Char2Chowla.Part25c1
open Char2Chowla.Part25c2ASub
open Char2Chowla.Part25c2A
open Char2Chowla.Part25c2B
open Char2Chowla.Part25c2C
open Char2Chowla.Part25c2D1
open Char2Chowla.Part25c2D2
open Char2Chowla.Part25c2E
open scoped Classical

/-! ## §1. AP Regime 4 Pointwise & L¹ Bounds -/

private theorem irredSupp_quot_of_deg_gt_S' {S c G P : (ZMod 2)[X]} (hSm : S.Monic)
    (hM0 : c + S * G ≠ 0) (hP : P ∈ irredSupp (c + S * G)) (hgt : S.natDegree < P.natDegree) :
    P ∈ irredSupp ((c + S * G) /ₘ EuclideanDomain.gcd (c + S * G) S) := by
  set g := EuclideanDomain.gcd (c + S * G) S
  have hg0 : g ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hgm : g.Monic := monic_of_ne_zero hg0
  have hfac : c + S * G = g * ((c + S * G) /ₘ g) := by
    have hd := Polynomial.modByMonic_add_div (c + S * G) g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hgm).mpr (EuclideanDomain.gcd_dvd_left _ _), zero_add] at hd; exact hd.symm
  have hq0 : (c + S * G) /ₘ g ≠ 0 := fun h0 => hM0 (by rw [hfac, h0, mul_zero])
  have hPr := prime_of_mem_irredSupp hP
  have hPdvd : P ∣ g * ((c + S * G) /ₘ g) := hfac ▸ (dvd_iff_mult_pos hPr hM0).mpr (mult_pos_of_mem_irredSupp hP)
  rcases hPr.dvd_or_dvd hPdvd with hPg | hPq
  · exfalso; have h1 := Polynomial.natDegree_le_of_dvd (dvd_trans hPg (EuclideanDomain.gcd_dvd_right _ _)) hSm.ne_zero; omega
  · exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hq0).mp hPq))

private theorem ap_regime4_pt {L m dG m_box j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {S Qfn a₁ v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hSm : S.Monic) (hQfn : Qfn.Monic) (hS_le_Q : S.natDegree ≤ Qfn.natDegree) (hv₀ : v₀ ∈ fibreShifts h)
    (hlt : ∀ v ∈ fibreShifts h, (a₁ + v).natDegree < S.natDegree + dG)
    (hm100 : 100 * L + 100 ≤ m) (hQfn_le : 100 * L * Qfn.natDegree ≤ m)
    (hd_le : S.natDegree + dG ≤ m) (hmb : 8 * m / 10 ≤ m_box) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hmAP_le : m_box - Qfn.natDegree ≤ dG + 1)
    (hd_ge : 8 * m / 10 ≤ S.natDegree + dG)
    (hj0_ge : 32 * (7 * L + 5) ≤ j₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (G : MonicDeg dG)
    (hn0 : ∀ v ∈ fibreShifts h, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
      (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀)
    (hn4bi : ¬ (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₀), ∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₀),
      P₁ ≠ P₂ ∧ (m_box - Qfn.natDegree) / 3 ≤ P₁.natDegree ∧ (m_box - Qfn.natDegree) / 3 ≤ P₂.natDegree ∧
      P₁.natDegree < (m_box - Qfn.natDegree + 1) / 2 ∧ P₂.natDegree < (m_box - Qfn.natDegree + 1) / 2 ∧
      m_box - Qfn.natDegree ≤ P₁.natDegree + P₂.natDegree))
    (hall_lt : ∀ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, P.natDegree < (m_box - Qfn.natDegree + 1) / 2)
    (avg : MonicDeg dG → ℝ)
    (hvdc : ∀ Sp : APAdmissibleSplit h Qfn (a₁ + S * G.1) m_box j₀, avg G ≤ apSplitVdCRhs Sp) :
    let mAP := m_box - Qfn.natDegree
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
    avg G ≤ (Ctail + 4) / (m : ℝ) +
      ∑ r ∈ Finset.Icc 1 (mAP / 2), ∑ p₁ ∈ Finset.Icc (mAP / 3) (mAP - r - mAP / 3),
        if ∃ P₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ P₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = mAP - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0 := by
  intro mAP Ctail C4bfac
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  have hLS : 100 * (L * S.natDegree) ≤ m := by
    have : L * S.natDegree ≤ L * Qfn.natDegree := Nat.mul_le_mul_left L hS_le_Q; nlinarith only [this, hQfn_le]
  have h2m14 : (2 : ℝ) ^ (-((mAP / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)) :=
    (zpow_le_zpow_right₀ (by norm_num) (by dsimp only [mAP]; omega)).trans h2gap
  have hM_mon : ∀ v ∈ fibreShifts h, (a₁ + S * G.1 + v).Monic ∧ (a₁ + S * G.1 + v).natDegree = S.natDegree + dG := fun v hv => by
    rw [show a₁ + S * G.1 + v = a₁ + v + S * G.1 by ring]; exact ap_monic_deg_of_lt hSm (hlt v hv) G
  set R := apSmallBadMod h S (a₁ + S * G.1) j₀
  have hRp := apSmallBadMod_props h hSm (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
  set S1 := (irredSupp (sqfreePart (a₁ + S * G.1 + v₀))).filter (fun P => j₀ < P.natDegree ∧ ¬ P ∣ badShiftPoly h ∧ ¬ P ∣ Qfn ∧ ¬ P ∣ R)
  have hS1_sub : S1 ⊆ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀ := fun P hP => by
    have hm := Finset.mem_filter.mp hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨v₀, hv₀, Finset.mem_filter.mpr ⟨hm.1, hm.2.1, hm.2.2.1⟩⟩, hm.2.2.2.1, hm.2.2.2.2⟩
  have hR_le : R.natDegree ≤ m / 8 := by
    have h1 : R.natDegree ≤ (badShiftPoly h).natDegree + 2 * S.natDegree + L * hstar + L * (D₀ + S.natDegree) := hRp.2
    rw [mul_add L D₀ S.natDegree] at h1; omega
  have hS1_sum : (mAP + 1) / 2 ≤ ∑ P ∈ S1, P.natDegree := by
    set M0 := a₁ + S * G.1 + v₀; set Ssf := irredSupp (sqfreePart M0)
    have hsf_deg : (sqfreePart M0).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      have hpeq : sqfreePart M0 = ∏ P ∈ Ssf, P := by
        conv_lhs => rw [eq_prod_irredSupp (sqfreePart_ne_zero M0)]
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have h1 := mult_pos_of_mem_irredSupp hP
        have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors (sqfreePart_ne_zero M0)).mp (sqfreePart_squarefree M0)
        have hle : mult (sqfreePart M0) P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd P
        rw [show mult (sqfreePart M0) P = 1 by omega, pow_one]
      conv_lhs => rw [hpeq]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun P hP => monic_of_ne_zero (prime_of_mem_irredSupp hP).ne_zero)
    have hfac : S.natDegree + dG = (sqfreePart M0).natDegree + (sqfullPart M0).natDegree := by
      rw [← (hM_mon v₀ hv₀).2]; conv_lhs => rw [eq_sqfreePart_mul_sqfullPart (hM_mon v₀ hv₀).1.ne_zero]
      exact Polynomial.natDegree_mul (sqfreePart_ne_zero _) (sqfullPart_ne_zero _)
    have hsqf_dvd : sqfullPart M0 ∣ R := by
      have h1 : sqfullPart M0 ∣ S ^ 2 * sqfullPart (M0 /ₘ EuclideanDomain.gcd M0 S) :=
        sqfullPart_dvd_S2_mul_quot (hM_mon v₀ hv₀).1.ne_zero hSm
      have hprod : sqfullPart (M0 /ₘ EuclideanDomain.gcd M0 S) ∣
          ∏ v ∈ fibreShifts h, sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S) :=
        Finset.dvd_prod_of_mem (fun v => sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)) hv₀
      have h2 : S ^ 2 * sqfullPart (M0 /ₘ EuclideanDomain.gcd M0 S) ∣
          badShiftPoly h * S ^ 2 * (∏ v ∈ fibreShifts h, sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)) := by
        rw [mul_assoc]; exact dvd_mul_of_dvd_right (mul_dvd_mul_left (S ^ 2) hprod) _
      exact (h1.trans h2).trans (dvd_mul_right _ _)
    have hsqf_le : (sqfullPart M0).natDegree ≤ R.natDegree :=
      Polynomial.natDegree_le_of_dvd hsqf_dvd hRp.1.ne_zero
    have hrest_le : (∑ P ∈ Ssf \ S1, P.natDegree) ≤ R.natDegree + Qfn.natDegree := by
      have hsub : Ssf \ S1 ⊆ Ssf.filter (fun P => P ∣ R) ∪ Ssf.filter (fun P => P ∣ Qfn) := fun P hP => by
        have hm := Finset.mem_sdiff.mp hP
        by_cases hPR : P ∣ R
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, hPR⟩)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, ?_⟩)
          by_contra hPQ
          have hj : j₀ < P.natDegree := by
            by_contra hle; push Not at hle
            exact hPR (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨v₀, hv₀, Finset.mem_filter.mpr ⟨hm.1, hle⟩⟩)) _)
          have hnb : ¬ P ∣ badShiftPoly h := fun hb => hPR (dvd_trans hb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
          exact hm.2 (Finset.mem_filter.mpr ⟨hm.1, hj, hnb, hPQ, hPR⟩)
      have hsum_dvd : ∀ M : (ZMod 2)[X], M ≠ 0 → (∑ P ∈ Ssf.filter (fun P => P ∣ M), P.natDegree) ≤ M.natDegree := fun M hM0 => by
        have hpr : ∀ P ∈ Ssf.filter (fun P => P ∣ M), Prime P := fun _ hP => prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
        have hd : (∏ P ∈ Ssf.filter (fun P => P ∣ M), P) ∣ M := (prod_primes_dvd_iff _ hpr _).mpr (fun _ hP => (Finset.mem_filter.mp hP).2)
        have hle := Polynomial.natDegree_le_of_dvd hd hM0
        rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_ne_zero (hpr _ hP).ne_zero)] at hle
      have h1 := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub
      have h2 := Finset.sum_union_inter (s₁ := Ssf.filter (fun P => P ∣ R)) (s₂ := Ssf.filter (fun P => P ∣ Qfn)) (f := Polynomial.natDegree)
      have h3 := hsum_dvd R hRp.1.ne_zero; have h4 := hsum_dvd Qfn hQfn.ne_zero; omega
    have hpart := Finset.sum_sdiff (show S1 ⊆ Ssf from Finset.filter_subset _ Ssf) (f := Polynomial.natDegree)
    dsimp only [mAP] at *; omega
  by_cases h4a : (S1.filter (fun P => mAP / 3 < P.natDegree)).card ≤ 1
  · have hbd := ap_regime4_case4a_pt hL hSm hQfn hS_le_Q hv₀ hlt hm100 hQfn_le hd_le hmb hmb_gap hj0_ge hj0_cap hR_sum h2j0 h2gap
      G hn0 hall_lt hS1_sum h4a avg hvdc
    have hnn : 0 ≤ ∑ r ∈ Finset.Icc 1 (mAP / 2), ∑ p₁ ∈ Finset.Icc (mAP / 3) (mAP - r - mAP / 3),
        if ∃ P₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ P₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = mAP - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    linarith only [hbd, hnn]
  · push Not at h4a
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp h4a
    have hP1m := Finset.mem_filter.mp hP₁; have hP2m := Finset.mem_filter.mp hP₂
    have hP1ir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP1m.1).1).1
    have hP2ir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP2m.1).1).1
    have hP1lt := hall_lt P₁ (hS1_sub hP1m.1); have hP2lt := hall_lt P₂ (hS1_sub hP2m.1)
    have hsum_lt : P₁.natDegree + P₂.natDegree < mAP := by
      by_contra hge; push Not at hge
      exact hn4bi ⟨P₁, hP1ir, P₂, hP2ir, hne, by dsimp only [mAP] at *; omega, by dsimp only [mAP] at *; omega, hP1lt, hP2lt, hge⟩
    have hRcap : 2 * ((badShiftPoly h).natDegree + 2 * S.natDegree + L * hstar + L * (D₀ + S.natDegree)) + Qfn.natDegree + 2 ≤ m_box := by
      rw [mul_add L D₀ S.natDegree]; omega
    let Sp := ap_buildSplitOfTarget h hSm hQfn (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
      hRcap (by omega) (T := {P₁, P₂})
      (fun P hP => (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ hS1_sub hP1m.1) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hS1_sub hP2m.1))
      (by rw [Finset.sum_pair hne]; dsimp only [mAP] at *; omega) (by rw [Finset.sum_pair hne]; exact hsum_lt)
      (by rw [Finset.sum_pair hne]; dsimp only [mAP] at *; omega)
      (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; dsimp only [mAP] at *; omega)
    have hpack := ap_greedyBinPack_bounds (S := S) (d := S.natDegree + dG) hL hm100 hQfn_le hd_le hmb_gap hj0_cap hM_mon {P₁, P₂}
    have hP1p := prime_of_mem_irredSupp hP1ir; have hP2p := prime_of_mem_irredSupp hP2ir
    have hQdeg : Sp.Qstar.natDegree = P₁.natDegree + P₂.natDegree := by
      change (∏ P ∈ ({P₁, P₂} : Finset _), P).natDegree = _
      rw [Finset.prod_pair hne, Polynomial.natDegree_mul hP1p.ne_zero hP2p.ne_zero]
    have hQ2 : (irredSupp Sp.Qstar).card = 2 := by
      change (irredSupp (∏ P ∈ ({P₁, P₂} : Finset _), P)).card = 2
      have hTm : (∏ Q ∈ ({P₁, P₂} : Finset _), Q).Monic := by rw [Finset.prod_pair hne]; exact (monic_of_ne_zero hP1p.ne_zero).mul (monic_of_ne_zero hP2p.ne_zero)
      have hir : irredSupp (∏ P ∈ ({P₁, P₂} : Finset _), P) = {P₁, P₂} := by
        ext Q; constructor
        · intro hQ; have hPr := prime_of_mem_irredSupp hQ
          obtain ⟨P, hP, hQP⟩ := prime_dvd_finset_prod hPr ((dvd_iff_mult_pos hPr hTm.ne_zero).mpr (mult_pos_of_mem_irredSupp hQ))
          have hPp : Prime P := (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ hP1p) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hP2p)
          rwa [prime_dvd_prime_eq hPr hPp hQP]
        · intro hQ; have hQp : Prime Q := (Finset.mem_insert.mp hQ).elim (fun h1 => h1 ▸ hP1p) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hP2p)
          exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hQp hTm.ne_zero).mp (Finset.dvd_prod_of_mem _ hQ)))
      rw [hir, Finset.card_pair hne]
    have hv := (hvdc Sp).trans (apSplitVdCRhs_le_of_params hL (by omega) Sp hpack.1 hpack.2 (by omega)
      (by change mAP / 14 ≤ mAP - 2 * R.natDegree; dsimp only [mAP]; omega) h2j0 h2m14)
    rw [hQ2, hQdeg] at hv
    set r := mAP - (P₁.natDegree + P₂.natDegree)
    have hterm1 := Finset.single_le_sum (s := Finset.Icc (mAP / 3) (mAP - r - mAP / 3)) (a := P₁.natDegree) (f := fun p₁ =>
        if ∃ Q₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ Q₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
            Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = mAP - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [ite_eq_left ⟨P₁, by rwa [show a₁ + S * G.1 + v₀ = a₁ + v₀ + S * G.1 by ring] at hP1ir,
      P₂, by rwa [show a₁ + S * G.1 + v₀ = a₁ + v₀ + S * G.1 by ring] at hP2ir, hne, rfl, by omega⟩] at hterm1
    have hterm2 := hterm1.trans (Finset.single_le_sum (s := Finset.Icc 1 (mAP / 2)) (a := r) (f := fun r' =>
        ∑ p₁ ∈ Finset.Icc (mAP / 3) (mAP - r' - mAP / 3),
          if ∃ Q₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ Q₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
              Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = mAP - r' - p₁
          then C4bfac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [add_div]; linarith only [hv, hterm2, show (0 : ℝ) ≤ 4 / (m : ℝ) by positivity]

theorem ap_regime4_L1 {L m dG m_box j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {S Qfn a₁ v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hSm : S.Monic) (hQfn : Qfn.Monic) (hS_le_Q : S.natDegree ≤ Qfn.natDegree) (hv₀ : v₀ ∈ fibreShifts h)
    (hlt : ∀ v ∈ fibreShifts h, (a₁ + v).natDegree < S.natDegree + dG)
    (hm100 : 100 * L + 100 ≤ m) (hQfn_le : 100 * L * Qfn.natDegree ≤ m)
    (hd_le : S.natDegree + dG ≤ m) (hmb : 8 * m / 10 ≤ m_box) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hmAP_le : m_box - Qfn.natDegree ≤ dG + 1) (hd_ge : 8 * m / 10 ≤ S.natDegree + dG)
    (hj0_ge : 32 * (7 * L + 5) ≤ j₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (avg : MonicDeg dG → ℝ)
    (hvdc : ∀ G : MonicDeg dG, ∀ Sp : APAdmissibleSplit h Qfn (a₁ + S * G.1) m_box j₀, avg G ≤ apSplitVdCRhs Sp) :
    let V := fibreShifts h
    let mAP := m_box - Qfn.natDegree
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
    let R4 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      (∀ v ∈ V, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
                (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀) ∧
      ¬ (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₀), ∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₀),
          P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
          P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ mAP ≤ P₁.natDegree + P₂.natDegree) ∧
      ∀ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, P.natDegree < (mAP + 1) / 2)
    (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R4, avg G ≤ (Ctail + 4) / (m : ℝ) + 25 * C4bfac * Ggeom / (m : ℝ) := by
  intro V mAP Ctail C4bfac Ggeom R4
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  calc (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R4, avg G
      ≤ (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R4, ((Ctail + 4) / (m : ℝ) +
          ∑ r ∈ Finset.Icc 1 (mAP / 2), ∑ p₁ ∈ Finset.Icc (mAP / 3) (mAP - r - mAP / 3),
            if ∃ P₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ P₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
                P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = mAP - r - p₁
            then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun G hG => by
          have hm : (∀ v ∈ V, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
                      (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀) ∧
              ¬ (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₀), ∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₀),
                  P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
                  P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ mAP ≤ P₁.natDegree + P₂.natDegree) ∧
              ∀ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, P.natDegree < (mAP + 1) / 2 := by
            simpa only [R4, Finset.mem_filter, Finset.mem_univ, true_and] using hG
          exact ap_regime4_pt hL hSm hQfn hS_le_Q hv₀ hlt hm100 hQfn_le hd_le hmb hmb_gap hmAP_le hd_ge hj0_ge hj0_cap hR_sum h2j0 h2gap
            G hm.1 hm.2.1 hm.2.2 avg (hvdc G))) (by positivity)
    _ ≤ (Ctail + 4) / (m : ℝ) + ∑ r ∈ Finset.Icc 1 (mAP / 2), ∑ p₁ ∈ Finset.Icc (mAP / 3) (mAP - r - mAP / 3),
          ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
            ∃ P₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ P₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
              P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = mAP - r - p₁)).card : ℝ) / (2 : ℝ) ^ dG) *
          (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hcard_R4 : R4.card ≤ 2 ^ dG := (Finset.card_le_univ R4).trans_eq (card_monic_deg_zmod2 dG)
          have hle1 : (1 / (2 : ℝ) ^ dG) * (R4.card : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact_mod_cast hcard_R4
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R4, _ ≤ (1 / (2 : ℝ) ^ dG) * ∑ G : MonicDeg dG, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R4)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun p₁ _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_eq_div]
                congr 2; exact congrArg (fun s : Finset (MonicDeg dG) => (s.card : ℝ)) (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    _ ≤ (Ctail + 4) / (m : ℝ) + 25 * C4bfac * Ggeom / (m : ℝ) := by
        refine add_le_add le_rfl ?_
        obtain ⟨hS'm, hcop, _, hc'lt, hqeq⟩ := ap_quot_shift_props hSm (by omega : 1 ≤ dG) (hlt v₀ hv₀)
        have hinner : ∀ r ∈ Finset.Icc 1 (mAP / 2),
            (∑ p₁ ∈ Finset.Icc (mAP / 3) (mAP - r - mAP / 3),
              ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
                ∃ P₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ P₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
                  P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = mAP - r - p₁)).card : ℝ) / (2 : ℝ) ^ dG) *
              (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))) ≤
            (25 / (m : ℝ)) * (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ))) := fun r hr => by
          have hrm := Finset.mem_Icc.mp hr; rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hden2 : (m : ℝ) ^ 2 / 25 ≤ ((mAP / 3 : ℕ) : ℝ) ^ 2 := by
            have : (m : ℝ) / 5 ≤ ((mAP / 3 : ℕ) : ℝ) := by
              rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]; exact_mod_cast (by dsimp only [mAP]; omega : m ≤ (mAP / 3) * 5)
            nlinarith only [this, hm_pos]
          calc _ ≤ ∑ _p₁ ∈ Finset.Icc (mAP / 3) (mAP - r - mAP / 3), 25 / (m : ℝ) ^ 2 := Finset.sum_le_sum (fun p₁ hp₁ => by
                have hm1 := Finset.mem_Icc.mp hp₁
                have h2p : ((((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
                      ∃ P₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ P₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
                        P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = mAP - r - p₁)).card : ℝ) / (2 : ℝ) ^ dG) ≤
                    1 / ((p₁ : ℝ) * ((mAP - r - p₁ : ℕ) : ℝ)) := by
                  refine (div_le_div_of_nonneg_right ?_ (by positivity)).trans
                    (ap_two_primes_deg_density_le hS'm hcop hc'lt (by dsimp only [mAP] at *; omega) (by dsimp only [mAP] at *; omega) (by dsimp only [mAP] at *; omega))
                  refine Nat.cast_le.mpr (Finset.card_le_card (fun G hG => ?_))
                  obtain ⟨P₁, h1, P₂, h2, hne, hd1, hd2⟩ : ∃ P₁ ∈ irredSupp (a₁ + v₀ + S * G.1), ∃ P₂ ∈ irredSupp (a₁ + v₀ + S * G.1),
                      P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = mAP - r - p₁ := by
                    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hG
                  have hM0 := (ap_monic_deg_of_lt hSm (hlt v₀ hv₀) G).1.ne_zero
                  have h1q : P₁ ∈ irredSupp ((a₁ + v₀) /ₘ EuclideanDomain.gcd (a₁ + v₀) S + (S /ₘ EuclideanDomain.gcd (a₁ + v₀) S) * G.1) := by
                    rw [← hqeq G.1]; exact irredSupp_quot_of_deg_gt_S' hSm hM0 h1 (by dsimp only [mAP] at *; omega)
                  have h2q : P₂ ∈ irredSupp ((a₁ + v₀) /ₘ EuclideanDomain.gcd (a₁ + v₀) S + (S /ₘ EuclideanDomain.gcd (a₁ + v₀) S) * G.1) := by
                    rw [← hqeq G.1]; exact irredSupp_quot_of_deg_gt_S' hSm hM0 h2 (by dsimp only [mAP] at *; omega)
                  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P₁, h1q, P₂, h2q, hne, hd1, hd2⟩
                refine h2p.trans ?_
                have hprod_ge : ((mAP / 3 : ℕ) : ℝ) ^ 2 ≤ (p₁ : ℝ) * ((mAP - r - p₁ : ℕ) : ℝ) := by
                  have h1' : ((mAP / 3 : ℕ) : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hm1.1
                  have h2' : ((mAP / 3 : ℕ) : ℝ) ≤ ((mAP - r - p₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : mAP / 3 ≤ mAP - r - p₁)
                  nlinarith only [h1', h2', Nat.cast_nonneg (α := ℝ) (mAP / 3)]
                rw [div_le_div_iff₀ (by exact_mod_cast mul_pos (by dsimp only [mAP] at *; omega : 0 < p₁) (by dsimp only [mAP] at *; omega : 0 < mAP - r - p₁)) (pow_pos hm_pos 2)]
                linarith only [hden2, hprod_ge])
            _ = (((Finset.Icc (mAP / 3) (mAP - r - mAP / 3)).card : ℕ) : ℝ) * (25 / (m : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) * (25 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right
                (by rw [Nat.card_Icc]; exact_mod_cast (by dsimp only [mAP]; omega : mAP - r - mAP / 3 + 1 - mAP / 3 ≤ m)) (by positivity)
            _ = 25 / (m : ℝ) := by field_simp
        calc _ ≤ ∑ r ∈ Finset.Icc 1 (mAP / 2), (25 / (m : ℝ)) * (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ))) :=
              Finset.sum_le_sum hinner
          _ = (25 / (m : ℝ)) * C4bfac * ∑ r ∈ Finset.Icc 1 (mAP / 2), (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) := by
              simp_rw [← mul_assoc, ← Finset.mul_sum]
          _ ≤ (25 / (m : ℝ)) * C4bfac * Ggeom :=
              mul_le_mul_of_nonneg_left (geom_sum_rpow_half_le (6 * L + 5) (mAP / 2)) (by positivity)
          _ = _ := by ring

private theorem ap_sum_le_six_regimes {dG : ℕ} (U0 U1 U2 U4bi R3 R4 : Finset (MonicDeg dG))
    (avg : MonicDeg dG → ℝ) (havg1 : ∀ G, 0 ≤ avg G ∧ avg G ≤ 1)
    (hcov : ∀ G : MonicDeg dG, G ∈ U0 ∨ G ∈ U1 ∨ G ∈ U2 ∨ G ∈ U4bi ∨ G ∈ R3 ∨ G ∈ R4) :
    (1 / (2 : ℝ) ^ dG) * ∑ G : MonicDeg dG, avg G ≤
      (U0.card : ℝ) / (2 : ℝ) ^ dG + (U1.card : ℝ) / (2 : ℝ) ^ dG + (U2.card : ℝ) / (2 : ℝ) ^ dG +
      (U4bi.card : ℝ) / (2 : ℝ) ^ dG + (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R3, avg G +
      (1 / (2 : ℝ) ^ dG) * ∑ G ∈ R4, avg G := by
  have hpt : ∀ G ∈ (Finset.univ : Finset (MonicDeg dG)), avg G ≤
      (if G ∈ U0 then 1 else 0) + (if G ∈ U1 then 1 else 0) + (if G ∈ U2 then 1 else 0) +
      (if G ∈ U4bi then 1 else 0) + (if G ∈ R3 then avg G else 0) + (if G ∈ R4 then avg G else 0) := fun G _ => by
    have ha := havg1 G
    have h0 : (0 : ℝ) ≤ if G ∈ U0 then 1 else 0 := by split_ifs <;> norm_num
    have h1 : (0 : ℝ) ≤ if G ∈ U1 then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if G ∈ U2 then 1 else 0 := by split_ifs <;> norm_num
    have h4 : (0 : ℝ) ≤ if G ∈ U4bi then 1 else 0 := by split_ifs <;> norm_num
    have h3 : (0 : ℝ) ≤ if G ∈ R3 then avg G else 0 := by split_ifs <;> linarith only [ha.1]
    have hr : (0 : ℝ) ≤ if G ∈ R4 then avg G else 0 := by split_ifs <;> linarith only [ha.1]
    rcases hcov G with h' | h' | h' | h' | h' | h' <;> (rw [ite_eq_left h']; linarith only [ha.1, ha.2, h0, h1, h2, h4, h3, hr])
  have h1u : ∀ U : Finset (MonicDeg dG), (1 / (2 : ℝ) ^ dG) * (∑ G : MonicDeg dG, if G ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) / (2 : ℝ) ^ dG := fun U => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, one_div_mul_eq_div]
  have h2u : ∀ U : Finset (MonicDeg dG), (1 / (2 : ℝ) ^ dG) * (∑ G : MonicDeg dG, if G ∈ U then avg G else 0) = (1 / (2 : ℝ) ^ dG) * ∑ G ∈ U, avg G := fun U => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc _ ≤ (1 / (2 : ℝ) ^ dG) * ∑ G : MonicDeg dG,
          ((if G ∈ U0 then 1 else 0) + (if G ∈ U1 then 1 else 0) + (if G ∈ U2 then 1 else 0) +
           (if G ∈ U4bi then 1 else 0) + (if G ∈ R3 then avg G else 0) + (if G ∈ R4 then avg G else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = _ := by simp only [Finset.sum_add_distrib, mul_add]; rw [h1u U0, h1u U1, h1u U2, h1u U4bi, h2u R3, h2u R4]

/-- **Unified AP Slice L¹ Bound**: `O_h(((deg Q_fn + 1) * K^2) / m)` uniformly over all `S, Q_fn, a₁`. -/
theorem ap_unified_slice_L1 {L m dG m_box j₀ hstar D₀ K : ℕ} {h : Fin L → (ZMod 2)[X]} {S Qfn a₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hSm : S.Monic) (hQfn : Qfn.Monic) (hS_le_Q : S.natDegree ≤ Qfn.natDegree)
    (hlt : ∀ v ∈ fibreShifts h, (a₁ + v).natDegree < S.natDegree + dG)
    (hm100 : 100 * L + 100 ≤ m) (hQfn_le : 100 * L * Qfn.natDegree ≤ m) (hK1 : 1 ≤ K) (hK_le : 20 * K ≤ m)
    (hd_le : S.natDegree + dG ≤ m) (hd_ge : 8 * m / 10 ≤ S.natDegree + dG)
    (hmb : 8 * m / 10 ≤ m_box) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hmAP_le : m_box - Qfn.natDegree ≤ dG + 1) (hdG_gap : dG + S.natDegree - (m_box - Qfn.natDegree) ≤ 2 * K + Qfn.natDegree)
    (hj0_ge : 32 * (7 * L + 5) ≤ j₀) (hjh_D0 : j₀ + hstar ≤ D₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2hs : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk : (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (hlog20 : ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ))
    (avg : MonicDeg dG → ℝ) (havg1 : ∀ G, 0 ≤ avg G ∧ avg G ≤ 1)
    (hvdc : ∀ G : MonicDeg dG, ∀ Sp : APAdmissibleSplit h Qfn (a₁ + S * G.1) m_box j₀, avg G ≤ apSplitVdCRhs Sp) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 5) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
    (1 / (2 : ℝ) ^ dG) * ∑ G : MonicDeg dG, avg G ≤
      ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
        2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom) *
      (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := by
  intro V Csqf Creg2 Ctail C3fac C4bfac Ggeom
  have hQfn_lin : 100 * Qfn.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hQfn_le
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  have hD0_le : D₀ ≤ m / 12 := by have : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left _ hL; omega
  have hv₀_ex : V.Nonempty := ⟨Char2Chowla.Part5.split1 (h ⟨0, by omega⟩), Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  set mAP := m_box - Qfn.natDegree
  set U0 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ v ∈ V, hstar < (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ∨
             D₀ < (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree)
  set U1 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ v ∈ V, ∃ P ∈ irredSupp (a₁ + S * G.1 + v), mAP ≤ P.natDegree)
  set U2 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
      (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₁), mAP - j₀ ≤ P₁.natDegree ∧ P₁.natDegree < mAP) ∧
      (∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₂), mAP - j₀ ≤ P₂.natDegree ∧ P₂.natDegree < mAP))
  set U4bi := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₀), ∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₀),
      P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
      P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ mAP ≤ P₁.natDegree + P₂.natDegree)
  set R3 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    (∀ v ∈ V, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
              (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀) ∧
    (∀ v ∈ V, ∀ P ∈ irredSupp (a₁ + S * G.1 + v), P.natDegree < mAP) ∧
    ¬ (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₁), mAP - j₀ ≤ P₁.natDegree ∧ P₁.natDegree < mAP) ∧
        (∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₂), mAP - j₀ ≤ P₂.natDegree ∧ P₂.natDegree < mAP)) ∧
    ∃ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, (mAP + 1) / 2 ≤ P.natDegree)
  set R4 := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    (∀ v ∈ V, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
              (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀) ∧
    ¬ (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₀), ∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₀),
        P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
        P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ mAP ≤ P₁.natDegree + P₂.natDegree) ∧
    ∀ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, P.natDegree < (mAP + 1) / 2)
  have hcov : ∀ G : MonicDeg dG, G ∈ U0 ∨ G ∈ U1 ∨ G ∈ U2 ∨ G ∈ U4bi ∨ G ∈ R3 ∨ G ∈ R4 := fun G => by
    by_cases h0 : G ∈ U0; · exact Or.inl h0
    by_cases h1 : G ∈ U1; · exact Or.inr (Or.inl h1)
    by_cases h2 : G ∈ U2; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h4 : G ∈ U4bi; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    have hn0 : ∀ v ∈ V, (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ hstar ∧
        (j0SmoothSqf j₀ ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree ≤ D₀ := fun v hv => by
      by_contra hbad; push Not at hbad
      apply h0; simpa only [U0, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨v, hv, by
        by_cases ha : hstar < (sqfullPart ((a₁ + S * G.1 + v) /ₘ EuclideanDomain.gcd (a₁ + S * G.1 + v) S)).natDegree
        · exact Or.inl ha
        · exact Or.inr (hbad (by omega))⟩
    have hn1 : ∀ v ∈ V, ∀ P ∈ irredSupp (a₁ + S * G.1 + v), P.natDegree < mAP := fun v hv P hP => by
      by_contra hge; push Not at hge; apply h1; simpa only [U1, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨v, hv, P, hP, hge⟩
    have hn2 : ¬ (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₁), mAP - j₀ ≤ P₁.natDegree ∧ P₁.natDegree < mAP) ∧
        (∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₂), mAP - j₀ ≤ P₂.natDegree ∧ P₂.natDegree < mAP)) := fun hex => by
      apply h2; simpa only [U2, Finset.mem_filter, Finset.mem_univ, true_and] using hex
    have hn4 : ¬ (∃ P₁ ∈ irredSupp (a₁ + S * G.1 + v₀), ∃ P₂ ∈ irredSupp (a₁ + S * G.1 + v₀),
        P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
        P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ mAP ≤ P₁.natDegree + P₂.natDegree) := fun hex => by
      apply h4; simpa only [U4bi, Finset.mem_filter, Finset.mem_univ, true_and] using hex
    by_cases h3 : ∃ P ∈ apCopLargePrimes h S Qfn (a₁ + S * G.1) j₀, (mAP + 1) / 2 ≤ P.natDegree
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [R3, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨hn0, hn1, hn2, h3⟩)))))
    · push Not at h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [R4, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨hn0, hn4, h3⟩)))))
  have hsum := ap_sum_le_six_regimes U0 U1 U2 U4bi R3 R4 avg havg1 hcov
  have hb0 := ap_regime0_density hSm (by omega) (by omega) (by omega) hlt h2hs hrk (by omega)
  have ⟨hb1, hb4bi⟩ := ap_regime1_and_4bi_density hL hSm hv₀ hlt hS_le_Q hm100 (by dsimp only [mAP]; omega) hmAP_le hd_le hQfn_le hK_le hK1 hdG_gap
  have hb2 := ap_regime2_density hSm hL hlt hS_le_Q hm100 (by dsimp only [mAP]; omega) hmAP_le hd_le hQfn_le hK_le hK1 hj0_cap hdG_gap hlog20
  have hb3 := ap_regime3_L1 hL hSm hQfn hS_le_Q hlt hm100 hQfn_le hd_le hmb hmb_gap hmAP_le hj0_cap hR_sum h2j0 h2gap avg hvdc
  have hb4 := ap_regime4_L1 hL hSm hQfn hS_le_Q hv₀ hlt hm100 hQfn_le hd_le hmb hmb_gap hmAP_le hd_ge hj0_ge hj0_cap hR_sum h2j0 h2gap avg hvdc
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hQ1 : (1 : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have h1_le_QK2 : (1 : ℝ) / (m : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ) := by
    have hsq : (1 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK1R]
    exact div_le_div_of_nonneg_right (by nlinarith only [hQ1, hsq]) hm_pos.le
  have hQK_le_QK2 : ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ) ≤ ((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ) := by
    have hsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith only [hK1R]
    exact div_le_div_of_nonneg_right (by nlinarith only [hQ1, hsq]) hm_pos.le
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt' : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
    linarith only [hlt'])
  have hC0nn : 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have hCtnn : 0 ≤ Ctail := by dsimp only [Ctail]; positivity
  have hC3nn : 0 ≤ 4 * (L : ℝ) * C3fac * Ggeom := mul_nonneg (by dsimp only [C3fac]; positivity) hGnn
  have hC4nn : 0 ≤ 25 * C4bfac * Ggeom := mul_nonneg (by dsimp only [C4bfac]; positivity) hGnn
  have hA0 : (L : ℝ) * (2 * Csqf ^ 2 + 1) / (m : ℝ) ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1_le_QK2 hC0nn
  have hA1 : 20000 * (L : ℝ) * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ)) ≤ 20000 * (L : ℝ) * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) :=
    mul_le_mul_of_nonneg_left hQK_le_QK2 (by positivity)
  have hA4bi : 40000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) / (m : ℝ)) ≤ 40000 * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) :=
    mul_le_mul_of_nonneg_left hQK_le_QK2 (by norm_num)
  have hA34 : Ctail / (m : ℝ) + 4 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) + (Ctail + 4) / (m : ℝ) + 25 * C4bfac * Ggeom / (m : ℝ) ≤
      (2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom) * (((Qfn.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := by
    have hrew : Ctail / (m : ℝ) + 4 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) + (Ctail + 4) / (m : ℝ) + 25 * C4bfac * Ggeom / (m : ℝ) =
        (2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom) * (1 / (m : ℝ)) := by ring
    rw [hrew]; exact mul_le_mul_of_nonneg_left h1_le_QK2 (by linarith only [hCtnn, hC3nn, hC4nn])
  linarith only [hsum, hb0, hb1, hb4bi, hb2, hb3, hb4, hA0, hA1, hA4bi, hA34]

/-! ## §2. Odd & Even AP Coset Fibre VdC Bridges -/

private theorem split01_frob_sum (A B : (ZMod 2)[X]) :
    Char2Chowla.Part5.split0 (A ^ 2 + Polynomial.X * B ^ 2) = A ∧
    Char2Chowla.Part5.split1 (A ^ 2 + Polynomial.X * B ^ 2) = B :=
  Char2Chowla.Part5.frobenius_split_unique (F := 0) (Char2Chowla.Part5.frobenius_split_exists _).symm

theorem ap_odd_fibre_avg_le_vdc {L m j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {Q a : (ZMod 2)[X]} (hQ : Q.Monic) (hmH : shiftMaxDeg h + 1 ≤ m)
    (hQfn_le : (frobNormConductor Q hQ).natDegree ≤ m + 1)
    {F₁ : MonicDeg m} (hSF1 : sqPart Q hQ ∣ (F₁.1 - Char2Chowla.Part5.split1 a))
    (Sp : APAdmissibleSplit h (frobNormConductor Q hQ) F₁.1 (m + 1) j₀) :
    |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| /
      (2 : ℝ) ^ (m + 1 - (frobNormConductor Q hQ).natDegree) ≤ apSplitVdCRhs Sp := by
  let Qfn := frobNormConductor Q hQ; let hQfn := frobNormConductor_monic Q hQ
  let α := (m + 1 + 1) / 2; let β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  set a0 := apShiftAstar Q hQ a F₁.1 %ₘ Qfn
  have ha0_lt : a0.degree < ((m + 1 : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hQfn) (by rw [Polynomial.degree_eq_natDegree hQfn.ne_zero]; exact_mod_cast hQfn_le)
  have ha0_mod : Qfn ∣ (a0 - apShiftAstar Q hQ a F₁.1) := by
    rw [Char2Chowla.Part17c.char2_sub_eq_add]
    have hdiv := Polynomial.modByMonic_add_div (apShiftAstar Q hQ a F₁.1) Qfn
    refine ⟨apShiftAstar Q hQ a F₁.1 /ₘ Qfn, ?_⟩
    have : a0 + apShiftAstar Q hQ a F₁.1 = (a0 + a0) + Qfn * (apShiftAstar Q hQ a F₁.1 /ₘ Qfn) := by
      conv_lhs => rw [← hdiv]; ring
    rwa [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add] at this
  have hsum_eq : (∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)) =
      ∑ g : GAP α β Qfn, ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap (splitPair a0 + gboxVal g.1) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ) := by
    symm; refine Finset.sum_bij (fun g _ => ⟨(a0 + frobNormMap (gboxVal g.1)) ^ 2 + Polynomial.X * F₁.1 ^ 2, by
      have hg_lt : (frobNormMap (gboxVal g.1)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal g.1)).mp (Finset.mem_image.mpr ⟨g.1, Finset.mem_univ _, by simp [gboxVal]⟩)
        rwa [hαβ, Polynomial.mem_degreeLT] at hm'
      have hF0_lt : (a0 + frobNormMap (gboxVal g.1)).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
        lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha0_lt hg_lt)
      have hX1m : (Polynomial.X * F₁.1 ^ 2).Monic := Polynomial.monic_X.mul (F₁.2.1.pow 2)
      have hX1d : (Polynomial.X * F₁.1 ^ 2).natDegree = 2 * m + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero), Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]; omega
      have hsq_lt : ((a0 + frobNormMap (gboxVal g.1)) ^ 2).degree < (Polynomial.X * F₁.1 ^ 2).degree := by
        rw [Polynomial.degree_eq_natDegree hX1m.ne_zero, hX1d]
        by_cases h0 : a0 + frobNormMap (gboxVal g.1) = 0
        · rw [h0, zero_pow (by decide), Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree h0] at hF0_lt
          have hnd : (a0 + frobNormMap (gboxVal g.1)).natDegree < m + 1 := by exact_mod_cast hF0_lt
          rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0), Polynomial.natDegree_pow]; exact_mod_cast (by omega : 2 * _ < 2 * m + 1)
      rw [add_comm]; exact ⟨hX1m.add_of_left hsq_lt, by
        rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hsq_lt)]; exact hX1d⟩⟩) ?_ ?_ ?_ ?_
    · intro g _
      have hs0 := (split01_frob_sum (a0 + frobNormMap (gboxVal g.1)) F₁.1).1
      have hs1 := (split01_frob_sum (a0 + frobNormMap (gboxVal g.1)) F₁.1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ap_frob_coset_equiv hQ).mpr ⟨by rw [hs1]; exact hSF1, ?_⟩, hs1⟩
      rw [hs0, hs1, show a0 + frobNormMap (gboxVal g.1) - apShiftAstar Q hQ a F₁.1 = (a0 - apShiftAstar Q hQ a F₁.1) + frobNormMap (gboxVal g.1) by ring]
      exact dvd_add ha0_mod g.2
    · intro g₁ _ g₂ _ heq
      have hF0 := congrArg Char2Chowla.Part5.split0 (congrArg Subtype.val heq)
      rw [(split01_frob_sum _ _).1, (split01_frob_sum _ _).1] at hF0
      have hp := frobNormMap_injective (add_left_cancel hF0)
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp)))
    · intro F hF
      have ⟨hQa, hF1eq⟩ := (Finset.mem_filter.mp hF).2
      have hQfn_d := ((ap_frob_coset_equiv hQ).mp hQa).2; rw [hF1eq] at hQfn_d
      set H := Char2Chowla.Part5.split0 F.1 + a0
      have hQH : Qfn ∣ H := by
        have : H = (Char2Chowla.Part5.split0 F.1 - apShiftAstar Q hQ a F₁.1) + (a0 - apShiftAstar Q hQ a F₁.1) := by
          rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]; dsimp only [H]
          calc _ = (Char2Chowla.Part5.split0 F.1 + a0) + (apShiftAstar Q hQ a F₁.1 + apShiftAstar Q hQ a F₁.1) := by
                rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
            _ = _ := by ring
        rw [this]; exact dvd_add hQfn_d ha0_mod
      have hF0_lt : (Char2Chowla.Part5.split0 F.1).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
        rw [Char2Chowla.Part17d.coeff_split0_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
      have hsp_sub := (mem_subBox_zero_iff_frobNormMap_mem hbal (splitPair H)).mpr (by
        rw [hαβ, frobNormMap_splitPair, Polynomial.mem_degreeLT]; exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hF0_lt ha0_lt))
      obtain ⟨δ, _, hδeq⟩ := Finset.mem_image.mp hsp_sub
      have hδval : gboxVal δ = splitPair H := by simpa only [gboxVal, Prod.fst_zero, Prod.snd_zero, zero_add] using hδeq
      refine ⟨⟨δ, show Qfn ∣ frobNormMap (gboxVal δ) by rw [hδval, frobNormMap_splitPair]; exact hQH⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only; rw [hδval, frobNormMap_splitPair, show a0 + H = Char2Chowla.Part5.split0 F.1 by
        dsimp only [H]; rw [← add_assoc, add_comm a0, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero],
        ← hF1eq]; exact (Char2Chowla.Part5.frobenius_split_exists F.1).symm
    · intro g _; exact congrArg (Int.cast (R := ℝ)) (Finset.prod_congr rfl (fun i _ => by rw [frobNormMap_add, frobNormMap_splitPair]))
  rw [hsum_eq]
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (Char2Chowla.Part5.split1 (h i)).natDegree < m := lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]; omega,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  refine ap_coset_avg_le_vdc hinj (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩) (splitPair a0)
    (fun _ _ => oddInfSign m) (fun _ _ => by unfold oddInfSign; split_ifs <;> simp) (fun g v hv u hu => ?_) Sp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  have hud : (Char2Chowla.Part5.split0 (h i)).natDegree ≤ shiftMaxDeg h := (split_deg_le_shiftMaxDeg h i).1
  have hg_lt : (frobNormMap (gboxVal g.1)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal g.1)).mp (Finset.mem_image.mpr ⟨g.1, Finset.mem_univ _, by simp [gboxVal]⟩)
    rwa [hαβ, Polynomial.mem_degreeLT] at hm'
  have hle_m : (frobNormMap (splitPair a0 + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)).natDegree ≤ m := by
    rw [frobNormMap_add, frobNormMap_splitPair]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    have hlt' : (a0 + frobNormMap (gboxVal g.1)).degree < ((m + 1 : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha0_lt hg_lt)
    by_cases h0 : a0 + frobNormMap (gboxVal g.1) = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0] at hlt'
      have h1 : (a0 + frobNormMap (gboxVal g.1)).natDegree < m + 1 := by exact_mod_cast hlt'
      omega
  exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2.1 _ _ (fun W hcop hW =>
    muZMod2_frob_single_odd (by omega) hle_m (hM_pos v hv).1 (hM_pos v hv).2.2 hcop hW)

private noncomputable def apEvenBaseOf (Q : (ZMod 2)[X]) (hQ : Q.Monic) (a F₁ : (ZMod 2)[X])
    {m K : ℕ} (top : MonicDeg (2 * K - 1)) : (ZMod 2)[X] :=
  top.1 * Polynomial.X ^ (m - (2 * K - 1)) +
    ((top.1 * Polynomial.X ^ (m - (2 * K - 1)) + apShiftAstar Q hQ a F₁) %ₘ frobNormConductor Q hQ)

private theorem apEvenBaseOf_props {Q a F₁ : (ZMod 2)[X]} (hQ : Q.Monic) {m K : ℕ}
    (hKm : 2 * K ≤ m) (hQfn_le : (frobNormConductor Q hQ).natDegree ≤ m - (2 * K - 1))
    (top : MonicDeg (2 * K - 1)) :
    (apEvenBaseOf Q hQ a F₁ (m := m) top).Monic ∧
    (apEvenBaseOf Q hQ a F₁ (m := m) top).natDegree = m ∧
    frobNormConductor Q hQ ∣ (apEvenBaseOf Q hQ a F₁ (m := m) top - apShiftAstar Q hQ a F₁) := by
  set Qfn := frobNormConductor Q hQ; set hQfn := frobNormConductor_monic Q hQ; set m_box := m - (2 * K - 1)
  set rem := (top.1 * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁) %ₘ Qfn
  have htX_m : (top.1 * Polynomial.X ^ m_box).Monic := top.2.1.mul (Polynomial.monic_X_pow m_box)
  have htX_d : (top.1 * Polynomial.X ^ m_box).natDegree = m := by
    rw [Polynomial.natDegree_mul top.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow, top.2.2]; omega
  have hrem_lt : rem.degree < (top.1 * Polynomial.X ^ m_box).degree := by
    rw [Polynomial.degree_eq_natDegree htX_m.ne_zero, htX_d]
    exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hQfn) (by rw [Polynomial.degree_eq_natDegree hQfn.ne_zero]; exact_mod_cast (by omega : Qfn.natDegree ≤ m))
  have hdiv := Polynomial.modByMonic_add_div (top.1 * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁) Qfn
  refine ⟨htX_m.add_of_left hrem_lt, by unfold apEvenBaseOf; rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hrem_lt)]; exact htX_d, ?_⟩
  rw [Char2Chowla.Part17c.char2_sub_eq_add]
  refine ⟨(top.1 * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁) /ₘ Qfn, ?_⟩
  unfold apEvenBaseOf
  have h1 : top.1 * Polynomial.X ^ m_box + rem + apShiftAstar Q hQ a F₁ =
      (rem + rem) + Qfn * ((top.1 * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁) /ₘ Qfn) := by
    have : top.1 * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁ = rem + Qfn * ((top.1 * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁) /ₘ Qfn) := hdiv.symm
    linear_combination this
  rwa [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add] at h1

private theorem ap_even_fibre_sum_eq {L m K : ℕ} (h : Fin L → (ZMod 2)[X]) {Q a : (ZMod 2)[X]}
    (hQ : Q.Monic) (hK1 : 1 ≤ K) (hKm : 2 * K ≤ m)
    (hQfn_le : (frobNormConductor Q hQ).natDegree ≤ m - (2 * K - 1))
    {F₁ : MonicDeg (m - K)} (hSF1 : sqPart Q hQ ∣ (F₁.1 - Char2Chowla.Part5.split1 a)) :
    let Qfn := frobNormConductor Q hQ
    let m_box := m - (2 * K - 1)
    (∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)) =
      ∑ top : MonicDeg (2 * K - 1), ∑ g : GAP ((m_box + 1) / 2) (m_box / 2) Qfn,
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap (splitPair (apEvenBaseOf Q hQ a F₁.1 (m := m) top) + gboxVal g.1) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ) := by
  intro Qfn m_box
  set hQfn := frobNormConductor_monic Q hQ; set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  rw [← Fintype.sum_prod_type']; symm
  refine Finset.sum_bij (fun p _ => ⟨(apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1)) ^ 2 + Polynomial.X * F₁.1 ^ 2, by
    have hb := apEvenBaseOf_props hQ (a := a) hKm hQfn_le (F₁ := F₁.1) p.1
    have hg_lt : (frobNormMap (gboxVal p.2.1)).degree < (m_box : WithBot ℕ) := by
      have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal p.2.1)).mp (Finset.mem_image.mpr ⟨p.2.1, Finset.mem_univ _, by simp [gboxVal]⟩)
      rwa [hαβ, Polynomial.mem_degreeLT] at hm'
    have hF0_m : (apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1)).Monic := hb.1.add_of_left (by
      rw [Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2.1]; exact lt_of_lt_of_le hg_lt (by exact_mod_cast Nat.sub_le m (2 * K - 1)))
    have hF0_d : (apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1)).natDegree = m := by
      rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (by
        rw [Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2.1]; exact lt_of_lt_of_le hg_lt (by exact_mod_cast Nat.sub_le m (2 * K - 1))))]; exact hb.2.1
    have hX1_lt : (Polynomial.X * F₁.1 ^ 2).degree < ((apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1)) ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hF0_m.ne_zero), Polynomial.natDegree_pow, hF0_d,
        Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero)),
        Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero), Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]
      exact_mod_cast (by omega : 1 + 2 * (m - K) < 2 * m)
    exact ⟨(hF0_m.pow 2).add_of_left hX1_lt, by
      rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hX1_lt), Polynomial.natDegree_pow, hF0_d]⟩⟩) ?_ ?_ ?_ ?_
  · intro p _
    have hs0 := (split01_frob_sum (apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1)) F₁.1).1
    have hs1 := (split01_frob_sum (apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1)) F₁.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ap_frob_coset_equiv hQ).mpr ⟨by rw [hs1]; exact hSF1, ?_⟩, hs1⟩
    rw [hs0, hs1, show apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1) - apShiftAstar Q hQ a F₁.1 =
      (apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 - apShiftAstar Q hQ a F₁.1) + frobNormMap (gboxVal p.2.1) by ring]
    exact dvd_add (apEvenBaseOf_props hQ (a := a) hKm hQfn_le p.1).2.2 p.2.2
  · intro p₁ _ p₂ _ heq
    have hF0 := congrArg Char2Chowla.Part5.split0 (congrArg Subtype.val heq)
    rw [(split01_frob_sum _ _).1, (split01_frob_sum _ _).1] at hF0
    have hdiv_eq : ∀ p : MonicDeg (2 * K - 1) × GAP α β Qfn, (apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1)) /ₘ Polynomial.X ^ m_box = p.1.1 := fun p => by
      set r := ((p.1.1 * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁.1) %ₘ Qfn) + frobNormMap (gboxVal p.2.1)
      have hg_lt : (frobNormMap (gboxVal p.2.1)).degree < (m_box : WithBot ℕ) := by
        have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal p.2.1)).mp (Finset.mem_image.mpr ⟨p.2.1, Finset.mem_univ _, by simp [gboxVal]⟩)
        rwa [hαβ, Polynomial.mem_degreeLT] at hm'
      have hr_lt : r.degree < ((Polynomial.X : (ZMod 2)[X]) ^ m_box).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
          (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hQfn) (by rw [Polynomial.degree_eq_natDegree hQfn.ne_zero]; exact_mod_cast hQfn_le)) hg_lt)
      have hdm := Polynomial.modByMonic_add_div (Polynomial.X ^ m_box * p.1.1 + r) (Polynomial.X ^ m_box)
      have hmod : (Polynomial.X ^ m_box * p.1.1 + r) %ₘ Polynomial.X ^ m_box = r := by
        rw [Polynomial.add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr (dvd_mul_right _ _), zero_add,
          (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr hr_lt]
      have hrew : apEvenBaseOf Q hQ a F₁.1 (m := m) p.1 + frobNormMap (gboxVal p.2.1) = Polynomial.X ^ m_box * p.1.1 + r := by
        unfold apEvenBaseOf; dsimp only [m_box, Qfn, r]; ring
      rw [hrew]; rw [hmod] at hdm; exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) (add_left_cancel (hdm.trans (add_comm _ _)))
    have htop : p₁.1 = p₂.1 := Subtype.ext (by rw [← hdiv_eq p₁, ← hdiv_eq p₂, hF0])
    have hg : p₁.2 = p₂.2 := by
      rw [htop] at hF0; have hp := frobNormMap_injective (add_left_cancel hF0)
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp)))
    exact Prod.ext htop hg
  · intro F hF
    have ⟨hQa, hF1eq⟩ := (Finset.mem_filter.mp hF).2
    have hQfn_d := ((ap_frob_coset_equiv hQ).mp hQa).2; rw [hF1eq] at hQfn_d
    set F₀ := Char2Chowla.Part5.split0 F.1
    have hF0_md : F₀.Monic ∧ F₀.natDegree = m := by
      have hsp := Char2Chowla.Part5.frobenius_split_exists F.1
      have hX1_lt : (Polynomial.X * F₁.1 ^ 2).degree < ((2 * m : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero)),
          Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero), Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]
        exact_mod_cast (by omega : 1 + 2 * (m - K) < 2 * m)
      have hF0_0 : F₀ ≠ 0 := fun h0 => by
        dsimp only [F₀] at h0; rw [h0, zero_pow (by decide), zero_add, hF1eq] at hsp
        have hFd : F.1.degree = ((2 * m : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
        rw [hsp] at hFd; exact absurd hFd (ne_of_lt hX1_lt)
      have hF0_d : F₀.natDegree = m := by
        have h1 : (F₀ ^ 2).degree = ((2 * m : ℕ) : WithBot ℕ) := by
          have hFd : F.1.degree = ((2 * m : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
          rw [hsp, hF1eq] at hFd
          by_contra hne; have hlt2 : (F₀ ^ 2).degree ≠ (Polynomial.X * F₁.1 ^ 2).degree := by
            rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hF0_0), Polynomial.natDegree_pow,
              Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero)),
              Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero), Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]
            intro heq
            have h2 : 2 * F₀.natDegree = 1 + 2 * (m - K) := by exact_mod_cast heq
            omega
          rcases lt_or_gt_of_ne hlt2 with hlt' | hgt'
          · rw [Polynomial.degree_add_eq_right_of_degree_lt hlt'] at hFd; exact absurd hFd (ne_of_lt hX1_lt)
          · rw [Polynomial.degree_add_eq_left_of_degree_lt hgt'] at hFd; exact hne hFd
        rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hF0_0), Polynomial.natDegree_pow] at h1
        have h2 : 2 * F₀.natDegree = 2 * m := by exact_mod_cast h1
        omega
      exact ⟨monic_of_ne_zero hF0_0, hF0_d⟩
    set t := F₀ /ₘ Polynomial.X ^ m_box; set r0 := F₀ %ₘ Polynomial.X ^ m_box
    have hdiv := Polynomial.modByMonic_add_div F₀ (Polynomial.X ^ m_box)
    have hr0_lt : r0.degree < (m_box : WithBot ℕ) := by
      have := Polynomial.degree_modByMonic_lt F₀ (Polynomial.monic_X_pow m_box); rwa [Polynomial.degree_X_pow] at this
    have ht0 : t ≠ 0 := fun h0 => by
      dsimp only [t] at h0; rw [h0, mul_zero, add_zero] at hdiv
      change r0 = F₀ at hdiv; rw [hdiv, Polynomial.degree_eq_natDegree hF0_md.1.ne_zero, hF0_md.2] at hr0_lt
      have hltm : m < m_box := by exact_mod_cast hr0_lt
      omega
    have htd : t.natDegree = 2 * K - 1 := by
      have hlt : r0.degree < (Polynomial.X ^ m_box * t).degree := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ht0),
          Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow]
        exact lt_of_lt_of_le hr0_lt (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
      have hd : F₀.natDegree = (Polynomial.X ^ m_box * t).natDegree := by
        rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt)]
      rw [hF0_md.2, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow] at hd; omega
    let top : MonicDeg (2 * K - 1) := ⟨t, monic_of_ne_zero ht0, htd⟩
    set H := F₀ + apEvenBaseOf Q hQ a F₁.1 (m := m) top
    have hQH : Qfn ∣ H := by
      have : H = (F₀ - apShiftAstar Q hQ a F₁.1) + (apEvenBaseOf Q hQ a F₁.1 (m := m) top - apShiftAstar Q hQ a F₁.1) := by
        rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]; dsimp only [H]
        calc _ = (F₀ + apEvenBaseOf Q hQ a F₁.1 (m := m) top) + (apShiftAstar Q hQ a F₁.1 + apShiftAstar Q hQ a F₁.1) := by
              rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = _ := by ring
      rw [this]; exact dvd_add hQfn_d (apEvenBaseOf_props hQ hKm hQfn_le top).2.2
    have hH_lt : H.degree < (m_box : WithBot ℕ) := by
      have hH_eq : H = r0 + ((t * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁.1) %ₘ Qfn) := by
        dsimp only [H, top]; unfold apEvenBaseOf
        have : F₀ = r0 + t * Polynomial.X ^ m_box := by rw [mul_comm]; exact hdiv.symm
        rw [this]; calc _ = (t * Polynomial.X ^ m_box + t * Polynomial.X ^ m_box) + (r0 + (t * Polynomial.X ^ m_box + apShiftAstar Q hQ a F₁.1) %ₘ Qfn) := by ring
          _ = _ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
      rw [hH_eq]; exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hr0_lt
        (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hQfn) (by rw [Polynomial.degree_eq_natDegree hQfn.ne_zero]; exact_mod_cast hQfn_le)))
    have hsp_sub := (mem_subBox_zero_iff_frobNormMap_mem hbal (splitPair H)).mpr (by rw [hαβ, frobNormMap_splitPair, Polynomial.mem_degreeLT]; exact hH_lt)
    obtain ⟨δ, _, hδeq⟩ := Finset.mem_image.mp hsp_sub
    have hδval : gboxVal δ = splitPair H := by simpa only [gboxVal, Prod.fst_zero, Prod.snd_zero, zero_add] using hδeq
    refine ⟨(top, ⟨δ, show Qfn ∣ frobNormMap (gboxVal δ) by rw [hδval, frobNormMap_splitPair]; exact hQH⟩), Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only; rw [hδval, frobNormMap_splitPair, show apEvenBaseOf Q hQ a F₁.1 (m := m) top + H = F₀ by
      dsimp only [H]; rw [← add_assoc, add_comm (apEvenBaseOf Q hQ a F₁.1 (m := m) top), add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero],
      ← hF1eq]; exact (Char2Chowla.Part5.frobenius_split_exists F.1).symm
  · intro p _; exact congrArg (Int.cast (R := ℝ)) (Finset.prod_congr rfl (fun i _ => by rw [frobNormMap_add, frobNormMap_splitPair]))

theorem ap_even_fibre_avg_le_vdc {L m K j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {Q a : (ZMod 2)[X]} (hQ : Q.Monic) (hK1 : 1 ≤ K) (hKm : 2 * K + 2 + shiftMaxDeg h ≤ m)
    (hQfn_le : (frobNormConductor Q hQ).natDegree ≤ m - (2 * K - 1))
    {F₁ : MonicDeg (m - K)} (hSF1 : sqPart Q hQ ∣ (F₁.1 - Char2Chowla.Part5.split1 a))
    (Sp : APAdmissibleSplit h (frobNormConductor Q hQ) F₁.1 (m - (2 * K - 1)) j₀) :
    |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => Q ∣ (F.1 - a) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ))| /
      (2 : ℝ) ^ (m - (frobNormConductor Q hQ).natDegree) ≤ apSplitVdCRhs Sp := by
  let Qfn := frobNormConductor Q hQ; let m_box := m - (2 * K - 1)
  let α := (m_box + 1) / 2; let β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  rw [ap_even_fibre_sum_eq h hQ hK1 (by omega) hQfn_le hSF1]
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m - K := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (Char2Chowla.Part5.split1 (h i)).natDegree < m - K := lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]; omega,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  have hper_top : ∀ top : MonicDeg (2 * K - 1),
      |(∑ g : GAP α β Qfn, ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap (splitPair (apEvenBaseOf Q hQ a F₁.1 (m := m) top) + gboxVal g.1) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ))| ≤
      apSplitVdCRhs Sp * (2 : ℝ) ^ (m_box - Qfn.natDegree) := fun top => by
    rw [← div_le_iff₀ (by positivity)]
    have hb := apEvenBaseOf_props hQ (a := a) (by omega) hQfn_le (F₁ := F₁.1) top
    refine ap_coset_avg_le_vdc hinj (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩) (splitPair (apEvenBaseOf Q hQ a F₁.1 (m := m) top))
      (fun v u => evenInfSign (apEvenBaseOf Q hQ a F₁.1 (m := m) top + u) (F₁.1 + v))
      (fun _ _ => by unfold evenInfSign; split_ifs <;> norm_num) (fun g v hv u hu => ?_) Sp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    have hdeg_u : (Char2Chowla.Part5.split0 (h i)).natDegree < m := lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).1 (by omega)
    have hFb_m : (apEvenBaseOf Q hQ a F₁.1 (m := m) top + Char2Chowla.Part5.split0 (h i)).Monic := hb.1.add_of_left (by
      rw [Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2.1]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg_u))
    have hFb_d : (apEvenBaseOf Q hQ a F₁.1 (m := m) top + Char2Chowla.Part5.split0 (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hb.2.1]; exact hdeg_u), hb.2.1]
    have hg_lt : (frobNormMap (gboxVal g.1)).natDegree < m_box := by
      have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal g.1)).mp (Finset.mem_image.mpr ⟨g.1, Finset.mem_univ _, by simp [gboxVal]⟩)
      rw [hαβ, Polynomial.mem_degreeLT] at hm'
      by_cases h0 : frobNormMap (gboxVal g.1) = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree h0] at hm'; exact WithBot.coe_lt_coe.mp hm'
    have hrew : frobNormMap (splitPair (apEvenBaseOf Q hQ a F₁.1 (m := m) top) + gboxVal g.1) + Char2Chowla.Part5.split0 (h i) =
        (apEvenBaseOf Q hQ a F₁.1 (m := m) top + Char2Chowla.Part5.split0 (h i)) + frobNormMap (gboxVal g.1) := by
      rw [frobNormMap_add, frobNormMap_splitPair]; ring
    exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2.1 _ _ (fun W hcop hW => by
      rw [hrew] at hcop hW ⊢
      exact muZMod2_frob_single_even hFb_m hFb_d (hM_pos v hv).1 (hM_pos v hv).2.1
        (by rw [(hM_pos v hv).2.2]; omega) (by rw [(hM_pos v hv).2.2]; dsimp only [m_box] at hg_lt; omega) hcop hW)
  rw [div_le_iff₀ (by positivity)]
  calc |∑ top : MonicDeg (2 * K - 1), ∑ g : GAP α β Qfn, _|
      ≤ ∑ top : MonicDeg (2 * K - 1), |∑ g : GAP α β Qfn, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _top : MonicDeg (2 * K - 1), apSplitVdCRhs Sp * (2 : ℝ) ^ (m_box - Qfn.natDegree) := Finset.sum_le_sum (fun top _ => hper_top top)
    _ = apSplitVdCRhs Sp * (2 : ℝ) ^ (m - Qfn.natDegree) := by
        rw [Finset.sum_const, Finset.card_univ, card_monic_deg_zmod2, nsmul_eq_mul]; push_cast
        rw [mul_comm _ (apSplitVdCRhs Sp * _), mul_assoc, ← pow_add]; congr 2; dsimp only [m_box, Qfn]; omega

end Char2Chowla.Part25c2F
