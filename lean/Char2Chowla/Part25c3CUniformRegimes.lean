/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c3BUniformSlice

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c3C: Shift-Uniform Regimes 3–4, Parameter Choice & Unified Slice `L¹` Bound

Completes the shift-uniform slice engine for Crown Jewel C3:
1. `unif_greedyBinPack_bounds`: packs `unifLargePrimes h F₁ j₀ \ T` into `≤ 2 * L` bins of degree
   `≤ m_box - j₀` with total prime count `≤ L * m`.
2. `unif_regime3_L1`, `unif_regime4_case4a_pt`, `unif_regime4_pt`, `unif_regime4_L1`:
   shift-independent `L¹` bounds for Regimes 3 & 4 over `MonicDeg H1`.
3. `unif_exists_large_m_params`: existence of shift-independent `(j₀, hstar, D₀)` for all `m ≥ M₀(L)`.
4. `unif_slice_L1`: combines Regimes 0–4 on `MonicDeg H1` into `C(L) * K^2 / m`, with ZERO
   dependence on the shift tuple `h`.
-/

namespace Char2Chowla.Part25c3C

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25c3A
open Char2Chowla.Part25c3B
open Filter
open scoped Classical

/-! ## §1. Shift-Uniform Greedy Bin-Packing & Regime 3 `L¹` Bound -/

private theorem prime_dvd_list_prod {P : (ZMod 2)[X]} (hP : Prime P)
    {xs : List (ZMod 2)[X]} (hd : P ∣ xs.prod) : ∃ Q ∈ xs, P ∣ Q := by
  induction xs with
  | nil => exact (hP.not_isUnit (isUnit_of_dvd_one hd)).elim
  | cons q qs ih =>
    rcases hP.dvd_mul.mp hd with hq | hqs
    · exact ⟨q, List.mem_cons_self, hq⟩
    · obtain ⟨Q, hQ, hdQ⟩ := ih hqs
      exact ⟨Q, List.mem_cons_of_mem _ hQ, hdQ⟩

theorem unif_greedyBinPack_bounds {L m m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m)
    (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hM_deg : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ (F₁ + v).natDegree ≤ m)
    (T : Finset (ZMod 2)[X]) :
    let Ps := (unifLargePrimes h F₁ j₀ \ T).toList
    let Bs := greedyBinPack (m_box - j₀) Ps
    Bs.length ≤ 2 * L ∧ (∑ r : Fin Bs.length, (irredSupp Bs[r.1]).card) ≤ L * m := by
  intro Ps Bs
  have hLpr : ∀ P ∈ unifLargePrimes h F₁ j₀, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hLpr P (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => monic_of_ne_zero (hPs_pr P hP).ne_zero
  have hLP_sum : (∑ P ∈ unifLargePrimes h F₁ j₀, P.natDegree) ≤ L * m := by
    have hbi : ∀ (s : Finset (ZMod 2)[X]) (t : (ZMod 2)[X] → Finset (ZMod 2)[X]),
        (∑ P ∈ s.biUnion t, P.natDegree) ≤ ∑ v ∈ s, ∑ P ∈ t v, P.natDegree := fun s t => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := Polynomial.natDegree); omega
    calc _ ≤ ∑ v ∈ fibreShifts h, ∑ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => j₀ < P.natDegree), P.natDegree := hbi _ _
      _ ≤ ∑ _v ∈ fibreShifts h, m := Finset.sum_le_sum (fun v hv => by
          set Sv := (irredSupp (sqfreePart (F₁ + v))).filter (fun P => j₀ < P.natDegree)
          have hpr : ∀ P ∈ Sv, Prime P := fun _ hP => prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
          have hdvd : (∏ P ∈ Sv, P) ∣ F₁ + v := (prod_primes_dvd_iff Sv hpr _).mpr (fun P hP =>
            (dvd_iff_mult_pos (hpr P hP) (hM_deg v hv).1.ne_zero).mpr
              (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP).1).1))
          have hle := Polynomial.natDegree_le_of_dvd hdvd (hM_deg v hv).1.ne_zero
          rw [Polynomial.natDegree_prod_of_monic Sv _ (fun _ hP => monic_of_ne_zero (hpr _ hP).ne_zero)] at hle
          exact hle.trans (hM_deg v hv).2)
      _ = (fibreShifts h).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * m := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
  have hPs_sum : (Ps.map Polynomial.natDegree).sum ≤ L * m := by
    have hmap : (Ps.map Polynomial.natDegree).sum = ∑ P ∈ unifLargePrimes h F₁ j₀ \ T, P.natDegree := by
      dsimp only [Ps]; rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hmap]; exact (Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans hLP_sum
  have hlen : Bs.length ≤ 2 * L := by
    refine card_greedyBinPack_le_two_mul_s (W := m_box - j₀) (s := L) hL hPs_mon ?_
    have h1 : 2 * (Ps.map Polynomial.natDegree).sum ≤ 2 * (L * m) := Nat.mul_le_mul_left 2 hPs_sum
    have hΔ : (2 * L + 1) * ((m - m_box) + j₀) ≤ m / 2 := by
      have : (2 * L + 1) * ((m - m_box) + j₀) = (2 * L + 1) * (m - m_box) + (2 * L + 1) * j₀ := by ring
      omega
    have hm_sub : m ≤ (m_box - j₀) + ((m - m_box) + j₀) := by omega
    have hmul : (2 * L + 1) * m ≤ (2 * L + 1) * (m_box - j₀) + (2 * L + 1) * ((m - m_box) + j₀) := by
      rw [← mul_add]; exact Nat.mul_le_mul_left _ hm_sub
    have h2Lm : (2 * L + 1) * m = 2 * (L * m) + m := by ring
    have h2L1 : (2 * L + 1) * (m_box - j₀ + 1) = (2 * L + 1) * (m_box - j₀) + (2 * L + 1) := by ring
    omega
  have hcard : (∑ r : Fin Bs.length, (irredSupp Bs[r.1]).card) ≤ L * m := by
    have hpw := greedyBinPack_pairwise_coprime (W := m_box - j₀) hPs_pr (Finset.nodup_toList _)
    have hBm := greedyBinPack_monic (W := m_box - j₀) hPs_mon
    have hprod := greedyBinPack_prod (m_box - j₀) Ps
    have hdisj : ∀ i j : Fin Bs.length, i ≠ j → Disjoint (irredSupp Bs[i.1]) (irredSupp Bs[j.1]) := fun i j hne => by
      rw [Finset.disjoint_left]; intro P h1 h2; have hPr := prime_of_mem_irredSupp h1
      have hcop : IsCoprime Bs[i.1] Bs[j.1] := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1 i.2 j.2 hlt
        · exact ((List.pairwise_iff_getElem.mp hpw) j.1 i.1 j.2 i.2 hgt).symm
      exact hPr.not_isUnit (hcop.isUnit_of_dvd'
        ((dvd_iff_mult_pos hPr (hBm _ (List.getElem_mem i.2)).ne_zero).mpr (mult_pos_of_mem_irredSupp h1))
        ((dvd_iff_mult_pos hPr (hBm _ (List.getElem_mem j.2)).ne_zero).mpr (mult_pos_of_mem_irredSupp h2)))
    have hsub : (Finset.univ : Finset (Fin Bs.length)).biUnion (fun r => irredSupp Bs[r.1]) ⊆ unifLargePrimes h F₁ j₀ := fun P hP => by
      obtain ⟨r, _, hPr⟩ := Finset.mem_biUnion.mp hP; have hPpr := prime_of_mem_irredSupp hPr
      have hd : P ∣ Ps.prod := hprod ▸ dvd_trans ((dvd_iff_mult_pos hPpr (hBm _ (List.getElem_mem r.2)).ne_zero).mpr (mult_pos_of_mem_irredSupp hPr)) (List.dvd_prod (List.getElem_mem r.2))
      obtain ⟨Q, hQPs, hPQ⟩ := prime_dvd_list_prod hPpr hd
      rw [prime_dvd_prime_eq hPpr (hPs_pr Q hQPs) hPQ]; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hQPs)).1
    have hcard_LP : (unifLargePrimes h F₁ j₀).card ≤ L * m := by
      calc (unifLargePrimes h F₁ j₀).card = ∑ _P ∈ unifLargePrimes h F₁ j₀, 1 := by simp
        _ ≤ ∑ P ∈ unifLargePrimes h F₁ j₀, P.natDegree := Finset.sum_le_sum (fun P hP => by
            obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact Nat.one_le_of_lt (Finset.mem_filter.mp hPm).2)
        _ ≤ L * m := hLP_sum
    rw [← Finset.card_biUnion (fun i _ j _ hne => hdisj i j hne)]
    exact (Finset.card_le_card hsub).trans hcard_LP
  exact ⟨hlen, hcard⟩

theorem unif_regime3_L1 {L m H1 m_box j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hH1m : H1 ≤ m) (hH1_lo : 8 * m / 10 ≤ H1)
    (hmb_lo : 7 * m / 10 ≤ m_box) (hmb_hi : m_box ≤ m + 1) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20) (hR_sum : L * hstar + L * D₀ ≤ m / 12)
    (hw : ∀ v ∈ fibreShifts h, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ H1)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (avg : MonicDeg H1 → ℝ)
    (hvdc : ∀ G : MonicDeg H1, ∀ Sp : UnifAdmissibleSplit h (G.1 + v₀) m_box j₀, avg G ≤ unifSplitVdCRhs Sp) :
    let V := fibreShifts h
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let R3 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      (∀ v ∈ V, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀) ∧
      (∀ v ∈ V, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h)) ∧
      (∀ v ∈ V, ∀ P ∈ irredSupp (G.1 + v₀ + v), P.natDegree < m_box) ∧
      (¬ (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
          (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ irredSupp (G.1 + v₀ + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
      ∃ P ∈ unifLargePrimes h (G.1 + v₀) j₀, (m_box + 1) / 2 ≤ P.natDegree)
    (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R3, avg G ≤ Ctail / (m : ℝ) + 16 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
  intro V Ctail C3fac Ggeom R3
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h2gap
  have hM_deg : ∀ (G : MonicDeg H1) (v : (ZMod 2)[X]), v ∈ V → (G.1 + v₀ + v).Monic ∧ (G.1 + v₀ + v).natDegree ≤ m := fun G v hv => by
    simpa only [add_assoc] using monicDeg_add_monic_and_degree_le G hH1m (hw v hv)
  have hpt : ∀ G ∈ R3, avg G ≤ Ctail / (m : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
      if ∃ P ∈ irredSupp (G.1 + (v₀ + v)), P.natDegree = m_box - r
      then C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 := fun G hG => by
    have hm : (∀ v ∈ V, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀) ∧
        (∀ v ∈ V, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h)) ∧
        (∀ v ∈ V, ∀ P ∈ irredSupp (G.1 + v₀ + v), P.natDegree < m_box) ∧
        (¬ (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
            (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
            (∃ P₂ ∈ irredSupp (G.1 + v₀ + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
        ∃ P ∈ unifLargePrimes h (G.1 + v₀) j₀, (m_box + 1) / 2 ≤ P.natDegree := by
      simpa only [R3, Finset.mem_filter, Finset.mem_univ, true_and] using hG
    obtain ⟨hn0, hnobad, hn1, hn2, P_ex, hPex, hPex_ge⟩ := hm
    have hLP_ne : (unifLargePrimes h (G.1 + v₀) j₀).Nonempty := ⟨P_ex, hPex⟩
    obtain ⟨P₀, hP₀, hP₀_max⟩ := Finset.exists_max_image (unifLargePrimes h (G.1 + v₀) j₀) Polynomial.natDegree hLP_ne
    have hP₀_ge : (m_box + 1) / 2 ≤ P₀.natDegree := hPex_ge.trans (hP₀_max P_ex hPex)
    obtain ⟨w₀, hw₀, hP0m⟩ := Finset.mem_biUnion.mp hP₀
    have hP0ir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP0m).1).1
    have hP0lt : P₀.natDegree < m_box := hn1 w₀ hw₀ P₀ hP0ir
    have hrest : ∀ P ∈ unifLargePrimes h (G.1 + v₀) j₀ \ {P₀}, P.natDegree ≤ m_box - j₀ := fun P hP => by
      have hPm := Finset.mem_sdiff.mp hP; have hne : P ≠ P₀ := fun heq => hPm.2 (Finset.mem_singleton.mpr heq)
      obtain ⟨v, hv, hPv⟩ := Finset.mem_biUnion.mp hPm.1
      have hPir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hPv).1).1
      by_cases hbig : m_box - j₀ ≤ P₀.natDegree
      · by_contra hgt; push Not at hgt
        by_cases hveq : v = w₀
        · subst hveq; have hPr := prime_of_mem_irredSupp hPir; have hPr0 := prime_of_mem_irredSupp hP0ir
          have hcop : IsCoprime P P₀ := hPr.irreducible.coprime_iff_not_dvd.mpr (fun hd => hne (prime_dvd_prime_eq hPr hPr0 hd))
          have hM0 := (hM_deg G v hv).1.ne_zero
          have hdvd := hcop.mul_dvd ((dvd_iff_mult_pos hPr hM0).mpr (mult_pos_of_mem_irredSupp hPir)) ((dvd_iff_mult_pos hPr0 hM0).mpr (mult_pos_of_mem_irredSupp hP0ir))
          have hle := (Polynomial.natDegree_le_of_dvd hdvd hM0).trans (hM_deg G v hv).2
          rw [Polynomial.natDegree_mul hPr.ne_zero hPr0.ne_zero] at hle; omega
        · exact hn2 ⟨v, hv, w₀, hw₀, hveq, ⟨P, hPir, by omega⟩, ⟨P₀, hP0ir, hbig⟩⟩
      · have := hP₀_max P hPm.1; omega
    let Sp := unif_buildSplitOfTarget h (m_box := m_box) (j₀ := j₀) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2) hnobad (by omega)
      (T := {P₀}) (Finset.singleton_subset_iff.mpr hP₀) (by rw [Finset.sum_singleton]; exact hP₀_ge)
      (by rw [Finset.sum_singleton]; exact hP0lt) (by rw [Finset.sum_singleton]; omega) hrest
    have hpack := unif_greedyBinPack_bounds hL hm100 hmb_gap hj0_cap (hM_deg G) {P₀}
    have hRp := (unifSmallBadMod_props h (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2
    have hQ1 : (irredSupp Sp.Qstar).card = 1 := by
      change (irredSupp (∏ P ∈ ({P₀} : Finset _), P)).card = 1; rw [Finset.prod_singleton]
      have hPr0 := prime_of_mem_irredSupp hP0ir
      have hir : irredSupp P₀ = {P₀} := by
        ext Q; simp only [Finset.mem_singleton]; constructor
        · intro hQ; exact prime_dvd_prime_eq (prime_of_mem_irredSupp hQ) hPr0 ((dvd_iff_mult_pos (prime_of_mem_irredSupp hQ) hPr0.ne_zero).mpr (mult_pos_of_mem_irredSupp hQ))
        · rintro rfl; exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr0 hPr0.ne_zero).mp dvd_rfl))
      rw [hir, Finset.card_singleton]
    have hQd : Sp.Qstar.natDegree = P₀.natDegree := by change (∏ P ∈ ({P₀} : Finset _), P).natDegree = _; rw [Finset.prod_singleton]
    have hv := (hvdc G Sp).trans (unifSplitVdCRhs_le_of_params hL (by omega) Sp hpack.1 hpack.2 (by omega)
      (by change m_box / 14 ≤ m_box - 2 * (unifSmallBadMod h (G.1 + v₀) j₀).natDegree; omega) h2j0 h2m14)
    rw [hQ1, pow_one, hQd] at hv
    set r := m_box - P₀.natDegree
    have hterm1 := Finset.single_le_sum (s := Finset.Icc 1 (m_box / 2)) (a := r) (f := fun r' =>
        if ∃ P ∈ irredSupp (G.1 + (v₀ + w₀)), P.natDegree = m_box - r'
        then C3fac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [ite_eq_left ⟨P₀, by rwa [← add_assoc], by omega⟩] at hterm1
    have hterm2 := hterm1.trans (Finset.single_le_sum (s := V) (a := w₀) (f := fun v => ∑ r' ∈ Finset.Icc 1 (m_box / 2),
        if ∃ P ∈ irredSupp (G.1 + (v₀ + v)), P.natDegree = m_box - r'
        then C3fac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) hw₀)
    linarith only [hv, hterm2]
  calc (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R3, avg G
      ≤ (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R3, (Ctail / (m : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
          if ∃ P ∈ irredSupp (G.1 + (v₀ + v)), P.natDegree = m_box - r
          then C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ ≤ Ctail / (m : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
          ((((Finset.univ : Finset (MonicDeg H1)).filter (fun G => ∃ P ∈ irredSupp (G.1 + (v₀ + v)), P.natDegree = m_box - r)).card : ℝ) / (2 : ℝ) ^ H1) *
          (C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hcard : R3.card ≤ 2 ^ H1 := (Finset.card_le_univ R3).trans_eq (card_monic_deg_zmod2 H1)
          have hle1 : (1 / (2 : ℝ) ^ H1) * (R3.card : ℝ) ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact_mod_cast hcard
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R3, _ ≤ (1 / (2 : ℝ) ^ H1) * ∑ G : MonicDeg H1, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R3)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun v _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_eq_div]
                congr 2; exact congrArg (fun s : Finset (MonicDeg H1) => (s.card : ℝ)) (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    _ ≤ Ctail / (m : ℝ) + 16 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
        refine add_le_add le_rfl ?_
        have hden : ∀ v ∈ V, ∀ r ∈ Finset.Icc 1 (m_box / 2),
            ((((Finset.univ : Finset (MonicDeg H1)).filter (fun G => ∃ P ∈ irredSupp (G.1 + (v₀ + v)), P.natDegree = m_box - r)).card : ℝ) / (2 : ℝ) ^ H1) ≤
            16 / (m : ℝ) := fun v hv r hr => by
          have hrm := Finset.mem_Icc.mp hr
          refine (unif_one_prime_deg_density hH1m (hw v hv) (by omega) (by omega)).trans ?_
          rw [div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) hm_pos]
          have : (m : ℝ) ≤ 16 * ((min ((H1 - (m - (m_box - r))) / 2) (m_box - r - 1) + 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m ≤ 16 * (min ((H1 - (m - (m_box - r))) / 2) (m_box - r - 1) + 1))
          linarith
        calc _ ≤ ∑ _v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2), (16 / (m : ℝ)) * (C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) :=
              Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_right (hden v hv r hr) (by positivity)))
          _ = (V.card : ℝ) * ((16 / (m : ℝ)) * C3fac * ∑ r ∈ Finset.Icc 1 (m_box / 2), (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
              simp_rw [← mul_assoc, ← Finset.mul_sum]; rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (L : ℝ) * ((16 / (m : ℝ)) * C3fac * Ggeom) :=
              mul_le_mul (by exact_mod_cast fibreShifts_card_le h)
                (mul_le_mul_of_nonneg_left (geom_sum_rpow_half_le (6 * L + 2) (m_box / 2)) (by positivity))
                (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
          _ = _ := by ring

/-! ## §2. Shift-Uniform Regime 4 Pointwise & `L¹` Bounds -/

private theorem unif_greedy_4a_target {H0 : ℕ} {S1 : Finset (ZMod 2)[X]}
    (hS1_sum : (H0 + 1) / 2 ≤ ∑ P ∈ S1, P.natDegree) (hall_lt : ∀ P ∈ S1, P.natDegree < (H0 + 1) / 2)
    (h4a : (S1.filter (fun P => H0 / 3 < P.natDegree)).card ≤ 1) :
    ∃ T ⊆ S1, (H0 + 1) / 2 ≤ ∑ P ∈ T, P.natDegree ∧ ∑ P ∈ T, P.natDegree ≤ (H0 + 1) / 2 + H0 / 3 := by
  by_cases hH0 : (H0 + 1) / 2 = 0
  · exact ⟨∅, Finset.empty_subset _, by simp [hH0], by simp⟩
  let Sbig := S1.filter (fun P => H0 / 3 < P.natDegree)
  let Ssm := S1.filter (fun P => P.natDegree ≤ H0 / 3)
  have hpart : ∑ P ∈ S1, P.natDegree = (∑ P ∈ Sbig, P.natDegree) + ∑ P ∈ Ssm, P.natDegree := by
    rw [← Finset.sum_filter_add_sum_filter_not S1 (fun P => H0 / 3 < P.natDegree) Polynomial.natDegree]
    congr 1; exact Finset.sum_congr (by ext P; simp [Ssm]) (fun _ _ => rfl)
  have hbig_le : ∑ P ∈ Sbig, P.natDegree < (H0 + 1) / 2 := by
    change Sbig.card ≤ 1 at h4a
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h4a with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty]
      omega
    · obtain ⟨P, hP⟩ := Finset.card_eq_one.mp h1
      rw [hP, Finset.sum_singleton]
      have hmem : P ∈ Sbig := hP ▸ Finset.mem_singleton_self P
      exact hall_lt P (Finset.mem_filter.mp hmem).1
  have haux : ∀ A : Finset (ZMod 2)[X], A ⊆ Ssm → (H0 + 1) / 2 ≤ (∑ P ∈ Sbig, P.natDegree) + ∑ P ∈ A, P.natDegree →
      ∃ U ⊆ A, (H0 + 1) / 2 ≤ (∑ P ∈ Sbig, P.natDegree) + ∑ P ∈ U, P.natDegree ∧
        (∑ P ∈ Sbig, P.natDegree) + ∑ P ∈ U, P.natDegree ≤ (H0 + 1) / 2 + H0 / 3 := fun A => by
    induction A using Finset.induction_on with
    | empty => intro _ hge; simp at hge; omega
    | insert a s ha ih =>
      intro hsub hge
      by_cases hs : (H0 + 1) / 2 ≤ (∑ P ∈ Sbig, P.natDegree) + ∑ P ∈ s, P.natDegree
      · obtain ⟨U, hUs, h1, h2⟩ := ih ((Finset.subset_insert a s).trans hsub) hs
        exact ⟨U, hUs.trans (Finset.subset_insert a s), h1, h2⟩
      · refine ⟨insert a s, Subset.rfl, hge, ?_⟩
        rw [Finset.sum_insert ha]; have ha_le := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self a s))).2; omega
  obtain ⟨U, hUsm, h1, h2⟩ := haux Ssm Subset.rfl (by omega)
  have hdisj : Disjoint Sbig U := Finset.disjoint_left.mpr (fun P h1' h2' => by
    have := (Finset.mem_filter.mp h1').2; have := (Finset.mem_filter.mp (hUsm h2')).2; omega)
  exact ⟨Sbig ∪ U, Finset.union_subset (Finset.filter_subset _ _) (hUsm.trans (Finset.filter_subset _ _)),
    by rwa [Finset.sum_union hdisj], by rwa [Finset.sum_union hdisj]⟩

private theorem unif_regime4_case4a_pt {L m H1 m_box j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hv₀ : v₀ ∈ fibreShifts h) (hm100 : 100 * L + 100 ≤ m)
    (hH1m : H1 ≤ m) (hmb_lo : 7 * m / 10 ≤ m_box) (hmb_hi : m_box ≤ m + 1) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hj0_ge : 32 * (7 * L + 2) ≤ j₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : L * hstar + L * D₀ ≤ m / 12)
    (hw : ∀ v ∈ fibreShifts h, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ H1)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (G : MonicDeg H1)
    (hn0 : ∀ v ∈ fibreShifts h, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀)
    (hnobad : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h))
    (hall_lt : ∀ P ∈ unifLargePrimes h (G.1 + v₀) j₀, P.natDegree < (m_box + 1) / 2)
    (hS1_sum : (m_box + 1) / 2 ≤ ∑ P ∈ ((irredSupp (sqfreePart (G.1 + v₀ + v₀))).filter (fun P => j₀ < P.natDegree)), P.natDegree)
    (h4a : (((irredSupp (sqfreePart (G.1 + v₀ + v₀))).filter (fun P => j₀ < P.natDegree)).filter (fun P => m_box / 3 < P.natDegree)).card ≤ 1)
    (avg : MonicDeg H1 → ℝ)
    (hvdc : ∀ Sp : UnifAdmissibleSplit h (G.1 + v₀) m_box j₀, avg G ≤ unifSplitVdCRhs Sp) :
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    avg G ≤ (Ctail + 4) / (m : ℝ) := by
  intro Ctail
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  set S1 := (irredSupp (sqfreePart (G.1 + v₀ + v₀))).filter (fun P => j₀ < P.natDegree)
  have hS1_sub : S1 ⊆ unifLargePrimes h (G.1 + v₀) j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  obtain ⟨T, hTS1, hTge, hTle⟩ := unif_greedy_4a_target hS1_sum (fun P hP => hall_lt P (hS1_sub hP)) h4a
  have hTsub : T ⊆ unifLargePrimes h (G.1 + v₀) j₀ := hTS1.trans hS1_sub
  have hM_deg : ∀ v ∈ fibreShifts h, (G.1 + v₀ + v).Monic ∧ (G.1 + v₀ + v).natDegree ≤ m := fun v hv => by
    simpa only [add_assoc] using monicDeg_add_monic_and_degree_le G hH1m (hw v hv)
  let Sp := unif_buildSplitOfTarget h (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2) hnobad (by omega)
    hTsub hTge (by omega) (by omega) (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; omega)
  have hpack := unif_greedyBinPack_bounds hL hm100 hmb_gap hj0_cap hM_deg T
  have hRp := (unifSmallBadMod_props h (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2
  have hTpr : ∀ P ∈ T, Prime P := fun P hP => prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1
  have hQir : irredSupp Sp.Qstar = T := by
    change irredSupp (∏ P ∈ T, P) = T
    have hTm : (∏ Q ∈ T, Q).Monic := Polynomial.monic_prod_of_monic T _ (fun Q hQ => monic_of_ne_zero (hTpr Q hQ).ne_zero)
    ext P; constructor
    · intro hP; have hPr := prime_of_mem_irredSupp hP
      obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod hPr ((dvd_iff_mult_pos hPr hTm.ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
      rwa [prime_dvd_prime_eq hPr (hTpr Q hQT) hPQ]
    · intro hPT; exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos (hTpr P hPT) hTm.ne_zero).mp (Finset.dvd_prod_of_mem _ hPT)))
  have hQdeg : Sp.Qstar.natDegree = ∑ P ∈ T, P.natDegree := by
    change (∏ P ∈ T, P).natDegree = _; exact Polynomial.natDegree_prod_of_monic T _ (fun P hP => monic_of_ne_zero (hTpr P hP).ne_zero)
  have hTj0 : T.card * j₀ ≤ m_box := by
    calc T.card * j₀ = ∑ _P ∈ T, j₀ := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => le_of_lt (Finset.mem_filter.mp (hTS1 hP)).2)
      _ ≤ m_box := by omega
  have hTcard_le_m : T.card ≤ m := by
    have hTdvd : (∏ P ∈ T, P) ∣ G.1 + v₀ + v₀ := (prod_primes_dvd_iff T hTpr _).mpr (fun P hP =>
      (dvd_iff_mult_pos (hTpr P hP) (hM_deg v₀ hv₀).1.ne_zero).mpr
        (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hTS1 hP)).1).1))
    have hdeg := (Polynomial.natDegree_le_of_dvd hTdvd (hM_deg v₀ hv₀).1.ne_zero).trans (hM_deg v₀ hv₀).2
    rw [Polynomial.natDegree_prod_of_monic T _ (fun P hP => monic_of_ne_zero (hTpr P hP).ne_zero)] at hdeg
    have h1 : T.card ≤ ∑ P ∈ T, P.natDegree := by
      calc T.card = ∑ _P ∈ T, 1 := by simp
        _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Nat.one_le_of_lt (Finset.mem_filter.mp (hTS1 hP)).2)
    omega
  have h2m14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h2gap
  have hv := (hvdc Sp).trans (unifSplitVdCRhs_le_of_params_raw hL (by omega) Sp hpack.1 hpack.2 (by rw [hQir]; exact hTcard_le_m)
    (by change m_box / 14 ≤ m_box - 2 * (unifSmallBadMod h (G.1 + v₀) j₀).natDegree; omega) h2j0 h2m14)
  rw [hQir, hQdeg] at hv
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hgap_card : (7 * L + 2) * T.card + m / 20 ≤ m_box - ∑ P ∈ T, P.natDegree := by
    have h1 : 32 * ((7 * L + 2) * T.card) ≤ m_box := by have := Nat.mul_le_mul_right T.card hj0_ge; linarith
    have h2 : (7 * L + 2) * T.card ≤ m_box / 32 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by linarith)
    omega
  set k := 3 * Sp.Bs.length + 1
  have hk_le : k ≤ 6 * L + 1 := by dsimp only [k]; have hBs_le : Sp.Bs.length ≤ 2 * L := hpack.1; omega
  have hmain : (Real.sqrt ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ T.card) *
      (2 : ℝ) ^ (-(((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ))))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ 4 / (m : ℝ) := by
    have h2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    have hbase : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ T.card ≤ (2 : ℝ) ^ ((7 * L + 2) * T.card) :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2L (by positivity)) _).trans_eq
        (by rw [← pow_add, ← pow_mul, show 6 * L + 2 + L = 7 * L + 2 by omega])
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((7 * L + 2) * T.card) := by exact_mod_cast Nat.one_le_two_pow
    have hprod : (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ T.card) *
        (2 : ℝ) ^ (-(((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ))) ≤ 2 * (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) := by
      have hsubI : (((7 * L + 2) * T.card : ℕ) : ℤ) - ((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ) ≤ -((m / 20 : ℕ) : ℤ) := by omega
      calc _ ≤ (2 * (2 : ℝ) ^ ((7 * L + 2) * T.card)) * (2 : ℝ) ^ (-(((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 2 * (2 : ℝ) ^ ((((7 * L + 2) * T.card : ℕ) : ℤ) - ((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) := by
            rw [mul_assoc, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg]
        _ ≤ 2 * (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hsubI) (by norm_num)
    have h2m : 2 * (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) ≤ 2 * (m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      have h2k : 2 * 2 ^ k ≤ 2 ^ (6 * L + 2) + 8 := by
        have h1 : 2 ^ k ≤ 2 ^ (6 * L + 1) := Nat.pow_le_pow_right (by decide) hk_le
        have h2 : 2 * 2 ^ (6 * L + 1) = 2 ^ (6 * L + 2) := by
          calc 2 * 2 ^ (6 * L + 1) = 2 ^ 1 * 2 ^ (6 * L + 1) := by norm_num
            _ = 2 ^ (6 * L + 2) := by rw [← pow_add]; congr 1; omega
        omega
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m))
        (by simpa only [Int.cast_neg, Int.cast_natCast, neg_le_neg_iff] using (Nat.cast_le (α := ℝ)).mpr h2k)
    have hsq_le : Real.sqrt (2 * (m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ))) ≤ 2 * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
      rw [Real.sqrt_mul (by norm_num)]
      have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsm : Real.sqrt ((m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ))) = (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_intCast]; congr 1; push_cast; ring
      rw [hsm]; exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    calc _ ≤ (Real.sqrt (2 * (m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ)))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hprod.trans ((mul_le_mul_of_nonneg_left h2gap (by norm_num)).trans h2m))) (by positivity)
      _ ≤ (2 * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) := Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq_le (by positivity)
      _ = (2 : ℝ) ^ (1 / ((2 ^ k : ℕ) : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
          congr 2; push_cast; field_simp
      _ ≤ 4 / (m : ℝ) := by
          rw [Real.rpow_neg_one, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow)
            _ ≤ 4 := by norm_num
  rw [add_div]; linarith only [hv, hmain]

set_option maxHeartbeats 350000 in
private theorem unif_regime4_pt {L m H1 m_box j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hv₀ : v₀ ∈ fibreShifts h) (hm100 : 100 * L + 100 ≤ m)
    (hH1m : H1 ≤ m) (hH1_lo : 8 * m / 10 ≤ H1)
    (hmb_lo : 7 * m / 10 ≤ m_box) (hmb_hi : m_box ≤ m + 1) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hj0_ge : 32 * (7 * L + 2) ≤ j₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : L * hstar + L * D₀ ≤ m / 12)
    (hw : ∀ v ∈ fibreShifts h, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ H1)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (G : MonicDeg H1)
    (hn0 : ∀ v ∈ fibreShifts h, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀)
    (hnobad : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h))
    (hn4bi : ¬ (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₀), ∃ P₂ ∈ irredSupp (G.1 + v₀ + v₀),
      P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
      P₁.natDegree < (m_box + 1) / 2 ∧ P₂.natDegree < (m_box + 1) / 2 ∧ m_box ≤ P₁.natDegree + P₂.natDegree))
    (hall_lt : ∀ P ∈ unifLargePrimes h (G.1 + v₀) j₀, P.natDegree < (m_box + 1) / 2)
    (avg : MonicDeg H1 → ℝ)
    (hvdc : ∀ Sp : UnifAdmissibleSplit h (G.1 + v₀) m_box j₀, avg G ≤ unifSplitVdCRhs Sp) :
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    avg G ≤ (Ctail + 4) / (m : ℝ) +
      ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
        if ∃ P₁ ∈ irredSupp (G.1 + (v₀ + v₀)), ∃ P₂ ∈ irredSupp (G.1 + (v₀ + v₀)),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 := by
  intro Ctail C4bfac
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  have h2m14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) :=
    (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h2gap
  have hM_deg : ∀ v ∈ fibreShifts h, (G.1 + v₀ + v).Monic ∧ (G.1 + v₀ + v).natDegree ≤ m := fun v hv => by
    simpa only [add_assoc] using monicDeg_add_monic_and_degree_le G hH1m (hw v hv)
  have hM0_eq : G.1 + v₀ + v₀ = G.1 := by rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
  set S1 := (irredSupp (sqfreePart (G.1 + v₀ + v₀))).filter (fun P => j₀ < P.natDegree)
  have hS1_sub : S1 ⊆ unifLargePrimes h (G.1 + v₀) j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  have hS1_sum : (m_box + 1) / 2 ≤ ∑ P ∈ S1, P.natDegree := by
    set Ssf := irredSupp (sqfreePart (G.1 + v₀ + v₀))
    have hsf_deg : (sqfreePart (G.1 + v₀ + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      conv_lhs => rw [sqfreePart_eq_prod_irredSupp_aux]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun P hP => monic_of_ne_zero (prime_of_mem_irredSupp hP).ne_zero)
    have hfac : H1 = (sqfreePart (G.1 + v₀ + v₀)).natDegree + (sqfullPart (G.1 + v₀ + v₀)).natDegree := by
      have hGdeg : (G.1 + v₀ + v₀).natDegree = H1 := by rw [hM0_eq, G.2.2]
      refine hGdeg.symm.trans ?_
      conv_lhs => rw [eq_sqfreePart_mul_sqfullPart (hM_deg v₀ hv₀).1.ne_zero]
      exact Polynomial.natDegree_mul (sqfreePart_ne_zero _) (sqfullPart_ne_zero _)
    have hrest : (∑ P ∈ Ssf \ S1, P.natDegree) ≤ D₀ := by
      have heq : Ssf \ S1 = Ssf.filter (fun P => P.natDegree ≤ j₀) := by
        ext P
        by_cases hP : P ∈ Ssf <;> simp [S1, ← show Ssf = irredSupp (sqfreePart (G.1 + v₀ + v₀)) from rfl, hP]
      rw [heq]
      have hsm_d : (j0SmoothSqf j₀ (G.1 + v₀ + v₀)).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree :=
        Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
      rw [← hsm_d]; exact (hn0 v₀ hv₀).2
    have hpart := Finset.sum_sdiff (show S1 ⊆ Ssf from Finset.filter_subset _ Ssf) (f := Polynomial.natDegree)
    have hsqf := (hn0 v₀ hv₀).1; have h1L : hstar + D₀ ≤ m / 12 := by nlinarith
    omega
  by_cases h4a : (S1.filter (fun P => m_box / 3 < P.natDegree)).card ≤ 1
  · have hbd := unif_regime4_case4a_pt hL hv₀ hm100 hH1m hmb_lo hmb_hi hmb_gap hj0_ge hj0_cap hR_sum hw h2j0 h2gap G hn0 hnobad hall_lt hS1_sum h4a avg hvdc
    have hnn : 0 ≤ ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
        if ∃ P₁ ∈ irredSupp (G.1 + (v₀ + v₀)), ∃ P₂ ∈ irredSupp (G.1 + (v₀ + v₀)),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    linarith only [hbd, hnn]
  · push Not at h4a
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp h4a
    have hP1m := Finset.mem_filter.mp hP₁; have hP2m := Finset.mem_filter.mp hP₂
    have hP1ir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP1m.1).1).1
    have hP2ir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP2m.1).1).1
    have hP1lt := hall_lt P₁ (hS1_sub hP1m.1); have hP2lt := hall_lt P₂ (hS1_sub hP2m.1)
    have hP1lo : m_box / 3 < P₁.natDegree := hP1m.2
    have hP2lo : m_box / 3 < P₂.natDegree := hP2m.2
    have hsum_lt : P₁.natDegree + P₂.natDegree < m_box := by
      by_contra hge; push Not at hge
      exact hn4bi ⟨P₁, hP1ir, P₂, hP2ir, hne, by omega, by omega, hP1lt, hP2lt, hge⟩
    let Sp := unif_buildSplitOfTarget h (m_box := m_box) (j₀ := j₀) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2) hnobad (by omega)
      (T := {P₁, P₂})
      (fun P hP => (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ hS1_sub hP1m.1) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hS1_sub hP2m.1))
      (by rw [Finset.sum_pair hne]; omega) (by rw [Finset.sum_pair hne]; exact hsum_lt)
      (by rw [Finset.sum_pair hne]; omega) (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; omega)
    have hpack := unif_greedyBinPack_bounds hL hm100 hmb_gap hj0_cap hM_deg {P₁, P₂}
    have hRp := (unifSmallBadMod_props h (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2
    have hP1p := prime_of_mem_irredSupp hP1ir; have hP2p := prime_of_mem_irredSupp hP2ir
    have hQdeg : Sp.Qstar.natDegree = P₁.natDegree + P₂.natDegree := by
      change (∏ P ∈ ({P₁, P₂} : Finset _), P).natDegree = _
      rw [Finset.prod_pair hne, Polynomial.natDegree_mul hP1p.ne_zero hP2p.ne_zero]
    have hQ2 : (irredSupp Sp.Qstar).card = 2 := by
      change (irredSupp (∏ P ∈ ({P₁, P₂} : Finset _), P)).card = 2
      rw [irredSupp_prod_primes_aux {P₁, P₂} (fun P hP => (Finset.mem_insert.mp hP).elim
        (fun h1 => h1 ▸ hP1p) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hP2p)), Finset.card_pair hne]
    have hv := (hvdc Sp).trans (unifSplitVdCRhs_le_of_params hL (by omega) Sp hpack.1 hpack.2 (by omega)
      (by change m_box / 14 ≤ m_box - 2 * (unifSmallBadMod h (G.1 + v₀) j₀).natDegree; omega) h2j0 h2m14)
    rw [hQ2, hQdeg] at hv
    set r := m_box - (P₁.natDegree + P₂.natDegree)
    have hr_low : 1 ≤ r := by dsimp only [r]; omega
    have hr_high : r ≤ m_box / 2 := by dsimp only [r]; omega
    have hr_sum : m_box - r = P₁.natDegree + P₂.natDegree := by dsimp only [r]; omega
    have hterm1 := Finset.single_le_sum (s := Finset.Icc (m_box / 3) (m_box - r - m_box / 3)) (a := P₁.natDegree) (f := fun p₁ =>
        if ∃ Q₁ ∈ irredSupp (G.1 + (v₀ + v₀)), ∃ Q₂ ∈ irredSupp (G.1 + (v₀ + v₀)),
            Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = m_box - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [ite_eq_left ⟨P₁, by rwa [← add_assoc], P₂, by rwa [← add_assoc], hne, rfl, by omega⟩] at hterm1
    have hterm2 := hterm1.trans (Finset.single_le_sum (s := Finset.Icc 1 (m_box / 2)) (a := r) (f := fun r' =>
        ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r' - m_box / 3),
          if ∃ Q₁ ∈ irredSupp (G.1 + (v₀ + v₀)), ∃ Q₂ ∈ irredSupp (G.1 + (v₀ + v₀)),
              Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = m_box - r' - p₁
          then C4bfac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    rw [add_div]; linarith only [hv, hterm2, show (0 : ℝ) ≤ 4 / (m : ℝ) by positivity]

theorem unif_regime4_L1 {L m H1 m_box j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hv₀ : v₀ ∈ fibreShifts h) (hm100 : 100 * L + 100 ≤ m)
    (hH1m : H1 ≤ m) (hH1_lo : 8 * m / 10 ≤ H1)
    (hmb_lo : 7 * m / 10 ≤ m_box) (hmb_hi : m_box ≤ m + 1) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10)
    (hj0_ge : 32 * (7 * L + 2) ≤ j₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : L * hstar + L * D₀ ≤ m / 12)
    (hw : ∀ v ∈ fibreShifts h, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ H1)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (avg : MonicDeg H1 → ℝ)
    (hvdc : ∀ G : MonicDeg H1, ∀ Sp : UnifAdmissibleSplit h (G.1 + v₀) m_box j₀, avg G ≤ unifSplitVdCRhs Sp) :
    let V := fibreShifts h
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let R4 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      (∀ v ∈ V, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀) ∧
      (∀ v ∈ V, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h)) ∧
      ¬ (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₀), ∃ P₂ ∈ irredSupp (G.1 + v₀ + v₀),
          P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
          P₁.natDegree < (m_box + 1) / 2 ∧ P₂.natDegree < (m_box + 1) / 2 ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
      ∀ P ∈ unifLargePrimes h (G.1 + v₀) j₀, P.natDegree < (m_box + 1) / 2)
    (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R4, avg G ≤ (Ctail + 4) / (m : ℝ) + 40 * C4bfac * Ggeom / (m : ℝ) := by
  intro V Ctail C4bfac Ggeom R4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  calc (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R4, avg G
      ≤ (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R4, ((Ctail + 4) / (m : ℝ) +
          ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
            if ∃ P₁ ∈ irredSupp (G.1 + (v₀ + v₀)), ∃ P₂ ∈ irredSupp (G.1 + (v₀ + v₀)),
                P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
            then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun G hG => by
          have hm : (∀ v ∈ V, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀) ∧
              (∀ v ∈ V, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h)) ∧
              ¬ (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₀), ∃ P₂ ∈ irredSupp (G.1 + v₀ + v₀),
                  P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
                  P₁.natDegree < (m_box + 1) / 2 ∧ P₂.natDegree < (m_box + 1) / 2 ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
              ∀ P ∈ unifLargePrimes h (G.1 + v₀) j₀, P.natDegree < (m_box + 1) / 2 := by
            simpa only [R4, Finset.mem_filter, Finset.mem_univ, true_and] using hG
          exact unif_regime4_pt hL hv₀ hm100 hH1m hH1_lo hmb_lo hmb_hi hmb_gap hj0_ge hj0_cap hR_sum hw h2j0 h2gap
            G hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 avg (hvdc G))) (by positivity)
    _ ≤ (Ctail + 4) / (m : ℝ) + ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
          ((((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
            ∃ P₁ ∈ irredSupp (G.1 + (v₀ + v₀)), ∃ P₂ ∈ irredSupp (G.1 + (v₀ + v₀)),
              P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁)).card : ℝ) / (2 : ℝ) ^ H1) *
          (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hcard : R4.card ≤ 2 ^ H1 := (Finset.card_le_univ R4).trans_eq (card_monic_deg_zmod2 H1)
          have hle1 : (1 / (2 : ℝ) ^ H1) * (R4.card : ℝ) ≤ 1 := by rw [one_div_mul_eq_div, div_le_one (by positivity)]; exact_mod_cast hcard
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R4, _ ≤ (1 / (2 : ℝ) ^ H1) * ∑ G : MonicDeg H1, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R4)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun p₁ _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_eq_div]
                congr 2; exact congrArg (fun s : Finset (MonicDeg H1) => (s.card : ℝ)) (by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    _ ≤ (Ctail + 4) / (m : ℝ) + 40 * C4bfac * Ggeom / (m : ℝ) := by
        refine add_le_add le_rfl ?_
        have hinner : ∀ r ∈ Finset.Icc 1 (m_box / 2),
            (∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
              ((((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
                ∃ P₁ ∈ irredSupp (G.1 + (v₀ + v₀)), ∃ P₂ ∈ irredSupp (G.1 + (v₀ + v₀)),
                  P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁)).card : ℝ) / (2 : ℝ) ^ H1) *
              (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))) ≤
            (40 / (m : ℝ)) * (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := fun r hr => by
          have hrm := Finset.mem_Icc.mp hr; rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hgap3 : 3 * (m - m_box) ≤ m / 10 :=
            (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hmb_gap
          calc _ ≤ ∑ _p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3), 80 / (m : ℝ) ^ 2 := Finset.sum_le_sum (fun p₁ hp₁ => by
                have hm1 := Finset.mem_Icc.mp hp₁
                have hp1 : 2 ≤ p₁ := by omega
                refine (unif_two_prime_deg_density hH1m (hw v₀ hv₀) hp1 (by omega) (by omega)).trans ?_
                have hp1R : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 0 < p₁)
                rw [div_le_div_iff₀ (by positivity) (pow_pos hm_pos 2)]
                have h1' : (m : ℝ) ≤ 4 * (p₁ : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * p₁)
                have h2' : (m : ℝ) ≤ 20 * ((min ((H1 - (m - (m_box - r - p₁))) / 2) (m_box - r - p₁ - 1) + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (by omega : m ≤ 20 * (min ((H1 - (m - (m_box - r - p₁))) / 2) (m_box - r - p₁ - 1) + 1))
                nlinarith only [mul_le_mul h1' h2' hm_pos.le (by positivity)])
            _ = (((Finset.Icc (m_box / 3) (m_box - r - m_box / 3)).card : ℕ) : ℝ) * (80 / (m : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((m : ℝ) / 2) * (80 / (m : ℝ) ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), Nat.card_Icc]
                exact_mod_cast (by omega : (m_box - r - m_box / 3 + 1 - m_box / 3) * 2 ≤ m)
            _ = 40 / (m : ℝ) := by field_simp [hm_pos.ne']; norm_num
        calc _ ≤ ∑ r ∈ Finset.Icc 1 (m_box / 2), (40 / (m : ℝ)) * (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := Finset.sum_le_sum hinner
          _ = (40 / (m : ℝ)) * C4bfac * ∑ r ∈ Finset.Icc 1 (m_box / 2), (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by simp_rw [← mul_assoc, ← Finset.mul_sum]
          _ ≤ (40 / (m : ℝ)) * C4bfac * Ggeom := mul_le_mul_of_nonneg_left (geom_sum_rpow_half_le (6 * L + 2) (m_box / 2)) (by positivity)
          _ = _ := by ring

/-! ## §3. Shift-Independent Parameter Existence & Unified Slice `L¹` Assembly -/

private theorem unif_params_log6_bound {L m Cj j₀ : ℕ} (hm1000 : 100 * L + 1000 ≤ m)
    (hCj : 1 ≤ Cj) (hj0_le_R : (j₀ : ℝ) ≤ 4 * (Cj : ℝ) * Real.log (m : ℝ))
    (hlog_m_ge : (1 : ℝ) ≤ Real.log (m : ℝ))
    (hpow_m : (1600000 * ((L + 1 : ℕ) : ℝ) ^ 4 * ((Cj : ℕ) : ℝ) ^ 3 + 100) * (Real.log (m : ℝ)) ^ 12 ≤ (m : ℝ)) :
    ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlogm : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ≤ 4 * Real.log (m : ℝ) := by
    have h1 : (2 : ℝ) ^ Nat.log 2 (m + 2) ≤ (m + 2 : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m + 2 ≠ 0)
    have h2 : (Nat.log 2 (m + 2) : ℝ) * Real.log 2 ≤ Real.log (m + 2 : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    have h3 : Real.log (m + 2 : ℝ) ≤ Real.log (m : ℝ) + Real.log 2 := by
      have hle : (m + 2 : ℝ) ≤ (m : ℝ) * 2 := by linarith
      calc Real.log (m + 2 : ℝ) ≤ Real.log ((m : ℝ) * 2) := Real.log_le_log (by positivity) hle
        _ = Real.log (m : ℝ) + Real.log 2 := Real.log_mul hm_pos.ne' (by norm_num)
    have h4 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h5 : (Nat.log 2 (m + 2) : ℝ) ≤ 2 * Real.log (m : ℝ) + 1 := by
      by_cases hsmall : (Nat.log 2 (m + 2) : ℝ) ≤ 1
      · linarith
      · have hmul := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ (Nat.log 2 (m + 2) : ℝ) - 1)
        linarith
    push_cast
    linarith
  have hC1 : (1 : ℝ) ≤ (Cj : ℝ) := by exact_mod_cast hCj
  have hj1 : ((j₀ + 1 : ℕ) : ℝ) ≤ 5 * (Cj : ℝ) * Real.log (m : ℝ) := by push_cast; nlinarith
  have hpow8 : (Real.log (m : ℝ)) ^ 8 ≤ (Real.log (m : ℝ)) ^ 12 := pow_le_pow_right₀ hlog_m_ge (by omega)
  have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast Nat.one_le_pow 4 (L + 1) (Nat.succ_pos L)
  have hprod : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤
      102400 * (Cj : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 8 := by
    have h6 : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 ≤ (4 * Real.log (m : ℝ)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlogm 6
    have h2' : ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (5 * (Cj : ℝ) * Real.log (m : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hj1 2
    exact (mul_le_mul h6 h2' (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hcoef : 102400 * (Cj : ℝ) ^ 2 ≤ 1600000 * ((L + 1 : ℕ) : ℝ) ^ 4 * ((Cj : ℕ) : ℝ) ^ 3 + 100 := by
    have : (Cj : ℝ) ^ 2 ≤ (Cj : ℝ) ^ 3 := by nlinarith
    nlinarith
  exact hprod.trans ((mul_le_mul hcoef hpow8 (by positivity) (by positivity)).trans hpow_m)

private theorem exists_mul_log_pow_le_nat (c : ℝ) (k : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, c * Real.log (m : ℝ) ^ k ≤ (m : ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := k)).const_mul_left c
  have he := (Asymptotics.isLittleO_iff.mp h) (by norm_num : (0 : ℝ) < 1)
  have hev := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually he
  refine Filter.eventually_atTop.mp (hev.mono (fun m hm => ?_))
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m), one_mul, id_eq] using
    (le_abs_self (c * Real.log (m : ℝ) ^ k)).trans hm

private theorem le_power_of_log_le {m : ℝ} {lg : ℕ} (hm : 0 < m)
    (hlg : Real.log m / Real.log 2 ≤ (lg : ℝ)) : m ≤ (2 : ℝ) ^ lg := by
  rw [← Real.rpow_natCast, ← Real.log_le_log_iff hm (Real.rpow_pos_of_pos (by norm_num) _), Real.log_rpow (by norm_num)]
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hlg

private theorem neg_power_le_reciprocal {m : ℝ} {lg : ℕ} (hm : 0 < m) (hle : m ≤ (2 : ℝ) ^ lg) :
    (2 : ℝ) ^ (-(lg : ℤ)) ≤ 1 / m := by
  rw [_root_.zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ hm hle

private theorem add_le_eight_tenths_of_caps {L m hstar D₀ j₀ : ℕ} (hL : 1 ≤ L)
    (hRD : L * hstar + L * D₀ ≤ m / 20) (hj : j₀ ≤ m / 20) : D₀ + j₀ ≤ 8 * m / 10 := by
  have hD0_le : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
  omega

private theorem ceil_log_bounds {m : ℝ} (hlog : 1 ≤ Real.log m) :
    let lg := Nat.ceil (Real.log m / Real.log 2) + 1
    Real.log m / Real.log 2 ≤ (lg : ℝ) ∧ (lg : ℝ) ≤ 4 * Real.log m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 ≤ Real.log m / Real.log 2 := div_nonneg (by linarith) hlog2.le
  have hceil := Nat.le_ceil (Real.log m / Real.log 2)
  have hceil_lt := Nat.ceil_lt_add_one hpos
  have hdiv : Real.log m / Real.log 2 ≤ 2 * Real.log m := by
    rw [div_le_iff₀ hlog2]
    nlinarith only [hlog, Real.log_two_gt_d9]
  dsimp only
  push_cast
  exact ⟨by linarith only [hceil], by linarith only [hceil_lt, hdiv, hlog]⟩

set_option maxHeartbeats 400000 in
theorem unif_exists_large_m_params (L : ℕ) (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 * L + 1000 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      ∃ j₀ hstar D₀ : ℕ,
        32 * (7 * L + 2) ≤ j₀ ∧ (2 * L + 1) * j₀ ≤ m / 20 ∧
        4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1) ≤ hstar ∧
        D₀ + j₀ ≤ 8 * m / 10 ∧ j₀ ≤ D₀ ∧ L * hstar + L * D₀ ≤ m / 20 ∧
        (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) ∧
        2 * (L : ℝ) ^ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ 1 / (m : ℝ) ∧
        (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) ≤ 1 / (m : ℝ) ∧
        (2 : ℝ) ^ (-(((8 * m / 10) / 4 : ℕ) : ℤ)) ≤ 1 / (m : ℝ) ∧
        (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) ≤ 1 / (m : ℝ) ∧
        (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) ∧
        ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ) := by
  set E₀ : ℕ := 2 ^ (6 * L + 2) + 10
  set Cj : ℕ := 32 * (7 * L + 2) + E₀ + 10
  obtain ⟨M₁, hM₁⟩ := exists_mul_log_pow_le_nat (1600000 * ((L + 1 : ℕ) : ℝ) ^ 4 * ((Cj : ℕ) : ℝ) ^ 3 + 100) 12
  set M₀ : ℕ := max (max (100 * L + 1000) (2 * L ^ 4 + 100)) M₁
  refine ⟨M₀, le_trans (le_max_left _ _) (le_max_left _ _), fun m hm => ?_⟩
  have hm1000 : 100 * L + 1000 ≤ m := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hm
  have hmL4 : 2 * L ^ 4 + 100 ≤ m := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hm
  have hmM1 : M₁ ≤ m := (le_max_right _ _).trans hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_m_ge : (1 : ℝ) ≤ Real.log (m : ℝ) := by
    have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 3 ≤ m)
    have : Real.exp 1 ≤ (m : ℝ) := Real.exp_one_lt_three.le.trans h3
    rwa [Real.le_log_iff_exp_le hm_pos]
  set lg2 : ℕ := Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1
  obtain ⟨hlg2_ge, hlg2_small⟩ := ceil_log_bounds hlog_m_ge
  have hpow_m := hM₁ m hmM1
  set j₀ : ℕ := Cj * lg2
  set hstar : ℕ := 4 * lg2
  set D₀ : ℕ := 12 * j₀ * (j₀ + 4)
  have hj0_le_R : (j₀ : ℝ) ≤ 4 * (Cj : ℝ) * Real.log (m : ℝ) := by
    dsimp only [j₀]; push_cast; nlinarith [hlg2_small, show (0 : ℝ) ≤ (Cj : ℝ) by positivity]
  have hCjN : 1 ≤ Cj := (by decide : 1 ≤ 10).trans (Nat.le_add_left 10 _)
  have hCN : E₀ ≤ Cj := (Nat.le_add_left E₀ _).trans (Nat.le_add_right _ 10)
  have hlN : 1 ≤ lg2 := Nat.succ_le_succ (Nat.zero_le _)
  have hjN : Cj ≤ j₀ := Nat.le_mul_of_pos_right _ hlN
  have hj1 : 1 ≤ j₀ := hCjN.trans hjN
  let X : ℝ := (L : ℝ) + 1
  let J : ℝ := (Cj : ℝ)
  let A : ℝ := Real.log (m : ℝ)
  let C : ℝ := 1600000 * X ^ 4 * J ^ 3 + 100
  have hX : 1 ≤ X := by dsimp only [X]; linarith [Nat.cast_nonneg (α := ℝ) L]
  have hJ : 1 ≤ J := by dsimp only [J]; exact_mod_cast hCjN
  have hA : 1 ≤ A := hlog_m_ge
  have hX4 : X ≤ X ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hX (by decide : 1 ≤ 4)
  have hJ3 : J ≤ J ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hJ (by decide : 1 ≤ 3)
  have hJ23 : J ^ 2 ≤ J ^ 3 := pow_le_pow_right₀ hJ (by decide)
  have hA12 : A ≤ A ^ 12 := by simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 12)
  have hA212 : A ^ 2 ≤ A ^ 12 := pow_le_pow_right₀ hA (by decide)
  have hbound : C * A ^ 12 ≤ (m : ℝ) := by
    dsimp only [C, X, J, A]
    push_cast at hpow_m
    exact hpow_m
  have hj0_cap : (2 * L + 1) * j₀ ≤ m / 20 := by
    have hLX : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * X := by dsimp only [X]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) L]
    have hmult : ((2 * L + 1 : ℕ) : ℝ) * (j₀ : ℝ) ≤ (3 * X) * (4 * J * A) :=
      mul_le_mul hLX hj0_le_R (by positivity) (by dsimp only [X]; positivity)
    have hcoef : 240 * X * J ≤ C := by
      have h := mul_le_mul hX4 hJ3 (by linarith : 0 ≤ J) (by positivity : 0 ≤ X ^ 4)
      dsimp only [C]
      nlinarith only [h, show 0 ≤ X ^ 4 * J ^ 3 by positivity]
    have htotal : 20 * ((2 * L + 1 : ℕ) : ℝ) * (j₀ : ℝ) ≤ (m : ℝ) := calc
      _ ≤ (240 * X * J) * A := by nlinarith only [hmult]
      _ ≤ C * A ^ 12 := mul_le_mul hcoef hA12 (by linarith) (by dsimp only [C]; positivity)
      _ ≤ _ := hbound
    have hn : 20 * (2 * L + 1) * j₀ ≤ m := by exact_mod_cast htotal
    rw [mul_assoc] at hn
    omega
  have hRD_cap : L * hstar + L * D₀ ≤ m / 20 := by
    have hjR : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj1
    have hD : (D₀ : ℝ) ≤ 60 * (j₀ : ℝ) ^ 2 := by
      dsimp only [D₀]
      push_cast
      nlinarith only [mul_nonneg (by positivity : (0 : ℝ) ≤ j₀) (sub_nonneg.mpr hjR)]
    have hh : (hstar : ℝ) ≤ 16 * A := by dsimp only [hstar, A]; push_cast; linarith only [hlg2_small]
    have hjsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) j₀) hj0_le_R 2
    have hA2 : A ≤ A ^ 2 := by simpa only [pow_one] using pow_le_pow_right₀ hA (by decide : 1 ≤ 2)
    have hunit : 1 ≤ J ^ 2 := one_le_pow₀ hJ
    have hsmall : (hstar : ℝ) + (D₀ : ℝ) ≤ 1000 * J ^ 2 * A ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hunit (sq_nonneg A)
      dsimp only [J, A] at hA2 hmul ⊢
      nlinarith only [hD, hh, hjsq, hA2, hmul, show (0 : ℝ) ≤ (Cj : ℝ) ^ 2 * (Real.log (m : ℝ)) ^ 2 by positivity]
    have hsub := mul_le_mul (show (L : ℝ) ≤ X by dsimp only [X]; linarith) hsmall
      (by positivity : 0 ≤ (hstar : ℝ) + (D₀ : ℝ)) (by dsimp only [X]; positivity)
    have hcoef : 20000 * X * J ^ 2 ≤ C := by
      have h := mul_le_mul hX4 hJ23 (sq_nonneg J) (by positivity : 0 ≤ X ^ 4)
      dsimp only [C]
      nlinarith only [h, show 0 ≤ X ^ 4 * J ^ 3 by positivity]
    have htotal : 20 * ((L : ℝ) * (hstar : ℝ) + (L : ℝ) * (D₀ : ℝ)) ≤ (m : ℝ) := calc
      _ ≤ (20000 * X * J ^ 2) * A ^ 2 := by nlinarith only [hsub]
      _ ≤ C * A ^ 12 := mul_le_mul hcoef hA212 (sq_nonneg A) (by dsimp only [C]; positivity)
      _ ≤ _ := hbound
    have hn : 20 * (L * hstar + L * D₀) ≤ m := by exact_mod_cast htotal
    omega
  have hm_base := le_power_of_log_le hm_pos hlg2_ge
  have hlg_inv := neg_power_le_reciprocal hm_pos hm_base
  have h2pow_E : ∀ k : ℕ, E₀ * lg2 ≤ k → (2 : ℝ) ^ (-(k : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) := fun k hk => by
    have h1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-((E₀ * lg2 : ℕ) : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine h1.trans ?_
    have h2 : (m : ℝ) ^ E₀ ≤ (2 : ℝ) ^ (E₀ * lg2) := by
      rw [Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ hm_pos.le hm_base E₀
    have h3 : (2 : ℝ) ^ (-((E₀ * lg2 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
      rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos hm_pos E₀) h2
    exact h3.trans (zpow_le_zpow_right₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by dsimp only [E₀]; omega))
  have h2j0_bd : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) :=
    h2pow_E j₀ (Nat.mul_le_mul_right lg2 hCN)
  have hjm : j₀ ≤ m / 20 := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * L + 1)).trans hj0_cap
  have h2m20_bd := h2pow_E (m / 20) ((Nat.mul_le_mul_right lg2 hCN).trans hjm)
  have hj_lower : 32 * (7 * L + 2) ≤ j₀ :=
    (Nat.le_add_right _ E₀).trans ((Nat.le_add_right _ 10).trans hjN)
  refine ⟨j₀, hstar, D₀, hj_lower, hj0_cap, le_rfl,
    ?_, ?_, hRD_cap, h2j0_bd, ?_, ?_, ?_, ?_, h2m20_bd, ?_⟩
  · exact add_le_eight_tenths_of_caps hL hRD_cap hjm
  · exact (Nat.le_mul_of_pos_left j₀ (by decide : 0 < 12)).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < j₀ + 4))
  · have hm3 : (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(3 : ℤ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by push_cast; linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 2) by exact_mod_cast Nat.one_le_two_pow])
    have hL4m : 2 * (L : ℝ) ^ 4 * ((m : ℝ) + 1) ≤ (m : ℝ) ^ 2 := by
      have h1 : 2 * (L : ℝ) ^ 4 + 100 ≤ (m : ℝ) := by exact_mod_cast hmL4
      have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (m : ℝ) + 1 by positivity)
      nlinarith
    calc 2 * (L : ℝ) ^ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (-(j₀ : ℤ))
        ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ (-(3 : ℤ)) := mul_le_mul hL4m (h2j0_bd.trans hm3) (by positivity) (by positivity)
      _ = 1 / (m : ℝ) := by rw [← zpow_natCast (m : ℝ) 2, ← zpow_add₀ hm_pos.ne']; norm_num
  · have hge : lg2 ≤ hstar / 2 := by dsimp only [hstar]; omega
    have h1 : (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(lg2 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact h1.trans hlg_inv
  · have hge : lg2 ≤ (8 * m / 10) / 4 := by

      have : lg2 ≤ L * hstar := by dsimp only [hstar]; nlinarith
      omega
    have h1 : (2 : ℝ) ^ (-(((8 * m / 10) / 4 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(lg2 : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact h1.trans hlg_inv
  · have hj0_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (show 0 < j₀ from hj1)
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : ((2 : ℝ) * (j₀ : ℝ) + 10) + -((D₀ : ℝ) / (2 * (j₀ : ℝ))) ≤ -(lg2 : ℝ) := by
      have hD : (D₀ : ℝ) / (2 * (j₀ : ℝ)) = 6 * ((j₀ : ℝ) + 4) := by dsimp only [D₀]; push_cast; field_simp; ring
      have hlg : (lg2 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast (show lg2 ≤ j₀ from Nat.le_mul_of_pos_left _ hCjN)
      rw [hD]; linarith
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans ?_
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
    exact inv_anti₀ hm_pos hm_base
  · exact unif_params_log6_bound hm1000 hCjN hj0_le_R hlog_m_ge hpow_m

private theorem unif_regime2_density_slice {L m H1 m_box K j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hK1 : 1 ≤ K) (hKm : 20 * K ≤ m)
    (hH1m : H1 ≤ m) (hH1_lo : 8 * m / 10 ≤ H1) (hmb_lo : 7 * m / 10 ≤ m_box) (hgapK : m - m_box ≤ 2 * K)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hw : ∀ v ∈ fibreShifts h, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ H1)
    (hlog6 : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ)) :
    let V := fibreShifts h
    let U2 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
      ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (G.1 + v₀ + v₂), m_box - j₀ ≤ P₂.natDegree))
    (U2.card : ℝ) / (2 : ℝ) ^ H1 ≤ 28311552 * Real.exp 3 * (L : ℝ) ^ 2 * ((K : ℝ) ^ 2 / (m : ℝ)) := by
  intro V U2
  set Bcap := m - (m_box - j₀)
  have hj0_lin : 3 * j₀ ≤ m / 20 := (Nat.mul_le_mul_right _ (by omega : 3 ≤ 2 * L + 1)).trans hj0_cap
  have hBcap_le : Bcap ≤ 2 * K + j₀ := by dsimp only [Bcap]; omega
  have hcov2 : U2 ⊆ ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
      (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
        (∃ P₁ ∈ irredSupp (G.1 + (v₀ + p.1)), m - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (G.1 + (v₀ + p.2)), m - Bcap ≤ P₂.natDegree))) := fun G hG => by
    obtain ⟨v₁, hv1, v₂, hv2, hne, ⟨P₁, h1, hd1⟩, ⟨P₂, h2, hd2⟩⟩ : ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (G.1 + v₀ + v₂), m_box - j₀ ≤ P₂.natDegree) := by
      simpa only [U2, Finset.mem_filter, Finset.mem_univ, true_and] using hG
    rw [add_assoc] at h1 h2
    exact Finset.mem_biUnion.mpr ⟨(v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1, hv2⟩, hne⟩,
      by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨⟨P₁, h1, by dsimp only [Bcap]; omega⟩, ⟨P₂, h2, by dsimp only [Bcap]; omega⟩⟩⟩
  have hsum2 : (U2.card : ℝ) / (2 : ℝ) ^ H1 ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      ((((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
        (∃ P₁ ∈ irredSupp (G.1 + (v₀ + p.1)), m - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (G.1 + (v₀ + p.2)), m - Bcap ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ H1) := by
    rw [← Finset.sum_div]
    have hnat := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hcov2).trans Finset.card_biUnion_le)
    rw [Nat.cast_sum] at hnat
    refine div_le_div_of_nonneg_right (hnat.trans_eq ?_) (by positivity)
    refine Finset.sum_congr rfl (fun p _ => ?_)
    congr 1
    congr 1
    ext G
    simp only [Finset.mem_filter]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hBsq : ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (K : ℝ) ^ 2 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 := by
    have hj1 : (1 : ℝ) ≤ ((j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j₀
    have h1 : ((Bcap + 1 : ℕ) : ℝ) ≤ 4 * (K : ℝ) * ((j₀ + 1 : ℕ) : ℝ) := by
      have : ((Bcap + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) + ((j₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Bcap + 1 ≤ 2 * K + (j₀ + 1))
      nlinarith
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq (by ring)
  have hden2 : (m : ℝ) ^ 2 / 256 ≤ (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
    have : (m : ℝ) / 16 ≤ (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]; exact_mod_cast (by omega : m ≤ ((H1 - 2 * Bcap) / 4 - 1) * 16)
    nlinarith
  have hper : ∀ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      ((((Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
        (∃ P₁ ∈ irredSupp (G.1 + (v₀ + p.1)), m - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (G.1 + (v₀ + p.2)), m - Bcap ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ H1) ≤
      28311552 * Real.exp 3 * ((K : ℝ) ^ 2 / (m : ℝ)) := fun p hp => by
    have hm' := Finset.mem_filter.mp hp; have hpr := Finset.mem_product.mp hm'.1
    have hne' : v₀ + p.1 ≠ v₀ + p.2 := fun heq => hm'.2 (add_left_cancel heq)
    refine (unif_regime2_pair_density hne' hH1m (hw p.1 hpr.1) (hw p.2 hpr.2) (by omega)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast pow_pos (by omega : 0 < (H1 - 2 * Bcap) / 4 - 1) 2) hm_pos]
    have hnum : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 * ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ 16 * (K : ℝ) ^ 2 * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hBsq (by positivity : (0 : ℝ) ≤ ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6)
      have h2 := mul_le_mul_of_nonneg_left hlog6 (show (0 : ℝ) ≤ 16 * (K : ℝ) ^ 2 by positivity)
      linarith
    have hnum' := mul_le_mul_of_nonneg_left hnum (show (0 : ℝ) ≤ 6912 * Real.exp 3 by positivity)
    have hmul := mul_le_mul_of_nonneg_right hnum' hm_pos.le
    have hden' := mul_le_mul_of_nonneg_left hden2 (show (0 : ℝ) ≤ 28311552 * Real.exp 3 * (K : ℝ) ^ 2 by positivity)
    have heq : 6912 * Real.exp 3 * (16 * (K : ℝ) ^ 2 * (m : ℝ)) * (m : ℝ) =
        28311552 * Real.exp 3 * (K : ℝ) ^ 2 * ((m : ℝ) ^ 2 / 256) := by ring
    linarith
  calc _ ≤ ∑ _p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2), 28311552 * Real.exp 3 * ((K : ℝ) ^ 2 / (m : ℝ)) := hsum2.trans (Finset.sum_le_sum hper)
    _ = (((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).card : ℝ) * (28311552 * Real.exp 3 * ((K : ℝ) ^ 2 / (m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L : ℝ) ^ 2 * (28311552 * Real.exp 3 * ((K : ℝ) ^ 2 / (m : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).card ≤ L ^ 2 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [Finset.card_product, sq]; exact Nat.mul_le_mul (fibreShifts_card_le h) (fibreShifts_card_le h))
        exact_mod_cast hcard
    _ = _ := by ring

set_option maxHeartbeats 350000 in
theorem unif_slice_L1 {L m H1 m_box K j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hv₀ : v₀ ∈ fibreShifts h) (hdeg : ∀ i : Fin L, (h i).natDegree < 2 * m + 1)
    (hm100 : 100 * L + 100 ≤ m) (hK1 : 1 ≤ K) (hKm : 20 * K ≤ m)
    (hH1m : H1 ≤ m) (hH1_lo : 8 * m / 10 ≤ H1)
    (hmb_lo : 7 * m / 10 ≤ m_box) (hmb_hi : m_box ≤ m + 1) (hmb_gap : (2 * L + 1) * (m - m_box) ≤ m / 10) (hgapK : m - m_box ≤ 2 * K)
    (hj0_ge : 32 * (7 * L + 2) ≤ j₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hD0_H1 : D₀ + j₀ ≤ H1) (hj0_D0 : j₀ ≤ D₀) (hR_sum : L * hstar + L * D₀ ≤ m / 12)
    (hw : ∀ v ∈ fibreShifts h, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ H1)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (hbad_le : 2 * (L : ℝ) ^ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ 1 / (m : ℝ))
    (h2hs : (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) ≤ 1 / (m : ℝ))
    (h2H1 : (2 : ℝ) ^ (-((H1 / 4 : ℕ) : ℤ)) ≤ 1 / (m : ℝ))
    (hrk : (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) ≤ 1 / (m : ℝ))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (hlog6 : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ))
    (avg : MonicDeg H1 → ℝ) (havg1 : ∀ G : MonicDeg H1, 0 ≤ avg G ∧ avg G ≤ 1)
    (hvdc : ∀ G : MonicDeg H1, ∀ Sp : UnifAdmissibleSplit h (G.1 + v₀) m_box j₀, avg G ≤ unifSplitVdCRhs Sp) :
    let Csqf : ℝ := 16 * (2 * Real.sqrt 2 - 1) / (Real.sqrt 2 - 1) ^ 2
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    (1 / (2 : ℝ) ^ H1) * ∑ G : MonicDeg H1, avg G ≤
      ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 1 + 12 * (L : ℝ) + 60 + 28311552 * Real.exp 3 * (L : ℝ) ^ 2 +
        2 * Ctail + 4 + 16 * (L : ℝ) * C3fac * Ggeom + 40 * C4bfac * Ggeom) * ((K : ℝ) ^ 2 / (m : ℝ)) := by
  intro Csqf Ctail C3fac C4bfac Ggeom
  set V := fibreShifts h
  set U0 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
    (∃ v ∈ V, hstar < (sqfullPart (G.1 + v₀ + v)).natDegree ∨ D₀ < (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree) ∨
    (∃ v ∈ V, ∃ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree ∧ P ∣ badShiftPoly h))
  set U1 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G => ∃ v ∈ V, ∃ P ∈ irredSupp (G.1 + v₀ + v), m_box ≤ P.natDegree)
  set U2 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
    ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
      (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ irredSupp (G.1 + v₀ + v₂), m_box - j₀ ≤ P₂.natDegree))
  set U4bi := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
    ∃ P₁ ∈ irredSupp (G.1 + v₀ + v₀), ∃ P₂ ∈ irredSupp (G.1 + v₀ + v₀),
      P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
      P₁.natDegree < (m_box + 1) / 2 ∧ P₂.natDegree < (m_box + 1) / 2 ∧ m_box ≤ P₁.natDegree + P₂.natDegree)
  set R3 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
    (∀ v ∈ V, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀) ∧
    (∀ v ∈ V, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h)) ∧
    (∀ v ∈ V, ∀ P ∈ irredSupp (G.1 + v₀ + v), P.natDegree < m_box) ∧
    (¬ (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (G.1 + v₀ + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
    ∃ P ∈ unifLargePrimes h (G.1 + v₀) j₀, (m_box + 1) / 2 ≤ P.natDegree)
  set R4 := (Finset.univ : Finset (MonicDeg H1)).filter (fun G =>
    (∀ v ∈ V, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀) ∧
    (∀ v ∈ V, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h)) ∧
    ¬ (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₀), ∃ P₂ ∈ irredSupp (G.1 + v₀ + v₀),
        P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
        P₁.natDegree < (m_box + 1) / 2 ∧ P₂.natDegree < (m_box + 1) / 2 ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
    ∀ P ∈ unifLargePrimes h (G.1 + v₀) j₀, P.natDegree < (m_box + 1) / 2)
  have hcov : ∀ G : MonicDeg H1, G ∈ U0 ∨ G ∈ U1 ∨ G ∈ U2 ∨ G ∈ U4bi ∨ G ∈ R3 ∨ G ∈ R4 := fun G => by
    by_cases h0 : G ∈ U0; · exact Or.inl h0
    by_cases h1 : G ∈ U1; · exact Or.inr (Or.inl h1)
    by_cases h2 : G ∈ U2; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h4 : G ∈ U4bi; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    have hn0 : ∀ v ∈ V, (sqfullPart (G.1 + v₀ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (G.1 + v₀ + v)).natDegree ≤ D₀ := fun v hv => by
      by_contra hbad; push Not at hbad
      apply h0; simpa only [U0, Finset.mem_filter, Finset.mem_univ, true_and] using Or.inl ⟨v, hv, by
        by_cases ha : hstar < (sqfullPart (G.1 + v₀ + v)).natDegree; · exact Or.inl ha
        · exact Or.inr (hbad (by omega))⟩
    have hnobad : ∀ v ∈ V, ∀ P ∈ irredSupp (sqfreePart (G.1 + v₀ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h) := fun v hv P hP hj hPb => by
      apply h0; simpa only [U0, Finset.mem_filter, Finset.mem_univ, true_and] using Or.inr ⟨v, hv, P, hP, hj, hPb⟩
    have hn1 : ∀ v ∈ V, ∀ P ∈ irredSupp (G.1 + v₀ + v), P.natDegree < m_box := fun v hv P hP => by
      by_contra hge; push Not at hge; apply h1; simpa only [U1, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨v, hv, P, hP, hge⟩
    have hn2 : ¬ (∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (G.1 + v₀ + v₂), m_box - j₀ ≤ P₂.natDegree)) := fun hex => by
      apply h2; simpa only [U2, Finset.mem_filter, Finset.mem_univ, true_and] using hex
    have hn4 : ¬ (∃ P₁ ∈ irredSupp (G.1 + v₀ + v₀), ∃ P₂ ∈ irredSupp (G.1 + v₀ + v₀),
        P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
        P₁.natDegree < (m_box + 1) / 2 ∧ P₂.natDegree < (m_box + 1) / 2 ∧ m_box ≤ P₁.natDegree + P₂.natDegree) := fun hex => by
      apply h4; simpa only [U4bi, Finset.mem_filter, Finset.mem_univ, true_and] using hex
    by_cases h3 : ∃ P ∈ unifLargePrimes h (G.1 + v₀) j₀, (m_box + 1) / 2 ≤ P.natDegree
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [R3, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨hn0, hnobad, hn1, hn2, h3⟩)))))
    · push Not at h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [R4, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨hn0, hnobad, hn4, h3⟩)))))
  have hsix : (1 / (2 : ℝ) ^ H1) * ∑ G : MonicDeg H1, avg G ≤
      (U0.card : ℝ) / (2 : ℝ) ^ H1 + (U1.card : ℝ) / (2 : ℝ) ^ H1 + (U2.card : ℝ) / (2 : ℝ) ^ H1 +
      (U4bi.card : ℝ) / (2 : ℝ) ^ H1 + (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R3, avg G + (1 / (2 : ℝ) ^ H1) * ∑ G ∈ R4, avg G := by
    have hpt' : ∀ G : MonicDeg H1, avg G ≤
        (if G ∈ U0 then 1 else 0) + (if G ∈ U1 then 1 else 0) + (if G ∈ U2 then 1 else 0) +
        (if G ∈ U4bi then 1 else 0) + (if G ∈ R3 then avg G else 0) + (if G ∈ R4 then avg G else 0) := fun G => by
      have h01 := havg1 G
      have hi0 : (0 : ℝ) ≤ if G ∈ U0 then 1 else 0 := by split_ifs <;> norm_num
      have hi1 : (0 : ℝ) ≤ if G ∈ U1 then 1 else 0 := by split_ifs <;> norm_num
      have hi2 : (0 : ℝ) ≤ if G ∈ U2 then 1 else 0 := by split_ifs <;> norm_num
      have hi4 : (0 : ℝ) ≤ if G ∈ U4bi then 1 else 0 := by split_ifs <;> norm_num
      have hir3 : (0 : ℝ) ≤ if G ∈ R3 then avg G else 0 := by split_ifs <;> linarith
      have hir4 : (0 : ℝ) ≤ if G ∈ R4 then avg G else 0 := by split_ifs <;> linarith
      rcases hcov G with h | h | h | h | h | h
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
      · rw [ite_eq_left h]; linarith
    have hcut (S : Finset (MonicDeg H1)) (f : MonicDeg H1 → ℝ) :
        (∑ G : MonicDeg H1, if G ∈ S then f G else 0) = ∑ G ∈ S, f G := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext G; simp) (fun _ _ => rfl)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (MonicDeg H1))) (fun G _ => hpt' G)
    simp only [Finset.sum_add_distrib, hcut, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ H1)
    simpa only [mul_add, one_div_mul_eq_div] using hmul
  have hb0_raw := unif_regime0_density (v₀ := v₀) (hstar := hstar) hdeg hH1m hH1_lo hw hD0_H1 hj0_D0 (by omega)
  have hb0 : (U0.card : ℝ) / (2 : ℝ) ^ H1 ≤ ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 1) / (m : ℝ) := by
    have h1 : Csqf ^ 2 * (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) + Csqf ^ 2 * (2 : ℝ) ^ (-((H1 / 4 : ℕ) : ℤ)) +
        (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) ≤ (2 * Csqf ^ 2 + 1) / (m : ℝ) := by
      have hA := mul_le_mul_of_nonneg_left h2hs (sq_nonneg Csqf)
      have hB := mul_le_mul_of_nonneg_left h2H1 (sq_nonneg Csqf)
      linarith [show Csqf ^ 2 * (1 / (m : ℝ)) + Csqf ^ 2 * (1 / (m : ℝ)) + 1 / (m : ℝ) = (2 * Csqf ^ 2 + 1) / (m : ℝ) by ring]
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)
    have h3 : (L : ℝ) * ((2 * Csqf ^ 2 + 1) / (m : ℝ)) + 1 / (m : ℝ) = ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 1) / (m : ℝ) := by ring
    linarith only [hb0_raw, h2, hbad_le, h3]
  have ⟨hb1, hb4bi⟩ := unif_regime1_and_4bi_density hL hv₀ hm100 hH1m hH1_lo hmb_lo hgapK hK1 hKm hw
  have hb2 := unif_regime2_density_slice hL hm100 hK1 hKm hH1m hH1_lo hmb_lo hgapK hj0_cap hw hlog6
  have hb3 := unif_regime3_L1 hL hm100 hH1m hH1_lo hmb_lo hmb_hi hmb_gap hj0_cap hR_sum hw h2j0 h2gap avg hvdc
  have hb4 := unif_regime4_L1 hL hv₀ hm100 hH1m hH1_lo hmb_lo hmb_hi hmb_gap hj0_ge hj0_cap hR_sum hw h2j0 h2gap avg hvdc
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have h1_le_K2 : (1 : ℝ) / (m : ℝ) ≤ (K : ℝ) ^ 2 / (m : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
  have hK_le_K2 : (K : ℝ) / (m : ℝ) ≤ (K : ℝ) ^ 2 / (m : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hm_pos.le
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt' : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
    linarith)
  have hA0 : ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 1) / (m : ℝ) ≤ ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 1) * ((K : ℝ) ^ 2 / (m : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1_le_K2 (by positivity)
  have hA1 : 12 * (L : ℝ) * (K : ℝ) / (m : ℝ) ≤ 12 * (L : ℝ) * ((K : ℝ) ^ 2 / (m : ℝ)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hK_le_K2 (by positivity)
  have hA4bi : 60 * (K : ℝ) / (m : ℝ) ≤ 60 * ((K : ℝ) ^ 2 / (m : ℝ)) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hK_le_K2 (by norm_num)
  have hA34 : (2 * Ctail + 4 + 16 * (L : ℝ) * C3fac * Ggeom + 40 * C4bfac * Ggeom) / (m : ℝ) ≤
      (2 * Ctail + 4 + 16 * (L : ℝ) * C3fac * Ggeom + 40 * C4bfac * Ggeom) * ((K : ℝ) ^ 2 / (m : ℝ)) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left h1_le_K2 (by dsimp only [Ctail, C3fac, C4bfac]; positivity)
  have hsum34 : Ctail / (m : ℝ) + 16 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) + ((Ctail + 4) / (m : ℝ) + 40 * C4bfac * Ggeom / (m : ℝ)) =
      (2 * Ctail + 4 + 16 * (L : ℝ) * C3fac * Ggeom + 40 * C4bfac * Ggeom) / (m : ℝ) := by ring
  linarith only [hsix, hb0, hb1, hb2, hb4bi, hb3, hb4, hA0, hA1, hA4bi, hA34, hsum34]

end Char2Chowla.Part25c3C
