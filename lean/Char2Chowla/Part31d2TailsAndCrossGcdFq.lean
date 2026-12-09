import Char2Chowla.Part31d1SelbergAndAPCountFq
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Copyright (c) 2026 CappuChira. MIT License.
-- Zero-q^k-loss bad-set densities and cross-GCD pair bounds for dilated conductors over K[X].

namespace Char2Chowla.Part31d

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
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

section DilatedBadDensities

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §3. Dilated Sqfull, Rankin, and Prime-Band Tails Over `MonicDegK` -/

omit [Fintype K] [CharP K 2] in
private theorem sqfullPartK_eq_sq_mul_cube_31d (M : K[X]) :
    ∃ A B : K[X], A.Monic ∧ B.Monic ∧ sqfullPartK M = A ^ 2 * B ^ 3 := by
  set S := (irredSuppK M).filter (fun P => 2 ≤ multK M P)
  set B := ∏ P ∈ S.filter (fun P => Odd (multK M P)), P
  set A := ∏ P ∈ S, P ^ ((if Odd (multK M P) then multK M P - 3 else multK M P) / 2)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  refine ⟨A, B, Polynomial.monic_prod_of_monic _ _ (fun P hP => (hSmon P hP).pow _),
    Polynomial.monic_prod_of_monic _ _ (fun P hP => hSmon P (Finset.mem_filter.mp hP).1), ?_⟩
  unfold sqfullPartK
  have hB3 : B ^ 3 = ∏ P ∈ S, P ^ (if Odd (multK M P) then 3 else 0) := by
    dsimp only [B]; rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not S (fun P => Odd (multK M P))]
    have h1 : (∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) =
        ∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ 3 :=
      Finset.prod_congr rfl (fun P hP => by rw [ite_eq_left (Finset.mem_filter.mp hP).2])
    have h2 : (∏ P ∈ S.filter (fun P => ¬ Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) = 1 :=
      Finset.prod_eq_one (fun P hP => by rw [ite_eq_right (Finset.mem_filter.mp hP).2, pow_zero])
    rw [h1, h2, mul_one]
  rw [hB3]; dsimp only [A]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun P hP => ?_)
  have hge2 : 2 ≤ multK M P := (Finset.mem_filter.mp hP).2
  rw [← pow_mul, ← pow_add]; congr 1
  by_cases hodd : Odd (multK M P)
  · rw [ite_eq_left hodd, ite_eq_left hodd]; rcases hodd with ⟨t, ht⟩; omega
  · rw [ite_eq_right hodd, ite_eq_right hodd]; rcases Nat.not_odd_iff_even.mp hodd with ⟨t, ht⟩; omega

/-- **Dilated Sqfull Tail over `MonicDegK K d`** (ZERO `q^k` loss!). -/
theorem card_monicDegK_ap_sqfull_tail_le {d k hstar : ℕ} {c' w' : K[X]}
    (hc'm : c'.Monic) (hc'k : c'.natDegree ≤ k) (hcop : IsCoprime c' w')
    (hw' : w'.natDegree < c'.natDegree + d) (hkd : k ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => hstar < (sqfullPartK (c' * M.1 + w')).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) + Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d - k : ℕ) : ℝ) / 2) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  intro Csqf
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  set r : ℝ := (qK K : ℝ) ^ (-(1 / 2 : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos hqpos _
  have hrlt1 : r < 1 := by
    dsimp only [r]; rw [Real.rpow_neg hqpos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hqgt1 (by norm_num))
  set C : ℝ := (1 - r)⁻¹
  have hC1 : 1 ≤ C := by dsimp only [C]; exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
  have hCsq : Csqf = C ^ 2 := rfl
  -- Count of monic squarefull polynomials of exact degree `h` is at most `C * q^{h/2}`
  have hsqf_cnt_deg : ∀ h : ℕ,
      let Sqh : Finset K[X] := ((Finset.range (h / 3 + 1)).filter (fun b => 2 ∣ h - 3 * b)).biUnion (fun b =>
        letI : Fintype (MonicDegK K ((h - 3 * b) / 2)) := fintypeMonicDegK K _
        letI : Fintype (MonicDegK K b) := fintypeMonicDegK K _
        ((Finset.univ : Finset (MonicDegK K ((h - 3 * b) / 2))) ×ˢ (Finset.univ : Finset (MonicDegK K b))).image
          (fun p => p.1.1 ^ 2 * p.2.1 ^ 3))
      (Sqh.card : ℝ) ≤ C * (qK K : ℝ) ^ ((h : ℝ) / 2) := fun h => by
    intro Sqh
    set T := (Finset.range (h / 3 + 1)).filter (fun b => 2 ∣ h - 3 * b)
    have hnat : Sqh.card ≤ ∑ b ∈ T, qK K ^ ((h - 3 * b) / 2) * qK K ^ b := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun b _ => ?_))
      refine Finset.card_image_le.trans ?_
      simp only [Finset.card_product, Finset.card_univ, card_monicDegK]; exact le_rfl
    have hR : (Sqh.card : ℝ) ≤ ∑ b ∈ T, (qK K : ℝ) ^ ((h : ℝ) / 2) * r ^ b := by
      have h1 : (Sqh.card : ℝ) ≤ ∑ b ∈ T, (qK K : ℝ) ^ ((h - 3 * b) / 2) * (qK K : ℝ) ^ b := by exact_mod_cast hnat
      refine h1.trans_eq (Finset.sum_congr rfl (fun b hb => ?_))
      have h2d := (Finset.mem_filter.mp hb).2
      have hb3 : 3 * b ≤ h := by have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
      dsimp only [r]
      rw [← Real.rpow_natCast (qK K : ℝ) ((h - 3 * b) / 2), ← Real.rpow_natCast (qK K : ℝ) b,
        ← Real.rpow_natCast ((qK K : ℝ) ^ _) b, ← Real.rpow_mul hqpos.le, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      congr 1; rcases h2d with ⟨a, ha⟩
      have haR : ((h - 3 * b) / 2 : ℕ) = a := by omega
      have hsumR : (2 : ℝ) * (a : ℝ) + 3 * (b : ℝ) = (h : ℝ) := by exact_mod_cast (by omega : 2 * a + 3 * b = h)
      rw [haR]; linarith
    have hsum_b : (∑ b ∈ T, r ^ b) ≤ C := by
      calc ∑ b ∈ T, r ^ b ≤ ∑ b ∈ Finset.range (h / 3 + 1), r ^ b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (1 - r ^ (h / 3 + 1)) / (1 - r) := by
            rw [geom_sum_eq hrlt1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
        _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hrpos.le (h / 3 + 1)]) (by linarith)
        _ = C := one_div _
    calc (Sqh.card : ℝ) ≤ (qK K : ℝ) ^ ((h : ℝ) / 2) * ∑ b ∈ T, r ^ b := by rw [Finset.mul_sum]; exact hR
      _ ≤ (qK K : ℝ) ^ ((h : ℝ) / 2) * C := mul_le_mul_of_nonneg_left hsum_b (by positivity)
      _ = C * (qK K : ℝ) ^ ((h : ℝ) / 2) := mul_comm _ _
  have hFM_props : ∀ M : MonicDegK K d, (c' * M.1 + w').Monic ∧ (c' * M.1 + w').natDegree = c'.natDegree + d := fun M => by
    have hcm := hc'm.mul M.2.1
    have hcd : (c' * M.1).natDegree = c'.natDegree + d := by rw [Polynomial.natDegree_mul hc'm.ne_zero M.2.1.ne_zero, M.2.2]
    have hlt : w'.degree < (c' * M.1).degree := by
      rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw')
    exact ⟨hcm.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hcd]; exact hw'), hcd]⟩
  -- For each degree `h`, bound `#{M : deg(sqfullPartK (c' M + w')) = h}`
  have hslice_h : ∀ h : ℕ,
      (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card : ℝ) ≤
        if h ≤ d then C * (qK K : ℝ) ^ d * r ^ h else C * (qK K : ℝ) ^ ((h : ℝ) / 2) := fun h => by
    set Fh := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)
    set Sqh : Finset K[X] := ((Finset.range (h / 3 + 1)).filter (fun b => 2 ∣ h - 3 * b)).biUnion (fun b =>
      letI : Fintype (MonicDegK K ((h - 3 * b) / 2)) := fintypeMonicDegK K _
      letI : Fintype (MonicDegK K b) := fintypeMonicDegK K _
      ((Finset.univ : Finset (MonicDegK K ((h - 3 * b) / 2))) ×ˢ (Finset.univ : Finset (MonicDegK K b))).image
        (fun p => p.1.1 ^ 2 * p.2.1 ^ 3))
    set Sqh_cop := Sqh.filter (fun H => H.Monic ∧ H.natDegree = h ∧ IsCoprime H c')
    have hcov : Fh ⊆ Sqh_cop.biUnion (fun H => (Finset.univ : Finset (MonicDegK K d)).filter (fun M => H ∣ c' * M.1 + w')) := by
      intro M hM
      have hdeg_sf := (Finset.mem_filter.mp hM).2
      have hFm := hFM_props M
      set H := sqfullPartK (c' * M.1 + w')
      obtain ⟨A, B, hAm, hBm, hAB⟩ := sqfullPartK_eq_sq_mul_cube_31d (c' * M.1 + w')
      have hdeg_AB : 2 * A.natDegree + 3 * B.natDegree = h := by
        change (sqfullPartK (c' * M.1 + w')).natDegree = h at hdeg_sf
        rw [← hdeg_sf, hAB, Polynomial.natDegree_mul (hAm.pow 2).ne_zero (hBm.pow 3).ne_zero, hAm.natDegree_pow 2, hBm.natDegree_pow 3]
      have hH_sq : H ∈ Sqh := by
        refine Finset.mem_biUnion.mpr ⟨B.natDegree, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨A.natDegree, by omega⟩⟩, ?_⟩
        let _ : Fintype (MonicDegK K ((h - 3 * B.natDegree) / 2)) := fintypeMonicDegK K _
        let _ : Fintype (MonicDegK K B.natDegree) := fintypeMonicDegK K _
        exact Finset.mem_image.mpr ⟨(⟨A, hAm, by omega⟩, ⟨B, hBm, rfl⟩), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hAB.symm⟩
      have hHdvd : H ∣ c' * M.1 + w' := ⟨sqfreePartK (c' * M.1 + w'), by rw [mul_comm (sqfullPartK _), ← monic_eq_sqfreePartK_mul_sqfullPartK hFm.1]⟩
      have hHcop : IsCoprime H c' := by
        have h1 : IsCoprime (c' * M.1 + w') c' := by rw [add_comm]; exact hcop.symm.add_mul_left_left M.1
        rcases hHdvd with ⟨Q, hQ⟩; rw [hQ] at h1; exact h1.of_mul_left_left
      exact Finset.mem_biUnion.mpr ⟨H, Finset.mem_filter.mpr ⟨hH_sq, sqfullPartK_monic _, hdeg_sf, hHcop⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ M, hHdvd⟩⟩
    have h1 : (Fh.card : ℝ) ≤ ∑ H ∈ Sqh_cop,
        (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => H ∣ c' * M.1 + w')).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hSq_card : (Sqh_cop.card : ℝ) ≤ C * (qK K : ℝ) ^ ((h : ℝ) / 2) :=
      (show (Sqh_cop.card : ℝ) ≤ (Sqh.card : ℝ) by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)).trans (hsqf_cnt_deg h)
    split_ifs with hhd
    · refine h1.trans ?_
      calc _ ≤ ∑ _H ∈ Sqh_cop, (qK K : ℝ) ^ (d - h) := Finset.sum_le_sum (fun H hH => by
              obtain ⟨_, hHm, hHd, hHcop⟩ := Finset.mem_filter.mp hH
              rw [card_monicDegK_ap_dvd_eq hHm hHcop (hHd.symm ▸ hhd), hHd]; push_cast; exact le_rfl)
        _ = (Sqh_cop.card : ℝ) * (qK K : ℝ) ^ (d - h) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C * (qK K : ℝ) ^ ((h : ℝ) / 2)) * (qK K : ℝ) ^ (d - h) := mul_le_mul_of_nonneg_right hSq_card (by positivity)
        _ = C * (qK K : ℝ) ^ d * r ^ h := by
            dsimp only [r]; rw [← Real.rpow_natCast (qK K : ℝ) (d - h), ← Real.rpow_natCast (qK K : ℝ) d,
              ← Real.rpow_natCast ((qK K : ℝ) ^ _) h, ← Real.rpow_mul hqpos.le, mul_assoc, ← Real.rpow_add hqpos,
              mul_assoc, ← Real.rpow_add hqpos]
            congr 2; rw [Nat.cast_sub hhd]; ring
    · refine h1.trans ?_
      calc _ ≤ ∑ _H ∈ Sqh_cop, (1 : ℝ) := Finset.sum_le_sum (fun H hH => by
              obtain ⟨_, hHm, hHd, hHcop⟩ := Finset.mem_filter.mp hH
              exact_mod_cast card_monicDegK_ap_dvd_le_one hHm hHcop (by omega))
        _ = (Sqh_cop.card : ℝ) := by simp
        _ ≤ C * (qK K : ℝ) ^ ((h : ℝ) / 2) := hSq_card
  set S := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (c' * M.1 + w')).natDegree)
  have hS_part : S.card = ∑ h ∈ Finset.Icc (hstar + 1) (d + k),
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card := by
    have hmap : ∀ M ∈ S, (sqfullPartK (c' * M.1 + w')).natDegree ∈ Finset.Icc (hstar + 1) (d + k) := fun M hM => by
      have hgt := (Finset.mem_filter.mp hM).2
      have hFm := hFM_props M
      have hle := Polynomial.natDegree_le_of_dvd
        ⟨sqfreePartK (c' * M.1 + w'), by rw [mul_comm (sqfullPartK _), ← monic_eq_sqfreePartK_mul_sqfullPartK hFm.1]⟩ hFm.1.ne_zero
      rw [hFm.2] at hle; exact Finset.mem_Icc.mpr ⟨hgt, by omega⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    congr 1; ext M; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hh1 := (Finset.mem_Icc.mp hh).1; exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨by omega, heq⟩⟩
  have hsplit_sum : (S.card : ℝ) ≤
      (∑ h ∈ Finset.Icc (hstar + 1) d, C * (qK K : ℝ) ^ d * r ^ h) +
      (∑ h ∈ Finset.Icc (d + 1) (d + k), C * (qK K : ℝ) ^ ((h : ℝ) / 2)) := by
    have hsub : Finset.Icc (hstar + 1) (d + k) ⊆ Finset.Icc (hstar + 1) d ∪ Finset.Icc (d + 1) (d + k) := fun h hh => by
      have hm := Finset.mem_Icc.mp hh
      by_cases hhd : h ≤ d
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hm.1, hhd⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hm.2⟩)
    rw [hS_part, Nat.cast_sum]
    calc _ ≤ ∑ h ∈ Finset.Icc (hstar + 1) d ∪ Finset.Icc (d + 1) (d + k),
              (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (∑ h ∈ Finset.Icc (hstar + 1) d,
              (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card : ℝ)) +
          (∑ h ∈ Finset.Icc (d + 1) (d + k),
              (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK (c' * M.1 + w')).natDegree = h)).card : ℝ)) := by
          rw [Finset.sum_union]; rw [Finset.disjoint_left]; intro h h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
      _ ≤ _ := add_le_add
          (Finset.sum_le_sum (fun h hh => by have h1 := hslice_h h; rw [ite_eq_left (Finset.mem_Icc.mp hh).2] at h1; exact h1))
          (Finset.sum_le_sum (fun h hh => by have h1 := hslice_h h; rw [ite_eq_right (by have := (Finset.mem_Icc.mp hh).1; omega)] at h1; exact h1))
  have hpart1 : (∑ h ∈ Finset.Icc (hstar + 1) d, C * (qK K : ℝ) ^ d * r ^ h) ≤
      Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (qK K : ℝ) ^ d := by
    rw [← Finset.mul_sum]
    have hgeom : (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) ≤ C * r ^ hstar := by
      by_cases hle : hstar + 1 ≤ d
      · have hshift : (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) = r ^ (hstar + 1) * ∑ j ∈ Finset.range (d - hstar), r ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun h _ => h - (hstar + 1))
            (fun h hh => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega))
            (fun h₁ h1 h₂ h2 heq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
            (fun j hj => ⟨j + (hstar + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun h hh => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hh).1])
        rw [hshift, geom_sum_eq hrlt1.ne]
        have hsub1 : (r ^ (d - hstar) - 1) / (r - 1) ≤ C := by
          rw [show (r ^ (d - hstar) - 1) / (r - 1) = (1 - r ^ (d - hstar)) / (1 - r) by rw [← neg_div_neg_eq, neg_sub, neg_sub],
            show C = 1 / (1 - r) from (one_div _).symm]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hrpos.le (d - hstar)]) (by linarith)
        calc r ^ (hstar + 1) * ((r ^ (d - hstar) - 1) / (r - 1)) ≤ r ^ (hstar + 1) * C := mul_le_mul_of_nonneg_left hsub1 (by positivity)
          _ ≤ r ^ hstar * C := mul_le_mul_of_nonneg_right (by rw [pow_succ]; nlinarith [pow_nonneg hrpos.le hstar]) (by linarith)
          _ = C * r ^ hstar := mul_comm _ _
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hrh : r ^ hstar = (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
      dsimp only [r]; rw [← Real.rpow_natCast ((qK K : ℝ) ^ _) hstar, ← Real.rpow_mul hqpos.le]; congr 1; ring
    calc C * (qK K : ℝ) ^ d * ∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h
        ≤ C * (qK K : ℝ) ^ d * (C * r ^ hstar) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (qK K : ℝ) ^ d := by rw [hCsq, hrh]; ring
  have hpart2 : (∑ h ∈ Finset.Icc (d + 1) (d + k), C * (qK K : ℝ) ^ ((h : ℝ) / 2)) ≤
      Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d - k : ℕ) : ℝ) / 2) * (qK K : ℝ) ^ d := by
    calc _ ≤ ∑ _h ∈ Finset.Icc (d + 1) (d + k), C * (qK K : ℝ) ^ (((d + k : ℕ) : ℝ) / 2) :=
          Finset.sum_le_sum (fun h hh => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hqgt1.le (div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hh).2) (by norm_num)))
            (by linarith))
      _ = (k : ℝ) * (C * (qK K : ℝ) ^ (((d + k : ℕ) : ℝ) / 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; congr 1; exact_mod_cast (by omega : d + k + 1 - (d + 1) = k)
      _ ≤ (k : ℝ) * (Csqf * (qK K : ℝ) ^ (((d + k : ℕ) : ℝ) / 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (Nat.cast_nonneg _)
          rw [hCsq]; nlinarith
      _ = Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d - k : ℕ) : ℝ) / 2) * (qK K : ℝ) ^ d := by
          rw [mul_assoc (Csqf * (k : ℝ)), ← Real.rpow_natCast (qK K : ℝ) d, ← Real.rpow_add hqpos]
          have hexp : -((d - k : ℕ) : ℝ) / 2 + (d : ℝ) = ((d + k : ℕ) : ℝ) / 2 := by
            rw [Nat.cast_sub hkd, Nat.cast_add]; ring
          rw [hexp]; ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
  linarith

omit [Fintype K] [CharP K 2] in
/-- Greedy subset selection: any finite set of polynomials of degree `≤ j₀` with total degree `> D₀`
    contains a subset with total degree in `(D₀, D₀ + j₀]`. -/
private theorem exists_subset_deg_in_window {S : Finset K[X]} {j₀ D₀ : ℕ}
    (hcap : ∀ P ∈ S, P.natDegree ≤ j₀) (hgt : D₀ < ∑ P ∈ S, P.natDegree) :
    ∃ T ⊆ S, D₀ < (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ D₀ + j₀ := by
  have hstrong : ∀ n : ℕ, ∀ S : Finset K[X], S.card = n →
      (∀ P ∈ S, P.natDegree ≤ j₀) → D₀ < (∑ P ∈ S, P.natDegree) →
      ∃ T ⊆ S, D₀ < (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ D₀ + j₀ := by
    intro n; induction n with
    | zero =>
      intro S hcard _ hgt'; rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty] at hgt'; omega
    | succ n ih =>
      intro S hcard hcap' hgt'
      by_cases hle : (∑ P ∈ S, P.natDegree) ≤ D₀ + j₀
      · exact ⟨S, Subset.rfl, hgt', hle⟩
      · obtain ⟨P, hPS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hPdeg := hcap' P hPS
        have hsum_er : (∑ Q ∈ S.erase P, Q.natDegree) + P.natDegree = ∑ Q ∈ S, Q.natDegree :=
          Finset.sum_erase_add S Polynomial.natDegree hPS
        obtain ⟨T, hTsub, hTgt, hTle⟩ := ih (S.erase P) (by rw [Finset.card_erase_of_mem hPS, hcard]; omega)
          (fun Q hQ => hcap' Q (Finset.mem_of_mem_erase hQ)) (by omega)
        exact ⟨T, hTsub.trans (Finset.erase_subset P S), hTgt, hTle⟩
  exact hstrong S.card S rfl hcap hgt

/-- **Dilated Rankin `j₀`-Smooth Tail over `MonicDegK K d`** (ZERO extra loss!). -/
theorem card_monicDegK_ap_rankin_tail_le {d j₀ D₀ : ℕ} {c' w' : K[X]}
    (hc'm : c'.Monic) (hcop : IsCoprime c' w') (hw' : w'.natDegree < c'.natDegree + d)
    (hD0j0 : D₀ + j₀ ≤ d) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => D₀ < (j0SmoothSqfK j₀ (c' * M.1 + w')).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set U := (smoothPrimesK K j₀).filter (fun P => ¬ (P ∣ c'))
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).2.1
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).1
  set BadM := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (c' * M.1 + w')).natDegree)
  set GoodS := U.powerset.filter (fun S => D₀ < (∑ P ∈ S, P.natDegree) ∧ (∑ P ∈ S, P.natDegree) ≤ d)
  have hcover : BadM ⊆ GoodS.biUnion (fun S => (Finset.univ : Finset (MonicDegK K d)).filter (fun M => (∏ P ∈ S, P) ∣ c' * M.1 + w')) := by
    intro M hM; have hgt := (Finset.mem_filter.mp hM).2
    have hFM_m : (c' * M.1 + w').Monic := by
      have hcm := hc'm.mul M.2.1
      have hcd : (c' * M.1).natDegree = c'.natDegree + d := by rw [Polynomial.natDegree_mul hc'm.ne_zero M.2.1.ne_zero, M.2.2]
      exact hcm.add_of_left (by rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw'))
    set S₀ := (irredSuppK (sqfreePartK (c' * M.1 + w'))).filter (fun P => P.natDegree ≤ j₀)
    have hS0U : S₀ ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP
      have hPm := monic_of_mem_irredSuppK hm.1; have hIrr := irreducible_of_mem_irredSuppK hm.1
      have hPd : P ∣ c' * M.1 + w' := ((mem_irredSuppK_iff hFM_m.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hm.1).1).2.2
      refine Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hPm, hIrr, hm.2⟩, fun hPc => ?_⟩
      have hPw : P ∣ w' := by
        rw [show w' = (c' * M.1 + w') - c' * M.1 by ring]; exact dvd_sub hPd (dvd_mul_of_dvd_left hPc M.1)
      exact hIrr.not_isUnit (hcop.isUnit_of_dvd' hPc hPw)
    have hS0deg : (j0SmoothSqfK j₀ (c' * M.1 + w')).natDegree = ∑ P ∈ S₀, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S₀ _ (fun P hP => hUmon P (hS0U hP))
    obtain ⟨S, hSS0, hSgt, hSle⟩ := exists_subset_deg_in_window
      (fun P hP => (Finset.mem_filter.mp hP).2) (hS0deg ▸ hgt)
    have hSU : S ⊆ U := hSS0.trans hS0U
    have hdvd : (∏ P ∈ S, P) ∣ c' * M.1 + w' := by
      rw [prod_monic_primes_dvd_iff_K (fun P hP => hUmon P (hSU hP)) (fun P hP => hUpr P (hSU hP))]
      intro P hP
      exact ((mem_irredSuppK_iff hFM_m.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp (hSS0 hP)).1).1).2.2
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hSgt, hSle.trans hD0j0⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M, hdvd⟩⟩
  have hcard_le : (BadM.card : ℝ) / (qK K : ℝ) ^ d ≤ ∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    have h1R : (BadM.card : ℝ) ≤ ∑ S ∈ GoodS,
        (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (∏ P ∈ S, P) ∣ c' * M.1 + w')).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
    refine h1R.trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum (fun S hS => ?_)
    have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hle_d := (Finset.mem_filter.mp hS).2.2
    have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    have hDcop : IsCoprime (∏ P ∈ S, P) c' := IsCoprime.prod_left (fun P hP =>
      (hUpr P (hSU hP)).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hSU hP)).2)
    have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    rw [card_monicDegK_ap_dvd_eq hDmon hDcop (by omega), hDdeg]; push_cast
    rw [← Real.rpow_natCast (qK K : ℝ) d, ← Real.rpow_add hqpos, ← Real.rpow_natCast (qK K : ℝ)]
    refine le_of_eq (congrArg _ ?_); rw [Nat.cast_sub hle_d, Nat.cast_sum]; ring
  have hrankin : (∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * ∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ GoodS, (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) :=
          Finset.sum_le_sum (fun S hS => by
            have hgt := (Finset.mem_filter.mp hS).2.1
            have hprod : (∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
                (qK K : ℝ) ^ ((α - 1) * ((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
              rw [Nat.cast_sum, Finset.mul_sum]; simp_rw [Real.rpow_def_of_pos hqpos]; rw [← Real.exp_sum, ← Finset.mul_sum]
            rw [hprod, ← Real.rpow_add hqpos]
            refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
            have hgtR : (D₀ : ℝ) ≤ ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt hgt
            nlinarith)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have heuler : (∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) ≤
      Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
    rw [← Finset.prod_one_add U]
    calc ∏ P ∈ U, (1 + (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))
        ≤ ∏ P ∈ U, Real.exp ((qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by linarith [Real.add_one_le_exp ((qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))])
      _ = Real.exp (∑ P ∈ U, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ P ∈ smoothPrimesK K j₀, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
      _ ≤ Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hpart : smoothPrimesK K j₀ = (Finset.Icc 1 j₀).biUnion (fun r => monicIrredFinsetK K r) := by
            ext P; simp only [mem_smoothPrimesK_iff, Finset.mem_biUnion, Finset.mem_Icc, mem_monicIrredFinsetK_iff]
            exact ⟨fun ⟨hm, hIrr, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hIrr, hle⟩, hm, hIrr, rfl⟩,
              fun ⟨r, ⟨_, hrj⟩, hm, hIrr, hdeg⟩ => ⟨hm, hIrr, hdeg ▸ hrj⟩⟩
          rw [hpart, Finset.sum_biUnion]
          · calc ∑ r ∈ Finset.Icc 1 j₀, ∑ P ∈ monicIrredFinsetK K r, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))
                ≤ ∑ _r ∈ Finset.Icc 1 j₀, (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Finset.sum_le_sum (fun r hr => by
                  have hr1 := (Finset.mem_Icc.mp hr).1; have hrj := (Finset.mem_Icc.mp hr).2
                  have hcongr : (∑ P ∈ monicIrredFinsetK K r, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
                      (Iq K r : ℝ) * (qK K : ℝ) ^ ((α - 1) * (r : ℝ)) := by
                    rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]),
                      Finset.sum_const, nsmul_eq_mul]; rfl
                  rw [hcongr]
                  have hIq : (Iq K r : ℝ) ≤ (qK K : ℝ) ^ (r : ℝ) := by
                    have hup : (r : ℝ) * (Iq K r : ℝ) ≤ (qK K : ℝ) ^ r := by exact_mod_cast Iq_upper_bound (K := K) hr1
                    rw [Real.rpow_natCast]; have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
                    nlinarith [show (0 : ℝ) ≤ (Iq K r : ℝ) by positivity]
                  calc (Iq K r : ℝ) * (qK K : ℝ) ^ ((α - 1) * (r : ℝ))
                      ≤ (qK K : ℝ) ^ (r : ℝ) * (qK K : ℝ) ^ ((α - 1) * (r : ℝ)) := mul_le_mul_of_nonneg_right hIq (by positivity)
                    _ = (qK K : ℝ) ^ (α * (r : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 1; ring
                    _ ≤ (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hqge1
                        (mul_le_mul_of_nonneg_left (by exact_mod_cast hrj) hα0.le))
              _ = (j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ)) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          · intro _ _ _ _ hij; rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
            exact hij ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hj).2.2)
  exact hcard_le.trans (hrankin.trans (mul_le_mul_of_nonneg_left heuler (by positivity)))

/-- **Dilated Prime Band `[a, b]` with `b ≤ d`** over `MonicDegK K d`. -/
theorem card_monicDegK_ap_prime_band_le_d {d a b : ℕ} {c' w' : K[X]}
    (hc'm : c'.Monic) (hcop : IsCoprime c' w') (hw' : w'.natDegree < c'.natDegree + d)
    (ha1 : 1 ≤ a) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ min b d)).card : ℝ) /
      (qK K : ℝ) ^ d ≤ ((b + 1 - a : ℕ) : ℝ) / (a : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hFM_m : ∀ M : MonicDegK K d, (c' * M.1 + w').Monic := fun M => by
    have hcm := hc'm.mul M.2.1
    have hcd : (c' * M.1).natDegree = c'.natDegree + d := by rw [Polynomial.natDegree_mul hc'm.ne_zero M.2.1.ne_zero, M.2.2]
    exact hcm.add_of_left (by rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw'))
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ min b d) ⊆
      (Finset.Icc a (min b d)).biUnion (fun p =>
        ((monicIrredFinsetK K p).filter (fun P => ¬ (P ∣ c'))).biUnion (fun P =>
          (Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ c' * M.1 + w'))) := by
    intro M hM
    obtain ⟨P, hP, hPa, hPb⟩ := (Finset.mem_filter.mp hM).2
    have hPm := monic_of_mem_irredSuppK hP; have hIrr := irreducible_of_mem_irredSuppK hP
    have hPd := ((mem_irredSuppK_iff (hFM_m M).ne_zero).mp hP).2.2
    have hPnc : ¬ (P ∣ c') := fun hPc => by
      have hPw : P ∣ w' := by rw [show w' = (c' * M.1 + w') - c' * M.1 by ring]; exact dvd_sub hPd (dvd_mul_of_dvd_left hPc M.1)
      exact hIrr.not_isUnit (hcop.isUnit_of_dvd' hPc hPw)
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hPa, hPb⟩,
      Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨mem_monicIrredFinsetK_iff.mpr ⟨hPm, hIrr, rfl⟩, hPnc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ M, hPd⟩⟩⟩
  have h1 : (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ min b d)).card : ℝ) ≤
      ∑ p ∈ Finset.Icc a (min b d), (qK K : ℝ) ^ d / (a : ℝ) := by
    have hnat : ((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ min b d)).card ≤
        ∑ p ∈ Finset.Icc a (min b d), ∑ P ∈ (monicIrredFinsetK K p).filter (fun P => ¬ (P ∣ c')),
          ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ c' * M.1 + w')).card := by
      refine ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun p _ => Finset.card_biUnion_le))
    refine (by exact_mod_cast hnat : _ ≤ ∑ p ∈ Finset.Icc a (min b d), ∑ P ∈ (monicIrredFinsetK K p).filter (fun P => ¬ (P ∣ c')),
      (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ c' * M.1 + w')).card : ℝ)).trans ?_
    refine Finset.sum_le_sum (fun p hp => ?_)
    have hpa := (Finset.mem_Icc.mp hp).1; have hpd : p ≤ d := le_trans (Finset.mem_Icc.mp hp).2 (min_le_right _ _)
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
    calc ∑ P ∈ (monicIrredFinsetK K p).filter (fun P => ¬ (P ∣ c')),
            (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ c' * M.1 + w')).card : ℝ)
        = ∑ _P ∈ (monicIrredFinsetK K p).filter (fun P => ¬ (P ∣ c')), (qK K : ℝ) ^ (d - p) :=
          Finset.sum_congr rfl (fun P hP => by
            have hPm := (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).1
            have hIrr := (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).2.1
            have hPd := (mem_monicIrredFinsetK_iff.mp (Finset.mem_filter.mp hP).1).2.2
            have hPnc := (Finset.mem_filter.mp hP).2
            rw [card_monicDegK_ap_dvd_eq hPm (hIrr.coprime_iff_not_dvd.mpr hPnc) (by omega), hPd]; push_cast; rfl)
      _ = (((monicIrredFinsetK K p).filter (fun P => ¬ (P ∣ c'))).card : ℝ) * (qK K : ℝ) ^ (d - p) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Iq K p : ℝ) * (qK K : ℝ) ^ (d - p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ ≤ ((qK K : ℝ) ^ p / (p : ℝ)) * (qK K : ℝ) ^ (d - p) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [le_div_iff₀ hppos, mul_comm]; exact_mod_cast Iq_upper_bound (K := K) (by omega : 1 ≤ p)
      _ = (qK K : ℝ) ^ d / (p : ℝ) := by rw [div_mul_eq_mul_div, ← pow_add, Nat.add_sub_of_le hpd]
      _ ≤ (qK K : ℝ) ^ d / (a : ℝ) := div_le_div_of_nonneg_left (by positivity) hapos (by exact_mod_cast hpa)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
  calc _ ≤ ∑ _p ∈ Finset.Icc a (min b d), (qK K : ℝ) ^ d / (a : ℝ) := h1
    _ = ((min b d + 1 - a : ℕ) : ℝ) / (a : ℝ) * (qK K : ℝ) ^ d := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring
    _ ≤ ((b + 1 - a : ℕ) : ℝ) / (a : ℝ) * (qK K : ℝ) ^ d :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by exact_mod_cast (show min b d + 1 - a ≤ b + 1 - a by omega)) (by positivity)) (by positivity)

/-- **Combined Dilated Prime Band `[a, b]`** (works even for `b > d` using Selberg sieve!). -/
theorem card_monicDegK_ap_prime_band_le {d k a b : ℕ} {c' w' : K[X]}
    (hc'm : c'.Monic) (hc'k : c'.natDegree ≤ k) (hcop : IsCoprime c' w')
    (hw' : w'.natDegree < c'.natDegree + d) (ha1 : 1 ≤ a) (h2kd : 2 * k + 4 ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ b)).card : ℝ) /
      (qK K : ℝ) ^ d ≤
      ((b + 1 - a : ℕ) : ℝ) / (a : ℝ) + 324 * ((k + 1 : ℕ) : ℝ) ^ 3 / (d : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hsub : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ b) ⊆
      ((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ min b d)) ∪
      ((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), d < P.natDegree)) := by
    intro M hM; obtain ⟨P, hP, hPa, hPb⟩ := (Finset.mem_filter.mp hM).2
    by_cases hPd : P.natDegree ≤ d
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, P, hP, hPa, le_min hPb hPd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, P, hP, by omega⟩)
  have hcard : (((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ b)).card : ℝ) ≤
      (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ min b d)).card : ℝ) +
      (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), d < P.natDegree)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc _ ≤ ((((Finset.univ : Finset (MonicDegK K d)).filter
              (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), a ≤ P.natDegree ∧ P.natDegree ≤ min b d)).card : ℝ) +
            (((Finset.univ : Finset (MonicDegK K d)).filter
              (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), d < P.natDegree)).card : ℝ)) / (qK K : ℝ) ^ d :=
        div_le_div_of_nonneg_right hcard (by positivity)
    _ = _ + _ := add_div _ _ _
    _ ≤ _ := add_le_add (card_monicDegK_ap_prime_band_le_d hc'm hcop hw' ha1)
        (card_monicDegK_ap_prime_gt_d_le hc'm hc'k hcop hw' h2kd)

/-! ## §4. The Four Dilated Bad-Set Density Theorems (Row/Col × Even/Odd) -/

/-- Master bad-band density bound over `MonicDegK K d` for `isBadDilBandsK`. -/
theorem density_isBadDilBandsK_monic {L d k j₀ hstar D₀ aTop bTop aMid bMid : ℕ}
    {c w : Fin L → K[X]}
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (hw : ∀ i, (w i).natDegree < d)
    (haTop : 1 ≤ aTop) (haMid : 1 ≤ aMid)
    (h2kd : 2 * k + 4 ≤ d) (hD0j0 : D₀ + j₀ ≤ d)
    {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w i) M.1))).card : ℝ) / (qK K : ℝ) ^ d ≤
      (L : ℝ) *
        (Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d - k : ℕ) : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ) +
         648 * ((k + 1 : ℕ) : ℝ) ^ 3 / (d : ℝ)) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  intro Csqf
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set Bad := (Finset.univ : Finset (MonicDegK K d)).filter
    (fun M => ∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w i) M.1))
  have hcov : Bad ⊆ (Finset.univ : Finset (Fin L)).biUnion (fun i =>
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (copPartPolyK (c i) (w i) M.1)).natDegree)) ∪
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (copPartPolyK (c i) (w i) M.1)).natDegree)) ∪
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)) ∪
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid))) := by
    intro M hM; obtain ⟨i, hdisj⟩ := (Finset.mem_filter.mp hM).2
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rcases hdisj with h1 | h2 | h3 | h4
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h2⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h3⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ M, h4⟩)
  have hcard : (Bad.card : ℝ) / (qK K : ℝ) ^ d ≤ ∑ i : Fin L,
      ((((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (copPartPolyK (c i) (w i) M.1)).natDegree)).card : ℝ) / (qK K : ℝ) ^ d +
       (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (copPartPolyK (c i) (w i) M.1)).natDegree)).card : ℝ) / (qK K : ℝ) ^ d +
       (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)).card : ℝ) / (qK K : ℝ) ^ d +
       (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)).card : ℝ) / (qK K : ℝ) ^ d) := by
    have hnat : Bad.card ≤ ∑ i : Fin L,
        (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (copPartPolyK (c i) (w i) M.1)).natDegree)).card +
         ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (copPartPolyK (c i) (w i) M.1)).natDegree)).card +
         ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)).card +
         ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)).card) := by
      refine ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun i _ => ?_))
      set A1 := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (copPartPolyK (c i) (w i) M.1)).natDegree)
      set A2 := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (copPartPolyK (c i) (w i) M.1)).natDegree)
      set A3 := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)
      set A4 := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)
      have hcard4 : (A1 ∪ A2 ∪ A3 ∪ A4).card ≤ A1.card + A2.card + A3.card + A4.card :=
        (Finset.card_union_le (A1 ∪ A2 ∪ A3) A4).trans (Nat.add_le_add_right
          ((Finset.card_union_le (A1 ∪ A2) A3).trans (Nat.add_le_add_right (Finset.card_union_le A1 A2) A3.card)) A4.card)
      exact (le_of_eq (by congr!)).trans (hcard4.trans (le_of_eq (by congr!)))
    calc _ ≤ (∑ i : Fin L,
          ((((Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK (copPartPolyK (c i) (w i) M.1)).natDegree)).card : ℝ) +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ (copPartPolyK (c i) (w i) M.1)).natDegree)).card : ℝ) +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop)).card : ℝ) +
           (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => ∃ P ∈ irredSuppK (copPartPolyK (c i) (w i) M.1), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)).card : ℝ))) / (qK K : ℝ) ^ d :=
          div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      _ = _ := by rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun _ _ => by ring)
  refine hcard.trans ?_
  calc _ ≤ ∑ _i : Fin L,
        (Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((d - k : ℕ) : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ) +
         648 * ((k + 1 : ℕ) : ℝ) ^ 3 / (d : ℝ)) := Finset.sum_le_sum (fun i _ => by
      have hgp := dilGcdK_props (hc i).1 (w i)
      have hc'm := hgp.2.2.2.2.1
      have hc'k : (copDilK (c i) (w i)).natDegree ≤ k := hgp.2.2.2.2.2.1.trans (hc i).2
      have hcop := hgp.2.2.2.2.2.2.2.2
      have hw'_lt : (copShiftK (c i) (w i)).natDegree < (copDilK (c i) (w i)).natDegree + d := by
        by_cases h0 : copShiftK (c i) (w i) = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have hdvd : copShiftK (c i) (w i) ∣ w i := ⟨dilGcdK (c i) (w i), by rw [mul_comm, hgp.2.2.2.2.2.2.2.1]⟩
          have hw0 : w i ≠ 0 := fun hz => h0 (by rw [← hgp.2.2.2.2.2.2.2.1] at hz; exact (mul_eq_zero.mp hz).resolve_left hgp.1.ne_zero)
          exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd hdvd hw0) (by have := hw i; omega)
      have h1 := card_monicDegK_ap_sqfull_tail_le (d := d) (k := k) (hstar := hstar) hc'm hc'k hcop hw'_lt (by omega)
      have h2 := card_monicDegK_ap_rankin_tail_le (d := d) (j₀ := j₀) (D₀ := D₀) hc'm hcop hw'_lt hD0j0 hα0
      have h3 := card_monicDegK_ap_prime_band_le (d := d) (k := k) (a := aTop) (b := bTop) hc'm hc'k hcop hw'_lt haTop h2kd
      have h4 := card_monicDegK_ap_prime_band_le (d := d) (k := k) (a := aMid) (b := bMid) hc'm hc'k hcop hw'_lt haMid h2kd
      have hsum := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      refine (le_of_eq ?_).trans (hsum.trans (le_of_eq ?_))
      · unfold copPartPolyK; congr!
      · dsimp only [Csqf]; ring)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Master bad-band density bound over `degreeLT K D` (with degree-drop `κ₀`) for `isBadDilBandsK`. -/
theorem density_degDrop_or_isBadDilBandsK_degreeLT {L D κ₀ k j₀ hstar D₀ aTop bTop aMid bMid : ℕ}
    {c w : Fin L → K[X]} (hκ : κ₀ ≤ D)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (hw : ∀ i, (w i).natDegree < D - κ₀)
    (haTop : 1 ≤ aTop) (haMid : 1 ≤ aMid)
    (h2kd : 2 * k + 4 ≤ D - κ₀) (hD0j0 : D₀ + j₀ ≤ D - κ₀)
    {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => F.1 = 0 ∨ F.1.natDegree < D - κ₀ ∨
          ∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w i) F.1))).card : ℝ) / (qK K : ℝ) ^ D ≤
      (qK K : ℝ) ^ (-(κ₀ : ℤ)) +
      (L : ℝ) *
        (Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((D - κ₀ - k : ℕ) : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ) +
         648 * ((k + 1 : ℕ) : ℝ) ^ 3 / ((D - κ₀ : ℕ) : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  intro Csqf
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set Drop := (Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => F.1 = 0 ∨ F.1.natDegree < D - κ₀)
  set Good := (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
    (fun F => F.1 ≠ 0 ∧ D - κ₀ ≤ F.1.natDegree ∧
      ∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w i) F.1))
  have hsub : (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => F.1 = 0 ∨ F.1.natDegree < D - κ₀ ∨
        ∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w i) F.1)) ⊆ Drop ∪ Good := by
    intro F hF; rcases (Finset.mem_filter.mp hF).2 with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, Or.inl h1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, Or.inr h2⟩)
    · by_cases hd : F.1 = 0 ∨ F.1.natDegree < D - κ₀
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hd⟩)
      · push Not at hd; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ F, hd.1, hd.2, h3⟩)
  set B_bound : ℝ := (L : ℝ) *
    (Csqf * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
     Csqf * (k : ℝ) * (qK K : ℝ) ^ (-((D - κ₀ - k : ℕ) : ℝ) / 2) +
     (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
     ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
     ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ) +
     648 * ((k + 1 : ℕ) : ℝ) ^ 3 / ((D - κ₀ : ℕ) : ℝ))
  have hGood_le : (Good.card : ℝ) / (qK K : ℝ) ^ D ≤ B_bound := by
    refine (le_of_eq (by dsimp only [Good]; congr!)).trans
      (card_degreeLTK_filter_le_of_monic_slices hκ
        (fun F => ∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w i) F))
        (B := B_bound) (show 0 ≤ B_bound by dsimp only [B_bound, Csqf]; positivity) (fun u κ hκm => ?_))
    have hκle := (Finset.mem_Icc.mp hκm).2
    let w_sc : Fin L → K[X] := fun i => Polynomial.C (u : K)⁻¹ * w i
    have hw_sc : ∀ i, (w_sc i).natDegree < D - κ := fun i =>
      lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by have := hw i; omega)
    have hpred : ∀ M : MonicDegK K (D - κ),
        (∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w i) (Polynomial.C (u : K) * M.1))) ↔
        (∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w_sc i) M.1)) := fun M => by
      have hcop_eq : ∀ i, copPartPolyK (c i) (w i) (Polynomial.C (u : K) * M.1) =
          Polynomial.C (u : K) * copPartPolyK (c i) (w_sc i) M.1 := fun i => by
        -- Both have the same monic gcd with `c i`, since `C u⁻¹` is a unit!
        have hg_eq : dilGcdK (c i) (w i) = dilGcdK (c i) (w_sc i) := by
          have h1 := dilGcdK_props (hc i).1 (w i)
          have h2 := dilGcdK_props (hc i).1 (w_sc i)
          have hu_unit : IsUnit (Polynomial.C (u : K)⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero u.ne_zero))
          have hd12 : dilGcdK (c i) (w i) ∣ dilGcdK (c i) (w_sc i) := by
            have hdw : dilGcdK (c i) (w i) ∣ w_sc i := dvd_mul_of_dvd_right h1.2.2.1 _
            have hgc := EuclideanDomain.dvd_gcd h1.2.1 hdw
            exact dvd_trans hgc (dvd_monicizePolyK _)
          have hd21 : dilGcdK (c i) (w_sc i) ∣ dilGcdK (c i) (w i) := by
            have hdw : dilGcdK (c i) (w_sc i) ∣ w i := hu_unit.dvd_mul_left.mp h2.2.2.1
            have hgc := EuclideanDomain.dvd_gcd h2.2.1 hdw
            exact dvd_trans hgc (dvd_monicizePolyK _)
          exact Polynomial.eq_of_monic_of_associated h1.1 h2.1 (associated_of_dvd_dvd hd12 hd21)
        have hmul1 := dil_eq_gcd_mul_copPart (hc i).1 (w i) (Polynomial.C (u : K) * M.1)
        have hmul2 := dil_eq_gcd_mul_copPart (hc i).1 (w_sc i) M.1
        have heq_lhs : c i * (Polynomial.C (u : K) * M.1) + w i = Polynomial.C (u : K) * (c i * M.1 + w_sc i) := by
          have hu1 : Polynomial.C (u : K) * Polynomial.C (u : K)⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ u.ne_zero, map_one]
          dsimp only [w_sc]
          calc c i * (Polynomial.C (u : K) * M.1) + w i
              = Polynomial.C (u : K) * (c i * M.1) + (Polynomial.C (u : K) * Polynomial.C (u : K)⁻¹) * w i := by rw [hu1, one_mul]; ring
            _ = Polynomial.C (u : K) * (c i * M.1 + Polynomial.C (u : K)⁻¹ * w i) := by ring
        have hgm := (dilGcdK_props (hc i).1 (w i)).1
        apply mul_left_cancel₀ hgm.ne_zero
        calc dilGcdK (c i) (w i) * copPartPolyK (c i) (w i) (Polynomial.C (u : K) * M.1)
            = c i * (Polynomial.C (u : K) * M.1) + w i := hmul1.symm
          _ = Polynomial.C (u : K) * (c i * M.1 + w_sc i) := heq_lhs
          _ = Polynomial.C (u : K) * (dilGcdK (c i) (w_sc i) * copPartPolyK (c i) (w_sc i) M.1) := by rw [hmul2]
          _ = dilGcdK (c i) (w i) * (Polynomial.C (u : K) * copPartPolyK (c i) (w_sc i) M.1) := by rw [← hg_eq]; ring
      refine exists_congr (fun i => ?_)
      unfold isBadDilBandsK; rw [hcop_eq i, sqfullPartK_C_mul u.ne_zero, j0SmoothSqfK_C_mul u.ne_zero, irredSuppK_C_mul u.ne_zero]
    simp_rw [hpred]
    have hmon := density_isBadDilBandsK_monic (d := D - κ) (k := k) (j₀ := j₀) (hstar := hstar) (D₀ := D₀)
      (aTop := aTop) (bTop := bTop) (aMid := aMid) (bMid := bMid) hc hw_sc haTop haMid (by omega) (by omega) hα0
    refine hmon.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hq_mono : (qK K : ℝ) ^ (-((D - κ - k : ℕ) : ℝ) / 2) ≤ (qK K : ℝ) ^ (-((D - κ₀ - k : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hqge1 (by
        have hle : ((D - κ₀ - k : ℕ) : ℝ) ≤ ((D - κ - k : ℕ) : ℝ) := by exact_mod_cast (show D - κ₀ - k ≤ D - κ - k by omega)
        linarith)
    have hd_mono : 648 * ((k + 1 : ℕ) : ℝ) ^ 3 / ((D - κ : ℕ) : ℝ) ≤ 648 * ((k + 1 : ℕ) : ℝ) ^ 3 / ((D - κ₀ : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < D - κ₀))
        (by exact_mod_cast (show D - κ₀ ≤ D - κ by omega))
    have hCsqf_nn : 0 ≤ Csqf * (k : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hq_mono hCsqf_nn]
  have hcard_un : (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => F.1 = 0 ∨ F.1.natDegree < D - κ₀ ∨
        ∃ i : Fin L, isBadDilBandsK j₀ hstar D₀ aTop bTop aMid bMid (copPartPolyK (c i) (w i) F.1))).card : ℝ) ≤
      (Drop.card : ℝ) + (Good.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc _ ≤ ((Drop.card : ℝ) + (Good.card : ℝ)) / (qK K : ℝ) ^ D := div_le_div_of_nonneg_right hcard_un (by positivity)
    _ = (Drop.card : ℝ) / (qK K : ℝ) ^ D + (Good.card : ℝ) / (qK K : ℝ) ^ D := add_div _ _ _
    _ ≤ _ := by rw [card_degreeLTK_degDrop_div hκ]; linarith

/-! ## §5. Dilated Cross-GCD Bad-Pair Density Bounds (Even & Odd) -/

/-- **Dilated Cross-GCD Bad-Pair Density (Even, `MonicDegK K m × MonicDegK K m`)**. -/
theorem card_badDilCrossGcd_even_le {L m k H_a D_cr : ℕ} {c a : Fin L → K[X]}
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a)
    (hmH : H_a < m) (hkm : k ≤ m) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤
      (L : ℝ) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1) + 1 / (qK K : ℝ) ^ (m - k)) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  have hsp0 : ∀ i, (split0K (a i)).natDegree ≤ H_a := fun i => by
    by_cases hz : split0K (a i) = 0; · simp [hz]
    · have hle : 2 * (split0K (a i)).natDegree ≤ (a i).natDegree := by
        have hc0 : (a i).coeff (2 * (split0K (a i)).natDegree) ≠ 0 := by
          have := coeff_split0K (a i) (split0K (a i)).natDegree; intro h; rw [h, map_zero] at this
          exact Polynomial.leadingCoeff_ne_zero.mpr hz this
        exact Polynomial.le_natDegree_of_ne_zero hc0
      have := ha i; omega
  -- Union over `(i, j) ∈ Fin L × Fin L`
  have hpair : ∀ i j : Fin L,
      (((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter (fun p =>
        D_cr < (EuclideanDomain.gcd (copPartPolyK (c i) (split0K (a i)) p.1.1)
          (copPartPolyK (c j) (split0K (a j)) p.2.1)).natDegree)).card : ℝ) ≤
        ((qK K : ℝ) ^ m) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1) + 1 / (qK K : ℝ) ^ (m - k)) := fun i j => by
    set c1 := copDilK (c i) (split0K (a i)); set w1 := copShiftK (c i) (split0K (a i))
    set c2 := copDilK (c j) (split0K (a j)); set w2 := copShiftK (c j) (split0K (a j))
    have hg1 := dilGcdK_props (hc i).1 (split0K (a i))
    have hg2 := dilGcdK_props (hc j).1 (split0K (a j))
    have hc1m := hg1.2.2.2.2.1; have hcop1 := hg1.2.2.2.2.2.2.2.2
    have hc2m := hg2.2.2.2.2.1; have hcop2 := hg2.2.2.2.2.2.2.2.2
    have hc1k : c1.natDegree ≤ k := hg1.2.2.2.2.2.1.trans (hc i).2
    have hw1_lt : w1.natDegree < c1.natDegree + m := by
      by_cases h0 : w1 = 0; · rw [h0, Polynomial.natDegree_zero]; omega
      · have hne : split0K (a i) ≠ 0 := fun hz => h0 (by
          have h : dilGcdK (c i) (split0K (a i)) * w1 = 0 := hg1.2.2.2.2.2.2.2.1.trans hz
          exact (mul_eq_zero.mp h).resolve_left hg1.1.ne_zero)
        exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd ⟨dilGcdK (c i) (split0K (a i)), by rw [mul_comm, hg1.2.2.2.2.2.2.2.1]⟩ hne) (by have := hsp0 i; omega)
    have hN1_props : ∀ M : MonicDegK K m, (c1 * M.1 + w1).Monic ∧ (c1 * M.1 + w1).natDegree = c1.natDegree + m := fun M => by
      have hcm := hc1m.mul M.2.1
      have hcd : (c1 * M.1).natDegree = c1.natDegree + m := by rw [Polynomial.natDegree_mul hc1m.ne_zero M.2.1.ne_zero, M.2.2]
      exact ⟨hcm.add_of_left (by rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw1_lt)),
        by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hcd]; exact hw1_lt), hcd]⟩
    -- Split into `deg gcd ≤ m` (Part A) and `deg gcd > m` (Part B)
    set S_all := (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter (fun p =>
      D_cr < (EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)).natDegree)
    set S_A := S_all.filter (fun p => (EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)).natDegree ≤ m)
    set S_B := S_all.filter (fun p => m < (EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)).natDegree)
    have hA : (S_A.card : ℝ) ≤ ((qK K : ℝ) ^ m) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1)) := by
      set Gset := (Finset.Icc (D_cr + 1) m).biUnion (fun r =>
        letI : Fintype (MonicDegK K r) := fintypeMonicDegK K r
        ((Finset.univ : Finset (MonicDegK K r)).image Subtype.val).filter (fun G => IsCoprime G c1 ∧ IsCoprime G c2))
      have hcovA : S_A ⊆ Gset.biUnion (fun G =>
          ((Finset.univ : Finset (MonicDegK K m)).filter (fun M => G ∣ c1 * M.1 + w1)) ×ˢ
          ((Finset.univ : Finset (MonicDegK K m)).filter (fun M => G ∣ c2 * M.1 + w2))) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hle := (Finset.mem_filter.mp hp).2
        set g := EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)
        have hg0 : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
        set G := monicizePolyK g
        have hGm : G.Monic := monicizePolyK_monic hg0
        have hGd : G.natDegree = g.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))
        have hG1 : G ∣ c1 * p.1.1 + w1 := by
          have hu : IsUnit (Polynomial.C g.leadingCoeff⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))
          exact hu.mul_left_dvd.mpr (EuclideanDomain.gcd_dvd_left _ _)
        have hG2 : G ∣ c2 * p.2.1 + w2 := by
          have hu : IsUnit (Polynomial.C g.leadingCoeff⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))
          exact hu.mul_left_dvd.mpr (EuclideanDomain.gcd_dvd_right _ _)
        have hGc1 : IsCoprime G c1 := by
          have h1 : IsCoprime (c1 * p.1.1 + w1) c1 := by rw [add_comm]; exact hcop1.symm.add_mul_left_left p.1.1
          rcases hG1 with ⟨Q, hQ⟩; rw [hQ] at h1; exact h1.of_mul_left_left
        have hGc2 : IsCoprime G c2 := by
          have h1 : IsCoprime (c2 * p.2.1 + w2) c2 := by rw [add_comm]; exact hcop2.symm.add_mul_left_left p.2.1
          rcases hG2 with ⟨Q, hQ⟩; rw [hQ] at h1; exact h1.of_mul_left_left
        have hGmem : G ∈ Gset := by
          refine Finset.mem_biUnion.mpr ⟨G.natDegree, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          let _ : Fintype (MonicDegK K G.natDegree) := fintypeMonicDegK K G.natDegree
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _, rfl⟩, hGc1, hGc2⟩
        exact Finset.mem_biUnion.mpr ⟨G, hGmem, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG2⟩⟩⟩
      have h1 : (S_A.card : ℝ) ≤ ∑ r ∈ Finset.Icc (D_cr + 1) m, ((qK K : ℝ) ^ m) ^ 2 * ((qK K : ℝ) ^ r)⁻¹ := by
        have hnat : S_A.card ≤ ∑ G ∈ Gset,
            ((Finset.univ : Finset (MonicDegK K m)).filter (fun M => G ∣ c1 * M.1 + w1)).card *
            ((Finset.univ : Finset (MonicDegK K m)).filter (fun M => G ∣ c2 * M.1 + w2)).card := by
          refine ((Finset.card_le_card hcovA).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun G _ => by rw [Finset.card_product]))
        have hR : (S_A.card : ℝ) ≤ ∑ G ∈ Gset, ((qK K : ℝ) ^ m) ^ 2 * ((qK K : ℝ) ^ G.natDegree)⁻¹ ^ 2 := by
          refine (by exact_mod_cast hnat : _ ≤ ∑ G ∈ Gset,
            (((Finset.univ : Finset (MonicDegK K m)).filter (fun M => G ∣ c1 * M.1 + w1)).card : ℝ) *
            (((Finset.univ : Finset (MonicDegK K m)).filter (fun M => G ∣ c2 * M.1 + w2)).card : ℝ)).trans ?_
          refine Finset.sum_le_sum (fun G hG => ?_)
          obtain ⟨r, hr, hGf⟩ := Finset.mem_biUnion.mp hG
          obtain ⟨hGim, hGc1, hGc2⟩ := Finset.mem_filter.mp hGf
          obtain ⟨Gsub, _, rfl⟩ := Finset.mem_image.mp hGim
          have hrm := (Finset.mem_Icc.mp hr).2
          rw [card_monicDegK_ap_dvd_eq Gsub.2.1 hGc1 (Gsub.2.2.symm ▸ hrm),
            card_monicDegK_ap_dvd_eq Gsub.2.1 hGc2 (Gsub.2.2.symm ▸ hrm), Gsub.2.2]
          have hpow : ((qK K : ℝ) ^ (m - r)) = (qK K : ℝ) ^ m * ((qK K : ℝ) ^ r)⁻¹ := by
            rw [← mul_inv_cancel_right₀ (by positivity : (qK K : ℝ) ^ r ≠ 0) ((qK K : ℝ) ^ (m - r)), ← pow_add, Nat.sub_add_cancel hrm]
          push_cast; rw [hpow]; ring_nf; exact le_rfl
        refine hR.trans ?_; unfold Gset
        rw [Finset.sum_biUnion]
        · refine Finset.sum_le_sum (fun r _ => ?_)
          let _ : Fintype (MonicDegK K r) := fintypeMonicDegK K r
          calc _ ≤ ∑ G ∈ (Finset.univ : Finset (MonicDegK K r)).image Subtype.val, ((qK K : ℝ) ^ m) ^ 2 * ((qK K : ℝ) ^ G.natDegree)⁻¹ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = ∑ G : MonicDegK K r, ((qK K : ℝ) ^ m) ^ 2 * ((qK K : ℝ) ^ G.1.natDegree)⁻¹ ^ 2 :=
                Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
            _ = (qK K : ℝ) ^ r * (((qK K : ℝ) ^ m) ^ 2 * ((qK K : ℝ) ^ r)⁻¹ ^ 2) := by
                have hc : ∀ G : MonicDegK K r, ((qK K : ℝ) ^ m) ^ 2 * ((qK K : ℝ) ^ G.1.natDegree)⁻¹ ^ 2 =
                    ((qK K : ℝ) ^ m) ^ 2 * ((qK K : ℝ) ^ r)⁻¹ ^ 2 := fun G => by rw [G.2.2]
                simp_rw [hc, Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow]
            _ = ((qK K : ℝ) ^ m) ^ 2 * ((qK K : ℝ) ^ r)⁻¹ := by field_simp [hqpos.ne']
        · intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro G h1' h2'
          obtain ⟨M₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1').1
          obtain ⟨M₂, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2').1
          exact hne (by rw [← M₁.2.2, ← heq, M₂.2.2])
      refine h1.trans ?_; rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases hle : D_cr + 1 ≤ m
      · set x := (qK K : ℝ)⁻¹
        have hxpos : 0 < x := by positivity
        have hx2 : x ≤ 1 / 2 := by dsimp only [x]; rw [one_div]; exact inv_anti₀ (by norm_num) h2q
        have hshift : (∑ r ∈ Finset.Icc (D_cr + 1) m, ((qK K : ℝ) ^ r)⁻¹) =
            x ^ (D_cr + 1) * ∑ t ∈ Finset.range (m - D_cr), x ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun r _ => r - (D_cr + 1))
            (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
            (fun r1 h1' r2 h2' heq => by have := Finset.mem_Icc.mp h1'; have := Finset.mem_Icc.mp h2'; omega)
            (fun t ht => ⟨t + (D_cr + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
            (fun r hr => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hr).1, inv_pow])
        rw [hshift, geom_sum_eq (by linarith)]
        have hsum_le2 : (x ^ (m - D_cr) - 1) / (x - 1) ≤ 2 := by
          rw [show (x ^ (m - D_cr) - 1) / (x - 1) = (1 - x ^ (m - D_cr)) / (1 - x) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
          rw [div_le_iff₀ (by linarith)]; linarith [pow_nonneg hxpos.le (m - D_cr)]
        calc x ^ (D_cr + 1) * ((x ^ (m - D_cr) - 1) / (x - 1)) ≤ x ^ (D_cr + 1) * 2 := mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
          _ = 2 / (qK K : ℝ) ^ (D_cr + 1) := by dsimp only [x]; rw [inv_pow]; ring
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hB : (S_B.card : ℝ) ≤ ((qK K : ℝ) ^ m) ^ 2 * (1 / (qK K : ℝ) ^ (m - k)) := by
      -- For each `M₁ ∈ MonicDegK K m`, every `p = (M₁, M₂) ∈ S_B` has a monic cofactor `W` of `c1 * M₁ + w1` with `deg W < k`
      -- such that `G = (c1 * M₁ + w1) /ₘ W` has `deg G > m`, `IsCoprime G c2`, and `G ∣ c2 * M₂ + w2` (`≤ 1` choice of `M₂`!)
      by_cases hk0 : k = 0
      · have hemp : S_B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          have hgt := (Finset.mem_filter.mp hp).2
          have hN1 := hN1_props p.1
          have hle := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)) hN1.1.ne_zero
          rw [hN1.2] at hle; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      have hcard_nat : S_B.card ≤ qK K ^ m * qK K ^ k := by
        set Wset := (Finset.range k).biUnion (fun w =>
          letI : Fintype (MonicDegK K w) := fintypeMonicDegK K w
          (Finset.univ : Finset (MonicDegK K w)).image Subtype.val)
        have hWcard : Wset.card ≤ qK K ^ k := by
          unfold Wset
          refine Finset.card_biUnion_le.trans ?_
          have hsum_q : (∑ w ∈ Finset.range k, qK K ^ w) ≤ qK K ^ k := by
            have hq2 : 2 ≤ qK K := two_le_qK (K := K)
            have hgeo : ∀ n : ℕ, (qK K - 1) * (∑ w ∈ Finset.range n, qK K ^ w) + 1 = qK K ^ n := fun n => by
              induction n with
              | zero => simp
              | succ n ih =>
                rw [Finset.sum_range_succ, mul_add]
                have hstep : (qK K - 1) * qK K ^ n + qK K ^ n = qK K ^ (n + 1) := by
                  rw [pow_succ', ← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ qK K)]
                omega
            have h1 := hgeo k
            have h2 : ∑ w ∈ Finset.range k, qK K ^ w ≤ (qK K - 1) * ∑ w ∈ Finset.range k, qK K ^ w :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          refine (Finset.sum_le_sum (fun w _ => ?_)).trans hsum_q
          let _ : Fintype (MonicDegK K w) := fintypeMonicDegK K w
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_monicDegK]
        have hmap_fib : ∀ p ∈ S_B, p.1 ∈ (Finset.univ : Finset (MonicDegK K m)) := fun _ _ => Finset.mem_univ _
        rw [Finset.card_eq_sum_card_fiberwise hmap_fib]
        calc ∑ M₁ : MonicDegK K m, (S_B.filter (fun p => p.1 = M₁)).card
            ≤ ∑ _M₁ : MonicDegK K m, Wset.card := Finset.sum_le_sum (fun M₁ _ => by
              -- Inject `p = (M₁, M₂) ∈ S_B.filter (·.1 = M₁)` into `Wset` via `W = (c1 * M₁ + w1) /ₘ monicizePolyK (gcd ...)`
              have hN1 := hN1_props M₁
              let fW : (MonicDegK K m × MonicDegK K m) → K[X] := fun p =>
                (c1 * M₁.1 + w1) /ₘ monicizePolyK (EuclideanDomain.gcd (c1 * M₁.1 + w1) (c2 * p.2.1 + w2))
              refine Finset.card_le_card_of_injOn fW ?_ ?_
              · intro p hp
                obtain ⟨hpB, hp1⟩ := Finset.mem_filter.mp hp; subst hp1
                have hgt := (Finset.mem_filter.mp hpB).2
                set g := EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)
                have hg0 : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
                set G := monicizePolyK g
                have hGm : G.Monic := monicizePolyK_monic hg0
                have hGd : G.natDegree = g.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))
                have hG1 : G ∣ c1 * p.1.1 + w1 :=
                  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_left _ _)
                have hdiv := Polynomial.modByMonic_add_div (c1 * p.1.1 + w1) G
                rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hG1, zero_add] at hdiv
                have hW0 : fW p ≠ 0 := fun h0 => hN1.1.ne_zero (by rw [← hdiv]; change G * fW p = 0; rw [h0, mul_zero])
                have hWm : (fW p).Monic := by
                  have hlc := congrArg Polynomial.leadingCoeff hdiv
                  rwa [Polynomial.leadingCoeff_mul, hGm.leadingCoeff, one_mul, hN1.1.leadingCoeff] at hlc
                have hWd : (fW p).natDegree < k := by
                  have hdg := congrArg Polynomial.natDegree hdiv
                  rw [Polynomial.natDegree_mul hGm.ne_zero hW0, hGd, hN1.2] at hdg; omega
                refine Finset.mem_biUnion.mpr ⟨(fW p).natDegree, Finset.mem_range.mpr hWd, ?_⟩
                let _ : Fintype (MonicDegK K (fW p).natDegree) := fintypeMonicDegK K (fW p).natDegree
                exact Finset.mem_image.mpr ⟨⟨fW p, hWm, rfl⟩, Finset.mem_univ _, rfl⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                obtain ⟨hpB1, h1eq⟩ := Finset.mem_filter.mp hp₁
                obtain ⟨hpB2, h2eq⟩ := Finset.mem_filter.mp hp₂
                have hp1_eq : p₁.1 = p₂.1 := h1eq.trans h2eq.symm
                -- Both `G₁` and `G₂` satisfy `G_i * (fW p_i) = c1 * M₁ + w1`, so `G₁ = G₂`!
                set g1 := EuclideanDomain.gcd (c1 * M₁.1 + w1) (c2 * p₁.2.1 + w2)
                set g2 := EuclideanDomain.gcd (c1 * M₁.1 + w1) (c2 * p₂.2.1 + w2)
                have hgt1 : m < g1.natDegree := by
                  have h := (Finset.mem_filter.mp hpB1).2; rwa [h1eq] at h
                have hgt2 : m < g2.natDegree := by
                  have h := (Finset.mem_filter.mp hpB2).2; rwa [h2eq] at h
                have hg10 : g1 ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt1; omega
                have hg20 : g2 ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt2; omega
                set G1 := monicizePolyK g1; set G2 := monicizePolyK g2
                have hG1m : G1.Monic := monicizePolyK_monic hg10; have hG2m : G2.Monic := monicizePolyK_monic hg20
                have hG1d : G1.natDegree = g1.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg10))
                have hG1_dvd1 : G1 ∣ c1 * M₁.1 + w1 :=
                  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg10)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_left _ _)
                have hG2_dvd1 : G2 ∣ c1 * M₁.1 + w1 :=
                  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg20)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_left _ _)
                have hd1 := Polynomial.modByMonic_add_div (c1 * M₁.1 + w1) G1
                rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG1m).mpr hG1_dvd1, zero_add] at hd1
                have hd2 := Polynomial.modByMonic_add_div (c1 * M₁.1 + w1) G2
                rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG2m).mpr hG2_dvd1, zero_add] at hd2
                have hW0 : fW p₁ ≠ 0 := fun h0 => hN1.1.ne_zero (by rw [← hd1]; change G1 * fW p₁ = 0; rw [h0, mul_zero])
                have hG_eq : G1 = G2 := mul_right_cancel₀ hW0 (by rw [hd1, heq, hd2])
                have hG1_dvd2_1 : G1 ∣ c2 * p₁.2.1 + w2 :=
                  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg10)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_right _ _)
                have hG1_dvd2_2 : G1 ∣ c2 * p₂.2.1 + w2 := by
                  rw [hG_eq]
                  exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg20)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_right _ _)
                have hG1cop2 : IsCoprime G1 c2 := by
                  have h1 : IsCoprime (c2 * p₁.2.1 + w2) c2 := by rw [add_comm]; exact hcop2.symm.add_mul_left_left p₁.2.1
                  rcases hG1_dvd2_1 with ⟨Q, hQ⟩; rw [hQ] at h1; exact h1.of_mul_left_left
                have hle1 := card_monicDegK_ap_dvd_le_one (d := m) (c' := c2) (w' := w2) hG1m hG1cop2 (by omega)
                have hp2_eq : p₁.2 = p₂.2 := Finset.card_le_one.mp hle1
                  p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁.2, hG1_dvd2_1⟩)
                  p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p₂.2, hG1_dvd2_2⟩)
                exact Prod.ext hp1_eq hp2_eq)
          _ = qK K ^ m * Wset.card := by rw [Finset.sum_const, Finset.card_univ, card_monicDegK, smul_eq_mul]
          _ ≤ qK K ^ m * qK K ^ k := Nat.mul_le_mul_left _ hWcard
      calc (S_B.card : ℝ) ≤ (qK K : ℝ) ^ m * (qK K : ℝ) ^ k := by exact_mod_cast hcard_nat
        _ = ((qK K : ℝ) ^ m) ^ 2 * (1 / (qK K : ℝ) ^ (m - k)) := by
            have hpow : (qK K : ℝ) ^ m = (qK K : ℝ) ^ k * (qK K : ℝ) ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
            rw [sq, hpow]; field_simp [hqpos.ne']
    have hsplit_card : (S_all.card : ℝ) = (S_A.card : ℝ) + (S_B.card : ℝ) := by
      have hnat : S_all.card = S_A.card + S_B.card := by
        have hdisj : Disjoint S_A S_B := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext p
        simp only [S_A, S_B, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hp => if hle : (EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)).natDegree ≤ m
            then Or.inl ⟨hp, hle⟩ else Or.inr ⟨hp, not_le.mp hle⟩,
          fun h => h.elim And.left And.left⟩
      exact_mod_cast hnat
    change (S_all.card : ℝ) ≤ _
    rw [hsplit_card]; linarith
  have hcov_L : (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
      (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1) ⊆
      ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L))).biUnion (fun ij =>
        (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter (fun p =>
          D_cr < (EuclideanDomain.gcd (copPartPolyK (c ij.1) (split0K (a ij.1)) p.1.1)
            (copPartPolyK (c ij.2) (split0K (a ij.2)) p.2.1)).natDegree)) := by
    intro p hp; obtain ⟨i, j, hgt⟩ := (Finset.mem_filter.mp hp).2
    have hgt' : D_cr < (EuclideanDomain.gcd (copPartPolyK (c i) (split0K (a i)) p.1.1)
        (copPartPolyK (c j) (split0K (a j)) p.2.1)).natDegree := by
      set g := EuclideanDomain.gcd (copPartPolyK (c i) (split0K (a i)) p.1.1)
        (copPartPolyK (c j) (split0K (a j)) p.2.1)
      have hg0 : g ≠ 0 := fun h0 => by
        rw [h0, monicizePolyK, Polynomial.leadingCoeff_zero, inv_zero, map_zero, zero_mul, Polynomial.natDegree_zero] at hgt
        omega
      rwa [monicizePolyK, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))] at hgt
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((qK K : ℝ) ^ m) ^ 2)]
  have h1 : ((((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)).card : ℝ)) ≤
      ∑ ij ∈ ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L))),
        (((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter (fun p =>
          D_cr < (EuclideanDomain.gcd (copPartPolyK (c ij.1) (split0K (a ij.1)) p.1.1)
            (copPartPolyK (c ij.2) (split0K (a ij.2)) p.2.1)).natDegree)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov_L).trans Finset.card_biUnion_le
  calc _ ≤ ∑ _ij ∈ ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L))),
          ((qK K : ℝ) ^ m) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1) + 1 / (qK K : ℝ) ^ (m - k)) :=
        h1.trans (Finset.sum_le_sum (fun ij _ => hpair ij.1 ij.2))
    _ = (L : ℝ) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1) + 1 / (qK K : ℝ) ^ (m - k)) * ((qK K : ℝ) ^ m) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **Dilated Cross-GCD Bad-Pair Density (Odd, `degreeLT K (m + 1) × degreeLT K (m + 1)`)**. -/
theorem card_badDilCrossGcd_odd_le {L m k H_a D_cr : ℕ} {c a : Fin L → K[X]}
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a)
    (hmH : H_a < m + 1) (hkm : k ≤ m + 1) :
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
        (fun p => (∀ i : Fin L, copPartPolyK (c i) (split0K (a i)) p.1.1 ≠ 0 ∧ copPartPolyK (c i) (split0K (a i)) p.2.1 ≠ 0) ∧
          HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
      (L : ℝ) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1) + 1 / (qK K : ℝ) ^ (m + 1 - k)) := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  let D : ℕ := m + 1
  have hsp0 : ∀ i, (split0K (a i)).natDegree ≤ H_a := fun i => by
    by_cases hz : split0K (a i) = 0; · simp [hz]
    · have hle : 2 * (split0K (a i)).natDegree ≤ (a i).natDegree := by
        have hc0 : (a i).coeff (2 * (split0K (a i)).natDegree) ≠ 0 := by
          have := coeff_split0K (a i) (split0K (a i)).natDegree; intro h; rw [h, map_zero] at this
          exact Polynomial.leadingCoeff_ne_zero.mpr hz this
        exact Polynomial.le_natDegree_of_ne_zero hc0
      have := ha i; omega
  have hpair : ∀ i j : Fin L,
      (((Finset.univ : Finset (Polynomial.degreeLT K D × Polynomial.degreeLT K D)).filter (fun p =>
        copPartPolyK (c i) (split0K (a i)) p.1.1 ≠ 0 ∧ copPartPolyK (c j) (split0K (a j)) p.2.1 ≠ 0 ∧
        D_cr < (EuclideanDomain.gcd (copPartPolyK (c i) (split0K (a i)) p.1.1)
          (copPartPolyK (c j) (split0K (a j)) p.2.1)).natDegree)).card : ℝ) ≤
        ((qK K : ℝ) ^ D) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1) + 1 / (qK K : ℝ) ^ (D - k)) := fun i j => by
    set c1 := copDilK (c i) (split0K (a i)); set w1 := copShiftK (c i) (split0K (a i))
    set c2 := copDilK (c j) (split0K (a j)); set w2 := copShiftK (c j) (split0K (a j))
    have hg1 := dilGcdK_props (hc i).1 (split0K (a i))
    have hg2 := dilGcdK_props (hc j).1 (split0K (a j))
    have hc1m := hg1.2.2.2.2.1; have hcop1 := hg1.2.2.2.2.2.2.2.2
    have hc2m := hg2.2.2.2.2.1; have hcop2 := hg2.2.2.2.2.2.2.2.2
    have hc1k : c1.natDegree ≤ k := hg1.2.2.2.2.2.1.trans (hc i).2
    have hw1_lt : w1.natDegree < D := by
      by_cases h0 : w1 = 0; · rw [h0, Polynomial.natDegree_zero]; omega
      · have hne : split0K (a i) ≠ 0 := fun hz => h0 (by
          have h : dilGcdK (c i) (split0K (a i)) * w1 = 0 := hg1.2.2.2.2.2.2.2.1.trans hz
          exact (mul_eq_zero.mp h).resolve_left hg1.1.ne_zero)
        exact lt_of_le_of_lt (Polynomial.natDegree_le_of_dvd ⟨dilGcdK (c i) (split0K (a i)), by rw [mul_comm, hg1.2.2.2.2.2.2.2.1]⟩ hne) (by have := hsp0 i; omega)
    have hN1_deg : ∀ F : Polynomial.degreeLT K D, (c1 * F.1 + w1).natDegree < k + D := fun F => by
      refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ (by omega))
      by_cases h0 : F.1 = 0
      · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
      · exact Polynomial.natDegree_mul_le.trans_lt (by have := natDegree_lt_of_mem_degreeLTK F.2 h0; omega)
    set S_all := (Finset.univ : Finset (Polynomial.degreeLT K D × Polynomial.degreeLT K D)).filter (fun p =>
      c1 * p.1.1 + w1 ≠ 0 ∧ c2 * p.2.1 + w2 ≠ 0 ∧
      D_cr < (EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)).natDegree)
    set S_A := S_all.filter (fun p => (EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)).natDegree ≤ D)
    set S_B := S_all.filter (fun p => D < (EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)).natDegree)
    have hA : (S_A.card : ℝ) ≤ ((qK K : ℝ) ^ D) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1)) := by
      set Gset := (Finset.Icc (D_cr + 1) D).biUnion (fun r =>
        letI : Fintype (MonicDegK K r) := fintypeMonicDegK K r
        ((Finset.univ : Finset (MonicDegK K r)).image Subtype.val).filter (fun G => IsCoprime G c1 ∧ IsCoprime G c2))
      have hcovA : S_A ⊆ Gset.biUnion (fun G =>
          ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => G ∣ c1 * F.1 + w1)) ×ˢ
          ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => G ∣ c2 * F.1 + w2))) := by
        intro p hp
        have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2
        have hle := (Finset.mem_filter.mp hp).2
        set g := EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)
        have hg0 : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
        set G := monicizePolyK g
        have hGm : G.Monic := monicizePolyK_monic hg0
        have hGd : G.natDegree = g.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))
        have hG1 : G ∣ c1 * p.1.1 + w1 :=
          (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))).mul_left_dvd.mpr
            (EuclideanDomain.gcd_dvd_left _ _)
        have hG2 : G ∣ c2 * p.2.1 + w2 :=
          (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))).mul_left_dvd.mpr
            (EuclideanDomain.gcd_dvd_right _ _)
        have hGc1 : IsCoprime G c1 := by
          have h1 : IsCoprime (c1 * p.1.1 + w1) c1 := by rw [add_comm]; exact hcop1.symm.add_mul_left_left p.1.1
          rcases hG1 with ⟨Q, hQ⟩; rw [hQ] at h1; exact h1.of_mul_left_left
        have hGc2 : IsCoprime G c2 := by
          have h1 : IsCoprime (c2 * p.2.1 + w2) c2 := by rw [add_comm]; exact hcop2.symm.add_mul_left_left p.2.1
          rcases hG2 with ⟨Q, hQ⟩; rw [hQ] at h1; exact h1.of_mul_left_left
        have hGmem : G ∈ Gset := by
          refine Finset.mem_biUnion.mpr ⟨G.natDegree, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          let _ : Fintype (MonicDegK K G.natDegree) := fintypeMonicDegK K G.natDegree
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _, rfl⟩, hGc1, hGc2⟩
        exact Finset.mem_biUnion.mpr ⟨G, hGmem, Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG2⟩⟩⟩
      have h1 : (S_A.card : ℝ) ≤ ∑ r ∈ Finset.Icc (D_cr + 1) D, ((qK K : ℝ) ^ D) ^ 2 * ((qK K : ℝ) ^ r)⁻¹ := by
        have hnat : S_A.card ≤ ∑ G ∈ Gset,
            ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => G ∣ c1 * F.1 + w1)).card *
            ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => G ∣ c2 * F.1 + w2)).card := by
          refine ((Finset.card_le_card hcovA).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun G _ => by rw [Finset.card_product]))
        have hR : (S_A.card : ℝ) ≤ ∑ G ∈ Gset, ((qK K : ℝ) ^ D) ^ 2 * ((qK K : ℝ) ^ G.natDegree)⁻¹ ^ 2 := by
          refine (by exact_mod_cast hnat : _ ≤ ∑ G ∈ Gset,
            (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => G ∣ c1 * F.1 + w1)).card : ℝ) *
            (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => G ∣ c2 * F.1 + w2)).card : ℝ)).trans ?_
          refine Finset.sum_le_sum (fun G hG => ?_)
          obtain ⟨r, hr, hGf⟩ := Finset.mem_biUnion.mp hG
          obtain ⟨hGim, hGc1, hGc2⟩ := Finset.mem_filter.mp hGf
          obtain ⟨Gsub, _, rfl⟩ := Finset.mem_image.mp hGim
          have hrD := (Finset.mem_Icc.mp hr).2
          rw [card_degreeLTK_ap_dvd_eq Gsub.2.1 hGc1 (Gsub.2.2.symm ▸ hrD),
            card_degreeLTK_ap_dvd_eq Gsub.2.1 hGc2 (Gsub.2.2.symm ▸ hrD), Gsub.2.2]
          have hpow : ((qK K : ℝ) ^ (D - r)) = (qK K : ℝ) ^ D * ((qK K : ℝ) ^ r)⁻¹ := by
            rw [← mul_inv_cancel_right₀ (by positivity : (qK K : ℝ) ^ r ≠ 0) ((qK K : ℝ) ^ (D - r)), ← pow_add, Nat.sub_add_cancel hrD]
          push_cast; rw [hpow]; ring_nf; exact le_rfl
        refine hR.trans ?_; unfold Gset
        rw [Finset.sum_biUnion]
        · refine Finset.sum_le_sum (fun r _ => ?_)
          let _ : Fintype (MonicDegK K r) := fintypeMonicDegK K r
          calc _ ≤ ∑ G ∈ (Finset.univ : Finset (MonicDegK K r)).image Subtype.val, ((qK K : ℝ) ^ D) ^ 2 * ((qK K : ℝ) ^ G.natDegree)⁻¹ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = ∑ G : MonicDegK K r, ((qK K : ℝ) ^ D) ^ 2 * ((qK K : ℝ) ^ G.1.natDegree)⁻¹ ^ 2 :=
                Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
            _ = (qK K : ℝ) ^ r * (((qK K : ℝ) ^ D) ^ 2 * ((qK K : ℝ) ^ r)⁻¹ ^ 2) := by
                have hc : ∀ G : MonicDegK K r, ((qK K : ℝ) ^ D) ^ 2 * ((qK K : ℝ) ^ G.1.natDegree)⁻¹ ^ 2 =
                    ((qK K : ℝ) ^ D) ^ 2 * ((qK K : ℝ) ^ r)⁻¹ ^ 2 := fun G => by rw [G.2.2]
                simp_rw [hc, Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow]
            _ = ((qK K : ℝ) ^ D) ^ 2 * ((qK K : ℝ) ^ r)⁻¹ := by field_simp [hqpos.ne']
        · intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro G h1' h2'
          obtain ⟨M₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1').1
          obtain ⟨M₂, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2').1
          exact hne (by rw [← M₁.2.2, ← heq, M₂.2.2])
      refine h1.trans ?_; rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      by_cases hle : D_cr + 1 ≤ D
      · set x := (qK K : ℝ)⁻¹
        have hxpos : 0 < x := by positivity
        have hx2 : x ≤ 1 / 2 := by dsimp only [x]; rw [one_div]; exact inv_anti₀ (by norm_num) h2q
        have hshift : (∑ r ∈ Finset.Icc (D_cr + 1) D, ((qK K : ℝ) ^ r)⁻¹) =
            x ^ (D_cr + 1) * ∑ t ∈ Finset.range (D - D_cr), x ^ t := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun r _ => r - (D_cr + 1))
            (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
            (fun r1 h1' r2 h2' heq => by have := Finset.mem_Icc.mp h1'; have := Finset.mem_Icc.mp h2'; omega)
            (fun t ht => ⟨t + (D_cr + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
            (fun r hr => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hr).1, inv_pow])
        rw [hshift, geom_sum_eq (by linarith)]
        have hsum_le2 : (x ^ (D - D_cr) - 1) / (x - 1) ≤ 2 := by
          rw [show (x ^ (D - D_cr) - 1) / (x - 1) = (1 - x ^ (D - D_cr)) / (1 - x) by rw [← neg_div_neg_eq, neg_sub, neg_sub]]
          rw [div_le_iff₀ (by linarith)]; linarith [pow_nonneg hxpos.le (D - D_cr)]
        calc x ^ (D_cr + 1) * ((x ^ (D - D_cr) - 1) / (x - 1)) ≤ x ^ (D_cr + 1) * 2 := mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
          _ = 2 / (qK K : ℝ) ^ (D_cr + 1) := by dsimp only [x]; rw [inv_pow]; ring
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    have hB : (S_B.card : ℝ) ≤ ((qK K : ℝ) ^ D) ^ 2 * (1 / (qK K : ℝ) ^ (D - k)) := by
      by_cases hk0 : k = 0
      · have hemp : S_B = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          have hgt := (Finset.mem_filter.mp hp).2
          have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have hle := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)) hne1
          have := hN1_deg p.1; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      have hcard_nat : S_B.card ≤ qK K ^ D * qK K ^ k := by
        set Wset := (Finset.range k).biUnion (fun w =>
          letI : Fintype (MonicDegK K w) := fintypeMonicDegK K w
          (Finset.univ : Finset (MonicDegK K w)).image Subtype.val)
        have hWcard : Wset.card ≤ qK K ^ k := by
          unfold Wset
          refine Finset.card_biUnion_le.trans ?_
          have hsum_q : (∑ w ∈ Finset.range k, qK K ^ w) ≤ qK K ^ k := by
            have hq2 : 2 ≤ qK K := two_le_qK (K := K)
            have hgeo : ∀ n : ℕ, (qK K - 1) * (∑ w ∈ Finset.range n, qK K ^ w) + 1 = qK K ^ n := fun n => by
              induction n with
              | zero => simp
              | succ n ih =>
                rw [Finset.sum_range_succ, mul_add]
                have hstep : (qK K - 1) * qK K ^ n + qK K ^ n = qK K ^ (n + 1) := by
                  rw [pow_succ', ← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ qK K)]
                omega
            have h1 := hgeo k
            have h2 : ∑ w ∈ Finset.range k, qK K ^ w ≤ (qK K - 1) * ∑ w ∈ Finset.range k, qK K ^ w :=
              Nat.le_mul_of_pos_left _ (by omega)
            omega
          refine (Finset.sum_le_sum (fun w _ => ?_)).trans hsum_q
          let _ : Fintype (MonicDegK K w) := fintypeMonicDegK K w
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, card_monicDegK]
        have hmap_fib : ∀ p ∈ S_B, p.1 ∈ (Finset.univ : Finset (Polynomial.degreeLT K D)) := fun _ _ => Finset.mem_univ _
        rw [Finset.card_eq_sum_card_fiberwise hmap_fib]
        calc ∑ F₁ : Polynomial.degreeLT K D, (S_B.filter (fun p => p.1 = F₁)).card
            ≤ ∑ _F₁ : Polynomial.degreeLT K D, Wset.card := Finset.sum_le_sum (fun F₁ _ => by
              let fW : (Polynomial.degreeLT K D × Polynomial.degreeLT K D) → K[X] := fun p =>
                monicizePolyK ((c1 * F₁.1 + w1) /ₘ monicizePolyK (EuclideanDomain.gcd (c1 * F₁.1 + w1) (c2 * p.2.1 + w2)))
              refine Finset.card_le_card_of_injOn fW ?_ ?_
              · intro p hp
                obtain ⟨hpB, hp1⟩ := Finset.mem_filter.mp hp; subst hp1
                have hgt := (Finset.mem_filter.mp hpB).2
                have hne1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpB).1).2.1
                set g := EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)
                have hg0 : g ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
                set G := monicizePolyK g
                have hGm : G.Monic := monicizePolyK_monic hg0
                have hGd : G.natDegree = g.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))
                have hG1 : G ∣ c1 * p.1.1 + w1 :=
                  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_left _ _)
                have hdiv := Polynomial.modByMonic_add_div (c1 * p.1.1 + w1) G
                rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hG1, zero_add] at hdiv
                set Q := (c1 * p.1.1 + w1) /ₘ G
                have hQ0 : Q ≠ 0 := fun h0 => hne1 (by rw [← hdiv]; change G * Q = 0; rw [h0, mul_zero])
                have hWm : (fW p).Monic := monicizePolyK_monic hQ0
                have hWd : (fW p).natDegree < k := by
                  have hdg := congrArg Polynomial.natDegree hdiv
                  rw [Polynomial.natDegree_mul hGm.ne_zero hQ0, hGd] at hdg
                  have hlt := hN1_deg p.1
                  have hmon_d : (fW p).natDegree = Q.natDegree :=
                    Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0))
                  omega
                refine Finset.mem_biUnion.mpr ⟨(fW p).natDegree, Finset.mem_range.mpr hWd, ?_⟩
                let _ : Fintype (MonicDegK K (fW p).natDegree) := fintypeMonicDegK K (fW p).natDegree
                exact Finset.mem_image.mpr ⟨⟨fW p, hWm, rfl⟩, Finset.mem_univ _, rfl⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                obtain ⟨hpB1, h1eq⟩ := Finset.mem_filter.mp hp₁
                obtain ⟨hpB2, h2eq⟩ := Finset.mem_filter.mp hp₂
                have hp1_eq : p₁.1 = p₂.1 := h1eq.trans h2eq.symm
                have hne1 : c1 * F₁.1 + w1 ≠ 0 := by
                  have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hpB1).1).2.1; rwa [h1eq] at h
                set g1 := EuclideanDomain.gcd (c1 * F₁.1 + w1) (c2 * p₁.2.1 + w2)
                set g2 := EuclideanDomain.gcd (c1 * F₁.1 + w1) (c2 * p₂.2.1 + w2)
                have hgt1 : D < g1.natDegree := by
                  have h := (Finset.mem_filter.mp hpB1).2; rwa [h1eq] at h
                have hgt2 : D < g2.natDegree := by
                  have h := (Finset.mem_filter.mp hpB2).2; rwa [h2eq] at h
                have hg10 : g1 ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt1; omega
                have hg20 : g2 ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt2; omega
                set G1 := monicizePolyK g1; set G2 := monicizePolyK g2
                have hG1m : G1.Monic := monicizePolyK_monic hg10; have hG2m : G2.Monic := monicizePolyK_monic hg20
                have hG1d : G1.natDegree = g1.natDegree := Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg10))
                have hG1_dvd1 : G1 ∣ c1 * F₁.1 + w1 :=
                  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg10)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_left _ _)
                have hG2_dvd1 : G2 ∣ c1 * F₁.1 + w1 :=
                  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg20)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_left _ _)
                have hd1 := Polynomial.modByMonic_add_div (c1 * F₁.1 + w1) G1
                rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG1m).mpr hG1_dvd1, zero_add] at hd1
                have hd2 := Polynomial.modByMonic_add_div (c1 * F₁.1 + w1) G2
                rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG2m).mpr hG2_dvd1, zero_add] at hd2
                set Q1 := (c1 * F₁.1 + w1) /ₘ G1; set Q2 := (c1 * F₁.1 + w1) /ₘ G2
                have hQ10 : Q1 ≠ 0 := fun h0 => hne1 (by rw [← hd1]; change G1 * Q1 = 0; rw [h0, mul_zero])
                have hQ20 : Q2 ≠ 0 := fun h0 => hne1 (by rw [← hd2]; change G2 * Q2 = 0; rw [h0, mul_zero])
                have hlcQ : Q1.leadingCoeff = Q2.leadingCoeff := by
                  have h1 := congrArg Polynomial.leadingCoeff hd1
                  have h2 := congrArg Polynomial.leadingCoeff hd2
                  rw [Polynomial.leadingCoeff_mul, hG1m.leadingCoeff, one_mul] at h1
                  rw [Polynomial.leadingCoeff_mul, hG2m.leadingCoeff, one_mul] at h2
                  exact h1.trans h2.symm
                have hQ_eq : Q1 = Q2 := by
                  have hmeq : Polynomial.C Q1.leadingCoeff⁻¹ * Q1 = Polynomial.C Q2.leadingCoeff⁻¹ * Q2 := heq
                  rw [← hlcQ] at hmeq
                  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ10))) hmeq
                have hG_eq : G1 = G2 := mul_right_cancel₀ hQ10 (by rw [hd1, hQ_eq, hd2])
                have hG1_dvd2_1 : G1 ∣ c2 * p₁.2.1 + w2 :=
                  (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg10)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_right _ _)
                have hG1_dvd2_2 : G1 ∣ c2 * p₂.2.1 + w2 := by
                  rw [hG_eq]
                  exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg20)))).mul_left_dvd.mpr
                    (EuclideanDomain.gcd_dvd_right _ _)
                have hG1cop2 : IsCoprime G1 c2 := by
                  have h1 : IsCoprime (c2 * p₁.2.1 + w2) c2 := by rw [add_comm]; exact hcop2.symm.add_mul_left_left p₁.2.1
                  rcases hG1_dvd2_1 with ⟨Q, hQ⟩; rw [hQ] at h1; exact h1.of_mul_left_left
                have hle1 := card_degreeLTK_ap_dvd_le_one (D := D) (c' := c2) (w' := w2) hG1m hG1cop2 (by omega)
                have hp2_eq : p₁.2 = p₂.2 := Finset.card_le_one.mp hle1
                  p₁.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p₁.2, hG1_dvd2_1⟩)
                  p₂.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ p₂.2, hG1_dvd2_2⟩)
                exact Prod.ext hp1_eq hp2_eq)
          _ = qK K ^ D * Wset.card := by rw [Finset.sum_const, Finset.card_univ, card_degreeLTK, smul_eq_mul]
          _ ≤ qK K ^ D * qK K ^ k := Nat.mul_le_mul_left _ hWcard
      calc (S_B.card : ℝ) ≤ (qK K : ℝ) ^ D * (qK K : ℝ) ^ k := by exact_mod_cast hcard_nat
        _ = ((qK K : ℝ) ^ D) ^ 2 * (1 / (qK K : ℝ) ^ (D - k)) := by
            have hpow : (qK K : ℝ) ^ D = (qK K : ℝ) ^ k * (qK K : ℝ) ^ (D - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
            rw [sq, hpow]; field_simp [hqpos.ne']
    have hsplit_card : (S_all.card : ℝ) = (S_A.card : ℝ) + (S_B.card : ℝ) := by
      have hnat : S_all.card = S_A.card + S_B.card := by
        have hdisj : Disjoint S_A S_B := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext p
        simp only [S_A, S_B, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hp => if hle : (EuclideanDomain.gcd (c1 * p.1.1 + w1) (c2 * p.2.1 + w2)).natDegree ≤ D
            then Or.inl ⟨hp, hle⟩ else Or.inr ⟨hp, not_le.mp hle⟩,
          fun h => h.elim And.left And.left⟩
      exact_mod_cast hnat
    change (S_all.card : ℝ) ≤ _
    rw [hsplit_card]; linarith
  have hcov_L : (Finset.univ : Finset (Polynomial.degreeLT K D × Polynomial.degreeLT K D)).filter
      (fun p => (∀ i : Fin L, copPartPolyK (c i) (split0K (a i)) p.1.1 ≠ 0 ∧ copPartPolyK (c i) (split0K (a i)) p.2.1 ≠ 0) ∧
        HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1) ⊆
      ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L))).biUnion (fun ij =>
        (Finset.univ : Finset (Polynomial.degreeLT K D × Polynomial.degreeLT K D)).filter (fun p =>
          copPartPolyK (c ij.1) (split0K (a ij.1)) p.1.1 ≠ 0 ∧ copPartPolyK (c ij.2) (split0K (a ij.2)) p.2.1 ≠ 0 ∧
          D_cr < (EuclideanDomain.gcd (copPartPolyK (c ij.1) (split0K (a ij.1)) p.1.1)
            (copPartPolyK (c ij.2) (split0K (a ij.2)) p.2.1)).natDegree)) := by
    intro p hp; obtain ⟨hne, i, j, hgt⟩ := (Finset.mem_filter.mp hp).2
    have hgt' : D_cr < (EuclideanDomain.gcd (copPartPolyK (c i) (split0K (a i)) p.1.1)
        (copPartPolyK (c j) (split0K (a j)) p.2.1)).natDegree := by
      set g := EuclideanDomain.gcd (copPartPolyK (c i) (split0K (a i)) p.1.1)
        (copPartPolyK (c j) (split0K (a j)) p.2.1)
      have hg0 : g ≠ 0 := fun h0 => by
        rw [h0, monicizePolyK, Polynomial.leadingCoeff_zero, inv_zero, map_zero, zero_mul, Polynomial.natDegree_zero] at hgt
        omega
      rwa [monicizePolyK, Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))] at hgt
    exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hne i).1, (hne j).2, hgt'⟩⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((qK K : ℝ) ^ D) ^ 2)]
  have h1 : ((((Finset.univ : Finset (Polynomial.degreeLT K D × Polynomial.degreeLT K D)).filter
        (fun p => (∀ i : Fin L, copPartPolyK (c i) (split0K (a i)) p.1.1 ≠ 0 ∧ copPartPolyK (c i) (split0K (a i)) p.2.1 ≠ 0) ∧
          HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)).card : ℝ)) ≤
      ∑ ij ∈ ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L))),
        (((Finset.univ : Finset (Polynomial.degreeLT K D × Polynomial.degreeLT K D)).filter (fun p =>
          copPartPolyK (c ij.1) (split0K (a ij.1)) p.1.1 ≠ 0 ∧ copPartPolyK (c ij.2) (split0K (a ij.2)) p.2.1 ≠ 0 ∧
          D_cr < (EuclideanDomain.gcd (copPartPolyK (c ij.1) (split0K (a ij.1)) p.1.1)
            (copPartPolyK (c ij.2) (split0K (a ij.2)) p.2.1)).natDegree)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov_L).trans Finset.card_biUnion_le
  calc _ ≤ ∑ _ij ∈ ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L))),
          ((qK K : ℝ) ^ D) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1) + 1 / (qK K : ℝ) ^ (D - k)) :=
        h1.trans (Finset.sum_le_sum (fun ij _ => hpair ij.1 ij.2))
    _ = (L : ℝ) ^ 2 * (2 / (qK K : ℝ) ^ (D_cr + 1) + 1 / (qK K : ℝ) ^ (D - k)) * ((qK K : ℝ) ^ D) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end DilatedBadDensities

end Char2Chowla.Part31d
