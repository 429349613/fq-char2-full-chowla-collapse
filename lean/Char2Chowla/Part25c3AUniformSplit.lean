/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25a2ADensities
import Char2Chowla.Part25b2ZeroExtraStepQuadSarnak
import Char2Chowla.Part25c2DAPRegime2

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c3A: Shift-Uniform Multi-Fibre CRT Split & Zero-Extra-Step Walsh VdC Bridge

Implements Pillars 1 & 4 of Crown Jewel C3 (`lem_uniform_large_shift_walsh_linfty`):
1. `multi_fibre_crt_split_unif` replaces the global divisibility `badShiftPoly h ∣ R` by the
   fibre-local condition `∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)), P ∣ badShiftPoly h → P ∣ R`,
   so `unifSmallBadMod` carries **ZERO** `badShiftPoly` factor and has degree `≤ L * hstar + L * D₀`
   completely independent of `h`!
2. `subBox_twisted_le_unifVdCRhs`, `unif_odd_fibre_avg_le_vdc`, and `unif_even_fibre_avg_le_vdc`
   couple `UnifAdmissibleSplit` with the zero-extra-step degree-`≤ 2` ANF VdC engine from `Part25b2A`.
3. `unif_buildSplitOfTarget` and `unifSplitVdCRhs_le_of_params_raw` / `unifSplitVdCRhs_le_of_params`
   give shift-independent numeric VdC bounds.
-/

namespace Char2Chowla.Part25c3A

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25b1
open Char2Chowla.Part25b2A
open Char2Chowla.Part25b2
open scoped Classical

/-! ## §1. Shift-Uniform Multi-Fibre CRT Factorization (No `badShiftPoly ∣ R`) -/

private theorem list_prod_monic_u {Bs : List (ZMod 2)[X]} (hBs : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih => exact (hBs B List.mem_cons_self).mul (ih (fun Q hQ => hBs Q (List.mem_cons_of_mem B hQ)))

private theorem list_prod_isCoprime_u {Bs : List (ZMod 2)[X]} {M : (ZMod 2)[X]}
    (hBs : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih => exact (hBs B List.mem_cons_self).mul_left (ih (fun Q hQ => hBs Q (List.mem_cons_of_mem B hQ)))

private theorem chiProd_mul_u (Mof : (ZMod 2)[X] → (ZMod 2)[X]) (Uof : (ZMod 2)[X] → Finset (ZMod 2)[X])
    {A B : (ZMod 2)[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    chiProd Mof Uof (A * B) x = chiProd Mof Uof A x * chiProd Mof Uof B x := by
  unfold chiProd
  have hdisj : Disjoint (irredSupp A) (irredSupp B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSupp hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_mult_pos hPr hA).mpr (mult_pos_of_mem_irredSupp hPA))
      ((dvd_iff_mult_pos hPr hB).mpr (mult_pos_of_mem_irredSupp hPB)))
  have hun : irredSupp (A * B) = irredSupp A ∪ irredSupp B := by
    ext P; simp only [Finset.mem_union]; constructor
    · intro hP; have hPr := prime_of_mem_irredSupp hP
      rcases hPr.dvd_or_dvd ((dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mpr (mult_pos_of_mem_irredSupp hP)) with h1 | h2
      · exact Or.inl (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hA).mp h1)))
      · exact Or.inr (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hB).mp h2)))
    · rintro (hPA | hPB)
      · have hPr := prime_of_mem_irredSupp hPA
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mp
          (dvd_mul_of_dvd_left ((dvd_iff_mult_pos hPr hA).mpr (mult_pos_of_mem_irredSupp hPA)) B)))
      · have hPr := prime_of_mem_irredSupp hPB
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mp
          (dvd_mul_of_dvd_right ((dvd_iff_mult_pos hPr hB).mpr (mult_pos_of_mem_irredSupp hPB)) A)))
  rw [hun, Finset.prod_union hdisj]

private theorem chiProd_list_prod_u (Mof : (ZMod 2)[X] → (ZMod 2)[X]) (Uof : (ZMod 2)[X] → Finset (ZMod 2)[X])
    (x : (ZMod 2)[X] × (ZMod 2)[X]) {Bs : List (ZMod 2)[X]}
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProd Mof Uof Bs.prod x = (Bs.map (fun B => chiProd Mof Uof B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProd]
    have h1 : irredSupp (1 : (ZMod 2)[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false]; intro hP
      exact (prime_of_mem_irredSupp hP).not_dvd_one
        ((dvd_iff_mult_pos (prime_of_mem_irredSupp hP) one_ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_u (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod := (list_prod_isCoprime_u (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProd_mul_u Mof Uof hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

private theorem abs_finset_prod_le_one_u {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s); have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

private theorem multi_fibre_nonR_prod_eq_unif {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    {F₁ R Qstar : (ZMod 2)[X]} {Bs : List (ZMod 2)[X]}
    (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    (hbadR : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)), P ∣ badShiftPoly h → P ∣ R)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hQmon : Qstar.Monic)
    (hBs_pw : Bs.Pairwise IsCoprime) (hBsR : ∀ B ∈ Bs, IsCoprime B R)
    (hQR : IsCoprime Qstar R) (hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar)
    (hcover : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)), P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar)
    (hsub : ∀ P ∈ irredSupp (Bs.prod * Qstar), ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v)))
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    let vOf : (ZMod 2)[X] → (ZMod 2)[X] := fun P =>
      if hex : ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v)) then Classical.choose hex else 0
    let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + vOf P
    let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (vOf P)
    (∏ v ∈ fibreShifts h,
      ∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiP (F₁ + v) (uShiftsAt h v) P x) =
      (Bs.map (fun B => chiProd Mof Uof B x)).prod * chiProd Mof Uof Qstar x := by
  intro vOf Mof Uof
  have hBpm := list_prod_monic_u hBs_mon
  have hcop_all : IsCoprime (Bs.prod * Qstar) R := (list_prod_isCoprime_u hBsR).mul_left hQR
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPoly h) → ∀ v₁ ∈ fibreShifts h, ∀ v₂ ∈ fibreShifts h,
      P ∣ F₁ + v₁ → P ∣ F₁ + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁ + v₁) + (F₁ + v₂) := by linear_combination -F₁ * Char2Chowla.Part17d.two_eq_zero_poly
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPoly_of_ne_fibre hv₁ hv₂ hne))
  have hdisj : ∀ v₁ ∈ fibreShifts h, ∀ v₂ ∈ fibreShifts h, v₁ ≠ v₂ →
      Disjoint ((irredSupp (sqfreePart (F₁ + v₁))).filter (fun P => ¬ (P ∣ R)))
               ((irredSupp (sqfreePart (F₁ + v₂))).filter (fun P => ¬ (P ∣ R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hP1 := Finset.mem_filter.mp h1; have hP2 := Finset.mem_filter.mp h2
    have hPpr := prime_of_mem_irredSupp hP1.1
    have hd1 : P ∣ F₁ + v₁ := (dvd_iff_mult_pos hPpr (hM_pos v₁ hv₁).1.ne_zero).mpr
      (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP1.1).1)
    have hd2 : P ∣ F₁ + v₂ := (dvd_iff_mult_pos hPpr (hM_pos v₂ hv₂).1.ne_zero).mpr
      (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP2.1).1)
    exact hne (hv_uniq P (fun hdb => hP1.2 (hbadR v₁ hv₁ P hP1.1 hdb)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R))) =
      irredSupp (Bs.prod * Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]; constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hPpr := prime_of_mem_irredSupp hPmem
      have hdvd : P ∣ Bs.prod * Qstar := by
        rcases hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPpr (hBpm.mul hQmon).ne_zero).mp hdvd))
    · intro hP; obtain ⟨v, hv, hPmem⟩ := hsub P hP; have hPpr := prime_of_mem_irredSupp hP
      have hPdvd : P ∣ Bs.prod * Qstar := (dvd_iff_mult_pos hPpr (hBpm.mul hQmon).ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShifts h, ∀ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R)), vOf P = v := by
    intro v hv P hP; have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + w)) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    rw [show vOf P = Classical.choose hex by dsimp only [vOf]; rw [dite_eq_left hex]]
    have hPpr := prime_of_mem_irredSupp hm.1
    exact hv_uniq P (fun hdb => hm.2 (hbadR v hv P hm.1 hdb)) (Classical.choose hex) hspec.1 v hv
      ((dvd_iff_mult_pos hPpr (hM_pos _ hspec.1).1.ne_zero).mpr (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hspec.2).1))
      ((dvd_iff_mult_pos hPpr (hM_pos v hv).1.ne_zero).mpr (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hm.1).1))
  have h1 : (∏ v ∈ fibreShifts h, ∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
      chiMultiP (F₁ + v) (uShiftsAt h v) P x) = chiProd Mof Uof (Bs.prod * Qstar) x := by
    unfold chiProd; rw [← hunion, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by dsimp only [Mof, Uof]; rw [hv_eq v hv P hP]))
  rw [h1, chiProd_mul_u Mof Uof hBpm.ne_zero hQmon.ne_zero (list_prod_isCoprime_u hBsQ), chiProd_list_prod_u Mof Uof x hBs_mon hBs_pw]

private noncomputable def unifMultiFibreR {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ R : (ZMod 2)[X])
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : ℤ :=
  ∏ v ∈ fibreShifts h,
    (∏ u ∈ uShiftsAt h v, chiSingleHcan (F₁ + v) u x) *
    (∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P ∣ R), chiMultiP (F₁ + v) (uShiftsAt h v) P x)

private theorem abs_unifMultiFibreR_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ R : (ZMod 2)[X])
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : |unifMultiFibreR h F₁ R x| ≤ 1 := by
  unfold unifMultiFibreR
  refine abs_finset_prod_le_one_u (fibreShifts h) _ (fun v _ => ?_)
  rw [abs_mul]
  set SR := (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P ∣ R)
  have h1 := abs_finset_prod_le_one_u (uShiftsAt h v) (fun u => chiSingleHcan (F₁ + v) u x) (fun _ _ => abs_chiSingleHcan_le_one _ _ _)
  have h2 := abs_finset_prod_le_one_u SR (fun P => chiMultiP (F₁ + v) (uShiftsAt h v) P x) (fun _ _ => abs_chiMultiP_le_one _ _ _ _)
  nlinarith [abs_nonneg (∏ u ∈ uShiftsAt h v, chiSingleHcan (F₁ + v) u x),
    abs_nonneg (∏ P ∈ SR, chiMultiP (F₁ + v) (uShiftsAt h v) P x)]

private theorem unifMultiFibreR_periodic {L : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ R : (ZMod 2)[X]}
    (hsqfR : ∀ v ∈ fibreShifts h, sqfullPart (F₁ + v) ∣ R)
    (x δ : (ZMod 2)[X] × (ZMod 2)[X]) (h1 : R ∣ δ.1) (h2 : R ∣ δ.2) :
    unifMultiFibreR h F₁ R (x + δ) = unifMultiFibreR h F₁ R x := by
  have hsub1 : (x + δ).1 - x.1 = δ.1 := add_sub_cancel_left x.1 δ.1
  have hsub2 : (x + δ).2 - x.2 = δ.2 := add_sub_cancel_left x.2 δ.2
  unfold unifMultiFibreR; refine Finset.prod_congr rfl (fun v hv => congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl (fun u _ => chiSingleHcan_periodic (hsqfR v hv) x δ h1 h2)
  · refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPR := (Finset.mem_filter.mp hP).2; have hPmon := monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero
    rw [chiMultiP_modByMonic, chiMultiP_modByMonic _ _ P x]
    exact congrArg (chiMultiP (F₁ + v) (uShiftsAt h v) P) (Prod.ext
      (Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon (hsub1.symm ▸ dvd_trans hPR h1))
      (Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon (hsub2.symm ▸ dvd_trans hPR h2)))

theorem multi_fibre_crt_split_unif {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {F₁ : (ZMod 2)[X]} (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {Sbox : Finset ((ZMod 2)[X] × (ZMod 2)[X])}
    (εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ Sbox, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcan (F₁ + v) u x *
          ∏ P ∈ irredSupp (sqfreePart (F₁ + v)), chiMultiP (F₁ + v) {u} P x)
    {R Qstar : (ZMod 2)[X]} {Bs : List (ZMod 2)[X]}
    (hbadR : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)), P ∣ badShiftPoly h → P ∣ R)
    (hsqfR : ∀ v ∈ fibreShifts h, sqfullPart (F₁ + v) ∣ R)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hQmon : Qstar.Monic)
    (hBs_pw : Bs.Pairwise IsCoprime) (hBsR : ∀ B ∈ Bs, IsCoprime B R)
    (hQR : IsCoprime Qstar R) (hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar)
    (hcover : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)), P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar)
    (hsub : ∀ P ∈ irredSupp (Bs.prod * Qstar), ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v))) :
    let vOf : (ZMod 2)[X] → (ZMod 2)[X] := fun P =>
      if hex : ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v)) then Classical.choose hex else 0
    let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + vOf P
    let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (vOf P)
    ∃ (ε : ℤ) (fR : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ),
      |ε| = 1 ∧ (∀ x, |fR x| ≤ 1) ∧
      (∀ x δ, R ∣ δ.1 → R ∣ δ.2 → fR (x + δ) = fR x) ∧
      (∀ P ∈ irredSupp (Bs.prod * Qstar),
        P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ 1 ≤ (Uof P).card ∧ (Uof P).card ≤ L ∧
        (∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))) ∧
      (∀ x ∈ Sbox,
        (∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) =
          ε * fR x * (Bs.map (fun B => chiProd Mof Uof B x)).prod * chiProd Mof Uof Qstar x) := by
  intro vOf Mof Uof
  have hBpm := list_prod_monic_u hBs_mon
  have hcop_all : IsCoprime (Bs.prod * Qstar) R := (list_prod_isCoprime_u hBsR).mul_left hQR
  have hPnb_of_mem : ∀ P ∈ irredSupp (Bs.prod * Qstar), ¬ (P ∣ badShiftPoly h) := by
    intro P hP hd; obtain ⟨v, hv, hPmem⟩ := hsub P hP; have hPpr := prime_of_mem_irredSupp hP
    have hPdvd : P ∣ Bs.prod * Qstar := (dvd_iff_mult_pos hPpr (hBpm.mul hQmon).ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
    exact hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd (hbadR v hv P hPmem hd))
  let ε : ℤ := ∏ v ∈ fibreShifts h, ∏ u ∈ uShiftsAt h v, εof v u
  have hε1 : |ε| = 1 := by
    unfold ε; rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun v _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun u _ => hε_abs v u))
  have hloc : ∀ P ∈ irredSupp (Bs.prod * Qstar),
      P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ 1 ≤ (Uof P).card ∧ (Uof P).card ≤ L ∧
      (∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) := by
    intro P hP; have hex := hsub P hP
    have hspec : vOf P ∈ fibreShifts h ∧ P ∈ irredSupp (sqfreePart (F₁ + vOf P)) := by
      dsimp only [vOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hPpr := prime_of_mem_irredSupp hP; have hM0 := (hM_pos (vOf P) hspec.1).1.ne_zero
    have hmem := Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hspec.2
    refine ⟨(dvd_iff_mult_pos hPpr hM0).mpr (mult_pos_of_mem_irredSupp hmem.1), fun hsq => ?_,
      uShiftsAt_card_pos hspec.1, uShiftsAt_card_le h (vOf P), fun u₁ hu₁ u₂ hu₂ hne hd =>
        hPnb_of_mem P hP (dvd_trans hd (dvd_badShiftPoly_of_ne_uShift hspec.1 hu₁ hu₂ hne))⟩
    have hm1 : mult (Mof P) P = 1 := hmem.2
    have hm2 : 2 ≤ mult (Mof P) P := (pow_dvd_iff_mult_le hPpr hM0 2).mp hsq
    omega
  refine ⟨ε, unifMultiFibreR h F₁ R, hε1, abs_unifMultiFibreR_le_one h F₁ R, unifMultiFibreR_periodic hsqfR, hloc, fun x hx => ?_⟩
  rw [prod_muZMod2_eq_prod_fibres hinj]
  have hfib_eq : ∀ v ∈ fibreShifts h,
      (∏ u ∈ uShiftsAt h v, Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2)) =
      (∏ u ∈ uShiftsAt h v, εof v u) * (∏ u ∈ uShiftsAt h v, chiSingleHcan (F₁ + v) u x) *
      (∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P ∣ R), chiMultiP (F₁ + v) (uShiftsAt h v) P x) *
      (∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ R)), chiMultiP (F₁ + v) (uShiftsAt h v) P x) := fun v hv => by
    rw [Finset.prod_congr rfl (fun u hu => hsingle x hx v hv u hu), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_comm,
      Finset.prod_congr rfl (fun P _ => prod_chiMultiP_singleton (F₁ + v) (Finset.card_pos.mp (uShiftsAt_card_pos hv)) P x),
      ← Finset.prod_filter_mul_prod_filter_not (irredSupp (sqfreePart (F₁ + v))) (fun P => P ∣ R)]
    simp only [mul_assoc]
  rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    multi_fibre_nonR_prod_eq_unif hM_pos hbadR hBs_mon hQmon hBs_pw hBsR hQR hBsQ hcover hsub x]
  have hfR_eq : unifMultiFibreR h F₁ R x = (∏ v ∈ fibreShifts h, ∏ u ∈ uShiftsAt h v, chiSingleHcan (F₁ + v) u x) *
      (∏ v ∈ fibreShifts h, ∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P ∣ R), chiMultiP (F₁ + v) (uShiftsAt h v) P x) := by
    unfold unifMultiFibreR; rw [Finset.prod_mul_distrib]
  have hε_eq : ε = ∏ v ∈ fibreShifts h, ∏ u ∈ uShiftsAt h v, εof v u := rfl
  rw [hfR_eq, ← hε_eq]; simp only [mul_assoc]; rfl

/-! ## §2. `UnifAdmissibleSplit` & Zero-Extra-Step Degree-`≤ 2` ANF VdC Bridge -/

structure UnifAdmissibleSplit {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) (m_box j₀ : ℕ) where
  R : (ZMod 2)[X]
  Bs : List (ZMod 2)[X]
  Qstar : (ZMod 2)[X]
  hRm : R.Monic
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)), P ∣ badShiftPoly h → P ∣ R
  hsqfR : ∀ v ∈ fibreShifts h, sqfullPart (F₁ + v) ∣ R
  hBs_mon : ∀ B ∈ Bs, B.Monic
  hBs_pw : Bs.Pairwise IsCoprime
  hBsR : ∀ B ∈ Bs, IsCoprime B R
  hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar
  hBs_deg : ∀ B ∈ Bs, B.natDegree + j₀ ≤ m_box
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQR : IsCoprime Qstar R
  hQdeg_ge : (m_box + 1) / 2 ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < m_box
  hQdeg1 : 1 ≤ Qstar.natDegree
  hQ_large : ∀ P ∈ irredSupp Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ irredSupp B, j₀ < P.natDegree
  hcover : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)), P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSupp (Bs.prod * Qstar), ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v))

noncomputable def unifSplitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]}
    {m_box j₀ : ℕ} (S : UnifAdmissibleSplit h F₁ m_box j₀) : ℝ :=
  let t := S.Bs.length
  let k := 3 * t + 1
  let ω := (irredSupp S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ irredSupp (S.Bs[r.1]), (2 : ℝ) ^ (-(P.natDegree : ℤ))
  let diagT := (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (2 : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

theorem subBox_twisted_le_unifVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {F₁ : (ZMod 2)[X]} (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) x₀, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcan (F₁ + v) u x *
          ∏ P ∈ irredSupp (sqfreePart (F₁ + v)), chiMultiP (F₁ + v) {u} P x)
    (S : UnifAdmissibleSplit h F₁ m_box j₀)
    (Φ : (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe 2 Φ) :
    |∑ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) x₀,
        Part25b2A.boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)| ≤
      unifSplitVdCRhs S * (2 : ℝ) ^ m_box := by
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  obtain ⟨ε, fR, hε1, hfR1, hfR_per, hloc, hfac⟩ :=
    multi_fibre_crt_split_unif hinj hM_pos εof hε_abs hsingle S.hbadR S.hsqfR
      S.hBs_mon S.hQmon S.hBs_pw S.hBsR S.hQR S.hBsQ S.hcover S.hsub
  let vOf : (ZMod 2)[X] → (ZMod 2)[X] := fun P =>
    if hex : ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v)) then Classical.choose hex else 0
  let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + vOf P
  let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (vOf P)
  have hBpm := list_prod_monic_u S.hBs_mon
  let data : FibreSplitData := {
    α := α, β := β, hbal := hbal, x₀ := x₀, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar, fR := fR, compM := Mof, compU := Uof,
    hRm := S.hRm, hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := hfR1, hfR_inv := fun x t₁ t₂ => hfR_per x (S.R * t₁, S.R * t₂) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩,
    hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
    hQmon := S.hQmon, hQsqf := S.hQsqf, hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
    hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
    hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
    hQ_good := fun P hP => by
      have hPm := prime_of_mem_irredSupp hP
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((dvd_iff_mult_pos hPm S.hQmon.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)) _
      have hPmem : P ∈ irredSupp (S.Bs.prod * S.Qstar) := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPm (hBpm.mul S.hQmon).ne_zero).mp hPQ))
      obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
      exact ⟨h1, h2, S.hQ_large P hP, Finset.card_pos.mp h3, h4, h5⟩,
    hB_U := fun r P hP => by
      have hPm := prime_of_mem_irredSupp hP; have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((dvd_iff_mult_pos hPm (S.hBs_mon _ hBr).ne_zero).mpr (mult_pos_of_mem_irredSupp hP)) (List.dvd_prod hBr)) _
      have hPmem : P ∈ irredSupp (S.Bs.prod * S.Qstar) := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPm (hBpm.mul S.hQmon).ne_zero).mp hPB))
      exact (hloc P hPmem).2.2.2.1 }
  let Φx : (ZMod 2)[X] × (ZMod 2)[X] → ZMod 2 := fun x => Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2)
  have hsum_abs : |∑ x ∈ subBox α β x₀, Part25b2A.boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)| =
      |Part25b2A.subBoxTwistedSum data (Part25b2A.boolPhase Φx)| := by
    have hprod_fin : ∀ x, (S.Bs.map (fun B => chiProd Mof Uof B x)).prod = ∏ r : Fin S.Bs.length, chiProd Mof Uof (S.Bs[r.1]) x := fun x => by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    have hsum_eq : (∑ x ∈ subBox α β x₀, Part25b2A.boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)) =
        (ε : ℝ) * Part25b2A.subBoxTwistedSum data (Part25b2A.boolPhase Φx) := by
      unfold Part25b2A.subBoxTwistedSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hf := hfac x hx; rw [hprod_fin x] at hf; rw [hf]
      change Part25b2A.boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
        (((ε * fR x * ∏ r : Fin S.Bs.length, chiProd Mof Uof (S.Bs[r.1]) x) * chiProd Mof Uof S.Qstar x : ℤ) : ℝ) =
        (ε : ℝ) * (((fR x * (∏ r : Fin S.Bs.length, chiProd Mof Uof (S.Bs[r.1]) x) * chiProd Mof Uof S.Qstar x : ℤ) : ℝ) *
          Part25b2A.boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2))
      push_cast; ring
    rw [hsum_eq, abs_mul, show |(ε : ℝ)| = 1 by exact_mod_cast hε1, one_mul]
  have hΦ' : ANFDegreeLe (3 * S.Bs.length + 2 + 0) Φ := anf_mono (by omega) hΦ
  have hvdc := prop_multifibre_vdc_twisted_extra data 0 Φx (pulledBack_anfDegreeLe hΦ' F₁)
  have hmBox : data.mBox = m_box := hαβ
  have hroot : |Part25b2A.subBoxTwistedSum data (Part25b2A.boolPhase Φx)| / (2 : ℝ) ^ m_box ≤
      (extraStepVdCRHS data 0) ^ (1 / ((2 ^ (3 * S.Bs.length + 1) : ℕ) : ℝ)) := by
    have hpow : (|Part25b2A.subBoxTwistedSum data (Part25b2A.boolPhase Φx)| / (2 : ℝ) ^ m_box) ^ (2 ^ (3 * S.Bs.length + 1)) ≤
        extraStepVdCRHS data 0 := by simpa [hmBox, FibreSplitData.kSteps] using hvdc
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ (3 * S.Bs.length + 1) : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : ((2 ^ (3 * S.Bs.length + 1) : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
    exact hle
  rw [hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m_box)]
  refine hroot.trans_eq ?_
  unfold unifSplitVdCRhs extraStepVdCRHS FibreSplitData.diagTerm FibreSplitData.divTerm
    FibreSplitData.maxBinInv FibreSplitData.omegaStar FibreSplitData.kSteps
  simp only [add_zero, hmBox]; rfl

/-! ## §3. Odd & Even Fibre Reduction to `unifSplitVdCRhs` (Arbitrary Large Shifts) -/

theorem unif_odd_fibre_avg_le_vdc {L m j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    (hm : 1 ≤ m) (hdeg : ∀ i : Fin L, (h i).natDegree < 2 * m + 1)
    {F₁ : MonicDeg m} (S : UnifAdmissibleSplit h F₁.1 (m + 1) j₀)
    (γ : (ZMod 2)[X] →+ ZMod 2) :
    |oddTwistedFibreSum h m F₁.1 γ| / (2 : ℝ) ^ (m + 1) ≤ unifSplitVdCRhs S := by
  have hsp : ∀ i : Fin L, (Char2Chowla.Part5.split0 (h i)).natDegree ≤ m ∧ (Char2Chowla.Part5.split1 (h i)).natDegree < m := fun i => by
    have h1 := hdeg i
    refine ⟨?_, ?_⟩
    · by_contra hgt; push Not at hgt
      have hnz : (Char2Chowla.Part5.split0 (h i)).coeff (Char2Chowla.Part5.split0 (h i)).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz, Polynomial.natDegree_zero] at hgt; omega)
      rw [Char2Chowla.Part17d.coeff_split0_eq] at hnz
      exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    · by_contra hgt; push Not at hgt
      have hnz : (Char2Chowla.Part5.split1 (h i)).coeff (Char2Chowla.Part5.split1 (h i)).natDegree ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz, Polynomial.natDegree_zero] at hgt; omega)
      rw [Char2Chowla.Part17d.coeff_split1_eq] at hnz
      exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hsp i).2)
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact (hsp i).2), F₁.2.2]; omega⟩
  set α := (m + 1 + 1) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hbij : oddTwistedFibreSum h m F₁.1 γ =
      ∑ x ∈ subBox α β 0, Part25b2A.boolPhase γ (frobNormMap x ^ 2 + Polynomial.X * F₁.1 ^ 2) *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ) := by
    unfold oddTwistedFibreSum
    refine Finset.sum_bij (fun F₀ _ => splitPair F₀.1)
      (fun F₀ _ => (mem_subBox_zero_iff_frobNormMap_mem hbal _).mpr (by rw [frobNormMap_splitPair, hαβ]; exact F₀.2))
      (fun F₀₁ _ F₀₂ _ heq => Subtype.ext (by rw [← frobNormMap_splitPair F₀₁.1, ← frobNormMap_splitPair F₀₂.1, heq]))
      (fun x hx => ⟨⟨frobNormMap x, by rw [← hαβ]; exact (mem_subBox_zero_iff_frobNormMap_mem hbal x).mp hx⟩,
        Finset.mem_univ _, splitPair_frobNormMap x⟩)
      (fun F₀ _ => by rw [frobNormMap_splitPair])
  rw [hbij, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
  refine subBox_twisted_le_unifVdCRhs hinj hM_pos 0 (fun _ _ => oddInfSign m) (fun _ _ => abs_oddInfSign m) ?_ S γ (anf_mono (by decide) (anf_addHom γ))
  intro x hx v hv u hu
  obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
  have hvi : Char2Chowla.Part5.split1 (h i) = v := (Finset.mem_filter.mp hi_f).2
  have hMd : (F₁.1 + v).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2, ← hvi]; exact (hsp i).2), F₁.2.2]
  have hfx_le : (frobNormMap x).natDegree ≤ m := by
    have hmem := (mem_subBox_zero_iff_frobNormMap_mem hbal x).mp hx; rw [hαβ] at hmem
    by_cases h0 : frobNormMap x = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have := Polynomial.mem_degreeLT.mp hmem; rw [Polynomial.degree_eq_natDegree h0] at this
      have : (frobNormMap x).natDegree < m + 1 := WithBot.coe_lt_coe.mp this; omega
  have hfu_le : (frobNormMap x + Char2Chowla.Part5.split0 (h i)).natDegree ≤ m :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hfx_le (hsp i).1)
  exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2 x (oddInfSign m)
    (fun W hcop hW => muZMod2_frob_single_odd hm hfu_le (hM_pos v hv).1 hMd hcop hW)

theorem unif_even_fibre_avg_le_vdc {L m K j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    (hK1 : 1 ≤ K) (h2Km : 4 * K ≤ m) (hdeg : ∀ i : Fin L, (h i).natDegree < 2 * m)
    {F₁ : (ZMod 2)[X]} (hM_rng : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ m - K ≤ (F₁ + v).natDegree ∧ (F₁ + v).natDegree < m)
    (S : UnifAdmissibleSplit h F₁ (m - (2 * K - 1)) j₀)
    (γ : (ZMod 2)[X] →+ ZMod 2) :
    |evenTwistedFibreSum h m F₁ γ| / (2 : ℝ) ^ m ≤ unifSplitVdCRhs S := by
  have hsp0 : ∀ i : Fin L, (Char2Chowla.Part5.split0 (h i)).natDegree < m := fun i => by
    have h1 := hdeg i; by_contra hgt; push Not at hgt
    have hnz : (Char2Chowla.Part5.split0 (h i)).coeff (Char2Chowla.Part5.split0 (h i)).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz, Polynomial.natDegree_zero] at hgt; omega)
    rw [Char2Chowla.Part17d.coeff_split0_eq] at hnz
    exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree := fun v hv =>
    ⟨(hM_rng v hv).1, by have := (hM_rng v hv).2.1; omega⟩
  refine abs_sum_monicDeg_real_le_subBox_avg hK1 (by omega)
    (fun F₀ => Part25b2A.boolPhase γ (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) *
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ))
    (unifSplitVdCRhs S) (fun F₀_base => ?_)
  let m_box := m - (2 * K - 1)
  have hαβ : (m_box + 1) / 2 + m_box / 2 = m_box := by omega
  have hbal : (m_box + 1) / 2 = m_box / 2 ∨ (m_box + 1) / 2 = m_box / 2 + 1 := by omega
  let εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun v u => evenInfSign (F₀_base.1 + u) (F₁ + v)
  refine subBox_twisted_le_unifVdCRhs hinj hM_pos (splitPair F₀_base.1) εof (fun _ _ => abs_evenInfSign _ _) ?_ S γ (anf_mono (by decide) (anf_addHom γ))
  intro x hx v hv u hu
  obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
  have hdu := hsp0 i
  have hFb_m : (F₀_base.1 + Char2Chowla.Part5.split0 (h i)).Monic :=
    F₀_base.2.1.add_of_left (by
      rw [Polynomial.degree_eq_natDegree F₀_base.2.1.ne_zero, F₀_base.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdu))
  have hFb_d : (F₀_base.1 + Char2Chowla.Part5.split0 (h i)).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₀_base.2.2]; exact hdu), F₀_base.2.2]
  have hdiff_lt : (frobNormMap x + F₀_base.1).natDegree < m_box := by
    have hx0 : x + splitPair F₀_base.1 ∈ subBox ((m_box + 1) / 2) (m_box / 2) 0 := by
      rw [mem_subBox_iff] at hx ⊢; simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.fst_add, Prod.snd_add]; exact hx
    have hfm := (mem_subBox_zero_iff_frobNormMap_mem hbal _).mp hx0
    rw [frobNormMap_add, frobNormMap_splitPair, hαβ] at hfm
    by_cases h0 : frobNormMap x + F₀_base.1 = 0
    · rw [h0, Polynomial.natDegree_zero]; dsimp only [m_box]; omega
    · have := Polynomial.mem_degreeLT.mp hfm; rw [Polynomial.degree_eq_natDegree h0] at this; exact WithBot.coe_lt_coe.mp this
  have hrew : frobNormMap x + Char2Chowla.Part5.split0 (h i) =
      (F₀_base.1 + Char2Chowla.Part5.split0 (h i)) + (frobNormMap x + F₀_base.1) := by
    calc _ = (frobNormMap x + Char2Chowla.Part5.split0 (h i)) + (F₀_base.1 + F₀_base.1) := by
          rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      _ = _ := by ring
  have hδ : m + (frobNormMap x + F₀_base.1).natDegree ≤ 2 * (F₁ + v).natDegree := by
    have := (hM_rng v hv).2.1; dsimp only [m_box] at hdiff_lt; omega
  exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2 x (εof v (Char2Chowla.Part5.split0 (h i)))
    (fun W hcop hW => by
      rw [hrew] at hcop hW ⊢
      exact muZMod2_frob_single_even hFb_m hFb_d (hM_pos v hv).1 (hM_pos v hv).2 (hM_rng v hv).2.2 hδ hcop hW)

/-! ## §4. Shift-Independent `unifSmallBadMod`, Split Builder & Numeric VdC Bounds -/

noncomputable def unifSmallBadMod {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) (j₀ : ℕ) : (ZMod 2)[X] :=
  (∏ v ∈ fibreShifts h, sqfullPart (F₁ + v)) *
    (∏ P ∈ (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀)), P)

noncomputable def unifLargePrimes {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) (j₀ : ℕ) : Finset (ZMod 2)[X] :=
  (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => j₀ < P.natDegree))

theorem unifSmallBadMod_props {L j₀ hstar D₀ : ℕ} (h : Fin L → (ZMod 2)[X]) {F₁ : (ZMod 2)[X]}
    (hsqf : ∀ v ∈ fibreShifts h, (sqfullPart (F₁ + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShifts h, (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀) :
    (unifSmallBadMod h F₁ j₀).Monic ∧
    (unifSmallBadMod h F₁ j₀).natDegree ≤ L * hstar + L * D₀ := by
  have hUsm_pr : ∀ P ∈ (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀)), Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  refine ⟨(Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_of_ne_zero (sqfullPart_ne_zero _))).mul
    (Polynomial.monic_prod_of_monic _ _ (fun P hP => monic_of_ne_zero (hUsm_pr P hP).ne_zero)), ?_⟩
  have h1 : (∏ v ∈ fibreShifts h, sqfullPart (F₁ + v)).natDegree ≤ L * hstar := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_of_ne_zero (sqfullPart_ne_zero _))]
    calc _ ≤ ∑ _v ∈ fibreShifts h, hstar := Finset.sum_le_sum (fun v hv => hsqf v hv)
      _ = (fibreShifts h).card * hstar := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
  have h2 : (∏ P ∈ (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀)), P).natDegree ≤ L * D₀ := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_ne_zero (hUsm_pr P hP).ne_zero)]
    have hbi : ∀ (s : Finset (ZMod 2)[X]) (t : (ZMod 2)[X] → Finset (ZMod 2)[X]),
        (∑ P ∈ s.biUnion t, P.natDegree) ≤ ∑ v ∈ s, ∑ P ∈ t v, P.natDegree := fun s t => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := Polynomial.natDegree); omega
    calc _ ≤ ∑ v ∈ fibreShifts h, ∑ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀), P.natDegree := hbi _ _
      _ ≤ ∑ _v ∈ fibreShifts h, D₀ := Finset.sum_le_sum (fun v hv => by
          have heq : (j0SmoothSqf j₀ (F₁ + v)).natDegree = ∑ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀), P.natDegree :=
            Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
          rw [← heq]; exact hsm v hv)
      _ = (fibreShifts h).card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * D₀ := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
  exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)

noncomputable def unif_buildSplitOfTarget {L m_box j₀ hstar D₀ : ℕ} (h : Fin L → (ZMod 2)[X]) {F₁ : (ZMod 2)[X]}
    (hsqf : ∀ v ∈ fibreShifts h, (sqfullPart (F₁ + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShifts h, (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀)
    (hnobad : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)), j₀ < P.natDegree → ¬ (P ∣ badShiftPoly h))
    (hRcap : 2 * (L * hstar + L * D₀) + 2 ≤ m_box)
    {T : Finset (ZMod 2)[X]} (hTsub : T ⊆ unifLargePrimes h F₁ j₀)
    (hTge : (m_box + 1) / 2 ≤ ∑ P ∈ T, P.natDegree) (hTlt : ∑ P ∈ T, P.natDegree < m_box)
    (hTpos : 1 ≤ ∑ P ∈ T, P.natDegree)
    (hrest : ∀ P ∈ unifLargePrimes h F₁ j₀ \ T, P.natDegree ≤ m_box - j₀) :
    UnifAdmissibleSplit h F₁ m_box j₀ := by
  let R := unifSmallBadMod h F₁ j₀
  have hRp := unifSmallBadMod_props h hsqf hsm
  have hLP_pr : ∀ P ∈ unifLargePrimes h F₁ j₀, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  have hLP_deg : ∀ P ∈ unifLargePrimes h F₁ j₀, j₀ < P.natDegree := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact (Finset.mem_filter.mp hPm).2
  have hLP_copR : ∀ P ∈ unifLargePrimes h F₁ j₀, IsCoprime P R := fun P hP => by
    have hPr := hLP_pr P hP; refine hPr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    rcases hPr.dvd_or_dvd hd with hsq | hsm'
    · obtain ⟨v, hv, hPv⟩ := prime_dvd_finset_prod hPr hsq
      have hPsf : P ∈ irredSupp (sqfreePart (F₁ + v)) := by
        obtain ⟨w, hw, hPw⟩ := Finset.mem_biUnion.mp hP
        by_cases hvw : v = w
        · subst hvw; exact (Finset.mem_filter.mp hPw).1
        · exfalso
          have hM0 : F₁ + w ≠ 0 := fun h0 => by
            have := (Finset.mem_filter.mp hPw).1; rw [h0] at this; exact absurd (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp this).1) (by simp [mult])
          have hd1 : P ∣ F₁ + w := (dvd_iff_mult_pos hPr hM0).mpr (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hPw).1).1)
          have hd2 : P ∣ F₁ + v := dvd_trans hPv (by
            by_cases hv0 : F₁ + v = 0; · rw [hv0]; exact dvd_zero _
            · exact ⟨sqfreePart (F₁ + v), (eq_sqfreePart_mul_sqfullPart hv0).trans (mul_comm _ _)⟩)
          have hsum : w + v = (F₁ + w) + (F₁ + v) := by linear_combination -F₁ * Char2Chowla.Part17d.two_eq_zero_poly
          exact hnobad w hw P (Finset.mem_filter.mp hPw).1 (Finset.mem_filter.mp hPw).2
            (dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_badShiftPoly_of_ne_fibre hw hv (Ne.symm hvw)))
      have hM0 : F₁ + v ≠ 0 := fun h0 => by
        rw [h0] at hPsf; exact absurd (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPsf).1) (by simp [mult])
      have hcop := isCoprime_sqfreePart_sqfullPart (F₁ + v)
      exact hPr.not_isUnit (hcop.isUnit_of_dvd' ((dvd_iff_mult_pos hPr (sqfreePart_ne_zero _)).mpr (mult_pos_of_mem_irredSupp hPsf)) hPv)
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod hPr hsm'
      obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ
      have hQpr := prime_of_mem_irredSupp (Finset.mem_filter.mp hQm).1
      rw [prime_dvd_prime_eq hPr hQpr hPQ] at hP; have := hLP_deg Q hP; have := (Finset.mem_filter.mp hQm).2; omega
  have hprime_list : ∀ {P : (ZMod 2)[X]}, Prime P → ∀ l : List (ZMod 2)[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := by
    intro P hPr l; induction l with
    | nil => intro hd; exact absurd hd hPr.not_dvd_one
    | cons a t ih =>
      intro hd; rw [List.prod_cons] at hd
      rcases hPr.dvd_or_dvd hd with ha | ht
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨Q, hQt, hPQ⟩ := ih ht; exact ⟨Q, List.mem_cons_of_mem _ hQt, hPQ⟩
  let Ps := (unifLargePrimes h F₁ j₀ \ T).toList
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hLP_pr P (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
  have hPs_nd : Ps.Nodup := Finset.nodup_toList _
  let Bs := greedyBinPack (m_box - j₀) Ps
  let Qstar := ∏ P ∈ T, P
  have hT_pr : ∀ P ∈ T, Prime P := fun P hP => hLP_pr P (hTsub hP)
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => monic_of_ne_zero (hT_pr P hP).ne_zero)
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => monic_of_ne_zero (hT_pr P hP).ne_zero)
  have hQir : irredSupp Qstar = T := by
    ext P; constructor
    · intro hP; have hPr := prime_of_mem_irredSupp hP
      obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod hPr ((dvd_iff_mult_pos hPr hQmon.ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
      rwa [prime_dvd_prime_eq hPr (hT_pr Q hQT) hPQ]
    · intro hPT; exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos (hT_pr P hPT) hQmon.ne_zero).mp (Finset.dvd_prod_of_mem _ hPT)))
  have hBs_mon : ∀ B ∈ Bs, B.Monic := greedyBinPack_monic (fun P hP => monic_of_ne_zero (hPs_pr P hP).ne_zero)
  have hBs_prod : Bs.prod = Ps.prod := greedyBinPack_prod (m_box - j₀) Ps
  have hPs_dvd_prod : ∀ P ∈ Ps, P ∣ Bs.prod := fun P hP => hBs_prod ▸ List.dvd_prod hP
  have hBs_pr_mem : ∀ B ∈ Bs, ∀ P ∈ irredSupp B, P ∈ Ps := fun B hB P hP => by
    have hPr := prime_of_mem_irredSupp hP
    have hd : P ∣ Ps.prod := hBs_prod ▸ dvd_trans ((dvd_iff_mult_pos hPr (hBs_mon B hB).ne_zero).mpr (mult_pos_of_mem_irredSupp hP)) (List.dvd_prod hB)
    obtain ⟨Q, hQPs, hPQ⟩ := hprime_list hPr Ps hd
    rwa [prime_dvd_prime_eq hPr (hPs_pr Q hQPs) hPQ]
  have hQsqf : Squarefree Qstar := by
    have haux : ∀ s : Finset (ZMod 2)[X], (∀ P ∈ s, Prime P) → Squarefree (∏ P ∈ s, P) := fun s => by
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hpr; rw [Finset.prod_insert ha]
        have hap := hpr a (Finset.mem_insert_self _ _); have hsp : ∀ P ∈ s, Prime P := fun P hP => hpr P (Finset.mem_insert_of_mem hP)
        have hs0 : (∏ P ∈ s, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun Q hQ => (hsp Q hQ).ne_zero)
        have hcop : IsCoprime a (∏ P ∈ s, P) := hap.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
          obtain ⟨Q, hQs, haQ⟩ := prime_dvd_finset_prod hap hd; exact ha (prime_dvd_prime_eq hap (hsp Q hQs) haQ ▸ hQs))
        intro x hx; by_contra hnu
        have hx0 : x ≠ 0 := fun h0 => mul_ne_zero hap.ne_zero hs0 (zero_dvd_iff.mp (by rwa [h0, zero_mul] at hx))
        obtain ⟨p, hpirr, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
        have hp := irreducible_iff_prime_zmod2.mp hpirr
        have hp2 : p * p ∣ a * ∏ P ∈ s, P := dvd_trans (mul_dvd_mul hpx hpx) hx
        rcases hp.dvd_or_dvd (dvd_trans (dvd_mul_right p p) hp2) with hpa | hps
        · have heq := prime_dvd_prime_eq hp hap hpa; subst heq
          exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl ((mul_dvd_mul_iff_left hp.ne_zero).mp hp2))
        · have hnot : ¬ p ∣ a := fun hpa => by
            have heq := prime_dvd_prime_eq hp hap hpa; subst heq
            exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hps)
          exact hp.not_isUnit (ih hsp p (((hp.irreducible.coprime_iff_not_dvd.mpr hnot).mul_left
            (hp.irreducible.coprime_iff_not_dvd.mpr hnot)).dvd_of_dvd_mul_left hp2))
    exact haux T hT_pr
  exact {
    R := R, Bs := Bs, Qstar := Qstar, hRm := hRp.1, hRdeg := by dsimp only [R]; have := hRp.2; omega,
    hbadR := fun v hv P hP hPb => by
      by_cases hgt : j₀ < P.natDegree
      · exact absurd hPb (hnobad v hv P hP hgt)
      · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega⟩⟩)) _,
    hsqfR := fun v hv => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hv) _,
    hBs_mon := hBs_mon, hBs_pw := greedyBinPack_pairwise_coprime (W := m_box - j₀) hPs_pr hPs_nd,
    hBsR := fun B hB => by
      rw [eq_prod_irredSupp (hBs_mon B hB).ne_zero]
      exact IsCoprime.prod_left (fun P hP => (hLP_copR P (Finset.mem_sdiff.mp (Finset.mem_toList.mp (hBs_pr_mem B hB P hP))).1).pow_left),
    hBsQ := fun B hB => by
      rw [eq_prod_irredSupp (hBs_mon B hB).ne_zero]
      refine IsCoprime.prod_left (fun P hP => (IsCoprime.prod_right (fun Q hQT => ?_)).pow_left)
      have hPm := Finset.mem_sdiff.mp (Finset.mem_toList.mp (hBs_pr_mem B hB P hP))
      exact (hLP_pr P hPm.1).irreducible.coprime_iff_not_dvd.mpr (fun hd => hPm.2 (prime_dvd_prime_eq (hLP_pr P hPm.1) (hT_pr Q hQT) hd ▸ hQT)),
    hBs_deg := fun B hB => by
      have h1 := greedyBinPack_cap (fun P hP => monic_of_ne_zero (hPs_pr P hP).ne_zero)
        (fun P hP => hrest P (Finset.mem_toList.mp hP)) B hB
      have hj : j₀ ≤ m_box := by
        by_contra hlt; push Not at hlt
        obtain ⟨P, hPT⟩ : T.Nonempty := Finset.nonempty_of_ne_empty (fun he => by rw [he, Finset.sum_empty] at hTpos; omega)
        have := hLP_deg P (hTsub hPT)
        have : P.natDegree ≤ ∑ Q ∈ T, Q.natDegree := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hPT; omega
      omega,
    hQmon := hQmon, hQsqf := hQsqf,
    hQR := IsCoprime.prod_left (fun P hP => hLP_copR P (hTsub hP)),
    hQdeg_ge := hQdeg ▸ hTge, hQdeg_lt := hQdeg ▸ hTlt, hQdeg1 := hQdeg ▸ hTpos,
    hQ_large := fun P hP => hLP_deg P (hTsub (hQir ▸ hP)),
    hB_large := fun B hB P hP => hLP_deg P (Finset.mem_sdiff.mp (Finset.mem_toList.mp (hBs_pr_mem B hB P hP))).1,
    hcover := fun v hv P hP => by
      by_cases hgt : j₀ < P.natDegree
      · have hLP : P ∈ unifLargePrimes h F₁ j₀ := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, hgt⟩⟩
        by_cases hPT : P ∈ T
        · exact Or.inr (Or.inr (Finset.dvd_prod_of_mem _ hPT))
        · exact Or.inr (Or.inl (hPs_dvd_prod P (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hLP, hPT⟩))))
      · exact Or.inl (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega⟩⟩)) _),
    hsub := fun P hP => by
      have hPr := prime_of_mem_irredSupp hP
      have hd := (dvd_iff_mult_pos hPr ((list_prod_monic_u hBs_mon).mul hQmon).ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
      have hLP : P ∈ unifLargePrimes h F₁ j₀ := by
        rcases hPr.dvd_or_dvd hd with hB | hQ
        · rw [hBs_prod] at hB; obtain ⟨Q, hQPs, hPQ⟩ := hprime_list hPr Ps hB
          rw [prime_dvd_prime_eq hPr (hPs_pr Q hQPs) hPQ]; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hQPs)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod hPr hQ
          rw [prime_dvd_prime_eq hPr (hT_pr Q hQT) hPQ]; exact hTsub hQT
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hLP; exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }

private theorem unifSplitVdCRhs_Atail_le {L m m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm2 : 2 ≤ m) (S : UnifAdmissibleSplit h F₁ m_box j₀)
    (ht : S.Bs.length ≤ 2 * L) (hBcard : (∑ r : Fin S.Bs.length, (irredSupp (S.Bs[r.1])).card) ≤ L * m)
    (hω : (irredSupp S.Qstar).card ≤ m) (hRgap : m_box / 14 ≤ m_box - 2 * S.R.natDegree)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (h2m14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ))) :
    let t := S.Bs.length; let k := 3 * t + 1; let ω := (irredSupp S.Qstar).card
    let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) * ∑ r : Fin t, ∑ P ∈ irredSupp (S.Bs[r.1]), (2 : ℝ) ^ (-(P.natDegree : ℤ))
    let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ) (fun r => (2 : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
    let divT := (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))
    let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) * ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
    (E_ind + Real.sqrt (divT + stabT)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      (2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4) / (m : ℝ) := by
  intro t k ω E_ind maxB divT stabT
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hk_le : k ≤ 6 * L + 1 := by dsimp only [k, t]; omega
  have h2k_le : 2 ^ k ≤ 2 ^ (6 * L + 1) := Nat.pow_le_pow_right (by decide) hk_le
  have h2k2_le : 2 * 2 ^ k + 4 ≤ 2 ^ (6 * L + 2) + 8 := by
    have : 2 * 2 ^ (6 * L + 1) = 2 ^ (6 * L + 2) := by
      calc 2 * 2 ^ (6 * L + 1) = 2 ^ 1 * 2 ^ (6 * L + 1) := by norm_num
        _ = 2 ^ (6 * L + 2) := by rw [← pow_add]; congr 1; omega
    omega
  have hm_pow : (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ)) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1 (by
      have hR : ((2 * 2 ^ k + 4 : ℕ) : ℝ) ≤ ((2 ^ (6 * L + 2) + 8 : ℕ) : ℝ) := by exact_mod_cast h2k2_le
      push_cast at hR ⊢; linarith)
  have h2j0' := h2j0.trans hm_pow; have h2m14' := h2m14.trans hm_pow
  have hmaxB : maxB ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) := by
    dsimp only [maxB]; rw [Finset.fold_max_le]; refine ⟨by positivity, fun r _ => ?_⟩
    exact zpow_le_zpow_right₀ (by norm_num) (by have := S.hBs_deg _ (List.getElem_mem r.2); omega)
  have h2R : (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) ≤ (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by have := S.hRdeg; omega)
  have hEind : E_ind ≤ ((2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2) * (m : ℝ) ^ (-((2 * 2 ^ k + 3 : ℕ) : ℤ)) := by
    have hsum : (∑ r : Fin t, ∑ P ∈ irredSupp (S.Bs[r.1]), (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤ (L : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) := by
      calc _ ≤ ∑ r : Fin t, ∑ _P ∈ irredSupp (S.Bs[r.1]), (2 : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun P hP =>
              zpow_le_zpow_right₀ (by norm_num) (by have := S.hB_large _ (List.getElem_mem r.2) P hP; omega)))
        _ = ((∑ r : Fin t, (irredSupp (S.Bs[r.1])).card : ℕ) : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) := by
            simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((L * m : ℕ) : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hBcard) (by positivity)
        _ = (L : ℝ) * (m : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) := by push_cast; ring
    have h2k3 : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (6 * L + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc E_ind ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * ((L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k3 (by positivity))
            (hsum.trans (mul_le_mul_of_nonneg_left h2j0' (by positivity))) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = ((2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2) * (m : ℝ) ^ (-((2 * 2 ^ k + 3 : ℕ) : ℤ)) := by
          have hstep : (m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ)) = (m : ℝ) ^ (-((2 * 2 ^ k + 3 : ℕ) : ℤ)) := by
            calc (m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ))
                = (m : ℝ) ^ (1 : ℤ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ)) := by rw [zpow_one]
              _ = (m : ℝ) ^ ((1 : ℤ) + -((2 * 2 ^ k + 4 : ℕ) : ℤ)) := (zpow_add₀ hm_pos.ne' _ _).symm
              _ = _ := congrArg ((m : ℝ) ^ ·) (by omega)
          rw [show (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * ((L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ))) =
            ((2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2) * ((m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ))) by ring, hstep]
  have hdiv_stab : divT + stabT ≤ (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ)) * (m : ℝ) ^ (-((2 * 2 ^ k + 3 : ℕ) : ℤ)) := by
    have hωR : (ω : ℝ) ≤ (m : ℝ) := by exact_mod_cast hω
    have h2kR : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast h2k_le
    have hdiv : divT ≤ (m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ)) := mul_le_mul hωR h2j0' (by positivity) (by positivity)
    have hstab : stabT ≤ (3 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ)) * ((m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ))) := by
      have hbr : (2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB ≤ 3 * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ)) := by
        linarith [h2j0', h2R.trans h2m14', hmaxB.trans h2j0']
      have hmaxB_nn : 0 ≤ maxB := by dsimp only [maxB]; rw [Finset.le_fold_max]; exact Or.inl le_rfl
      calc stabT ≤ (m : ℝ) * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (3 * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hωR h2kR (by positivity) (by positivity)) (by positivity)) hbr
              (by linarith [hmaxB_nn, show (0 : ℝ) ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) by positivity]) (by positivity)
        _ = _ := by ring
    have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast Nat.one_le_two_pow
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hstep : (m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ)) = (m : ℝ) ^ (-((2 * 2 ^ k + 3 : ℕ) : ℤ)) := by
      calc (m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ))
          = (m : ℝ) ^ (1 : ℤ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ)) := by rw [zpow_one]
        _ = (m : ℝ) ^ ((1 : ℤ) + -((2 * 2 ^ k + 4 : ℕ) : ℤ)) := (zpow_add₀ hm_pos.ne' _ _).symm
        _ = _ := congrArg ((m : ℝ) ^ ·) (by omega)
    rw [← hstep]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ (-((2 * 2 ^ k + 4 : ℕ) : ℤ)) by positivity]
  have hsq : Real.sqrt (divT + stabT) ≤ (2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4) * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    have h1 : (m : ℝ) ^ (-((2 * 2 ^ k + 3 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 * 2 ^ k : ℕ) : ℤ)) := by
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by push_cast; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity])
    have h2 : Real.sqrt (divT + stabT) ≤ Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ)) * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) :=
      (Real.sqrt_le_sqrt (hdiv_stab.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))).trans_eq (by
        rw [Real.sqrt_mul (by positivity)]; congr 1
        rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_intCast]
        congr 1; push_cast; ring)
    have hsc : Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ)) ≤ 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast Nat.one_le_two_pow
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        nlinarith
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right hsc (by positivity))
  have hE2 : E_ind ≤ ((2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2) * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    refine hEind.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by push_cast; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity])
  set C := 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
  have hC1 : 1 ≤ C := by dsimp only [C]; linarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) by positivity]
  have hsum_C : E_ind + Real.sqrt (divT + stabT) ≤ C * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    have : 0 ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by positivity
    dsimp only [C]; linarith
  have hCpow : C ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ C := by
    calc C ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC1
          (by rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow)
      _ = C := Real.rpow_one C
  calc (E_ind + Real.sqrt (divT + stabT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))
      ≤ (C * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hsum_C (by positivity)
    _ = C ^ (1 / ((2 ^ k : ℕ) : ℝ)) * (m : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
        congr 2; push_cast; field_simp
    _ ≤ C / (m : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hCpow (by positivity)

theorem unifSplitVdCRhs_le_of_params_raw {L m m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm2 : 2 ≤ m) (S : UnifAdmissibleSplit h F₁ m_box j₀)
    (ht : S.Bs.length ≤ 2 * L) (hBcard : (∑ r : Fin S.Bs.length, (irredSupp (S.Bs[r.1])).card) ≤ L * m)
    (hω : (irredSupp S.Qstar).card ≤ m) (hRgap : m_box / 14 ≤ m_box - 2 * S.R.natDegree)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (h2m14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ))) :
    let ω := (irredSupp S.Qstar).card
    let k := 3 * S.Bs.length + 1
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    unifSplitVdCRhs S ≤ Ctail / (m : ℝ) +
      (Real.sqrt ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ)))) ^
        (1 / ((2 ^ k : ℕ) : ℝ)) := by
  intro ω k Ctail
  unfold unifSplitVdCRhs
  set E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) * ∑ r : Fin S.Bs.length, ∑ P ∈ irredSupp (S.Bs[r.1]), (2 : ℝ) ^ (-(P.natDegree : ℤ))
  set maxB := (Finset.univ : Finset (Fin S.Bs.length)).fold max (0 : ℝ) (fun r => (2 : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  set diagT := (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  set divT := (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))
  set stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) * ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  set walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  have hmaxB_nn : 0 ≤ maxB := by dsimp only [maxB]; rw [Finset.le_fold_max]; exact Or.inl le_rfl
  have hsub1 : Real.sqrt (diagT + divT + stabT + walshT) ≤ Real.sqrt (divT + stabT) + Real.sqrt (diagT + walshT) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hds_nn : 0 ≤ divT + stabT := by
      have h1 : 0 ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB := by
        linarith [hmaxB_nn, show (0 : ℝ) ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) by positivity]
      exact add_nonneg (by positivity) (mul_nonneg (by positivity) h1)
    rw [add_sq, Real.sq_sqrt hds_nn, Real.sq_sqrt (by positivity)]
    nlinarith [Real.sqrt_nonneg (divT + stabT), Real.sqrt_nonneg (diagT + walshT)]
  have hEind_nn : 0 ≤ E_ind := mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
  have hsub2 : (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      (E_ind + Real.sqrt (divT + stabT)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) + (Real.sqrt (diagT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) := by
    refine (Real.rpow_le_rpow (add_nonneg hEind_nn (Real.sqrt_nonneg _)) (add_le_add le_rfl hsub1) (by positivity)).trans ?_
    set p := (1 : ℝ) / ((2 ^ k : ℕ) : ℝ)
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by dsimp only [p]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_two_pow
    have hadd_rpow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (a + b) ^ p ≤ a ^ p + b ^ p := fun a b ha hb => by
      rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hpos
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        rw [ha0, hb0, add_zero, Real.zero_rpow (by positivity), add_zero]
      · have ha1 : a / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hb1 : b / (a + b) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have h1 : a / (a + b) ≤ (a / (a + b)) ^ p := by
          rcases eq_or_lt_of_le (div_nonneg ha hpos.le) with h | h
          · rw [← h, Real.zero_rpow (by positivity)]
          · conv_lhs => rw [← Real.rpow_one (a / (a + b))]
            exact Real.rpow_le_rpow_of_exponent_ge h ha1 hp1
        have h2 : b / (a + b) ≤ (b / (a + b)) ^ p := by
          rcases eq_or_lt_of_le (div_nonneg hb hpos.le) with h | h
          · rw [← h, Real.zero_rpow (by positivity)]
          · conv_lhs => rw [← Real.rpow_one (b / (a + b))]
            exact Real.rpow_le_rpow_of_exponent_ge h hb1 hp1
        have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ p + (b / (a + b)) ^ p := by
          have : a / (a + b) + b / (a + b) = 1 := by field_simp
          linarith
        rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, ← add_div, le_div_iff₀ (Real.rpow_pos_of_pos hpos p), one_mul] at hsum
        exact hsum
    simpa only [add_assoc] using
      hadd_rpow (E_ind + Real.sqrt (divT + stabT)) (Real.sqrt (diagT + walshT))
        (add_nonneg hEind_nn (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hAtail := unifSplitVdCRhs_Atail_le hL hm2 S ht hBcard hω hRgap h2j0 h2m14
  have hBwalsh : diagT + walshT ≤ (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ)) := by
    have hsub : (-(m_box - S.Qstar.natDegree : ℤ)) = -((m_box - S.Qstar.natDegree : ℕ) : ℤ) := by have := S.hQdeg_lt; omega
    have hpow : ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω ≤ ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by dsimp only [k]; omega)) (by positivity)) ω
    dsimp only [diagT, walshT]; rw [hsub]
    calc (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ)) + ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ))
        = (1 + ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ)) := by ring
      _ ≤ (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hBw := Real.rpow_le_rpow (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hBwalsh) (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ k : ℕ) : ℝ))
  exact hsub2.trans (add_le_add hAtail hBw)

theorem unifSplitVdCRhs_le_of_params {L m m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm2 : 2 ≤ m) (S : UnifAdmissibleSplit h F₁ m_box j₀)
    (ht : S.Bs.length ≤ 2 * L) (hBcard : (∑ r : Fin S.Bs.length, (irredSupp (S.Bs[r.1])).card) ≤ L * m)
    (hω : (irredSupp S.Qstar).card ≤ m) (hRgap : m_box / 14 ≤ m_box - 2 * S.R.natDegree)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ)))
    (h2m14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 2) + 8 : ℕ) : ℤ))) :
    let ω := (irredSupp S.Qstar).card
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    unifSplitVdCRhs S ≤ Ctail / (m : ℝ) +
      (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) *
        (2 : ℝ) ^ (-(((m_box - S.Qstar.natDegree : ℕ) : ℝ)) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
  intro ω Ctail
  have hraw := unifSplitVdCRhs_le_of_params_raw hL hm2 S ht hBcard hω hRgap h2j0 h2m14
  set k := 3 * S.Bs.length + 1
  set A := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω by positivity]
  have hA_pow : (Real.sqrt A) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ A := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    calc A ^ ((1 / 2 : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ))) ≤ A ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA1 (by
          have : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
          have : 1 / ((2 ^ k : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr this
          linarith)
      _ = A := Real.rpow_one A
  have h2pow : (Real.sqrt ((2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ)))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(((m_box - S.Qstar.natDegree : ℕ) : ℝ)) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h2k_le : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (6 * L + 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega)
    have h2k_eq : (2 : ℝ) * ((2 ^ k : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
    have heq : ((-((m_box - S.Qstar.natDegree : ℕ) : ℤ) : ℤ) : ℝ) * ((1 / 2 : ℝ) * (1 / ((2 ^ k : ℕ) : ℝ))) =
        -(((m_box - S.Qstar.natDegree : ℕ) : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
      rw [← h2k_eq]; push_cast; ring
    rw [heq, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2k_le
  have hB : (Real.sqrt (A * (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ)))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      A * (2 : ℝ) ^ (-(((m_box - S.Qstar.natDegree : ℕ) : ℝ)) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
    rw [Real.sqrt_mul (by positivity), Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    exact mul_le_mul hA_pow h2pow (by positivity) (by positivity)
  linarith only [hraw, hB]

end Char2Chowla.Part25c3A
