/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c2AAPVdC
import Char2Chowla.Part25c2DAPBridge
import Char2Chowla.Part28b1DilatedLocalEngine

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 28b2: Quadratic-Twisted AP Multi-Fibre VdC Core & Dilated Coset Bridge

Author: nap

Extends the AP multi-fibre Frobenius-norm Van der Corput inequality (`Part25c2AAPVdC`) to accept
an arbitrary `±1`-valued phase twist `ψ : GAP α β Qfn → ℤ` annihilated by every 3-step finite
difference `deltaList [d₁, d₂, d₃] ψ = 1`, and bridges `Part28b1.dilated_multi_fibre_crt_split`
into `dilated_ap_coset_avg_le_vdc` matching `Part25c2D2.apSplitVdCRhs Sp` with zero extra loss.

Every declaration is `≤ 150` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part28b2

open Polynomial Finset
open Char2Chowla.Part17a
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1A
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2C
open Char2Chowla.Part25c1
open Char2Chowla.Part25c2ASub
open Char2Chowla.Part25c2A
open Char2Chowla.Part25c2D2
open Char2Chowla.Part28a1
open Char2Chowla.Part28b1
open scoped Classical

/-! ## §1. 3-Step Annihilation Propagation & Basic List Helpers -/

theorem deltaList_const_one {G : Type*} [AddCommMonoid G] (l : List G) (g : G) :
    deltaList l (fun _ => (1 : ℤ)) g = 1 := by
  induction l generalizing g with
  | nil => rfl
  | cons a rest ih =>
    rw [deltaList_cons]
    have h1 : deltaOne a (fun _ : G => (1 : ℤ)) = fun _ => 1 := by ext _; unfold deltaOne; simp
    rw [h1]; exact ih g

/-- If every 3-step finite difference of `ψ` is `1`, then every `k`-step difference (`k ≥ 3`) is `1`. -/
theorem deltaList_eq_one_of_three_eq_one {G : Type*} [AddCommMonoid G] {ψ : G → ℤ}
    (h3 : ∀ d₁ d₂ d₃ g, deltaList [d₁, d₂, d₃] ψ g = 1)
    {ds : List G} (hlen : 3 ≤ ds.length) (g : G) :
    deltaList ds ψ g = 1 := by
  match ds with
  | d₁ :: d₂ :: d₃ :: rest =>
    have hsplit : d₁ :: d₂ :: d₃ :: rest = [d₁, d₂, d₃] ++ rest := rfl
    rw [hsplit, deltaList_append]
    have hfun : deltaList [d₁, d₂, d₃] ψ = fun _ => 1 := funext (h3 d₁ d₂ d₃)
    rw [hfun]; exact deltaList_const_one rest g
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen

private theorem binList_len (data : APFibreSplitData) : (apBinSubgroupList data).length = 3 * data.t := by
  unfold apBinSubgroupList
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
  ring

private theorem binList_getElem (data : APFibreSplitData) (r : Fin data.t) (q : Fin 3) :
    (apBinSubgroupList data)[3 * r.1 + q.1]'(by rw [binList_len]; omega) =
      subgroupAP_FN data.α data.β data.Qfn (data.Bmod r) := by
  unfold apBinSubgroupList
  have hgen : ∀ (l : List (Fin data.t)) (f : Fin data.t → AddSubgroup (GAP data.α data.β data.Qfn))
      (i : ℕ) (hi : i < l.length) (q : ℕ) (hq : q < 3),
      (l.flatMap (fun a => [f a, f a, f a]))[3 * i + q]'(by
        rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]; omega) =
        f l[i] := fun l f => by
    induction l with
    | nil => intro _ hi; simp at hi
    | cons a rest ih =>
      intro i hi q hq; cases i with
      | zero =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_zero, Nat.mul_zero, zero_add]
        rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;> rfl
      | succ i' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have hstep : 3 * (i' + 1) + q = 3 * i' + q + 3 := by omega
        simpa only [hstep, List.getElem_cons_succ] using ih i' (by simpa using hi) q hq
  simpa using hgen (List.finRange data.t) (fun r' => subgroupAP_FN data.α data.β data.Qfn (data.Bmod r')) r.1 (by simp) q.1 q.2

private theorem listProd_weight_mul_card_loc {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
  rw [card_listProd]
  induction Ys with
  | nil => simp
  | cons A As ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hpos : (0 : ℝ) < (subgroupCard A : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, A.zero_mem⟩⟩ : 0 < subgroupCard A)
    calc (1 / (subgroupCard A : ℝ) * (As.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod) *
            ((subgroupCard A : ℝ) * (As.map (fun Y => (subgroupCard Y : ℝ))).prod)
        = (1 / (subgroupCard A : ℝ) * (subgroupCard A : ℝ)) *
            ((As.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (As.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
      _ = 1 := by rw [one_div_mul_cancel hpos.ne', ih, one_mul]

/-! ## §2. Twisted AP Multi-Fibre VdC Core (`prop_ap_multifibre_vdc_quad_twist`) -/

/-- AP sub-box sum twisted by a `subgroupAP_R`-invariant `fR_gap` and 3-step-annihilated `ψ`. -/
noncomputable def apSubBoxSumTwisted (data : APFibreSplitData)
    (fR_gap ψ : GAP data.α data.β data.Qfn → ℤ) : ℝ :=
  ∑ g : GAP data.α data.β data.Qfn,
    ((fR_gap g * ψ g *
      (∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) (data.x₀ + gboxVal g.1)) *
      chiProd data.compM data.compU data.Qstar (data.x₀ + gboxVal g.1) : ℤ) : ℝ)

private theorem twisted_3step_pointwise_bound
    (compM : (ZMod 2)[X] → (ZMod 2)[X]) (compU : (ZMod 2)[X] → Finset (ZMod 2)[X])
    {B : (ZMod 2)[X]} (hBm : B.Monic) (ds_other : List ((ZMod 2)[X] × (ZMod 2)[X]))
    {δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]}
    (hd1 : B ∣ frobNormMap δ₁) (hd2 : B ∣ frobNormMap δ₂) (hd3 : B ∣ frobNormMap δ₃)
    (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiProd compM compU B) x : ℝ)| ≤
      ∑ P ∈ irredSupp B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u then (1 : ℝ) else 0 := by
  have hcomm : ∀ f : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) f = deltaList ds_other (deltaList [δ₁, δ₂, δ₃] f) := fun f => by
    rw [deltaList_append]
    have hstep : ∀ (δ : (ZMod 2)[X] × (ZMod 2)[X]) (g : _ → ℤ),
        deltaOne δ (deltaList ds_other g) = deltaList ds_other (deltaOne δ g) := fun δ g => by
      have h1' := deltaList_comm_head δ ds_other g
      rw [deltaList_append, deltaList_cons] at h1'; simpa [deltaList] using h1'
    simp only [deltaList_cons, deltaList_nil]; rw [hstep δ₁, hstep δ₂, hstep δ₃]
  have hP_ind : ∀ P ∈ irredSupp B, ∀ y,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiMultiP (compM P) (compU P) P) y =
        if ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
            ¬ (P ∣ frobNormMap (y + bitShiftSum ds_other ε) + u) then 1 else 0 := fun P hP y => by
    have hPr := prime_of_mem_irredSupp hP
    have hIrr := irreducible_iff_prime_zmod2.mpr hPr
    have hPB : P ∣ B := (dvd_iff_mult_pos hPr hBm.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
    rw [hcomm, deltaList_eq_prod_bits]
    have h3s : ∀ z, deltaList [δ₁, δ₂, δ₃] (chiMultiP (compM P) (compU P) P) z =
        if ∀ u ∈ compU P, ¬ (P ∣ frobNormMap z + u) then 1 else 0 := fun z =>
      lem_3step_cubic_annihilation_local_plain hIrr (dvd_trans hPB hd1) (dvd_trans hPB hd2) (dvd_trans hPB hd3) z
    simp_rw [h3s]
    by_cases hall : ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
        ¬ (P ∣ frobNormMap (y + bitShiftSum ds_other ε) + u)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun ε _ => ite_eq_left (hall ε))
    · rw [ite_eq_right hall]; push Not at hall; obtain ⟨ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_; rw [ite_eq_right]; push Not; exact ⟨u, hu, hd⟩
  unfold chiProd; rw [deltaList_finset_prod]
  by_cases hall : ∀ P ∈ irredSupp B, ∀ ε : Fin ds_other.length → Bool,
      ∀ u ∈ compU P, ¬ (P ∣ frobNormMap (x + bitShiftSum ds_other ε) + u)
  · have h1 : (∏ P ∈ irredSupp B, deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiMultiP (compM P) (compU P) P) x) = 1 :=
      Finset.prod_eq_one (fun P hP => by rw [hP_ind P hP x, ite_eq_left (hall P hP)])
    rw [h1, Int.cast_one, sub_self, abs_zero]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  · push Not at hall; obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
    have h0 : (∏ Q ∈ irredSupp B, deltaList (ds_other ++ [δ₁, δ₂, δ₃]) (chiMultiP (compM Q) (compU Q) Q) x) = 0 :=
      Finset.prod_eq_zero hP (by rw [hP_ind P hP x, ite_eq_right]; push Not; exact ⟨ε, u, hu, hd⟩)
    rw [h0, Int.cast_zero, sub_zero, abs_one]
    have h1' : (1 : ℝ) ≤ ∑ v ∈ compU P, if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + v then (1 : ℝ) else 0 := by
      simpa [hd] using Finset.single_le_sum (f := fun v => if P ∣ frobNormMap (x + bitShiftSum ds_other ε) + v then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
    have h2' := h1'.trans (Finset.single_le_sum
      (f := fun e => ∑ v ∈ compU P, if P ∣ frobNormMap (x + bitShiftSum ds_other e) + v then (1 : ℝ) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ ε))
    exact h2'.trans (Finset.single_le_sum
      (f := fun Q => ∑ e : Fin ds_other.length → Bool, ∑ v ∈ compU Q,
        if Q ∣ frobNormMap (x + bitShiftSum ds_other e) + v then (1 : ℝ) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))) hP)

private theorem twisted_3step_annihilation_l1 {α β L : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) (compM : (ZMod 2)[X] → (ZMod 2)[X])
    (compU : (ZMod 2)[X] → Finset (ZMod 2)[X]) {Qfn B : (ZMod 2)[X]}
    (hQfn : Qfn.Monic) (hQfn_le : Qfn.natDegree ≤ α + β) (hBm : B.Monic)
    (hU : ∀ P ∈ irredSupp B, (compU P).card ≤ L)
    (hpole : ∀ P ∈ irredSupp B, IsCoprime Qfn P ∨ ∀ u ∈ compU P, ¬ (P ∣ frobNormMap x₀ + u))
    (ds_other : List (GAP α β Qfn)) {δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]}
    (hd1 : B ∣ frobNormMap δ₁) (hd2 : B ∣ frobNormMap δ₂) (hd3 : B ∣ frobNormMap δ₃) :
    (∑ g : GAP α β Qfn, |(1 : ℝ) - (deltaList (ds_other.map (fun y => gboxVal y.1) ++ [δ₁, δ₂, δ₃])
        (chiProd compM compU B) (x₀ + gboxVal g.1) : ℝ)|) ≤
      (2 : ℝ) ^ (α + β - Qfn.natDegree) * ((2 : ℝ) ^ ds_other.length * (L : ℝ) *
        ∑ P ∈ irredSupp B, ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(α + β - Qfn.natDegree : ℤ)))) := by
  set ds' := ds_other.map (fun y => gboxVal y.1)
  have hlen : ds'.length = ds_other.length := List.length_map _
  have hqfn_bit : ∀ (l : List (GAP α β Qfn)) (ε : Fin l.length → Bool),
      Qfn ∣ frobNormMap (bitShiftSum (l.map (fun y => gboxVal y.1)) (fun i => ε (i.cast (List.length_map _)))) := fun l => by
    induction l with
    | nil => intro _; unfold bitShiftSum; simp [frobNormMap_zero]
    | cons a rest ih =>
      intro ε
      have hstep : bitShiftSum ((a :: rest).map (fun y => gboxVal y.1)) (fun i => ε (i.cast (List.length_map _))) =
          (if ε 0 then gboxVal a.1 else 0) +
            bitShiftSum (rest.map (fun y => gboxVal y.1)) (fun i => ε (i.cast (List.length_map _)).succ) := by
        unfold bitShiftSum
        have hlen' : ((a :: rest).map (fun y => gboxVal y.1)).length = rest.length + 1 := by simp
        have hre : (∑ i : Fin ((a :: rest).map (fun y => gboxVal y.1)).length,
              if ε (i.cast (List.length_map _)) = true then ((a :: rest).map (fun y => gboxVal y.1))[i] else 0) =
            ∑ i : Fin (rest.length + 1), if ε i = true then ((a :: rest).map (fun y => gboxVal y.1))[i.1]'(by omega) else 0 :=
          Fintype.sum_equiv (finCongr hlen') _ _ (fun i => by simp [finCongr])
        rw [hre, Fin.sum_univ_succ]; congr 1
        refine Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ (fun i => by simp [finCongr])
      rw [hstep, frobNormMap_add]; refine dvd_add ?_ (ih (fun i => ε i.succ))
      split_ifs
      · exact a.2
      · rw [frobNormMap_zero]; exact dvd_zero _
  have hsum_le : (∑ g : GAP α β Qfn, |(1 : ℝ) - (deltaList (ds' ++ [δ₁, δ₂, δ₃])
        (chiProd compM compU B) (x₀ + gboxVal g.1) : ℝ)|) ≤
      ∑ P ∈ irredSupp B, ∑ ε : Fin ds'.length → Bool, ∑ u ∈ compU P,
        ∑ g : GAP α β Qfn, if P ∣ frobNormMap (x₀ + gboxVal g.1 + bitShiftSum ds' ε) + u then (1 : ℝ) else 0 := by
    calc _ ≤ ∑ g : GAP α β Qfn, ∑ P ∈ irredSupp B, ∑ ε : Fin ds'.length → Bool, ∑ u ∈ compU P,
            if P ∣ frobNormMap (x₀ + gboxVal g.1 + bitShiftSum ds' ε) + u then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun g _ => twisted_3step_pointwise_bound compM compU hBm ds' hd1 hd2 hd3 (x₀ + gboxVal g.1))
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun ε _ => Finset.sum_comm)
  refine hsum_le.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum (fun P hP => ?_)
  have hPr := prime_of_mem_irredSupp hP
  have hinner : ∀ (ε : Fin ds'.length → Bool) (u : (ZMod 2)[X]), u ∈ compU P →
      (∑ g : GAP α β Qfn, if P ∣ frobNormMap (x₀ + gboxVal g.1 + bitShiftSum ds' ε) + u then (1 : ℝ) else 0) ≤
        (2 : ℝ) ^ (α + β - Qfn.natDegree) * ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(α + β - Qfn.natDegree : ℤ))) := by
    intro ε u hu
    by_cases hcpr : IsCoprime Qfn P
    · set c := frobNormMap x₀ + frobNormMap (bitShiftSum ds' ε) + u
      have hcnt : ((Finset.univ : Finset (GAP α β Qfn)).filter
          (fun g => P ∣ frobNormMap (x₀ + gboxVal g.1 + bitShiftSum ds' ε) + u)).card ≤
          2 ^ (α + β - Qfn.natDegree) / 2 ^ P.natDegree + 1 := by
        have hinj : ((Finset.univ : Finset (GAP α β Qfn)).filter
            (fun g => P ∣ frobNormMap (x₀ + gboxVal g.1 + bitShiftSum ds' ε) + u)).card ≤
            ((frobNormSubspace α β Qfn).filter (fun δ => P ∣ frobNormMap δ - c)).card := by
          refine Finset.card_le_card_of_injOn (fun g => gboxVal g.1) (fun g hg => ?_) (fun g₁ _ g₂ _ heq => Subtype.ext (gboxVal_injective heq))
          have hP1 := (Finset.mem_filter.mp hg).2
          have hmem : gboxVal g.1 ∈ frobNormSubspace α β Qfn :=
            (mem_frobNormSubspace_iff hbal hQfn hQfn_le _).mpr ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, g.2⟩
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, ?_⟩)
          rw [Char2Chowla.Part17c.char2_sub_eq_add]
          simpa [c, frobNormMap_add, add_assoc, add_left_comm, add_comm] using hP1
        exact hinj.trans (card_frobNorm_congr_le_any hbal hQfn hPr hcpr hQfn_le c)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hR : (((Finset.univ : Finset (GAP α β Qfn)).filter
          (fun g => P ∣ frobNormMap (x₀ + gboxVal g.1 + bitShiftSum ds' ε) + u)).card : ℝ) ≤
          ((2 ^ (α + β - Qfn.natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hcnt
      have hdiv : ((2 ^ (α + β - Qfn.natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (α + β - Qfn.natDegree) * (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ (α + β - Qfn.natDegree)) (2 ^ P.natDegree)
      have h1eq : (2 : ℝ) ^ (α + β - Qfn.natDegree) * (2 : ℝ) ^ (-(α + β - Qfn.natDegree : ℤ)) = 1 := by
        have hsub : (-(α + β - Qfn.natDegree : ℤ)) = -((α + β - Qfn.natDegree : ℕ) : ℤ) := by omega
        rw [hsub, _root_.zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      linarith [mul_add ((2 : ℝ) ^ (α + β - Qfn.natDegree)) ((2 : ℝ) ^ (-(P.natDegree : ℤ))) ((2 : ℝ) ^ (-(α + β - Qfn.natDegree : ℤ)))]
    · have hPQ : P ∣ Qfn := by by_contra hnd; exact hcpr (hPr.irreducible.coprime_iff_not_dvd.mpr hnd).symm
      have hno := (hpole P hP).resolve_left hcpr u hu
      have hzero : ∀ g : GAP α β Qfn, ¬ (P ∣ frobNormMap (x₀ + gboxVal g.1 + bitShiftSum ds' ε) + u) := fun g hd => by
        have hQ1 : P ∣ frobNormMap (gboxVal g.1) := dvd_trans hPQ g.2
        have hQ2 : P ∣ frobNormMap (bitShiftSum ds' ε) :=
          dvd_trans hPQ (by simpa [ds'] using hqfn_bit ds_other (fun i => ε (i.cast hlen.symm)))
        have hrew : frobNormMap x₀ + u = (frobNormMap (x₀ + gboxVal g.1 + bitShiftSum ds' ε) + u) +
            (frobNormMap (gboxVal g.1) + frobNormMap (bitShiftSum ds' ε)) := by
          simp only [frobNormMap_add]
          calc frobNormMap x₀ + u = frobNormMap x₀ + u + (frobNormMap (gboxVal g.1) + frobNormMap (gboxVal g.1)) +
                (frobNormMap (bitShiftSum ds' ε) + frobNormMap (bitShiftSum ds' ε)) := by
                  simp [Char2Chowla.Part17d.add_self_eq_zero_poly]
            _ = _ := by ring
        exact hno (hrew ▸ dvd_add hd (dvd_add hQ1 hQ2))
      rw [Finset.sum_eq_zero (fun g _ => ite_eq_right (hzero g))]; positivity
  calc _ ≤ ∑ _ε : Fin ds'.length → Bool, ∑ _u ∈ compU P,
          (2 : ℝ) ^ (α + β - Qfn.natDegree) * ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(α + β - Qfn.natDegree : ℤ))) :=
        Finset.sum_le_sum (fun ε _ => Finset.sum_le_sum (fun u hu => hinner ε u hu))
    _ = (2 : ℝ) ^ ds_other.length * ((compU P).card : ℝ) *
          ((2 : ℝ) ^ (α + β - Qfn.natDegree) * ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(α + β - Qfn.natDegree : ℤ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul, hlen, mul_assoc]
    _ ≤ (2 : ℝ) ^ ds_other.length * (L : ℝ) *
          ((2 : ℝ) ^ (α + β - Qfn.natDegree) * ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(α + β - Qfn.natDegree : ℤ)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hU P hP) (by positivity)) (by positivity)
    _ = _ := by ring

private theorem twisted_bin_vaporization_pt (data : APFibreSplitData)
    {ds : List (GAP data.α data.β data.Qfn)}
    (hds : ds ∈ listProd (subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data)) :
    |(∑ g : GAP data.α data.β data.Qfn,
        (deltaList (ds.map (fun y => gboxVal y.1))
          (fun x => (∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) x) *
            chiProd data.compM data.compU data.Qstar x) (data.x₀ + gboxVal g.1) : ℝ)) /
      (2 : ℝ) ^ data.mAP| ≤
      data.E_ind + |(∑ g : GAP data.α data.β data.Qfn,
        (deltaList (ds.map (fun y => gboxVal y.1)) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) /
        (2 : ℝ) ^ data.mAP| := by
  set Ys := subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data
  have hYlen : Ys.length = data.kSteps := by simp [Ys, binList_len, APFibreSplitData.kSteps]
  have hds_len : ds.length = data.kSteps := (mem_listProd_length hds).trans hYlen
  set fB : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ := fun x => ∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) x
  set fQ : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ := chiProd data.compM data.compU data.Qstar
  have hmul_eq : ∀ g : GAP data.α data.β data.Qfn,
      (deltaList (ds.map (fun y => gboxVal y.1)) (fun x => fB x * fQ x) (data.x₀ + gboxVal g.1) : ℝ) =
      (deltaList (ds.map (fun y => gboxVal y.1)) fB (data.x₀ + gboxVal g.1) : ℝ) *
        (deltaList (ds.map (fun y => gboxVal y.1)) fQ (data.x₀ + gboxVal g.1) : ℝ) := fun g => by
    rw [deltaList_mul]; push_cast; rfl
  change |(∑ g : GAP data.α data.β data.Qfn,
      (deltaList (ds.map (fun y => gboxVal y.1)) (fun x => fB x * fQ x) (data.x₀ + gboxVal g.1) : ℝ)) /
      (2 : ℝ) ^ data.mAP| ≤
      data.E_ind + |(∑ g : GAP data.α data.β data.Qfn,
        (deltaList (ds.map (fun y => gboxVal y.1)) fQ (data.x₀ + gboxVal g.1) : ℝ)) / (2 : ℝ) ^ data.mAP|
  simp_rw [hmul_eq]
  have hfQ_abs : ∀ g : GAP data.α data.β data.Qfn,
      |(deltaList (ds.map (fun y => gboxVal y.1)) fQ (data.x₀ + gboxVal g.1) : ℝ)| ≤ 1 := fun g => by
    have h1 : ∀ y, |fQ y| ≤ 1 := fun y => by
      dsimp only [fQ]; unfold chiProd; rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_chiMultiP_le_one _ _ _ _)).trans_eq Finset.prod_const_one
    exact_mod_cast deltaList_abs_le_one _ h1 _
  have hprod_tele : ∀ (g : GAP data.α data.β data.Qfn),
      |(1 : ℝ) - (deltaList (ds.map (fun y => gboxVal y.1)) fB (data.x₀ + gboxVal g.1) : ℝ)| ≤
        ∑ r : Fin data.t, |(1 : ℝ) - (deltaList (ds.map (fun y => gboxVal y.1))
          (chiProd data.compM data.compU (data.B r)) (data.x₀ + gboxVal g.1) : ℝ)| := fun g => by
    have hfb : deltaList (ds.map (fun y => gboxVal y.1)) fB (data.x₀ + gboxVal g.1) =
        ∏ r : Fin data.t, deltaList (ds.map (fun y => gboxVal y.1)) (chiProd data.compM data.compU (data.B r)) (data.x₀ + gboxVal g.1) := by
      dsimp only [fB]; exact deltaList_finset_prod _ Finset.univ _ _
    rw [hfb, Int.cast_prod]
    have hle1 : ∀ r : Fin data.t, |(deltaList (ds.map (fun y => gboxVal y.1))
        (chiProd data.compM data.compU (data.B r)) (data.x₀ + gboxVal g.1) : ℝ)| ≤ 1 := fun r => by
      have h1 : ∀ y, |chiProd data.compM data.compU (data.B r) y| ≤ 1 := fun y => by
        unfold chiProd; rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_chiMultiP_le_one _ _ _ _)).trans_eq Finset.prod_const_one
      exact_mod_cast deltaList_abs_le_one _ h1 _
    have hgen : ∀ (S : Finset (Fin data.t)) (a : Fin data.t → ℝ), (∀ r ∈ S, |a r| ≤ 1) →
        |(1 : ℝ) - ∏ r ∈ S, a r| ≤ ∑ r ∈ S, |(1 : ℝ) - a r| := fun S a ha => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr]
        rw [show (1 : ℝ) - a r * ∏ i ∈ s, a i = ((1 : ℝ) - a r) + a r * ((1 : ℝ) - ∏ i ∈ s, a i) by ring]
        calc _ ≤ |(1 : ℝ) - a r| + |a r| * |(1 : ℝ) - ∏ i ∈ s, a i| := by rw [← abs_mul]; exact abs_add_le _ _
          _ ≤ |(1 : ℝ) - a r| + 1 * ∑ i ∈ s, |(1 : ℝ) - a i| :=
              add_le_add le_rfl (mul_le_mul (ha r (Finset.mem_insert_self _ _))
                (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))) (abs_nonneg _) zero_le_one)
          _ = _ := by rw [one_mul]
    exact hgen Finset.univ _ (fun r _ => hle1 r)
  have hdiff_le : |(∑ g : GAP data.α data.β data.Qfn,
        (deltaList (ds.map (fun y => gboxVal y.1)) fB (data.x₀ + gboxVal g.1) : ℝ) *
          (deltaList (ds.map (fun y => gboxVal y.1)) fQ (data.x₀ + gboxVal g.1) : ℝ)) -
      (∑ g : GAP data.α data.β data.Qfn,
        (deltaList (ds.map (fun y => gboxVal y.1)) fQ (data.x₀ + gboxVal g.1) : ℝ))| ≤
      (2 : ℝ) ^ data.mAP * data.E_ind := by
    calc _ = |∑ g : GAP data.α data.β data.Qfn,
            ((deltaList (ds.map (fun y => gboxVal y.1)) fB (data.x₀ + gboxVal g.1) : ℝ) - 1) *
              (deltaList (ds.map (fun y => gboxVal y.1)) fQ (data.x₀ + gboxVal g.1) : ℝ)| := by
          rw [← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl (fun g _ => by ring)
      _ ≤ ∑ g : GAP data.α data.β data.Qfn,
            |(1 : ℝ) - (deltaList (ds.map (fun y => gboxVal y.1)) fB (data.x₀ + gboxVal g.1) : ℝ)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun g _ => by
            rw [abs_mul, abs_sub_comm]
            exact (mul_le_mul_of_nonneg_left (hfQ_abs g) (abs_nonneg _)).trans_eq (mul_one _)))
      _ ≤ ∑ r : Fin data.t, ∑ g : GAP data.α data.β data.Qfn,
            |(1 : ℝ) - (deltaList (ds.map (fun y => gboxVal y.1))
              (chiProd data.compM data.compU (data.B r)) (data.x₀ + gboxVal g.1) : ℝ)| := by
          rw [Finset.sum_comm]; exact Finset.sum_le_sum (fun g _ => hprod_tele g)
      _ ≤ (2 : ℝ) ^ data.mAP * data.E_ind := by
          unfold APFibreSplitData.E_ind; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum (fun r _ => ?_)
          set i0 := 1 + 3 * r.1
          have hi0 : i0 + 3 ≤ ds.length := by rw [hds_len]; unfold APFibreSplitData.kSteps; omega
          set ds_other := ds.take i0 ++ ds.drop (i0 + 3)
          have hlen_o : ds_other.length = data.kSteps - 3 := by
            simp [ds_other, List.length_take, List.length_drop, hds_len]; omega
          have hperm : ds.Perm (ds_other ++ [ds[i0]'(by omega), ds[i0 + 1]'(by omega), ds[i0 + 2]'(by omega)]) := by
            have h0 := (List.take_append_drop i0 ds).symm
            have h1 := List.drop_eq_getElem_cons (i := i0) (l := ds) (by omega)
            have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := ds) (by omega)
            have h3 := List.drop_eq_getElem_cons (i := i0 + 2) (l := ds) (by omega)
            rw [h3] at h2; rw [h2] at h1; rw [h1] at h0
            have hsplit : ds = ds.take i0 ++ ([ds[i0]'(by omega), ds[i0 + 1]'(by omega), ds[i0 + 2]'(by omega)] ++ ds.drop (i0 + 3)) :=
              h0.trans (by simp)
            have hp1 : ([ds[i0]'(by omega), ds[i0 + 1]'(by omega), ds[i0 + 2]'(by omega)] ++ ds.drop (i0 + 3)).Perm
                (ds.drop (i0 + 3) ++ [ds[i0]'(by omega), ds[i0 + 1]'(by omega), ds[i0 + 2]'(by omega)]) := List.perm_append_comm
            exact (List.Perm.of_eq hsplit).trans (by simpa [ds_other, List.append_assoc] using hp1.append_left (ds.take i0))
          have hperm_map : (ds.map (fun y => gboxVal y.1)).Perm
              (ds_other.map (fun y => gboxVal y.1) ++ [gboxVal (ds[i0]'(by omega)).1, gboxVal (ds[i0 + 1]'(by omega)).1, gboxVal (ds[i0 + 2]'(by omega)).1]) := by
            simpa [List.map_append] using hperm.map (fun y : GAP data.α data.β data.Qfn => gboxVal y.1)
          have hhd : ∀ q : Fin 3, data.B r ∣ frobNormMap (gboxVal (ds[i0 + q.1]'(by omega)).1) := fun q => by
            have hmem := mem_listProd_getElem hds (i0 + q.1) (by rw [hYlen]; unfold APFibreSplitData.kSteps; omega)
            have hYq : Ys[i0 + q.1]'(by rw [hYlen]; unfold APFibreSplitData.kSteps; omega) =
                subgroupAP_FN data.α data.β data.Qfn (data.Bmod r) := by
              simpa [Ys, i0, show 1 + 3 * r.1 + q.1 = (3 * r.1 + q.1) + 1 by omega] using binList_getElem data r q
            rw [hYq] at hmem; exact dvd_trans (data.hB_Bmod r) hmem
          have hrew_sum : (∑ g : GAP data.α data.β data.Qfn, |(1 : ℝ) - (deltaList (ds.map (fun y => gboxVal y.1))
                (chiProd data.compM data.compU (data.B r)) (data.x₀ + gboxVal g.1) : ℝ)|) =
              ∑ g : GAP data.α data.β data.Qfn, |(1 : ℝ) - (deltaList (ds_other.map (fun y => gboxVal y.1) ++
                [gboxVal (ds[i0]'(by omega)).1, gboxVal (ds[i0 + 1]'(by omega)).1, gboxVal (ds[i0 + 2]'(by omega)).1])
                (chiProd data.compM data.compU (data.B r)) (data.x₀ + gboxVal g.1) : ℝ)| :=
            Finset.sum_congr rfl (fun g _ => by rw [deltaList_perm hperm_map])
          rw [hrew_sum]
          have hb := twisted_3step_annihilation_l1 data.hbal data.x₀ data.compM data.compU data.hQfn data.hQfn_le
            (data.hBm r) (data.hB_U r) (data.hB_pole_free r) ds_other (hhd ⟨0, by omega⟩) (hhd ⟨1, by omega⟩) (hhd ⟨2, by omega⟩)
          rw [hlen_o] at hb
          have hsub_z : (-(data.α + data.β - data.Qfn.natDegree : ℤ)) = -((data.α + data.β - data.Qfn.natDegree : ℕ) : ℤ) := by
            have := data.hQfn_le; omega
          simp_rw [hsub_z] at hb
          exact hb.trans_eq (by unfold APFibreSplitData.mAP; ring)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ data.mAP := by positivity
  set S_BQ := ∑ g : GAP data.α data.β data.Qfn,
    (deltaList (ds.map (fun y => gboxVal y.1)) fB (data.x₀ + gboxVal g.1) : ℝ) *
      (deltaList (ds.map (fun y => gboxVal y.1)) fQ (data.x₀ + gboxVal g.1) : ℝ)
  set S_Q := ∑ g : GAP data.α data.β data.Qfn,
    (deltaList (ds.map (fun y => gboxVal y.1)) fQ (data.x₀ + gboxVal g.1) : ℝ)
  have htri : |S_BQ| ≤ |S_BQ - S_Q| + |S_Q| := by simpa [sub_add_cancel] using abs_add_le (S_BQ - S_Q) S_Q
  calc |S_BQ / (2 : ℝ) ^ data.mAP|
      ≤ |S_BQ - S_Q| / (2 : ℝ) ^ data.mAP + |S_Q / (2 : ℝ) ^ data.mAP| := by
        rw [abs_div, abs_div, abs_of_pos h2m_pos, ← add_div]
        exact div_le_div_of_nonneg_right htri h2m_pos.le
    _ ≤ data.E_ind + |S_Q / (2 : ℝ) ^ data.mAP| := add_le_add (by rw [div_le_iff₀ h2m_pos, mul_comm]; exact hdiff_le) le_rfl

private theorem twisted_vaporization_step (data : APFibreSplitData) (ht1 : 1 ≤ data.t)
    (fR_gap ψ : GAP data.α data.β data.Qfn → ℤ)
    (hfR_abs : ∀ g, |fR_gap g| ≤ 1)
    (hfR_inv : ∀ g y, y ∈ subgroupAP_R data.α data.β data.Qfn data.R → fR_gap (g + y) = fR_gap g)
    (hψ_d3 : ∀ d₁ d₂ d₃ g, deltaList [d₁, d₂, d₃] ψ g = 1) :
    let Ys := subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data
    (|apSubBoxSumTwisted data fR_gap ψ| / (2 : ℝ) ^ data.mAP) ^ (2 ^ data.kSteps) ≤
      data.E_ind + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys,
          |(∑ g : GAP data.α data.β data.Qfn,
              (deltaList (ds.map (fun y => gboxVal y.1)) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) /
            (2 : ℝ) ^ data.mAP| := by
  intro Ys
  have hGcard : (Fintype.card (GAP data.α data.β data.Qfn) : ℝ) = (2 : ℝ) ^ data.mAP := by
    exact_mod_cast card_GAP data.hbal data.hQfn data.hQfn_le
  have hk_eq : (apBinSubgroupList data).length + 1 = data.kSteps := by rw [binList_len]; rfl
  let gR : GAP data.α data.β data.Qfn → ℝ := fun g => (fR_gap g : ℝ)
  let fBQ_int : GAP data.α data.β data.Qfn → ℤ := fun g =>
    (∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) (data.x₀ + gboxVal g.1)) *
      chiProd data.compM data.compU data.Qstar (data.x₀ + gboxVal g.1)
  let fTw : GAP data.α data.β data.Qfn → ℝ := fun g => ((ψ g * fBQ_int g : ℤ) : ℝ)
  have hsum_eq : apSubBoxSumTwisted data fR_gap ψ = ∑ g : GAP data.α data.β data.Qfn, gR g * fTw g := by
    unfold apSubBoxSumTwisted; refine Finset.sum_congr rfl (fun g _ => ?_); dsimp only [gR, fTw, fBQ_int]; push_cast; ring
  have hCS := weightedIteratedSubgroupCS (subgroupAP_R data.α data.β data.Qfn data.R) (apBinSubgroupList data)
    gR fTw (fun g => by dsimp only [gR]; exact_mod_cast hfR_abs g)
    (fun g y hy => by dsimp only [gR]; exact_mod_cast hfR_inv g y hy)
  rw [← hsum_eq, hGcard, hk_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ data.mAP)] at hCS
  have hprod_one := listProd_weight_mul_card_loc Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hdelta_int : ∀ (k : GAP data.α data.β data.Qfn → ℤ) (l : List (GAP data.α data.β data.Qfn)) (x : GAP data.α data.β data.Qfn),
      deltaListR l (fun y => (k y : ℝ)) x = (deltaList l k x : ℝ) := fun k l => by
    induction l generalizing k with
    | nil => intro _; rfl
    | cons a ls ihs =>
      intro x; change deltaListR ls (deltaOneR a (fun y => (k y : ℝ))) x = (deltaList ls (deltaOne a k) x : ℝ)
      have hstep : deltaOneR a (fun y => (k y : ℝ)) = fun y => (deltaOne a k y : ℝ) := by
        ext y; unfold deltaOneR deltaOne; push_cast; rfl
      rw [hstep]; exact ihs _ x
  have hdelta_box : ∀ (k : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ) (l : List (GAP data.α data.β data.Qfn)) (x : GAP data.α data.β data.Qfn),
      deltaList l (fun y => k (data.x₀ + gboxVal y.1)) x =
        deltaList (l.map (fun y => gboxVal y.1)) k (data.x₀ + gboxVal x.1) := fun k l => by
    induction l generalizing k with
    | nil => intro _; rfl
    | cons a ls ihs =>
      intro x; simp only [List.map_cons, deltaList_cons]
      have hstep : deltaOne a (fun y => k (data.x₀ + gboxVal y.1)) =
          fun y => deltaOne (gboxVal a.1) k (data.x₀ + gboxVal y.1) := by
        ext y; unfold deltaOne; dsimp only; rw [show (y + a).1 = y.1 + a.1 from rfl, gboxVal_add, add_assoc]
      rw [hstep]; exact ihs _ x
  change (|apSubBoxSumTwisted data fR_gap ψ| / (2 : ℝ) ^ data.mAP) ^ 2 ^ data.kSteps ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ δ ∈ listProd Ys, |(∑ x, deltaListR δ fTw x) / (2 : ℝ) ^ data.mAP| at hCS
  calc (|apSubBoxSumTwisted data fR_gap ψ| / (2 : ℝ) ^ data.mAP) ^ 2 ^ data.kSteps
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind + |(∑ g : GAP data.α data.β data.Qfn,
            (deltaList (ds.map (fun y => gboxVal y.1)) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) /
            (2 : ℝ) ^ data.mAP|) :=
        hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds => by
          have hds_ge3 : 3 ≤ ds.length := by
            have hl := mem_listProd_length hds
            have hYl : Ys.length = data.kSteps := by simp [Ys, binList_len, APFibreSplitData.kSteps]
            unfold APFibreSplitData.kSteps at hYl; omega
          have hrew : (∑ x : GAP data.α data.β data.Qfn, deltaListR ds fTw x) =
              ∑ g : GAP data.α data.β data.Qfn,
                (deltaList (ds.map (fun y => gboxVal y.1))
                  (fun x => (∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) x) *
                    chiProd data.compM data.compU data.Qstar x) (data.x₀ + gboxVal g.1) : ℝ) :=
            Finset.sum_congr rfl (fun g _ => by
              dsimp only [fTw]; rw [hdelta_int (fun y => ψ y * fBQ_int y) ds g, deltaList_mul,
                deltaList_eq_one_of_three_eq_one hψ_d3 hds_ge3 g, one_mul]
              exact congrArg (Int.cast (R := ℝ)) (hdelta_box
                (fun x => (∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) x) *
                  chiProd data.compM data.compU data.Qstar x) ds g))
          rw [hrew]; exact twisted_bin_vaporization_pt data hds)) hprod_nn)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, ← mul_assoc, hprod_one, one_mul]

/-! ## §3. Qstar Strata & Final `Y_FN(Qfn * Qstar)` Step -/

private theorem card_frobNorm_dvd_snd_le_loc {α β : ℕ} (_hbal : α = β ∨ α = β + 1)
    {Q P : (ZMod 2)[X]} (_hQm : Q.Monic) (hPr : Prime P) (hP1 : P ∣ Q) (hP2 : ¬ P ^ 2 ∣ Q) :
    ((frobNormSubspace α β Q).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card * 2 ^ P.natDegree ≤
      2 ^ (α + β - Q.natDegree) := by
  have hPm := monic_of_ne_zero hPr.ne_zero
  have hdvd_w : ∀ w : Polynomial.degreeLT (ZMod 2) (α + β - Q.natDegree),
      splitPair (Q * w.1) ≠ 0 → P ∣ (splitPair (Q * w.1)).2 → w.1 ≠ 0 ∧ P ∣ w.1 := fun w hne hPd2 => by
    have hw0 : w.1 ≠ 0 := fun h0 => hne (by
      rw [h0, mul_zero]; apply frobNormMap_injective; rw [frobNormMap_splitPair, frobNormMap_zero])
    refine ⟨hw0, ?_⟩
    set δ := splitPair (Q * w.1)
    have hN : δ.1 ^ 2 + Polynomial.X * δ.2 ^ 2 = Q * w.1 := frobNormMap_splitPair (Q * w.1)
    have hPd1 : P ∣ δ.1 := hPr.dvd_of_dvd_pow (by
      have heq : δ.1 ^ 2 = Q * w.1 - Polynomial.X * δ.2 ^ 2 := by linear_combination hN
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_left hP1 _) (dvd_mul_of_dvd_right (dvd_pow hPd2 (by decide)) _))
    have hP2N : P ^ 2 ∣ Q * w.1 := by
      rw [← hN]; exact dvd_add (pow_dvd_pow_of_dvd hPd1 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPd2 2) _)
    obtain ⟨Q', hQ'⟩ := hP1
    have hPnotQ' : ¬ (P ∣ Q') := fun ⟨k, hk⟩ => hP2 ⟨k, by rw [hQ', hk]; ring⟩
    obtain ⟨k, hk⟩ := hP2N
    have hPw : P ∣ Q' * w.1 := ⟨k, mul_left_cancel₀ hPr.ne_zero (by
      calc P * (Q' * w.1) = (P * Q') * w.1 := by ring
        _ = Q * w.1 := by rw [← hQ']
        _ = P * (P * k) := by rw [hk, sq, mul_assoc])⟩
    exact (hPr.dvd_or_dvd hPw).resolve_left hPnotQ'
  set N := α + β - Q.natDegree
  unfold frobNormSubspace; rw [Finset.filter_image]
  have hle_w : ((Finset.univ.filter (fun w : Polynomial.degreeLT (ZMod 2) N =>
      splitPair (Q * w.1) ≠ 0 ∧ P ∣ (splitPair (Q * w.1)).2)).image (fun w => splitPair (Q * w.1))).card ≤
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter (fun w => w.1 ≠ 0 ∧ P ∣ w.1)).card :=
    Finset.card_image_le.trans (Finset.card_le_card (fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdvd_w w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2⟩))
  by_cases hNP : N < P.natDegree
  · have hemp : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter (fun w => w.1 ≠ 0 ∧ P ∣ w.1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; obtain ⟨hw0, hPw⟩ := (Finset.mem_filter.mp hw).2
      exact hw0 (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hPm
        (Polynomial.mem_degreeLT.mpr (lt_trans (Polynomial.mem_degreeLT.mp w.2) (WithBot.coe_lt_coe.mpr hNP))) hPw)
    rw [hemp, Finset.card_empty] at hle_w; rw [Nat.eq_zero_of_le_zero hle_w, zero_mul]; exact Nat.zero_le _
  · push Not at hNP
    have hcnt : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter (fun w => w.1 ≠ 0 ∧ P ∣ w.1)).card ≤
        2 ^ (N - P.natDegree) := by
      have hsub : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter (fun w => w.1 ≠ 0 ∧ P ∣ w.1) ⊆
          (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N - P.natDegree))).image (fun q => ⟨P * q.1, by
            rw [Polynomial.mem_degreeLT]; by_cases hq0 : q.1 = 0
            · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
            · have hlt := Polynomial.mem_degreeLT.mp q.2; rw [Polynomial.degree_eq_natDegree hq0] at hlt
              have hqd : q.1.natDegree < N - P.natDegree := WithBot.coe_lt_coe.mp hlt
              rw [Polynomial.degree_eq_natDegree (mul_ne_zero hPm.ne_zero hq0), Polynomial.natDegree_mul hPm.ne_zero hq0]
              exact WithBot.coe_lt_coe.mpr (show P.natDegree + q.1.natDegree < N by omega)⟩) := fun w hw => by
        obtain ⟨hw0, ⟨q, hq⟩⟩ := (Finset.mem_filter.mp hw).2
        have hq0 : q ≠ 0 := fun h0 => hw0 (by rw [hq, h0, mul_zero])
        have hqmem : q ∈ Polynomial.degreeLT (ZMod 2) (N - P.natDegree) := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hq0]
          have hlt := Polynomial.mem_degreeLT.mp w.2
          rw [Polynomial.degree_eq_natDegree hw0, hq, Polynomial.natDegree_mul hPm.ne_zero hq0] at hlt
          have hnat : P.natDegree + q.natDegree < N := WithBot.coe_lt_coe.mp hlt
          exact WithBot.coe_lt_coe.mpr (show q.natDegree < N - P.natDegree by omega)
        exact Finset.mem_image.mpr ⟨⟨q, hqmem⟩, Finset.mem_univ _, Subtype.ext hq.symm⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [Char2Chowla.Part16.card_degreeLT_zmod2]))
    calc _ ≤ 2 ^ (N - P.natDegree) * 2 ^ P.natDegree := Nat.mul_le_mul_right _ (hle_w.trans hcnt)
      _ = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hNP]

private theorem isCoprime_dvd_right_loc {A B P : (ZMod 2)[X]} (h : IsCoprime A B) (hd : P ∣ B) :
    IsCoprime A P := by obtain ⟨u, v, huv⟩ := h; obtain ⟨k, rfl⟩ := hd; exact ⟨u, v * k, by linear_combination huv⟩

private theorem twisted_div_prob_bound (data : APFibreSplitData) :
    let YQ := subgroupAP_FN data.α data.β data.Qfn (data.Qfn * data.Qstar)
    let isDivDeg : GAP data.α data.β data.Qfn → Prop := fun δk =>
      δk ≠ 0 ∧ ∃ P ∈ irredSupp data.Qstar, P ∣ (gboxVal δk.1).2
    (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤
      (data.omegaStar : ℝ) * (2 : ℝ) ^ (-(data.j₀ : ℤ)) := by
  intro YQ isDivDeg
  have hQQm : (data.Qfn * data.Qstar).Monic := data.hQfn.mul data.hQmon
  have hQQd : (data.Qfn * data.Qstar).natDegree ≤ data.α + data.β := by
    rw [Polynomial.natDegree_mul data.hQfn.ne_zero data.hQmon.ne_zero]; have := data.hQdeg_lt; omega
  have hYQ_card : (subgroupCard YQ : ℝ) = (2 : ℝ) ^ (data.α + data.β - (data.Qfn * data.Qstar).natDegree) := by
    exact_mod_cast card_subgroupAP_FN data.hbal hQQm (dvd_mul_right _ _) hQQd
  have hYQ_pos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hYQ_pos]
  calc (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0)
      ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ), ∑ P ∈ irredSupp data.Qstar,
          if δk ≠ 0 ∧ P ∣ (gboxVal δk.1).2 then (1 : ℝ) else 0 := Finset.sum_le_sum (fun δk _ => by
        by_cases hd : isDivDeg δk
        · rw [ite_eq_left hd]; obtain ⟨hne, P, hP, hPd⟩ := hd
          simpa [hne, hPd] using Finset.single_le_sum (f := fun Q => if δk ≠ 0 ∧ Q ∣ (gboxVal δk.1).2 then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hP
        · rw [ite_eq_right hd]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    _ = ∑ P ∈ irredSupp data.Qstar,
          (((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxVal δk.1).2)).card : ℝ) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ _P ∈ irredSupp data.Qstar, (2 : ℝ) ^ (-(data.j₀ : ℤ)) * (subgroupCard YQ : ℝ) :=
        Finset.sum_le_sum (fun P hP => by
          have hPr := prime_of_mem_irredSupp hP
          have hPQ : P ∣ data.Qstar := (dvd_iff_mult_pos hPr data.hQmon.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
          have hP2 : ¬ P ^ 2 ∣ data.Qfn * data.Qstar := fun h2 => by
            have hcop : IsCoprime data.Qfn (P ^ 2) := (isCoprime_dvd_right_loc data.hcopQfnQ hPQ).pow_right
            exact hPr.not_isUnit (data.hQsqf P (by rw [sq] at hcop h2; exact hcop.symm.dvd_of_dvd_mul_left h2))
          have hcnt : ((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxVal δk.1).2)).card * 2 ^ P.natDegree ≤
              2 ^ (data.α + data.β - (data.Qfn * data.Qstar).natDegree) := by
            have hinj : ((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxVal δk.1).2)).card ≤
                ((frobNormSubspace data.α data.β (data.Qfn * data.Qstar)).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card := by
              refine Finset.card_le_card_of_injOn (fun g => gboxVal g.1) (fun g hg => ?_)
                (fun g₁ _ g₂ _ heq => Subtype.ext (gboxVal_injective heq))
              have hm := Finset.mem_filter.mp hg
              have hmem : gboxVal g.1 ∈ frobNormSubspace data.α data.β (data.Qfn * data.Qstar) :=
                (mem_frobNormSubspace_iff data.hbal hQQm hQQd _).mpr
                  ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, (Finset.mem_filter.mp hm.1).2⟩
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem,
                fun h0 => hm.2.1 (Subtype.ext (gboxVal_injective (h0.trans gboxVal_zero.symm))), hm.2.2⟩)
            exact (Nat.mul_le_mul_right _ hinj).trans
              (card_frobNorm_dvd_snd_le_loc data.hbal hQQm hPr (dvd_mul_of_dvd_right hPQ _) hP2)
          have hcntR : ((((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxVal δk.1).2)).card : ℝ)) *
              (2 : ℝ) ^ P.natDegree ≤ (subgroupCard YQ : ℝ) := by rw [hYQ_card]; exact_mod_cast hcnt
          have hj := (data.hQ_good P hP).2.2.1
          calc _ ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (subgroupCard YQ : ℝ) := by
                rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hcntR
            _ ≤ (2 : ℝ) ^ (-(data.j₀ : ℤ)) * (subgroupCard YQ : ℝ) :=
                mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) hYQ_pos.le)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; unfold APFibreSplitData.omegaStar; ring

private def twBadAt (data : APFibreSplitData) (P : (ZMod 2)[X])
    (pre : List (GAP data.α data.β data.Qfn)) (y : GAP data.α data.β data.Qfn) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let _ : Fintype (AdjoinRoot P) :=
      Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
    let Sprev := iterSymmDiff ((pre.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P))
    Sprev.Nonempty ∧ poleCoord P (gboxVal y.1) ∈ poleStab Sprev

private theorem tw_stab_step_aux (data : APFibreSplitData)
    {P : (ZMod 2)[X]} (hP : P ∈ irredSupp data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : ℕ) (hjlt : j < (subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data).length)
    (hfib : ∀ t : AdjoinRoot P,
      (((Finset.univ.filter (· ∈ (subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data)[j])).filter
        (fun y => poleCoord P (gboxVal y.1) = t)).card : ℝ) ≤
        ((2 : ℝ) ^ (-(data.j₀ : ℤ)) + (2 : ℝ) ^ (-(data.mR0 : ℤ)) + data.maxBinInv) *
        (subgroupCard ((subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data)[j]) : ℝ))
    (pre : List (GAP data.α data.β data.Qfn)) (hpre : pre.length = j)
    (Q : GAP data.α data.β data.Qfn → Prop)
    (hQ : ∀ y, Q y →
      let Sprev := iterSymmDiff ((pre.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P))
      Sprev.Nonempty ∧ poleCoord P (gboxVal y.1) ∈ poleStab Sprev) :
    let Ys := subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data
    let pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) + (2 : ℝ) ^ (-(data.mR0 : ℤ)) + data.maxBinInv
    (((Finset.univ.filter (· ∈ Ys[j])).filter (fun y => Q y)).card : ℝ) ≤
      (2 : ℝ) ^ j * (data.L : ℝ) * pBase * (subgroupCard (Ys[j]) : ℝ) := by
  intro Ys pBase
  set Sprev := iterSymmDiff ((pre.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P))
  have hpB_nn : 0 ≤ pBase := add_nonneg (add_nonneg (by positivity) (by positivity)) data.maxBinInv_nonneg
  set Yj : Finset (GAP data.α data.β data.Qfn) := Finset.univ.filter (· ∈ Ys[j])
  by_cases hne : Sprev.Nonempty
  · have hScard : Sprev.card ≤ 2 ^ j * data.L := by
      calc Sprev.card ≤ 2 ^ ((pre.map (fun g => gboxVal g.1)).map (poleCoord P)).length * (poleSet P (data.compU P)).card :=
            card_iterSymmDiff_le _ _
        _ ≤ 2 ^ j * data.L := by
            rw [List.length_map, List.length_map, hpre]
            exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
    have hPstab : (poleStab Sprev).card ≤ 2 ^ j * data.L := (card_poleStab_le hne).trans hScard
    have hunion : (Yj.filter (fun y => Q y)).card ≤
        ∑ t ∈ poleStab Sprev, (Yj.filter (fun y => poleCoord P (gboxVal y.1) = t)).card := by
      refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
      have hm := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨poleCoord P (gboxVal y.1), (hQ y hm.2).2, Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
    have hsum_t : ((Yj.filter (fun y => Q y)).card : ℝ) ≤
        ∑ t ∈ poleStab Sprev, ((Yj.filter (fun y => poleCoord P (gboxVal y.1) = t)).card : ℝ) :=
      (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
    set B := pBase * (subgroupCard (Ys[j]) : ℝ)
    calc ((Yj.filter (fun y => Q y)).card : ℝ)
        ≤ ∑ _t ∈ poleStab Sprev, B := hsum_t.trans (Finset.sum_le_sum (fun t _ => hfib t))
      _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ j * data.L : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hPstab) (mul_nonneg hpB_nn (Nat.cast_nonneg _))
      _ = (2 : ℝ) ^ j * (data.L : ℝ) * pBase * (subgroupCard (Ys[j]) : ℝ) := by dsimp only [B]; push_cast; ring
  · have hemp : Yj.filter (fun y => Q y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (hQ y (Finset.mem_filter.mp hy).2).1
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

private theorem tw_stab_single_step (data : APFibreSplitData)
    {P : (ZMod 2)[X]} (hP : P ∈ irredSupp data.Qstar)
    (j : ℕ) (hjlt : j < (subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data).length)
    (pre : List (GAP data.α data.β data.Qfn)) (hpre : pre.length = j) :
    let Ys := subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data
    let pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) + (2 : ℝ) ^ (-(data.mR0 : ℤ)) + data.maxBinInv
    (((Finset.univ.filter (· ∈ Ys[j])).filter (fun y => twBadAt data P pre y)).card : ℝ) ≤
      (2 : ℝ) ^ j * (data.L : ℝ) * pBase * (subgroupCard (Ys[j]) : ℝ) := by
  intro Ys pBase
  have hPr := prime_of_mem_irredSupp hP; have hIrr := hPr.irreducible; have hPm := monic_of_ne_zero hPr.ne_zero
  have hPQ : P ∣ data.Qstar := (dvd_iff_mult_pos hPr data.hQmon.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
  have hj := (data.hQ_good P hP).2.2.1
  let : Fact (Irreducible P) := ⟨hIrr⟩
  let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPm
  have hfib : ∀ t : AdjoinRoot P,
      (((Finset.univ.filter (· ∈ Ys[j])).filter (fun y => poleCoord P (gboxVal y.1) = t)).card : ℝ) ≤
        pBase * (subgroupCard (Ys[j]) : ℝ) := fun t => by
    obtain ⟨tpoly, rfl⟩ : ∃ tp : (ZMod 2)[X], t = AdjoinRoot.mk P tp :=
      AdjoinRoot.induction_on P t (fun tp => ⟨tp, rfl⟩)
    have hinc : (Finset.univ.filter (· ∈ Ys[j])).filter (fun y => poleCoord P (gboxVal y.1) = AdjoinRoot.mk P tpoly) ⊆
        (Finset.univ.filter (· ∈ Ys[j])).filter (fun y => P ∣ frobNormMap (gboxVal y.1) - tpoly ^ 2) := fun y hy => by
      have hm := Finset.mem_filter.mp hy; refine Finset.mem_filter.mpr ⟨hm.1, ?_⟩
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoord_sq P (gboxVal y.1), hm.2, sub_self]
    refine (Nat.cast_le.mpr (Finset.card_le_card hinc)).trans ?_
    cases j with
    | zero =>
      have hY0 : Ys[0]'hjlt = subgroupAP_R data.α data.β data.Qfn data.R := rfl
      rw [hY0]
      have hcard := card_subgroupAP_R data.hbal data.hQfn data.hRm data.hRdegA data.hRdegB data.hRrem_le
      have hcnt := card_subgroupAP_R_congr_le data.hbal data.hQfn data.hRm hPm
        (isCoprime_dvd_right_loc data.hcopQfnQ hPQ) (isCoprime_dvd_right_loc data.hcopRQ hPQ)
        data.hRdegA data.hRdegB data.hRrem_le tpoly
      have hpos : (0 : ℝ) < (2 : ℝ) ^ data.mR0 := by positivity
      rw [show (subgroupCard (subgroupAP_R data.α data.β data.Qfn data.R) : ℝ) = (2 : ℝ) ^ data.mR0 by exact_mod_cast hcard]
      have hR : (((Finset.univ.filter (· ∈ subgroupAP_R data.α data.β data.Qfn data.R)).filter
          (fun g => P ∣ frobNormMap (gboxVal g.1) - tpoly ^ 2)).card : ℝ) ≤
          ((2 ^ data.mR0 / 2 ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hcnt
      have hdiv : ((2 ^ data.mR0 / 2 ^ P.natDegree : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(data.j₀ : ℤ)) * (2 : ℝ) ^ data.mR0 := by
        calc _ ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (2 : ℝ) ^ data.mR0 := by
              rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self (2 ^ data.mR0) (2 ^ P.natDegree)
          _ ≤ _ := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) hpos.le
      have h1eq : (2 : ℝ) ^ (-(data.mR0 : ℤ)) * (2 : ℝ) ^ data.mR0 = 1 := by
        rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ hpos.ne']
      have hmb_nn := data.maxBinInv_nonneg; dsimp only [pBase]; nlinarith [hpos]
    | succ j' =>
      have hj_lt : j' < 3 * data.t := by simp only [List.length_cons, binList_len] at hjlt; omega
      set r : Fin data.t := ⟨j' / 3, by omega⟩; set q : Fin 3 := ⟨j' % 3, by omega⟩
      have hYj : Ys[j' + 1]'hjlt = subgroupAP_FN data.α data.β data.Qfn (data.Bmod r) := by
        have := binList_getElem data r q
        have hidx : 3 * r.1 + q.1 = j' := by dsimp only [r, q]; omega
        simpa [Ys, hidx] using this
      rw [hYj]
      have hBd : (data.Bmod r).natDegree ≤ data.α + data.β := by have := data.hBmod_deg r; omega
      have hcard := card_subgroupAP_FN data.hbal (data.hBmod_m r) (data.hQfn_Bmod r) hBd
      have hcnt : ((Finset.univ.filter (· ∈ subgroupAP_FN data.α data.β data.Qfn (data.Bmod r))).filter
          (fun g => P ∣ frobNormMap (gboxVal g.1) - tpoly ^ 2)).card ≤
          2 ^ (data.α + data.β - (data.Bmod r).natDegree) / 2 ^ P.natDegree + 1 := by
        have hinj : ((Finset.univ.filter (· ∈ subgroupAP_FN data.α data.β data.Qfn (data.Bmod r))).filter
            (fun g => P ∣ frobNormMap (gboxVal g.1) - tpoly ^ 2)).card ≤
            ((frobNormSubspace data.α data.β (data.Bmod r)).filter (fun δ => P ∣ frobNormMap δ - tpoly ^ 2)).card :=
          Finset.card_le_card_of_injOn (fun g => gboxVal g.1) (fun g hg => by
            have hm := Finset.mem_filter.mp hg
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(mem_frobNormSubspace_iff data.hbal (data.hBmod_m r) hBd _).mpr
              ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, (Finset.mem_filter.mp hm.1).2⟩, hm.2⟩))
            (fun g₁ _ g₂ _ heq => Subtype.ext (gboxVal_injective heq))
        exact hinj.trans (card_frobNorm_congr_le data.hbal (data.hBmod_m r) hPm
          (isCoprime_dvd_right_loc (data.hcopBmodQ r) hPQ) hBd tpoly)
      set mB := data.α + data.β - (data.Bmod r).natDegree
      have hpos : (0 : ℝ) < (2 : ℝ) ^ mB := by positivity
      rw [show (subgroupCard (subgroupAP_FN data.α data.β data.Qfn (data.Bmod r)) : ℝ) = (2 : ℝ) ^ mB by exact_mod_cast hcard]
      have hR : (((Finset.univ.filter (· ∈ subgroupAP_FN data.α data.β data.Qfn (data.Bmod r))).filter
          (fun g => P ∣ frobNormMap (gboxVal g.1) - tpoly ^ 2)).card : ℝ) ≤ ((2 ^ mB / 2 ^ P.natDegree : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcnt
      have hdiv : ((2 ^ mB / 2 ^ P.natDegree : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(data.j₀ : ℤ)) * (2 : ℝ) ^ mB := by
        calc _ ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (2 : ℝ) ^ mB := by
              rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self (2 ^ mB) (2 ^ P.natDegree)
          _ ≤ _ := mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) (by omega)) hpos.le
      have h1eq : (2 : ℝ) ^ (-(data.α + data.β - (data.Bmod r).natDegree : ℤ)) * (2 : ℝ) ^ mB = 1 := by
        have hsub : (-(data.α + data.β - (data.Bmod r).natDegree : ℤ)) = -(mB : ℤ) := by dsimp only [mB]; omega
        rw [hsub, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ hpos.ne']
      have hle_max := data.le_maxBinInv r
      have hmR_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(data.mR0 : ℤ)) := by positivity
      dsimp only [pBase]; nlinarith [hpos, h1eq, hle_max]
  exact tw_stab_step_aux data hP j hjlt hfib pre hpre (twBadAt data P pre) (fun y hy => hy hIrr)

private theorem twisted_stab_prob_bound (data : APFibreSplitData) :
    let Ys := subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data
    let isStab : List (GAP data.α data.β data.Qfn) → Prop := fun ds =>
      ∃ P ∈ irredSupp data.Qstar, ∃ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
        iterSymmDiff ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P)) = ∅
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ ds ∈ listProd Ys, if isStab ds then (1 : ℝ) else 0) ≤
      (data.omegaStar : ℝ) * (2 : ℝ) ^ data.kSteps * (data.L : ℝ) *
        ((2 : ℝ) ^ (-(data.j₀ : ℤ)) + (2 : ℝ) ^ (-(data.mR0 : ℤ)) + data.maxBinInv) := by
  intro Ys isStab
  set pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) + (2 : ℝ) ^ (-(data.mR0 : ℤ)) + data.maxBinInv
  have hpB_nn : 0 ≤ pBase := add_nonneg (add_nonneg (by positivity) (by positivity)) data.maxBinInv_nonneg
  have hYlen : Ys.length = data.kSteps := by simp [Ys, binList_len, APFibreSplitData.kSteps]
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hperP : ∀ P ∈ irredSupp data.Qstar,
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        (((listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
          let _ : Fact (Irreducible P) := ⟨hIrr⟩
          let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
          let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
          iterSymmDiff ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P)) = ∅)).card : ℝ) ≤
        (2 : ℝ) ^ data.kSteps * (data.L : ℝ) * pBase := fun P hP => by
    have hcovP : (listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
          let _ : Fact (Irreducible P) := ⟨hIrr⟩
          let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
          let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
          iterSymmDiff ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P)) = ∅) ⊆
        (Finset.range Ys.length).biUnion (fun j =>
          (listProd Ys).filter (fun ds => ∃ h : j < ds.length, twBadAt data P (ds.take j) ds[j])) := fun ds hds => by
      have hm := Finset.mem_filter.mp hds; obtain ⟨hIrr, hemp⟩ := hm.2
      let : Fact (Irreducible P) := ⟨hIrr⟩
      let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
      let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
      have hne0 : (poleSet P (data.compU P)).Nonempty := Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
      obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)) hne0 hemp
      have hjlt : j.1 < ds.length := by have := j.2; simp at this; exact this
      have htake : ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)).take j.1 =
          ((ds.take j.1).map (fun g => gboxVal g.1)).map (poleCoord P) := by rw [List.map_take, List.map_take]
      have hget : ((ds.map (fun g => gboxVal g.1)).map (poleCoord P))[j.1] = poleCoord P (gboxVal ds[j.1].1) := by simp
      rw [htake] at hjne hjmem; rw [hget] at hjmem
      exact Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_range.mpr (by rw [← mem_listProd_length hm.1]; exact hjlt),
        Finset.mem_filter.mpr ⟨hm.1, hjlt, fun _ => ⟨hjne, hjmem⟩⟩⟩
    have hstep_j : ∀ j ∈ Finset.range Ys.length,
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, twBadAt data P (ds.take j) ds[j])).card : ℝ) ≤
          (2 : ℝ) ^ j * (data.L : ℝ) * pBase := fun j hj =>
      listProd_prefix_prob_le Ys j (Finset.mem_range.mp hj) (twBadAt data P) ((2 : ℝ) ^ j * (data.L : ℝ) * pBase)
        (tw_stab_single_step data hP j (Finset.mem_range.mp hj))
    have hgeom : (∑ j ∈ Finset.range Ys.length, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ data.kSteps := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), hYlen]; linarith
    have hcard_le : (((listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
          let _ : Fact (Irreducible P) := ⟨hIrr⟩
          let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
          let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
          iterSymmDiff ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P)) = ∅)).card : ℝ) ≤
        ∑ j ∈ Finset.range Ys.length,
          (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, twBadAt data P (ds.take j) ds[j])).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcovP).trans Finset.card_biUnion_le
    calc _ ≤ ∑ j ∈ Finset.range Ys.length, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, twBadAt data P (ds.take j) ds[j])).card : ℝ) := by
          rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcard_le hprod_nn
      _ ≤ ∑ j ∈ Finset.range Ys.length, (2 : ℝ) ^ j * (data.L : ℝ) * pBase := Finset.sum_le_sum hstep_j
      _ = (∑ j ∈ Finset.range Ys.length, (2 : ℝ) ^ j) * ((data.L : ℝ) * pBase) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (2 : ℝ) ^ data.kSteps * ((data.L : ℝ) * pBase) := mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = _ := by ring
  have hcov : (listProd Ys).filter isStab ⊆ (irredSupp data.Qstar).biUnion (fun P =>
      (listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
        iterSymmDiff ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P)) = ∅)) := fun ds hds => by
    have hm := Finset.mem_filter.mp hds; obtain ⟨P, hP, hIrr, hemp⟩ := hm.2
    exact Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_filter.mpr ⟨hm.1, hIrr, hemp⟩⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc _ ≤ ∑ P ∈ irredSupp data.Qstar, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (((listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
            let _ : Fact (Irreducible P) := ⟨hIrr⟩
            let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
            let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
            iterSymmDiff ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P)) = ∅)).card : ℝ) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le) hprod_nn
    _ ≤ ∑ _P ∈ irredSupp data.Qstar, (2 : ℝ) ^ data.kSteps * (data.L : ℝ) * pBase := Finset.sum_le_sum hperP
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; unfold APFibreSplitData.omegaStar; ring

private theorem twisted_final_pt (data : APFibreSplitData)
    {ds : List (GAP data.α data.β data.Qfn)}
    (hds : ds ∈ listProd (subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data))
    {δk : GAP data.α data.β data.Qfn}
    (hδk : δk ∈ Finset.univ.filter (· ∈ subgroupAP_FN data.α data.β data.Qfn (data.Qfn * data.Qstar))) :
    let isDivDeg : GAP data.α data.β data.Qfn → Prop := fun δ =>
      δ ≠ 0 ∧ ∃ P ∈ irredSupp data.Qstar, P ∣ (gboxVal δ.1).2
    let isStab : List (GAP data.α data.β data.Qfn) → Prop := fun l =>
      ∃ P ∈ irredSupp data.Qstar, ∃ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
        iterSymmDiff ((l.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P)) = ∅
    let walshT : ℝ := ((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar *
      (2 : ℝ) ^ (-(data.mAP - data.Qstar.natDegree : ℤ))
    |(∑ g : GAP data.α data.β data.Qfn,
        (deltaList (ds.map (fun y => gboxVal y.1) ++ [gboxVal δk.1])
          (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) / (2 : ℝ) ^ data.mAP| ≤
      (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) + (if isStab ds then (1 : ℝ) else 0) + walshT := by
  intro isDivDeg isStab walshT
  have hGcard : (Fintype.card (GAP data.α data.β data.Qfn) : ℝ) = (2 : ℝ) ^ data.mAP := by
    exact_mod_cast card_GAP data.hbal data.hQfn data.hQfn_le
  have htriv : |(∑ g : GAP data.α data.β data.Qfn,
      (deltaList (ds.map (fun y => gboxVal y.1) ++ [gboxVal δk.1])
        (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) / (2 : ℝ) ^ data.mAP| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ data.mAP), div_le_one (by positivity)]
    calc _ ≤ ∑ _g : GAP data.α data.β data.Qfn, (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun g _ => by
            have h1 : ∀ y, |chiProd data.compM data.compU data.Qstar y| ≤ 1 := fun y => by
              unfold chiProd; rw [Finset.abs_prod]
              exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_chiMultiP_le_one _ _ _ _)).trans_eq Finset.prod_const_one
            exact_mod_cast deltaList_abs_le_one _ h1 _))
      _ = (2 : ℝ) ^ data.mAP := by simp [hGcard]
  have hw_nn : 0 ≤ walshT := by dsimp only [walshT]; positivity
  by_cases h0 : δk = 0
  · rw [ite_eq_left h0]
    have h1 : (0 : ℝ) ≤ if isDivDeg δk then 1 else 0 := by split_ifs <;> norm_num
    have h2 : (0 : ℝ) ≤ if isStab ds then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · by_cases hdiv : isDivDeg δk
    · rw [ite_eq_left hdiv, ite_eq_right h0]
      have h2 : (0 : ℝ) ≤ if isStab ds then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hst : isStab ds
      · rw [ite_eq_left hst, ite_eq_right h0, ite_eq_right hdiv]; linarith
      · have hku : data.Qstar ∣ frobNormMap (gboxVal δk.1) := dvd_trans (dvd_mul_left _ _) (Finset.mem_filter.mp hδk).2
        have hgood : ∀ P ∈ irredSupp data.Qstar,
            P ∣ data.compM P ∧ ¬ (P ^ 2 ∣ data.compM P) ∧ (data.compU P).card ≤ data.L ∧
            (∀ u₁ ∈ data.compU P, ∀ u₂ ∈ data.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧ ¬ (P ∣ (gboxVal δk.1).2) ∧
            ∀ (hIrr : Irreducible P),
              let _ : Fact (Irreducible P) := ⟨hIrr⟩
              let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
              let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
              (iterSymmDiff ((ds.map (fun y => gboxVal y.1)).map (poleCoord P)) (poleSet P (data.compU P))).Nonempty := fun P hP => by
          obtain ⟨hP1, hP2, _, _, hUL, hUinj⟩ := data.hQ_good P hP
          exact ⟨hP1, hP2, hUL, hUinj, fun hPd => hdiv ⟨h0, P, hP, hPd⟩,
            fun hIrr => Finset.nonempty_iff_ne_empty.mpr (fun hemp => hst ⟨P, hP, hIrr, hemp⟩)⟩
        have hlen_ds : (ds.map (fun y => gboxVal y.1)).length = data.kSteps := by
          rw [List.length_map, mem_listProd_length hds]; simp [binList_len, APFibreSplitData.kSteps]
        have hb := abs_apSubBox_delta_chiProd_le data.hbal data.x₀ data.compM data.compU data.hQfn data.hQfn_le
          data.hQmon data.hQsqf data.hQdeg1 data.hcopQfnQ data.hQdeg_ap (ds.map (fun y => gboxVal y.1)) (gboxVal δk.1) hku hgood
        rw [hlen_ds] at hb
        have hbr : |(∑ g : GAP data.α data.β data.Qfn,
            (deltaList (ds.map (fun y => gboxVal y.1) ++ [gboxVal δk.1])
              (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) / (2 : ℝ) ^ data.mAP| ≤ walshT := by
          have h2m : (0 : ℝ) < (2 : ℝ) ^ data.mAP := by positivity
          rw [abs_div, abs_of_pos h2m, div_le_iff₀ h2m]
          have hb' : |∑ g : GAP data.α data.β data.Qfn,
              (deltaList (ds.map (fun y => gboxVal y.1) ++ [gboxVal δk.1])
                (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)| ≤
              ((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar * (2 : ℝ) ^ data.Qstar.natDegree := by
            rw [← Int.cast_sum, ← Int.cast_abs]; exact_mod_cast hb
          refine hb'.trans_eq ?_; dsimp only [walshT]
          have hle : data.Qstar.natDegree ≤ data.mAP := le_of_lt data.hQdeg_lt
          have hsub_int : (-(data.mAP - data.Qstar.natDegree : ℤ)) = -((data.mAP - data.Qstar.natDegree : ℕ) : ℤ) := by omega
          have hpow : (2 : ℝ) ^ (-((data.mAP - data.Qstar.natDegree : ℕ) : ℤ)) * (2 : ℝ) ^ data.mAP = (2 : ℝ) ^ data.Qstar.natDegree := by
            rw [_root_.zpow_neg, zpow_natCast, show (2 : ℝ) ^ data.mAP = (2 : ℝ) ^ (data.mAP - data.Qstar.natDegree) * (2 : ℝ) ^ data.Qstar.natDegree by
              rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp
          rw [hsub_int]; linear_combination (((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar) * hpow.symm
        rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]; linarith

private theorem twisted_final_Qstar_and_strata (data : APFibreSplitData) :
    let Ys := subgroupAP_R data.α data.β data.Qfn data.R :: apBinSubgroupList data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ g : GAP data.α data.β data.Qfn,
            (deltaList (ds.map (fun y => gboxVal y.1)) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) /
          (2 : ℝ) ^ data.mAP|) ^ 2 ≤
      (2 : ℝ) ^ (-(data.mAP - data.Qstar.natDegree : ℤ)) +
      (data.omegaStar : ℝ) * (2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (data.omegaStar : ℝ) * (2 : ℝ) ^ data.kSteps * (data.L : ℝ) *
        ((2 : ℝ) ^ (-(data.j₀ : ℤ)) + (2 : ℝ) ^ (-(data.mR0 : ℤ)) + data.maxBinInv) +
      ((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar *
        (2 : ℝ) ^ (-(data.mAP - data.Qstar.natDegree : ℤ)) := by
  intro Ys
  set YQ := subgroupAP_FN data.α data.β data.Qfn (data.Qfn * data.Qstar)
  have hQQm : (data.Qfn * data.Qstar).Monic := data.hQfn.mul data.hQmon
  have hQQd : (data.Qfn * data.Qstar).natDegree ≤ data.α + data.β := by
    rw [Polynomial.natDegree_mul data.hQfn.ne_zero data.hQmon.ne_zero]; have := data.hQdeg_lt; omega
  have hQQ_sub : data.α + data.β - (data.Qfn * data.Qstar).natDegree = data.mAP - data.Qstar.natDegree := by
    rw [Polynomial.natDegree_mul data.hQfn.ne_zero data.hQmon.ne_zero]; unfold APFibreSplitData.mAP; omega
  have hYQ_card : (subgroupCard YQ : ℝ) = (2 : ℝ) ^ (data.mAP - data.Qstar.natDegree) := by
    rw [← hQQ_sub]; exact_mod_cast card_subgroupAP_FN data.hbal hQQm (dvd_mul_right _ _) hQQd
  have hYQ_pos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hGcard : (Fintype.card (GAP data.α data.β data.Qfn) : ℝ) = (2 : ℝ) ^ data.mAP := by
    exact_mod_cast card_GAP data.hbal data.hQfn data.hQfn_le
  have hprod_one := listProd_weight_mul_card_loc Ys
  have hLP_pos : (0 : ℝ) < ((listProd Ys).card : ℝ) := by
    rw [card_listProd]; exact List.prod_pos (fun r hr => by
      obtain ⟨Y, _, rfl⟩ := List.mem_map.mp hr
      exact_mod_cast (Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y.zero_mem⟩⟩ : 0 < subgroupCard Y))
  have hLP_ne : (listProd Ys).Nonempty := Finset.card_pos.mp (by exact_mod_cast hLP_pos)
  have hprod_eq_inv : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod = 1 / ((listProd Ys).card : ℝ) := by
    rw [eq_div_iff hLP_pos.ne']; exact hprod_one
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod := by rw [hprod_eq_inv]; positivity
  have hsq_le : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ g : GAP data.α data.β data.Qfn,
            (deltaList (ds.map (fun y => gboxVal y.1)) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) /
          (2 : ℝ) ^ data.mAP|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ g : GAP data.α data.β data.Qfn,
                (deltaList (ds.map (fun y => gboxVal y.1) ++ [gboxVal δk.1])
                  (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) /
              (2 : ℝ) ^ data.mAP| := by
    have hjen := avg_pow_two_pow_le (listProd Ys) hLP_ne (fun ds =>
      |(∑ g : GAP data.α data.β data.Qfn,
          (deltaList (ds.map (fun y => gboxVal y.1)) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)) /
        (2 : ℝ) ^ data.mAP|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds _ => ?_)) (by positivity)
    let fds : GAP data.α data.β data.Qfn → ℝ := fun g =>
      (deltaList (ds.map (fun y => gboxVal y.1)) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g.1) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    refine hcs1.trans_eq ?_; congr 1; refine Finset.sum_congr rfl (fun δk _ => ?_); congr 2
    refine Finset.sum_congr rfl (fun g _ => ?_)
    dsimp only [deltaOneR, fds]; rw [deltaList_append, deltaList_cons, deltaList_nil]
    unfold deltaOne; rw [show (g + δk).1 = g.1 + δk.1 from rfl, gboxVal_add, add_assoc]; push_cast; rfl
  let isDivDeg : GAP data.α data.β data.Qfn → Prop := fun δk => δk ≠ 0 ∧ ∃ P ∈ irredSupp data.Qstar, P ∣ (gboxVal δk.1).2
  let isStab : List (GAP data.α data.β data.Qfn) → Prop := fun ds =>
    ∃ P ∈ irredSupp data.Qstar, ∃ (hIrr : Irreducible P),
      let _ : Fact (Irreducible P) := ⟨hIrr⟩
      let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
      let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)
      iterSymmDiff ((ds.map (fun g => gboxVal g.1)).map (poleCoord P)) (poleSet P (data.compU P)) = ∅
  set walshT := ((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar * (2 : ℝ) ^ (-(data.mAP - data.Qstar.natDegree : ℤ))
  have hdiag : (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤
      (2 : ℝ) ^ (-(data.mAP - data.Qstar.natDegree : ℤ)) := by
    have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]
    have hsub : (-(data.mAP - data.Qstar.natDegree : ℤ)) = -((data.mAP - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold APFibreSplitData.mAP at *; omega
    rw [hsub, _root_.zpow_neg, zpow_natCast, one_div]
  have hdiv_b := twisted_div_prob_bound data
  have hstab_b := twisted_stab_prob_bound data
  have havg_const : ∀ c : ℝ, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul]; change (1 / (subgroupCard YQ : ℝ)) * ((subgroupCard YQ : ℝ) * c) = c
    field_simp [hYQ_pos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) * ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) + (if isStab ds then (1 : ℝ) else 0) + walshT) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk => twisted_final_pt data hds hδk)) (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ ds ∈ listProd Ys, if isStab ds then (1 : ℝ) else 0) + walshT := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]; simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ _ := by linarith

/-- **Quadratic-Twisted AP Multi-Fibre VdC Core**: whenever `1 ≤ data.t` and `ψ` is annihilated
by all 3-step finite differences, `(|apSubBoxSumTwisted data fR_gap ψ| / 2^mAP)^(2^kSteps) ≤ data.apVdCRHS`. -/
theorem prop_ap_multifibre_vdc_quad_twist (data : APFibreSplitData) (ht1 : 1 ≤ data.t)
    (fR_gap ψ : GAP data.α data.β data.Qfn → ℤ)
    (hfR_abs : ∀ g, |fR_gap g| ≤ 1)
    (hfR_inv : ∀ g y, y ∈ subgroupAP_R data.α data.β data.Qfn data.R → fR_gap (g + y) = fR_gap g)
    (hψ_d3 : ∀ d₁ d₂ d₃ g, deltaList [d₁, d₂, d₃] ψ g = 1) :
    (|apSubBoxSumTwisted data fR_gap ψ| / (2 : ℝ) ^ data.mAP) ^ (2 ^ data.kSteps) ≤ data.apVdCRHS := by
  have h1 := twisted_vaporization_step data ht1 fR_gap ψ hfR_abs hfR_inv hψ_d3
  have h2 := twisted_final_Qstar_and_strata data
  exact h1.trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le h2))

/-! ## §4. Dilated AP Coset VdC Bridge (`dilated_ap_coset_avg_le_vdc`) -/

private theorem dilated_ap_coset_zero_of_pole {L m_box j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hd : ∀ i, (d i).Monic) {F₁ : (ZMod 2)[X]}
    (hF1_dvd : ∀ i, d i ∣ F₁ + Char2Chowla.Part5.split1 (h i))
    (hMi_pos : ∀ i, ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      1 ≤ ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (hx0_dvd : ∀ i, d i ∣ frobNormMap x₀ + Char2Chowla.Part5.split0 (h i))
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁ m_box j₀)
    {i₀ : Fin L} {P : (ZMod 2)[X]}
    (hP : P ∈ irredSupp (sqfreePart ((F₁ + Char2Chowla.Part5.split1 (h i₀)) /ₘ d i₀)))
    (hPBsh : P ∣ Sp.Bshared)
    (hPA0 : P ∣ (frobNormMap x₀ + Char2Chowla.Part5.split0 (h i₀)) /ₘ d i₀)
    (g : GAP ((m_box + 1) / 2) (m_box / 2) (tupleLcm d)) :
    (∏ i : Fin L, Char2Chowla.Part5.muZMod2
      (((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
        Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2)) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  set M₀ := (F₁ + Char2Chowla.Part5.split1 (h i₀)) /ₘ d i₀
  have hPpr := prime_of_mem_irredSupp hP
  have hMi_fac : d i₀ * M₀ = F₁ + Char2Chowla.Part5.split1 (h i₀) := by
    have hdiv := Polynomial.modByMonic_add_div (F₁ + Char2Chowla.Part5.split1 (h i₀)) (d i₀)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i₀)).mpr (hF1_dvd i₀), zero_add] at hdiv
  have hPM0 : P ∣ M₀ := (dvd_iff_mult_pos hPpr (hMi_pos i₀).1.ne_zero).mpr
    (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP).1)
  have hPnd : ¬ (P ∣ d i₀) := fun hPd => by
    have hdp : 1 ≤ mult (d i₀) P := (dvd_iff_mult_pos hPpr (hd i₀).ne_zero).mp hPd
    have hmp : 1 ≤ mult M₀ P := (dvd_iff_mult_pos hPpr (hMi_pos i₀).1.ne_zero).mp hPM0
    have hmv : mult (F₁ + Char2Chowla.Part5.split1 (h i₀)) P = mult (d i₀) P + mult M₀ P := by
      rw [← hMi_fac, mult_mul (hd i₀).ne_zero (hMi_pos i₀).1.ne_zero]
    have hPsqf : P ∣ sqfullPart (F₁ + Char2Chowla.Part5.split1 (h i₀)) := by
      rw [sqfullPart_eq_prod_filter]
      exact dvd_trans (dvd_pow_self P (by omega : mult (F₁ + Char2Chowla.Part5.split1 (h i₀)) P ≠ 0))
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
          ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult (F₁ + Char2Chowla.Part5.split1 (h i₀)) P; omega)), by omega⟩))
    have hPR : P ∣ Sp.R := dvd_trans hPsqf (Sp.hsqfR _ (Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩))
    exact hPpr.not_isUnit (Sp.hBsh_R.isUnit_of_dvd' hPBsh hPR)
  obtain ⟨c₀, hc₀⟩ := dvd_tupleLcm hd i₀
  have hPc : P ∣ c₀ := (hPpr.dvd_or_dvd (hc₀ ▸ dvd_trans hPBsh Sp.hBsh_dvd)).resolve_left hPnd
  have hPg : P ∣ frobNormMap (gboxVal g.1) /ₘ d i₀ := by
    obtain ⟨w, hw⟩ := g.2
    rw [show frobNormMap (gboxVal g.1) = d i₀ * (c₀ * w) by rw [hw, hc₀]; ring,
      Polynomial.mul_divByMonic_cancel_left _ (hd i₀)]
    exact dvd_mul_of_dvd_left hPc w
  have hquot : (frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀)) /ₘ d i₀ =
      (frobNormMap x₀ + Char2Chowla.Part5.split0 (h i₀)) /ₘ d i₀ + frobNormMap (gboxVal g.1) /ₘ d i₀ := by
    rw [frobNormMap_add]
    have h1 := Polynomial.modByMonic_add_div (frobNormMap x₀ + Char2Chowla.Part5.split0 (h i₀)) (d i₀)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i₀)).mpr (hx0_dvd i₀), zero_add] at h1
    have h2 := Polynomial.modByMonic_add_div (frobNormMap (gboxVal g.1)) (d i₀)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i₀)).mpr (dvd_trans ⟨c₀, hc₀⟩ g.2), zero_add] at h2
    have hsum : frobNormMap x₀ + frobNormMap (gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀) =
        d i₀ * ((frobNormMap x₀ + Char2Chowla.Part5.split0 (h i₀)) /ₘ d i₀ + frobNormMap (gboxVal g.1) /ₘ d i₀) := by
      rw [mul_add, h1, h2]; ring
    rw [hsum, Polynomial.mul_divByMonic_cancel_left _ (hd i₀)]
  have hPAg : P ∣ (frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀)) /ₘ d i₀ :=
    hquot ▸ dvd_add hPA0 hPg
  have hP2 : P ^ 2 ∣ ((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀)) /ₘ d i₀) ^ 2 +
      Polynomial.X * M₀ ^ 2 :=
    dvd_add (pow_dvd_pow_of_dvd hPAg 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPM0 2) _)
  have hnsq : ¬ Squarefree (((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀)) /ₘ d i₀) ^ 2 +
      Polynomial.X * M₀ ^ 2) := fun hsq => hPpr.not_isUnit (hsq P (by simpa [sq] using hP2))
  exact Char2Chowla.Part5.mu_of_not_squarefree _ hnsq

private theorem qfnRem_deg_le_loc {Qfn : (ZMod 2)[X]} (hQfn : Qfn.Monic) (R : (ZMod 2)[X]) :
    (qfnRem Qfn R).natDegree ≤ Qfn.natDegree :=
  Polynomial.natDegree_le_of_dvd (qfnRem_dvd_self hQfn R) hQfn.ne_zero

private theorem list_prod_monic_b2 {Bs : List (ZMod 2)[X]} (h : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih => exact (h B List.mem_cons_self).mul (ih (fun Q hQ => h Q (List.mem_cons_of_mem B hQ)))

private theorem dilated_ap_rhs_le_split {L m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {D F₁ : (ZMod 2)[X]}
    (Sp : APAdmissibleSplit h D F₁ m_box j₀) (data : APFibreSplitData)
    (hL_eq : data.L = L) (ht_eq : data.t = Sp.Bs.length + 1) (hj0_eq : data.j₀ = j₀)
    (hQstar_eq : data.Qstar = Sp.Qstar) (hmAP_eq : data.mAP = m_box - D.natDegree)
    (hmR0_ge : m_box - D.natDegree - 2 * Sp.R.natDegree ≤ data.mR0)
    (hmax_eq : data.maxBinInv = (Finset.univ : Finset (Fin (Sp.Bs.length + 1))).fold max (0 : ℝ)
      (fun r => (2 : ℝ) ^ (-(m_box - (Sp.allBmod r).natDegree : ℤ))))
    (hEind_le : data.E_ind ≤ (2 : ℝ) ^ (data.kSteps - 3) * (L : ℝ) *
      ∑ r : Fin (Sp.Bs.length + 1), ∑ P ∈ irredSupp (Sp.allB r),
        ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(m_box - D.natDegree : ℤ)))) :
    data.apVdCRHS ≤ (apSplitVdCRhs Sp) ^ (2 ^ data.kSteps) := by
  have hdata_rhs_le : data.apVdCRHS ≤
      (2 : ℝ) ^ (data.kSteps - 3) * (L : ℝ) *
        (∑ r : Fin (Sp.Bs.length + 1), ∑ P ∈ irredSupp (Sp.allB r),
          ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(m_box - D.natDegree : ℤ)))) +
      Real.sqrt ((2 : ℝ) ^ (-(m_box - D.natDegree - Sp.Qstar.natDegree : ℤ)) +
        ((irredSupp Sp.Qstar).card : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSupp Sp.Qstar).card : ℝ) * (2 : ℝ) ^ data.kSteps * (L : ℝ) *
          ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - D.natDegree - 2 * Sp.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin (Sp.Bs.length + 1))).fold max (0 : ℝ)
              (fun r => (2 : ℝ) ^ (-(m_box - (Sp.allBmod r).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (data.kSteps + 1) * (L : ℝ)) ^ (irredSupp Sp.Qstar).card *
          (2 : ℝ) ^ (-(m_box - D.natDegree - Sp.Qstar.natDegree : ℤ))) := by
    unfold APFibreSplitData.apVdCRHS
    refine add_le_add hEind_le (Real.sqrt_le_sqrt ?_)
    have hmR_le : (2 : ℝ) ^ (-(data.mR0 : ℤ)) ≤ (2 : ℝ) ^ (-(m_box - D.natDegree - 2 * Sp.R.natDegree : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by have := Sp.hRdeg; omega)
    have hω_eq : data.omegaStar = (irredSupp Sp.Qstar).card := by unfold APFibreSplitData.omegaStar; rw [hQstar_eq]
    have hsub_cast : ((m_box - D.natDegree : ℕ) : ℤ) = (m_box : ℤ) - (D.natDegree : ℤ) :=
      Int.ofNat_sub Sp.hQfn_le
    rw [hmAP_eq, hsub_cast, hmax_eq, hL_eq, hj0_eq, hQstar_eq, hω_eq]
    have hcoeff_nn : (0 : ℝ) ≤ ((irredSupp Sp.Qstar).card : ℝ) * (2 : ℝ) ^ data.kSteps * (L : ℝ) := by positivity
    nlinarith only [hmR_le, hcoeff_nn]
  refine hdata_rhs_le.trans_eq ?_
  unfold apSplitVdCRhs; dsimp only
  have hk_eq : data.kSteps = 3 * (Sp.Bs.length + 1) + 1 := by unfold APFibreSplitData.kSteps; rw [ht_eq]
  have hsub_cast : ((m_box - D.natDegree : ℕ) : ℤ) = (m_box : ℤ) - (D.natDegree : ℤ) :=
    Int.ofNat_sub Sp.hQfn_le
  rw [hk_eq, hsub_cast]
  set X : ℝ :=
    (2 : ℝ) ^ (3 * (Sp.Bs.length + 1) + 1 - 3) * (L : ℝ) *
      (∑ r : Fin (Sp.Bs.length + 1), ∑ P ∈ irredSupp (Sp.allB r),
        ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(m_box - D.natDegree : ℤ)))) +
    Real.sqrt ((2 : ℝ) ^ (-(m_box - D.natDegree - Sp.Qstar.natDegree : ℤ)) +
      ((irredSupp Sp.Qstar).card : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
      ((irredSupp Sp.Qstar).card : ℝ) * (2 : ℝ) ^ (3 * (Sp.Bs.length + 1) + 1) * (L : ℝ) *
        ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - D.natDegree - 2 * Sp.R.natDegree : ℤ)) +
          (Finset.univ : Finset (Fin (Sp.Bs.length + 1))).fold max (0 : ℝ)
            (fun r => (2 : ℝ) ^ (-(m_box - (Sp.allBmod r).natDegree : ℤ)))) +
      ((2 : ℝ) ^ (3 * (Sp.Bs.length + 1) + 1 + 1) * (L : ℝ)) ^ (irredSupp Sp.Qstar).card *
        (2 : ℝ) ^ (-(m_box - D.natDegree - Sp.Qstar.natDegree : ℤ)))
  have hX_nn : 0 ≤ X := add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))) (Real.sqrt_nonneg _)
  have hne : ((2 ^ (3 * (Sp.Bs.length + 1) + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hX_nn, one_div_mul_cancel hne, Real.rpow_one]

/-- **Dilated AP Coset Sub-Box VdC Bridge**: matches `Part25c2D2.apSplitVdCRhs Sp` verbatim! -/
theorem dilated_ap_coset_avg_le_vdc {L m_box j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (d i).Monic)
    {F₁ : (ZMod 2)[X]} (hF1_dvd : ∀ i, d i ∣ F₁ + Char2Chowla.Part5.split1 (h i))
    (hMi_pos : ∀ i, ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      1 ≤ ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (hx0_dvd : ∀ i, d i ∣ frobNormMap x₀ + Char2Chowla.Part5.split0 (h i))
    (εof : Fin L → ℤ) (hε_abs : ∀ i, |εof i| = 1)
    (hsingle : ∀ (g : GAP ((m_box + 1) / 2) (m_box / 2) (tupleLcm d)) (i : Fin L),
      let M_i := (F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i
      let A_i := (frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i
      Char2Chowla.Part5.muZMod2 (A_i ^ 2 + Polynomial.X * M_i ^ 2) =
        εof i * chiSingleHcan M_i 0 (splitPair A_i) *
          ∏ P ∈ irredSupp (sqfreePart M_i), chiDilSingleP M_i (d i) (Char2Chowla.Part5.split0 (h i)) P (x₀ + gboxVal g.1))
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁ m_box j₀) :
    |(∑ g : GAP ((m_box + 1) / 2) (m_box / 2) (tupleLcm d),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
          (((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
            Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2) : ℤ) : ℝ))| /
      (2 : ℝ) ^ (m_box - (tupleLcm d).natDegree) ≤ apSplitVdCRhs Sp := by
  let D := tupleLcm d; let α := (m_box + 1) / 2; let β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  by_cases hpole : ∃ i : Fin L, ∃ P ∈ irredSupp (sqfreePart ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i)),
      P ∣ Sp.Bshared ∧ P ∣ (frobNormMap x₀ + Char2Chowla.Part5.split0 (h i)) /ₘ d i
  · obtain ⟨i₀, P, hP, hPBsh, hPA0⟩ := hpole
    simp [dilated_ap_coset_zero_of_pole hd hF1_dvd hMi_pos x₀ hx0_dvd Sp hP hPBsh hPA0, apSplitVdCRhs_nonneg Sp]
  · push Not at hpole
    obtain ⟨ε, fR_gap, ψ, hε1, hfR1, hfR_inv, _hψ1, hψ_d3, hloc, hfac⟩ :=
      dilated_multi_fibre_crt_split hinj hd hF1_dvd hMi_pos x₀ hx0_dvd Sp εof hε_abs hsingle hpole
    let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + dilatedVOf h F₁ P
    let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (dilatedVOf h F₁ P)
    let Bcop : Fin (Sp.Bs.length + 1) → (ZMod 2)[X] := fun r =>
      if hr : r.1 = 0 then 1 else Sp.Bs[r.1 - 1]'(by omega)
    have hBsm : Sp.Bs.prod.Monic := list_prod_monic_b2 Sp.hBs_mon
    have h1_supp : irredSupp (1 : (ZMod 2)[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false]; intro hP
      exact (prime_of_mem_irredSupp hP).not_dvd_one
        ((dvd_iff_mult_pos (prime_of_mem_irredSupp hP) one_ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
    let data : APFibreSplitData := {
      α := α, β := β, hbal := hbal, x₀ := x₀, Qfn := D, hQfn := Sp.hQfn, hQfn_le := by rw [hαβ]; exact Sp.hQfn_le,
      L := L, t := Sp.Bs.length + 1, j₀ := j₀, R := Sp.R, B := Bcop, Bmod := Sp.allBmod, Qstar := Sp.Qstar,
      fR := fun _ => 1, compM := Mof, compU := Uof,
      hRm := Sp.hRm, hRdegA := by have := Sp.hRdeg; omega, hRdegB := by have := Sp.hRdeg; omega,
      hRrem_le := by dsimp only [D]; have hq := qfnRem_deg_le_loc Sp.hQfn Sp.R; have := Sp.hRdeg; omega,
      hfR_abs := fun _ => by simp, hfR_inv := fun _ _ _ => rfl,
      hBm := fun r => by dsimp only [Bcop]; split_ifs; exact Polynomial.monic_one; exact Sp.hBs_mon _ (List.getElem_mem _),
      hBmod_m := fun r => by unfold APAdmissibleSplit.allBmod; split_ifs; exact Sp.hQfn; exact Sp.hQfn.mul (Sp.hBs_mon _ (List.getElem_mem _)),
      hQfn_Bmod := fun r => by unfold APAdmissibleSplit.allBmod; split_ifs; exact dvd_rfl; exact dvd_mul_right _ _,
      hB_Bmod := fun r => by
        dsimp only [Bcop]; unfold APAdmissibleSplit.allBmod; split_ifs; exact one_dvd _; exact dvd_mul_left _ _,
      hBmod_deg := fun r => by
        unfold APAdmissibleSplit.allBmod; rw [hαβ]; split_ifs
        · exact Sp.hBsh_deg
        · rw [Polynomial.natDegree_mul Sp.hQfn.ne_zero (Sp.hBs_mon _ (List.getElem_mem _)).ne_zero]
          exact Sp.hBs_deg _ (List.getElem_mem _),
      hcopBmodQ := fun r => by
        unfold APAdmissibleSplit.allBmod; split_ifs; exact Sp.hQQfn; exact Sp.hQQfn.mul_left (Sp.hBsQ _ (List.getElem_mem _)),
      hQmon := Sp.hQmon, hQsqf := Sp.hQsqf, hcopQfnQ := Sp.hQQfn, hcopRQ := Sp.hQR.symm,
      hQdeg_ap := by rw [hαβ]; exact Sp.hQdeg_ge, hQdeg_lt := by rw [hαβ]; exact Sp.hQdeg_lt, hQdeg1 := Sp.hQdeg1,
      hQ_good := fun P hP => by
        have hPr := prime_of_mem_irredSupp hP
        have hPmem : P ∈ irredSupp (Sp.Bs.prod * Sp.Qstar) := Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (hBsm.mul Sp.hQmon).ne_zero).mp
            (dvd_mul_of_dvd_right ((dvd_iff_mult_pos hPr Sp.hQmon.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)) _)))
        obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
        exact ⟨h1, h2, Sp.hQ_large P hP, Finset.card_pos.mp h3, h4, h5⟩,
      hB_U := fun r P hP => by
        dsimp only [Bcop] at hP; split_ifs at hP with hr
        · rw [h1_supp] at hP; exact absurd hP (Finset.notMem_empty P)
        · have hPr := prime_of_mem_irredSupp hP
          have hPBs : P ∣ Sp.Bs.prod := dvd_trans ((dvd_iff_mult_pos hPr (Sp.hBs_mon _ (List.getElem_mem _)).ne_zero).mpr
            (mult_pos_of_mem_irredSupp hP)) (List.dvd_prod (List.getElem_mem _))
          have hPmem : P ∈ irredSupp (Sp.Bs.prod * Sp.Qstar) := Multiset.mem_toFinset.mpr
            (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (hBsm.mul Sp.hQmon).ne_zero).mp (dvd_mul_of_dvd_left hPBs _)))
          exact (hloc P hPmem).2.2.2.1,
      hB_pole_free := fun r P hP => by
        dsimp only [Bcop] at hP; split_ifs at hP with hr
        · rw [h1_supp] at hP; exact absurd hP (Finset.notMem_empty P)
        · left; have hPr := prime_of_mem_irredSupp hP
          have hPBr : P ∣ Sp.Bs[r.1 - 1] := (dvd_iff_mult_pos hPr (Sp.hBs_mon _ (List.getElem_mem _)).ne_zero).mpr
            (mult_pos_of_mem_irredSupp hP)
          exact isCoprime_dvd_right_loc (Sp.hBsQfn _ (List.getElem_mem _)).symm hPBr
    }
    have hprod_B : ∀ g : GAP α β D,
        (∏ r : Fin (Sp.Bs.length + 1), chiProd Mof Uof (Bcop r) (x₀ + gboxVal g.1)) =
        (Sp.Bs.map (fun B => chiProd Mof Uof B (x₀ + gboxVal g.1))).prod := fun g => by
      rw [Fin.prod_univ_succ]
      have h0 : chiProd Mof Uof (Bcop 0) (x₀ + gboxVal g.1) = 1 := by
        dsimp only [Bcop]; simp only [Fin.val_zero, ↓reduceDIte, chiProd, h1_supp, Finset.prod_empty]
      rw [h0, one_mul, ← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp); intro i hi _; simp [Bcop]
    have hsum_eq : |(∑ g : GAP α β D, ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
          (((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
            Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2) : ℤ) : ℝ))| =
        |apSubBoxSumTwisted data fR_gap ψ| := by
      have hpull : (∑ g : GAP α β D, ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
            (((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
              Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2) : ℤ) : ℝ)) =
          (ε : ℝ) * apSubBoxSumTwisted data fR_gap ψ := by
        unfold apSubBoxSumTwisted; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [hfac g, ← hprod_B g]; push_cast; ring
      rw [hpull, abs_mul, show |(ε : ℝ)| = 1 by exact_mod_cast hε1, one_mul]
    have hmAP_eq : data.mAP = m_box - D.natDegree := by unfold APFibreSplitData.mAP; dsimp only [data]; rw [hαβ]
    have hEind_le : data.E_ind ≤ (2 : ℝ) ^ (data.kSteps - 3) * (L : ℝ) *
        ∑ r : Fin (Sp.Bs.length + 1), ∑ P ∈ irredSupp (Sp.allB r),
          ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(m_box - D.natDegree : ℤ))) := by
      unfold APFibreSplitData.E_ind; rw [hmAP_eq, Int.ofNat_sub Sp.hQfn_le]; dsimp only [data]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun r _ => ?_)) (by positivity)
      rcases r with ⟨_ | idx, hidx⟩
      · dsimp only [Bcop]; simp only [↓reduceDIte, h1_supp, Finset.sum_empty]
        exact Finset.sum_nonneg (fun _ _ => by positivity)
      · rw [show Bcop ⟨idx + 1, hidx⟩ = Sp.allB ⟨idx + 1, hidx⟩ by dsimp only [Bcop, APAdmissibleSplit.allB]; simp]
    have hpow_le : (|apSubBoxSumTwisted data fR_gap ψ| / (2 : ℝ) ^ (m_box - D.natDegree)) ^ (2 ^ data.kSteps) ≤
        (apSplitVdCRhs Sp) ^ (2 ^ data.kSteps) := by
      rw [← hmAP_eq]
      exact (prop_ap_multifibre_vdc_quad_twist data (by simp [data]) fR_gap ψ hfR1 hfR_inv hψ_d3).trans
        (dilated_ap_rhs_le_split Sp data rfl rfl rfl rfl hmAP_eq
          (by unfold APFibreSplitData.mR0; dsimp only [data, D]; have := qfnRem_deg_le_loc Sp.hQfn Sp.R; have := Sp.hRdeg; omega)
          (by unfold APFibreSplitData.maxBinInv; dsimp only [data]
              have hαβZ : (α : ℤ) + (β : ℤ) = (m_box : ℤ) := by exact_mod_cast hαβ
              simp_rw [hαβZ]) hEind_le)
    rw [hsum_eq]
    exact le_of_pow_le_pow_left₀ (by positivity : 2 ^ data.kSteps ≠ 0) (apSplitVdCRhs_nonneg Sp) hpow_le

end Char2Chowla.Part28b2
