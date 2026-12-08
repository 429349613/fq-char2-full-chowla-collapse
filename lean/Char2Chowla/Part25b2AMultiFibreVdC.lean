/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25b1BooleanANFAndDiff
import Char2Chowla.Part24b1MultiFibreVdC
import Char2Chowla.Part24b2CompleteChar2Chowla

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25b2A: General Twisted Multi-Fibre VdC Engine (with `e` Extra `⊤` Steps)

Helper module for `Part25b2ZeroExtraStepQuadSarnak` and `Part25b3GeneralANFSarnak`:
1. `boolPhase` / `boolPhaseZ` and exact annihilation of `ANFDegreeLe D` under `D`-fold `deltaList`.
2. `subBoxTwistedSum`, `extraStepVdCRHS`, and modular stabilizer / final-CS / strata bounds.
3. `prop_multifibre_vdc_twisted_extra`: Master twisted Multi-Fibre VdC inequality with `e` extra `⊤` steps.

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25b2A

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1A
open Char2Chowla.Part24b1
open Char2Chowla.Part25b1
open scoped Classical

/-! ## §1. Boolean Sign Phases & `deltaList` Annihilation -/

/-- Real-valued Boolean sign phase `(-1)^{Φ(x)} ∈ {±1}`. -/
def boolPhase {V : Type*} (Φ : V → ZMod 2) (x : V) : ℝ :=
  if Φ x = 0 then 1 else -1

/-- Integer-valued Boolean sign phase `(-1)^{Φ(x)} ∈ {±1}`. -/
def boolPhaseZ {V : Type*} (Φ : V → ZMod 2) (x : V) : ℤ :=
  if Φ x = 0 then 1 else -1

theorem boolPhaseZ_cast {V : Type*} (Φ : V → ZMod 2) (x : V) :
    (boolPhaseZ Φ x : ℝ) = boolPhase Φ x := by
  unfold boolPhaseZ boolPhase; split_ifs <;> norm_num

theorem abs_boolPhaseZ {V : Type*} (Φ : V → ZMod 2) (x : V) : |boolPhaseZ Φ x| = 1 := by
  unfold boolPhaseZ; split_ifs <;> norm_num

theorem abs_boolPhase {V : Type*} (Φ : V → ZMod 2) (x : V) : |boolPhase Φ x| = 1 := by
  unfold boolPhase; split_ifs <;> norm_num

private theorem boolPhaseZ_mul_val (a b : ZMod 2) :
    (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then 1 else -1) = if a + b = 0 then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> decide

private theorem boolPhaseZ_sub_val (a b : ZMod 2) :
    (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then 1 else -1) = if b - a = 0 then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> decide

theorem boolPhaseZ_mul {V : Type*} (Φ Ψ : V → ZMod 2) (x : V) :
    boolPhaseZ Φ x * boolPhaseZ Ψ x = boolPhaseZ (fun y => Φ y + Ψ y) x :=
  boolPhaseZ_mul_val (Φ x) (Ψ x)

theorem deltaOne_boolPhaseZ {V : Type*} [AddCommGroup V] (δ : V) (Φ : V → ZMod 2) (x : V) :
    deltaOne δ (boolPhaseZ Φ) x = boolPhaseZ (fun y => Φ (y + δ) - Φ y) x :=
  boolPhaseZ_sub_val (Φ x) (Φ (x + δ))

/-- After `D` steps of `deltaList`, any `boolPhaseZ Φ` with `ANFDegreeLe D Φ` becomes constant `±1`. -/
theorem deltaList_boolPhaseZ_const {V : Type*} [AddCommGroup V] {D : ℕ}
    {ds : List V} (hlen : D ≤ ds.length) {Φ : V → ZMod 2} (hΦ : ANFDegreeLe D Φ) :
    ∃ c : ℤ, |c| = 1 ∧ ∀ x : V, deltaList ds (boolPhaseZ Φ) x = c := by
  induction ds generalizing D Φ with
  | nil =>
    have hD0 : D = 0 := by simp at hlen; omega
    subst hD0
    refine ⟨boolPhaseZ Φ 0, abs_boolPhaseZ Φ 0, fun x => ?_⟩
    simp only [deltaList_nil, boolPhaseZ, anf_deg_zero_eq_const hΦ x]
  | cons δ rest ih =>
    cases D with
    | zero =>
      have hconst := anf_deg_zero_eq_const hΦ
      have h1 : deltaOne δ (boolPhaseZ Φ) = boolPhaseZ (fun _ => 0) := by
        ext x; simp only [deltaOne_boolPhaseZ, boolPhaseZ, hconst (x + δ), hconst x, sub_self]
      rw [deltaList_cons, h1]
      exact ih (Nat.zero_le _) (anf_const 0)
    | succ d =>
      have h1 : deltaOne δ (boolPhaseZ Φ) = boolPhaseZ (fun y => Φ (y + δ) - Φ y) := by
        ext x; exact deltaOne_boolPhaseZ δ Φ x
      rw [deltaList_cons, h1]
      exact ih (by simp at hlen; omega) (anf_diff_step_decreases_deg hΦ δ)

/-! ## §2. Twisted Sub-Box Sum, Extra-Step RHS & Bin Vaporization -/

/-- Phase-twisted sub-box sum `∑_{x ∈ subBox} fR(x) (∏ B) Q* · ψ(x)`. -/
noncomputable def subBoxTwistedSum (data : FibreSplitData) (ψ : ((ZMod 2)[X] × (ZMod 2)[X]) → ℝ) : ℝ :=
  ∑ x ∈ subBox data.α data.β data.x₀,
    ((data.fR x * (∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) x) *
      chiProd data.compM data.compU data.Qstar x : ℤ) : ℝ) * ψ x

/-- Extra-step RHS with `e` unconstrained `⊤` steps (`k_eff = 3 * t + 1 + e`). -/
noncomputable def extraStepVdCRHS (data : FibreSplitData) (e : ℕ) : ℝ :=
  let k_eff := data.kSteps + e
  let E_ind_e := (2 : ℝ) ^ (k_eff - 3) * (data.L : ℝ) *
    ∑ r : Fin data.t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (data.B r), (2 : ℝ) ^ (-(P.natDegree : ℤ))
  let stab_e := (data.omegaStar : ℝ) * (2 : ℝ) ^ k_eff * (data.L : ℝ) *
    ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)
  let walsh_e := ((2 : ℝ) ^ (k_eff + 1) * (data.L : ℝ)) ^ data.omegaStar *
    (2 : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))
  E_ind_e + Real.sqrt (data.diagTerm + data.divTerm + stab_e + walsh_e)

theorem listProd_weight_mul_card_aux {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
  rw [card_listProd]
  induction Ys with
  | nil => simp
  | cons Z Zs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by exact_mod_cast subgroupCard_pos Z
    calc (1 / (subgroupCard Z : ℝ) * (Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod) *
          ((subgroupCard Z : ℝ) * (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod)
        = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
          ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
            (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
      _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]

private theorem abs_chiProd_le_one (data : FibreSplitData) (Q : (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    |chiProd data.compM data.compU Q x| ≤ 1 := by
  unfold chiProd
  have haux : ∀ s : Finset (ZMod 2)[X], |∏ P ∈ s, chiMultiP (data.compM P) (data.compU P) P x| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 := abs_chiMultiP_le_one (data.compM a) (data.compU a) a x
      nlinarith [abs_nonneg (chiMultiP (data.compM a) (data.compU a) a x),
        abs_nonneg (∏ P ∈ s, chiMultiP (data.compM P) (data.compU P) P x)]
  exact haux _

private theorem twisted_subBox_delta_sum (data : FibreSplitData)
    (ds : List (GBox data.α data.β))
    (chiB chiQΦ : (ZMod 2)[X] × (ZMod 2)[X] → ℤ) :
    (∑ g : GBox data.α data.β,
      deltaListR ds (fun g' => ((chiB (data.x₀ + gboxVal g') * chiQΦ (data.x₀ + gboxVal g') : ℤ) : ℝ)) g) =
      ∑ x ∈ subBox data.α data.β data.x₀,
        ((deltaList (ds.map gboxVal) chiB x : ℝ) * (deltaList (ds.map gboxVal) chiQΦ x : ℝ)) := by
  unfold subBox; rw [Finset.sum_image]
  · refine Finset.sum_congr rfl (fun g _ => ?_)
    have hdl : ∀ (l : List (GBox data.α data.β)) (f : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ) (y : GBox data.α data.β),
        deltaListR l (fun g' => (f (data.x₀ + gboxVal g') : ℝ)) y =
          (deltaList (l.map gboxVal) f (data.x₀ + gboxVal y) : ℝ) := by
      intro l; induction l with
      | nil => intro f y; simp [deltaListR, deltaList_nil]
      | cons δ rest ih =>
        intro f y; simp only [deltaListR, List.map_cons, deltaList_cons]
        have hstep : deltaOneR δ (fun g' => (f (data.x₀ + gboxVal g') : ℝ)) =
            fun g' => (deltaOne (gboxVal δ) f (data.x₀ + gboxVal g') : ℝ) := by
          ext g'; simp [deltaOneR, deltaOne, gboxVal_add, add_assoc]
        rw [hstep, ih]
    rw [hdl ds (fun y => chiB y * chiQΦ y) g, deltaList_mul]; push_cast; rfl
  · intro p _ q _ hpq
    exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
      (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))

private theorem twisted_bin_vaporization_pt (data : FibreSplitData) (e : ℕ)
    (Φ : (ZMod 2)[X] × (ZMod 2)[X] → ZMod 2)
    {ds : List (GBox data.α data.β)}
    (hds : ds ∈ listProd (subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β))))) :
    let k_eff := data.kSteps + e
    let E_ind_e := (2 : ℝ) ^ (k_eff - 3) * (data.L : ℝ) *
      ∑ r : Fin data.t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (data.B r), (2 : ℝ) ^ (-(P.natDegree : ℤ))
    |(∑ g : GBox data.α data.β,
        deltaListR ds (fun g' => (((∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) (data.x₀ + gboxVal g')) *
          chiProd data.compM data.compU data.Qstar (data.x₀ + gboxVal g') *
          boolPhaseZ Φ (data.x₀ + gboxVal g') : ℤ) : ℝ)) g) /
      (2 : ℝ) ^ data.mBox| ≤
      E_ind_e +
        |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) x : ℝ)) /
          (2 : ℝ) ^ data.mBox| := by
  intro k_eff E_ind_e
  set Ys := subgroupR data.α data.β data.R ::
    (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
  have hds_len : ds.length = k_eff := by
    rw [mem_listProd_length hds]; simp [Ys, binSubgroupList_length, FibreSplitData.kSteps, k_eff]; omega
  set chiB : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ := fun x =>
    ∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) x
  set chiQΦ : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ := fun x =>
    chiProd data.compM data.compU data.Qstar x * boolPhaseZ Φ x
  have hQΦ_abs : ∀ x, |chiQΦ x| ≤ 1 := fun x => by
    dsimp only [chiQΦ]; rw [abs_mul, abs_boolPhaseZ, mul_one]; exact abs_chiProd_le_one data data.Qstar x
  have hsum_box := twisted_subBox_delta_sum data ds chiB chiQΦ
  have htri : |(∑ x ∈ subBox data.α data.β data.x₀,
        (deltaList (ds.map gboxVal) chiB x : ℝ) * (deltaList (ds.map gboxVal) chiQΦ x : ℝ)) / (2 : ℝ) ^ data.mBox| ≤
      (∑ x ∈ subBox data.α data.β data.x₀, |(deltaList (ds.map gboxVal) chiB x : ℝ) - 1|) / (2 : ℝ) ^ data.mBox +
        |(∑ x ∈ subBox data.α data.β data.x₀, (deltaList (ds.map gboxVal) chiQΦ x : ℝ)) / (2 : ℝ) ^ data.mBox| := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ data.mBox := by positivity
    rw [abs_div, abs_of_pos h2pos, abs_div, abs_of_pos h2pos, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h2pos.le
    have hdiff : (∑ x ∈ subBox data.α data.β data.x₀,
          (deltaList (ds.map gboxVal) chiB x : ℝ) * (deltaList (ds.map gboxVal) chiQΦ x : ℝ)) =
        (∑ x ∈ subBox data.α data.β data.x₀,
          ((deltaList (ds.map gboxVal) chiB x : ℝ) - 1) * (deltaList (ds.map gboxVal) chiQΦ x : ℝ)) +
        (∑ x ∈ subBox data.α data.β data.x₀, (deltaList (ds.map gboxVal) chiQΦ x : ℝ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hdiff]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
    rw [abs_mul]
    have hq1 : |(deltaList (ds.map gboxVal) chiQΦ x : ℝ)| ≤ 1 := by
      exact_mod_cast deltaList_abs_le_one (ds.map gboxVal) hQΦ_abs x
    nlinarith [abs_nonneg ((deltaList (ds.map gboxVal) chiB x : ℝ) - 1)]
  have hl1 : (∑ x ∈ subBox data.α data.β data.x₀, |(deltaList (ds.map gboxVal) chiB x : ℝ) - 1|) /
      (2 : ℝ) ^ data.mBox ≤ E_ind_e := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ data.mBox := by positivity
    rw [div_le_iff₀ h2pos]
    by_cases ht0 : data.t = 0
    · have hchi1 : ∀ x, chiB x = 1 := fun x => Finset.prod_eq_one (fun r _ => absurd r.2 (by omega))
      have hdl1 : ∀ x, deltaList (ds.map gboxVal) chiB x = 1 := fun x => by
        have hconst : ∀ l : List ((ZMod 2)[X] × (ZMod 2)[X]), ∀ y, deltaList l (fun _ => (1 : ℤ)) y = 1 := fun l => by
          induction l with
          | nil => intro _; simp [deltaList_nil]
          | cons d r ih => intro y; rw [deltaList_cons]; exact ih y
        have hfeq : chiB = fun _ => (1 : ℤ) := funext hchi1
        rw [hfeq]; exact hconst _ x
      have h0sum : (∑ x ∈ subBox data.α data.β data.x₀, |(deltaList (ds.map gboxVal) chiB x : ℝ) - 1|) = 0 := by
        simp_rw [hdl1]; simp
      rw [h0sum]
      have hE_nn : 0 ≤ E_ind_e := mul_nonneg (by positivity)
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
      exact mul_nonneg hE_nn h2pos.le
    · have hds_map_len : (ds.map gboxVal).length = k_eff := by rw [List.length_map, hds_len]
      have hmem_at : ∀ (r : Fin data.t) (q : Fin 3),
          (ds.map gboxVal)[1 + 3 * r.1 + q.1]'(by rw [hds_map_len]; dsimp only [k_eff, FibreSplitData.kSteps]; omega) ∈
            frobNormSubspace data.α data.β (data.B r) := fun r q => by
        have hj : 1 + 3 * r.1 + q.1 < Ys.length := by
          simp only [Ys, List.length_cons, List.length_append, binSubgroupList_length, List.length_replicate]; omega
        have hget := mem_listProd_getElem hds (1 + 3 * r.1 + q.1) hj
        have hYeq : Ys[1 + 3 * r.1 + q.1]'hj = subgroupFN data.α data.β (data.B r) := by
          have hidx_eq : 1 + 3 * r.1 + q.1 = (3 * r.1 + q.1) + 1 := by omega
          have hlt_bin : 3 * r.1 + q.1 < (binSubgroupList data).length := by rw [binSubgroupList_length]; omega
          calc Ys[1 + 3 * r.1 + q.1]'hj
              = Ys[(3 * r.1 + q.1) + 1]'(by omega) := by congr 1
            _ = (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))[3 * r.1 + q.1]'(by
                  simp only [List.length_append, binSubgroupList_length, List.length_replicate]; omega) := rfl
            _ = (binSubgroupList data)[3 * r.1 + q.1]'hlt_bin := List.getElem_append_left hlt_bin
            _ = subgroupFN data.α data.β (data.B r) := binSubgroupList_getElem data r q
        rw [hYeq] at hget
        have hBd : (data.B r).natDegree ≤ data.α + data.β := le_trans (Nat.le_add_right _ _) (data.hBdeg r)
        rw [List.getElem_map]
        exact (mem_frobNormSubspace_iff data.hbal (data.hBm r) hBd _).mpr
          ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, hget⟩
      have h3 : ∀ r : Fin data.t, ∃ ds' d₁ d₂ d₃,
          List.Perm (ds.map gboxVal) (ds' ++ [d₁, d₂, d₃]) ∧
          d₁ ∈ frobNormSubspace data.α data.β (data.B r) ∧
          d₂ ∈ frobNormSubspace data.α data.β (data.B r) ∧
          d₃ ∈ frobNormSubspace data.α data.β (data.B r) := fun r => by
        set L := ds.map gboxVal; set i0 := 1 + 3 * r.1
        have hi0 : i0 + 3 ≤ L.length := by rw [hds_map_len]; dsimp only [k_eff, FibreSplitData.kSteps, i0]; omega
        set pre := L.take i0; set suf := L.drop (i0 + 3)
        have hsplit : L = pre ++ [L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega)] ++ suf := by
          have h0 := (List.take_append_drop i0 L).symm
          have h1 := List.drop_eq_getElem_cons (i := i0) (l := L) (by omega)
          have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := L) (by omega)
          have h3' := List.drop_eq_getElem_cons (i := i0 + 2) (l := L) (by omega)
          rw [h3'] at h2; rw [h2] at h1; rw [h1] at h0
          simp only [pre, suf, List.append_assoc] at h0 ⊢; exact h0
        refine ⟨pre ++ suf, L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega), ?_,
          by simpa [L, i0] using hmem_at r ⟨0, by omega⟩,
          by simpa [L, i0] using hmem_at r ⟨1, by omega⟩,
          by simpa [L, i0] using hmem_at r ⟨2, by omega⟩⟩
        conv_lhs => rw [hsplit, List.append_assoc]
        rw [List.append_assoc]
        exact List.Perm.append_left pre List.perm_append_comm
      have hmulti := lem_3step_cubic_annihilation_l1_multi data.hbal data.x₀ data.compM data.compU
        data.B data.hBm (fun r => le_trans (Nat.le_add_right _ _) (data.hBdeg r)) data.hB_U (ds.map gboxVal) h3
      rw [hds_map_len] at hmulti
      have hprod_eq : ∀ x, (deltaList (ds.map gboxVal) chiB x : ℝ) =
          ∏ r : Fin data.t, (deltaList (ds.map gboxVal) (chiProd data.compM data.compU (data.B r)) x : ℝ) := fun x => by
        have hdl_p : ∀ (l : List ((ZMod 2)[X] × (ZMod 2)[X])) (S : Finset (Fin data.t)) (y : (ZMod 2)[X] × (ZMod 2)[X]),
            deltaList l (fun z => ∏ r ∈ S, chiProd data.compM data.compU (data.B r) z) y =
              ∏ r ∈ S, deltaList l (chiProd data.compM data.compU (data.B r)) y := fun l S => by
          induction S using Finset.induction_on with
          | empty => intro y; simp only [Finset.prod_empty]; induction l generalizing y with
            | nil => simp [deltaList_nil]
            | cons d rest ih => rw [deltaList_cons]; exact ih y
          | insert a s ha ih =>
            intro y; simp_rw [Finset.prod_insert ha]; rw [deltaList_mul, ih]
        rw [← Int.cast_prod]; exact_mod_cast hdl_p (ds.map gboxVal) Finset.univ x
      have hcongr : (∑ x ∈ subBox data.α data.β data.x₀, |(deltaList (ds.map gboxVal) chiB x : ℝ) - 1|) =
          ∑ x ∈ subBox data.α data.β data.x₀,
            |(1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxVal) (chiProd data.compM data.compU (data.B r)) x : ℝ)| :=
        Finset.sum_congr rfl (fun x _ => by rw [hprod_eq x, abs_sub_comm])
      rw [hcongr]
      have hmul := mul_le_mul_of_nonneg_left hmulti h2pos.le
      have hcancel : (2 : ℝ) ^ data.mBox * (1 / (2 : ℝ) ^ (data.α + data.β)) = 1 := by
        unfold FibreSplitData.mBox; field_simp
      rw [← mul_assoc, hcancel, one_mul, mul_comm] at hmul
      exact hmul
  have hgoal_rew : (∑ g : GBox data.α data.β,
      deltaListR ds (fun g' => (((∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) (data.x₀ + gboxVal g')) *
        chiProd data.compM data.compU data.Qstar (data.x₀ + gboxVal g') *
        boolPhaseZ Φ (data.x₀ + gboxVal g') : ℤ) : ℝ)) g) =
      ∑ g : GBox data.α data.β, deltaListR ds (fun g' => ((chiB (data.x₀ + gboxVal g') * chiQΦ (data.x₀ + gboxVal g') : ℤ) : ℝ)) g := by
    refine Finset.sum_congr rfl (fun g _ => ?_)
    congr 1; ext g'; dsimp only [chiB, chiQΦ]; push_cast; ring
  rw [hgoal_rew, hsum_box]; exact htri.trans (add_le_add hl1 le_rfl)

/-! ## §3. Modular Stabilizer Fiber Bounds -/

private theorem twisted_stab_fiber_R (data : FibreSplitData) {P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar) (hIrr : Irreducible P) (tpoly : (ZMod 2)[X]) :
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let YR := subgroupR data.α data.β data.R
    let pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv
    (((Finset.univ.filter (· ∈ YR)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
      pBase * (subgroupCard YR : ℝ) := by
  intro _ _ YR pBase
  have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hPm := Char2Chowla.Part17a.monic_of_ne_zero hPr.ne_zero
  have hPQ : P ∣ data.Qstar := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr data.hQmon.ne_zero).mpr
    (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  have h2P_le : (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (2 : ℝ) ^ (-(data.j₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hPj0)
  have hcprRP : IsCoprime data.R P := by
    obtain ⟨q, hq⟩ := hPQ; have hcop := data.hcopRQ; rw [hq] at hcop
    exact IsCoprime.of_mul_right_left hcop
  have hcardY : (subgroupCard YR : ℝ) = (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
    exact_mod_cast card_subgroupR data.hRm data.hRdegA data.hRdegB
  have hle_nat : ((Finset.univ.filter (· ∈ YR)).filter
      (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
      2 ^ (data.mBox - 2 * data.R.natDegree) / 2 ^ P.natDegree + 1 := by
    have hinj : ((Finset.univ.filter (· ∈ YR)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
        ((rSubspace data.α data.β data.R).filter (fun δ => P ∣ frobNormMap δ - tpoly ^ 2)).card := by
      refine Finset.card_le_card_of_injOn gboxVal (fun y hy => ?_) (fun _ _ _ _ h => gboxVal_injective h)
      have hm := Finset.mem_filter.mp hy; have hyR := (Finset.mem_filter.mp hm.1).2
      have hmem_r : gboxVal y ∈ rSubspace data.α data.β data.R := by
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hyR
        have hlt_sub : ∀ (n : ℕ) (p c : (ZMod 2)[X]), p ∈ Polynomial.degreeLT (ZMod 2) n →
            p = data.R * c → c ∈ Polynomial.degreeLT (ZMod 2) (n - data.R.natDegree) := fun n p c hp heq => by
          rw [Polynomial.mem_degreeLT]; by_cases hc0 : c = 0
          · rw [hc0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp hp
            rw [heq, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero hc0),
              Polynomial.natDegree_mul data.hRm.ne_zero hc0] at hlt
            have h1 : data.R.natDegree + c.natDegree < n := WithBot.coe_lt_coe.mp hlt
            have h2 : c.natDegree < n - data.R.natDegree := by omega
            rw [Polynomial.degree_eq_natDegree hc0]; exact WithBot.coe_lt_coe.mpr h2
        exact Finset.mem_image.mpr ⟨(⟨a, hlt_sub _ _ _ y.1.2 ha⟩, ⟨b, hlt_sub _ _ _ y.2.2 hb⟩),
          Finset.mem_univ _, Prod.ext ha.symm hb.symm⟩
      have hdvd : P ∣ frobNormMap (gboxVal y) - tpoly ^ 2 := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoord_sq P (gboxVal y), hm.2, sub_self]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_r, hdvd⟩)
    exact hinj.trans (card_rSubspace_congr_le data.hbal data.hRm hPm hcprRP data.hRdegA data.hRdegB tpoly)
  have hR : (((Finset.univ.filter (· ∈ YR)).filter
      (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
      (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (subgroupCard YR : ℝ) + 1 := by
    have h1 : (((Finset.univ.filter (· ∈ YR)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        ((2 ^ (data.mBox - 2 * data.R.natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
    have hdiv : ((2 ^ (data.mBox - 2 * data.R.natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self _ _
    rw [hcardY]; linarith
  have h1eq : (1 : ℝ) = (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) * (subgroupCard YR : ℝ) := by
    rw [hcardY, show (-(data.mBox - 2 * data.R.natDegree : ℤ)) = -((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ) by
      have := data.hRdegA; have := data.hRdegB; unfold FibreSplitData.mBox; omega,
      _root_.zpow_neg, zpow_natCast]; field_simp
  rw [h1eq] at hR
  have hle_p : (2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) ≤ pBase := by
    dsimp only [pBase]; linarith [data.maxBinInv_nonneg]
  nlinarith [show (0 : ℝ) ≤ (subgroupCard YR : ℝ) by positivity]

private theorem twisted_stab_fiber_bin (data : FibreSplitData) {P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar) (hIrr : Irreducible P)
    (r : Fin data.t) (tpoly : (ZMod 2)[X]) :
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let YB := subgroupFN data.α data.β (data.B r)
    let pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv
    (((Finset.univ.filter (· ∈ YB)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
      pBase * (subgroupCard YB : ℝ) := by
  intro _ _ YB pBase
  have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hPm := Char2Chowla.Part17a.monic_of_ne_zero hPr.ne_zero
  have hPQ : P ∣ data.Qstar := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr data.hQmon.ne_zero).mpr
    (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  have h2P_le : (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (2 : ℝ) ^ (-(data.j₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hPj0)
  have hBd : (data.B r).natDegree ≤ data.mBox := le_trans (Nat.le_add_right _ _) (data.hBdeg r)
  have hcardY : (subgroupCard YB : ℝ) = (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
    exact_mod_cast card_subgroupFN data.hbal (data.hBm r) hBd
  have hcprBP : IsCoprime (data.B r) P := by
    obtain ⟨q, hq⟩ := hPQ; have hcop := data.hcopBQ r; rw [hq] at hcop
    exact IsCoprime.of_mul_right_left hcop
  have hle_nat : ((Finset.univ.filter (· ∈ YB)).filter
      (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
      2 ^ (data.mBox - (data.B r).natDegree) / 2 ^ P.natDegree + 1 := by
    have hinj : ((Finset.univ.filter (· ∈ YB)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
        ((frobNormSubspace data.α data.β (data.B r)).filter (fun δ => P ∣ frobNormMap δ - tpoly ^ 2)).card := by
      refine Finset.card_le_card_of_injOn gboxVal (fun y hy => ?_) (fun _ _ _ _ h => gboxVal_injective h)
      have hm := Finset.mem_filter.mp hy
      have hmem := (mem_frobNormSubspace_iff data.hbal (data.hBm r) hBd _).mpr
        ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, (Finset.mem_filter.mp hm.1).2⟩
      have hdvd : P ∣ frobNormMap (gboxVal y) - tpoly ^ 2 := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoord_sq P (gboxVal y), hm.2, sub_self]
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, hdvd⟩)
    exact hinj.trans (card_frobNorm_congr_le data.hbal (data.hBm r) hPm hcprBP hBd tpoly)
  have hR : (((Finset.univ.filter (· ∈ YB)).filter
      (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
      (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (subgroupCard YB : ℝ) + 1 := by
    have h1 : (((Finset.univ.filter (· ∈ YB)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        ((2 ^ (data.mBox - (data.B r).natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
    have hdiv : ((2 ^ (data.mBox - (data.B r).natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      rw [_root_.zpow_neg, zpow_natCast, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self _ _
    rw [hcardY]; linarith
  have h1eq : (1 : ℝ) = (2 : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) * (subgroupCard YB : ℝ) := by
    rw [hcardY, show (-(data.mBox - (data.B r).natDegree : ℤ)) = -((data.mBox - (data.B r).natDegree : ℕ) : ℤ) by omega,
      _root_.zpow_neg, zpow_natCast]; field_simp
  rw [h1eq] at hR
  have hle_p : (2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) ≤ pBase := by
    dsimp only [pBase]; linarith [data.le_maxBinInv r, show (0 : ℝ) ≤ (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) by positivity]
  nlinarith [show (0 : ℝ) ≤ (subgroupCard YB : ℝ) by positivity]

private theorem twisted_stab_fiber_top (data : FibreSplitData) {P : (ZMod 2)[X]}
    (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar) (hIrr : Irreducible P) (tpoly : (ZMod 2)[X]) :
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let YTop : AddSubgroup (GBox data.α data.β) := ⊤
    let pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv
    (((Finset.univ.filter (· ∈ YTop)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
      pBase * (subgroupCard YTop : ℝ) := by
  intro _ _ YTop pBase
  have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hPm := Char2Chowla.Part17a.monic_of_ne_zero hPr.ne_zero
  have hPQ : P ∣ data.Qstar := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr data.hQmon.ne_zero).mpr
    (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  have hPdeg_le : P.natDegree ≤ data.mBox :=
    (Polynomial.natDegree_le_of_dvd hPQ data.hQmon.ne_zero).trans (le_of_lt data.hQdeg_lt)
  have h2P_le : (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (2 : ℝ) ^ (-(data.j₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hPj0)
  have hcardTop : (subgroupCard YTop : ℝ) = (2 : ℝ) ^ data.mBox := by
    unfold subgroupCard YTop; simp [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2, pow_add, FibreSplitData.mBox]
  have hle_nat : ((Finset.univ.filter (· ∈ YTop)).filter
      (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤ 2 ^ (data.mBox - P.natDegree) := by
    have hinj : ((Finset.univ.filter (· ∈ YTop)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
        ((subBox data.α data.β 0).filter (fun δ => P ∣ frobNormMap δ + tpoly ^ 2)).card := by
      refine Finset.card_le_card_of_injOn gboxVal (fun y hy => ?_) (fun _ _ _ _ h => gboxVal_injective h)
      have hm := Finset.mem_filter.mp hy
      have hd : P ∣ frobNormMap (gboxVal y) - tpoly ^ 2 := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoord_sq P (gboxVal y), hm.2, sub_self]
      rw [Char2Chowla.Part17c.char2_sub_eq_add] at hd
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, hd⟩)
    exact hinj.trans_eq (card_subBox_filter_dvd data.hbal 0 hPm hPdeg_le (tpoly ^ 2))
  have hR : (((Finset.univ.filter (· ∈ YTop)).filter
      (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
      (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (subgroupCard YTop : ℝ) := by
    have h1 : (((Finset.univ.filter (· ∈ YTop)).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (2 : ℝ) ^ (data.mBox - P.natDegree) := by exact_mod_cast hle_nat
    rw [hcardTop, _root_.zpow_neg, zpow_natCast,
      show (2 : ℝ) ^ data.mBox = (2 : ℝ) ^ (data.mBox - P.natDegree) * (2 : ℝ) ^ P.natDegree by
        rw [← pow_add, Nat.sub_add_cancel hPdeg_le]]
    field_simp; linarith
  have hle_p : (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ pBase := by
    dsimp only [pBase]; linarith [data.maxBinInv_nonneg, show (0 : ℝ) ≤ (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) by positivity]
  nlinarith [show (0 : ℝ) ≤ (subgroupCard YTop : ℝ) by positivity]

private def twistedBadAt (data : FibreSplitData) (P : (ZMod 2)[X])
    (pre : List (GBox data.α data.β)) (y : GBox data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let _ : Fintype (AdjoinRoot P) :=
      Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
    let Sprev := iterSymmDiff ((pre.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P))
    Sprev.Nonempty ∧ poleCoord P (gboxVal y) ∈ poleStab Sprev

private theorem twisted_stab_step_aux (data : FibreSplitData) (e : ℕ)
    {P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : ℕ)
    (hjlt : j < (subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))).length)
    (hfib : ∀ t : AdjoinRoot P,
      (((Finset.univ.filter (· ∈ (subgroupR data.α data.β data.R ::
        (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β))))[j])).filter
        (fun y => poleCoord P (gboxVal y) = t)).card : ℝ) ≤
        ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
          (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
        (subgroupCard ((subgroupR data.α data.β data.R ::
          (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β))))[j]) : ℝ))
    (pre : List (GBox data.α data.β)) (hpre : pre.length = j)
    (Q : GBox data.α data.β → Prop)
    (hQ : ∀ y, Q y →
      let Sprev := iterSymmDiff ((pre.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P))
      Sprev.Nonempty ∧ poleCoord P (gboxVal y) ∈ poleStab Sprev) :
    let Ys := subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
    let pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv
    (((Finset.univ.filter (· ∈ Ys[j])).filter (fun y => Q y)).card : ℝ) ≤
      (2 : ℝ) ^ j * (data.L : ℝ) * pBase * (subgroupCard (Ys[j]) : ℝ) := by
  intro Ys pBase
  set Sprev := iterSymmDiff ((pre.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P))
  have hpB_nn : 0 ≤ pBase := add_nonneg (add_nonneg (by positivity) (by positivity)) data.maxBinInv_nonneg
  set Yj : Finset (GBox data.α data.β) := Finset.univ.filter (· ∈ Ys[j])
  by_cases hne : Sprev.Nonempty
  · have hScard : Sprev.card ≤ 2 ^ j * data.L := by
      calc Sprev.card ≤ 2 ^ ((pre.map gboxVal).map (poleCoord P)).length * (poleSet P (data.compU P)).card :=
            card_iterSymmDiff_le _ _
        _ ≤ 2 ^ j * data.L := by
            rw [List.length_map, List.length_map, hpre]
            exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
    have hPstab : (poleStab Sprev).card ≤ 2 ^ j * data.L := (card_poleStab_le hne).trans hScard
    have hunion : (Yj.filter (fun y => Q y)).card ≤
        ∑ t ∈ poleStab Sprev, (Yj.filter (fun y => poleCoord P (gboxVal y) = t)).card := by
      refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
      have hm := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨poleCoord P (gboxVal y), (hQ y hm.2).2, Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
    have hsum_t : ((Yj.filter (fun y => Q y)).card : ℝ) ≤
        ∑ t ∈ poleStab Sprev, ((Yj.filter (fun y => poleCoord P (gboxVal y) = t)).card : ℝ) :=
      (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
    set B := pBase * (subgroupCard (Ys[j]) : ℝ)
    have hBnn : 0 ≤ B := mul_nonneg hpB_nn (Nat.cast_nonneg _)
    calc ((Yj.filter (fun y => Q y)).card : ℝ)
        ≤ ∑ _t ∈ poleStab Sprev, B := hsum_t.trans (Finset.sum_le_sum (fun t _ => hfib t))
      _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ j * data.L : ℕ) : ℝ) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hPstab) hBnn
      _ = (2 : ℝ) ^ j * (data.L : ℝ) * pBase * (subgroupCard (Ys[j]) : ℝ) := by dsimp only [B]; push_cast; ring
  · have hemp : Yj.filter (fun y => Q y) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (hQ y (Finset.mem_filter.mp hy).2).1
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

private theorem twisted_stab_single_step (data : FibreSplitData) (e : ℕ)
    {P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar)
    (j : ℕ)
    (hjlt : j < (subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))).length)
    (pre : List (GBox data.α data.β)) (hpre : pre.length = j) :
    let Ys := subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
    let pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv
    (((Finset.univ.filter (· ∈ Ys[j])).filter (fun y => twistedBadAt data P pre y)).card : ℝ) ≤
      (2 : ℝ) ^ j * (data.L : ℝ) * pBase * (subgroupCard (Ys[j]) : ℝ) := by
  intro Ys pBase
  have hIrr := (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).irreducible
  let : Fact (Irreducible P) := ⟨hIrr⟩
  let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let : Fintype (AdjoinRoot P) :=
    Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
  have hfib : ∀ t : AdjoinRoot P,
      (((Finset.univ.filter (· ∈ Ys[j])).filter (fun y => poleCoord P (gboxVal y) = t)).card : ℝ) ≤
        pBase * (subgroupCard (Ys[j]) : ℝ) := fun t => by
    obtain ⟨tpoly, rfl⟩ : ∃ tp : (ZMod 2)[X], t = AdjoinRoot.mk P tp :=
      AdjoinRoot.induction_on P t (fun tp => ⟨tp, rfl⟩)
    cases j with
    | zero => exact twisted_stab_fiber_R data hP hIrr tpoly
    | succ j' =>
      by_cases hbin : j' < 3 * data.t
      · set r : Fin data.t := ⟨j' / 3, by omega⟩
        have hYeq : Ys[j' + 1] = subgroupFN data.α data.β (data.B r) := by
          simp only [Ys, List.getElem_cons_succ, List.getElem_append_left (by rw [binSubgroupList_length]; omega)]
          have hq : 3 * r.1 + j' % 3 = j' := by dsimp only [r]; omega
          simpa only [hq] using binSubgroupList_getElem data r ⟨j' % 3, by omega⟩
        rw [hYeq]; exact twisted_stab_fiber_bin data hP hIrr r tpoly
      · have hYeq : Ys[j' + 1] = (⊤ : AddSubgroup (GBox data.α data.β)) := by
          have hjge : (binSubgroupList data).length ≤ j' := by rw [binSubgroupList_length]; omega
          simp only [Ys, List.getElem_cons_succ]
          rw [List.getElem_append_right hjge, List.getElem_replicate]
        rw [hYeq]; exact twisted_stab_fiber_top data hP hIrr tpoly
  exact twisted_stab_step_aux data e hP j hjlt hfib pre hpre (twistedBadAt data P pre) (fun y hy => hy hIrr)

private theorem twisted_stab_hcov (data : FibreSplitData) (e : ℕ)
    {P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar) :
    let Ys := subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
    (listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) :=
          Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
        iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅) ⊆
      (Finset.range Ys.length).biUnion (fun j =>
        (listProd Ys).filter (fun ds => ∃ h : j < ds.length, twistedBadAt data P (ds.take j) ds[j])) := by
  intro Ys ds hds
  have hm := Finset.mem_filter.mp hds; obtain ⟨hIrr, hemp⟩ := hm.2
  let : Fact (Irreducible P) := ⟨hIrr⟩
  let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let : Fintype (AdjoinRoot P) :=
    Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
  have hne0 : (poleSet P (data.compU P)).Nonempty :=
    Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
  obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty ((ds.map gboxVal).map (poleCoord P)) hne0 hemp
  have hjlt : j.1 < ds.length := by have := j.2; simp at this; exact this
  have htake : ((ds.map gboxVal).map (poleCoord P)).take j.1 = ((ds.take j.1).map gboxVal).map (poleCoord P) := by
    rw [List.map_take, List.map_take]
  have hget : ((ds.map gboxVal).map (poleCoord P))[j.1] = poleCoord P (gboxVal ds[j.1]) := by simp
  rw [htake] at hjne hjmem; rw [hget] at hjmem
  refine Finset.mem_biUnion.mpr ⟨j.1, Finset.mem_range.mpr (by rw [← mem_listProd_length hm.1]; exact hjlt),
    Finset.mem_filter.mpr ⟨hm.1, hjlt, fun _ => ⟨hjne, hjmem⟩⟩⟩

set_option maxHeartbeats 800000 in
private theorem twisted_stab_per_prime (data : FibreSplitData) (e : ℕ)
    {P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar) :
    let Ys := subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
    let k_eff := data.kSteps + e
    let pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (((listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) :=
          Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
        iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅)).card : ℝ) ≤
      (2 : ℝ) ^ k_eff * (data.L : ℝ) * pBase := by
  intro Ys k_eff pBase
  have hYlen : Ys.length = k_eff := by
    simp [Ys, binSubgroupList_length, FibreSplitData.kSteps, k_eff]; omega
  have hpB_nn : 0 ≤ pBase := add_nonneg (add_nonneg (by positivity) (by positivity)) data.maxBinInv_nonneg
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hstep_j : ∀ j ∈ Finset.range Ys.length,
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, twistedBadAt data P (ds.take j) ds[j])).card : ℝ) ≤
        (2 : ℝ) ^ j * (data.L : ℝ) * pBase := fun j hj =>
    listProd_prefix_prob_le Ys j (Finset.mem_range.mp hj) (twistedBadAt data P) ((2 : ℝ) ^ j * (data.L : ℝ) * pBase)
      (twisted_stab_single_step data e hP j (Finset.mem_range.mp hj))
  have hsum_j : (∑ j ∈ Finset.range Ys.length, (2 : ℝ) ^ j * (data.L : ℝ) * pBase) ≤
      (2 : ℝ) ^ k_eff * (data.L : ℝ) * pBase := by
    have hgeom : (∑ j ∈ Finset.range Ys.length, (2 : ℝ) ^ j) ≤ (2 : ℝ) ^ k_eff := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1), hYlen]; linarith
    calc (∑ j ∈ Finset.range Ys.length, (2 : ℝ) ^ j * (data.L : ℝ) * pBase)
        = (∑ j ∈ Finset.range Ys.length, (2 : ℝ) ^ j) * ((data.L : ℝ) * pBase) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ (2 : ℝ) ^ k_eff * ((data.L : ℝ) * pBase) := mul_le_mul_of_nonneg_right hgeom (by positivity)
      _ = _ := by ring
  have hcard_le : (((listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) :=
          Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
        iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅)).card : ℝ) ≤
      ∑ j ∈ Finset.range Ys.length,
        (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, twistedBadAt data P (ds.take j) ds[j])).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card (twisted_stab_hcov data e hP)).trans Finset.card_biUnion_le
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ j ∈ Finset.range Ys.length,
            (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, twistedBadAt data P (ds.take j) ds[j])).card : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_le hprod_nn
    _ = ∑ j ∈ Finset.range Ys.length, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, twistedBadAt data P (ds.take j) ds[j])).card : ℝ) :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ j ∈ Finset.range Ys.length, (2 : ℝ) ^ j * (data.L : ℝ) * pBase := Finset.sum_le_sum hstep_j
    _ ≤ (2 : ℝ) ^ k_eff * (data.L : ℝ) * pBase := hsum_j

private theorem twisted_stab_prob_bound (data : FibreSplitData) (e : ℕ) :
    let Ys := subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
    let k_eff := data.kSteps + e
    let isStab : List (GBox data.α data.β) → Prop := fun ds =>
      ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, ∃ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) :=
          Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
        iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStab ds then (1 : ℝ) else 0) ≤
      (data.omegaStar : ℝ) * (2 : ℝ) ^ k_eff * (data.L : ℝ) *
        ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
          (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) := by
  intro Ys k_eff isStab
  set pBase : ℝ := (2 : ℝ) ^ (-(data.j₀ : ℤ)) +
    (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hunion : (∑ ds ∈ listProd Ys, if isStab ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
        (((listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
          let _ : Fact (Irreducible P) := ⟨hIrr⟩
          let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
          let _ : Fintype (AdjoinRoot P) :=
            Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
          iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅)).card : ℝ) := by
    calc _ ≤ ∑ ds ∈ listProd Ys, ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
            if (∃ (hIrr : Irreducible P),
              let _ : Fact (Irreducible P) := ⟨hIrr⟩
              let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
              let _ : Fintype (AdjoinRoot P) :=
                Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
              iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum (fun ds _ => ?_)
          by_cases h : isStab ds
          · rw [ite_eq_left h]; obtain ⟨P, hP, hI⟩ := h
            exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) hP).trans' (by rw [ite_eq_left hI])
          · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  calc _ ≤ ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
          (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            (((listProd Ys).filter (fun ds => ∃ (hIrr : Irreducible P),
              let _ : Fact (Irreducible P) := ⟨hIrr⟩
              let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
              let _ : Fintype (AdjoinRoot P) :=
                Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
              iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅)).card : ℝ) := by
        rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hunion hprod_nn
    _ ≤ ∑ _P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, (2 : ℝ) ^ k_eff * (data.L : ℝ) * pBase :=
        Finset.sum_le_sum (fun P hP => twisted_stab_per_prime data e hP)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; unfold FibreSplitData.omegaStar; ring

/-! ## §4. Final `Y_FN(Q*)` Step, Strata Decomposition & Master Extra-Step Theorem -/

private theorem twisted_final_cs_annihilate (data : FibreSplitData) (e : ℕ)
    (Φ : (ZMod 2)[X] × (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe (3 * data.t + 2 + e) Φ) :
    let Ys := subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
    let YQ := subgroupFN data.α data.β data.Qstar
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) x : ℝ)) /
          (2 : ℝ) ^ data.mBox|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ x ∈ subBox data.α data.β data.x₀,
                (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
              (2 : ℝ) ^ data.mBox| := by
  intro Ys YQ
  have hGcard : (Fintype.card (GBox data.α data.β) : ℝ) = (2 : ℝ) ^ data.mBox := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; exact_mod_cast rfl
  have hprod_one := listProd_weight_mul_card_aux Ys
  have hLP_ne : (listProd Ys).Nonempty := Finset.card_pos.mp (by
    by_contra hle; push Not at hle
    have h0 : ((listProd Ys).card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hle
    rw [h0, mul_zero] at hprod_one; norm_num at hprod_one)
  have hLP_pos : (0 : ℝ) < ((listProd Ys).card : ℝ) := by exact_mod_cast hLP_ne.card_pos
  have hprod_eq_inv : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod = 1 / ((listProd Ys).card : ℝ) := by
    rw [eq_div_iff hLP_pos.ne']; exact hprod_one
  have hsum_box : ∀ h : ((ZMod 2)[X] × (ZMod 2)[X]) → ℝ,
      (∑ g : GBox data.α data.β, h (data.x₀ + gboxVal g)) = ∑ x ∈ subBox data.α data.β data.x₀, h x := fun h => by
    unfold subBox; rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro p _ q _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hjen := avg_pow_two_pow_le (listProd Ys) hLP_ne (fun ds =>
    |(∑ x ∈ subBox data.α data.β data.x₀,
        (deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) x : ℝ)) /
      (2 : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
  simp only [pow_one] at hjen
  rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
  rw [div_eq_mul_inv, mul_comm, ← one_div]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds => ?_)) (by positivity)
  let fds : GBox data.α data.β → ℝ := fun g =>
    (deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y)
      (data.x₀ + gboxVal g) : ℝ)
  have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
  simp only [one_mul, hGcard] at hcs1
  rw [hsum_box (fun x => (deltaList (ds.map gboxVal)
    (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) x : ℝ))] at hcs1
  refine hcs1.trans_eq ?_; congr 1
  refine Finset.sum_congr rfl (fun δk _ => ?_)
  have hlen_full : 3 * data.t + 2 + e ≤ (ds.map gboxVal ++ [gboxVal δk]).length := by
    rw [List.length_append, List.length_map, mem_listProd_length hds]
    simp [Ys, binSubgroupList_length]; omega
  obtain ⟨c, hc1, hc_eq⟩ := deltaList_boolPhaseZ_const hlen_full hΦ
  have hin : (∑ g : GBox data.α data.β, deltaOneR δk fds g) =
      (c : ℝ) * ∑ x ∈ subBox data.α data.β data.x₀,
        (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ) := by
    have heq_in : ∀ g, deltaOneR δk fds g =
        (c : ℝ) * (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar)
          (data.x₀ + gboxVal g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]; rw [gboxVal_add, ← add_assoc]
      have hmul := deltaList_mul (ds.map gboxVal ++ [gboxVal δk])
        (chiProd data.compM data.compU data.Qstar) (boolPhaseZ Φ) (data.x₀ + gboxVal g)
      rw [deltaList_append, deltaList_cons, deltaList_nil] at hmul
      unfold deltaOne at hmul
      have hmul' : deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) (data.x₀ + gboxVal g) *
          deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) (data.x₀ + gboxVal g + gboxVal δk) =
          c * deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g) := by
        rw [hmul, hc_eq (data.x₀ + gboxVal g), mul_comm]
      exact_mod_cast hmul'
    simp_rw [heq_in, ← Finset.mul_sum]; congr 1
    exact hsum_box (fun x => (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ))
  rw [hin, mul_div_assoc, abs_mul, show |(c : ℝ)| = 1 by exact_mod_cast hc1, one_mul]

private theorem twisted_strata_pointwise (data : FibreSplitData) (e : ℕ)
    {ds : List (GBox data.α data.β)}
    (hds : ds ∈ listProd (subgroupR data.α data.β data.R ::
      (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))))
    {δk : GBox data.α data.β} (hδk : δk ∈ Finset.univ.filter (· ∈ subgroupFN data.α data.β data.Qstar)) :
    let k_eff := data.kSteps + e
    let walsh_e : ℝ := ((2 : ℝ) ^ (k_eff + 1) * (data.L : ℝ)) ^ data.omegaStar *
      (2 : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))
    let isDivDeg : GBox data.α data.β → Prop := fun d =>
      d ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal d).2
    let isStab : List (GBox data.α data.β) → Prop := fun l =>
      ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, ∃ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) :=
          Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
        iterSymmDiff ((l.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅
    |(∑ x ∈ subBox data.α data.β data.x₀,
        (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
      (2 : ℝ) ^ data.mBox| ≤
      (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
        (if isStab ds then (1 : ℝ) else 0) + walsh_e := by
  intro k_eff walsh_e isDivDeg isStab
  set Ys := subgroupR data.α data.β data.R ::
    (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
  have htriv : |(∑ x ∈ subBox data.α data.β data.x₀,
      (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
      (2 : ℝ) ^ data.mBox| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ data.mBox), div_le_one (by positivity)]
    have h1 : ∀ x, |deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x| ≤ 1 :=
      deltaList_abs_le_one _ (abs_chiProd_le_one data data.Qstar)
    calc _ ≤ ∑ _x ∈ subBox data.α data.β data.x₀, (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by exact_mod_cast h1 x))
      _ = (2 : ℝ) ^ data.mBox := by simp [card_subBox, FibreSplitData.mBox]
  have hw_nn : 0 ≤ walsh_e := by positivity
  by_cases h0 : δk = 0
  · rw [ite_eq_left h0]; linarith [show (0 : ℝ) ≤ if isDivDeg δk then 1 else 0 by split_ifs <;> norm_num,
      show (0 : ℝ) ≤ if isStab ds then 1 else 0 by split_ifs <;> norm_num]
  · by_cases hdiv : isDivDeg δk
    · rw [ite_eq_right h0, ite_eq_left hdiv]
      linarith [show (0 : ℝ) ≤ if isStab ds then 1 else 0 by split_ifs <;> norm_num]
    · by_cases hst : isStab ds
      · rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_left hst]; linarith
      · have hku : data.Qstar ∣ frobNormMap (gboxVal δk) := (Finset.mem_filter.mp hδk).2
        have hgood : ∀ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
            P ∣ data.compM P ∧ ¬ (P ^ 2 ∣ data.compM P) ∧ (data.compU P).card ≤ data.L ∧
            (∀ u₁ ∈ data.compU P, ∀ u₂ ∈ data.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
            ¬ (P ∣ (gboxVal δk).2) ∧
            ∀ (hIrr : Irreducible P),
              let _ : Fact (Irreducible P) := ⟨hIrr⟩
              let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
              let _ : Fintype (AdjoinRoot P) :=
                Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
              (iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P))).Nonempty := by
          intro P hP; obtain ⟨hP1, hP2, _, _, hUL, hUinj⟩ := data.hQ_good P hP
          exact ⟨hP1, hP2, hUL, hUinj, fun hPd => hdiv ⟨h0, P, hP, hPd⟩,
            fun hIrr => Finset.nonempty_iff_ne_empty.mpr (fun hemp => hst ⟨P, hP, hIrr, hemp⟩)⟩
        have hlen_ds : (ds.map gboxVal).length = k_eff := by
          rw [List.length_map, mem_listProd_length hds]; simp [Ys, binSubgroupList_length, FibreSplitData.kSteps, k_eff]; omega
        have hb := abs_subBox_delta_chiProd_le data.x₀ data.compM data.compU
          data.hQmon data.hQsqf data.hQdeg1 data.hQdegA data.hQdegB (ds.map gboxVal) (gboxVal δk) hku hgood
        rw [hlen_ds] at hb
        have h2m : (0 : ℝ) < (2 : ℝ) ^ data.mBox := by positivity
        have hbr : |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
            (2 : ℝ) ^ data.mBox| ≤ walsh_e := by
          rw [abs_div, abs_of_pos h2m, div_le_iff₀ h2m]
          have hb' : |∑ x ∈ subBox data.α data.β data.x₀,
              (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)| ≤
              ((2 : ℝ) ^ (k_eff + 1) * (data.L : ℝ)) ^ data.omegaStar * (2 : ℝ) ^ data.Qstar.natDegree := by
            rw [← Int.cast_sum, ← Int.cast_abs]; exact_mod_cast hb
          refine hb'.trans_eq ?_; dsimp only [walsh_e]; unfold FibreSplitData.mBox
          have hle : data.Qstar.natDegree ≤ data.α + data.β := le_of_lt data.hQdeg_lt
          have hsub_int : (-(↑(data.α + data.β) - ↑data.Qstar.natDegree : ℤ)) =
              -((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ) := by omega
          have hpow : (2 : ℝ) ^ (-((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ)) *
              (2 : ℝ) ^ (data.α + data.β) = (2 : ℝ) ^ data.Qstar.natDegree := by
            rw [_root_.zpow_neg, zpow_natCast, show (2 : ℝ) ^ (data.α + data.β) =
              (2 : ℝ) ^ (data.α + data.β - data.Qstar.natDegree) * (2 : ℝ) ^ data.Qstar.natDegree by
                rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp
          rw [hsub_int]; linear_combination (((2 : ℝ) ^ (k_eff + 1) * (data.L : ℝ)) ^ data.omegaStar) * hpow.symm
        rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]; linarith

private theorem twisted_diag_div_bounds (data : FibreSplitData) :
    let YQ := subgroupFN data.α data.β data.Qstar
    let isDivDeg : GBox data.α data.β → Prop := fun δk =>
      δk ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal δk).2
    (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤ data.diagTerm ∧
    (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤ data.divTerm := by
  intro YQ isDivDeg
  have hYQ_card : (subgroupCard YQ : ℝ) = (2 : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    exact_mod_cast card_subgroupFN data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  constructor
  · have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]; unfold FibreSplitData.diagTerm
    have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold FibreSplitData.mBox at *; omega
    rw [hsub, _root_.zpow_neg, zpow_natCast, one_div]
  · have hsum_le : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤
        ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
          (((frobNormSubspace data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) := by
      calc _ ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ), ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
              if δk ≠ 0 ∧ P ∣ (gboxVal δk).2 then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum (fun δk _ => ?_)
            by_cases h : isDivDeg δk
            · rw [ite_eq_left h]; obtain ⟨h0, P, hP, hPd⟩ := h
              exact (Finset.single_le_sum (fun _ _ => by split_ifs <;> norm_num) hP).trans' (by simp [h0, hPd])
            · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
        _ = ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
              (((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxVal δk).2)).card : ℝ) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun P _ => ?_)
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ _ := Finset.sum_le_sum (fun P _ => by
            exact_mod_cast Finset.card_le_card_of_injOn gboxVal (fun δk hδk => by
              have hm := Finset.mem_filter.mp hδk
              have hQmem : gboxVal δk ∈ frobNormSubspace data.α data.β data.Qstar :=
                (mem_frobNormSubspace_iff data.hbal data.hQmon (le_of_lt data.hQdeg_lt) _).mpr
                  ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, (Finset.mem_filter.mp hm.1).2⟩
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hQmem, fun h0 => hm.2.1 (gboxVal_injective h0), hm.2.2⟩))
              (fun _ _ _ _ h => gboxVal_injective h))
    calc _ ≤ (1 / (subgroupCard YQ : ℝ)) * ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
            (((frobNormSubspace data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, (2 : ℝ) ^ (-(data.j₀ : ℤ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun P hP => ?_)
          have hcard := card_frobNorm_dvd_snd_le (α := data.α) (β := data.β) data.hQmon data.hQsqf hP
          have hcardR : (((frobNormSubspace data.α data.β data.Qstar).filter
              (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) * (2 : ℝ) ^ P.natDegree ≤ (subgroupCard YQ : ℝ) := by
            rw [hYQ_card]; exact_mod_cast hcard
          have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
          have hpow_le : (2 : ℝ) ^ data.j₀ ≤ (2 : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hPj0
          rw [_root_.zpow_neg, zpow_natCast, one_div, inv_mul_le_iff₀ hYQpos]
          have hmul : (((frobNormSubspace data.α data.β data.Qstar).filter
              (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) * (2 : ℝ) ^ data.j₀ ≤ (subgroupCard YQ : ℝ) :=
            (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans hcardR
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ data.j₀)]; exact hmul
      _ = data.divTerm := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

/-- **Master Twisted Multi-Fibre VdC Inequality** with `e` extra `⊤` steps for any Boolean phase `Φ`
satisfying `ANFDegreeLe (3 * data.t + 2 + e) Φ`. -/
theorem prop_multifibre_vdc_twisted_extra (data : FibreSplitData) (e : ℕ)
    (Φ : (ZMod 2)[X] × (ZMod 2)[X] → ZMod 2)
    (hΦ : ANFDegreeLe (3 * data.t + 2 + e) Φ) :
    (|subBoxTwistedSum data (boolPhase Φ)| / (2 : ℝ) ^ data.mBox) ^ (2 ^ (data.kSteps + e)) ≤
      extraStepVdCRHS data e := by
  set Ys := subgroupR data.α data.β data.R ::
    (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
  set k_eff := data.kSteps + e
  set YQ := subgroupFN data.α data.β data.Qstar
  have hGcard : (Fintype.card (GBox data.α data.β) : ℝ) = (2 : ℝ) ^ data.mBox := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; exact_mod_cast rfl
  have hlen_tail : (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β))).length + 1 = k_eff := by
    simp [binSubgroupList_length, FibreSplitData.kSteps, k_eff]; omega
  let gR : GBox data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxVal g) : ℝ)
  let fBQΦ : GBox data.α data.β → ℝ := fun g =>
    (((∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) (data.x₀ + gboxVal g)) *
      chiProd data.compM data.compU data.Qstar (data.x₀ + gboxVal g) *
      boolPhaseZ Φ (data.x₀ + gboxVal g) : ℤ) : ℝ)
  have hsum_eq : subBoxTwistedSum data (boolPhase Φ) = ∑ g : GBox data.α data.β, gR g * fBQΦ g := by
    unfold subBoxTwistedSum subBox; rw [Finset.sum_image]
    · refine Finset.sum_congr rfl (fun g _ => ?_)
      have hadd : (data.x₀.1 + g.1.1, data.x₀.2 + g.2.1) = data.x₀ + gboxVal g := rfl
      rw [hadd, ← boolPhaseZ_cast]; dsimp only [gR, fBQΦ]; push_cast; ring
    · intro p _ q _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hgR_inv : ∀ g y, y ∈ subgroupR data.α data.β data.R → gR (g + y) = gR g := by
    intro g y ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩; dsimp only [gR]; congr 1
    have hxy : data.x₀ + gboxVal (g + y) = ((data.x₀ + gboxVal g).1 + data.R * t₁,
        (data.x₀ + gboxVal g).2 + data.R * t₂) := by ext <;> simp [gboxVal, ht₁, ht₂, add_assoc]
    rw [hxy, data.hfR_inv]
  have hCS := weightedIteratedSubgroupCS (subgroupR data.α data.β data.R)
    (binSubgroupList data ++ List.replicate e (⊤ : AddSubgroup (GBox data.α data.β)))
    gR fBQΦ (fun g => by dsimp only [gR]; exact_mod_cast data.hfR_abs _) hgR_inv
  rw [← hsum_eq, hGcard, hlen_tail, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ data.mBox)] at hCS
  have hprod_one := listProd_weight_mul_card_aux Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  set E_ind_e : ℝ := (2 : ℝ) ^ (k_eff - 3) * (data.L : ℝ) *
    ∑ r : Fin data.t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (data.B r), (2 : ℝ) ^ (-(P.natDegree : ℤ))
  have hvap : (|subBoxTwistedSum data (boolPhase Φ)| / (2 : ℝ) ^ data.mBox) ^ (2 ^ k_eff) ≤
      E_ind_e + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys,
          |(∑ x ∈ subBox data.α data.β data.x₀,
              (deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) x : ℝ)) /
            (2 : ℝ) ^ data.mBox| := by
    calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            ∑ ds ∈ listProd Ys, (E_ind_e +
              |(∑ x ∈ subBox data.α data.β data.x₀,
                  (deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) x : ℝ)) /
                (2 : ℝ) ^ data.mBox|) :=
          hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
            twisted_bin_vaporization_pt data e Φ hds)) hprod_nn)
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
          congr 1; rw [← mul_assoc, hprod_one, one_mul]
  have hsq_le := twisted_final_cs_annihilate data e Φ hΦ
  have ⟨hdiag, hdiv_b⟩ := twisted_diag_div_bounds data
  have hstab_b := twisted_stab_prob_bound data e
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by exact_mod_cast subgroupCard_pos YQ
  have havg_const : ∀ c : ℝ, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul]; change (1 / (subgroupCard YQ : ℝ)) * ((subgroupCard YQ : ℝ) * c) = c
    field_simp [hYQpos.ne']
  set walsh_e : ℝ := ((2 : ℝ) ^ (k_eff + 1) * (data.L : ℝ)) ^ data.omegaStar *
    (2 : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))
  set stab_e : ℝ := (data.omegaStar : ℝ) * (2 : ℝ) ^ k_eff * (data.L : ℝ) *
    ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)
  have hfinal_sq : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal) (fun y => chiProd data.compM data.compU data.Qstar y * boolPhaseZ Φ y) x : ℝ)) /
          (2 : ℝ) ^ data.mBox|) ^ 2 ≤ data.diagTerm + data.divTerm + stab_e + walsh_e := by
    calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
              ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
                ((if δk = 0 then (1 : ℝ) else 0) +
                  (if (δk ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal δk).2) then (1 : ℝ) else 0) +
                  (if (∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, ∃ (hIrr : Irreducible P),
                      let _ : Fact (Irreducible P) := ⟨hIrr⟩
                      let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
                      let _ : Fintype (AdjoinRoot P) :=
                        Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
                      iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅) then (1 : ℝ) else 0) +
                  walsh_e) :=
          hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk =>
              twisted_strata_pointwise data e hds hδk)) (by positivity))) hprod_nn)
      _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
          (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            if (δk ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal δk).2) then (1 : ℝ) else 0) +
          (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ ds ∈ listProd Ys,
            if (∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, ∃ (hIrr : Irreducible P),
              let _ : Fact (Irreducible P) := ⟨hIrr⟩
              let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
              let _ : Fintype (AdjoinRoot P) :=
                Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
              iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅) then (1 : ℝ) else 0) +
          walsh_e := by
          simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
          simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
      _ ≤ data.diagTerm + data.divTerm + stab_e + walsh_e := by linarith only [hdiag, hdiv_b, hstab_b]
  exact hvap.trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le hfinal_sq))

end Char2Chowla.Part25b2A
