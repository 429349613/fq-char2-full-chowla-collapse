/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24b1ACauchySchwarzAndCongr

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24b1: Multi-Fibre Frobenius-Norm van der Corput Inequality (Theorem 1.3)

Assembles prop_multifibre_vdc (Wave 130-B Theorem 1.3) from the iterated subgroup
Cauchy–Schwarz engine and Frobenius-norm congruence bounds in Part24b1ACauchySchwarzAndCongr.
Every declaration is ≤ 155 lines and depends only on propext, Classical.choice, Quot.sound.
-/

namespace Char2Chowla.Part24b1

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1A
open scoped Classical

structure FibreSplitData where
  α : ℕ
  β : ℕ
  hbal : α = β ∨ α = β + 1
  x₀ : (ZMod 2)[X] × (ZMod 2)[X]
  L : ℕ
  t : ℕ
  j₀ : ℕ
  R : (ZMod 2)[X]
  B : Fin t → (ZMod 2)[X]
  Qstar : (ZMod 2)[X]
  fR : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ
  compM : (ZMod 2)[X] → (ZMod 2)[X]
  compU : (ZMod 2)[X] → Finset (ZMod 2)[X]
  hRm : R.Monic
  hRdegA : R.natDegree ≤ α
  hRdegB : R.natDegree ≤ β
  hfR_abs : ∀ x, |fR x| ≤ 1
  hfR_inv : ∀ x t₁ t₂, fR (x.1 + R * t₁, x.2 + R * t₂) = fR x
  hBm : ∀ r, (B r).Monic
  hBdeg : ∀ r, (B r).natDegree + j₀ ≤ α + β
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQdegA : α ≤ Qstar.natDegree
  hQdegB : β ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < α + β
  hQdeg1 : 1 ≤ Qstar.natDegree
  hcopRQ : IsCoprime R Qstar
  hcopBQ : ∀ r, IsCoprime (B r) Qstar
  hQ_good : ∀ P ∈ Char2Chowla.Part17a.irredSupp Qstar,
    P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ j₀ < P.natDegree ∧
    (compU P).Nonempty ∧ (compU P).card ≤ L ∧
    (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
  hB_U : ∀ r, ∀ P ∈ Char2Chowla.Part17a.irredSupp (B r), (compU P).card ≤ L

namespace FibreSplitData

def mBox (data : FibreSplitData) : ℕ := data.α + data.β
def kSteps (data : FibreSplitData) : ℕ := 3 * data.t + 1
noncomputable def omegaStar (data : FibreSplitData) : ℕ :=
  (Char2Chowla.Part17a.irredSupp data.Qstar).card

noncomputable def E_ind (data : FibreSplitData) : ℝ :=
  (2 : ℝ) ^ (data.kSteps - 3) * (data.L : ℝ) *
    ∑ r : Fin data.t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (data.B r),
      (2 : ℝ) ^ (-(P.natDegree : ℤ))

noncomputable def diagTerm (data : FibreSplitData) : ℝ :=
  (2 : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))

noncomputable def divTerm (data : FibreSplitData) : ℝ :=
  (data.omegaStar : ℝ) * (2 : ℝ) ^ (-(data.j₀ : ℤ))

noncomputable def maxBinInv (data : FibreSplitData) : ℝ :=
  (Finset.univ : Finset (Fin data.t)).fold max (0 : ℝ)
    (fun r => (2 : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)))

noncomputable def stabTerm (data : FibreSplitData) : ℝ :=
  (data.omegaStar : ℝ) * (2 : ℝ) ^ data.kSteps * (data.L : ℝ) *
    ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) +
      data.maxBinInv)

noncomputable def walshTerm (data : FibreSplitData) : ℝ :=
  ((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar *
    (2 : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))

theorem le_maxBinInv (data : FibreSplitData) (r : Fin data.t) :
    (2 : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) ≤ data.maxBinInv := by
  unfold maxBinInv
  have h1 : ∀ (s : Finset (Fin data.t)), r ∈ s →
      (2 : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) ≤
        s.fold max (0 : ℝ) (fun i => (2 : ℝ) ^ (-(data.mBox - (data.B i).natDegree : ℤ))) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact absurd hs (Finset.notMem_empty r)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | hsr
      · exact le_max_left _ _
      · exact (ih hsr).trans (le_max_right _ _)
  exact h1 Finset.univ (Finset.mem_univ r)

theorem maxBinInv_nonneg (data : FibreSplitData) : 0 ≤ data.maxBinInv := by
  unfold maxBinInv
  have h1 : ∀ s : Finset (Fin data.t),
      (0 : ℝ) ≤ s.fold max (0 : ℝ) (fun i => (2 : ℝ) ^ (-(data.mBox - (data.B i).natDegree : ℤ))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
  exact h1 Finset.univ

end FibreSplitData

/-- The sub-box sum `S_sub` over `subBox data.α data.β data.x₀`. -/
noncomputable def subBoxSum (data : FibreSplitData) : ℤ :=
  ∑ x ∈ subBox data.α data.β data.x₀,
    data.fR x * (∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) x) *
      chiProd data.compM data.compU data.Qstar x

/-- Additive group `GBox α β = degreeLT α × degreeLT β` of shifts in `U_bot`. -/
abbrev GBox (α β : ℕ) := Polynomial.degreeLT (ZMod 2) α × Polynomial.degreeLT (ZMod 2) β

/-- Coercion from `GBox α β` into `(ZMod 2)[X] × (ZMod 2)[X]`. -/
def gboxVal {α β : ℕ} (g : GBox α β) : (ZMod 2)[X] × (ZMod 2)[X] := (g.1.1, g.2.1)

theorem gboxVal_add {α β : ℕ} (g₁ g₂ : GBox α β) :
    gboxVal (g₁ + g₂) = gboxVal g₁ + gboxVal g₂ := rfl

theorem gboxVal_zero {α β : ℕ} : gboxVal (0 : GBox α β) = 0 := rfl

theorem gboxVal_injective {α β : ℕ} : Function.Injective (gboxVal (α := α) (β := β)) := by
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

/-- Subgroup `Y_0(R) ≤ GBox α β` of pairs `(R * a, R * b)`. -/
noncomputable def subgroupR (α β : ℕ) (R : (ZMod 2)[X]) : AddSubgroup (GBox α β) where
  carrier := {g | R ∣ g.1.1 ∧ R ∣ g.2.1}
  zero_mem' := ⟨dvd_zero R, dvd_zero R⟩
  add_mem' := fun ha hb => ⟨dvd_add ha.1 hb.1, dvd_add ha.2 hb.2⟩
  neg_mem' := fun ha => ⟨dvd_neg.mpr ha.1, dvd_neg.mpr ha.2⟩

/-- Subgroup `Y_FN(B) ≤ GBox α β` of pairs with `B ∣ frobNormMap (gboxVal g)`. -/
noncomputable def subgroupFN (α β : ℕ) (B : (ZMod 2)[X]) : AddSubgroup (GBox α β) where
  carrier := {g | B ∣ frobNormMap (gboxVal g)}
  zero_mem' := by simp [gboxVal_zero, frobNormMap_zero]
  add_mem' := fun ha hb => by
    change B ∣ frobNormMap (gboxVal _)
    rw [gboxVal_add, frobNormMap_add]; exact dvd_add ha hb
  neg_mem' := fun {g} ha => by
    have hneg : ∀ p : (ZMod 2)[X], -p = p := fun p => by
      symm; exact eq_neg_of_add_eq_zero_left (Char2Chowla.Part17d.add_self_eq_zero_poly p)
    have hg : gboxVal (-g) = gboxVal g := Prod.ext (hneg g.1.1) (hneg g.2.1)
    change B ∣ frobNormMap (gboxVal (-g))
    rw [hg]; exact ha

theorem card_subgroupR {α β : ℕ} {R : (ZMod 2)[X]} (hRm : R.Monic)
    (hRA : R.natDegree ≤ α) (hRB : R.natDegree ≤ β) :
    subgroupCard (subgroupR α β R) = 2 ^ (α + β - 2 * R.natDegree) := by
  have himg : (Finset.univ.filter (· ∈ subgroupR α β R)).image gboxVal = rSubspace α β R := by
    ext δ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, rSubspace]
    constructor
    · rintro ⟨g, ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, rfl⟩
      have ham : a ∈ Polynomial.degreeLT (ZMod 2) (α - R.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases ha0 : a = 0
        · rw [ha0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp g.1.2
          rw [ha, Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero ha0),
            Polynomial.natDegree_mul hRm.ne_zero ha0] at hlt
          have hnat : R.natDegree + a.natDegree < α := WithBot.coe_lt_coe.mp hlt
          have hsub : a.natDegree < α - R.natDegree := by omega
          rw [Polynomial.degree_eq_natDegree ha0]; exact WithBot.coe_lt_coe.mpr hsub
      have hbm : b ∈ Polynomial.degreeLT (ZMod 2) (β - R.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hb0 : b = 0
        · rw [hb0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp g.2.2
          rw [hb, Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero hb0),
            Polynomial.natDegree_mul hRm.ne_zero hb0] at hlt
          have hnat : R.natDegree + b.natDegree < β := WithBot.coe_lt_coe.mp hlt
          have hsub : b.natDegree < β - R.natDegree := by omega
          rw [Polynomial.degree_eq_natDegree hb0]; exact WithBot.coe_lt_coe.mpr hsub
      exact ⟨(⟨a, ham⟩, ⟨b, hbm⟩), Prod.ext ha.symm hb.symm⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      have ham : R * a.1 ∈ Polynomial.degreeLT (ZMod 2) α := by
        rw [Polynomial.mem_degreeLT]
        by_cases ha0 : a.1 = 0
        · rw [ha0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp a.2
          rw [Polynomial.degree_eq_natDegree ha0] at hlt
          have hnat : a.1.natDegree < α - R.natDegree := WithBot.coe_lt_coe.mp hlt
          have hsum : R.natDegree + a.1.natDegree < α := by omega
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero ha0),
            Polynomial.natDegree_mul hRm.ne_zero ha0]
          exact WithBot.coe_lt_coe.mpr hsum
      have hbm : R * b.1 ∈ Polynomial.degreeLT (ZMod 2) β := by
        rw [Polynomial.mem_degreeLT]
        by_cases hb0 : b.1 = 0
        · rw [hb0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp b.2
          rw [Polynomial.degree_eq_natDegree hb0] at hlt
          have hnat : b.1.natDegree < β - R.natDegree := WithBot.coe_lt_coe.mp hlt
          have hsum : R.natDegree + b.1.natDegree < β := by omega
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero hb0),
            Polynomial.natDegree_mul hRm.ne_zero hb0]
          exact WithBot.coe_lt_coe.mpr hsum
      exact ⟨(⟨R * a.1, ham⟩, ⟨R * b.1, hbm⟩), ⟨dvd_mul_right R a.1, dvd_mul_right R b.1⟩, rfl⟩
  unfold subgroupCard
  rw [← Finset.card_image_of_injective _ gboxVal_injective, himg, card_rSubspace hRm hRA hRB]

theorem card_subgroupFN {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {B : (ZMod 2)[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β) :
    subgroupCard (subgroupFN α β B) = 2 ^ (α + β - B.natDegree) := by
  have himg : (Finset.univ.filter (· ∈ subgroupFN α β B)).image gboxVal = frobNormSubspace α β B := by
    ext δ
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_frobNormSubspace_iff hbal hBm hBd, mem_subBox_iff, Prod.fst_zero, Prod.snd_zero, add_zero]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨⟨g.1.2, g.2.2⟩, hg⟩
    · rintro ⟨⟨h1, h2⟩, hB⟩; exact ⟨(⟨δ.1, h1⟩, ⟨δ.2, h2⟩), hB, rfl⟩
  unfold subgroupCard
  rw [← Finset.card_image_of_injective _ gboxVal_injective, himg, card_frobNormSubspace hbal hBm hBd]

/-- List of `3 * t` bin subgroups `Y_FN(B_0)^3 ++ ... ++ Y_FN(B_{t-1})^3`. -/
noncomputable def binSubgroupList (data : FibreSplitData) :
    List (AddSubgroup (GBox data.α data.β)) :=
  (List.finRange data.t).flatMap (fun r =>
    [subgroupFN data.α data.β (data.B r),
     subgroupFN data.α data.β (data.B r),
     subgroupFN data.α data.β (data.B r)])

theorem binSubgroupList_length (data : FibreSplitData) :
    (binSubgroupList data).length = 3 * data.t := by
  unfold binSubgroupList
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]
  ring

theorem binSubgroupList_getElem (data : FibreSplitData) (r : Fin data.t) (q : Fin 3) :
    (binSubgroupList data)[3 * r.1 + q.1]'(by rw [binSubgroupList_length]; omega) =
      subgroupFN data.α data.β (data.B r) := by
  unfold binSubgroupList
  have hgen : ∀ (l : List (Fin data.t)) (f : Fin data.t → AddSubgroup (GBox data.α data.β))
      (i : ℕ) (hi : i < l.length) (q : ℕ) (hq : q < 3),
      (l.flatMap (fun a => [f a, f a, f a]))[3 * i + q]'(by
        rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul]; omega) = f l[i] := by
    intro l f
    induction l with
    | nil => intro i hi; simp at hi
    | cons a l ih =>
      intro i hi q hq
      cases i with
      | zero =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, mul_zero, zero_add]
        interval_cases q <;> rfl
      | succ i' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have hidx : 3 * (i' + 1) + q = (3 * i' + q) + 3 := by omega
        have := ih i' (by simp at hi; omega) q hq
        simpa [hidx] using this
  have := hgen (List.finRange data.t) (fun r => subgroupFN data.α data.β (data.B r)) r.1
    (by simp [r.2]) q.1 q.2
  simpa using this

private theorem vdc_bin_vaporization_pt (data : FibreSplitData)
    {ds : List (GBox data.α data.β)}
    (hds : ds ∈ listProd (subgroupR data.α data.β data.R :: binSubgroupList data)) :
    let fBQ : GBox data.α data.β → ℝ := fun g =>
      (((∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) (data.x₀ + gboxVal g)) *
        chiProd data.compM data.compU data.Qstar (data.x₀ + gboxVal g) : ℤ) : ℝ)
    |(∑ g : GBox data.α data.β, deltaListR ds fBQ g) / (2 : ℝ) ^ data.mBox| ≤
      data.E_ind +
        |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
          (2 : ℝ) ^ data.mBox| := by
  intro fBQ
  set Ys := subgroupR data.α data.β data.R :: binSubgroupList data
  let fB : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ := fun x =>
    ∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) x
  let fQ : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ := chiProd data.compM data.compU data.Qstar
  have hdl_shift : ∀ (l : List (GBox data.α data.β)) (h : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ)
      (g : GBox data.α data.β),
      deltaListR l (fun u => (h (data.x₀ + gboxVal u) : ℝ)) g =
        (deltaList (l.map gboxVal) h (data.x₀ + gboxVal g) : ℝ) := by
    intro l; induction l with
    | nil => intro h g; rfl
    | cons d l ih =>
      intro h g; simp only [List.map_cons, deltaListR, deltaList_cons]
      have h1 : deltaOneR d (fun u => (h (data.x₀ + gboxVal u) : ℝ)) =
          fun u => (deltaOne (gboxVal d) h (data.x₀ + gboxVal u) : ℝ) := by
        ext u; dsimp only [deltaOneR, deltaOne]; rw [gboxVal_add, ← add_assoc]; push_cast; rfl
      rw [h1]; exact ih (deltaOne (gboxVal d) h) g
  have hsum_box : ∀ h : ((ZMod 2)[X] × (ZMod 2)[X]) → ℝ,
      (∑ g : GBox data.α data.β, h (data.x₀ + gboxVal g)) = ∑ x ∈ subBox data.α data.β data.x₀, h x := by
    intro h; unfold subBox; rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro p _ q _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hfBQ_eq : (∑ g : GBox data.α data.β, deltaListR ds fBQ g) =
      ∑ x ∈ subBox data.α data.β data.x₀,
        (deltaList (ds.map gboxVal) fB x : ℝ) * (deltaList (ds.map gboxVal) fQ x : ℝ) := by
    have h1 : ∀ g, deltaListR ds fBQ g =
        (deltaList (ds.map gboxVal) fB (data.x₀ + gboxVal g) : ℝ) *
          (deltaList (ds.map gboxVal) fQ (data.x₀ + gboxVal g) : ℝ) := fun g => by
      change deltaListR ds (fun u => ((fB (data.x₀ + gboxVal u) * fQ (data.x₀ + gboxVal u) : ℤ) : ℝ)) g = _
      rw [hdl_shift ds (fun x => fB x * fQ x) g, deltaList_mul]; push_cast; rfl
    simp_rw [h1]
    exact hsum_box (fun x => (deltaList (ds.map gboxVal) fB x : ℝ) * (deltaList (ds.map gboxVal) fQ x : ℝ))
  rw [hfBQ_eq]
  have hdiff_le : |(∑ x ∈ subBox data.α data.β data.x₀,
        (deltaList (ds.map gboxVal) fB x : ℝ) * (deltaList (ds.map gboxVal) fQ x : ℝ)) -
      (∑ x ∈ subBox data.α data.β data.x₀, (deltaList (ds.map gboxVal) fQ x : ℝ))| ≤
      (2 : ℝ) ^ data.mBox * data.E_ind := by
    rw [← Finset.sum_sub_distrib]
    have hQ1 : ∀ x, |(deltaList (ds.map gboxVal) fQ x : ℝ)| ≤ 1 := fun x => by
      have h1 : ∀ y, |fQ y| ≤ 1 := fun y => by
        unfold fQ chiProd; rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiP_le_one _ _ _ _)).trans_eq Finset.prod_const_one
      exact_mod_cast deltaList_abs_le_one (ds.map gboxVal) h1 x
    have htri : |∑ x ∈ subBox data.α data.β data.x₀,
        ((deltaList (ds.map gboxVal) fB x : ℝ) * (deltaList (ds.map gboxVal) fQ x : ℝ) -
          (deltaList (ds.map gboxVal) fQ x : ℝ))| ≤
        ∑ x ∈ subBox data.α data.β data.x₀,
          |(1 : ℝ) - ∏ r : Fin data.t,
            (deltaList (ds.map gboxVal) (chiProd data.compM data.compU (data.B r)) x : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
      have hfB_prod : (deltaList (ds.map gboxVal) fB x : ℝ) =
          ∏ r : Fin data.t, (deltaList (ds.map gboxVal) (chiProd data.compM data.compU (data.B r)) x : ℝ) := by
        unfold fB; rw [deltaList_finset_prod]; push_cast; rfl
      rw [hfB_prod, show (∏ r : Fin data.t, (deltaList (ds.map gboxVal) (chiProd data.compM data.compU (data.B r)) x : ℝ)) *
          (deltaList (ds.map gboxVal) fQ x : ℝ) - (deltaList (ds.map gboxVal) fQ x : ℝ) =
          -((1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxVal) (chiProd data.compM data.compU (data.B r)) x : ℝ)) *
            (deltaList (ds.map gboxVal) fQ x : ℝ) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hQ1 x) (abs_nonneg _)).trans_eq (mul_one _)
    have hlen_ds : ds.length = data.kSteps := by
      rw [mem_listProd_length hds]; simp [Ys, binSubgroupList_length, FibreSplitData.kSteps]
    have h3 : ∀ r : Fin data.t, ∃ (ds_other : List ((ZMod 2)[X] × (ZMod 2)[X]))
        (δ₁ δ₂ δ₃ : (ZMod 2)[X] × (ZMod 2)[X]),
        (ds.map gboxVal).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
        δ₁ ∈ frobNormSubspace data.α data.β (data.B r) ∧
        δ₂ ∈ frobNormSubspace data.α data.β (data.B r) ∧
        δ₃ ∈ frobNormSubspace data.α data.β (data.B r) := by
      intro r
      have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupList_length]
      have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
      have hmem_fn : ∀ q : Fin 3, gboxVal (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
          frobNormSubspace data.α data.β (data.B r) := fun q => by
        have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
        have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFN data.α data.β (data.B r) := by
          simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using binSubgroupList_getElem data r q
        rw [hYg] at hg
        exact (mem_frobNormSubspace_iff data.hbal (data.hBm r) (by have := data.hBdeg r; omega) _).mpr
          ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, hg⟩
      set L := ds.map gboxVal
      have hLlen : L.length = 3 * data.t + 1 := by simp [L, hlen_ds, FibreSplitData.kSteps]
      set i0 := 1 + 3 * r.1; set pre := L.take i0; set suf := L.drop (i0 + 3)
      have hsplit : L = pre ++ [L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega)] ++ suf := by
        have h0 := (List.take_append_drop i0 L).symm
        have h1 := List.drop_eq_getElem_cons (i := i0) (l := L) (by omega)
        have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := L) (by omega)
        have h3' := List.drop_eq_getElem_cons (i := i0 + 2) (l := L) (by omega)
        rw [h3'] at h2; rw [h2] at h1; rw [h1] at h0
        simp only [pre, suf, List.append_assoc] at h0 ⊢; exact h0
      refine ⟨pre ++ suf, L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega), ?_,
        by simpa [L, i0] using hmem_fn ⟨0, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨1, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨2, by omega⟩⟩
      conv_lhs => rw [hsplit, List.append_assoc]
      rw [List.append_assoc]
      exact List.Perm.append_left pre List.perm_append_comm
    have hl1 := lem_3step_cubic_annihilation_l1_multi data.hbal data.x₀ data.compM data.compU
      data.B data.hBm (fun r => by have := data.hBdeg r; omega) data.hB_U (ds.map gboxVal) h3
    rw [List.length_map, hlen_ds] at hl1
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ data.mBox := by positivity
    have hmul_l1 : (∑ x ∈ subBox data.α data.β data.x₀,
        |(1 : ℝ) - ∏ r : Fin data.t,
          (deltaList (ds.map gboxVal) (chiProd data.compM data.compU (data.B r)) x : ℝ)|) ≤
        (2 : ℝ) ^ data.mBox * data.E_ind := by
      have := mul_le_mul_of_nonneg_left hl1 h2m_pos.le
      change _ ≤ (2 : ℝ) ^ data.mBox * _ at this
      have hcancel : (2 : ℝ) ^ data.mBox * (1 / (2 : ℝ) ^ (data.α + data.β)) = 1 := by
        unfold FibreSplitData.mBox; field_simp
      rw [← mul_assoc, hcancel, one_mul] at this; exact this
    exact htri.trans hmul_l1
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ data.mBox := by positivity
  calc |(∑ x ∈ subBox data.α data.β data.x₀,
          (deltaList (ds.map gboxVal) fB x : ℝ) * (deltaList (ds.map gboxVal) fQ x : ℝ)) /
        (2 : ℝ) ^ data.mBox|
      ≤ |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal) fB x : ℝ) * (deltaList (ds.map gboxVal) fQ x : ℝ)) -
          (∑ x ∈ subBox data.α data.β data.x₀, (deltaList (ds.map gboxVal) fQ x : ℝ))| /
          (2 : ℝ) ^ data.mBox +
        |(∑ x ∈ subBox data.α data.β data.x₀, (deltaList (ds.map gboxVal) fQ x : ℝ)) /
          (2 : ℝ) ^ data.mBox| := by
        rw [abs_div, abs_div, abs_of_pos h2m_pos, ← add_div]
        exact div_le_div_of_nonneg_right (by
          simpa using abs_add_le
            ((∑ x ∈ subBox data.α data.β data.x₀,
              (deltaList (ds.map gboxVal) fB x : ℝ) * (deltaList (ds.map gboxVal) fQ x : ℝ)) -
              ∑ x ∈ subBox data.α data.β data.x₀, (deltaList (ds.map gboxVal) fQ x : ℝ))
            (∑ x ∈ subBox data.α data.β data.x₀, (deltaList (ds.map gboxVal) fQ x : ℝ))) h2m_pos.le
    _ ≤ data.E_ind + |(∑ x ∈ subBox data.α data.β data.x₀, (deltaList (ds.map gboxVal) fQ x : ℝ)) /
          (2 : ℝ) ^ data.mBox| := add_le_add (by rw [div_le_iff₀ h2m_pos, mul_comm]; exact hdiff_le) (le_refl _)

/-- Helper 1: Step-0 + `3t`-step subgroup CS + Lemma 1.1 vaporization of all `t` bins. -/
private theorem vdc_phase_vaporization_step (data : FibreSplitData) :
    let Ys := subgroupR data.α data.β data.R :: binSubgroupList data
    (|(subBoxSum data : ℝ)| / (2 : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBox data.α data.β data.x₀,
                (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
              (2 : ℝ) ^ data.mBox| := by
  intro Ys
  have hGcard : (Fintype.card (GBox data.α data.β) : ℝ) = (2 : ℝ) ^ data.mBox := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; exact_mod_cast rfl
  have hk_eq : (binSubgroupList data).length + 1 = data.kSteps := by rw [binSubgroupList_length]; rfl
  let gR : GBox data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxVal g) : ℝ)
  let fBQ : GBox data.α data.β → ℝ := fun g =>
    (((∏ r : Fin data.t, chiProd data.compM data.compU (data.B r) (data.x₀ + gboxVal g)) *
      chiProd data.compM data.compU data.Qstar (data.x₀ + gboxVal g) : ℤ) : ℝ)
  have hsum_eq : (subBoxSum data : ℝ) = ∑ g : GBox data.α data.β, gR g * fBQ g := by
    unfold subBoxSum subBox; rw [Finset.sum_image]
    · push_cast
      refine Finset.sum_congr rfl (fun g _ => ?_)
      have hadd : (data.x₀.1 + g.1.1, data.x₀.2 + g.2.1) = data.x₀ + gboxVal g := rfl
      rw [hadd]; dsimp only [gR, fBQ]; push_cast; ring
    · intro p _ q _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hgR_inv : ∀ g y, y ∈ subgroupR data.α data.β data.R → gR (g + y) = gR g := by
    intro g y ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩; dsimp only [gR]; congr 1
    have hxy : data.x₀ + gboxVal (g + y) = ((data.x₀ + gboxVal g).1 + data.R * t₁,
        (data.x₀ + gboxVal g).2 + data.R * t₂) := by ext <;> simp [gboxVal, ht₁, ht₂, add_assoc]
    rw [hxy, data.hfR_inv]
  have hCS := weightedIteratedSubgroupCS (subgroupR data.α data.β data.R) (binSubgroupList data)
    gR fBQ (fun g => by dsimp only [gR]; exact_mod_cast data.hfR_abs _) hgR_inv
  rw [← hsum_eq, hGcard, hk_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ data.mBox)] at hCS
  have hprod_one : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
    rw [card_listProd]
    have haux : ∀ Zs : List (AddSubgroup (GBox data.α data.β)),
        (Zs.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod = 1 := by
      intro Zs; induction Zs with
      | nil => simp
      | cons Z Zs ih =>
        simp only [List.map_cons, List.prod_cons]
        have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by exact_mod_cast subgroupCard_pos Z
        calc _ = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
              ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
                (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
          _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]
    exact haux Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  calc (|(subBoxSum data : ℝ)| / (2 : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind +
            |(∑ x ∈ subBox data.α data.β data.x₀,
                (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
              (2 : ℝ) ^ data.mBox|) :=
        hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds => vdc_bin_vaporization_pt data hds)) hprod_nn)
    _ = data.E_ind + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBox data.α data.β data.x₀,
                (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
              (2 : ℝ) ^ data.mBox| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1; rw [← mul_assoc, hprod_one, one_mul]

private theorem listProd_weight_mul_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
  rw [card_listProd]
  induction Ys with
  | nil => simp
  | cons Z Zs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by
      exact_mod_cast subgroupCard_pos Z
    calc (1 / (subgroupCard Z : ℝ) * (Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod) *
          ((subgroupCard Z : ℝ) * (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod)
        = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
          ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
            (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
      _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]

/-- Helper 2a: Divisibility stratum probability bound (`≤ data.divTerm`). -/
private theorem vdc_div_prob_bound (data : FibreSplitData) :
    let YQ := subgroupFN data.α data.β data.Qstar
    (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ),
        if δk ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal δk).2
        then (1 : ℝ) else 0) ≤ data.divTerm := by
  intro YQ
  have hYQ_card : (subgroupCard YQ : ℝ) = (2 : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    exact_mod_cast card_subgroupFN data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hsum_le : (∑ δk ∈ Finset.univ.filter (· ∈ YQ),
      if δk ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal δk).2
      then (1 : ℝ) else 0) ≤
      ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
        (((frobNormSubspace data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) := by
    calc _ ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
              if δk ≠ 0 ∧ P ∣ (gboxVal δk).2 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum (fun δk _ => ?_)
          by_cases h : δk ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal δk).2
          · rw [ite_eq_left h]
            obtain ⟨h0, P, hP, hPd⟩ := h
            have hle := Finset.single_le_sum
              (f := fun Q => if δk ≠ 0 ∧ Q ∣ (gboxVal δk).2 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hP
            simpa [h0, hPd] using hle
          · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      _ = ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
            (((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxVal δk).2)).card : ℝ) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun P _ => ?_)
          exact_mod_cast Finset.card_le_card_of_injOn gboxVal (fun δk hδk => by
            have hm := Finset.mem_filter.mp hδk
            have hQmem : gboxVal δk ∈ frobNormSubspace data.α data.β data.Qstar :=
              (mem_frobNormSubspace_iff data.hbal data.hQmon (le_of_lt data.hQdeg_lt) _).mpr
                ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, (Finset.mem_filter.mp hm.1).2⟩
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hQmem,
              fun h0 => hm.2.1 (gboxVal_injective h0), hm.2.2⟩))
            (fun a _ b _ h => gboxVal_injective h)
  calc _ ≤ (1 / (subgroupCard YQ : ℝ)) *
          ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
            (((frobNormSubspace data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, (2 : ℝ) ^ (-(data.j₀ : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun P hP => ?_)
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

private def isStabDegAt (data : FibreSplitData) (ds : List (GBox data.α data.β)) : Prop :=
  ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar,
    ∃ (hIrr : Irreducible P),
      let _ : Fact (Irreducible P) := ⟨hIrr⟩
      let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
      let _ : Fintype (AdjoinRoot P) :=
        Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
      iterSymmDiff ((ds.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P)) = ∅

private def isBadStabStep (data : FibreSplitData) (P : (ZMod 2)[X])
    (pre : List (GBox data.α data.β)) (y : GBox data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let _ : Fintype (AdjoinRoot P) :=
      Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
    let Sprev := iterSymmDiff ((pre.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P))
    Sprev.Nonempty ∧ poleCoord P (gboxVal y) ∈ poleStab Sprev

private theorem vdc_stab_fiber_bound (data : FibreSplitData)
    {P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : Fin (subgroupR data.α data.β data.R :: binSubgroupList data).length)
    (t : AdjoinRoot P) :
    let Ys := subgroupR data.α data.β data.R :: binSubgroupList data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => poleCoord P (gboxVal y) = t)).card : ℝ) ≤
      ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
        (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hPm := Char2Chowla.Part17a.monic_of_ne_zero hPr.ne_zero
  have hPQ : P ∣ data.Qstar := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr data.hQmon.ne_zero).mpr
    (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  obtain ⟨tpoly, rfl⟩ : ∃ tp : (ZMod 2)[X], t = AdjoinRoot.mk P tp :=
    AdjoinRoot.induction_on P t (fun tp => ⟨tp, rfl⟩)
  have hdvd_of_eq : ∀ y : GBox data.α data.β, poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly →
      P ∣ frobNormMap (gboxVal y) - tpoly ^ 2 := fun y heq => by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoord_sq P (gboxVal y), heq, sub_self]
  have h2P_le : (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (2 : ℝ) ^ (-(data.j₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hPj0)
  rcases j with ⟨jval, hjlt⟩
  cases jval with
  | zero =>
    have hcprRP : IsCoprime data.R P := by
      obtain ⟨q, hq⟩ := hPQ
      have hcop := data.hcopRQ
      rw [hq] at hcop
      exact IsCoprime.of_mul_right_left hcop
    have hcardY : (subgroupCard (Ys[0]) : ℝ) = (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      exact_mod_cast card_subgroupR data.hRm data.hRdegA data.hRdegB
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
        2 ^ (data.mBox - 2 * data.R.natDegree) / 2 ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
          ((rSubspace data.α data.β data.R).filter (fun δ => P ∣ frobNormMap δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxVal (fun y hy => ?_) (fun a _ b _ h => gboxVal_injective h)
        have hm := Finset.mem_filter.mp hy
        obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp hm.1).2
        have ham : a ∈ Polynomial.degreeLT (ZMod 2) (data.α - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases ha0 : a = 0
          · rw [ha0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.1.2
            rw [ha, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero ha0),
              Polynomial.natDegree_mul data.hRm.ne_zero ha0] at hlt
            have hnat : data.R.natDegree + a.natDegree < data.α := WithBot.coe_lt_coe.mp hlt
            have hsub : a.natDegree < data.α - data.R.natDegree := by omega
            rw [Polynomial.degree_eq_natDegree ha0]; exact WithBot.coe_lt_coe.mpr hsub
        have hbm : b ∈ Polynomial.degreeLT (ZMod 2) (data.β - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases hb0 : b = 0
          · rw [hb0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.2.2
            rw [hb, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero hb0),
              Polynomial.natDegree_mul data.hRm.ne_zero hb0] at hlt
            have hnat : data.R.natDegree + b.natDegree < data.β := WithBot.coe_lt_coe.mp hlt
            have hsub : b.natDegree < data.β - data.R.natDegree := by omega
            rw [Polynomial.degree_eq_natDegree hb0]; exact WithBot.coe_lt_coe.mpr hsub
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(⟨a, ham⟩, ⟨b, hbm⟩), Finset.mem_univ _, Prod.ext ha.symm hb.symm⟩, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_rSubspace_congr_le data.hbal data.hRm hPm hcprRP data.hRdegA data.hRdegB tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (2 : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((2 ^ (data.mBox - 2 * data.R.natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (2 : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ (data.mBox - 2 * data.R.natDegree)) (2 ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
          ((2 ^ (data.mBox - 2 * data.R.natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) *
        (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) = 1 := by
      have hsub : (-(↑data.mBox - 2 * ↑data.R.natDegree : ℤ)) = -((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ) := by
        have := data.hRdegA; have := data.hRdegB; unfold FibreSplitData.mBox; omega
      rw [hsub, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (2 : ℝ) ^ P.natDegree =
        (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      rw [_root_.zpow_neg, zpow_natCast]; ring
    have hmb_nn := data.maxBinInv_nonneg
    nlinarith [h2P_le, h1eq, hdiv_eq, show (0 : ℝ) ≤ (2 : ℝ) ^ (data.mBox - 2 * data.R.natDegree) by positivity]
  | succ j' =>
    have hj'lt : j' < 3 * data.t := by
      have hlen : (subgroupR data.α data.β data.R :: binSubgroupList data).length = 3 * data.t + 1 := by
        simp [binSubgroupList_length]
      omega
    set r : Fin data.t := ⟨j' / 3, by omega⟩; set q : Fin 3 := ⟨j' % 3, Nat.mod_lt _ (by decide)⟩
    have hYeq : Ys[j' + 1] = subgroupFN data.α data.β (data.B r) := by
      have hidx : 3 * r.1 + q.1 = j' := Nat.div_add_mod j' 3
      simpa [Ys, hidx] using binSubgroupList_getElem data r q
    have hBd : (data.B r).natDegree ≤ data.mBox := by have := data.hBdeg r; unfold FibreSplitData.mBox; omega
    have hcardY : (subgroupCard (Ys[j' + 1]) : ℝ) = (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      rw [hYeq]; exact_mod_cast card_subgroupFN data.hbal (data.hBm r) hBd
    have hcprBP : IsCoprime (data.B r) P := by
      obtain ⟨q', hq'⟩ := hPQ
      have hcop := data.hcopBQ r
      rw [hq'] at hcop
      exact IsCoprime.of_mul_right_left hcop
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
        2 ^ (data.mBox - (data.B r).natDegree) / 2 ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card ≤
          ((frobNormSubspace data.α data.β (data.B r)).filter (fun δ => P ∣ frobNormMap δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxVal (fun y hy => ?_) (fun a _ b _ h => gboxVal_injective h)
        have hm := Finset.mem_filter.mp hy
        have hBmem : y ∈ subgroupFN data.α data.β (data.B r) := by rw [← hYeq]; exact (Finset.mem_filter.mp hm.1).2
        have hfmem : gboxVal y ∈ frobNormSubspace data.α data.β (data.B r) :=
          (mem_frobNormSubspace_iff data.hbal (data.hBm r) hBd _).mpr
            ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, hBmem⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfmem, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_frobNorm_congr_le data.hbal (data.hBm r) hPm hcprBP hBd tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) / (2 : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((2 ^ (data.mBox - (data.B r).natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) / (2 : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (2 ^ (data.mBox - (data.B r).natDegree)) (2 ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => poleCoord P (gboxVal y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
          ((2 ^ (data.mBox - (data.B r).natDegree) / 2 ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (2 : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) *
        (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) = 1 := by
      have hsub : (-(↑data.mBox - ↑(data.B r).natDegree : ℤ)) = -((data.mBox - (data.B r).natDegree : ℕ) : ℤ) := by omega
      rw [hsub, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) / (2 : ℝ) ^ P.natDegree =
        (2 : ℝ) ^ (-(P.natDegree : ℤ)) * (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      rw [_root_.zpow_neg, zpow_natCast]; ring
    have hle_max := data.le_maxBinInv r
    have hRnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) := by positivity
    nlinarith [h2P_le, h1eq, hdiv_eq, hle_max, hRnn,
      show (0 : ℝ) ≤ (2 : ℝ) ^ (data.mBox - (data.B r).natDegree) by positivity]

/-- Helper 2b-1: Single-step `(P, j)` stabilizer hitting count inside `Ys[j]` with abstract instances. -/
private theorem vdc_stab_single_step_bound_aux (data : FibreSplitData)
    {P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : Fin (subgroupR data.α data.β data.R :: binSubgroupList data).length)
    (pre : List (GBox data.α data.β)) (hpre : pre.length = j.1) :
    let Ys := subgroupR data.α data.β data.R :: binSubgroupList data
    let Sprev := iterSymmDiff ((pre.map gboxVal).map (poleCoord P)) (poleSet P (data.compU P))
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter
        (fun y => Sprev.Nonempty ∧ poleCoord P (gboxVal y) ∈ poleStab Sprev)).card : ℝ) ≤
      (2 : ℝ) ^ j.1 * (data.L : ℝ) *
        ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
          (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
        (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys Sprev
  set Yj : Finset (GBox data.α data.β) := Finset.univ.filter (· ∈ Ys[j.1])
  by_cases hne : Sprev.Nonempty
  · have hstab_card : (poleStab Sprev).card ≤ 2 ^ j.1 * data.L := by
      calc (poleStab Sprev).card ≤ Sprev.card := card_poleStab_le hne
        _ ≤ 2 ^ ((pre.map gboxVal).map (poleCoord P)).length * (poleSet P (data.compU P)).card := card_iterSymmDiff_le _ _
        _ ≤ 2 ^ j.1 * data.L := by
            rw [List.length_map, List.length_map, hpre]
            exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
    have hunion : (Yj.filter (fun y => Sprev.Nonempty ∧ poleCoord P (gboxVal y) ∈ poleStab Sprev)).card ≤
        ∑ t ∈ poleStab Sprev, (Yj.filter (fun y => poleCoord P (gboxVal y) = t)).card := by
      refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
      have hm := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨poleCoord P (gboxVal y), hm.2.2, Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
    have hsumR : ((Yj.filter (fun y => Sprev.Nonempty ∧ poleCoord P (gboxVal y) ∈ poleStab Sprev)).card : ℝ) ≤
        ∑ t ∈ poleStab Sprev, ((Yj.filter (fun y => poleCoord P (gboxVal y) = t)).card : ℝ) :=
      (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
    set B := ((2 : ℝ) ^ (-(data.j₀ : ℤ)) + (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ)
    have hBnn : 0 ≤ B := mul_nonneg (by have := data.maxBinInv_nonneg; positivity) (Nat.cast_nonneg _)
    calc _ ≤ ∑ _t ∈ poleStab Sprev, B := hsumR.trans (Finset.sum_le_sum (fun t _ => vdc_stab_fiber_bound data hP j t))
      _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ j.1 * (data.L : ℝ)) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hstab_card) hBnn
      _ = _ := by dsimp only [B]; ring
  · have hemp : Yj.filter (fun y => Sprev.Nonempty ∧ poleCoord P (gboxVal y) ∈ poleStab Sprev) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (Finset.mem_filter.mp hy).2.1
    rw [hemp, Finset.card_empty, Nat.cast_zero]; have := data.maxBinInv_nonneg; positivity

/-- Helper 2b-2: Single-step `(P, j)` stabilizer hitting count for `isBadStabStep`. -/
private theorem vdc_stab_single_step_bound (data : FibreSplitData)
    {P : (ZMod 2)[X]} (hP : P ∈ Char2Chowla.Part17a.irredSupp data.Qstar)
    (j : Fin (subgroupR data.α data.β data.R :: binSubgroupList data).length)
    (pre : List (GBox data.α data.β)) (hpre : pre.length = j.1) :
    let Ys := subgroupR data.α data.β data.R :: binSubgroupList data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => isBadStabStep data P pre y)).card : ℝ) ≤
      (2 : ℝ) ^ j.1 * (data.L : ℝ) *
        ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
          (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
        (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hIrr : Irreducible P := (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).irreducible
  let : Fact (Irreducible P) := ⟨hIrr⟩
  let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let : Fintype (AdjoinRoot P) :=
    Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
  refine (Nat.cast_le.mpr (Finset.card_le_card (fun y hy => by
    have hm := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2 hIrr⟩))).trans
    (vdc_stab_single_step_bound_aux data hP j pre hpre)

private theorem listProd_union_prob_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {α : Type*} [DecidableEq α] (Ys : List (AddSubgroup G)) (S : Finset α)
    (FullBad : List G → Prop) (StepBad : α → List G → G → Prop) (bound : α → Fin Ys.length → ℝ)
    (hpt : ∀ ds ∈ listProd Ys, (if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0)
    (hstep : ∀ P ∈ S, ∀ j : Fin Ys.length, ∀ pre : List G, pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => StepBad P pre y)).card : ℝ) ≤
        bound P j * (subgroupCard (Ys[j.1]) : ℝ)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j := by
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hunion : (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
    calc _ ≤ ∑ ds ∈ listProd Ys, ∑ P ∈ S, ∑ j : Fin Ys.length,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ P ∈ S, ∑ j : Fin Ys.length, ∑ ds ∈ listProd Ys,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun P _ => Finset.sum_congr rfl (fun j _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]))
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ P ∈ S, ∑ j : Fin Ys.length,
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) :=
        mul_le_mul_of_nonneg_left hunion hprod_nn
    _ = ∑ P ∈ S, ∑ j : Fin Ys.length,
          (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j :=
        Finset.sum_le_sum (fun P hP => Finset.sum_le_sum (fun j _ =>
          listProd_prefix_prob_le Ys j.1 j.2 (StepBad P) (bound P j) (hstep P hP j)))

/-- Helper 2c-1: Pointwise union bound for stabilizer degeneracy. -/
private theorem vdc_stab_union_pt (data : FibreSplitData)
    {ds : List (GBox data.α data.β)}
    (hds : ds ∈ listProd (subgroupR data.α data.β data.R :: binSubgroupList data)) :
    let Ys := subgroupR data.α data.β data.R :: binSubgroupList data
    (if isStabDegAt data ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, isBadStabStep data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
  intro Ys
  by_cases hst : isStabDegAt data ds
  · rw [ite_eq_left hst]
    obtain ⟨P, hP, hIrr, hemp⟩ := hst
    let : Fact (Irreducible P) := ⟨hIrr⟩
    let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let : Fintype (AdjoinRoot P) :=
      Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
    have hUne : (poleSet P (data.compU P)).Nonempty :=
      Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
    obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty _ hUne hemp
    have hlen_ds : ds.length = Ys.length := mem_listProd_length hds
    have hjlt : j.1 < Ys.length := by have := j.2; simp [hlen_ds] at this; exact this
    have hj_ok : ∃ h : j.1 < ds.length, isBadStabStep data P (ds.take j.1) ds[j.1] := by
      refine ⟨by omega, fun _ => ?_⟩
      have h1 : (((ds.map gboxVal).map (poleCoord P)).take j.1) =
          ((ds.take j.1).map gboxVal).map (poleCoord P) := by rw [List.map_take, List.map_take]
      have h2 : ((ds.map gboxVal).map (poleCoord P))[j.1] = poleCoord P (gboxVal ds[j.1]) := by simp
      rw [h1] at hjne hjmem; rw [h2] at hjmem; exact ⟨hjne, hjmem⟩
    have hle1 : (1 : ℝ) ≤ ∑ i : Fin Ys.length,
        if ∃ h : i.1 < ds.length, isBadStabStep data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0 := by
      have hterm := Finset.single_le_sum (f := fun i : Fin Ys.length =>
        if ∃ h : i.1 < ds.length, isBadStabStep data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨j.1, hjlt⟩ : Fin Ys.length))
      rwa [ite_eq_left hj_ok] at hterm
    exact hle1.trans (Finset.single_le_sum (f := fun Q => ∑ i : Fin Ys.length,
        if ∃ h : i.1 < ds.length, isBadStabStep data Q (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hP)
  · rw [ite_eq_right hst]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))

/-- Helper 2c-2: Full stabilizer stratum probability bound (`≤ data.stabTerm`). -/
private theorem vdc_stab_prob_bound (data : FibreSplitData) :
    let Ys := subgroupR data.α data.β data.R :: binSubgroupList data
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStabDegAt data ds then (1 : ℝ) else 0) ≤ data.stabTerm := by
  intro Ys
  have hmain := listProd_union_prob_le Ys (Char2Chowla.Part17a.irredSupp data.Qstar)
    (isStabDegAt data) (isBadStabStep data)
    (fun _ j => (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((2 : ℝ) ^ (-(data.j₀ : ℤ)) + (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))
    (fun ds hds => vdc_stab_union_pt data hds)
    (fun P hP j pre hpre => vdc_stab_single_step_bound data hP j pre hpre)
  have hgeom : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) ≤ (2 : ℝ) ^ data.kSteps := by
    have hlen : Ys.length = data.kSteps := by simp [Ys, binSubgroupList_length, FibreSplitData.kSteps]
    have hsum : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) = (2 : ℝ) ^ Ys.length - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => (2 : ℝ) ^ n)]
      have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) Ys.length; linarith
    rw [hsum, hlen]; linarith
  have hnn : 0 ≤ (data.L : ℝ) * ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
      (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) :=
    mul_nonneg (Nat.cast_nonneg _) (by have := data.maxBinInv_nonneg; positivity)
  have hsum_j : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
        (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) =
      (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) * ((data.L : ℝ) *
        ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
          (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine hmain.trans ?_
  simp_rw [hsum_j, Finset.sum_const, nsmul_eq_mul]
  unfold FibreSplitData.stabTerm FibreSplitData.omegaStar
  calc _ ≤ ((Char2Chowla.Part17a.irredSupp data.Qstar).card : ℝ) *
        ((2 : ℝ) ^ data.kSteps * ((data.L : ℝ) * ((2 : ℝ) ^ (-(data.j₀ : ℤ)) +
          (2 : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hnn) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem vdc_final_strata_pt (data : FibreSplitData)
    {ds : List (GBox data.α data.β)}
    (hds : ds ∈ listProd (subgroupR data.α data.β data.R :: binSubgroupList data))
    {δk : GBox data.α data.β} (hδk : δk ∈ Finset.univ.filter (· ∈ subgroupFN data.α data.β data.Qstar)) :
    let isDivDeg : GBox data.α data.β → Prop := fun d =>
      d ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal d).2
    |(∑ x ∈ subBox data.α data.β data.x₀,
        (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
      (2 : ℝ) ^ data.mBox| ≤
      (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
        (if isStabDegAt data ds then (1 : ℝ) else 0) + data.walshTerm := by
  intro isDivDeg
  set Ys := subgroupR data.α data.β data.R :: binSubgroupList data
  have htriv : |(∑ x ∈ subBox data.α data.β data.x₀,
      (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
      (2 : ℝ) ^ data.mBox| ≤ 1 := by
    have h2m : (0 : ℝ) < (2 : ℝ) ^ data.mBox := by positivity
    rw [abs_div, abs_of_pos h2m, div_le_one h2m]
    calc _ ≤ ∑ _x ∈ subBox data.α data.β data.x₀, (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by
            have h1 : ∀ y, |chiProd data.compM data.compU data.Qstar y| ≤ 1 := fun y => by
              unfold chiProd; rw [Finset.abs_prod]
              exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiP_le_one _ _ _ _)).trans_eq Finset.prod_const_one
            exact_mod_cast deltaList_abs_le_one _ h1 x))
      _ = (2 : ℝ) ^ data.mBox := by simp [card_subBox, FibreSplitData.mBox]
  have hw_nn : 0 ≤ data.walshTerm := by unfold FibreSplitData.walshTerm; positivity
  by_cases h0 : δk = 0
  · rw [ite_eq_left h0]
    have h1 : 0 ≤ if isDivDeg δk then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have h2 : 0 ≤ if isStabDegAt data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  · by_cases hdiv : isDivDeg δk
    · rw [ite_eq_left hdiv, ite_eq_right h0]
      have h2 : 0 ≤ if isStabDegAt data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hst : isStabDegAt data ds
      · rw [ite_eq_left hst, ite_eq_right h0, ite_eq_right hdiv]
        linarith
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
        have hlen_ds : (ds.map gboxVal).length = data.kSteps := by
          rw [List.length_map, mem_listProd_length hds]; simp [Ys, binSubgroupList_length, FibreSplitData.kSteps]
        have hb := abs_subBox_delta_chiProd_le data.x₀ data.compM data.compU
          data.hQmon data.hQsqf data.hQdeg1 data.hQdegA data.hQdegB (ds.map gboxVal) (gboxVal δk) hku hgood
        rw [hlen_ds] at hb
        have h2m : (0 : ℝ) < (2 : ℝ) ^ data.mBox := by positivity
        have hbr : |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
          (2 : ℝ) ^ data.mBox| ≤ data.walshTerm := by
          rw [abs_div, abs_of_pos h2m, div_le_iff₀ h2m]
          have hb' : |∑ x ∈ subBox data.α data.β data.x₀,
              (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)| ≤
              ((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar * (2 : ℝ) ^ data.Qstar.natDegree := by
            rw [← Int.cast_sum, ← Int.cast_abs]; exact_mod_cast hb
          refine hb'.trans_eq ?_; unfold FibreSplitData.walshTerm FibreSplitData.mBox
          have hle : data.Qstar.natDegree ≤ data.α + data.β := le_of_lt data.hQdeg_lt
          have hsub_int : (-(↑(data.α + data.β) - ↑data.Qstar.natDegree : ℤ)) =
              -((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ) := by omega
          have hpow : (2 : ℝ) ^ (-((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ)) *
              (2 : ℝ) ^ (data.α + data.β) = (2 : ℝ) ^ data.Qstar.natDegree := by
            rw [_root_.zpow_neg, zpow_natCast, show (2 : ℝ) ^ (data.α + data.β) =
              (2 : ℝ) ^ (data.α + data.β - data.Qstar.natDegree) * (2 : ℝ) ^ data.Qstar.natDegree by
                rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp
          rw [hsub_int]; linear_combination (((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar) * hpow.symm
        rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]
        linarith

/-- Helper 2d: Final `Y_FN(Q_*)` Cauchy–Schwarz + 3-stratum assembly. -/
private theorem vdc_final_Qstar_and_strata (data : FibreSplitData) :
    let Ys := subgroupR data.α data.β data.R :: binSubgroupList data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
          (2 : ℝ) ^ data.mBox|) ^ 2 ≤
      data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
  intro Ys
  set YQ := subgroupFN data.α data.β data.Qstar
  have hYQ_card : (subgroupCard YQ : ℝ) = (2 : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    exact_mod_cast card_subgroupFN data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQ_card_filt : ((Finset.univ.filter (· ∈ YQ)).card : ℝ) = (subgroupCard YQ : ℝ) := rfl
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hGcard : (Fintype.card (GBox data.α data.β) : ℝ) = (2 : ℝ) ^ data.mBox := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; exact_mod_cast rfl
  have hprod_one := listProd_weight_mul_card Ys
  have hLP_ne : (listProd Ys).Nonempty := Finset.card_pos.mp (by
    by_contra hle; push Not at hle
    have h0 : ((listProd Ys).card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hle
    rw [h0, mul_zero] at hprod_one; norm_num at hprod_one)
  have hLP_pos : (0 : ℝ) < ((listProd Ys).card : ℝ) := by exact_mod_cast hLP_ne.card_pos
  have hprod_eq_inv : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod =
      1 / ((listProd Ys).card : ℝ) := by rw [eq_div_iff hLP_pos.ne']; exact hprod_one
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod := by rw [hprod_eq_inv]; positivity
  have hsum_box : ∀ h : ((ZMod 2)[X] × (ZMod 2)[X]) → ℝ,
      (∑ g : GBox data.α data.β, h (data.x₀ + gboxVal g)) = ∑ x ∈ subBox data.α data.β data.x₀, h x := by
    intro h; unfold subBox; rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro p _ q _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hsq_le : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBox data.α data.β data.x₀,
            (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
          (2 : ℝ) ^ data.mBox|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ x ∈ subBox data.α data.β data.x₀,
                (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
              (2 : ℝ) ^ data.mBox| := by
    have hjen := avg_pow_two_pow_le (listProd Ys) hLP_ne (fun ds =>
      |(∑ x ∈ subBox data.α data.β data.x₀,
          (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ)) /
        (2 : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds _ => ?_)) (by positivity)
    let fds : GBox data.α data.β → ℝ := fun g =>
      (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) (data.x₀ + gboxVal g) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    have hlhs : (∑ g : GBox data.α data.β, fds g) = ∑ x ∈ subBox data.α data.β data.x₀,
        (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ) :=
      hsum_box (fun x => (deltaList (ds.map gboxVal) (chiProd data.compM data.compU data.Qstar) x : ℝ))
    rw [hlhs] at hcs1
    refine hcs1.trans_eq ?_; congr 1
    refine Finset.sum_congr rfl (fun δk _ => ?_); congr 2
    have heq_in : ∀ g, deltaOneR δk fds g =
        (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar)
          (data.x₀ + gboxVal g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]; rw [deltaList_append, deltaList_cons, deltaList_nil]
      unfold deltaOne; rw [gboxVal_add, ← add_assoc]; push_cast; rfl
    simp_rw [heq_in]
    exact hsum_box (fun x =>
      (deltaList (ds.map gboxVal ++ [gboxVal δk]) (chiProd data.compM data.compU data.Qstar) x : ℝ))
  let isDivDeg : GBox data.α data.β → Prop := fun δk =>
    δk ≠ 0 ∧ ∃ P ∈ Char2Chowla.Part17a.irredSupp data.Qstar, P ∣ (gboxVal δk).2
  have hdiag : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤ data.diagTerm := by
    have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]; unfold FibreSplitData.diagTerm
    have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold FibreSplitData.mBox at *; omega
    rw [hsub, _root_.zpow_neg, zpow_natCast, one_div]
  have hdiv_b := vdc_div_prob_bound data
  have hstab_b := vdc_stab_prob_bound data
  have havg_const : ∀ c : ℝ, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hYQ_card_filt]; field_simp [hYQpos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
            ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
              ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
                (if isStabDegAt data ds then (1 : ℝ) else 0) + data.walshTerm) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk => vdc_final_strata_pt data hds hδk)) (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (∑ ds ∈ listProd Ys, if isStabDegAt data ds then (1 : ℝ) else 0) + data.walshTerm := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
        simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by linarith

/-- **Theorem 1.3 (`prop:multifibre-vdc`)**: Multi-Fibre Frobenius-Norm van der Corput Inequality. -/
theorem prop_multifibre_vdc (data : FibreSplitData) :
    (|(subBoxSum data : ℝ)| / (2 : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  have h1 := vdc_phase_vaporization_step data
  have h2 := vdc_final_Qstar_and_strata data
  exact h1.trans (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le h2))

end Char2Chowla.Part24b1
