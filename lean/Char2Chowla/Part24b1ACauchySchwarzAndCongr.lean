/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part21a1RestrictedBoxAndCompletion
import Char2Chowla.Part24a1CubicAnnihilation
import Char2Chowla.Part24a2GenKPlusOneWalsh

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24b1: Multi-Fibre Frobenius-Norm van der Corput Inequality (Wave 130-B Theorem 1.3)

This module formalizes:
1. Abstract `k`-fold relative-Gowers subgroup Cauchy–Schwarz (`iteratedSubgroupCS`), weighted
   Step-0 elimination (`weightedSubgroupCS_step`), and prefix-conditioned probability bounds
   on `listProd` (`listProd_prefix_prob_le`).
2. Exact congruence bounds in `Y_FN(B)` (`card_frobNorm_congr_le`) and `Y_0(R)`
   (`card_rSubspace_congr_le`), plus exact zero-loss divisibility in `Y_FN(Q_*)`
   (`card_frobNorm_dvd_snd_le`).
3. Injective Fourier completion on `subBox α β x₀` modulo `Q_*` (`abs_subBox_delta_chiProd_le`).
4. **Theorem 1.3 (`prop_multifibre_vdc`)**: the Multi-Fibre Frobenius-Norm van der Corput
   Inequality vaporizing `t` non-target bins `B_0, ..., B_{t-1}` (3 shifts each) plus a final
   `Y_FN(Q_*)` step.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part24b1A

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open scoped Classical

/-- Cardinality of a subgroup Y ≤ G via Finset.filter (avoids Fintype ↥Y instance search). -/
noncomputable def subgroupCard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : ℕ :=
  (Finset.univ.filter (· ∈ Y)).card

theorem subgroupCard_pos {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : 0 < subgroupCard Y :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y.zero_mem⟩⟩

theorem subgroupCard_eq_fintype_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : subgroupCard Y = Fintype.card Y := by
  unfold subgroupCard; rw [← Fintype.card_subtype]

/-! ## §1. Abstract `k`-Fold Relative-Gowers Subgroup Cauchy–Schwarz -/

/-- Real-valued one-step multiplicative difference `(Δ_δ f)(x) = f(x) · f(x + δ)`. -/
def deltaOneR {G : Type*} [Add G] (δ : G) (f : G → ℝ) (x : G) : ℝ :=
  f x * f (x + δ)

/-- Real-valued iterated multiplicative finite difference along `ds`. -/
def deltaListR {G : Type*} [Add G] : List G → (G → ℝ) → (G → ℝ)
  | [], f => f
  | δ :: ds, f => deltaListR ds (deltaOneR δ f)

theorem deltaListR_intCast {G : Type*} [Add G] (ds : List G) (f : G → ℤ) (x : G) :
    deltaListR ds (fun y => (f y : ℝ)) x = (deltaList ds f x : ℝ) := by
  induction ds generalizing f with
  | nil => rfl
  | cons δ ds ih =>
    simp only [deltaListR, deltaList_cons]
    have hfun : deltaOneR δ (fun y => (f y : ℝ)) = fun y => (deltaOne δ f y : ℝ) := by
      ext y; simp [deltaOneR, deltaOne]
    rw [hfun, ih]

/-- Cartesian list-product of a list of finite subgroups `Ys` of a finite group `G`. -/
noncomputable def listProd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    List (AddSubgroup G) → Finset (List G)
  | [] => {[]}
  | Y :: Ys => (Finset.univ.filter (· ∈ Y)).biUnion (fun y => (listProd Ys).image (y :: ·))

theorem sum_listProd_cons {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) (Ys : List (AddSubgroup G)) (F : List G → ℝ) :
    (∑ δ ∈ listProd (Y :: Ys), F δ) =
      ∑ y ∈ Finset.univ.filter (· ∈ Y), ∑ δ ∈ listProd Ys, F (y :: δ) := by
  conv_lhs => unfold listProd
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_image (fun a _ b _ h => (List.cons.inj h).2)]
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
    exact hne (List.cons.inj h2').1.symm

theorem card_listProd {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
    ((listProd Ys).card : ℝ) = (Ys.map (fun Y => (subgroupCard Y : ℝ))).prod := by
  induction Ys with
  | nil => simp [listProd]
  | cons Y Ys ih =>
    have h1 : ((listProd (Y :: Ys)).card : ℝ) = ∑ _δ ∈ listProd (Y :: Ys), (1 : ℝ) := by simp
    rw [h1, sum_listProd_cons]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, List.map_cons, List.prod_cons]
    rw [← ih]; rfl

theorem mem_listProd_length {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Ys : List (AddSubgroup G)} {ds : List G} (hds : ds ∈ listProd Ys) :
    ds.length = Ys.length := by
  induction Ys generalizing ds with
  | nil => simp [listProd] at hds; simp [hds]
  | cons Y Ys ih =>
    unfold listProd at hds
    obtain ⟨y, _, hmem⟩ := Finset.mem_biUnion.mp hds
    obtain ⟨tail, htail, rfl⟩ := Finset.mem_image.mp hmem
    simp [ih htail]

theorem mem_listProd_getElem {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {Ys : List (AddSubgroup G)} {ds : List G} (hds : ds ∈ listProd Ys)
    (j : ℕ) (hj : j < Ys.length) :
    ds[j]'(by rw [mem_listProd_length hds]; exact hj) ∈ Ys[j] := by
  induction Ys generalizing ds j with
  | nil => simp at hj
  | cons Y Ys ih =>
    unfold listProd at hds
    obtain ⟨y, hy, hmem⟩ := Finset.mem_biUnion.mp hds
    obtain ⟨tail, htail, rfl⟩ := Finset.mem_image.mp hmem
    cases j with
    | zero => exact (Finset.mem_filter.mp hy).2
    | succ j' => exact ih htail j' (by simp at hj; omega)

/-- Prefix-conditioned probability bound on `listProd Ys`. -/
theorem listProd_prefix_prob_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) (j : ℕ) (hj : j < Ys.length)
    (Bad : List G → G → Prop) (p : ℝ)
    (hstep : ∀ pre : List G, pre.length = j →
      (((Finset.univ.filter (· ∈ Ys[j])).filter (fun y => Bad pre y)).card : ℝ) ≤
        p * (subgroupCard (Ys[j]) : ℝ)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (((listProd Ys).filter (fun ds => ∃ h : j < ds.length, Bad (ds.take j) ds[j])).card : ℝ) ≤ p := by
  have hprod_pos : ∀ Zs : List (AddSubgroup G),
      (Zs.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Zs).card : ℝ) = 1 := by
    intro Zs
    rw [card_listProd]
    induction Zs with
    | nil => simp
    | cons Z Zs ih =>
      simp only [List.map_cons, List.prod_cons]
      have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by exact_mod_cast subgroupCard_pos Z
      calc (1 / (subgroupCard Z : ℝ) * (Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod) *
            ((subgroupCard Z : ℝ) * (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod)
          = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
            ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
              (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
        _ = 1 * 1 := by rw [one_div_mul_cancel hZ.ne', ih]
        _ = 1 := one_mul 1
  induction Ys generalizing j Bad with
  | nil => simp at hj
  | cons Y Ys ih =>
    have hYpos : (0 : ℝ) < (subgroupCard Y : ℝ) := by exact_mod_cast subgroupCard_pos Y
    have hcard_as_sum : (((listProd (Y :: Ys)).filter
        (fun ds => ∃ h : j < ds.length, Bad (ds.take j) ds[j])).card : ℝ) =
        ∑ ds ∈ listProd (Y :: Ys),
          if ∃ h : j < ds.length, Bad (ds.take j) ds[j] then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_as_sum, sum_listProd_cons]
    simp only [List.map_cons, List.prod_cons]
    cases j with
    | zero =>
      have hrew : ∀ (y : G) (tail : List G),
          (if ∃ h : 0 < (y :: tail).length, Bad ((y :: tail).take 0) (y :: tail)[0] then (1 : ℝ) else 0) =
            if Bad [] y then 1 else 0 := fun y tail => by
        by_cases h : Bad [] y
        · rw [ite_eq_left ⟨Nat.zero_lt_succ _, h⟩, ite_eq_left h]
        · rw [ite_eq_right (fun ⟨_, h'⟩ => h h'), ite_eq_right h]
      simp_rw [hrew, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [mul_comm ((listProd Ys).card : ℝ)]
      have hsum_y : (∑ y ∈ Finset.univ.filter (· ∈ Y), if Bad [] y then (1 : ℝ) else 0) =
          (((Finset.univ.filter (· ∈ Y)).filter (fun y => Bad [] y)).card : ℝ) := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_y]
      have hst := hstep [] rfl
      simp only [List.getElem_cons_zero] at hst
      calc (1 / (subgroupCard Y : ℝ) * (Ys.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod) *
            ((((Finset.univ.filter (· ∈ Y)).filter (fun y => Bad [] y)).card : ℝ) *
              ((listProd Ys).card : ℝ))
          = (1 / (subgroupCard Y : ℝ)) *
            (((Finset.univ.filter (· ∈ Y)).filter (fun y => Bad [] y)).card : ℝ) *
            ((Ys.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod * ((listProd Ys).card : ℝ)) := by ring
        _ = (1 / (subgroupCard Y : ℝ)) *
            (((Finset.univ.filter (· ∈ Y)).filter (fun y => Bad [] y)).card : ℝ) := by
            rw [hprod_pos Ys, mul_one]
        _ ≤ (1 / (subgroupCard Y : ℝ)) * (p * (subgroupCard Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hst (by positivity)
        _ = p := by field_simp [hYpos.ne']
    | succ j' =>
      have hj' : j' < Ys.length := by simp at hj; omega
      have hinner : ∀ y ∈ Finset.univ.filter (· ∈ Y),
          (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
            (∑ tail ∈ listProd Ys,
              if ∃ h : j' + 1 < (y :: tail).length, Bad ((y :: tail).take (j' + 1)) (y :: tail)[j' + 1]
              then (1 : ℝ) else 0) ≤ p := by
        intro y _
        have heq : (∑ tail ∈ listProd Ys,
            if ∃ h : j' + 1 < (y :: tail).length, Bad ((y :: tail).take (j' + 1)) (y :: tail)[j' + 1]
            then (1 : ℝ) else 0) =
            (((listProd Ys).filter (fun tail => ∃ h : j' < tail.length,
              Bad (y :: tail.take j') tail[j'])).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext tail; simp
        rw [heq]
        exact ih j' hj' (fun pre z => Bad (y :: pre) z) (fun pre hpre => by
          simpa using hstep (y :: pre) (by simp [hpre]))
      have hcardY : ((Finset.univ.filter (· ∈ Y)).card : ℝ) = (subgroupCard Y : ℝ) := rfl
      calc (1 / (subgroupCard Y : ℝ) * (Ys.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod) *
            ∑ y ∈ Finset.univ.filter (· ∈ Y), ∑ tail ∈ listProd Ys,
              (if ∃ h : j' + 1 < (y :: tail).length, Bad ((y :: tail).take (j' + 1)) (y :: tail)[j' + 1]
              then (1 : ℝ) else 0)
          = (1 / (subgroupCard Y : ℝ)) * ∑ y ∈ Finset.univ.filter (· ∈ Y),
              (Ys.map (fun Z => 1 / (subgroupCard Z : ℝ))).prod *
                ∑ tail ∈ listProd Ys,
                  (if ∃ h : j' + 1 < (y :: tail).length, Bad ((y :: tail).take (j' + 1)) (y :: tail)[j' + 1]
                  then (1 : ℝ) else 0) := by rw [mul_assoc, Finset.mul_sum]
        _ ≤ (1 / (subgroupCard Y : ℝ)) * ∑ _y ∈ Finset.univ.filter (· ∈ Y), p :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)
        _ = (1 / (subgroupCard Y : ℝ)) * ((subgroupCard Y : ℝ) * p) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcardY]
        _ = p := by field_simp [hYpos.ne']

/-- Power-of-two Jensen inequality: `((1 / |S|) ∑_{i ∈ S} a_i)^{2^k} ≤ (1 / |S|) ∑_{i ∈ S} a_i^{2^k}`. -/
theorem avg_pow_two_pow_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (k : ℕ) :
    ((∑ i ∈ S, a i) / (S.card : ℝ)) ^ (2 ^ k) ≤ (∑ i ∈ S, a i ^ (2 ^ k)) / (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul]
    have hnn : 0 ≤ (∑ i ∈ S, a i) / (S.card : ℝ) :=
      div_nonneg (Finset.sum_nonneg ha) hSpos.le
    have h1 : (((∑ i ∈ S, a i) / (S.card : ℝ)) ^ (2 ^ k)) ^ 2 ≤
        ((∑ i ∈ S, a i ^ (2 ^ k)) / (S.card : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hnn _) ih 2
    have hcs : (∑ i ∈ S, a i ^ (2 ^ k)) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, (a i ^ (2 ^ k)) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => a i ^ (2 ^ k))
      simpa using this
    have h2 : ((∑ i ∈ S, a i ^ (2 ^ k)) / (S.card : ℝ)) ^ 2 ≤
        (∑ i ∈ S, (a i ^ (2 ^ k)) ^ 2) / (S.card : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hSpos 2) hSpos]
      calc (∑ i ∈ S, a i ^ (2 ^ k)) ^ 2 * (S.card : ℝ)
          ≤ ((S.card : ℝ) * ∑ i ∈ S, (a i ^ (2 ^ k)) ^ 2) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right hcs hSpos.le
        _ = (∑ i ∈ S, (a i ^ (2 ^ k)) ^ 2) * (S.card : ℝ) ^ 2 := by ring
    refine h1.trans (h2.trans_eq ?_)
    congr 1; exact Finset.sum_congr rfl (fun i _ => (pow_mul (a i) (2 ^ k) 2).symm)

/-- Weighted 1-step subgroup Cauchy–Schwarz: if `|g x| ≤ 1` and `g` is `Y`-invariant, then
`|(∑ x, g x * f x) / |G||² ≤ (1 / |Y|) ∑_{δ ∈ Y} |(∑ x, deltaOneR δ f x) / |G||`. -/
theorem weightedSubgroupCS_step {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) (g f : G → ℝ)
    (hg_abs : ∀ x, |g x| ≤ 1) (hg_inv : ∀ x (y : G), y ∈ Y → g (x + y) = g x) :
    |(∑ x : G, g x * f x) / (Fintype.card G : ℝ)| ^ 2 ≤
      (1 / (subgroupCard Y : ℝ)) *
        ∑ δ ∈ Finset.univ.filter (· ∈ Y),
          |(∑ x : G, deltaOneR δ f x) / (Fintype.card G : ℝ)| := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩; exact_mod_cast Fintype.card_pos (α := G)
  have hYpos : (0 : ℝ) < (subgroupCard Y : ℝ) := by exact_mod_cast subgroupCard_pos Y
  set S : ℝ := ∑ x : G, g x * f x
  have hshift : ∀ y : Y, S = ∑ x : G, g x * f (x + y.1) := fun y => by
    dsimp only [S]
    refine (Fintype.sum_equiv (Equiv.addRight y.1) _ _ (fun x => ?_)).symm
    change g x * f (x + y.1) = g (x + y.1) * f (x + y.1)
    rw [hg_inv x y.1 y.2]
  have havg : (subgroupCard Y : ℝ) * S = ∑ x : G, g x * ∑ y : Y, f (x + y.1) := by
    calc (subgroupCard Y : ℝ) * S = ∑ _y : Y, S := by rw [subgroupCard_eq_fintype_card]; simp
      _ = ∑ y : Y, ∑ x : G, g x * f (x + y.1) := Finset.sum_congr rfl (fun y _ => hshift y)
      _ = ∑ x : G, ∑ y : Y, g x * f (x + y.1) := Finset.sum_comm
      _ = ∑ x : G, g x * ∑ y : Y, f (x + y.1) :=
          Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
  have hCS : ((subgroupCard Y : ℝ) * S) ^ 2 ≤
      (Fintype.card G : ℝ) * ∑ x : G, (∑ y : Y, f (x + y.1)) ^ 2 := by
    rw [havg]
    have hcs : (∑ x : G, g x * ∑ y : Y, f (x + y.1)) ^ 2 ≤
        (Fintype.card G : ℝ) * ∑ x : G, (g x * ∑ y : Y, f (x + y.1)) ^ 2 := by
      have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun _ => (1 : ℝ))
        (fun x => g x * ∑ y : Y, f (x + y.1))
      simpa [Finset.card_univ] using this
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) hGpos.le)
    rw [mul_pow]
    have hg2 : g x ^ 2 ≤ 1 := by
      have := hg_abs x; rw [← sq_abs]; nlinarith [abs_nonneg (g x)]
    exact (mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)).trans_eq (one_mul _)
  have hexpand : (∑ x : G, (∑ y : Y, f (x + y.1)) ^ 2) =
      (subgroupCard Y : ℝ) * ∑ δ : Y, ∑ x : G, deltaOneR δ.1 f x := by
    have hsq : ∀ x : G, (∑ y : Y, f (x + y.1)) ^ 2 =
        ∑ y₁ : Y, ∑ y₂ : Y, f (x + y₁.1) * f (x + y₂.1) := fun x => by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    simp_rw [hsq]; rw [Finset.sum_comm]
    have hinner : ∀ y₁ : Y,
        (∑ x : G, ∑ y₂ : Y, f (x + y₁.1) * f (x + y₂.1)) =
          ∑ δ : Y, ∑ x : G, deltaOneR δ.1 f x := fun y₁ => by
      rw [Finset.sum_comm]
      refine Fintype.sum_equiv (Equiv.subRight y₁) _ _ (fun y₂ => ?_)
      refine Fintype.sum_equiv (Equiv.addRight y₁.1) _ _ (fun x => ?_)
      change f (x + y₁.1) * f (x + y₂.1) = f (x + y₁.1) * f (x + y₁.1 + (y₂.1 - y₁.1))
      congr 2; abel
    simp_rw [hinner]; rw [subgroupCard_eq_fintype_card]; simp
  have hY_sum_eq : (∑ δ : Y, |(∑ x : G, deltaOneR δ.1 f x) / (Fintype.card G : ℝ)|) =
      ∑ δ ∈ Finset.univ.filter (· ∈ Y), |(∑ x : G, deltaOneR δ f x) / (Fintype.card G : ℝ)| :=
    (Finset.sum_subtype (Finset.univ.filter (· ∈ Y)) (fun _ => by simp)
      (fun δ => |(∑ x : G, deltaOneR δ f x) / (Fintype.card G : ℝ)|)).symm
  rw [sq_abs, div_pow, ← hY_sum_eq]
  have hcomb : (subgroupCard Y : ℝ) ^ 2 * S ^ 2 ≤
      (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) *
        ∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) := by
    calc (subgroupCard Y : ℝ) ^ 2 * S ^ 2 = ((subgroupCard Y : ℝ) * S) ^ 2 := by ring
      _ ≤ (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) * ∑ δ : Y, ∑ x : G, deltaOneR δ.1 f x) := by
          rw [← hexpand]; exact hCS
      _ ≤ (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) * ∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun _ _ => le_abs_self _)) hYpos.le) hGpos.le
  have hdiv : S ^ 2 / (Fintype.card G : ℝ) ^ 2 ≤
      (1 / (subgroupCard Y : ℝ)) *
        ((∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) / (Fintype.card G : ℝ)) := by
    rw [one_div, ← div_eq_inv_mul, div_div, div_le_div_iff₀ (pow_pos hGpos 2) (mul_pos hGpos hYpos)]
    nlinarith [hcomb, hYpos, sq_nonneg (Fintype.card G : ℝ)]
  refine hdiv.trans_eq ?_
  congr 1; rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun δ _ => by rw [abs_div, abs_of_pos hGpos])

/-- **Abstract `k`-fold relative-Gowers Cauchy–Schwarz** (`iteratedSubgroupCS`):
for any list of finite subgroups `Ys` of `G` and `f : G → ℝ`,
`|(∑ x, f x) / |G||^{2^{Ys.length}} ≤ (∏ Y ∈ Ys, 1 / |Y|) * ∑_{δ ∈ listProd Ys} |(∑ x, Δ_δ f x) / |G||`. -/
theorem iteratedSubgroupCS {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) (f : G → ℝ) :
    |(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ (2 ^ Ys.length) ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ δ ∈ listProd Ys, |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
  induction Ys generalizing f with
  | nil => simp [listProd, deltaListR]
  | cons Y Ys ih =>
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    have hstep : |(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ 2 ≤
        (1 / (subgroupCard Y : ℝ)) *
          ∑ y ∈ Finset.univ.filter (· ∈ Y),
            |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| := by
      simpa using weightedSubgroupCS_step Y (fun _ => 1) f (fun _ => by simp) (fun _ _ _ => rfl)
    set FY : Finset G := Finset.univ.filter (· ∈ Y)
    have hFY_card : (FY.card : ℝ) = (subgroupCard Y : ℝ) := rfl
    have hFY_ne : FY.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y.zero_mem⟩⟩
    have hstep' : |(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ 2 ≤
        (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ) := by
      rw [← hFY_card, one_div, inv_mul_eq_div] at hstep; exact hstep
    rw [pow_succ', pow_mul]
    calc (|(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ 2) ^ (2 ^ Ys.length)
        ≤ ((∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) /
            (FY.card : ℝ)) ^ (2 ^ Ys.length) :=
          pow_le_pow_left₀ (sq_nonneg _) hstep' _
      _ ≤ (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| ^ (2 ^ Ys.length)) /
            (FY.card : ℝ) :=
          avg_pow_two_pow_le FY hFY_ne _ (fun _ _ => abs_nonneg _) Ys.length
      _ ≤ (∑ y ∈ FY, (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
            ∑ δ ∈ listProd Ys, |(∑ x : G, deltaListR δ (deltaOneR y f) x) / (Fintype.card G : ℝ)|) /
            (FY.card : ℝ) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => ih (deltaOneR y f)))
            (Nat.cast_nonneg _)
      _ = (1 / (subgroupCard Y : ℝ)) * (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
            ∑ δ ∈ listProd (Y :: Ys), |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
          rw [← Finset.mul_sum, hFY_card, sum_listProd_cons]; simp only [deltaListR]; ring

/-- Weighted Step-0 + iterated subgroup Cauchy–Schwarz: eliminates a `Y₀`-invariant `|g| ≤ 1`
factor in Step 0 and applies `iteratedSubgroupCS` on `Ys`. -/
theorem weightedIteratedSubgroupCS {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y₀ : AddSubgroup G) (Ys : List (AddSubgroup G)) (g f : G → ℝ)
    (hg_abs : ∀ x, |g x| ≤ 1) (hg_inv : ∀ x (y : G), y ∈ Y₀ → g (x + y) = g x) :
    |(∑ x : G, g x * f x) / (Fintype.card G : ℝ)| ^ (2 ^ (Ys.length + 1)) ≤
      ((Y₀ :: Ys).map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ δ ∈ listProd (Y₀ :: Ys), |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
  have hstep := weightedSubgroupCS_step Y₀ g f hg_abs hg_inv
  set FY : Finset G := Finset.univ.filter (· ∈ Y₀)
  have hFY_card : (FY.card : ℝ) = (subgroupCard Y₀ : ℝ) := rfl
  have hFY_ne : FY.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y₀.zero_mem⟩⟩
  have hstep' : |(∑ x : G, g x * f x) / (Fintype.card G : ℝ)| ^ 2 ≤
      (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ) := by
    rw [← hFY_card, one_div, inv_mul_eq_div] at hstep; exact hstep
  rw [pow_succ', pow_mul]
  calc (|(∑ x : G, g x * f x) / (Fintype.card G : ℝ)| ^ 2) ^ (2 ^ Ys.length)
      ≤ ((∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) /
          (FY.card : ℝ)) ^ (2 ^ Ys.length) := pow_le_pow_left₀ (sq_nonneg _) hstep' _
    _ ≤ (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| ^ (2 ^ Ys.length)) /
          (FY.card : ℝ) := avg_pow_two_pow_le FY hFY_ne _ (fun _ _ => abs_nonneg _) Ys.length
    _ ≤ (∑ y ∈ FY, (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
          ∑ δ ∈ listProd Ys, |(∑ x : G, deltaListR δ (deltaOneR y f) x) / (Fintype.card G : ℝ)|) /
          (FY.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => iteratedSubgroupCS Ys (deltaOneR y f)))
          (Nat.cast_nonneg _)
    _ = ((Y₀ :: Ys).map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
          ∑ δ ∈ listProd (Y₀ :: Ys), |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
        rw [← Finset.mul_sum, hFY_card, sum_listProd_cons]; simp only [List.map_cons, List.prod_cons, deltaListR]; ring

/-! ## §2. Exact Congruence & Divisibility Counts in `Y_FN(B)`, `Y_0(R)`, and `Y_FN(Q_*)` -/

/-- Exact count of `w ∈ degreeLT N` congruent to `r` mod `P`: at most `2^N / 2^{deg P} + 1`. -/
theorem card_degreeLT_congr_le {N : ℕ} {P : (ZMod 2)[X]} (hPm : P.Monic) (r : (ZMod 2)[X]) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
      (fun w => P ∣ w.1 - r)).card ≤ 2 ^ N / 2 ^ P.natDegree + 1 := by
  by_cases hNP : N < P.natDegree
  · have hle1 : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun w => P ∣ w.1 - r)).card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
      have hdiff : P ∣ w₁.1 - w₂.1 := by
        rw [show w₁.1 - w₂.1 = (w₁.1 - r) - (w₂.1 - r) by ring]
        exact dvd_sub (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
      have hmem : w₁.1 - w₂.1 ∈ Polynomial.degreeLT (ZMod 2) P.natDegree := by
        rw [Polynomial.mem_degreeLT]
        exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (lt_trans (Polynomial.mem_degreeLT.mp w₁.2) (WithBot.coe_lt_coe.mpr hNP))
            (lt_trans (Polynomial.mem_degreeLT.mp w₂.2) (WithBot.coe_lt_coe.mpr hNP)))
      exact Subtype.ext (sub_eq_zero.mp (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hPm hmem hdiff))
    exact hle1.trans (Nat.le_add_left 1 _)
  · push Not at hNP
    set r₀ := r %ₘ P
    have hr0_dvd : P ∣ r - r₀ := ⟨r /ₘ P, by linear_combination (Polynomial.modByMonic_add_div r P).symm⟩
    have hr0_mem : r₀ ∈ Polynomial.degreeLT (ZMod 2) N := by
      rw [Polynomial.mem_degreeLT]
      by_cases hP1 : P = 1
      · rw [show r₀ = 0 by simp [r₀, hP1], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt r hPm hP1) hNP))
    have hq_mem : ∀ w ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun w => P ∣ w.1 - r), (w.1 - r₀) /ₘ P ∈ Polynomial.degreeLT (ZMod 2) (N - P.natDegree) := by
      intro w hw
      rw [Polynomial.mem_degreeLT]
      by_cases h0 : (w.1 - r₀) /ₘ P = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hd' : P ∣ w.1 - r₀ := by
          simpa [show (w.1 - r) + (r - r₀) = w.1 - r₀ by ring] using
            dvd_add (Finset.mem_filter.mp hw).2 hr0_dvd
        have hmul : P * ((w.1 - r₀) /ₘ P) = w.1 - r₀ := by
          have hm0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hd'
          have hdiv := Polynomial.modByMonic_add_div (w.1 - r₀) P
          rw [hm0, zero_add] at hdiv; exact hdiv
        have hne : w.1 - r₀ ≠ 0 := by rw [← hmul]; exact mul_ne_zero hPm.ne_zero h0
        have hlt := Polynomial.mem_degreeLT.mp (sub_mem w.2 hr0_mem)
        rw [Polynomial.degree_eq_natDegree hne] at hlt
        have hdeg : (w.1 - r₀).natDegree < N := WithBot.coe_lt_coe.mp hlt
        rw [← hmul, Polynomial.natDegree_mul hPm.ne_zero h0] at hdeg
        have hsub : ((w.1 - r₀) /ₘ P).natDegree < N - P.natDegree := by omega
        rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hsub
    let f : Polynomial.degreeLT (ZMod 2) N → Polynomial.degreeLT (ZMod 2) (N - P.natDegree) :=
      fun w => if h : P ∣ w.1 - r then ⟨(w.1 - r₀) /ₘ P, hq_mem w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)⟩ else 0
    have hinj : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun w => P ∣ w.1 - r)).card ≤
        (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N - P.natDegree))).card := by
      refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
      have hq : (w₁.1 - r₀) /ₘ P = (w₂.1 - r₀) /ₘ P := by
        have := congrArg Subtype.val heq
        simpa [f, h1, h2] using this
      have hd1 : P ∣ w₁.1 - r₀ := by
        simpa [show (w₁.1 - r) + (r - r₀) = w₁.1 - r₀ by ring] using dvd_add h1 hr0_dvd
      have hd2 : P ∣ w₂.1 - r₀ := by
        simpa [show (w₂.1 - r) + (r - r₀) = w₂.1 - r₀ by ring] using dvd_add h2 hr0_dvd
      have e1 := Polynomial.modByMonic_add_div (w₁.1 - r₀) P
      have e2 := Polynomial.modByMonic_add_div (w₂.1 - r₀) P
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hd1, zero_add] at e1
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hd2, zero_add] at e2
      exact Subtype.ext (sub_left_inj.mp (e1.symm.trans (by rw [hq]; exact e2)))
    rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2] at hinj
    have hpow_div : 2 ^ (N - P.natDegree) = 2 ^ N / 2 ^ P.natDegree := by
      have hmul : 2 ^ N = 2 ^ P.natDegree * 2 ^ (N - P.natDegree) := by
        rw [← pow_add, Nat.add_sub_of_le hNP]
      rw [hmul, Nat.mul_div_right _ (by positivity)]
    omega

/-- **Exact congruence bound in `Y_FN(B)`** (`card_frobNorm_congr_le`):
for `IsCoprime B P` and `deg B ≤ α + β`,
`#{δ ∈ Y_FN(B) : P ∣ frobNormMap δ - t²} ≤ 2^{α + β - deg B} / 2^{deg P} + 1`. -/
theorem card_frobNorm_congr_le {α β : ℕ} (_hbal : α = β ∨ α = β + 1)
    {B P : (ZMod 2)[X]} (_hBm : B.Monic) (hPm : P.Monic) (hcpr : IsCoprime B P)
    (_hBd : B.natDegree ≤ α + β) (t : (ZMod 2)[X]) :
    ((frobNormSubspace α β B).filter (fun δ => P ∣ frobNormMap δ - t ^ 2)).card ≤
      2 ^ (α + β - B.natDegree) / 2 ^ P.natDegree + 1 := by
  obtain ⟨u, v, huv⟩ := hcpr
  have hBinv : P ∣ B * u - 1 := ⟨-v, by linear_combination huv⟩
  unfold frobNormSubspace
  rw [Finset.filter_image]
  calc ((Finset.univ.filter (fun w : Polynomial.degreeLT (ZMod 2) (α + β - B.natDegree) =>
          P ∣ frobNormMap (splitPair (B * w.1)) - t ^ 2)).image (fun w => splitPair (B * w.1))).card
      ≤ (Finset.univ.filter (fun w : Polynomial.degreeLT (ZMod 2) (α + β - B.natDegree) =>
          P ∣ frobNormMap (splitPair (B * w.1)) - t ^ 2)).card := Finset.card_image_le
    _ ≤ (Finset.univ.filter (fun w : Polynomial.degreeLT (ZMod 2) (α + β - B.natDegree) =>
          P ∣ w.1 - u * t ^ 2)).card := by
        refine Finset.card_le_card (fun w hw => ?_)
        have hd := (Finset.mem_filter.mp hw).2
        rw [frobNormMap_splitPair] at hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        have heq : w.1 - u * t ^ 2 = u * (B * w.1 - t ^ 2) - (B * u - 1) * w.1 := by ring
        rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left hBinv w.1)
    _ ≤ 2 ^ (α + β - B.natDegree) / 2 ^ P.natDegree + 1 := card_degreeLT_congr_le hPm (u * t ^ 2)

/-- Step-0 subspace `Y_0(R) = R · (degreeLT (α - deg R) × degreeLT (β - deg R))`. -/
noncomputable def rSubspace (α β : ℕ) (R : (ZMod 2)[X]) :
    Finset ((ZMod 2)[X] × (ZMod 2)[X]) :=
  (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (α - R.natDegree) ×
      Polynomial.degreeLT (ZMod 2) (β - R.natDegree))).image
    (fun p => (R * p.1.1, R * p.2.1))

theorem card_rSubspace {α β : ℕ} {R : (ZMod 2)[X]} (hRm : R.Monic)
    (hRA : R.natDegree ≤ α) (hRB : R.natDegree ≤ β) :
    (rSubspace α β R).card = 2 ^ (α + β - 2 * R.natDegree) := by
  unfold rSubspace
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]
    congr 1; omega
  · intro p q hpq
    exact Prod.ext
      (Subtype.ext (mul_left_cancel₀ hRm.ne_zero (congrArg Prod.fst hpq)))
      (Subtype.ext (mul_left_cancel₀ hRm.ne_zero (congrArg Prod.snd hpq)))

/-- Exact congruence bound in `Y_0(R)` for `IsCoprime R P`. -/
theorem card_rSubspace_congr_le {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {R P : (ZMod 2)[X]} (_hRm : R.Monic) (hPm : P.Monic) (hcpr : IsCoprime R P)
    (hRA : R.natDegree ≤ α) (hRB : R.natDegree ≤ β) (t : (ZMod 2)[X]) :
    ((rSubspace α β R).filter (fun δ => P ∣ frobNormMap δ - t ^ 2)).card ≤
      2 ^ (α + β - 2 * R.natDegree) / 2 ^ P.natDegree + 1 := by
  have hcpr2 : IsCoprime (R ^ 2) P := hcpr.pow_left
  obtain ⟨u, v, huv⟩ := hcpr2
  have hRinv : P ∣ R ^ 2 * u - 1 := ⟨-v, by linear_combination huv⟩
  have hbal' : α - R.natDegree = β - R.natDegree ∨ α - R.natDegree = (β - R.natDegree) + 1 := by omega
  have hdim : (α - R.natDegree) + (β - R.natDegree) = α + β - 2 * R.natDegree := by omega
  unfold rSubspace
  rw [Finset.filter_image]
  let g : (Polynomial.degreeLT (ZMod 2) (α - R.natDegree) ×
      Polynomial.degreeLT (ZMod 2) (β - R.natDegree)) →
      Polynomial.degreeLT (ZMod 2) (α + β - 2 * R.natDegree) := fun p =>
    ⟨frobNormMap (p.1.1, p.2.1), by
      rw [← hdim]
      exact (mem_subBox_zero_iff_frobNormMap_mem hbal' (p.1.1, p.2.1)).mp
        (mem_subBox_iff.mpr ⟨by simp, by simp⟩)⟩
  have hginj : Function.Injective g := fun p q h => by
    have h1 := frobNormMap_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  calc ((Finset.univ.filter (fun p : Polynomial.degreeLT (ZMod 2) (α - R.natDegree) ×
          Polynomial.degreeLT (ZMod 2) (β - R.natDegree) =>
          P ∣ frobNormMap (R * p.1.1, R * p.2.1) - t ^ 2)).image
          (fun p => (R * p.1.1, R * p.2.1))).card
      ≤ (Finset.univ.filter (fun p : Polynomial.degreeLT (ZMod 2) (α - R.natDegree) ×
          Polynomial.degreeLT (ZMod 2) (β - R.natDegree) =>
          P ∣ frobNormMap (R * p.1.1, R * p.2.1) - t ^ 2)).card := Finset.card_image_le
    _ ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (α + β - 2 * R.natDegree))).filter
          (fun w => P ∣ w.1 - u * t ^ 2)).card := by
        refine Finset.card_le_card_of_injOn g ?_ (fun a _ b _ h => hginj h)
        intro p hp
        have hd := (Finset.mem_filter.mp hp).2
        have hfn : frobNormMap (R * p.1.1, R * p.2.1) = R ^ 2 * frobNormMap (p.1.1, p.2.1) := by
          unfold frobNormMap; ring
        rw [hfn] at hd
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have heq : (g p).1 - u * t ^ 2 = u * (R ^ 2 * (g p).1 - t ^ 2) - (R ^ 2 * u - 1) * (g p).1 := by
          dsimp only [g]; ring
        rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left hRinv _)
    _ ≤ 2 ^ (α + β - 2 * R.natDegree) / 2 ^ P.natDegree + 1 := card_degreeLT_congr_le hPm (u * t ^ 2)

/-- Zero-loss prime divisibility count in `Y_FN(Q)`: for `P ∈ irredSupp Q` (`Q` monic squarefree),
`#{δ ∈ Y_FN(Q) : δ ≠ 0 ∧ P ∣ δ.2} * 2^{deg P} ≤ 2^{α + β - deg Q}`. -/
theorem card_frobNorm_dvd_snd_le {α β : ℕ} {Q P : (ZMod 2)[X]}
    (hQm : Q.Monic) (hQsqf : Squarefree Q) (hP : P ∈ Char2Chowla.Part17a.irredSupp Q) :
    ((frobNormSubspace α β Q).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card * 2 ^ P.natDegree ≤
      2 ^ (α + β - Q.natDegree) := by
  have hPr : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hPm : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hPr.ne_zero
  have hPQ : P ∣ Q := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hQm.ne_zero).mpr
    (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
  have hP2Q : ¬ (P ^ 2 ∣ Q) := fun h2 =>
    hPr.not_isUnit (hQsqf P (by rwa [sq] at h2))
  -- Any nonzero δ = splitPair (Q * w) with P ∣ δ.2 forces P ∣ w and w ≠ 0
  have hdvd_w : ∀ w : Polynomial.degreeLT (ZMod 2) (α + β - Q.natDegree),
      splitPair (Q * w.1) ≠ 0 → P ∣ (splitPair (Q * w.1)).2 → w.1 ≠ 0 ∧ P ∣ w.1 := by
    intro w hne hPd2
    have hw0 : w.1 ≠ 0 := fun h0 => hne (by
      rw [h0, mul_zero]; apply frobNormMap_injective; rw [frobNormMap_splitPair, frobNormMap_zero])
    refine ⟨hw0, ?_⟩
    set δ := splitPair (Q * w.1)
    have hN : δ.1 ^ 2 + Polynomial.X * δ.2 ^ 2 = Q * w.1 := frobNormMap_splitPair (Q * w.1)
    have hPd1sq : P ∣ δ.1 ^ 2 := by
      have h1 : P ∣ Q * w.1 := dvd_mul_of_dvd_left hPQ w.1
      have h2 : P ∣ Polynomial.X * δ.2 ^ 2 := dvd_mul_of_dvd_right (dvd_pow hPd2 (by decide)) _
      have heq : δ.1 ^ 2 = Q * w.1 - Polynomial.X * δ.2 ^ 2 := by linear_combination hN
      rw [heq]; exact dvd_sub h1 h2
    have hPd1 : P ∣ δ.1 := hPr.dvd_of_dvd_pow hPd1sq
    have hP2N : P ^ 2 ∣ Q * w.1 := by
      rw [← hN]; exact dvd_add (pow_dvd_pow_of_dvd hPd1 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPd2 2) _)
    obtain ⟨Q', hQ'⟩ := hPQ
    have hPnotQ' : ¬ (P ∣ Q') := fun ⟨k, hk⟩ => hP2Q ⟨k, by rw [hQ', hk]; ring⟩
    have hPw : P ∣ Q' * w.1 := by
      obtain ⟨k, hk⟩ := hP2N
      have hk' : P * (Q' * w.1) = P * (P * k) := by
        calc P * (Q' * w.1) = (P * Q') * w.1 := by ring
          _ = Q * w.1 := by rw [← hQ']
          _ = P * (P * k) := by rw [hk, sq, mul_assoc]
      exact ⟨k, mul_left_cancel₀ hPr.ne_zero hk'⟩
    exact (hPr.dvd_or_dvd hPw).resolve_left hPnotQ'
  set N := α + β - Q.natDegree
  unfold frobNormSubspace
  rw [Finset.filter_image]
  have hle_w : ((Finset.univ.filter (fun w : Polynomial.degreeLT (ZMod 2) N =>
      splitPair (Q * w.1) ≠ 0 ∧ P ∣ (splitPair (Q * w.1)).2)).image
      (fun w => splitPair (Q * w.1))).card ≤
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun w => w.1 ≠ 0 ∧ P ∣ w.1)).card :=
    Finset.card_image_le.trans (Finset.card_le_card (fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ w,
        hdvd_w w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2⟩))
  by_cases hNP : N < P.natDegree
  · have hemp : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun w => w.1 ≠ 0 ∧ P ∣ w.1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hw0, hPw⟩ := (Finset.mem_filter.mp hw).2
      have hmem : w.1 ∈ Polynomial.degreeLT (ZMod 2) P.natDegree :=
        Polynomial.mem_degreeLT.mpr (lt_trans (Polynomial.mem_degreeLT.mp w.2) (WithBot.coe_lt_coe.mpr hNP))
      exact hw0 (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hPm hmem hPw)
    rw [hemp, Finset.card_empty] at hle_w
    have h0 : ((Finset.univ.filter (fun w : Polynomial.degreeLT (ZMod 2) N =>
        splitPair (Q * w.1) ≠ 0 ∧ P ∣ (splitPair (Q * w.1)).2)).image
        (fun w => splitPair (Q * w.1))).card = 0 := Nat.eq_zero_of_le_zero hle_w
    rw [h0, zero_mul]; exact Nat.zero_le _
  · push Not at hNP
    have hcnt : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun w => w.1 ≠ 0 ∧ P ∣ w.1)).card ≤ 2 ^ (N - P.natDegree) := by
      have hsub : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter (fun w => w.1 ≠ 0 ∧ P ∣ w.1) ⊆
          (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N - P.natDegree))).image
            (fun q => ⟨P * q.1, by
              rw [Polynomial.mem_degreeLT]
              by_cases hq0 : q.1 = 0
              · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
              · have hqd : q.1.natDegree < N - P.natDegree := by
                  have := Polynomial.mem_degreeLT.mp q.2
                  rw [Polynomial.degree_eq_natDegree hq0] at this; exact WithBot.coe_lt_coe.mp this
                have hsum_lt : P.natDegree + q.1.natDegree < N := by omega
                rw [Polynomial.degree_eq_natDegree (mul_ne_zero hPm.ne_zero hq0),
                  Polynomial.natDegree_mul hPm.ne_zero hq0]
                exact WithBot.coe_lt_coe.mpr hsum_lt⟩) := by
        intro w hw
        obtain ⟨hw0, ⟨q, hq⟩⟩ := (Finset.mem_filter.mp hw).2
        have hq0 : q ≠ 0 := fun h0 => hw0 (by rw [hq, h0, mul_zero])
        have hqmem : q ∈ Polynomial.degreeLT (ZMod 2) (N - P.natDegree) := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hq0]
          have hlt := Polynomial.mem_degreeLT.mp w.2
          rw [Polynomial.degree_eq_natDegree hw0, hq, Polynomial.natDegree_mul hPm.ne_zero hq0] at hlt
          have hnat : P.natDegree + q.natDegree < N := WithBot.coe_lt_coe.mp hlt
          have hsub_lt : q.natDegree < N - P.natDegree := by omega
          exact WithBot.coe_lt_coe.mpr hsub_lt
        exact Finset.mem_image.mpr ⟨⟨q, hqmem⟩, Finset.mem_univ _, Subtype.ext hq.symm⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N - P.natDegree))).card := Finset.card_image_le
        _ = 2 ^ (N - P.natDegree) := by rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]
    calc _ ≤ 2 ^ (N - P.natDegree) * 2 ^ P.natDegree :=
          Nat.mul_le_mul_right _ (hle_w.trans hcnt)
      _ = 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hNP]

/-! ## §3. Injective Fourier Completion on `subBox α β x₀` modulo `Q_*` -/

private theorem eq_prod_irredSupp_of_monic_sqf {Qstar : (ZMod 2)[X]}
    (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar) :
    Qstar = ∏ P ∈ Char2Chowla.Part17a.irredSupp Qstar, P := by
  set S := Char2Chowla.Part17a.irredSupp Qstar
  have h1 := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hQmon.ne_zero
  have hsqf_eq : Char2Chowla.Part17a.sqfullPart Qstar = 1 := by
    rw [Char2Chowla.Part17a.sqfullPart_eq_prod_filter]
    refine Finset.prod_eq_one (fun P hP => ?_)
    exfalso
    have hPm := (Finset.mem_filter.mp hP).1
    have hge := (Finset.mem_filter.mp hP).2
    have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPm
    have hpos := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPm
    have hge2 : 2 ≤ Char2Chowla.Part17a.mult Qstar P := by omega
    have h2 : P ^ 2 ∣ Qstar := (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPr hQmon.ne_zero 2).mpr hge2
    exact hPr.not_isUnit (hQsqf P (by rwa [sq] at h2))
  rw [hsqf_eq, mul_one, Char2Chowla.Part17a.sqfreePart_eq_prod_filter] at h1
  have hfilt : S.filter (fun P => Char2Chowla.Part17a.mult Qstar P = 1) = S := by
    ext P; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hP
    have hpos := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP
    have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    by_contra hne1
    have hge2 : 2 ≤ Char2Chowla.Part17a.mult Qstar P := by omega
    have h2 : P ^ 2 ∣ Qstar := (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPr hQmon.ne_zero 2).mpr hge2
    exact hPr.not_isUnit (hQsqf P (by rwa [sq] at h2))
  rw [hfilt] at h1; exact h1

/-- **Injective Fourier completion on `subBox α β x₀` modulo `Q_*`** (prefactor `1`):
whenever `α, β ≤ deg Q_*`, `Q_*` is monic squarefree of degree `≥ 1`, every `P ∣ Q_*` is a good
simple prime with `¬ P ∣ δk.2` and nonempty `S_P^{(k)}`,
`|∑_{x ∈ subBox α β x₀} deltaList (ds ++ [δk]) (chiProd Q_*) x| ≤ (2^{k+1} L)^{ω(Q_*)} · 2^{deg Q_*}`. -/
theorem abs_subBox_delta_chiProd_le {α β L : ℕ} (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (compM : (ZMod 2)[X] → (ZMod 2)[X]) (compU : (ZMod 2)[X] → Finset (ZMod 2)[X])
    {Qstar : (ZMod 2)[X]} (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar)
    (hQdeg1 : 1 ≤ Qstar.natDegree) (hQA : α ≤ Qstar.natDegree) (hQB : β ≤ Qstar.natDegree)
    (ds : List ((ZMod 2)[X] × (ZMod 2)[X])) (δk : (ZMod 2)[X] × (ZMod 2)[X])
    (hku : Qstar ∣ frobNormMap δk)
    (hgood : ∀ P ∈ Char2Chowla.Part17a.irredSupp Qstar,
      P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).card ≤ L ∧
      (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
      ¬ (P ∣ δk.2) ∧
      ∀ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) :=
          Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
        (iterSymmDiff (ds.map (poleCoord P)) (poleSet P (compU P))).Nonempty) :
    |∑ x ∈ subBox α β x₀, deltaList (ds ++ [δk]) (chiProd compM compU Qstar) x| ≤
      ((2 : ℤ) ^ (ds.length + 1) * (L : ℤ)) ^ (Char2Chowla.Part17a.irredSupp Qstar).card *
        (2 : ℤ) ^ Qstar.natDegree := by
  set S := Char2Chowla.Part17a.irredSupp Qstar
  have hS_prime : ∀ P ∈ S, Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS_mon : ∀ P ∈ S, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hS_prime P hP).ne_zero
  have hS_deg : ∀ P ∈ S, 1 ≤ P.natDegree := fun P hP => Irreducible.natDegree_pos (hS_prime P hP).irreducible
  have hS_cop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (hS_prime P hP).ne_zero).mpr
      (fun D hD1 hD2 hDp => hne ((Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hS_prime P hP) hD1).symm.trans
        (Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hS_prime Q hQ) hD2)))).isCoprime
  have hQeq : Qstar = ∏ P ∈ S, P := eq_prod_irredSupp_of_monic_sqf hQmon hQsqf
  have hQdeg_sum : Qstar.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hQeq]
    exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  let χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ :=
    fun P a b => deltaList (ds ++ [δk]) (chiMultiP (compM P) (compU P) P) (a, b)
  have hχ_per : ∀ P ∈ S, ∀ a b : (ZMod 2)[X], χ P a b = χ P (a %ₘ P) (b %ₘ P) := by
    intro P hP a b
    dsimp only [χ]
    rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    rw [chiMultiP_modByMonic, chiMultiP_modByMonic (compM P) (compU P) P (((a %ₘ P, b %ₘ P) + _))]
    congr 1
    exact Prod.ext
      (Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub (hS_mon P hP) (by
        have hd := Char2Chowla.Part17e.dvd_modByMonic_sub P a
        simpa [show a + (bitShiftSum (ds ++ [δk]) ε).1 - (a %ₘ P + (bitShiftSum (ds ++ [δk]) ε).1) =
          -(a %ₘ P - a) by ring] using dvd_neg.mpr hd))
      (Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub (hS_mon P hP) (by
        have hd := Char2Chowla.Part17e.dvd_modByMonic_sub P b
        simpa [show b + (bitShiftSum (ds ++ [δk]) ε).2 - (b %ₘ P + (bitShiftSum (ds ++ [δk]) ε).2) =
          -(b %ₘ P - b) by ring] using dvd_neg.mpr hd))
  let G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun a b => ∏ P ∈ S, χ P a b
  have hG_eq : ∀ x : (ZMod 2)[X] × (ZMod 2)[X],
      deltaList (ds ++ [δk]) (chiProd compM compU Qstar) x = G x.1 x.2 := fun x => by
    unfold chiProd G χ; exact deltaList_finset_prod (ds ++ [δk]) S _ x
  have hG_per : ∀ a b : (ZMod 2)[X], G a b = G (a %ₘ Qstar) (b %ₘ Qstar) := fun a b => by
    dsimp only [G]
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem (fun Q => Q) hP
    rw [hχ_per P hP a b, hχ_per P hP (a %ₘ Qstar) (b %ₘ Qstar),
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS_mon P hP) hPQ,
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS_mon P hP) hPQ]
  obtain ⟨e, _, hfac⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S χ hS_mon hS_deg hS_cop hχ_per
  set Bbound : ℤ := ((2 : ℤ) ^ (ds.length + 1) * (L : ℤ)) ^ S.card * (2 : ℤ) ^ Qstar.natDegree
  have hwalsh_G : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 Qstar G v w| ≤ Bbound := by
    intro v w
    have hcw : Char2Chowla.Part17g.walsh2 Qstar G v w = Char2Chowla.Part17e.crtWalsh S χ v w := by
      have hgen : ∀ M : (ZMod 2)[X], M = Qstar →
          Char2Chowla.Part17g.walsh2 Qstar G v w =
            ∑ x : Polynomial.degreeLT (ZMod 2) M.natDegree,
              ∑ y : Polynomial.degreeLT (ZMod 2) M.natDegree,
                (∏ P ∈ S, χ P x.1 y.1) * Char2Chowla.Part17d.resChar M (v * x.1) *
                  Char2Chowla.Part17d.resChar M (w * y.1) := by
        rintro _ rfl
        unfold Char2Chowla.Part17g.walsh2
        rw [Finset.sum_comm]
      exact hgen (∏ P ∈ S, P) hQeq.symm
    rw [hcw, hfac v w, Finset.abs_prod]
    have hpt : ∀ P ∈ S, |Char2Chowla.Part17e.localWalsh P χ ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
        (2 : ℤ) ^ (ds.length + 1) * (L : ℤ) * (2 : ℤ) ^ P.natDegree := by
      intro P hP
      obtain ⟨hP1, hP2, hUL, hUinj, hnd2, hne⟩ := hgood P hP
      have hIrr := (hS_prime P hP).irreducible
      have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem (fun Q => Q) hP
      let : Fact (Irreducible P) := ⟨hIrr⟩
      let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
      let : Fintype (AdjoinRoot P) :=
        Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
      have hb := abs_localWalsh_deltaList_chiMultiP_le (hS_mon P hP) hIrr hP1 hP2 hUinj ds δk
        (dvd_trans hPQ hku) hnd2 (hne hIrr) ((v * e P) %ₘ P) ((w * e P) %ₘ P)
      refine hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
      exact_mod_cast hUL
    calc ∏ P ∈ S, |Char2Chowla.Part17e.localWalsh P χ ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
        ≤ ∏ P ∈ S, ((2 : ℤ) ^ (ds.length + 1) * (L : ℤ) * (2 : ℤ) ^ P.natDegree) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hpt
      _ = Bbound := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hQdeg_sum]
  -- Rewrite subBox sum as double degreeLT sum and apply `two_pow_mul_sum_frobBox_fourier`
  have hsum_eq : (∑ x ∈ subBox α β x₀, deltaList (ds ++ [δk]) (chiProd compM compU Qstar) x) =
      ∑ a : Polynomial.degreeLT (ZMod 2) α, ∑ b : Polynomial.degreeLT (ZMod 2) β,
        G (a.1 + x₀.1) (b.1 + x₀.2) := by
    unfold subBox
    rw [Finset.sum_image]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [hG_eq]; simp [add_comm]
    · intro p _ q _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hfour := Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hQmon hQdeg1 G hG_per hQA hQB x₀.1 x₀.2
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (2 * Qstar.natDegree) := by positivity
  have hmul : (2 : ℤ) ^ (2 * Qstar.natDegree) *
      |∑ x ∈ subBox α β x₀, deltaList (ds ++ [δk]) (chiProd compM compU Qstar) x| ≤
      (2 : ℤ) ^ (2 * Qstar.natDegree) * Bbound := by
    conv_lhs => rw [← abs_of_pos h2pos, ← abs_mul]
    rw [hsum_eq, hfour, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (α + β))]
    have hinner : |∑ v : Polynomial.degreeLT (ZMod 2) (Qstar.natDegree - α),
        ∑ w : Polynomial.degreeLT (ZMod 2) (Qstar.natDegree - β),
          Char2Chowla.Part17g.walsh2 Qstar G v.1 w.1 *
            Char2Chowla.Part17d.resChar Qstar (v.1 * x₀.1) *
            Char2Chowla.Part17d.resChar Qstar (w.1 * x₀.2)| ≤
        (2 : ℤ) ^ (Qstar.natDegree - α) * (2 : ℤ) ^ (Qstar.natDegree - β) * Bbound := by
      calc _ ≤ ∑ _v : Polynomial.degreeLT (ZMod 2) (Qstar.natDegree - α),
              ∑ _w : Polynomial.degreeLT (ZMod 2) (Qstar.natDegree - β), Bbound :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun w _ => by
                rw [abs_mul, abs_mul, Char2Chowla.Part17g.abs_resChar_eq_one,
                  Char2Chowla.Part17g.abs_resChar_eq_one, mul_one, mul_one]
                exact hwalsh_G v.1 w.1))))
        _ = _ := by simp [Char2Chowla.Part16.card_degreeLT_zmod2, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq ?_
    have hexp : (2 : ℤ) ^ (α + β) * ((2 : ℤ) ^ (Qstar.natDegree - α) * (2 : ℤ) ^ (Qstar.natDegree - β)) =
        (2 : ℤ) ^ (2 * Qstar.natDegree) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ = ((2 : ℤ) ^ (α + β) * ((2 : ℤ) ^ (Qstar.natDegree - α) * (2 : ℤ) ^ (Qstar.natDegree - β))) *
          Bbound := by ring
      _ = _ := by rw [hexp]
  exact le_of_mul_le_mul_left hmul h2pos

end Char2Chowla.Part24b1A
