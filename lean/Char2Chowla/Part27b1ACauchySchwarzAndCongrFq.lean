/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27a3BWalshAndCRTFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27b1A: Relative-Gowers Subgroup Cauchy–Schwarz & Frobenius-Norm Congruence Bounds over `K[X]`

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`):
1. Abstract `k`-fold relative-Gowers subgroup Cauchy–Schwarz (`iteratedSubgroupCS`,
   `weightedSubgroupCS_step`, `weightedIteratedSubgroupCS`) and prefix-conditioned
   probability bounds on `listProd` (`listProd_prefix_prob_le`).
2. Exact congruence bounds in `Y_FN(B)` (`card_frobNormK_congr_le`) and `Y_0(R)`
   (`card_rSubspaceK_congr_le`), plus exact zero-loss divisibility in `Y_FN(Q_*)`
   (`card_frobNormK_dvd_snd_le`).
3. Injective Fourier completion on `subBoxK α β x₀` modulo `Q_*`
   (`abs_subBoxK_delta_chiProdK_le`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part27b1A

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open scoped Classical

/-! ## §1. Abstract `k`-Fold Relative-Gowers Subgroup Cauchy–Schwarz -/

/-- Cardinality of a subgroup `Y ≤ G` via `Finset.filter`. -/
noncomputable def subgroupCard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : ℕ :=
  (Finset.univ.filter (· ∈ Y)).card

theorem subgroupCard_pos {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : 0 < subgroupCard Y :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y.zero_mem⟩⟩

theorem subgroupCard_eq_fintype_card {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Y : AddSubgroup G) : subgroupCard Y = Fintype.card Y := by
  unfold subgroupCard; rw [← Fintype.card_subtype]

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
  · refine Finset.sum_congr rfl (fun _ _ => Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2))
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro l h1 h2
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
    obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hds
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
    intro Zs; rw [card_listProd]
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
        _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]
  induction Ys generalizing j Bad with
  | nil => simp at hj
  | cons Y Ys ih =>
    have hYpos : (0 : ℝ) < (subgroupCard Y : ℝ) := by exact_mod_cast subgroupCard_pos Y
    have hcard_as_sum : (((listProd (Y :: Ys)).filter
        (fun ds => ∃ h : j < ds.length, Bad (ds.take j) ds[j])).card : ℝ) =
        ∑ ds ∈ listProd (Y :: Ys),
          if ∃ h : j < ds.length, Bad (ds.take j) ds[j] then (1 : ℝ) else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard_as_sum, sum_listProd_cons]; simp only [List.map_cons, List.prod_cons]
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
      rw [hsum_y]; have hst := hstep [] rfl; simp only [List.getElem_cons_zero] at hst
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

theorem avg_pow_two_pow_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (a : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (k : ℕ) :
    ((∑ i ∈ S, a i) / (S.card : ℝ)) ^ (2 ^ k) ≤ (∑ i ∈ S, a i ^ (2 ^ k)) / (S.card : ℝ) := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul]
    have hnn : 0 ≤ (∑ i ∈ S, a i) / (S.card : ℝ) := div_nonneg (Finset.sum_nonneg ha) hSpos.le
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
    change g x * f (x + y.1) = g (x + y.1) * f (x + y.1); rw [hg_inv x y.1 y.2]
  have havg : (subgroupCard Y : ℝ) * S = ∑ x : G, g x * ∑ y : Y, f (x + y.1) := by
    calc (subgroupCard Y : ℝ) * S = ∑ _y : Y, S := by rw [subgroupCard_eq_fintype_card]; simp
      _ = ∑ y : Y, ∑ x : G, g x * f (x + y.1) := Finset.sum_congr rfl (fun y _ => hshift y)
      _ = ∑ x : G, ∑ y : Y, g x * f (x + y.1) := Finset.sum_comm
      _ = ∑ x : G, g x * ∑ y : Y, f (x + y.1) := Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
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
    have hg2 : g x ^ 2 ≤ 1 := by have := hg_abs x; rw [← sq_abs]; nlinarith [abs_nonneg (g x)]
    exact (mul_le_mul_of_nonneg_right hg2 (sq_nonneg _)).trans_eq (one_mul _)
  have hexpand : (∑ x : G, (∑ y : Y, f (x + y.1)) ^ 2) =
      (subgroupCard Y : ℝ) * ∑ δ : Y, ∑ x : G, deltaOneR δ.1 f x := by
    have hsq : ∀ x : G, (∑ y : Y, f (x + y.1)) ^ 2 =
        ∑ y₁ : Y, ∑ y₂ : Y, f (x + y₁.1) * f (x + y₂.1) := fun x => by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    simp_rw [hsq]; rw [Finset.sum_comm]
    have hinner : ∀ y₁ : Y, (∑ x : G, ∑ y₂ : Y, f (x + y₁.1) * f (x + y₂.1)) =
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
      (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) * ∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) := by
    calc (subgroupCard Y : ℝ) ^ 2 * S ^ 2 = ((subgroupCard Y : ℝ) * S) ^ 2 := by ring
      _ ≤ (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) * ∑ δ : Y, ∑ x : G, deltaOneR δ.1 f x) := by
          rw [← hexpand]; exact hCS
      _ ≤ (Fintype.card G : ℝ) * ((subgroupCard Y : ℝ) * ∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun _ _ => le_abs_self _)) hYpos.le) hGpos.le
  have hdiv : S ^ 2 / (Fintype.card G : ℝ) ^ 2 ≤
      (1 / (subgroupCard Y : ℝ)) * ((∑ δ : Y, |∑ x : G, deltaOneR δ.1 f x|) / (Fintype.card G : ℝ)) := by
    rw [one_div, ← div_eq_inv_mul, div_div, div_le_div_iff₀ (pow_pos hGpos 2) (mul_pos hGpos hYpos)]
    nlinarith [hcomb, hYpos, sq_nonneg (Fintype.card G : ℝ)]
  refine hdiv.trans_eq ?_; congr 1; rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun _ _ => by rw [abs_div, abs_of_pos hGpos, div_eq_mul_inv])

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
          ∑ y ∈ Finset.univ.filter (· ∈ Y), |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| := by
      simpa using weightedSubgroupCS_step Y (fun _ => 1) f (fun _ => by simp) (fun _ _ _ => rfl)
    set FY : Finset G := Finset.univ.filter (· ∈ Y)
    have hFY_card : (FY.card : ℝ) = (subgroupCard Y : ℝ) := rfl
    have hFY_ne : FY.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Y.zero_mem⟩⟩
    have hstep' : |(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ 2 ≤
        (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ) := by
      rw [← hFY_card, one_div, inv_mul_eq_div] at hstep; exact hstep
    rw [pow_succ', pow_mul]
    calc (|(∑ x : G, f x) / (Fintype.card G : ℝ)| ^ 2) ^ (2 ^ Ys.length)
        ≤ ((∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ)) ^ (2 ^ Ys.length) :=
          pow_le_pow_left₀ (sq_nonneg _) hstep' _
      _ ≤ (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| ^ (2 ^ Ys.length)) / (FY.card : ℝ) :=
          avg_pow_two_pow_le FY hFY_ne _ (fun _ _ => abs_nonneg _) Ys.length
      _ ≤ (∑ y ∈ FY, (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
            ∑ δ ∈ listProd Ys, |(∑ x : G, deltaListR δ (deltaOneR y f) x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => ih (deltaOneR y f))) (Nat.cast_nonneg _)
      _ = (1 / (subgroupCard Y : ℝ)) * (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
            ∑ δ ∈ listProd (Y :: Ys), |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
          rw [← Finset.mul_sum, hFY_card, sum_listProd_cons]; simp only [deltaListR]; ring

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
      ≤ ((∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ)) ^ (2 ^ Ys.length) :=
        pow_le_pow_left₀ (sq_nonneg _) hstep' _
    _ ≤ (∑ y ∈ FY, |(∑ x : G, deltaOneR y f x) / (Fintype.card G : ℝ)| ^ (2 ^ Ys.length)) / (FY.card : ℝ) :=
        avg_pow_two_pow_le FY hFY_ne _ (fun _ _ => abs_nonneg _) Ys.length
    _ ≤ (∑ y ∈ FY, (Ys.map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
          ∑ δ ∈ listProd Ys, |(∑ x : G, deltaListR δ (deltaOneR y f) x) / (Fintype.card G : ℝ)|) / (FY.card : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => iteratedSubgroupCS Ys (deltaOneR y f))) (Nat.cast_nonneg _)
    _ = ((Y₀ :: Ys).map (fun Z => (1 : ℝ) / (subgroupCard Z : ℝ))).prod *
          ∑ δ ∈ listProd (Y₀ :: Ys), |(∑ x : G, deltaListR δ f x) / (Fintype.card G : ℝ)| := by
        rw [← Finset.mul_sum, hFY_card, sum_listProd_cons]; simp only [List.map_cons, List.prod_cons, deltaListR]; ring

/-! ## §2. Exact Congruence & Divisibility Counts in `Y_FN(B)`, `Y_0(R)`, and `Y_FN(Q_*)` -/

section CongruenceCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
theorem eq_zero_of_dvd_of_mem_degreeLTK {P f : K[X]} (_hPm : P.Monic)
    (hf : f ∈ Polynomial.degreeLT K P.natDegree) (hdvd : P ∣ f) : f = 0 := by
  by_contra h0
  have hle := Polynomial.natDegree_le_of_dvd hdvd h0
  have hlt := Polynomial.mem_degreeLT.mp hf
  rw [Polynomial.degree_eq_natDegree h0] at hlt
  have hnat : f.natDegree < P.natDegree := WithBot.coe_lt_coe.mp hlt
  omega

/-- Exact count of `w ∈ degreeLT K N` congruent to `r` mod `P`: at most `q^N / q^{deg P} + 1`. -/
theorem card_degreeLTK_congr_le {N : ℕ} {P : K[X]} (hPm : P.Monic) (r : K[X]) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter (fun w => P ∣ w.1 - r)).card ≤
      qK K ^ N / qK K ^ P.natDegree + 1 := by
  let : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  by_cases hNP : N < P.natDegree
  · have hle1 : ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
        (fun w => P ∣ w.1 - r)).card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun w₁ hw₁ w₂ hw₂ => ?_)
      have hdiff : P ∣ w₁.1 - w₂.1 := by
        rw [show w₁.1 - w₂.1 = (w₁.1 - r) - (w₂.1 - r) by ring]
        exact dvd_sub (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
      have hmem : w₁.1 - w₂.1 ∈ Polynomial.degreeLT K P.natDegree := by
        rw [Polynomial.mem_degreeLT]
        exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
          (max_lt (lt_trans (Polynomial.mem_degreeLT.mp w₁.2) (WithBot.coe_lt_coe.mpr hNP))
            (lt_trans (Polynomial.mem_degreeLT.mp w₂.2) (WithBot.coe_lt_coe.mpr hNP)))
      exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hPm hmem hdiff))
    exact hle1.trans (Nat.le_add_left 1 _)
  · push Not at hNP
    set r₀ := r %ₘ P
    have hr0_dvd : P ∣ r - r₀ := ⟨r /ₘ P, by linear_combination (Polynomial.modByMonic_add_div r P).symm⟩
    have hr0_mem : r₀ ∈ Polynomial.degreeLT K N := by
      rw [Polynomial.mem_degreeLT]
      by_cases hP1 : P = 1
      · rw [show r₀ = 0 by simp [r₀, hP1], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt r hPm hP1) hNP))
    have hq_mem : ∀ w ∈ (Finset.univ : Finset (Polynomial.degreeLT K N)).filter (fun w => P ∣ w.1 - r),
        (w.1 - r₀) /ₘ P ∈ Polynomial.degreeLT K (N - P.natDegree) := by
      intro w hw; rw [Polynomial.mem_degreeLT]
      by_cases h0 : (w.1 - r₀) /ₘ P = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hd' : P ∣ w.1 - r₀ := by
          simpa [show (w.1 - r) + (r - r₀) = w.1 - r₀ by ring] using dvd_add (Finset.mem_filter.mp hw).2 hr0_dvd
        have hmul : P * ((w.1 - r₀) /ₘ P) = w.1 - r₀ := by
          have hm0 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hd'
          have hdiv := Polynomial.modByMonic_add_div (w.1 - r₀) P
          rw [hm0, zero_add] at hdiv; exact hdiv
        have hne : w.1 - r₀ ≠ 0 := by rw [← hmul]; exact mul_ne_zero hPm.ne_zero h0
        have hlt := Polynomial.mem_degreeLT.mp (sub_mem w.2 hr0_mem)
        rw [Polynomial.degree_eq_natDegree hne] at hlt
        have hdeg : (w.1 - r₀).natDegree < N := WithBot.coe_lt_coe.mp hlt
        rw [← hmul, Polynomial.natDegree_mul hPm.ne_zero h0] at hdeg
        rw [Polynomial.degree_eq_natDegree h0]
        exact_mod_cast (show ((w.1 - r₀) /ₘ P).natDegree < N - P.natDegree by omega)
    let : Fintype (Polynomial.degreeLT K (N - P.natDegree)) := fintypeDegreeLTK K _
    let f : Polynomial.degreeLT K N → Polynomial.degreeLT K (N - P.natDegree) :=
      fun w => if h : P ∣ w.1 - r then ⟨(w.1 - r₀) /ₘ P, hq_mem w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)⟩ else 0
    have hinj : ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter (fun w => P ∣ w.1 - r)).card ≤
        (Finset.univ : Finset (Polynomial.degreeLT K (N - P.natDegree))).card := by
      refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
      have hq : (w₁.1 - r₀) /ₘ P = (w₂.1 - r₀) /ₘ P := by simpa [f, h1, h2] using congrArg Subtype.val heq
      have hd1 : P ∣ w₁.1 - r₀ := by simpa [show (w₁.1 - r) + (r - r₀) = w₁.1 - r₀ by ring] using dvd_add h1 hr0_dvd
      have hd2 : P ∣ w₂.1 - r₀ := by simpa [show (w₂.1 - r) + (r - r₀) = w₂.1 - r₀ by ring] using dvd_add h2 hr0_dvd
      have e1 := Polynomial.modByMonic_add_div (w₁.1 - r₀) P
      have e2 := Polynomial.modByMonic_add_div (w₂.1 - r₀) P
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hd1, zero_add] at e1
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hd2, zero_add] at e2
      exact Subtype.ext (sub_left_inj.mp (e1.symm.trans (by rw [hq]; exact e2)))
    rw [Finset.card_univ, card_degreeLTK] at hinj
    have hpow_div : qK K ^ (N - P.natDegree) = qK K ^ N / qK K ^ P.natDegree := by
      have hmul : qK K ^ N = qK K ^ P.natDegree * qK K ^ (N - P.natDegree) := by
        rw [← pow_add, Nat.add_sub_of_le hNP]
      rw [hmul, Nat.mul_div_right _ (Nat.pow_pos qK_pos)]
    omega

/-- Exact congruence bound in `Y_FN(B)` over `K[X]`. -/
theorem card_frobNormK_congr_le {α β : ℕ} (_hbal : α = β ∨ α = β + 1)
    {B P : K[X]} (_hBm : B.Monic) (hPm : P.Monic) (hcpr : IsCoprime B P)
    (_hBd : B.natDegree ≤ α + β) (t : K[X]) :
    ((frobNormSubspaceK α β B).filter (fun δ => P ∣ frobNormMapK δ - t ^ 2)).card ≤
      qK K ^ (α + β - B.natDegree) / qK K ^ P.natDegree + 1 := by
  let : Fintype (Polynomial.degreeLT K (α + β - B.natDegree)) := fintypeDegreeLTK K _
  obtain ⟨u, v, huv⟩ := hcpr
  have hBinv : P ∣ B * u - 1 := ⟨-v, by linear_combination huv⟩
  unfold frobNormSubspaceK; rw [Finset.filter_image]
  calc ((Finset.univ.filter (fun w : Polynomial.degreeLT K (α + β - B.natDegree) =>
          P ∣ frobNormMapK (splitPairK (B * w.1)) - t ^ 2)).image (fun w => splitPairK (B * w.1))).card
      ≤ (Finset.univ.filter (fun w : Polynomial.degreeLT K (α + β - B.natDegree) =>
          P ∣ frobNormMapK (splitPairK (B * w.1)) - t ^ 2)).card := Finset.card_image_le
    _ ≤ (Finset.univ.filter (fun w : Polynomial.degreeLT K (α + β - B.natDegree) =>
          P ∣ w.1 - u * t ^ 2)).card := by
        refine Finset.card_le_card (fun w hw => ?_)
        have hd := (Finset.mem_filter.mp hw).2; rw [frobNormMapK_splitPairK] at hd
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
        rw [show w.1 - u * t ^ 2 = u * (B * w.1 - t ^ 2) - (B * u - 1) * w.1 by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left hBinv w.1)
    _ ≤ qK K ^ (α + β - B.natDegree) / qK K ^ P.natDegree + 1 := card_degreeLTK_congr_le hPm (u * t ^ 2)

/-- Step-0 subspace `Y_0(R) = R · (degreeLT K (α - deg R) × degreeLT K (β - deg R))`. -/
noncomputable def rSubspaceK (α β : ℕ) (R : K[X]) : Finset (K[X] × K[X]) :=
  letI : Fintype (Polynomial.degreeLT K (α - R.natDegree)) := fintypeDegreeLTK K _
  letI : Fintype (Polynomial.degreeLT K (β - R.natDegree)) := fintypeDegreeLTK K _
  (Finset.univ : Finset (Polynomial.degreeLT K (α - R.natDegree) ×
      Polynomial.degreeLT K (β - R.natDegree))).image (fun p => (R * p.1.1, R * p.2.1))

omit [CharP K 2] in
theorem card_rSubspaceK {α β : ℕ} {R : K[X]} (hRm : R.Monic)
    (hRA : R.natDegree ≤ α) (hRB : R.natDegree ≤ β) :
    (rSubspaceK α β R).card = qK K ^ (α + β - 2 * R.natDegree) := by
  unfold rSubspaceK
  let : Fintype (Polynomial.degreeLT K (α - R.natDegree)) := fintypeDegreeLTK K _
  let : Fintype (Polynomial.degreeLT K (β - R.natDegree)) := fintypeDegreeLTK K _
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_univ, Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; congr 1; omega
  · intro _ _ hpq
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ hRm.ne_zero (congrArg Prod.fst hpq)))
      (Subtype.ext (mul_left_cancel₀ hRm.ne_zero (congrArg Prod.snd hpq)))

/-- Exact congruence bound in `Y_0(R)` over `K[X]`. -/
theorem card_rSubspaceK_congr_le {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {R P : K[X]} (_hRm : R.Monic) (hPm : P.Monic) (hcpr : IsCoprime R P)
    (hRA : R.natDegree ≤ α) (hRB : R.natDegree ≤ β) (t : K[X]) :
    ((rSubspaceK α β R).filter (fun δ => P ∣ frobNormMapK δ - t ^ 2)).card ≤
      qK K ^ (α + β - 2 * R.natDegree) / qK K ^ P.natDegree + 1 := by
  let : Fintype (Polynomial.degreeLT K (α - R.natDegree)) := fintypeDegreeLTK K _
  let : Fintype (Polynomial.degreeLT K (β - R.natDegree)) := fintypeDegreeLTK K _
  let : Fintype (Polynomial.degreeLT K (α + β - 2 * R.natDegree)) := fintypeDegreeLTK K _
  have hcpr2 : IsCoprime (R ^ 2) P := hcpr.pow_left
  obtain ⟨u, v, huv⟩ := hcpr2
  have hRinv : P ∣ R ^ 2 * u - 1 := ⟨-v, by linear_combination huv⟩
  have hbal' : α - R.natDegree = β - R.natDegree ∨ α - R.natDegree = (β - R.natDegree) + 1 := by omega
  have hdim : (α - R.natDegree) + (β - R.natDegree) = α + β - 2 * R.natDegree := by omega
  unfold rSubspaceK; rw [Finset.filter_image]
  let g : (Polynomial.degreeLT K (α - R.natDegree) × Polynomial.degreeLT K (β - R.natDegree)) →
      Polynomial.degreeLT K (α + β - 2 * R.natDegree) := fun p =>
    ⟨frobNormMapK (p.1.1, p.2.1), by
      rw [← hdim]
      exact (mem_subBoxK_zero_iff_frobNormMapK_mem hbal' (p.1.1, p.2.1)).mp
        (mem_subBoxK_iff.mpr ⟨by simp, by simp⟩)⟩
  have hginj : Function.Injective g := fun _ _ h => by
    have h1 := frobNormMapK_injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h1)) (Subtype.ext (congrArg Prod.snd h1))
  calc ((Finset.univ.filter (fun p : Polynomial.degreeLT K (α - R.natDegree) ×
          Polynomial.degreeLT K (β - R.natDegree) =>
          P ∣ frobNormMapK (R * p.1.1, R * p.2.1) - t ^ 2)).image (fun p => (R * p.1.1, R * p.2.1))).card
      ≤ (Finset.univ.filter (fun p : Polynomial.degreeLT K (α - R.natDegree) ×
          Polynomial.degreeLT K (β - R.natDegree) =>
          P ∣ frobNormMapK (R * p.1.1, R * p.2.1) - t ^ 2)).card := Finset.card_image_le
    _ ≤ ((Finset.univ : Finset (Polynomial.degreeLT K (α + β - 2 * R.natDegree))).filter
          (fun w => P ∣ w.1 - u * t ^ 2)).card := by
        refine Finset.card_le_card_of_injOn g ?_ (fun _ _ _ _ h => hginj h)
        intro p hp; have hd := (Finset.mem_filter.mp hp).2
        have hfn : frobNormMapK (R * p.1.1, R * p.2.1) = R ^ 2 * frobNormMapK (p.1.1, p.2.1) := by
          unfold frobNormMapK; ring
        rw [hfn] at hd
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have heq : (g p).1 - u * t ^ 2 = u * (R ^ 2 * (g p).1 - t ^ 2) - (R ^ 2 * u - 1) * (g p).1 := by
          dsimp only [g]; ring
        rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left hRinv _)
    _ ≤ qK K ^ (α + β - 2 * R.natDegree) / qK K ^ P.natDegree + 1 := card_degreeLTK_congr_le hPm (u * t ^ 2)

/-- Zero-loss prime divisibility count in `Y_FN(Q)` over `K[X]`. -/
theorem card_frobNormK_dvd_snd_le {α β : ℕ} {Q P : K[X]}
    (hQm : Q.Monic) (hQsqf : Squarefree Q) (hP : P ∈ irredSuppK Q) :
    ((frobNormSubspaceK α β Q).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card * qK K ^ P.natDegree ≤
      qK K ^ (α + β - Q.natDegree) := by
  set N := α + β - Q.natDegree
  let : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  have hPr : Prime P := prime_of_mem_irredSuppK hP
  have hPm : P.Monic := monic_of_mem_irredSuppK hP
  have hPQ : P ∣ Q := (dvd_iff_multK_pos hPm hPr hQm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
  have hP2Q : ¬ P ^ 2 ∣ Q := fun h2 => hPr.not_isUnit (hQsqf P (by rwa [sq] at h2))
  have hdvd_w : ∀ w : Polynomial.degreeLT K N,
      splitPairK (Q * w.1) ≠ 0 → P ∣ (splitPairK (Q * w.1)).2 → w.1 ≠ 0 ∧ P ∣ w.1 := by
    intro w hne hPd2
    have hw0 : w.1 ≠ 0 := fun h0 => hne (by
      rw [h0, mul_zero]; apply frobNormMapK_injective; rw [frobNormMapK_splitPairK, frobNormMapK_zero])
    refine ⟨hw0, ?_⟩
    set δ := splitPairK (Q * w.1)
    have hN : δ.1 ^ 2 + Polynomial.X * δ.2 ^ 2 = Q * w.1 := frobNormMapK_splitPairK (Q * w.1)
    have hPd1sq : P ∣ δ.1 ^ 2 := by
      have h1 : P ∣ Q * w.1 := dvd_mul_of_dvd_left hPQ w.1
      have h2 : P ∣ Polynomial.X * δ.2 ^ 2 := dvd_mul_of_dvd_right (dvd_pow hPd2 (by decide)) _
      rw [show δ.1 ^ 2 = Q * w.1 - Polynomial.X * δ.2 ^ 2 by linear_combination hN]
      exact dvd_sub h1 h2
    have hPd1 : P ∣ δ.1 := hPr.dvd_of_dvd_pow hPd1sq
    have hP2N : P ^ 2 ∣ Q * w.1 := by
      rw [← hN]; exact dvd_add (pow_dvd_pow_of_dvd hPd1 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPd2 2) _)
    obtain ⟨Q', hQ'⟩ := hPQ
    have hPnotQ' : ¬ P ∣ Q' := fun ⟨k, hk⟩ => hP2Q ⟨k, by rw [hQ', hk]; ring⟩
    have hPw : P ∣ Q' * w.1 := by
      obtain ⟨k, hk⟩ := hP2N
      exact ⟨k, mul_left_cancel₀ hPr.ne_zero (by rw [← mul_assoc, ← hQ', hk, sq, mul_assoc])⟩
    exact (hPr.dvd_or_dvd hPw).resolve_left hPnotQ'
  have hle_w : ((frobNormSubspaceK α β Q).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card ≤
      ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter (fun w => w.1 ≠ 0 ∧ P ∣ w.1)).card := by
    unfold frobNormSubspaceK; rw [Finset.filter_image]
    exact Finset.card_image_le.trans (Finset.card_le_card (fun w hw =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hdvd_w w (Finset.mem_filter.mp hw).2.1 (Finset.mem_filter.mp hw).2.2⟩))
  by_cases hNP : N < P.natDegree
  · have hemp : ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter (fun w => w.1 ≠ 0 ∧ P ∣ w.1)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro w hw
      obtain ⟨hw0, hPw⟩ := (Finset.mem_filter.mp hw).2
      have hmem : w.1 ∈ Polynomial.degreeLT K P.natDegree :=
        Polynomial.mem_degreeLT.mpr (lt_trans (Polynomial.mem_degreeLT.mp w.2) (WithBot.coe_lt_coe.mpr hNP))
      exact hw0 (eq_zero_of_dvd_of_mem_degreeLTK hPm hmem hPw)
    rw [hemp, Finset.card_empty] at hle_w
    rw [Nat.eq_zero_of_le_zero hle_w, zero_mul]; exact Nat.zero_le _
  · push Not at hNP
    let : Fintype (Polynomial.degreeLT K (N - P.natDegree)) := fintypeDegreeLTK K _
    have hcnt : ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
        (fun w => w.1 ≠ 0 ∧ P ∣ w.1)).card ≤ qK K ^ (N - P.natDegree) := by
      have hsub : (Finset.univ : Finset (Polynomial.degreeLT K N)).filter (fun w => w.1 ≠ 0 ∧ P ∣ w.1) ⊆
          (Finset.univ : Finset (Polynomial.degreeLT K (N - P.natDegree))).image
            (fun q => ⟨P * q.1, by
              rw [Polynomial.mem_degreeLT]
              by_cases hq0 : q.1 = 0
              · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
              · have hqd : q.1.natDegree < N - P.natDegree := by
                  have := Polynomial.mem_degreeLT.mp q.2
                  rw [Polynomial.degree_eq_natDegree hq0] at this; exact WithBot.coe_lt_coe.mp this
                rw [Polynomial.degree_eq_natDegree (mul_ne_zero hPm.ne_zero hq0),
                  Polynomial.natDegree_mul hPm.ne_zero hq0]
                exact_mod_cast (show P.natDegree + q.1.natDegree < N by omega)⟩) := by
        intro w hw; obtain ⟨hw0, ⟨q, hq⟩⟩ := (Finset.mem_filter.mp hw).2
        have hq0 : q ≠ 0 := fun h0 => hw0 (by rw [hq, h0, mul_zero])
        have hqmem : q ∈ Polynomial.degreeLT K (N - P.natDegree) := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hq0]
          have hlt := Polynomial.mem_degreeLT.mp w.2
          rw [Polynomial.degree_eq_natDegree hw0, hq, Polynomial.natDegree_mul hPm.ne_zero hq0] at hlt
          have hnat : P.natDegree + q.natDegree < N := WithBot.coe_lt_coe.mp hlt
          exact_mod_cast (show q.natDegree < N - P.natDegree by omega)
        exact Finset.mem_image.mpr ⟨⟨q, hqmem⟩, Finset.mem_univ _, Subtype.ext hq.symm⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Polynomial.degreeLT K (N - P.natDegree))).card := Finset.card_image_le
        _ = qK K ^ (N - P.natDegree) := by rw [Finset.card_univ, card_degreeLTK]
    calc _ ≤ qK K ^ (N - P.natDegree) * qK K ^ P.natDegree := Nat.mul_le_mul_right _ (hle_w.trans hcnt)
      _ = qK K ^ N := by rw [← pow_add, Nat.sub_add_cancel hNP]

/-! ## §3. Injective Fourier Completion on `subBoxK α β x₀` modulo `Q_*` -/

omit [Fintype K] [CharP K 2] in
theorem eq_prod_irredSuppK_of_monic_sqf {Qstar : K[X]}
    (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar) :
    Qstar = ∏ P ∈ irredSuppK Qstar, P := by
  have h1 := monic_eq_prod_irredSuppK hQmon
  conv_lhs => rw [h1]
  refine Finset.prod_congr rfl (fun P hP => ?_)
  have hPr : Prime P := prime_of_mem_irredSuppK hP
  have hpos : 0 < multK Qstar P := multK_pos_of_mem_irredSuppK hP
  have hle1 : multK Qstar P ≤ 1 := by
    by_contra hgt; push Not at hgt
    have h2 : P ^ 2 ∣ Qstar := (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hP) hPr hQmon.ne_zero 2).mpr hgt
    exact hPr.not_isUnit (hQsqf P (by rwa [sq] at h2))
  rw [show multK Qstar P = 1 by omega, pow_one]

/-- **Injective Fourier completion on `subBoxK α β x₀` modulo `Q_*`** over `K[X]`:
`|∑_{x ∈ subBoxK α β x₀} deltaList (ds ++ [δk]) (chiProdK Q_*) x| ≤ (2^{k+1} L)^{ω(Q_*)} · q^{deg Q_*}`. -/
theorem abs_subBoxK_delta_chiProdK_le {α β L : ℕ} (x₀ : K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {Qstar : K[X]} (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar)
    (hQA : α ≤ Qstar.natDegree) (hQB : β ≤ Qstar.natDegree)
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X]) (hku : Qstar ∣ frobNormMapK δk)
    (hgood : ∀ P ∈ irredSuppK Qstar,
      P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).card ≤ L ∧
      (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
      ¬ (P ∣ δk.2) ∧
      ∀ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
        let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
        (iterSymmDiff (ds.map (poleCoordK P)) (poleSetK P (compU P))).Nonempty) :
    |(∑ x ∈ subBoxK α β x₀, (deltaList (ds ++ [δk]) (chiProdK compM compU Qstar) x : ℝ))| ≤
      ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ)) ^ (irredSuppK Qstar).card * (qK K : ℝ) ^ Qstar.natDegree := by
  set S := irredSuppK Qstar
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK hP
  have hS_cop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
        (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
  have hQeq : Qstar = ∏ P ∈ S, P := eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf
  have hQdeg_sum : Qstar.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hQeq]; exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  let χ : K[X] → (K[X] × K[X]) → ℤ :=
    fun P x => deltaList (ds ++ [δk]) (chiMultiPK (compM P) (compU P) P) x
  have hχ_per : ∀ P ∈ S, ∀ x : K[X] × K[X], χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := by
    intro P hP x; dsimp only [χ]; rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    have hPm := hS_mon P hP
    rw [chiMultiPK_modByMonic _ _ hPm, chiMultiPK_modByMonic _ _ hPm (((x.1 %ₘ P, x.2 %ₘ P) + _))]
    congr 1; apply Prod.ext
    · rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hPm]
      have hsp := Polynomial.modByMonic_add_div x.1 P
      exact ⟨x.1 /ₘ P, by change (x.1 + (bitShiftSum (ds ++ [δk]) ε).1) - (x.1 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).1) = _; linear_combination hsp.symm⟩
    · rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hPm]
      have hsp := Polynomial.modByMonic_add_div x.2 P
      exact ⟨x.2 /ₘ P, by change (x.2 + (bitShiftSum (ds ++ [δk]) ε).2) - (x.2 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).2) = _; linear_combination hsp.symm⟩
  have hprod_eq : deltaList (ds ++ [δk]) (chiProdK compM compU Qstar) = fun x => ∏ P ∈ S, χ P x :=
    funext (fun x => deltaList_finset_prod (ds ++ [δk]) S _ x)
  have hprod_per : ∀ x : K[X] × K[X],
      deltaList (ds ++ [δk]) (chiProdK compM compU Qstar) x =
        deltaList (ds ++ [δk]) (chiProdK compM compU Qstar) (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := by
    intro x; rw [hprod_eq]; refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPm := hS_mon P hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    have hmod : ∀ p : K[X], (p %ₘ Qstar) %ₘ P = p %ₘ P := fun p => by
      rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hPm]
      have hsp := Polynomial.modByMonic_add_div p Qstar
      exact dvd_trans hPQ ⟨-(p /ₘ Qstar), by linear_combination hsp⟩
    calc χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := hχ_per P hP x
      _ = χ P ((x.1 %ₘ Qstar) %ₘ P, (x.2 %ₘ Qstar) %ₘ P) := by rw [hmod, hmod]
      _ = χ P (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := (hχ_per P hP (x.1 %ₘ Qstar, x.2 %ₘ Qstar)).symm
  refine subBox_fourier_completion_K hQmon hQA hQB x₀ _ hprod_per _ (fun u v => ?_)
  rw [hprod_eq]
  have hW_crt : |(localWalshK (∏ P ∈ S, P) (fun x => ∏ P ∈ S, χ P x) u v : ℝ)| ≤
      ∏ P ∈ S, ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree) := by
    refine abs_localWalshK_finset_prod_le S id χ
      (fun P => (2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree)
      hS_mon hS_cop hχ_per (fun P hP u' v' => ?_) u v
    obtain ⟨hP1, hP2, hUL, hUinj, hnd2, hne⟩ := hgood P hP
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    let : Fact (Irreducible P) := ⟨hIrr⟩
    let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have hb := abs_localWalshK_deltaList_chiMultiPK_le (hS_mon P hP) hIrr hP1 hP2 hUinj ds δk
      (dvd_trans hPQ hku) hnd2 (hne hIrr) u' v'
    have hbR : |(localWalshK P (χ P) u' v' : ℝ)| ≤
        (2 : ℝ) ^ (ds.length + 1) * ((compU P).card : ℝ) * (qK K : ℝ) ^ P.natDegree := by
      exact_mod_cast hb
    exact hbR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hUL) (by positivity)) (by positivity))
  rw [← hQeq] at hW_crt
  refine hW_crt.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hQdeg_sum]

end CongruenceCounts

end Char2Chowla.Part27b1A
