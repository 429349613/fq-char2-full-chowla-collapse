/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25b1BooleanANFAndDiff
import Char2Chowla.Part25b2ZeroExtraStepQuadSarnak

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25b3A: `k`-Wise Independent Smooth-Part Tail & Extra-Step VdC Numerics

Helper module for `Part25b3GeneralANFSarnak`:
1. `splitVdCRhsD`: extra-step split VdC RHS for arbitrary ANF degree `D`.
2. `kwise_smooth_tail_bound`: elementary `k`-wise independence smooth-part tail
   `#{M ∈ MonicDeg d : deg(j0SmoothSqf j₀ M) > D₀} / 2^d ≤ 8 · 2^{-⌊D₀/(2 j₀)⌋}` (zero `j₀²` loss).
3. `geom_inv_le_three_mul`, `extraStepVdCRHS_le_of_params`, and `exists_large_R_params_extra`.

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25b3A

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25b1
open Char2Chowla.Part25b2A
open Char2Chowla.Part25b2
open scoped Classical

/-! ## §1. Extra-Step Split VdC RHS -/

/-- Extra-step split VdC RHS for ANF degree `D` (`e = D - (3 * S.Bs.length + 2)`). -/
noncomputable def splitVdCRhsD {L m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]}
    (S : AdmissibleSplit h F₁ m_box j₀) (D : ℕ) : ℝ :=
  let e := D - (3 * S.Bs.length + 2)
  let k_eff := 3 * S.Bs.length + 1 + e
  let E_ind_e := (2 : ℝ) ^ (k_eff - 3) * (L : ℝ) *
    ∑ r : Fin S.Bs.length, ∑ P ∈ Char2Chowla.Part17a.irredSupp S.Bs[r.1], (2 : ℝ) ^ (-(P.natDegree : ℤ))
  let maxBInv := (Finset.univ : Finset (Fin S.Bs.length)).fold max (0 : ℝ)
    (fun r : Fin S.Bs.length => (2 : ℝ) ^ (-(m_box - S.Bs[r.1].natDegree : ℤ)))
  let ω := (Char2Chowla.Part17a.irredSupp S.Qstar).card
  let diag := (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))
  let stab_e := (ω : ℝ) * (2 : ℝ) ^ k_eff * (L : ℝ) *
    ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxBInv)
  let walsh_e := ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind_e + Real.sqrt (diag + divT + stab_e + walsh_e)) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ))

/-! ## §2. Elementary `k`-Wise Independent Smooth-Part Tail (Zero `j₀²` Loss) -/

private noncomputable def kwiseMoment (w p : (ZMod 2)[X] → ℝ) (S : Finset (ZMod 2)[X]) (r : ℕ) : ℝ :=
  (1 / (Nat.factorial r : ℝ)) *
    ∑ f ∈ Fintype.piFinset (fun _ : Fin r => S),
      (∏ i : Fin r, w (f i)) * (∏ P ∈ (Finset.univ : Finset (Fin r)).image f, p P)

private theorem kwiseMoment_nonneg {w p : (ZMod 2)[X] → ℝ} (hw : ∀ P, 0 ≤ w P) (hp : ∀ P, 0 ≤ p P)
    (S : Finset (ZMod 2)[X]) (r : ℕ) : 0 ≤ kwiseMoment w p S r :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (Finset.prod_nonneg (fun _ _ => hw _)) (Finset.prod_nonneg (fun _ _ => hp _))))

private theorem kwiseMoment_zero (w p : (ZMod 2)[X] → ℝ) (S : Finset (ZMod 2)[X]) :
    kwiseMoment w p S 0 = 1 := by
  unfold kwiseMoment; simp

private theorem kwiseMoment_empty (w p : (ZMod 2)[X] → ℝ) {r : ℕ} (hr : 1 ≤ r) :
    kwiseMoment w p ∅ r = 0 := by
  unfold kwiseMoment
  have hemp : Fintype.piFinset (fun _ : Fin r => (∅ : Finset (ZMod 2)[X])) = ∅ := by
    ext f; simp only [Fintype.mem_piFinset, Finset.notMem_empty, iff_false]
    intro h; exact h ⟨0, by omega⟩
  rw [hemp, Finset.sum_empty, mul_zero]

private theorem kwiseMoment_insert_fiber (w p : (ZMod 2)[X] → ℝ) {a : (ZMod 2)[X]} {S : Finset (ZMod 2)[X]}
    (ha : a ∉ S) {r : ℕ} (A : Finset (Fin r)) (hAne' : A ≠ ∅) :
    (∑ f ∈ (Fintype.piFinset (fun _ : Fin r => insert a S)).filter
        (fun f => (Finset.univ : Finset (Fin r)).filter (fun i => f i = a) = A),
      (∏ i : Fin r, w (f i)) * (∏ P ∈ (Finset.univ : Finset (Fin r)).image f, p P)) =
    p a * (w a) ^ A.card * ∑ g ∈ Fintype.piFinset (fun _ : Fin (r - A.card) => S),
      (∏ k : Fin (r - A.card), w (g k)) * (∏ P ∈ (Finset.univ : Finset (Fin (r - A.card))).image g, p P) := by
  set j := A.card
  have hcard_c : Fintype.card {i : Fin r // i ∉ A} = r - j := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let e : {i : Fin r // i ∉ A} ≃ Fin (r - j) := Fintype.equivFinOfCardEq hcard_c
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun f _ => fun k => f (e.symm k).1) ?_ ?_ ?_ ?_
  · intro f hf
    have hm := Finset.mem_filter.mp hf
    refine Fintype.mem_piFinset.mpr (fun k => ?_)
    have hne : f (e.symm k).1 ≠ a := by
      intro heq
      have hmem : (e.symm k).1 ∈ (Finset.univ : Finset (Fin r)).filter (fun i => f i = a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hm.2] at hmem; exact (e.symm k).2 hmem
    exact (Finset.mem_insert.mp (Fintype.mem_piFinset.mp hm.1 (e.symm k).1)).resolve_left hne
  · intro f₁ h1 f₂ h2 heq
    have hm1 := (Finset.mem_filter.mp h1).2; have hm2 := (Finset.mem_filter.mp h2).2
    funext i
    by_cases hi : i ∈ A
    · have ha1 : f₁ i = a := (Finset.mem_filter.mp (show i ∈ (Finset.univ : Finset (Fin r)).filter (fun i => f₁ i = a) by rwa [hm1])).2
      have ha2 : f₂ i = a := (Finset.mem_filter.mp (show i ∈ (Finset.univ : Finset (Fin r)).filter (fun i => f₂ i = a) by rwa [hm2])).2
      rw [ha1, ha2]
    · have hk := congrFun heq (e ⟨i, hi⟩)
      simpa only [Equiv.symm_apply_apply] using hk
  · intro g hg
    refine ⟨fun i => if hi : i ∈ A then a else g (e ⟨i, hi⟩), Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => by
        by_cases hi : i ∈ A
        · simp [hi]
        · simp [hi, Fintype.mem_piFinset.mp hg _]), ?_⟩, ?_⟩
    · ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ A
      · simp [hi]
      · rw [dite_eq_right (fun h => absurd h hi)]
        exact ⟨fun heq => absurd (heq ▸ Fintype.mem_piFinset.mp hg _) ha, fun h => absurd h hi⟩
    · funext k; simp [(e.symm k).2]
  · intro f hf
    have hm := Finset.mem_filter.mp hf
    have hfA : ∀ i ∈ A, f i = a := fun i hi =>
      (Finset.mem_filter.mp (show i ∈ (Finset.univ : Finset (Fin r)).filter (fun i => f i = a) by rwa [hm.2])).2
    have hw_split : (∏ i : Fin r, w (f i)) = (w a) ^ j * ∏ k : Fin (r - j), w (f (e.symm k).1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A)]
      have h1 : (∏ i ∈ Finset.univ.filter (· ∈ A), w (f i)) = (w a) ^ j := by
        have hfeq : Finset.univ.filter (· ∈ A) = A := by ext i; simp
        rw [hfeq, Finset.prod_congr rfl (fun i hi => by rw [hfA i hi]), Finset.prod_const]
      have h2 : (∏ i ∈ Finset.univ.filter (· ∉ A), w (f i)) = ∏ k : Fin (r - j), w (f (e.symm k).1) := by
        refine Finset.prod_bij (fun i hi => e ⟨i, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val (e.injective h))
          (fun k _ => ⟨(e.symm k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e.symm k).2⟩, by simp⟩)
          (fun _ _ => by simp)
      rw [h1, h2]
    have himg : (Finset.univ : Finset (Fin r)).image f =
        insert a ((Finset.univ : Finset (Fin (r - j))).image (fun k => f (e.symm k).1)) := by
      ext P; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i ∈ A
        · exact Or.inl (hfA i hi)
        · exact Or.inr ⟨e ⟨i, hi⟩, by simp⟩
      · rintro (rfl | ⟨k, rfl⟩)
        · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hAne'
          exact ⟨i₀, hfA i₀ hi₀⟩
        · exact ⟨(e.symm k).1, rfl⟩
    have hanot : a ∉ (Finset.univ : Finset (Fin (r - j))).image (fun k => f (e.symm k).1) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro k heq
      have hmem : (e.symm k).1 ∈ (Finset.univ : Finset (Fin r)).filter (fun i => f i = a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      rw [hm.2] at hmem; exact (e.symm k).2 hmem
    rw [hw_split, himg, Finset.prod_insert hanot]; ring

private theorem kwiseMoment_insert_eq (w p : (ZMod 2)[X] → ℝ) {a : (ZMod 2)[X]} {S : Finset (ZMod 2)[X]}
    (ha : a ∉ S) (r : ℕ) :
    kwiseMoment w p (insert a S) r =
      kwiseMoment w p S r +
        ∑ j ∈ Finset.Icc 1 r, (p a * (w a) ^ j / (Nat.factorial j : ℝ)) * kwiseMoment w p S (r - j) := by
  unfold kwiseMoment
  have hfib : (∑ f ∈ Fintype.piFinset (fun _ : Fin r => insert a S),
        (∏ i : Fin r, w (f i)) * (∏ P ∈ (Finset.univ : Finset (Fin r)).image f, p P)) =
      ∑ A : Finset (Fin r),
        ∑ f ∈ (Fintype.piFinset (fun _ : Fin r => insert a S)).filter
            (fun f => (Finset.univ : Finset (Fin r)).filter (fun i => f i = a) = A),
          (∏ i : Fin r, w (f i)) * (∏ P ∈ (Finset.univ : Finset (Fin r)).image f, p P) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun f : Fin r → (ZMod 2)[X] =>
      (Finset.univ : Finset (Fin r)).filter (fun i => f i = a)) (fun _ _ => Finset.mem_univ _)]
  have hA0 : (∑ f ∈ (Fintype.piFinset (fun _ : Fin r => insert a S)).filter
        (fun f => (Finset.univ : Finset (Fin r)).filter (fun i => f i = a) = ∅),
      (∏ i : Fin r, w (f i)) * (∏ P ∈ (Finset.univ : Finset (Fin r)).image f, p P)) =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => S),
        (∏ i : Fin r, w (f i)) * (∏ P ∈ (Finset.univ : Finset (Fin r)).image f, p P) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext f; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.filter_eq_empty_iff]
    exact ⟨fun ⟨h1, h2⟩ i => (h1 i).resolve_left (h2 (Finset.mem_univ i)),
      fun h => ⟨fun i => Or.inr (h i), by intro i _ hi; exact ha (hi ▸ h i)⟩⟩
  rw [hfib, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin r))), hA0, mul_add]
  congr 1
  have hgrp : (∑ A ∈ (Finset.univ : Finset (Finset (Fin r))).erase ∅,
        ∑ f ∈ (Fintype.piFinset (fun _ : Fin r => insert a S)).filter
            (fun f => (Finset.univ : Finset (Fin r)).filter (fun i => f i = a) = A),
          (∏ i : Fin r, w (f i)) * (∏ P ∈ (Finset.univ : Finset (Fin r)).image f, p P)) =
      ∑ j ∈ Finset.Icc 1 r, (r.choose j : ℝ) * (p a * (w a) ^ j *
        ∑ g ∈ Fintype.piFinset (fun _ : Fin (r - j) => S),
          (∏ k : Fin (r - j), w (g k)) * (∏ P ∈ (Finset.univ : Finset (Fin (r - j))).image g, p P)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 r) (fun A hA => by
      have hne : A ≠ ∅ := (Finset.mem_erase.mp hA).1
      exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne),
        (Finset.card_le_univ A).trans_eq (Fintype.card_fin r)⟩)]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hcard_j : ((Finset.univ.erase (∅ : Finset (Fin r))).filter (fun A => A.card = j)).card = r.choose j := by
      have heq : (Finset.univ.erase (∅ : Finset (Fin r))).filter (fun A => A.card = j) =
          Finset.powersetCard j (Finset.univ : Finset (Fin r)) := by
        ext A; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        have hj1 := (Finset.mem_Icc.mp hj).1
        exact ⟨fun h => h.2, fun h => ⟨fun h0 => by rw [h0, Finset.card_empty] at h; omega, h⟩⟩
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hcongr : ∀ A ∈ (Finset.univ.erase (∅ : Finset (Fin r))).filter (fun A => A.card = j),
        (∑ f ∈ (Fintype.piFinset (fun _ : Fin r => insert a S)).filter
            (fun f => (Finset.univ : Finset (Fin r)).filter (fun i => f i = a) = A),
          (∏ i : Fin r, w (f i)) * (∏ P ∈ (Finset.univ : Finset (Fin r)).image f, p P)) =
        p a * (w a) ^ j * ∑ g ∈ Fintype.piFinset (fun _ : Fin (r - j) => S),
          (∏ k : Fin (r - j), w (g k)) * (∏ P ∈ (Finset.univ : Finset (Fin (r - j))).image g, p P) := by
      intro A hA; have hm := Finset.mem_filter.mp hA; have hAj := hm.2
      rw [kwiseMoment_insert_fiber w p ha A (Finset.mem_erase.mp hm.1).1, hAj]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hcard_j, nsmul_eq_mul]
  rw [hgrp, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjr := (Finset.mem_Icc.mp hj).2
  have hch : (r.choose j : ℝ) * (Nat.factorial j : ℝ) * (Nat.factorial (r - j) : ℝ) = (Nat.factorial r : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjr
  have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfr : (Nat.factorial r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfrj : (Nat.factorial (r - j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - j))
  have hrat : (1 / (Nat.factorial r : ℝ)) * (r.choose j : ℝ) =
      (1 / (Nat.factorial j : ℝ)) * (1 / (Nat.factorial (r - j) : ℝ)) := by
    field_simp; linarith
  set Ssum := ∑ g ∈ Fintype.piFinset (fun _ : Fin (r - j) => S),
    (∏ k : Fin (r - j), w (g k)) * (∏ P ∈ (Finset.univ : Finset (Fin (r - j))).image g, p P)
  calc (1 / (Nat.factorial r : ℝ)) * ((r.choose j : ℝ) * (p a * (w a) ^ j * Ssum))
      = ((1 / (Nat.factorial r : ℝ)) * (r.choose j : ℝ)) * (p a * (w a) ^ j * Ssum) := by ring
    _ = ((1 / (Nat.factorial j : ℝ)) * (1 / (Nat.factorial (r - j) : ℝ))) * (p a * (w a) ^ j * Ssum) := by rw [hrat]
    _ = (p a * (w a) ^ j / (Nat.factorial j : ℝ)) * ((1 / (Nat.factorial (r - j) : ℝ)) * Ssum) := by ring

private theorem sum_kwiseMoment_le_prod {w p : (ZMod 2)[X] → ℝ} (hw : ∀ P, 0 ≤ w P) (hp : ∀ P, 0 ≤ p P)
    (S : Finset (ZMod 2)[X]) (k : ℕ) :
    (∑ r ∈ Finset.range (k + 1), kwiseMoment w p S r) ≤
      ∏ P ∈ S, (1 + p P * (Real.exp (w P) - 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_range_succ', kwiseMoment_zero]
    simp [kwiseMoment_empty w p (Nat.succ_pos _)]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hstep : (∑ r ∈ Finset.range (k + 1), kwiseMoment w p (insert a S) r) ≤
        (1 + p a * (Real.exp (w a) - 1)) * (∑ r ∈ Finset.range (k + 1), kwiseMoment w p S r) := by
      simp_rw [kwiseMoment_insert_eq w p ha, Finset.sum_add_distrib]
      have hswap : (∑ r ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 r,
            (p a * (w a) ^ j / (Nat.factorial j : ℝ)) * kwiseMoment w p S (r - j)) ≤
          (p a * (Real.exp (w a) - 1)) * (∑ r ∈ Finset.range (k + 1), kwiseMoment w p S r) := by
        have h1 : (∑ r ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 r,
              (p a * (w a) ^ j / (Nat.factorial j : ℝ)) * kwiseMoment w p S (r - j)) =
            ∑ j ∈ Finset.Icc 1 k, (p a * (w a) ^ j / (Nat.factorial j : ℝ)) *
              ∑ r ∈ Finset.Icc j k, kwiseMoment w p S (r - j) := by
          trans ∑ r ∈ Finset.range (k + 1), ∑ j ∈ Finset.Icc 1 k,
            if j ≤ r then (p a * (w a) ^ j / (Nat.factorial j : ℝ)) * kwiseMoment w p S (r - j) else 0
          · refine Finset.sum_congr rfl (fun r hr => ?_)
            rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; have := Finset.mem_range.mp hr; omega
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
        rw [h1]
        have hinner : ∀ j ∈ Finset.Icc 1 k, (∑ r ∈ Finset.Icc j k, kwiseMoment w p S (r - j)) ≤
            ∑ r ∈ Finset.range (k + 1), kwiseMoment w p S r := fun j _ => by
          have hsub : (∑ r ∈ Finset.Icc j k, kwiseMoment w p S (r - j)) =
              ∑ t ∈ Finset.range (k + 1 - j), kwiseMoment w p S t :=
            Finset.sum_bij (fun r _ => r - j) (fun r hr => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
              (fun r₁ h1 r₂ h2 h => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
              (fun t ht => ⟨t + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
              (fun _ _ => rfl)
          rw [hsub]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => kwiseMoment_nonneg hw hp S _)
        have hexp_tail : (∑ j ∈ Finset.Icc 1 k, (w a) ^ j / (Nat.factorial j : ℝ)) ≤ Real.exp (w a) - 1 := by
          have hsum := Real.sum_le_exp_of_nonneg (hw a) (k + 1)
          rw [Finset.sum_range_succ'] at hsum; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsum
          have heq : (∑ j ∈ Finset.Icc 1 k, (w a) ^ j / (Nat.factorial j : ℝ)) =
              ∑ i ∈ Finset.range k, (w a) ^ (i + 1) / (Nat.factorial (i + 1) : ℝ) :=
            Finset.sum_bij (fun j _ => j - 1) (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
              (fun a₁ h1 a₂ h2 h => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
              (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
              (fun j hj => by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1])
          rw [heq]; linarith
        calc _ ≤ ∑ j ∈ Finset.Icc 1 k, (p a * (w a) ^ j / (Nat.factorial j : ℝ)) *
                (∑ r ∈ Finset.range (k + 1), kwiseMoment w p S r) :=
              Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hinner j hj) (by
                exact div_nonneg (mul_nonneg (hp a) (pow_nonneg (hw a) j)) (Nat.cast_nonneg _)))
          _ = (p a * ∑ j ∈ Finset.Icc 1 k, (w a) ^ j / (Nat.factorial j : ℝ)) *
                (∑ r ∈ Finset.range (k + 1), kwiseMoment w p S r) := by
              rw [← Finset.sum_mul]; congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ ≤ (p a * (Real.exp (w a) - 1)) * (∑ r ∈ Finset.range (k + 1), kwiseMoment w p S r) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_tail (hp a))
                (Finset.sum_nonneg (fun _ _ => kwiseMoment_nonneg hw hp S _))
      linarith
    refine hstep.trans (mul_le_mul_of_nonneg_left ih ?_)
    have : 0 ≤ Real.exp (w a) - 1 := sub_nonneg.mpr (Real.one_le_exp (hw a))
    nlinarith [hp a]

private theorem kwiseMoment_eq_avg_pow {d j₀ k : ℕ} (hkj : k * j₀ ≤ d) (w : (ZMod 2)[X] → ℝ) :
    let U := Char2Chowla.Part17a.smoothPrimes j₀
    let p : (ZMod 2)[X] → ℝ := fun P => (2 : ℝ) ^ (-(P.natDegree : ℤ))
    (1 / (2 : ℝ) ^ d) * ∑ M : Char2Chowla.Part16.MonicDeg d,
      (∑ P ∈ U, if P ∣ M.1 then w P else 0) ^ k = (Nat.factorial k : ℝ) * kwiseMoment w p U k := by
  intro U p
  have hpow_pi : ∀ (n : ℕ) (g : (ZMod 2)[X] → ℝ), (∑ P ∈ U, g P) ^ n =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin n => U), ∏ i : Fin n, g (f i) := fun n g => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ih, Finset.mul_sum]
      have h1 : (∑ f ∈ Fintype.piFinset (fun _ : Fin (m + 1) => U), ∏ i : Fin (m + 1), g (f i)) =
          ∑ x ∈ U ×ˢ Fintype.piFinset (fun _ : Fin m => U), g x.1 * ∏ i : Fin m, g (x.2 i) :=
        Finset.sum_bij (fun f _ => (f 0, fun i : Fin m => f i.succ))
          (fun f hf => Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hf 0,
            Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hf i.succ)⟩)
          (fun _ _ _ _ h => by funext i; refine Fin.cases (congrArg Prod.fst h) (fun j => congrFun (congrArg Prod.snd h) j) i)
          (fun ⟨a, f'⟩ h => ⟨Fin.cons a f', Fintype.mem_piFinset.mpr (fun i => Fin.cases (Finset.mem_product.mp h).1
            (fun j => Fintype.mem_piFinset.mp (Finset.mem_product.mp h).2 j) i), Prod.ext (by simp) (by funext j; simp)⟩)
          (fun f _ => by rw [Fin.prod_univ_succ])
      rw [h1, Finset.sum_product, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun f' _ => by rw [Finset.sum_mul])
  simp_rw [hpow_pi k]; rw [Finset.sum_comm, Finset.mul_sum]
  unfold kwiseMoment
  rw [← mul_assoc, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  refine Finset.sum_congr rfl (fun f hf => ?_)
  set Q := ∏ P ∈ (Finset.univ : Finset (Fin k)).image f, P
  have hfU : ∀ P ∈ (Finset.univ : Finset (Fin k)).image f, P ∈ U := fun P hP => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP; exact Fintype.mem_piFinset.mp hf i
  have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => Char2Chowla.Part17a.monic_of_mem_smoothPrimes (hfU P hP))
  have hQdeg : Q.natDegree = ∑ P ∈ (Finset.univ : Finset (Fin k)).image f, P.natDegree :=
    Polynomial.natDegree_prod_of_monic _ _ (fun P hP => Char2Chowla.Part17a.monic_of_mem_smoothPrimes (hfU P hP))
  have hQle : Q.natDegree ≤ d := by
    rw [hQdeg]
    calc ∑ P ∈ (Finset.univ : Finset (Fin k)).image f, P.natDegree
        ≤ ∑ _P ∈ (Finset.univ : Finset (Fin k)).image f, j₀ :=
          Finset.sum_le_sum (fun P hP => (Char2Chowla.Part17a.mem_smoothPrimes.mp (hfU P hP)).2)
      _ = ((Finset.univ : Finset (Fin k)).image f).card * j₀ := by simp
      _ ≤ k * j₀ := Nat.mul_le_mul_right j₀ (Finset.card_image_le.trans (by simp))
      _ ≤ d := hkj
  have hpt : ∀ M : Char2Chowla.Part16.MonicDeg d,
      (∏ i : Fin k, if f i ∣ M.1 then w (f i) else 0) = if Q ∣ M.1 then ∏ i : Fin k, w (f i) else 0 := fun M => by
    have hiff : (∀ i : Fin k, f i ∣ M.1) ↔ Q ∣ M.1 := by
      rw [show Q = ∏ P ∈ (Finset.univ : Finset (Fin k)).image f, P from rfl,
        Char2Chowla.Part17a.prod_primes_dvd_iff _ (fun P hP => Char2Chowla.Part17a.prime_of_mem_smoothPrimes (hfU P hP))]
      exact ⟨fun h P hP => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP; exact h i,
        fun h i => h (f i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)⟩
    by_cases hQ : Q ∣ M.1
    · rw [ite_eq_left hQ]; exact Finset.prod_congr rfl (fun i _ => ite_eq_left (hiff.mpr hQ i))
    · rw [ite_eq_right hQ]
      have hnot : ∃ i : Fin k, ¬ (f i ∣ M.1) := by by_contra hall; push Not at hall; exact hQ (hiff.mp hall)
      obtain ⟨i₀, hi₀⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
  simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun M => Q ∣ M.1)).card = 2 ^ (d - Q.natDegree) := by
    have := Char2Chowla.Part17a.card_monicDeg_dvd d Q hQm
    simpa only [Char2Chowla.Part17a.dvdFinset, ite_eq_left hQle] using this
  have hprod_p : (∏ P ∈ (Finset.univ : Finset (Fin k)).image f, p P) = (2 : ℝ) ^ (-(Q.natDegree : ℤ)) := by
    dsimp only [p]; rw [hQdeg]
    have aux : ∀ T : Finset (ZMod 2)[X], (∏ P ∈ T, (2 : ℝ) ^ (-(P.natDegree : ℤ))) =
        (2 : ℝ) ^ (-((∑ P ∈ T, P.natDegree : ℕ) : ℤ)) := fun T => by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; push_cast; ring
    exact aux _
  rw [hcard, hprod_p, _root_.zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ d = (2 : ℝ) ^ (d - Q.natDegree) * (2 : ℝ) ^ Q.natDegree by
      rw [← pow_add, Nat.sub_add_cancel hQle]]
  push_cast; field_simp

/-- **Elementary `k`-wise independent smooth-part tail**: for `1 ≤ j₀`, `2 * j₀ ≤ D₀ ≤ d`,
`#{M ∈ MonicDeg d : deg(j0SmoothSqf j₀ M) > D₀} / 2^d ≤ 8 · 2^{-⌊D₀ / (2 j₀)⌋}` (ZERO `j₀²` loss!). -/
theorem kwise_smooth_tail_bound {d j₀ D₀ : ℕ} (hj0 : 1 ≤ j₀) (hD0 : D₀ ≤ d) (h2j : 2 * j₀ ≤ D₀) :
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
      8 * (2 : ℝ) ^ (-((D₀ / (2 * j₀) : ℕ) : ℤ)) := by
  set k := D₀ / (2 * j₀)
  have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hkj : k * j₀ ≤ d := by have : 2 * j₀ * k ≤ D₀ := Nat.mul_div_le D₀ (2 * j₀); nlinarith
  set U := Char2Chowla.Part17a.smoothPrimes j₀
  let w : (ZMod 2)[X] → ℝ := fun P => (P.natDegree : ℝ) / (j₀ : ℝ)
  let p : (ZMod 2)[X] → ℝ := fun P => (2 : ℝ) ^ (-(P.natDegree : ℤ))
  have hw_nn : ∀ P, 0 ≤ w P := fun _ => by positivity
  have hp_nn : ∀ P, 0 ≤ p P := fun _ => by positivity
  have havg_eq := kwiseMoment_eq_avg_pow (d := d) (j₀ := j₀) (k := k) hkj w
  have hM_le : kwiseMoment w p U k ≤ 8 := by
    have hle1 : kwiseMoment w p U k ≤ ∑ r ∈ Finset.range (k + 1), kwiseMoment w p U r :=
      Finset.single_le_sum (fun _ _ => kwiseMoment_nonneg hw_nn hp_nn U _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hprod_le : (∏ P ∈ U, (1 + p P * (Real.exp (w P) - 1))) ≤ Real.exp 2 := by
      have hexp2 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x - 1 ≤ 2 * x := fun x hx0 hx1 => by
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr hx1) hx0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
        have he := Real.exp_one_lt_d9; nlinarith
      calc ∏ P ∈ U, (1 + p P * (Real.exp (w P) - 1))
          ≤ ∏ P ∈ U, Real.exp (2 * (p P * w P)) := Finset.prod_le_prod₀ (fun P _ => by
              have h0 := sub_nonneg.mpr (Real.one_le_exp (hw_nn P)); nlinarith [hp_nn P]) (fun P hP => by
            have hw1 : w P ≤ 1 := (div_le_one (by exact_mod_cast (by omega : 0 < j₀))).mpr
              (by exact_mod_cast (Char2Chowla.Part17a.mem_smoothPrimes.mp hP).2)
            have h1 := hexp2 (w P) (hw_nn P) hw1
            have h2 := Real.add_one_le_exp (2 * (p P * w P))
            nlinarith [hp_nn P])
        _ = Real.exp (2 * ∑ P ∈ U, p P * w P) := by rw [← Real.exp_sum, Finset.mul_sum]
        _ ≤ Real.exp 2 := by
            refine Real.exp_le_exp.mpr ?_
            have hsum_le1 : (∑ P ∈ U, p P * w P) ≤ 1 := by
              have hpart : U = (Finset.Icc 1 j₀).biUnion (fun a => Char2Chowla.Part17a.monicIrredFinset a) := by
                ext P; simp only [U, Char2Chowla.Part17a.mem_smoothPrimes, Finset.mem_biUnion,
                  Finset.mem_Icc, Char2Chowla.Part17a.mem_monicIrredFinset]
                exact ⟨fun ⟨hI, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hI, hle⟩, hI, rfl⟩,
                  fun ⟨a, ⟨_, haj⟩, hI, hd⟩ => ⟨hI, hd ▸ haj⟩⟩
              rw [hpart, Finset.sum_biUnion]
              · calc ∑ a ∈ Finset.Icc 1 j₀, ∑ P ∈ Char2Chowla.Part17a.monicIrredFinset a, p P * w P
                    ≤ ∑ _a ∈ Finset.Icc 1 j₀, (1 : ℝ) / (j₀ : ℝ) := Finset.sum_le_sum (fun a ha => by
                      have ha1 := (Finset.mem_Icc.mp ha).1
                      have hcongr : (∑ P ∈ Char2Chowla.Part17a.monicIrredFinset a, p P * w P) =
                          (Char2Chowla.Part17a.I2 a : ℝ) * ((2 : ℝ) ^ (-(a : ℤ)) * ((a : ℝ) / (j₀ : ℝ))) := by
                        calc ∑ P ∈ Char2Chowla.Part17a.monicIrredFinset a, p P * w P
                            = ∑ _P ∈ Char2Chowla.Part17a.monicIrredFinset a, (2 : ℝ) ^ (-(a : ℤ)) * ((a : ℝ) / (j₀ : ℝ)) :=
                              Finset.sum_congr rfl (fun P hP => by dsimp only [p, w]; rw [(Char2Chowla.Part17a.mem_monicIrredFinset.mp hP).2])
                          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; rfl
                      rw [hcongr, _root_.zpow_neg, zpow_natCast]
                      have hI := Char2Chowla.Part17a.I2_upper_bound ha1
                      have hI' : (Char2Chowla.Part17a.I2 a : ℝ) * (a : ℝ) ≤ (2 : ℝ) ^ a := by
                        rw [← Real.rpow_natCast]; linarith
                      rw [show (Char2Chowla.Part17a.I2 a : ℝ) * (((2 : ℝ) ^ a)⁻¹ * ((a : ℝ) / (j₀ : ℝ))) =
                        ((Char2Chowla.Part17a.I2 a : ℝ) * (a : ℝ) / (2 : ℝ) ^ a) * (1 / (j₀ : ℝ)) by ring]
                      exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hI') (by positivity)).trans_eq (one_mul _))
                  _ = 1 := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp; field_simp
              · intro a _ b _ hab; rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
                exact hab ((Char2Chowla.Part17a.mem_monicIrredFinset.mp h1).2.symm.trans
                  (Char2Chowla.Part17a.mem_monicIrredFinset.mp h2).2)
            linarith
    have he2 : Real.exp 2 ≤ 8 := by
      have h1 := Real.exp_one_lt_d9; rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    exact (hle1.trans (sum_kwiseMoment_le_prod hw_nn hp_nn U k)).trans (hprod_le.trans he2)
  have hmarkov : ((2 * k : ℕ) : ℝ) ^ k *
      ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree)).card : ℝ) / (2 : ℝ) ^ d) ≤
      (Nat.factorial k : ℝ) * kwiseMoment w p U k := by
    rw [← havg_eq, show ((2 * k : ℕ) : ℝ) ^ k *
        ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree)).card : ℝ) / (2 : ℝ) ^ d) =
      (1 / (2 : ℝ) ^ d) * (((2 * k : ℕ) : ℝ) ^ k * (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree)).card : ℝ)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((2 * k : ℕ) : ℝ) ^ k * (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree)).card : ℝ)
        = ∑ _M ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree), ((2 * k : ℕ) : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ M ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree), (∑ P ∈ U, if P ∣ M.1 then w P else 0) ^ k :=
          Finset.sum_le_sum (fun M hM => pow_le_pow_left₀ (by positivity) (by
            have hgt := (Finset.mem_filter.mp hM).2
            have h2kj : ((2 * k : ℕ) : ℝ) ≤ (D₀ : ℝ) / (j₀ : ℝ) := by
              rw [le_div_iff₀ (by exact_mod_cast hj0)]
              have : 2 * j₀ * k ≤ D₀ := Nat.mul_div_le D₀ (2 * j₀)
              exact_mod_cast (by linarith : (2 * k) * j₀ ≤ D₀)
            have hX_ge : (D₀ : ℝ) / (j₀ : ℝ) ≤ ∑ P ∈ U, if P ∣ M.1 then w P else 0 := by
              set S := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart M.1)).filter (fun P => P.natDegree ≤ j₀)
              have hSU : S ⊆ U := fun P hP => Char2Chowla.Part17a.mem_smoothPrimes.mpr
                ⟨(Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).irreducible,
                  (Finset.mem_filter.mp hP).2⟩
              have hsq_dvd : Char2Chowla.Part17a.sqfreePart M.1 ∣ M.1 :=
                ⟨Char2Chowla.Part17a.sqfullPart M.1, Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart M.2.1.ne_zero⟩
              have hSdvd : ∀ P ∈ S, P ∣ M.1 := fun P hP => dvd_trans
                ((Char2Chowla.Part17a.dvd_iff_mult_pos (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1)
                  (Char2Chowla.Part17a.sqfreePart_ne_zero M.1)).mpr
                  (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Finset.mem_filter.mp hP).1)) hsq_dvd
              have hSdeg : (j0SmoothSqf j₀ M.1).natDegree = ∑ P ∈ S, P.natDegree :=
                Polynomial.natDegree_prod_of_monic S _ (fun P hP => Char2Chowla.Part17a.monic_of_mem_smoothPrimes (hSU hP))
              calc (D₀ : ℝ) / (j₀ : ℝ) ≤ ((j0SmoothSqf j₀ M.1).natDegree : ℝ) / (j₀ : ℝ) :=
                    div_le_div_of_nonneg_right (by exact_mod_cast le_of_lt hgt) (by positivity)
                _ = ∑ P ∈ S, w P := by rw [hSdeg, Nat.cast_sum, Finset.sum_div]
                _ = ∑ P ∈ S, if P ∣ M.1 then w P else 0 := Finset.sum_congr rfl (fun P hP => (ite_eq_left (hSdvd P hP)).symm)
                _ ≤ ∑ P ∈ U, if P ∣ M.1 then w P else 0 := Finset.sum_le_sum_of_subset_of_nonneg hSU (fun _ _ _ => by split_ifs <;> positivity)
            exact h2kj.trans hX_ge) k)
      _ ≤ ∑ M : Char2Chowla.Part16.MonicDeg d, (∑ P ∈ U, if P ∣ M.1 then w P else 0) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => pow_nonneg (Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) k)
  have hfac_le : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  rw [_root_.zpow_neg, zpow_natCast, show 8 * ((2 : ℝ) ^ k)⁻¹ = 8 / (2 : ℝ) ^ k by ring]
  have hbound : ((2 * k : ℕ) : ℝ) ^ k * ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree)).card : ℝ) / (2 : ℝ) ^ d) ≤ 8 * (k : ℝ) ^ k :=
    hmarkov.trans ((mul_le_mul hfac_le hM_le (kwiseMoment_nonneg hw_nn hp_nn U k) (by positivity)).trans_eq (mul_comm _ _))
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  have h2k_eq : ((2 * k : ℕ) : ℝ) ^ k = (2 : ℝ) ^ k * (k : ℝ) ^ k := by push_cast; rw [mul_pow]
  rw [h2k_eq] at hbound
  have hkpos : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  nlinarith only [hbound, hkpos]

/-! ## §3. Extra-Step VdC Numeric Bounds & Large-`R` Parameter Threshold -/

theorem geom_inv_le_three_mul {N : ℕ} (hN : 1 ≤ N) :
    (1 - (2 : ℝ) ^ (-(1 : ℝ) / (N : ℝ)))⁻¹ ≤ 3 * (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2ge : 1 + 1 / (2 * (N : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine le_trans ?_ (Real.add_one_le_exp _)
    have : 1 / (2 * (N : ℝ)) ≤ Real.log 2 * (1 / (N : ℝ)) := by
      rw [show 1 / (2 * (N : ℝ)) = (1 / 2) * (1 / (N : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_right hlog2 (by positivity)
    linarith
  have h2neg : (2 : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) ≤ 1 - 1 / (3 * (N : ℝ)) := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    refine (inv_anti₀ (by positivity) h2ge).trans ?_
    have hden : (0 : ℝ) < 1 + 1 / (2 * (N : ℝ)) := by positivity
    rw [inv_le_iff_one_le_mul₀' hden]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hdiff : (1 + 1 / (2 * (N : ℝ))) * (1 - 1 / (3 * (N : ℝ))) - 1 =
        (N - 1) / (6 * (N : ℝ) ^ 2) := by field_simp; ring
    have hnn : 0 ≤ (N - 1 : ℝ) / (6 * (N : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hsub_pos : 1 / (3 * (N : ℝ)) ≤ 1 - (2 : ℝ) ^ (-(1 : ℝ) / (N : ℝ)) := by linarith
  have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 1 / (3 * (N : ℝ))) hsub_pos
  simpa only [one_div, inv_inv] using hinv

private theorem two_pow_root_le_four (D : ℕ) (hD : 1 ≤ D) :
    ((2 : ℝ) ^ D) ^ (1 / ((2 ^ (D - 1) : ℕ) : ℝ)) ≤ 4 := by
  have h2D : D ≤ 2 * 2 ^ (D - 1) := by
    cases D with
    | zero => omega
    | succ k =>
      have : k + 1 ≤ 2 * 2 ^ k := by
        induction k with
        | zero => norm_num
        | succ m ih => rw [pow_succ]; omega
      simpa using this
  have h1 : (2 : ℝ) ^ D ≤ (4 : ℝ) ^ (2 ^ (D - 1)) := by
    calc (2 : ℝ) ^ D ≤ (2 : ℝ) ^ (2 * 2 ^ (D - 1)) := pow_le_pow_right₀ (by norm_num) h2D
      _ = ((2 : ℝ) ^ 2) ^ (2 ^ (D - 1)) := by rw [pow_mul]
      _ = (4 : ℝ) ^ (2 ^ (D - 1)) := by norm_num
  have hroot := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ (D - 1) : ℕ) : ℝ))
  refine hroot.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
    mul_one_div_cancel (by positivity : ((2 ^ (D - 1) : ℕ) : ℝ) ≠ 0), Real.rpow_one]

private theorem extraStepVdCRHS_tail_le {L m k_eff D R : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D) (hR : 2 ≤ R)
    (hmR : m ≤ 2 * R * 2 ^ D) (hk_le : k_eff + 1 ≤ 6 * L + 2 + D) (hk_ge : D - 1 ≤ k_eff) :
    let E_D := 2 ^ (6 * L + 2 + D)
    let A_tail := (2 : ℝ) ^ k_eff * (L : ℝ) ^ 2 * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) +
      Real.sqrt (4 * (2 : ℝ) ^ k_eff * (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)))
    (2 * A_tail) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ (64 * (L : ℝ) ^ 2 + 256 * (L : ℝ)) / (R : ℝ) := by
  intro E_D A_tail
  have h2k1_le : 2 ^ (k_eff + 1) ≤ E_D := Nat.pow_le_pow_right (by decide : 0 < 2) hk_le
  have h2k_ge : 2 ^ (D - 1) ≤ 2 ^ k_eff := Nat.pow_le_pow_right (by decide) hk_ge
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have h2k_pos : (0 : ℝ) < ((2 ^ k_eff : ℕ) : ℝ) := by positivity
  have hm_root : (m : ℝ) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ 8 * (R : ℝ) := by
    have hm1 : (m : ℝ) ≤ (2 * (R : ℝ)) * (2 : ℝ) ^ D := by exact_mod_cast hmR
    calc (m : ℝ) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ))
        ≤ ((2 * (R : ℝ)) * (2 : ℝ) ^ D) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hm1 (by positivity)
      _ = (2 * (R : ℝ)) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) * ((2 : ℝ) ^ D) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ ≤ (2 * (R : ℝ)) * 4 := mul_le_mul
          ((Real.rpow_le_rpow_of_exponent_le (by linarith)
            (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) h2k_pos.le)).trans_eq (Real.rpow_one _))
          (le_trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow)
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h2k_ge))) (two_pow_root_le_four D hD))
          (by positivity) (by positivity)
      _ = 8 * (R : ℝ) := by ring
  have hpow_root : ∀ n : ℕ, ((2 : ℝ) ^ n) ^ (1 / ((2 ^ n : ℕ) : ℝ)) ≤ 2 := fun n => by
    calc ((2 : ℝ) ^ n) ^ (1 / ((2 ^ n : ℕ) : ℝ))
        ≤ ((2 : ℝ) ^ (2 ^ n)) ^ (1 / ((2 ^ n : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self.le) (by positivity)
      _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          mul_one_div_cancel (by positivity : ((2 ^ n : ℕ) : ℝ) ≠ 0), Real.rpow_one]
  have hR_exp : ((R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) ^ (1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ)) ≤ (R : ℝ) ^ (-2 : ℤ) := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hR_pos.le, ← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le hR_ge1 ?_
    push_cast; rw [mul_one_div, neg_div, le_neg, neg_neg, le_div_iff₀ (by positivity)]
    have hle : (2 ^ (k_eff + 1) : ℝ) ≤ (E_D : ℝ) := by exact_mod_cast h2k1_le
    linarith
  have hterm1 : ((2 : ℝ) ^ k_eff * (L : ℝ) ^ 2 * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤
      16 * (L : ℝ) ^ 2 / (R : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have hL2 : ((L : ℝ) ^ 2) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ (L : ℝ) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by exact_mod_cast hL))
        (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) h2k_pos.le)).trans_eq (Real.rpow_one _)
    have hR2 : ((R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ (R : ℝ) ^ (-2 : ℤ) :=
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) (by
        rw [_root_.zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hR_ge1))
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.le_succ k_eff))))).trans hR_exp
    calc _ ≤ 2 * (L : ℝ) ^ 2 * (8 * (R : ℝ)) * (R : ℝ) ^ (-2 : ℤ) :=
          mul_le_mul (mul_le_mul (mul_le_mul (hpow_root k_eff) hL2 (by positivity) (by positivity))
            hm_root (by positivity) (by positivity)) hR2 (by positivity) (by positivity)
      _ = 16 * (L : ℝ) ^ 2 / (R : ℝ) := by rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; field_simp; ring
  have hterm2 : (Real.sqrt (4 * (2 : ℝ) ^ k_eff * (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)))) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤
      64 * (L : ℝ) / (R : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (1 / ((2 ^ k_eff : ℕ) : ℝ)) = 1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ) by rw [pow_succ]; push_cast; ring]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    have h4 : (4 : ℝ) ^ (1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ)) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)
    have h2k : ((2 : ℝ) ^ k_eff) ^ (1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.le_succ k_eff))))).trans (hpow_root k_eff)
    have hL1 : (L : ℝ) ^ (1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ)) ≤ (L : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hL) (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)
    have hm_r2 : (m : ℝ) ^ (1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ)) ≤ 8 * (R : ℝ) := by
      by_cases hm0 : m = 0
      · rw [hm0, Nat.cast_zero, Real.zero_rpow (by positivity)]; positivity
      · exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.pos_of_ne_zero hm0)
          (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Nat.pow_le_pow_right (by decide) (Nat.le_succ k_eff))))).trans hm_root
    calc _ ≤ 4 * 2 * (L : ℝ) * (8 * (R : ℝ)) * (R : ℝ) ^ (-2 : ℤ) :=
          mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul h4 h2k (by positivity) (by positivity)) hL1 (by positivity) (by positivity))
            hm_r2 (by positivity) (by positivity)) hR_exp (by positivity) (by positivity)
      _ = 64 * (L : ℝ) / (R : ℝ) := by rw [_root_.zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; field_simp; ring
  have hsplit : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → (2 * (a + b)) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤
      4 * a ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) + 4 * b ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) := fun a b ha hb => by
    have hmax : 2 * (a + b) ≤ 4 * max a b := by linarith [le_max_left a b, le_max_right a b]
    have h4le : (4 : ℝ) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) h2k_pos.le)).trans_eq (Real.rpow_one _)
    calc (2 * (a + b)) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ (4 * max a b) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by linarith) hmax (by positivity)
      _ = (4 : ℝ) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) * (max a b) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) :=
          Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
      _ ≤ 4 * (max a b) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) := mul_le_mul_of_nonneg_right h4le (by positivity)
      _ ≤ _ := by rcases max_choice a b with hm | hm <;> rw [hm] <;>
          linarith [Real.rpow_nonneg ha (1 / ((2 ^ k_eff : ℕ) : ℝ)), Real.rpow_nonneg hb (1 / ((2 ^ k_eff : ℕ) : ℝ))]
  calc (2 * A_tail) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ))
      ≤ 4 * ((2 : ℝ) ^ k_eff * (L : ℝ) ^ 2 * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) +
        4 * (Real.sqrt (4 * (2 : ℝ) ^ k_eff * (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)))) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) :=
        hsplit _ _ (by positivity) (Real.sqrt_nonneg _)
    _ ≤ 4 * (16 * (L : ℝ) ^ 2 / (R : ℝ)) + 4 * (64 * (L : ℝ) / (R : ℝ)) := by linarith
    _ = (64 * (L : ℝ) ^ 2 + 256 * (L : ℝ)) / (R : ℝ) := by ring

set_option maxHeartbeats 800000 in
theorem extraStepVdCRHS_le_of_params {L m m_box j₀ D R : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D) (hR : 2 ≤ R)
    (hmR : m ≤ 2 * R * 2 ^ D) {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]}
    (S : AdmissibleSplit h F₁ m_box j₀) (ht : S.Bs.length ≤ 2 * L)
    (hsumB : (∑ r : Fin S.Bs.length, (Char2Chowla.Part17a.irredSupp S.Bs[r.1]).card) ≤ L * m)
    (hωm : (Char2Chowla.Part17a.irredSupp S.Qstar).card ≤ m)
    (hRgap : m_box / 14 + 2 * S.R.natDegree ≤ m_box)
    (hj0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (R : ℝ) ^ (-((8 * 2 ^ (6 * L + 2 + D) : ℕ) : ℤ)))
    (hgap : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (R : ℝ) ^ (-((8 * 2 ^ (6 * L + 2 + D) : ℕ) : ℤ))) :
    let E_D : ℕ := 2 ^ (6 * L + 2 + D)
    let r := m_box - S.Qstar.natDegree
    let ω := (Char2Chowla.Part17a.irredSupp S.Qstar).card
    splitVdCRhsD S D ≤ (64 * (L : ℝ) ^ 2 + 256 * (L : ℝ)) / (R : ℝ) +
      2 * (1 + (2 * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) := by
  intro E_D r ω
  set e := D - (3 * S.Bs.length + 2)
  set k_eff := 3 * S.Bs.length + 1 + e
  have hk_le : k_eff + 1 ≤ 6 * L + 2 + D := by dsimp only [k_eff, e]; omega
  have hk_ge : D - 1 ≤ k_eff := by dsimp only [k_eff, e]; omega
  have h2k1_le : 2 ^ (k_eff + 1) ≤ E_D := Nat.pow_le_pow_right (by decide : 0 < 2) hk_le
  have h2k_pos : (0 : ℝ) < ((2 ^ k_eff : ℕ) : ℝ) := by positivity
  set maxBInv := (Finset.univ : Finset (Fin S.Bs.length)).fold max (0 : ℝ)
    (fun r' : Fin S.Bs.length => (2 : ℝ) ^ (-(m_box - S.Bs[r'.1].natDegree : ℤ)))
  have hmaxB_nn : 0 ≤ maxBInv := by
    dsimp only [maxBInv]
    induction (Finset.univ : Finset (Fin S.Bs.length)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
  have hmaxB_le : maxBInv ≤ (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) := by
    dsimp only [maxBInv]; rw [Finset.fold_max_le]
    refine ⟨by positivity, fun i _ => ?_⟩
    have hdeg := S.hBs_deg _ (List.getElem_mem i.2)
    exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hj0
  have hE_le : (2 : ℝ) ^ (k_eff - 3) * (L : ℝ) *
      (∑ i : Fin S.Bs.length, ∑ P ∈ Char2Chowla.Part17a.irredSupp S.Bs[i.1], (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ k_eff * (L : ℝ) ^ 2 * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) := by
    have hsum_le : (∑ i : Fin S.Bs.length, ∑ P ∈ Char2Chowla.Part17a.irredSupp S.Bs[i.1], (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) := by
      calc _ ≤ ∑ i : Fin S.Bs.length, ∑ _P ∈ Char2Chowla.Part17a.irredSupp S.Bs[i.1], (2 : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hj := S.hB_large _ (List.getElem_mem i.2) P hP
              exact zpow_le_zpow_right₀ (by norm_num) (by omega)))
        _ = ((∑ i : Fin S.Bs.length, (Char2Chowla.Part17a.irredSupp S.Bs[i.1]).card : ℕ) : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) := by
            simp [Finset.sum_mul]
        _ ≤ ((L * m : ℕ) : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
        _ = _ := by push_cast; ring
    calc _ ≤ (2 : ℝ) ^ k_eff * (L : ℝ) * ((L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k_eff 3)) (by positivity))
            hsum_le (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by ring
  have hdiv_stab : (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
      (ω : ℝ) * (2 : ℝ) ^ k_eff * (L : ℝ) * ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxBInv) ≤
      4 * (2 : ℝ) ^ k_eff * (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) := by
    have hωR : (ω : ℝ) ≤ (m : ℝ) := by exact_mod_cast hωm
    have hR2 : (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) ≤ (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans hgap
    have h1 : (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (2 : ℝ) ^ k_eff * (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) := by
      have h1' : (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) :=
        mul_le_mul hωR hj0 (by positivity) (Nat.cast_nonneg _)
      have h1L : (1 : ℝ) ≤ (2 : ℝ) ^ k_eff * (L : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hL)
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) by positivity]
    have h2 : (ω : ℝ) * (2 : ℝ) ^ k_eff * (L : ℝ) * ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxBInv) ≤
        3 * (2 : ℝ) ^ k_eff * (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) := by
      have hs : (2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxBInv ≤
          3 * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) := by linarith
      calc _ ≤ (m : ℝ) * (2 : ℝ) ^ k_eff * (L : ℝ) * (3 * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hωR (by positivity)) (by positivity))
              hs (add_nonneg (add_nonneg (by positivity) (by positivity)) hmaxB_nn) (by positivity)
        _ = _ := by ring
    linarith
  set A_tail := (2 : ℝ) ^ k_eff * (L : ℝ) ^ 2 * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) +
    Real.sqrt (4 * (2 : ℝ) ^ k_eff * (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)))
  set B_main := Real.sqrt ((1 + ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℤ)))
  have hrad : (splitVdCRhsD S D) ^ (2 ^ k_eff) ≤ A_tail + B_main := by
    unfold splitVdCRhsD
    have hbase_nn : 0 ≤ (2 : ℝ) ^ (k_eff - 3) * (L : ℝ) *
        (∑ i : Fin S.Bs.length, ∑ P ∈ Char2Chowla.Part17a.irredSupp S.Bs[i.1], (2 : ℝ) ^ (-(P.natDegree : ℤ))) +
        Real.sqrt ((2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) + (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
          (ω : ℝ) * (2 : ℝ) ^ k_eff * (L : ℝ) * ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxBInv) +
          ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))) :=
      add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))) (Real.sqrt_nonneg _)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, one_div_mul_cancel h2k_pos.ne', Real.rpow_one]
    have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun a b ha hb => by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]; apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    have hr_sub : (-(↑m_box - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by have := S.hQdeg_lt; dsimp only [r]; omega
    have hdw : (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) + ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) =
        (1 + ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℤ)) := by rw [hr_sub]; ring
    have hsq : Real.sqrt ((2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) + (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
          (ω : ℝ) * (2 : ℝ) ^ k_eff * (L : ℝ) * ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxBInv) +
          ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))) ≤
        Real.sqrt (4 * (2 : ℝ) ^ k_eff * (L : ℝ) * (m : ℝ) * (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ))) + B_main :=
      (Real.sqrt_le_sqrt (by linarith only [hdiv_stab, hdw])).trans
        (hsqrt_add _ _ (by positivity) (by positivity))
    linarith only [hE_le, hsq]
  have hroot := vdc_root_le_sum (x := splitVdCRhsD S D) (A := A_tail) (B := B_main) (k := k_eff)
    (by unfold splitVdCRhsD; exact Real.rpow_nonneg (add_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))) (Real.sqrt_nonneg _)) _)
    (by positivity) (by positivity) hrad
  have hA_le := extraStepVdCRHS_tail_le hL hD hR hmR hk_le hk_ge
  have hB_le : (2 * B_main) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ 2 * (1 + (2 * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _)]
    have h2le : (2 : ℝ) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) h2k_pos.le)).trans_eq (Real.rpow_one _)
    have hBroot : B_main ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ (1 + (2 * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) := by
      dsimp only [B_main]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (1 / ((2 ^ k_eff : ℕ) : ℝ)) = 1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ) by rw [pow_succ]; push_cast; ring,
        Real.mul_rpow (by positivity) (by positivity)]
      have hfac : (1 + ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω) ^ (1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ)) ≤ 1 + (2 * (L : ℝ)) ^ ω := by
        have h1 : 1 + ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω ≤ (1 + (2 * (L : ℝ)) ^ ω) ^ (2 ^ (k_eff + 1)) := by
          have hpow1 : (2 : ℝ) ^ (k_eff + 1) ≤ (2 : ℝ) ^ (2 ^ (k_eff + 1)) :=
            pow_le_pow_right₀ (by norm_num) Nat.lt_two_pow_self.le
          have hL1 : (L : ℝ) ≤ (L : ℝ) ^ (2 ^ (k_eff + 1)) := le_self_pow₀ (by exact_mod_cast hL) (by positivity)
          have hmul : ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω ≤ ((2 * (L : ℝ)) ^ ω) ^ (2 ^ (k_eff + 1)) := by
            calc ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω
                ≤ ((2 : ℝ) ^ (2 ^ (k_eff + 1)) * (L : ℝ) ^ (2 ^ (k_eff + 1))) ^ ω :=
                  pow_le_pow_left₀ (by positivity) (mul_le_mul hpow1 hL1 (by positivity) (by positivity)) ω
              _ = ((2 * (L : ℝ)) ^ (2 ^ (k_eff + 1))) ^ ω := by rw [← mul_pow]
              _ = ((2 * (L : ℝ)) ^ ω) ^ (2 ^ (k_eff + 1)) := by rw [← pow_mul, mul_comm (2 ^ (k_eff + 1)) ω, pow_mul]
          have hbin : 1 + ((2 * (L : ℝ)) ^ ω) ^ (2 ^ (k_eff + 1)) ≤ (1 + (2 * (L : ℝ)) ^ ω) ^ (2 ^ (k_eff + 1)) := by
            have hge1 : ∀ (a : ℝ) (n : ℕ), 0 ≤ a → 1 ≤ n → 1 + a ^ n ≤ (1 + a) ^ n := fun a n ha hn => by
              induction n with
              | zero => omega
              | succ m ih =>
                cases m with
                | zero => simp
                | succ m' =>
                  have := ih (by omega)
                  rw [pow_succ a (m' + 1), pow_succ (1 + a) (m' + 1)]
                  have : 0 ≤ a ^ (m' + 1) := pow_nonneg ha _
                  nlinarith
            exact hge1 _ _ (by positivity) Nat.one_le_two_pow
          linarith
        exact (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq (by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_one_div_cancel (by positivity : ((2 ^ (k_eff + 1) : ℕ) : ℝ) ≠ 0), Real.rpow_one])
      have h2r : ((2 : ℝ) ^ (-(r : ℤ))) ^ (1 / ((2 ^ (k_eff + 1) : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(r : ℝ) / (E_D : ℝ)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; rw [mul_one_div, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg r) (by positivity) (by exact_mod_cast h2k1_le)
      exact mul_le_mul hfac h2r (by positivity) (by positivity)
    exact (mul_le_mul h2le hBroot (by positivity) (by norm_num)).trans_eq (by ring)
  change (2 * A_tail) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ (64 * (L : ℝ) ^ 2 + 256 * (L : ℝ)) / (R : ℝ) at hA_le
  have hA1 : A_tail ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ (2 * A_tail) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by linarith [show 0 ≤ A_tail by positivity]) (by positivity)
  have hB1 : B_main ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) ≤ (2 * B_main) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (by positivity) (by linarith [show 0 ≤ B_main by positivity]) (by positivity)
  linarith only [hroot, hA1, hB1, hA_le, hB_le]

private theorem large_R_nat_bounds {L D_bad H_max D m m_box : ℕ} (hL : 1 ≤ L) (hD : 1 ≤ D)
    (hR0 : max (100 * L + 100 + 4 * H_max + 24 * D_bad) ((100 * (80000 * L * 2 ^ (6 * L + 2)) + 100) ^ 2) ≤ m / 2 ^ D)
    (hmb : m / 2 ≤ m_box) :
    let R := m / 2 ^ D
    let C_L := 2 ^ (6 * L + 2)
    let A_L := 80000 * L * C_L
    let E_D : ℕ := 2 ^ (6 * L + 2 + D)
    let j₀ := Nat.ceil ((8 * (E_D : ℝ)) * Real.log (R : ℝ) / Real.log 2)
    let hstar := 4 * (Nat.ceil (Real.log (R : ℝ) / Real.log 2) + 1)
    let D₀ := m_box / (12 * L)
    (100 * (A_L : ℝ) + 100) ≤ (R : ℝ) ^ (1 / 2 : ℝ) ∧
    (j₀ : ℝ) ≤ (17 * (C_L : ℝ) * (2 : ℝ) ^ D) * Real.log (R : ℝ) ∧
    1 ≤ j₀ ∧ 2 * j₀ ≤ D₀ ∧ 60 * L * E_D ≤ j₀ ∧
    D_bad + L * hstar + L * D₀ ≤ m_box / 6 ∧
    (2 * L + 1) * j₀ ≤ m_box / 4 ∧ 200 * L * j₀ ≤ m := by
  intro R C_L A_L E_D j₀ hstar D₀
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hR_ge : (100 * A_L + 100) ^ 2 ≤ R := le_trans (le_max_right _ _) hR0
  have hAL_pos : 0 < A_L := by dsimp only [A_L, C_L]; positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by nlinarith : 0 < R)
  have hR_ge4 : 4 ≤ R := by nlinarith
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hE_eq : E_D = C_L * 2 ^ D := by dsimp only [E_D, C_L]; exact pow_add 2 (6 * L + 2) D
  have hm_ge : R * 2 ^ D ≤ m := by rw [mul_comm]; exact Nat.mul_div_le m (2 ^ D)
  have hlog_q : Real.log (R : ℝ) ≤ 4 * (R : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hR_pos
  have hR_q_ge : (100 * (A_L : ℝ) + 100) ≤ (R : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : ((100 * A_L + 100 : ℕ) : ℝ) ^ 2 ≤ (R : ℝ) := by exact_mod_cast hR_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2
    exact h2
  have hlog_div_R : Real.log (R : ℝ) / (R : ℝ) ≤ 4 / (100 * (A_L : ℝ) + 100) := by
    have hR14 : (R : ℝ) ^ (1 / 4 : ℝ) ≤ (R : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ R)) (by norm_num)
    have hR_eq : (R : ℝ) = (R : ℝ) ^ (1 / 2 : ℝ) * (R : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hR_pos]; norm_num
    rw [div_le_div_iff₀ hR_pos (by positivity)]
    have h1 : Real.log (R : ℝ) ≤ 4 * (R : ℝ) ^ (1 / 2 : ℝ) := by linarith
    have h2 : (100 * (A_L : ℝ) + 100) * (R : ℝ) ^ (1 / 2 : ℝ) ≤ (R : ℝ) := by
      conv_rhs => rw [hR_eq]
      exact mul_le_mul_of_nonneg_right hR_q_ge (by positivity)
    nlinarith
  have hlog2R_ge : (12 * (L : ℝ)) ≤ Real.log (R : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    have h2p : (2 : ℝ) ^ (12 * L) ≤ (R : ℝ) := by
      have h1 : 2 ^ (12 * L) ≤ C_L ^ 2 := by dsimp only [C_L]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : C_L ≤ 100 * A_L + 100 := by dsimp only [A_L]; nlinarith
      exact_mod_cast h1.trans ((Nat.pow_le_pow_left h2 2).trans hR_ge)
    have hlog := Real.log_le_log (by positivity) h2p
    rw [Real.log_pow] at hlog; push_cast at hlog ⊢; linarith
  have hj0_ge_60 : 60 * L * E_D ≤ j₀ := by
    have hR' : ((60 * L * E_D : ℕ) : ℝ) ≤ (j₀ : ℝ) := by
      refine le_trans ?_ (Nat.le_ceil _)
      push_cast; rw [show (8 * (E_D : ℝ)) * Real.log (R : ℝ) / Real.log 2 = (8 * (E_D : ℝ)) * (Real.log (R : ℝ) / Real.log 2) by ring]
      have h1 : (8 * (E_D : ℝ)) * (12 * (L : ℝ)) ≤ (8 * (E_D : ℝ)) * (Real.log (R : ℝ) / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog2R_ge (by positivity)
      nlinarith [show (0 : ℝ) ≤ (L : ℝ) * (E_D : ℝ) by positivity]
    exact Nat.cast_le.mp hR'
  have hj0_pos : 1 ≤ j₀ := le_trans (by have : 1 ≤ E_D := Nat.one_le_two_pow; nlinarith) hj0_ge_60
  have hj0_le_R : (j₀ : ℝ) ≤ (17 * (C_L : ℝ) * (2 : ℝ) ^ D) * Real.log (R : ℝ) := by
    have h1 : (j₀ : ℝ) ≤ (8 * (E_D : ℝ)) * Real.log (R : ℝ) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (8 * (E_D : ℝ)) * Real.log (R : ℝ) / Real.log 2 ≤ 16 * (E_D : ℝ) * Real.log (R : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith [show (0 : ℝ) ≤ (E_D : ℝ) * Real.log (R : ℝ) by positivity]
    have h3 : (1 : ℝ) ≤ (E_D : ℝ) * Real.log (R : ℝ) := by
      have hlog1 : (1 : ℝ) ≤ Real.log (R : ℝ) := by
        rw [← Real.log_exp 1]
        have hR4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge4
        exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hR4])
      have hE1 : (1 : ℝ) ≤ (E_D : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      nlinarith
    have hER : (E_D : ℝ) = (C_L : ℝ) * (2 : ℝ) ^ D := by exact_mod_cast hE_eq
    rw [hER] at h1 h2 h3; linarith only [h1, h2, h3]
  have hj0_nat : 200 * L * j₀ ≤ m := by
    have hm_geR : (R : ℝ) * (2 : ℝ) ^ D ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have : 1 ≤ 2 ^ D := Nat.one_le_two_pow; nlinarith : 0 < m)
    have h1 : (j₀ : ℝ) ≤ (17 * (C_L : ℝ)) * (Real.log (R : ℝ) / (R : ℝ)) * (m : ℝ) := by
      calc (j₀ : ℝ) ≤ (17 * (C_L : ℝ) * (2 : ℝ) ^ D) * Real.log (R : ℝ) := hj0_le_R
        _ = (17 * (C_L : ℝ)) * (Real.log (R : ℝ) / (R : ℝ)) * ((R : ℝ) * (2 : ℝ) ^ D) := by field_simp
        _ ≤ (17 * (C_L : ℝ)) * (Real.log (R : ℝ) / (R : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hm_geR (by positivity)
    have h2 : (17 * (C_L : ℝ)) * (Real.log (R : ℝ) / (R : ℝ)) ≤ 1 / (200 * (L : ℝ)) := by
      calc _ ≤ (17 * (C_L : ℝ)) * (4 / (100 * (A_L : ℝ) + 100)) := mul_le_mul_of_nonneg_left hlog_div_R (by positivity)
        _ ≤ 1 / (200 * (L : ℝ)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            have hA : (A_L : ℝ) = 80000 * (L : ℝ) * (C_L : ℝ) := by dsimp only [A_L]; push_cast; ring
            rw [hA]; nlinarith [show (0 : ℝ) ≤ (L : ℝ) * (C_L : ℝ) by positivity]
    have h3 : (200 * (L : ℝ)) * (j₀ : ℝ) ≤ (m : ℝ) := by
      have := h1.trans (mul_le_mul_of_nonneg_right h2 hm_pos.le)
      rwa [one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at this
    exact (Nat.cast_le (α := ℝ)).mp (by push_cast; exact h3)
  have hst_le : hstar ≤ m_box / (24 * L) := by
    have h1 : (hstar : ℝ) ≤ 4 * (Real.log (R : ℝ) / Real.log 2 + 2) := by
      have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Real.log (R : ℝ) / Real.log 2)).le
      dsimp only [hstar]; push_cast; linarith
    have h2 : 4 * (Real.log (R : ℝ) / Real.log 2 + 2) ≤ (R : ℝ) / (100 * (L : ℝ)) := by
      have hlog1 : Real.log (R : ℝ) / Real.log 2 ≤ 2 * Real.log (R : ℝ) := by rw [div_le_iff₀ hlog2_pos]; nlinarith
      have hA1 : 80000 * (L : ℝ) ≤ (A_L : ℝ) := by
        dsimp only [A_L]; push_cast; have : (1 : ℝ) ≤ (C_L : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        nlinarith [show (0 : ℝ) ≤ (L : ℝ) by positivity]
      have hlr : Real.log (R : ℝ) ≤ (R : ℝ) / (2000 * (L : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hlr1 := (div_le_iff₀ hR_pos).mp hlog_div_R
        have hinv : 4 / (100 * (A_L : ℝ) + 100) ≤ 1 / (2000 * (L : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hA1]
        calc Real.log (R : ℝ) * (2000 * (L : ℝ))
            ≤ (4 / (100 * (A_L : ℝ) + 100) * (R : ℝ)) * (2000 * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hlr1 (by positivity)
          _ ≤ (1 / (2000 * (L : ℝ)) * (R : ℝ)) * (2000 * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv hR_pos.le) (by positivity)
          _ = (R : ℝ) := by field_simp
      have hR_big : 2000 * (L : ℝ) ≤ (R : ℝ) := by
        have h100 : 100 * A_L ≤ R := le_trans (by nlinarith only [hAL_pos]) hR_ge
        have hA_nat : 80000 * L ≤ A_L := by
          have hCL1 : 1 ≤ C_L := Nat.one_le_two_pow
          have hAeq : A_L = 80000 * L * C_L := rfl
          nlinarith only [hCL1, hAeq, hL]
        have : 2000 * L ≤ R := by omega
        exact_mod_cast this
      rw [le_div_iff₀ (by positivity)] at hlr ⊢
      have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
      nlinarith only [hlog1, hlr, hR_big, hLpos]
    have h3 : (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (Nat.le_mul_of_pos_right R (by positivity : 0 < 2 ^ D)) hm_ge
    have hstR : (hstar : ℝ) * (100 * (L : ℝ)) ≤ (m : ℝ) := by
      have := (h1.trans h2); rw [le_div_iff₀ (by positivity)] at this; linarith
    have hst_nat : hstar * (100 * L) ≤ m := (Nat.cast_le (α := ℝ)).mp (by push_cast; exact hstR)
    have hst_box : hstar * (24 * L) ≤ m_box := by
      have hm_div : m ≤ 2 * m_box + 1 := by omega
      nlinarith only [hst_nat, hm_div, hL]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr hst_box
  have hR_sum : D_bad + L * hstar + L * D₀ ≤ m_box / 6 := by
    have hD_le : L * D₀ ≤ m_box / 12 := by
      have h1 : 12 * (L * D₀) ≤ m_box := by
        have := Nat.mul_div_le m_box (12 * L); dsimp only [D₀]; linarith only [this]
      omega
    have hS_le : L * hstar ≤ m_box / 24 := by
      have h1 : 24 * (L * hstar) ≤ m_box := by
        have := (Nat.le_div_iff_mul_le (by positivity : 0 < 24 * L)).mp hst_le; linarith only [this]
      omega
    have hB_le : D_bad ≤ m_box / 24 := by
      have hR24 : 24 * D_bad ≤ R := le_trans (by omega) (le_trans (le_max_left _ _) hR0)
      have h2D : 2 ≤ 2 ^ D := Nat.pow_le_pow_right (by decide : 0 < 2) hD
      have hm48 : 48 * D_bad ≤ m := by nlinarith only [hR24, h2D, hm_ge]
      omega
    omega
  have h2j_D0 : 2 * j₀ ≤ D₀ := by
    have h1 : 2 * j₀ * (12 * L) ≤ m_box := by
      have h200 : 200 * L * j₀ ≤ m := hj0_nat
      have hm_div : m ≤ 2 * m_box + 1 := by omega
      nlinarith only [h200, hm_div, hL, hj0_pos]
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 12 * L)).mpr h1
  have hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4 := by
    have h1 : 4 * ((2 * L + 1) * j₀) ≤ m_box := by
      have h200 : 200 * L * j₀ ≤ m := hj0_nat
      nlinarith only [hL, h200, hmb, show m ≤ 2 * m_box + 1 by omega]
    omega
  exact ⟨hR_q_ge, hj0_le_R, hj0_pos, h2j_D0, hj0_ge_60, hR_sum, hj0_cap, hj0_nat⟩

theorem exists_large_R_params_extra (L D_bad H_max : ℕ) (hL : 1 ≤ L) :
    ∃ R₀ : ℕ, 100 * L + 100 + 4 * H_max + 24 * D_bad ≤ R₀ ∧
      ∀ D m d m_box : ℕ, 1 ≤ D → R₀ ≤ m / 2 ^ D → m / 2 ≤ m_box → m_box ≤ d + 1 → d ≤ m →
        let R := m / 2 ^ D
        let E_D : ℕ := 2 ^ (6 * L + 2 + D)
        let j₀ := Nat.ceil ((8 * (E_D : ℝ)) * Real.log (R : ℝ) / Real.log 2)
        let hstar := 4 * (Nat.ceil (Real.log (R : ℝ) / Real.log 2) + 1)
        let D₀ := m_box / (12 * L)
        1 ≤ j₀ ∧ 2 * j₀ ≤ D₀ ∧ 60 * L * E_D ≤ j₀ ∧
        D_bad + L * hstar + L * D₀ ≤ m_box / 6 ∧
        (2 * L + 1) * j₀ ≤ m_box / 4 ∧
        (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) ∧
        (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (R : ℝ) ∧
        8 * (2 : ℝ) ^ (-((D₀ / (2 * j₀) : ℕ) : ℤ)) ≤ 8 / (R : ℝ) ∧
        (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (R : ℝ) ^ (-((8 * E_D : ℕ) : ℤ)) ∧
        ((j₀ + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (12 * L + 17)) / (R : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set C_L : ℕ := 2 ^ (6 * L + 2)
  set A_L : ℕ := 80000 * L * C_L
  set R₀ : ℕ := max (100 * L + 100 + 4 * H_max + 24 * D_bad) ((100 * A_L + 100) ^ 2)
  refine ⟨R₀, le_max_left _ _, fun D m d m_box hD hR0 hmb hmd hdm => ?_⟩
  intro R E_D j₀ hstar D₀
  obtain ⟨hR_q_ge, hj0_le_R, hj0_pos, h2j_D0, hj0_ge_60, hR_sum, hj0_cap, hj0_nat⟩ :=
    large_R_nat_bounds (D_bad := D_bad) (H_max := H_max) hL hD hR0 hmb
  change (100 * (A_L : ℝ) + 100) ≤ (R : ℝ) ^ (1 / 2 : ℝ) at hR_q_ge
  change (j₀ : ℝ) ≤ (17 * (C_L : ℝ) * (2 : ℝ) ^ D) * Real.log (R : ℝ) at hj0_le_R
  change 1 ≤ j₀ at hj0_pos
  change 2 * j₀ ≤ D₀ at h2j_D0
  change 60 * L * E_D ≤ j₀ at hj0_ge_60
  change D_bad + L * hstar + L * D₀ ≤ m_box / 6 at hR_sum
  change (2 * L + 1) * j₀ ≤ m_box / 4 at hj0_cap
  change 200 * L * j₀ ≤ m at hj0_nat
  have hR_ge : (100 * A_L + 100) ^ 2 ≤ R := le_trans (le_max_right _ _) hR0
  have hAL_pos : 0 < A_L := by dsimp only [A_L, C_L]; positivity
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by nlinarith : 0 < R)
  have hR_ge4 : 4 ≤ R := by nlinarith
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hm_ge : R * 2 ^ D ≤ m := by rw [mul_comm]; exact Nat.mul_div_le m (2 ^ D)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have : 1 ≤ 2 ^ D := Nat.one_le_two_pow; nlinarith : 0 < m)
  have hlog_q : Real.log (R : ℝ) ≤ 4 * (R : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hR_pos
  have hlog1 : (1 : ℝ) ≤ Real.log (R : ℝ) := by
    rw [← Real.log_exp 1]
    have hR4 : (4 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_ge4
    exact Real.log_le_log (Real.exp_pos 1) (by linarith only [Real.exp_one_lt_d9, hR4])
  have hsq : (Real.log (R : ℝ)) ^ 2 ≤ 16 * (R : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := pow_le_pow_left₀ hlogR_pos.le hlog_q 2
    rw [mul_pow, ← Real.rpow_natCast ((R : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul hR_pos.le] at h1
    norm_num at h1; exact h1
  have hR_pow_j0 : (R : ℝ) ^ (8 * E_D) ≤ (2 : ℝ) ^ j₀ := by
    rw [← Real.exp_log (pow_pos hR_pos _), ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) _),
      Real.log_pow, Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have h1 := Nat.le_ceil ((8 * (E_D : ℝ)) * Real.log (R : ℝ) / Real.log 2)
    rw [div_le_iff₀ hlog2_pos] at h1
    have hcast : ((8 * E_D : ℕ) : ℝ) * Real.log (R : ℝ) = (8 * (E_D : ℝ)) * Real.log (R : ℝ) := by push_cast; ring
    linarith only [h1, hcast]
  refine ⟨hj0_pos, h2j_D0, hj0_ge_60, hR_sum, hj0_cap, ?_, ?_, ?_, ?_, ?_⟩
  · rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]; exact inv_anti₀ (by positivity) hR_pow_j0
  · have h1 : Real.log (R : ℝ) / Real.log 2 ≤ (hstar : ℝ) / 2 := by
      have hce := Nat.le_ceil (Real.log (R : ℝ) / Real.log 2)
      have hhs : (hstar : ℝ) = 4 * ((Nat.ceil (Real.log (R : ℝ) / Real.log 2) : ℝ) + 1) := by dsimp only [hstar]; push_cast; ring
      linarith only [hce, hhs]
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    refine inv_anti₀ hR_pos ?_
    rw [← Real.exp_log hR_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_iff₀ hlog2_pos] at h1; linarith only [h1]
  · rw [_root_.zpow_neg, zpow_natCast, show 8 / (R : ℝ) = 8 * (R : ℝ)⁻¹ by ring]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ hR_pos ?_) (by norm_num)
    rw [← Real.exp_log hR_pos, ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) _), Real.log_pow]
    refine Real.exp_le_exp.mpr ?_
    have hD0_ge : (m : ℝ) / (48 * (L : ℝ)) ≤ (D₀ : ℝ) := by
      have h1 : 12 * L * D₀ + m_box % (12 * L) = m_box := Nat.div_add_mod m_box (12 * L)
      have h2 : m_box % (12 * L) < 12 * L := Nat.mod_lt m_box (by positivity)
      have h200L : 200 * L ≤ m := by nlinarith only [hj0_pos, hj0_nat]
      have hm_div : m ≤ 2 * m_box + 1 := by omega
      have hmb_big : 24 * L ≤ m_box := by omega
      have h12D0 : 12 * L ≤ 12 * L * D₀ := by omega
      have hnat : m ≤ D₀ * (48 * L) := by nlinarith only [h1, h2, h12D0, hm_div, hL]
      rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
    have hj0_posR : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast (by omega : 0 < j₀)
    have hquot : (D₀ : ℝ) / (2 * (j₀ : ℝ)) - 1 ≤ ((D₀ / (2 * j₀) : ℕ) : ℝ) := by
      have h1 : 2 * j₀ * (D₀ / (2 * j₀)) + D₀ % (2 * j₀) = D₀ := Nat.div_add_mod D₀ (2 * j₀)
      have h2 : D₀ % (2 * j₀) < 2 * j₀ := Nat.mod_lt D₀ (by omega)
      have hR' : (D₀ : ℝ) ≤ 2 * (j₀ : ℝ) * (((D₀ / (2 * j₀) : ℕ) : ℝ) + 1) := by
        exact_mod_cast (by nlinarith only [h1, h2] : D₀ ≤ 2 * j₀ * (D₀ / (2 * j₀) + 1))
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith only [hR']
    have hlb : Real.log (R : ℝ) / Real.log 2 + 1 ≤ (D₀ : ℝ) / (2 * (j₀ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hlog3 : Real.log (R : ℝ) / Real.log 2 + 1 ≤ 3 * Real.log (R : ℝ) := by
        have h1 : Real.log (R : ℝ) / Real.log 2 ≤ 2 * Real.log (R : ℝ) := by rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_ge, hlogR_pos]
        linarith only [h1, hlog1]
      have hR_eq : (R : ℝ) = (R : ℝ) ^ (1 / 2 : ℝ) * (R : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hR_pos]; norm_num
      have hprod : 3 * Real.log (R : ℝ) * (2 * ((17 * (C_L : ℝ) * (2 : ℝ) ^ D) * Real.log (R : ℝ))) ≤ (m : ℝ) / (48 * (L : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : 3 * Real.log (R : ℝ) * (2 * (17 * (C_L : ℝ) * (2 : ℝ) ^ D * Real.log (R : ℝ))) * (48 * (L : ℝ)) =
            4896 * (L : ℝ) * (C_L : ℝ) * (2 : ℝ) ^ D * (Real.log (R : ℝ)) ^ 2 := by ring
        rw [h1]
        have h2 : 4896 * (L : ℝ) * (C_L : ℝ) * 16 ≤ 100 * (A_L : ℝ) + 100 := by
          have hA : (A_L : ℝ) = 80000 * (L : ℝ) * (C_L : ℝ) := by dsimp only [A_L]; push_cast; ring
          have hnn : (0 : ℝ) ≤ (L : ℝ) * (C_L : ℝ) := by positivity
          linarith only [hA, hnn]
        calc 4896 * (L : ℝ) * (C_L : ℝ) * (2 : ℝ) ^ D * (Real.log (R : ℝ)) ^ 2
            ≤ (4896 * (L : ℝ) * (C_L : ℝ) * 16) * (R : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ D := by
              have hnn : (0 : ℝ) ≤ 4896 * (L : ℝ) * (C_L : ℝ) * (2 : ℝ) ^ D := by positivity
              have := mul_le_mul_of_nonneg_left hsq hnn; linarith only [this]
          _ ≤ (100 * (A_L : ℝ) + 100) * (R : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ D :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
          _ ≤ (R : ℝ) ^ (1 / 2 : ℝ) * (R : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ D :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR_q_ge (by positivity)) (by positivity)
          _ = (R : ℝ) * (2 : ℝ) ^ D := by rw [← hR_eq]
          _ ≤ (m : ℝ) := by exact_mod_cast hm_ge
      exact (mul_le_mul hlog3 (mul_le_mul_of_nonneg_left hj0_le_R (by norm_num)) (by positivity) (by positivity)).trans (hprod.trans hD0_ge)
    have hrat : Real.log (R : ℝ) / Real.log 2 ≤ ((D₀ / (2 * j₀) : ℕ) : ℝ) := by linarith only [hquot, hlb]
    rw [div_le_iff₀ hlog2_pos] at hrat; linarith only [hrat]
  · rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    have hj_le_14 : j₀ ≤ m_box / 14 := by
      have h200 : 200 * j₀ ≤ m := by nlinarith only [hL, hj0_nat]
      omega
    exact inv_anti₀ (by positivity) (hR_pow_j0.trans (pow_le_pow_right₀ (by norm_num) hj_le_14))
  · have hj1 : ((j₀ + 1 : ℕ) : ℝ) ≤ (18 * (C_L : ℝ) * (2 : ℝ) ^ D) * Real.log (R : ℝ) := by
      have hC1 : (1 : ℝ) ≤ (C_L : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have h21 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      have h1 : (1 : ℝ) ≤ (C_L : ℝ) * (2 : ℝ) ^ D * Real.log (R : ℝ) := by
        nlinarith only [mul_le_mul hC1 h21 (by norm_num) (by positivity), hlog1]
      have hcast : ((j₀ + 1 : ℕ) : ℝ) = (j₀ : ℝ) + 1 := by push_cast; ring
      linarith only [hj0_le_R, h1, hcast]
    have hlog2_R : (Real.log (R : ℝ)) ^ 2 / (R : ℝ) ≤ 16 := by
      rw [div_le_iff₀ hR_pos]
      have hle : (R : ℝ) ^ (1 / 2 : ℝ) ≤ (R : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ R)) (by norm_num)).trans_eq (Real.rpow_one _)
      linarith only [hsq, hle]
    have hC_sq : (18 * (C_L : ℝ)) ^ 2 * 16 ≤ (2 : ℝ) ^ (12 * L + 17) := by
      have h1 : ((C_L : ℝ)) ^ 2 = (2 : ℝ) ^ (12 * L + 4) := by dsimp only [C_L]; push_cast; rw [← pow_mul]; congr 1; ring
      rw [mul_pow, h1, show (2 : ℝ) ^ (12 * L + 17) = 8192 * (2 : ℝ) ^ (12 * L + 4) by
        rw [show 12 * L + 17 = 13 + (12 * L + 4) by ring, pow_add]; norm_num]
      nlinarith only [show (0 : ℝ) ≤ (2 : ℝ) ^ (12 * L + 4) by positivity]
    have hnum_le : ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ ((18 * (C_L : ℝ)) ^ 2 * (Real.log (R : ℝ)) ^ 2) * ((2 : ℝ) ^ D) ^ 2 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hj1 2).trans_eq (by ring)
    have hm2_ge : (R : ℝ) ^ 2 * ((2 : ℝ) ^ D) ^ 2 ≤ (m : ℝ) ^ 2 :=
      (show (R : ℝ) ^ 2 * ((2 : ℝ) ^ D) ^ 2 = ((R : ℝ) * (2 : ℝ) ^ D) ^ 2 by ring).trans_le
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm_ge) 2)
    rw [div_le_div_iff₀ (pow_pos hm_pos 2) hR_pos]
    calc ((j₀ + 1 : ℕ) : ℝ) ^ 2 * (R : ℝ)
        ≤ ((18 * (C_L : ℝ)) ^ 2 * (Real.log (R : ℝ)) ^ 2) * ((2 : ℝ) ^ D) ^ 2 * (R : ℝ) := mul_le_mul_of_nonneg_right hnum_le hR_pos.le
      _ = ((18 * (C_L : ℝ)) ^ 2 * ((Real.log (R : ℝ)) ^ 2 / (R : ℝ))) * ((R : ℝ) ^ 2 * ((2 : ℝ) ^ D) ^ 2) := by field_simp
      _ ≤ ((18 * (C_L : ℝ)) ^ 2 * 16) * (m : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog2_R (by positivity)) hm2_ge (by positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ (12 * L + 17) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC_sq (by positivity)

end Char2Chowla.Part25b3A
