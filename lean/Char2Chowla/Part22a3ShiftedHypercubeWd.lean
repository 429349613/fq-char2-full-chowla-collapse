/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part17eRegionIVAndTheorem11Assembly
import Char2Chowla.Part17gRegionIVAndTheorem11Final
import Char2Chowla.Part22a2PowerSumsAndPostShear

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 22a3: Shifted Local Hypercube Bound `W_d` (`lem:Wd`) and Polynomial-Ring Lift

This module formalizes **Lemma `lem:Wd`** (the shifted local hypercube bound `W_d`) over any
finite field `E` of characteristic `2`, together with its polynomial-ring lift to
`Part17e.localWalsh` at any good simple prime `P ∥ F₁` (`P ∤ B_V`):

* **(a) `δ_u ∉ V`**: `g_{V, δ}` coincides identically with the `(d + 1)`-dimensional local
  hypercube character on `V' = V ⊔ 𝔽₂ · δ_u`, giving `|walshHyperShift| ≤ 2^{d+2} |E|`.
* **(b) `δ_u ∈ V` and `δ ∉ W_P`**: shifting by `W_P`-invariance and evaluating via `L_V` yields a
  nondegenerate quadratic equation in `W = L_V(x)^{-1/2}`, giving `|walshHyperShift| ≤ 2^{d+1} |E|`.
* **(c) `δ ∈ W_P`**: `g_{V, δ} = 1[a + σ² b ∉ V]`, giving `|walshHyperShift| ≤ |E|²` and
  `walshHyperShift ... 0 0 = |E| · (|E| - 2^d)`.
* **Polynomial-ring lift**: `abs_localWalsh_chiPHyperShift_le` gives
  `|localWalsh P (chiPHyperShift F₁ δ₁ V' sh₁ sh₂) u t| ≤ 2^{d+2} · 2^{deg P}` whenever
  `(sh₁, sh₂) ∉ W_P`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part22a3

open Polynomial Finset
open Char2Chowla.Part22a1
open Char2Chowla.Part22a2

/-! ## §1. Lemma `lem:Wd(a)`: Generic shift `δ_u ∉ V` (`≤ 2^{d+2} q_P`) -/

section WdPartA

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]

omit [Fintype E] in
private lemma mem_sup_span_singleton_iff (V : Submodule (ZMod 2) E) (δu x : E) :
    x ∈ V ⊔ Submodule.span (ZMod 2) {δu} ↔ x ∈ V ∨ x + δu ∈ V := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨a, haV, b, hbS, hab⟩
    rw [Submodule.mem_span_singleton] at hbS
    obtain ⟨c, rfl⟩ := hbS
    rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c) with rfl | rfl
    · left; rw [zero_smul, add_zero] at hab; exact hab ▸ haV
    · right; rw [one_smul] at hab
      have h1 : x + δu = a := by rw [← hab, add_assoc, add_self_E, add_zero]
      exact h1 ▸ haV
  · rintro (hxV | hxδV)
    · exact ⟨x, hxV, 0, Submodule.zero_mem _, add_zero x⟩
    · refine ⟨x + δu, hxδV, δu, Submodule.subset_span (Set.mem_singleton _), ?_⟩
      rw [add_assoc, add_self_E, add_zero]

private lemma subspaceFinset_sup_span_eq (V : Submodule (ZMod 2) E) {δu : E} (hδu : δu ∉ V) :
    let V' := V ⊔ Submodule.span (ZMod 2) {δu}
    subspaceFinset V' = subspaceFinset V ∪ (subspaceFinset V).image (· + δu) ∧
      Disjoint (subspaceFinset V) ((subspaceFinset V).image (· + δu)) := by
  intro V'
  constructor
  · ext x
    rw [mem_subspaceFinset, mem_sup_span_singleton_iff, Finset.mem_union,
      mem_subspaceFinset, Finset.mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨x + δu, (mem_subspaceFinset V _).mpr h, by rw [add_assoc, add_self_E, add_zero]⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact Or.inl h
      · right; rw [add_assoc, add_self_E, add_zero]; exact (mem_subspaceFinset V y).mp hy
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
    have h1 := V.add_mem ((mem_subspaceFinset V _).mp hx1) ((mem_subspaceFinset V y).mp hy)
    have h2 : y + δu + y = δu := by rw [add_comm y δu, add_assoc, add_self_E, add_zero]
    rw [h2] at h1; exact hδu h1

private lemma finrank_sup_span_singleton (V : Submodule (ZMod 2) E) {δu : E} (hδu : δu ∉ V) :
    Module.finrank (ZMod 2) (V ⊔ Submodule.span (ZMod 2) {δu} : Submodule (ZMod 2) E) =
      Module.finrank (ZMod 2) V + 1 := by
  set V' := V ⊔ Submodule.span (ZMod 2) {δu}
  obtain ⟨hun, hdisj⟩ := subspaceFinset_sup_span_eq V hδu
  have hc : 2 ^ Module.finrank (ZMod 2) V' = 2 ^ (Module.finrank (ZMod 2) V + 1) := by
    rw [← card_subspaceFinset V', hun, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => add_right_cancel h),
      card_subspaceFinset V, pow_succ']
    omega
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) hc

/-- **Lemma `lem:Wd(a)`**: when `δ_u = δ₁ + σ² δ₂ ∉ V`, `g_{V, δ}` coincides identically with
`chiHyper` for the `(d + 1)`-dimensional subspace `V' = V ⊔ 𝔽₂ · δ_u`, hence
`|walshHyperShift| ≤ 2^{d+2} · |E|`. -/
theorem lem_Wd_part_a (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D : E) (hD : D ≠ 0) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d)
    (s : E → E) (hs_add : ∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂)
    (δ₁ δ₂ ζ₁ ζ₂ : E) (hδu : δ₁ + σ ^ 2 * δ₂ ∉ V) :
    |walshHyperShift tr σ D V s δ₁ δ₂ ζ₁ ζ₂| ≤ (2 ^ (d + 2) : ℤ) * (Fintype.card E : ℤ) := by
  set δu := δ₁ + σ ^ 2 * δ₂
  set V' : Submodule (ZMod 2) E := V ⊔ Submodule.span (ZMod 2) {δu}
  have hdim' : Module.finrank (ZMod 2) V' = d + 1 := by
    rw [finrank_sup_span_singleton V hδu, hdim]
  obtain ⟨hun, hdisj⟩ := subspaceFinset_sup_span_eq V hδu
  let s' : E → E := fun x => if x ∈ V then s x else if x + δu ∈ V then s (x + δu) + δ₂ else 0
  have hs'_V : ∀ η ∈ V, s' η = s η := fun η hη => ite_eq_left_of_eq_true _ _ (eq_true hη)
  have hs'_shift : ∀ η ∈ V, s' (η + δu) = s η + δ₂ := fun η hη => by
    have hnot : η + δu ∉ V := fun h => by
      have h1 := V.add_mem h hη
      have h2 : η + δu + η = δu := by rw [add_comm η δu, add_assoc, add_self_E, add_zero]
      rw [h2] at h1; exact hδu h1
    have hback : η + δu + δu = η := by rw [add_assoc, add_self_E, add_zero]
    dsimp only [s']; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hback,
      ite_eq_left_of_eq_true _ _ (eq_true hη)]
  have hs'_add : ∀ x₁ ∈ V', ∀ x₂ ∈ V', s' (x₁ + x₂) = s' x₁ + s' x₂ := by
    intro x₁ hx₁ x₂ hx₂
    rcases (mem_sup_span_singleton_iff V δu x₁).mp hx₁ with h1 | h1 <;>
    rcases (mem_sup_span_singleton_iff V δu x₂).mp hx₂ with h2 | h2
    · rw [hs'_V _ (V.add_mem h1 h2), hs'_V _ h1, hs'_V _ h2, hs_add x₁ h1 x₂ h2]
    · have hx2 : x₂ = (x₂ + δu) + δu := by rw [add_assoc, add_self_E, add_zero]
      rw [hx2, show x₁ + (x₂ + δu + δu) = (x₁ + (x₂ + δu)) + δu by ring,
        hs'_shift _ (V.add_mem h1 h2), hs'_V _ h1, hs'_shift _ h2, hs_add x₁ h1 (x₂ + δu) h2]; ring
    · have hx1 : x₁ = (x₁ + δu) + δu := by rw [add_assoc, add_self_E, add_zero]
      rw [hx1, show x₁ + δu + δu + x₂ = ((x₁ + δu) + x₂) + δu by ring,
        hs'_shift _ (V.add_mem h1 h2), hs'_shift _ h1, hs'_V _ h2, hs_add (x₁ + δu) h1 x₂ h2]; ring
    · have hx1 : x₁ = (x₁ + δu) + δu := by rw [add_assoc, add_self_E, add_zero]
      have hx2 : x₂ = (x₂ + δu) + δu := by rw [add_assoc, add_self_E, add_zero]
      have h2E : (2 : E) = 0 := two_eq_zero_E
      have hsum : x₁ + x₂ = (x₁ + δu) + (x₂ + δu) := by linear_combination -δu * h2E
      rw [hsum, hs'_V _ (V.add_mem h1 h2)]
      conv_rhs => rw [hx1, hx2, hs'_shift _ h1, hs'_shift _ h2]
      rw [hs_add (x₁ + δu) h1 (x₂ + δu) h2]
      linear_combination -δ₂ * h2E
  have hg_eq : ∀ a b : E, gHyperShift tr σ D V s δ₁ δ₂ a b = chiHyper tr σ D V' s' a b := by
    intro a b
    unfold gHyperShift chiHyper
    dsimp only
    set x := a + σ ^ 2 * b
    have hxδ : a + δ₁ + σ ^ 2 * (b + δ₂) = x + δu := by dsimp only [x, δu]; ring
    rw [hxδ]
    by_cases hxV' : x ∈ V'
    · simp only [hxV', ↓reduceIte]
      rcases (mem_sup_span_singleton_iff V δu x).mp hxV' with h1 | h2
      · simp only [h1, ↓reduceIte, zero_mul]
      · simp only [h2, ↓reduceIte, mul_zero]
    · simp only [hxV', ↓reduceIte]
      have h1 : x ∉ V := fun h => hxV' ((mem_sup_span_singleton_iff V δu x).mpr (Or.inl h))
      have h2 : x + δu ∉ V := fun h => hxV' ((mem_sup_span_singleton_iff V δu x).mpr (Or.inr h))
      simp only [h1, h2, ↓reduceIte]
      rw [← Char2Chowla.Part2.signZ2_add, ← map_add]
      congr 2
      rw [hun, Finset.sum_union hdisj,
        Finset.sum_image (fun x _ y _ h => add_right_cancel h)]
      congr 1
      · refine Finset.sum_congr rfl (fun η hη => by rw [hs'_V η ((mem_subspaceFinset V η).mp hη)])
      · refine Finset.sum_congr rfl (fun η hη => ?_)
        rw [hs'_shift η ((mem_subspaceFinset V η).mp hη)]
        congr 1
        · congr 1; ring
        · congr 1; ring
  have hwalsh_eq : walshHyperShift tr σ D V s δ₁ δ₂ ζ₁ ζ₂ =
      walshHyper tr σ D V' s' ζ₁ ζ₂ := by
    unfold walshHyperShift walshHyper
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by rw [hg_eq a b]))
  rw [hwalsh_eq]
  exact lem_post_shear_linf tr htr_sq htr_ne σ D hD V' hdim' (by omega) s' hs'_add ζ₁ ζ₂

end WdPartA

/-! ## §2. Lemma `lem:Wd(b)`: Degenerate shift `δ_u ∈ V`, `δ ∉ W_P` (`≤ 2^{d+1} q_P`) -/

section WdPartB

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]

private lemma card_degenerate_hyper_solutions_le (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (D s₀ w : E) (hD : D ≠ 0) (hs₀ : s₀ ≠ 0) :
    let ℓ0 := subspaceCoeffs V 0
    let β : E → E := fun x =>
      Char2Chowla.Part19a.rt2 (s₀ * ℓ0 / (D ^ 2 * (subspacePoly V).eval x)) +
      s₀ ^ 2 * ℓ0 / (D ^ 2 * (subspacePoly V).eval x)
    (Finset.univ.filter (fun x : E => x ∉ V ∧ β x = w)).card ≤ 2 ^ (d + 1) := by
  intro ℓ0 β
  have hℓ0 : ℓ0 ≠ 0 := subspaceCoeffs_zero_ne_zero V
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  set S := Finset.univ.filter (fun x : E => x ∉ V ∧ β x = w)
  let Wfun : E → E := fun x => Char2Chowla.Part19a.rt2 (((subspacePoly V).eval x)⁻¹)
  set c2 : E := s₀ ^ 2 * ℓ0 / D ^ 2
  set c1 : E := Char2Chowla.Part19a.rt2 (s₀ * ℓ0 / D ^ 2)
  have hc2 : c2 ≠ 0 := div_ne_zero (mul_ne_zero (pow_ne_zero 2 hs₀) hℓ0) hD2
  set Q : E[X] := Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X + Polynomial.C w
  have hQdeg : Q.natDegree = 2 := by
    have hlow : (Polynomial.C c1 * Polynomial.X + Polynomial.C w).natDegree < 2 := by
      calc _ ≤ max (Polynomial.C c1 * Polynomial.X).natDegree (Polynomial.C w).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp)
        _ < 2 := by decide
    have hlead : (Polynomial.C c2 * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul hc2, Polynomial.natDegree_X_pow]
    rw [show Q = Polynomial.C c2 * Polynomial.X ^ 2 + (Polynomial.C c1 * Polynomial.X + Polynomial.C w) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hQ0 : Q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hQdeg; omega
  set T := Finset.univ.filter (fun u : E => Q.eval u = 0)
  have hTcard : T.card ≤ 2 :=
    Char2Chowla.Part19a.card_filter_eval_eq_zero_le Q hQ0 2 (le_of_eq hQdeg)
  have hmaps : ∀ x ∈ S, Wfun x ∈ T := by
    intro x hx
    obtain ⟨hxV, hβx⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hsq : (Wfun x) ^ 2 = ((subspacePoly V).eval x)⁻¹ := Char2Chowla.Part19a.rt2_sq _
    have hterm1 : c1 * Wfun x = Char2Chowla.Part19a.rt2 (s₀ * ℓ0 / (D ^ 2 * (subspacePoly V).eval x)) := by
      dsimp only [c1, Wfun]
      rw [← Char2Chowla.Part19a.rt2_mul]; congr 1
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hterm2 : c2 * (Wfun x) ^ 2 = s₀ ^ 2 * ℓ0 / (D ^ 2 * (subspacePoly V).eval x) := by
      rw [hsq]; dsimp only [c2]; rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    rw [hterm1, hterm2, add_comm (s₀ ^ 2 * ℓ0 / _)]
    change β x + w = 0
    rw [hβx, add_self_E]
  have hfib : ∀ u ∈ T, (S.filter (fun x => Wfun x = u)).card ≤ 2 ^ d := by
    intro u _
    by_cases hne : (S.filter (fun x => Wfun x = u)).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hW0 : Wfun x₀ = u := (Finset.mem_filter.mp hx₀).2
      have hsub : S.filter (fun x => Wfun x = u) ⊆ (subspaceFinset V).image (· + x₀) := by
        intro x hx
        have hWx : Wfun x = u := (Finset.mem_filter.mp hx).2
        have hLx : (subspacePoly V).eval x = (subspacePoly V).eval x₀ := by
          have hinv : ((subspacePoly V).eval x)⁻¹ = ((subspacePoly V).eval x₀)⁻¹ := by
            rw [← Char2Chowla.Part19a.rt2_sq (((subspacePoly V).eval x)⁻¹),
              ← Char2Chowla.Part19a.rt2_sq (((subspacePoly V).eval x₀)⁻¹)]
            change (Wfun x) ^ 2 = (Wfun x₀) ^ 2
            rw [hWx, hW0]
          exact inv_injective hinv
        have hmemV : x + x₀ ∈ V := by
          rw [← subspacePoly_eval_eq_zero_iff, subspacePoly_eval_add, hLx, add_self_E]
        exact Finset.mem_image.mpr ⟨x + x₀, (mem_subspaceFinset V _).mpr hmemV,
          by rw [add_assoc, add_self_E, add_zero]⟩
      calc (S.filter (fun x => Wfun x = u)).card
          ≤ ((subspaceFinset V).image (· + x₀)).card := Finset.card_le_card hsub
        _ ≤ (subspaceFinset V).card := Finset.card_image_le
        _ = 2 ^ d := by rw [card_subspaceFinset, hdim]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  calc S.card ≤ T.card * 2 ^ d := Char2Chowla.Part19a.card_le_mul_of_fiber_bound S T Wfun (2 ^ d) hmaps hfib
    _ ≤ 2 * 2 ^ d := Nat.mul_le_mul_right _ hTcard
    _ = 2 ^ (d + 1) := by rw [pow_succ']

private lemma walshHyperShift_degenerate_zero (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D : E) (hD : D ≠ 0) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (s : E → E)
    (s₀ ζ₁ ζ₂ : E) (hs₀ : s₀ ≠ 0) :
    |walshHyperShift tr σ D V s (σ ^ 2 * s₀) s₀ ζ₁ ζ₂| ≤
      (2 ^ (d + 1) : ℤ) * (Fintype.card E : ℤ) := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  set ℓ0 := subspaceCoeffs V 0
  set w := ζ₁ * σ ^ 2 + ζ₂
  let β : E → E := fun x =>
    Char2Chowla.Part19a.rt2 (s₀ * ℓ0 / (D ^ 2 * (subspacePoly V).eval x)) +
    s₀ ^ 2 * ℓ0 / (D ^ 2 * (subspacePoly V).eval x)
  let e : E × E ≃ E × E :=
    { toFun := fun p => (p.1 + σ ^ 2 * p.2, p.2 + σ * D)
      invFun := fun q => (q.1 + σ ^ 2 * (q.2 + σ * D), q.2 + σ * D)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by linear_combination (σ ^ 2 * b + σ ^ 2 * (σ * D)) * h2)
        (by linear_combination (σ * D) * h2)
      right_inv := fun ⟨x, y⟩ => Prod.ext
        (by linear_combination (σ ^ 2 * (y + σ * D)) * h2)
        (by linear_combination (σ * D) * h2) }
  have hchg : |walshHyperShift tr σ D V s (σ ^ 2 * s₀) s₀ ζ₁ ζ₂| =
      |∑ x : E, ∑ y : E,
        chiHyperXY tr D V s x y * chiHyperXY tr D V s x (y + s₀) *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y))| := by
    have hsum : walshHyperShift tr σ D V s (σ ^ 2 * s₀) s₀ ζ₁ ζ₂ =
        Char2Chowla.Part2.signZ2 (tr (w * σ * D)) *
          ∑ x : E, ∑ y : E,
            chiHyperXY tr D V s x y * chiHyperXY tr D V s x (y + s₀) *
              Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y)) := by
      unfold walshHyperShift
      rw [← Fintype.sum_prod_type', Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun ⟨a, b⟩ => ?_)
      have he1 : (e (a, b)).1 = a + σ ^ 2 * b := rfl
      have he2 : (e (a, b)).2 = b + σ * D := rfl
      rw [he1, he2]
      dsimp only [gHyperShift]
      rw [chiHyper_eq_chiHyperXY, chiHyper_eq_chiHyperXY]
      have hx : a + σ ^ 2 * s₀ + σ ^ 2 * (b + s₀) = a + σ ^ 2 * b := by
        linear_combination (σ ^ 2 * s₀) * h2
      have hy : b + s₀ + σ * D = b + σ * D + s₀ := by ring
      have hlin : ζ₁ * a + ζ₂ * b = w * σ * D + (ζ₁ * (a + σ ^ 2 * b) + w * (b + σ * D)) := by
        dsimp only [w]; linear_combination -(ζ₁ * σ ^ 2 * b + ζ₁ * σ ^ 2 * (σ * D) + ζ₂ * (σ * D)) * h2
      rw [hx, hy, hlin, map_add, Char2Chowla.Part2.signZ2_add]; ring
    rw [hsum, abs_mul, Char2Chowla.Part2.abs_signZ2, one_mul]
  rw [hchg]
  set S := Finset.univ.filter (fun x : E => x ∉ V ∧ β x = w)
  have hinner : ∀ x : E,
      |∑ y : E, chiHyperXY tr D V s x y * chiHyperXY tr D V s x (y + s₀) *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y))| ≤
        if x ∈ S then (Fintype.card E : ℤ) else 0 := by
    intro x
    by_cases hxV : x ∈ V
    · have hnot : x ∉ S := fun hm => (Finset.mem_filter.mp hm).2.1 hxV
      simp only [hnot, ↓reduceIte]
      have hz : ∀ y : E, chiHyperXY tr D V s x y * chiHyperXY tr D V s x (y + s₀) *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y)) = 0 := fun y => by
        simp [chiHyperXY, hxV]
      rw [Finset.sum_eq_zero (fun y _ => hz y), abs_zero]
    · set c_x := tr (∑ η ∈ subspaceFinset V,
          (s₀ * (s η) ^ 2 + s₀ ^ 2 * s η + s₀ ^ 3) / (D ^ 2 * (x + η))) + tr (ζ₁ * x)
      have hterm : ∀ y : E,
          chiHyperXY tr D V s x y * chiHyperXY tr D V s x (y + s₀) *
            Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y)) =
          Char2Chowla.Part2.signZ2 c_x * Char2Chowla.Part2.signZ2 (tr ((β x + w) * y)) := by
        intro y
        unfold chiHyperXY
        simp only [hxV, ↓reduceIte]
        rw [← Char2Chowla.Part2.signZ2_add, ← Char2Chowla.Part2.signZ2_add,
          ← Char2Chowla.Part2.signZ2_add]
        congr 1
        rw [← map_add, ← Finset.sum_add_distrib]
        have hdiff : ∑ η ∈ subspaceFinset V,
            ((y + s η) ^ 3 / (D ^ 2 * (x + η)) + (y + s₀ + s η) ^ 3 / (D ^ 2 * (x + η))) =
            (s₀ * ℓ0 / (D ^ 2 * (subspacePoly V).eval x)) * y ^ 2 +
            (s₀ ^ 2 * ℓ0 / (D ^ 2 * (subspacePoly V).eval x)) * y +
            ∑ η ∈ subspaceFinset V, (s₀ * (s η) ^ 2 + s₀ ^ 2 * s η + s₀ ^ 3) / (D ^ 2 * (x + η)) := by
          have hpt : ∀ η ∈ subspaceFinset V,
              (y + s η) ^ 3 / (D ^ 2 * (x + η)) + (y + s₀ + s η) ^ 3 / (D ^ 2 * (x + η)) =
              (s₀ * y ^ 2 + s₀ ^ 2 * y) / D ^ 2 * (x + η)⁻¹ +
                (s₀ * (s η) ^ 2 + s₀ ^ 2 * s η + s₀ ^ 3) / (D ^ 2 * (x + η)) := by
            intro η hη
            have hxη : x + η ≠ 0 := fun h => hxV ((add_eq_zero_iff_E x η).mp h ▸ (mem_subspaceFinset V η).mp hη)
            have hcube : (y + s η) ^ 3 + (y + s₀ + s η) ^ 3 =
                s₀ * y ^ 2 + s₀ ^ 2 * y + (s₀ * (s η) ^ 2 + s₀ ^ 2 * s η + s₀ ^ 3) := by
              linear_combination ((y + s η) ^ 3 + s₀ * (y + s η) ^ 2 + s₀ ^ 2 * (y + s η) +
                s₀ * y * s η) * h2
            have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
            field_simp [hD2, hxη]; rw [hcube]; ring
          rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_inv_subspace_coset V hxV]
          dsimp only [ℓ0]; ring
        rw [hdiff, map_add, map_add, map_add, Char2Chowla.Part19a.tr_mul_sq tr htr_sq]
        dsimp only [β, c_x]
        conv_rhs => rw [add_mul, map_add, add_mul, map_add]
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Char2Chowla.Part2.sum_signZ2_mul tr htr_ne (β x + w),
        abs_mul, Char2Chowla.Part2.abs_signZ2, one_mul]
      by_cases hbw : β x = w
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ((add_eq_zero_iff_E _ _).mpr hbw)),
          ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV, hbw⟩)),
          abs_of_nonneg (Nat.cast_nonneg _)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hbw ((add_eq_zero_iff_E _ _).mp h))),
          ite_eq_right_of_eq_false _ _ (eq_false (fun hm => hbw (Finset.mem_filter.mp hm).2.2)), abs_zero]
  calc |∑ x : E, ∑ y : E, chiHyperXY tr D V s x y * chiHyperXY tr D V s x (y + s₀) *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y))|
      ≤ ∑ x : E, |∑ y : E, chiHyperXY tr D V s x y * chiHyperXY tr D V s x (y + s₀) *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : E, (if x ∈ S then (Fintype.card E : ℤ) else 0) :=
        Finset.sum_le_sum (fun x _ => hinner x)
    _ = (S.card : ℤ) * (Fintype.card E : ℤ) := by rw [← Finset.sum_filter]; simp
    _ ≤ (2 ^ (d + 1) : ℤ) * (Fintype.card E : ℤ) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_degenerate_hyper_solutions_le V hdim D s₀ w hD hs₀)
          (Nat.cast_nonneg _)

/-- **Lemma `lem:Wd(b)`**: when `δ_u = δ₁ + σ² δ₂ ∈ V` and `δ₂ ≠ s(δ_u)` (i.e. `δ ∉ W_P`),
`|walshHyperShift| ≤ 2^{d+1} · |E|`. -/
theorem lem_Wd_part_b (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D : E) (hD : D ≠ 0) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d)
    (s : E → E) (hs_add : ∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂)
    (δ₁ δ₂ ζ₁ ζ₂ : E) (hδu : δ₁ + σ ^ 2 * δ₂ ∈ V) (hsne : δ₂ ≠ s (δ₁ + σ ^ 2 * δ₂)) :
    |walshHyperShift tr σ D V s δ₁ δ₂ ζ₁ ζ₂| ≤ (2 ^ (d + 1) : ℤ) * (Fintype.card E : ℤ) := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  set η' := δ₁ + σ ^ 2 * δ₂
  set s₀ := δ₂ + s η'
  have hs₀ : s₀ ≠ 0 := fun h => hsne ((add_eq_zero_iff_E _ _).mp h)
  set r' := η' + σ ^ 2 * s η'
  have hr' : r' + σ ^ 2 * s η' = η' := by dsimp only [r']; linear_combination (σ ^ 2 * s η') * h2
  have hδ₁ : δ₁ + r' = σ ^ 2 * s₀ := by
    dsimp only [r', s₀, η']; linear_combination δ₁ * h2
  have hδ₂ : δ₂ + s η' = s₀ := rfl
  have hshift : walshHyperShift tr σ D V s δ₁ δ₂ ζ₁ ζ₂ =
      walshHyperShift tr σ D V s (σ ^ 2 * s₀) s₀ ζ₁ ζ₂ := by
    unfold walshHyperShift gHyperShift
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    congr 2
    rw [← chiHyper_W_invariant tr σ D V s hs_add hδu hr' (a + δ₁) (b + δ₂),
      add_assoc, hδ₁, add_assoc, hδ₂]
  rw [hshift]
  exact walshHyperShift_degenerate_zero tr htr_sq htr_ne σ D hD V hdim s s₀ ζ₁ ζ₂ hs₀

end WdPartB

/-! ## §3. Lemma `lem:Wd(c)` and unified `lem:Wd` -/

section WdUnified

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]

/-- **Lemma `lem:Wd(c)`**: for `δ ∈ W_P`, `walshHyperShift ... 0 0 = |E| · (|E| - 2^d)`. -/
theorem lem_Wd_part_c_zero_freq (tr : E →+ ZMod 2)
    (σ D : E) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d)
    (s : E → E) (hs_add : ∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂)
    {η₀ r₀ : E} (hη₀ : η₀ ∈ V) (hr₀ : r₀ + σ ^ 2 * s η₀ = η₀) :
    walshHyperShift tr σ D V s r₀ (s η₀) 0 0 =
      (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - (2 ^ d : ℤ)) := by
  unfold walshHyperShift gHyperShift
  have hpt : ∀ a b : E,
      chiHyper tr σ D V s a b * chiHyper tr σ D V s (a + r₀) (b + s η₀) *
        Char2Chowla.Part2.signZ2 (tr (0 * a + 0 * b)) =
      if a + σ ^ 2 * b ∈ V then 0 else 1 := by
    intro a b
    rw [chiHyper_W_invariant tr σ D V s hs_add hη₀ hr₀ a b]
    simp only [zero_mul, add_zero, map_zero]
    rw [show Char2Chowla.Part2.signZ2 0 = 1 from rfl, mul_one]
    unfold chiHyper; dsimp only
    split_ifs
    · simp
    · rw [← sq, ← sq_abs, Char2Chowla.Part2.abs_signZ2, one_pow]
  have hinner : ∀ b : E,
      (∑ a : E, if a + σ ^ 2 * b ∈ V then (0 : ℤ) else 1) =
        (Fintype.card E : ℤ) - (2 ^ d : ℤ) := by
    intro b
    have hre : (∑ a : E, if a + σ ^ 2 * b ∈ V then (0 : ℤ) else 1) =
        ∑ x : E, if x ∈ V then (0 : ℤ) else 1 :=
      Fintype.sum_equiv (Equiv.addRight (σ ^ 2 * b)) _ _ (fun _ => rfl)
    rw [hre, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : E => x ∈ V)]
    have h1 : (∑ x ∈ Finset.univ.filter (fun x : E => x ∈ V), if x ∈ V then (0 : ℤ) else 1) = 0 :=
      Finset.sum_eq_zero (fun x hx => ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_filter.mp hx).2))
    have h2' : (∑ x ∈ Finset.univ.filter (fun x : E => x ∉ V), if x ∈ V then (0 : ℤ) else 1) =
        ((Finset.univ.filter (fun x : E => x ∉ V)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun x hx => ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_filter.mp hx).2))]; simp
    have hcard : ((Finset.univ.filter (fun x : E => x ∈ V)).card : ℤ) +
        ((Finset.univ.filter (fun x : E => x ∉ V)).card : ℤ) = (Fintype.card E : ℤ) := by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E) (fun x : E => x ∈ V) (fun _ => (1 : ℤ))
      simpa using h
    have hcardV : ((Finset.univ.filter (fun x : E => x ∈ V)).card : ℤ) = (2 ^ d : ℤ) := by
      have h : (Finset.univ.filter (fun x : E => x ∈ V)).card = 2 ^ d := by
        rw [← hdim]; exact card_subspaceFinset V
      exact_mod_cast h
    rw [h1, zero_add, h2']; linarith
  calc ∑ a : E, ∑ b : E,
        chiHyper tr σ D V s a b * chiHyper tr σ D V s (a + r₀) (b + s η₀) *
          Char2Chowla.Part2.signZ2 (tr (0 * a + 0 * b))
      = ∑ a : E, ∑ b : E, (if a + σ ^ 2 * b ∈ V then (0 : ℤ) else 1) :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hpt a b))
    _ = ∑ b : E, ∑ a : E, (if a + σ ^ 2 * b ∈ V then (0 : ℤ) else 1) := Finset.sum_comm
    _ = ∑ _b : E, ((Fintype.card E : ℤ) - (2 ^ d : ℤ)) :=
        Finset.sum_congr rfl (fun b _ => hinner b)
    _ = (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - (2 ^ d : ℤ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Unified Lemma `lem:Wd`**: for every shift `δ = (δ₁, δ₂) ∉ W_P`,
`|walshHyperShift| ≤ 2^{d+2} · |E|`. -/
theorem lem_Wd_unified (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D : E) (hD : D ≠ 0) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d)
    (s : E → E) (hs_add : ∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂)
    (δ₁ δ₂ ζ₁ ζ₂ : E)
    (hnotW : ¬ (δ₁ + σ ^ 2 * δ₂ ∈ V ∧ δ₂ = s (δ₁ + σ ^ 2 * δ₂))) :
    |walshHyperShift tr σ D V s δ₁ δ₂ ζ₁ ζ₂| ≤ (2 ^ (d + 2) : ℤ) * (Fintype.card E : ℤ) := by
  by_cases hδu : δ₁ + σ ^ 2 * δ₂ ∈ V
  · have hsne : δ₂ ≠ s (δ₁ + σ ^ 2 * δ₂) := fun h => hnotW ⟨hδu, h⟩
    calc |walshHyperShift tr σ D V s δ₁ δ₂ ζ₁ ζ₂|
        ≤ (2 ^ (d + 1) : ℤ) * (Fintype.card E : ℤ) :=
          lem_Wd_part_b tr htr_sq htr_ne σ D hD V hdim s hs_add δ₁ δ₂ ζ₁ ζ₂ hδu hsne
      _ ≤ (2 ^ (d + 2) : ℤ) * (Fintype.card E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d + 1 ≤ d + 2)
  · exact lem_Wd_part_a tr htr_sq htr_ne σ D hD V hdim s hs_add δ₁ δ₂ ζ₁ ζ₂ hδu

end WdUnified

/-! ## §4. Polynomial-ring lift of `lem:Wd` to `Part17e.localWalsh` -/

section PolynomialLift

open scoped Classical

/-- Shifted hypercube local character on `(ZMod 2)[X]` at a prime `P`:
`chiPHyperShift F₁ δ₁ V' sh₁ sh₂ P A B = chiPHyper(A, B) · chiPHyper(A + sh₁, B + sh₂)`. -/
noncomputable def chiPHyperShift (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (sh₁ sh₂ P A B : (ZMod 2)[X]) : ℤ :=
  chiPHyper F₁ δ₁ V' P A B * chiPHyper F₁ δ₁ V' P (A + sh₁) (B + sh₂)

theorem chiPHyperShift_modByMonic (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (sh₁ sh₂ P A B : (ZMod 2)[X]) :
    chiPHyperShift F₁ δ₁ V' sh₁ sh₂ P A B =
      chiPHyperShift F₁ δ₁ V' sh₁ sh₂ P (A %ₘ P) (B %ₘ P) := by
  unfold chiPHyperShift
  have h1 := chiPHyper_modByMonic F₁ δ₁ V' P A B
  have h2 : chiPHyper F₁ δ₁ V' P (A + sh₁) (B + sh₂) =
      chiPHyper F₁ δ₁ V' P (A %ₘ P + sh₁) (B %ₘ P + sh₂) := by
    unfold chiPHyper
    refine Finset.prod_congr rfl (fun ν _ => ?_)
    unfold Char2Chowla.Part17c.chiP
    split_ifs with hIrr
    · simp only [Char2Chowla.Part17c.chiPaux, Char2Chowla.Part17c.localPhiSimple,
        map_add, Char2Chowla.Part17c.mk_modByMonic]
    · rfl
  rw [h1, h2]

theorem abs_chiPHyperShift_le_one (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (sh₁ sh₂ P A B : (ZMod 2)[X]) :
    |chiPHyperShift F₁ δ₁ V' sh₁ sh₂ P A B| ≤ 1 := by
  unfold chiPHyperShift; rw [abs_mul]
  exact (mul_le_mul (abs_chiPHyper_le_one F₁ δ₁ V' P A B)
    (abs_chiPHyper_le_one F₁ δ₁ V' P (A + sh₁) (B + sh₂)) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)

/-- **Polynomial-ring lift of Lemma `lem:Wd`**: at any good simple prime `P ∥ F₁` (`P ∤ B_V`)
and any shift `(sh₁, sh₂)` not in `W_P` modulo `P`,
`|localWalsh P (chiPHyperShift F₁ δ₁ V' sh₁ sh₂) u t| ≤ 2^{d+2} · 2^{deg P}`. -/
theorem abs_localWalsh_chiPHyperShift_le {F₁ P sh₁ sh₂ : (ZMod 2)[X]}
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hP : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hPB : ¬ (P ∣ hypercubeBadPoly V))
    (hnotW : ¬ ∃ ν ∈ V, P ∣ (sh₁ + Char2Chowla.Part5.split0 ν) ∧
      P ∣ (sh₂ + Char2Chowla.Part5.split1 ν))
    (u t : (ZMod 2)[X]) :
    |Char2Chowla.Part17e.localWalsh P (chiPHyperShift F₁ δ₁ V' sh₁ sh₂) u t| ≤
      (2 ^ (Module.finrank (ZMod 2) V + 2) : ℤ) * (2 : ℤ) ^ P.natDegree := by
  have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  obtain ⟨ι, hι⟩ := Char2Chowla.Part17g.exists_inv_derivative hP h1 hIrr
  rw [Char2Chowla.Part17g.localWalsh_eq_walshAdjoin hP h1 (chiPHyperShift F₁ δ₁ V' sh₁ sh₂) hι u t]
  set p₁ : AdjoinRoot P := AdjoinRoot.mk P (ι * u)
  set p₂ : AdjoinRoot P := AdjoinRoot.mk P (ι * t)
  have hbridge : Char2Chowla.Part17g.walshAdjoin P hP (chiPHyperShift F₁ δ₁ V' sh₁ sh₂) p₁ p₂ =
      walshHyperShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
        (Char2Chowla.Part17b.dLocal P F₁) (localSubspace P V) (localS P V)
        (AdjoinRoot.mk P sh₁) (AdjoinRoot.mk P sh₂) p₁ p₂ := by
    unfold Char2Chowla.Part17g.walshAdjoin walshHyperShift
    rw [Finset.sum_comm]
    have hpt : ∀ (a b : Polynomial.degreeLT (ZMod 2) P.natDegree),
        chiPHyperShift F₁ δ₁ V' sh₁ sh₂ P a.1 b.1 *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) =
        gHyperShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
          (Char2Chowla.Part17b.dLocal P F₁) (localSubspace P V) (localS P V)
          (AdjoinRoot.mk P sh₁) (AdjoinRoot.mk P sh₂)
          (AdjoinRoot.mk P a.1) (AdjoinRoot.mk P b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) := by
      intro a b; congr 1
      unfold chiPHyperShift gHyperShift
      rw [prod_chiP_eq_chiHyper hP hIrr hV'le hδ₁V hδ₁not hsplit hPB a.1 b.1,
        prod_chiP_eq_chiHyper hP hIrr hV'le hδ₁V hδ₁not hsplit hPB (a.1 + sh₁) (b.1 + sh₂),
        map_add, map_add]
    simp_rw [hpt]
    have hinner : ∀ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
          gHyperShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
            (Char2Chowla.Part17b.dLocal P F₁) (localSubspace P V) (localS P V)
            (AdjoinRoot.mk P sh₁) (AdjoinRoot.mk P sh₂) (AdjoinRoot.mk P a.1) (AdjoinRoot.mk P b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1))) =
        ∑ b : AdjoinRoot P,
          gHyperShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
            (Char2Chowla.Part17b.dLocal P F₁) (localSubspace P V) (localS P V)
            (AdjoinRoot.mk P sh₁) (AdjoinRoot.mk P sh₂) (AdjoinRoot.mk P a.1) b *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)) := fun a =>
      Char2Chowla.Part17c.sum_degreeLT_adjoinRoot P hP h1 (fun b : AdjoinRoot P =>
        gHyperShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
          (Char2Chowla.Part17b.dLocal P F₁) (localSubspace P V) (localS P V)
          (AdjoinRoot.mk P sh₁) (AdjoinRoot.mk P sh₂) (AdjoinRoot.mk P a.1) b *
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
          (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)))
    simp_rw [hinner]
    exact Char2Chowla.Part17c.sum_degreeLT_adjoinRoot P hP h1 (fun a : AdjoinRoot P =>
      ∑ b : AdjoinRoot P,
        gHyperShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
          (Char2Chowla.Part17b.dLocal P F₁) (localSubspace P V) (localS P V)
          (AdjoinRoot.mk P sh₁) (AdjoinRoot.mk P sh₂) a b *
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (p₁ * a + p₂ * b)))
  rw [hbridge]
  have hD : Char2Chowla.Part17b.dLocal P F₁ ≠ 0 :=
    Char2Chowla.Part17b.dLocal_ne_zero P F₁ hP1 hP2
  have hnotW' : ¬ (AdjoinRoot.mk P sh₁ + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P sh₂ ∈
        localSubspace P V ∧
      AdjoinRoot.mk P sh₂ = localS P V (AdjoinRoot.mk P sh₁ +
        (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P sh₂)) := by
    rintro ⟨⟨ν, hνV, hηeq⟩, hs2⟩
    apply hnotW
    refine ⟨ν, hνV, ?_, ?_⟩
    · have h2eq : AdjoinRoot.mk P sh₂ = AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) := by
        rw [hs2, ← hηeq, localS_etaLinearMap P V hPB hνV]
      have h1eq : AdjoinRoot.mk P sh₁ = AdjoinRoot.mk P (Char2Chowla.Part5.split0 ν) := by
        have h := hηeq.symm
        change AdjoinRoot.mk P sh₁ + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P sh₂ =
          AdjoinRoot.mk P (Char2Chowla.Part5.split0 ν) +
          (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) at h
        rw [h2eq] at h; exact add_right_cancel h
      exact (AdjoinRoot.mk_eq_zero (f := P)).mp (by rw [map_add, h1eq, add_self_E])
    · have h2eq : AdjoinRoot.mk P sh₂ = AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) := by
        rw [hs2, ← hηeq, localS_etaLinearMap P V hPB hνV]
      exact (AdjoinRoot.mk_eq_zero (f := P)).mp (by rw [map_add, h2eq, add_self_E])
  have hbound := lem_Wd_unified (Char2Chowla.Part17b.trE P hP)
    (Char2Chowla.Part17b.trE_sq hP h1) (Char2Chowla.Part17b.trE_ne_zero hP h1 hIrr)
    (Char2Chowla.Part17b.sigmaRoot P) (Char2Chowla.Part17b.dLocal P F₁) hD
    (localSubspace P V) (finrank_localSubspace P V hPB) (localS P V)
    (fun _ ha _ hb => localS_add P V hPB ha hb)
    (AdjoinRoot.mk P sh₁) (AdjoinRoot.mk P sh₂) p₁ p₂ hnotW'
  rw [Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP] at hbound
  exact_mod_cast hbound

end PolynomialLift

end Char2Chowla.Part22a3
