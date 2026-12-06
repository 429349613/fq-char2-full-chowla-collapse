/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part2DoubleFrobenius
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase
import Char2Chowla.Part17cDoubleFrobeniusGlobalBridge
import Char2Chowla.Part17eRegionIVAndTheorem11Assembly
import Char2Chowla.Part17gRegionIVAndTheorem11Final

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 19a: Shifted Local Characters and the Elementary Bound `W(8)`

This module formalizes **Lemma 1 (`W(8)`)** for shifted local Double-Frobenius characters over an
arbitrary finite field `E` of characteristic `2`, together with its polynomial-ring lift to
`Part17e.localWalsh` at any good simple prime `P ∥ F₁` (`P ∤ h₀`).

## Main Results

* `Char2Chowla.Part19a.walshShift_abs_le_four_card`: on the two degenerate lines `δ_u ∈ {0, η}`
  with `δ ∉ {0, h̄}`, `|walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂| ≤ 4 · |E|`.
* `Char2Chowla.Part19a.walshShift_abs_le_eight_card_generic`: for generic shifts `δ_u ∉ {0, η}`,
  `|walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂| ≤ 8 · |E|`.
* `Char2Chowla.Part19a.walshShift_abs_le_eight_card`: unified **Lemma 1 (`W(8)`)** for every
  `δ ∈ E² \ {0, h̄}`.
* `Char2Chowla.Part19a.abs_localWalsh_chiPShift_le_eight`: polynomial-ring lift to
  `Part17e.localWalsh P (chiPShift F₁ h₀ δ₁ δ₂) u t` at any good simple prime `P ∥ F₁` (`P ∤ h₀`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part19a

open Polynomial Finset

/-! ## §1. Characteristic-2 field helpers and inverse Frobenius roots -/

section FieldHelpers

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

omit [Fintype E] in
private lemma two_eq_zero_E : (2 : E) = 0 := by
  exact_mod_cast CharP.cast_eq_zero E 2

omit [Fintype E] in
private lemma add_self_E (x : E) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

omit [Fintype E] in
private lemma add_eq_zero_iff_E (a b : E) : a + b = 0 ↔ a = b :=
  Char2Chowla.Part17b.add_eq_zero_iff_eq a b

/-- Square root `x ↦ x^{1/2}` via inverse Frobenius on a finite field of characteristic `2`. -/
noncomputable def rt2 (x : E) : E :=
  (Char2Chowla.Part2.frobEquiv E).symm x

/-- Fourth root `x ↦ x^{1/4}` on a finite field of characteristic `2`. -/
noncomputable def rt4 (x : E) : E :=
  rt2 (rt2 x)

/-- Eighth root `x ↦ x^{1/8}` on a finite field of characteristic `2`. -/
noncomputable def rt8 (x : E) : E :=
  rt2 (rt4 x)

theorem rt2_sq (x : E) : (rt2 x) ^ 2 = x :=
  Char2Chowla.Part2.frobEquiv_symm_sq x

theorem rt4_pow_four (x : E) : (rt4 x) ^ 4 = x := by
  calc (rt4 x) ^ 4 = ((rt2 (rt2 x)) ^ 2) ^ 2 := by unfold rt4; ring
    _ = (rt2 x) ^ 2 := by rw [rt2_sq]
    _ = x := rt2_sq x

theorem rt8_pow_eight (x : E) : (rt8 x) ^ 8 = x := by
  calc (rt8 x) ^ 8 = ((rt2 (rt4 x)) ^ 2) ^ 4 := by unfold rt8; ring
    _ = (rt4 x) ^ 4 := by rw [rt2_sq]
    _ = x := rt4_pow_four x

theorem rt2_mul (a b : E) : rt2 (a * b) = rt2 a * rt2 b := by
  apply (Char2Chowla.Part2.frobEquiv E).injective
  change (rt2 (a * b)) ^ 2 = (rt2 a * rt2 b) ^ 2
  rw [rt2_sq, mul_pow, rt2_sq, rt2_sq]

theorem rt2_add (a b : E) : rt2 (a + b) = rt2 a + rt2 b := by
  apply (Char2Chowla.Part2.frobEquiv E).injective
  change (rt2 (a + b)) ^ 2 = (rt2 a + rt2 b) ^ 2
  rw [rt2_sq, CharTwo.add_sq, rt2_sq, rt2_sq]

theorem rt2_ne_zero {x : E} (hx : x ≠ 0) : rt2 x ≠ 0 := fun h => by
  have h1 := rt2_sq x
  rw [h, zero_pow (by decide : 2 ≠ 0)] at h1
  exact hx h1.symm

theorem rt8_ne_zero {x : E} (hx : x ≠ 0) : rt8 x ≠ 0 :=
  rt2_ne_zero (rt2_ne_zero (rt2_ne_zero hx))

theorem tr_rt2 (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (z : E) :
    tr (rt2 z) = tr z := by
  rw [← htr_sq (rt2 z), rt2_sq]

theorem tr_rt4 (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (z : E) :
    tr (rt4 z) = tr z := by
  unfold rt4; rw [tr_rt2 tr htr_sq, tr_rt2 tr htr_sq]

theorem tr_mul_sq (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (a x : E) :
    tr (a * x ^ 2) = tr (rt2 a * x) := by
  rw [← htr_sq (rt2 a * x), mul_pow, rt2_sq]

theorem tr_mul_pow_four (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (a x : E) :
    tr (a * x ^ 4) = tr (rt4 a * x) := by
  have h4 : a * x ^ 4 = (rt2 a * x ^ 2) ^ 2 := by
    rw [mul_pow, rt2_sq]; ring
  rw [h4, htr_sq, tr_mul_sq tr htr_sq]; rfl

omit [CharP E 2] in
/-- A nonzero polynomial of degree `≤ d` over a field `E` has at most `d` roots in `E`. -/
theorem card_filter_eval_eq_zero_le [DecidableEq E] (P : E[X]) (hP : P ≠ 0) (d : ℕ)
    (hd : P.natDegree ≤ d) :
    (Finset.univ.filter (fun x : E => P.eval x = 0)).card ≤ d := by
  have hsub : Finset.univ.filter (fun x : E => P.eval x = 0) ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact (Finset.mem_filter.mp hx).2
  calc (Finset.univ.filter (fun x : E => P.eval x = 0)).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ d := hd

/-- Fiber counting: if `f` maps `S` into `T` with every fiber of size `≤ k`, then `|S| ≤ |T| * k`. -/
theorem card_le_mul_of_fiber_bound {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (k : ℕ)
    (hmaps : ∀ x ∈ S, f x ∈ T)
    (hfib : ∀ y ∈ T, (S.filter (fun x => f x = y)).card ≤ k) :
    S.card ≤ T.card * k := by
  have hpart : S.card = ∑ y ∈ T, (S.filter (fun x => f x = y)).card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.card_eq_sum_ones]
  rw [hpart]
  calc ∑ y ∈ T, (S.filter (fun x => f x = y)).card
      ≤ ∑ _y ∈ T, k := Finset.sum_le_sum hfib
    _ = T.card * k := by simp

end FieldHelpers

/-! ## §2. Shifted local character `gShift` and coordinate change `(a, b) ↦ (x, y)` -/

section ShiftedCharacter

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

/-- General two-point local character `χ_P` in pure-cube form `(4.4)`. -/
noncomputable def chiGen (tr : E →+ ZMod 2) (σ D h00 h01 : E) (a b : E) : ℤ :=
  let η := h00 + σ ^ 2 * h01
  let x := a + σ ^ 2 * b
  if x = 0 ∨ x + η = 0 then 0
  else Char2Chowla.Part2.signZ2
    (tr ((b + σ * D) ^ 3 / (D ^ 2 * x)) +
      tr ((b + h01 + σ * D) ^ 3 / (D ^ 2 * (x + η))))

/-- Shifted local character `g_δ(a, b) = χ_P(a, b) · χ_P(a + δ₁, b + δ₂)`. -/
noncomputable def gShift (tr : E →+ ZMod 2) (σ D h00 h01 δ₁ δ₂ : E) (a b : E) : ℤ :=
  chiGen tr σ D h00 h01 a b * chiGen tr σ D h00 h01 (a + δ₁) (b + δ₂)

/-- 2D Walsh transform of the shifted local character `g_δ`. -/
noncomputable def walshShift (tr : E →+ ZMod 2) (σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ : E) : ℤ :=
  ∑ a : E, ∑ b : E,
    gShift tr σ D h00 h01 δ₁ δ₂ a b * Char2Chowla.Part2.signZ2 (tr (ζ₁ * a + ζ₂ * b))

/-- Local character in `(x, y)` coordinates (`x = a + σ² b`, `y = b + σ D`). -/
noncomputable def chiXY (tr : E →+ ZMod 2) (D η h01 : E) (x y : E) : ℤ :=
  if x = 0 ∨ x = η then 0
  else Char2Chowla.Part2.signZ2
    (tr (y ^ 3 / (D ^ 2 * x)) + tr ((y + h01) ^ 3 / (D ^ 2 * (x + η))))

/-- Shifted local character in `(x, y)` coordinates. -/
noncomputable def gXY (tr : E →+ ZMod 2) (D η h01 δu δ₂ : E) (x y : E) : ℤ :=
  chiXY tr D η h01 x y * chiXY tr D η h01 (x + δu) (y + δ₂)

/-- 2D Walsh transform in `(x, y)` coordinates with linear phase `(ζ₁, w)`. -/
noncomputable def walshXY (tr : E →+ ZMod 2) (D η h01 δu δ₂ ζ₁ w : E) : ℤ :=
  ∑ x : E, ∑ y : E,
    gXY tr D η h01 δu δ₂ x y * Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y))

omit [Fintype E] in
/-- Exact `h̄`-invariance of `chiXY`. -/
theorem chiXY_shift_hbar (tr : E →+ ZMod 2) (D η h01 x y : E) :
    chiXY tr D η h01 (x + η) (y + h01) = chiXY tr D η h01 x y := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  have hcond : (x + η = 0 ∨ x + η = η) ↔ (x = 0 ∨ x = η) := by
    rw [add_eq_zero_iff_E]
    constructor
    · rintro (rfl | h)
      · right; rfl
      · left; exact add_right_cancel (by rw [h, zero_add])
    · rintro (rfl | rfl)
      · right; rw [zero_add]
      · left; rfl
  unfold chiXY
  by_cases hc : x = 0 ∨ x = η
  · have hc' : x + η = 0 ∨ x + η = η := hcond.mpr hc
    simp only [hc, hc', ↓reduceIte]
  · have hc' : ¬ (x + η = 0 ∨ x + η = η) := fun h => hc (hcond.mp h)
    simp only [hc, hc', ↓reduceIte]
    have hx2 : x + η + η = x := by rw [add_assoc, add_self_E, add_zero]
    have hy2 : y + h01 + h01 = y := by rw [add_assoc, add_self_E, add_zero]
    rw [hx2, hy2, add_comm]

omit [Fintype E] in
/-- `h̄`-invariance of `gXY`: shifting `(δu, δ₂)` by `(η, h01)` leaves `gXY` unchanged. -/
theorem gXY_shift_hbar (tr : E →+ ZMod 2) (D η h01 δu δ₂ x y : E) :
    gXY tr D η h01 (δu + η) (δ₂ + h01) x y = gXY tr D η h01 δu δ₂ x y := by
  unfold gXY
  have hx : x + (δu + η) = (x + δu) + η := by ring
  have hy : y + (δ₂ + h01) = (y + δ₂) + h01 := by ring
  rw [hx, hy, chiXY_shift_hbar]

/-- Affine bijection `(a, b) ↦ (a + σ² b, b + σ D)` reducing `|walshShift|` to `|walshXY|`. -/
theorem abs_walshShift_eq_abs_walshXY (tr : E →+ ZMod 2) (σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ : E) :
    |walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂| =
      |walshXY tr D (h00 + σ ^ 2 * h01) h01 (δ₁ + σ ^ 2 * δ₂) δ₂ ζ₁ (ζ₁ * σ ^ 2 + ζ₂)| := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  set η := h00 + σ ^ 2 * h01
  set δu := δ₁ + σ ^ 2 * δ₂
  set w := ζ₁ * σ ^ 2 + ζ₂
  let e : E × E ≃ E × E :=
    { toFun := fun p => (p.1 + σ ^ 2 * p.2, p.2 + σ * D)
      invFun := fun q => (q.1 + σ ^ 2 * (q.2 + σ * D), q.2 + σ * D)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by linear_combination (σ ^ 2 * b + σ ^ 2 * (σ * D)) * h2)
        (by linear_combination (σ * D) * h2)
      right_inv := fun ⟨x, y⟩ => Prod.ext
        (by linear_combination (σ ^ 2 * (y + σ * D)) * h2)
        (by linear_combination (σ * D) * h2) }
  have hchi : ∀ a b : E, chiGen tr σ D h00 h01 a b = chiXY tr D η h01 (a + σ ^ 2 * b) (b + σ * D) := by
    intro a b
    unfold chiGen chiXY
    dsimp only
    have hiff : (a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b + η = 0) ↔
        (a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b = η) := by
      rw [add_eq_zero_iff_E (a + σ ^ 2 * b) η]
    change (if a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b + η = 0 then (0 : ℤ)
        else Char2Chowla.Part2.signZ2 (tr ((b + σ * D) ^ 3 / (D ^ 2 * (a + σ ^ 2 * b))) +
          tr ((b + h01 + σ * D) ^ 3 / (D ^ 2 * (a + σ ^ 2 * b + η))))) =
      (if a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b = η then (0 : ℤ)
        else Char2Chowla.Part2.signZ2 (tr ((b + σ * D) ^ 3 / (D ^ 2 * (a + σ ^ 2 * b))) +
          tr ((b + σ * D + h01) ^ 3 / (D ^ 2 * (a + σ ^ 2 * b + η)))))
    by_cases hc : a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b = η
    · have hc' : a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b + η = 0 := hiff.mpr hc
      simp only [hc, hc', ↓reduceIte]
    · have hc' : ¬ (a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b + η = 0) := fun h => hc (hiff.mp h)
      simp only [hc, hc', ↓reduceIte]
      have hy : b + h01 + σ * D = b + σ * D + h01 := by ring
      rw [hy]
  have hsum : walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ =
      Char2Chowla.Part2.signZ2 (tr (w * (σ * D))) * walshXY tr D η h01 δu δ₂ ζ₁ w := by
    unfold walshShift walshXY
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ (fun ⟨a, b⟩ => ?_)
    change gShift tr σ D h00 h01 δ₁ δ₂ a b * Char2Chowla.Part2.signZ2 (tr (ζ₁ * a + ζ₂ * b)) =
      Char2Chowla.Part2.signZ2 (tr (w * (σ * D))) *
        (gXY tr D η h01 δu δ₂ (a + σ ^ 2 * b) (b + σ * D) *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * (a + σ ^ 2 * b) + w * (b + σ * D))))
    dsimp only [gShift, gXY]
    rw [hchi a b, hchi (a + δ₁) (b + δ₂)]
    have hx' : a + δ₁ + σ ^ 2 * (b + δ₂) = (a + σ ^ 2 * b) + δu := by dsimp only [δu]; ring
    have hy' : b + δ₂ + σ * D = (b + σ * D) + δ₂ := by ring
    have hlin : ζ₁ * a + ζ₂ * b =
        w * (σ * D) + (ζ₁ * (a + σ ^ 2 * b) + w * (b + σ * D)) := by
      dsimp only [w]
      linear_combination -(ζ₁ * σ ^ 2 * b + (ζ₁ * σ ^ 2 + ζ₂) * (σ * D)) * h2
    rw [hx', hy', hlin, map_add, Char2Chowla.Part2.signZ2_add]
    ring
  rw [hsum, abs_mul, Char2Chowla.Part2.abs_signZ2, one_mul]

end ShiftedCharacter

/-! ## §3. Degenerate lines `δ_u ∈ {0, η}`: the `4 · |E|` bound -/

section DegenerateLines

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

private lemma degenerate_phase_split (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (D η h01 s w x y : E) (hx0 : x ≠ 0) (hxη : x ≠ η) :
    let α := η / (x * (x + η))
    let β := rt2 (s / D ^ 2 * α) + s ^ 2 / D ^ 2 * α
    let c := tr ((s ^ 3 / (D ^ 2 * x)) + ((s * h01 ^ 2 + s ^ 2 * h01 + s ^ 3) / (D ^ 2 * (x + η))))
    tr (y ^ 3 / (D ^ 2 * x)) + tr ((y + h01) ^ 3 / (D ^ 2 * (x + η))) +
      (tr ((y + s) ^ 3 / (D ^ 2 * x)) + tr ((y + s + h01) ^ 3 / (D ^ 2 * (x + η)))) +
      tr (w * y) = tr ((β + w) * y) + c := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  have hxη' : x + η ≠ 0 := fun h => hxη ((add_eq_zero_iff_E x η).mp h)
  intro α β c
  have hsum_inv : (1 : E) / (D ^ 2 * x) + 1 / (D ^ 2 * (x + η)) = α / D ^ 2 := by
    by_cases hD : D = 0
    · subst hD; simp [α]
    · have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
      dsimp only [α]
      field_simp [hD2, hx0, hxη']
      linear_combination x * h2
  have hcube1 : y ^ 3 + (y + s) ^ 3 = s * y ^ 2 + s ^ 2 * y + s ^ 3 := by
    linear_combination (s * y ^ 2 + s ^ 2 * y + y ^ 3) * h2
  have hcube2 : (y + h01) ^ 3 + (y + s + h01) ^ 3 =
      s * y ^ 2 + s ^ 2 * y + (s * h01 ^ 2 + s ^ 2 * h01 + s ^ 3) := by
    linear_combination ((y + h01) ^ 3 + s * (y ^ 2 + h01 ^ 2) + s ^ 2 * (y + h01) +
      3 * s * y * h01) * h2
  have hcomb :
      y ^ 3 / (D ^ 2 * x) + (y + h01) ^ 3 / (D ^ 2 * (x + η)) +
        ((y + s) ^ 3 / (D ^ 2 * x) + (y + s + h01) ^ 3 / (D ^ 2 * (x + η))) =
      (s / D ^ 2 * α) * y ^ 2 + (s ^ 2 / D ^ 2 * α) * y +
        (s ^ 3 / (D ^ 2 * x) + (s * h01 ^ 2 + s ^ 2 * h01 + s ^ 3) / (D ^ 2 * (x + η))) := by
    calc y ^ 3 / (D ^ 2 * x) + (y + h01) ^ 3 / (D ^ 2 * (x + η)) +
            ((y + s) ^ 3 / (D ^ 2 * x) + (y + s + h01) ^ 3 / (D ^ 2 * (x + η)))
        = (y ^ 3 + (y + s) ^ 3) / (D ^ 2 * x) +
            ((y + h01) ^ 3 + (y + s + h01) ^ 3) / (D ^ 2 * (x + η)) := by ring
      _ = (s * y ^ 2 + s ^ 2 * y) * (1 / (D ^ 2 * x) + 1 / (D ^ 2 * (x + η))) +
            (s ^ 3 / (D ^ 2 * x) + (s * h01 ^ 2 + s ^ 2 * h01 + s ^ 3) / (D ^ 2 * (x + η))) := by
          rw [hcube1, hcube2]; ring
      _ = (s / D ^ 2 * α) * y ^ 2 + (s ^ 2 / D ^ 2 * α) * y +
            (s ^ 3 / (D ^ 2 * x) + (s * h01 ^ 2 + s ^ 2 * h01 + s ^ 3) / (D ^ 2 * (x + η))) := by
          rw [hsum_inv]; ring
  rw [← map_add, ← map_add, ← map_add, hcomb, map_add, map_add,
    tr_mul_sq tr htr_sq]
  have hrhs : tr ((β + w) * y) = tr (rt2 (s / D ^ 2 * α) * y) + tr (s ^ 2 / D ^ 2 * α * y) + tr (w * y) := by
    dsimp only [β]
    rw [add_mul, add_mul, map_add, map_add]
  rw [hrhs]
  ring

private lemma card_degenerate_solutions_le_four [DecidableEq E]
    (D η s w : E) (hD : D ≠ 0) (hη : η ≠ 0) (hs : s ≠ 0) :
    (Finset.univ.filter (fun x : E =>
      x ≠ 0 ∧ x ≠ η ∧
        rt2 (s / D ^ 2 * (η / (x * (x + η)))) + s ^ 2 / D ^ 2 * (η / (x * (x + η))) = w)).card ≤ 4 := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  set S := Finset.univ.filter (fun x : E =>
    x ≠ 0 ∧ x ≠ η ∧
      rt2 (s / D ^ 2 * (η / (x * (x + η)))) + s ^ 2 / D ^ 2 * (η / (x * (x + η))) = w)
  let U : E → E := fun x => rt2 (η / (x * (x + η)))
  set c₂ : E := s ^ 2 / D ^ 2
  set c₁ : E := rt2 (s / D ^ 2)
  have hc₂ : c₂ ≠ 0 := div_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hD)
  set P : E[X] := Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C w
  have hPdeg : P.natDegree = 2 := by
    have hlt : (Polynomial.C c₁ * Polynomial.X + Polynomial.C w).natDegree < 2 := by
      calc (Polynomial.C c₁ * Polynomial.X + Polynomial.C w).natDegree
          ≤ max (Polynomial.C c₁ * Polynomial.X).natDegree (Polynomial.C w).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max
            (le_trans Polynomial.natDegree_mul_le (by simp))
            (by simp)
        _ < 2 := by decide
    have hlead : (Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul hc₂, Polynomial.natDegree_X_pow]
    rw [show P = Polynomial.C c₂ * Polynomial.X ^ 2 + (Polynomial.C c₁ * Polynomial.X + Polynomial.C w) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hP0 : P ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hPdeg; omega
  set T := Finset.univ.filter (fun u : E => P.eval u = 0)
  have hTcard : T.card ≤ 2 := card_filter_eval_eq_zero_le P hP0 2 (le_of_eq hPdeg)
  have hmaps : ∀ x ∈ S, U x ∈ T := by
    intro x hx
    obtain ⟨_, _, hβ⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hU2 : (U x) ^ 2 = η / (x * (x + η)) := rt2_sq _
    have hrt : rt2 (s / D ^ 2 * (η / (x * (x + η)))) = c₁ * U x := rt2_mul _ _
    rw [hU2, ← hrt]
    change c₂ * (η / (x * (x + η))) + rt2 (s / D ^ 2 * (η / (x * (x + η)))) + w = 0
    rw [add_comm (c₂ * _), hβ, add_self_E]
  have hfib : ∀ u ∈ T, (S.filter (fun x => U x = u)).card ≤ 2 := by
    intro u _
    by_cases hu : u = 0
    · subst hu
      have hemp : S.filter (fun x => U x = 0) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hmem := Finset.mem_filter.mp hx
        obtain ⟨hx0, hxη, _⟩ := (Finset.mem_filter.mp hmem.1).2
        have hxη' : x + η ≠ 0 := fun h => hxη ((add_eq_zero_iff_E x η).mp h)
        have hU0 : U x = 0 := hmem.2
        have hsq : (U x) ^ 2 = η / (x * (x + η)) := rt2_sq _
        rw [hU0, zero_pow (by decide : 2 ≠ 0)] at hsq
        exact div_ne_zero hη (mul_ne_zero hx0 hxη') hsq.symm
      rw [hemp]; simp
    · set Q : E[X] := Polynomial.C (u ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (u ^ 2 * η) * Polynomial.X + Polynomial.C η
      have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      have hQdeg : Q.natDegree = 2 := by
        have hlt : (Polynomial.C (u ^ 2 * η) * Polynomial.X + Polynomial.C η).natDegree < 2 := by
          calc (Polynomial.C (u ^ 2 * η) * Polynomial.X + Polynomial.C η).natDegree
              ≤ max (Polynomial.C (u ^ 2 * η) * Polynomial.X).natDegree (Polynomial.C η).natDegree :=
                Polynomial.natDegree_add_le _ _
            _ ≤ max 1 0 := max_le_max
                (le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]))
                (by rw [Polynomial.natDegree_C])
            _ < 2 := by decide
        have hlead : (Polynomial.C (u ^ 2) * Polynomial.X ^ 2).natDegree = 2 := by
          rw [Polynomial.natDegree_C_mul hu2, Polynomial.natDegree_X_pow]
        rw [show Q = Polynomial.C (u ^ 2) * Polynomial.X ^ 2 +
            (Polynomial.C (u ^ 2 * η) * Polynomial.X + Polynomial.C η) by ring,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
      have hQ0 : Q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hQdeg; omega
      have hsub : S.filter (fun x => U x = u) ⊆ Finset.univ.filter (fun x : E => Q.eval x = 0) := by
        intro x hx
        have hmem := Finset.mem_filter.mp hx
        obtain ⟨hx0, hxη, _⟩ := (Finset.mem_filter.mp hmem.1).2
        have hxη' : x + η ≠ 0 := fun h => hxη ((add_eq_zero_iff_E x η).mp h)
        have hsq : u ^ 2 = η / (x * (x + η)) := by rw [← hmem.2]; exact rt2_sq _
        have hmul : u ^ 2 * (x * (x + η)) = η := by
          rw [hsq, div_mul_cancel₀ _ (mul_ne_zero hx0 hxη')]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hsum : u ^ 2 * x ^ 2 + u ^ 2 * η * x + η = u ^ 2 * (x * (x + η)) + η := by ring
        rw [hsum, hmul, add_self_E]
      exact le_trans (Finset.card_le_card hsub) (card_filter_eval_eq_zero_le Q hQ0 2 (le_of_eq hQdeg))
  calc S.card ≤ T.card * 2 := card_le_mul_of_fiber_bound S T U 2 hmaps hfib
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hTcard
    _ = 4 := by norm_num

/-- **Degenerate line `δ_u = 0, δ₂ ≠ 0` bound**: `|walshXY| ≤ 4 · |E|`. -/
theorem walshXY_abs_le_four_card_zero (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (D η h01 s ζ₁ w : E) (hD : D ≠ 0) (hη : η ≠ 0) (hs : s ≠ 0) :
    |walshXY tr D η h01 0 s ζ₁ w| ≤ 4 * (Fintype.card E : ℤ) := by
  classical
  let β : E → E := fun x =>
    rt2 (s / D ^ 2 * (η / (x * (x + η)))) + s ^ 2 / D ^ 2 * (η / (x * (x + η)))
  set S := Finset.univ.filter (fun x : E => x ≠ 0 ∧ x ≠ η ∧ β x = w)
  have hinner : ∀ x : E,
      |∑ y : E, gXY tr D η h01 0 s x y * Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y))| ≤
        if x ∈ S then (Fintype.card E : ℤ) else 0 := by
    intro x
    by_cases hx : x = 0 ∨ x = η
    · have hnot : x ∉ S := fun hm => by
        obtain ⟨h0, h1, _⟩ := (Finset.mem_filter.mp hm).2; exact hx.elim h0 h1
      simp only [hnot, ↓reduceIte]
      have hz : ∀ y : E, gXY tr D η h01 0 s x y *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y)) = 0 := fun y => by
        simp [gXY, chiXY, hx]
      rw [Finset.sum_eq_zero (fun y _ => hz y), abs_zero]
    · push Not at hx
      obtain ⟨hx0, hxη⟩ := hx
      set c := tr ((s ^ 3 / (D ^ 2 * x)) +
        ((s * h01 ^ 2 + s ^ 2 * h01 + s ^ 3) / (D ^ 2 * (x + η)))) + tr (ζ₁ * x)
      have hterm : ∀ y : E,
          gXY tr D η h01 0 s x y * Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y)) =
            Char2Chowla.Part2.signZ2 c * Char2Chowla.Part2.signZ2 (tr ((β x + w) * y)) := by
        intro y
        have hcond : ¬ (x = 0 ∨ x = η) := by rintro (h | h); exacts [hx0 h, hxη h]
        unfold gXY chiXY
        simp only [add_zero, hcond, ↓reduceIte]
        rw [← Char2Chowla.Part2.signZ2_add, ← Char2Chowla.Part2.signZ2_add,
          ← Char2Chowla.Part2.signZ2_add]
        congr 1
        rw [map_add]
        have hph := degenerate_phase_split tr htr_sq D η h01 s w x y hx0 hxη
        dsimp only [β, c] at hph ⊢
        calc tr (y ^ 3 / (D ^ 2 * x)) + tr ((y + h01) ^ 3 / (D ^ 2 * (x + η))) +
              (tr ((y + s) ^ 3 / (D ^ 2 * x)) + tr ((y + s + h01) ^ 3 / (D ^ 2 * (x + η)))) +
              (tr (ζ₁ * x) + tr (w * y))
            = (tr (y ^ 3 / (D ^ 2 * x)) + tr ((y + h01) ^ 3 / (D ^ 2 * (x + η))) +
                (tr ((y + s) ^ 3 / (D ^ 2 * x)) + tr ((y + s + h01) ^ 3 / (D ^ 2 * (x + η)))) +
                tr (w * y)) + tr (ζ₁ * x) := by ring
          _ = tr ((β x + w) * y) +
                tr (s ^ 3 / (D ^ 2 * x) + (s * h01 ^ 2 + s ^ 2 * h01 + s ^ 3) / (D ^ 2 * (x + η))) +
                tr (ζ₁ * x) := by rw [hph]
          _ = _ := by ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, Char2Chowla.Part2.sum_signZ2_mul tr htr_ne (β x + w),
        abs_mul, Char2Chowla.Part2.abs_signZ2, one_mul]
      by_cases hbw : β x = w
      · have hmem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hxη, hbw⟩
        have h0 : β x + w = 0 := (add_eq_zero_iff_E _ _).mpr hbw
        simp only [hmem, h0, ↓reduceIte]
        exact (abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)).le
      · have hnot : x ∉ S := fun hm => hbw (Finset.mem_filter.mp hm).2.2.2
        have hne : β x + w ≠ 0 := fun h => hbw ((add_eq_zero_iff_E _ _).mp h)
        simp only [hnot, hne, ↓reduceIte, abs_zero, le_refl]
  calc |walshXY tr D η h01 0 s ζ₁ w|
      ≤ ∑ x : E, |∑ y : E, gXY tr D η h01 0 s x y *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : E, (if x ∈ S then (Fintype.card E : ℤ) else 0) :=
        Finset.sum_le_sum (fun x _ => hinner x)
    _ = (S.card : ℤ) * (Fintype.card E : ℤ) := by
        rw [← Finset.sum_filter]; simp
    _ ≤ 4 * (Fintype.card E : ℤ) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast card_degenerate_solutions_le_four D η s w hD hη hs)
          (Nat.cast_nonneg _)

/-- **Lemma 1 (degenerate lines `δ_u ∈ {0, η}`)**: `|walshShift| ≤ 4 · |E|`. -/
theorem walshShift_abs_le_four_card (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ : E) (hD : D ≠ 0) (hη : h00 + σ ^ 2 * h01 ≠ 0)
    (hdeg : (δ₁ + σ ^ 2 * δ₂ = 0 ∧ δ₂ ≠ 0) ∨
            (δ₁ + σ ^ 2 * δ₂ = h00 + σ ^ 2 * h01 ∧ δ₂ ≠ h01)) :
    |walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂| ≤ 4 * (Fintype.card E : ℤ) := by
  rw [abs_walshShift_eq_abs_walshXY]
  rcases hdeg with ⟨hdu, hs⟩ | ⟨hdu, hs⟩
  · rw [hdu]
    exact walshXY_abs_le_four_card_zero tr htr_sq htr_ne D _ h01 δ₂ ζ₁ _ hD hη hs
  · have hstep : walshXY tr D (h00 + σ ^ 2 * h01) h01 (δ₁ + σ ^ 2 * δ₂) δ₂ ζ₁ (ζ₁ * σ ^ 2 + ζ₂) =
        walshXY tr D (h00 + σ ^ 2 * h01) h01 0 (δ₂ + h01) ζ₁ (ζ₁ * σ ^ 2 + ζ₂) := by
      unfold walshXY
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [← gXY_shift_hbar tr D (h00 + σ ^ 2 * h01) h01 0 (δ₂ + h01) x y]
      have hx : 0 + (h00 + σ ^ 2 * h01) = δ₁ + σ ^ 2 * δ₂ := by rw [zero_add, hdu]
      have hy : δ₂ + h01 + h01 = δ₂ := by rw [add_assoc, add_self_E, add_zero]
      rw [hx, hy]
    rw [hstep]
    have hs' : δ₂ + h01 ≠ 0 := fun h => hs ((add_eq_zero_iff_E _ _).mp h)
    exact walshXY_abs_le_four_card_zero tr htr_sq htr_ne D _ h01 (δ₂ + h01) ζ₁ _ hD hη hs'

end DegenerateLines

/-! ## §4. Generic shifts `δ_u ∉ {0, η}`: the `8 · |E|` bound (`W(8)`) -/

section GenericShift

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

/-- Linearized subspace polynomial `L(X) = X⁴ + (η² + δu² + η δu) X² + η δu (η + δu) X`. -/
def linPoly (η δu x : E) : E :=
  x ^ 4 + (η ^ 2 + δu ^ 2 + η * δu) * x ^ 2 + (η * δu * (η + δu)) * x

omit [Fintype E] in
theorem linPoly_eq_prod (η δu x : E) :
    linPoly η δu x = x * (x + η) * (x + δu) * (x + δu + η) := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  unfold linPoly
  linear_combination (-x ^ 3 * η - x ^ 3 * δu - x ^ 2 * η * δu) * h2

omit [Fintype E] in
theorem linPoly_ne_zero_iff (η δu x : E) :
    linPoly η δu x ≠ 0 ↔ x ≠ 0 ∧ x ≠ η ∧ x ≠ δu ∧ x ≠ δu + η := by
  rw [linPoly_eq_prod]
  simp only [ne_eq, mul_eq_zero, not_or]
  rw [add_eq_zero_iff_E, add_eq_zero_iff_E,
    show x + δu + η = x + (δu + η) by ring, add_eq_zero_iff_E]
  tauto

omit [Fintype E] in
/-- Four-term sheared cube identity (Lemma 11 for `d = 2`) in characteristic `2`. -/
theorem four_term_sheared_cube (η δu c₀ c₁ x z : E)
    (hx0 : x ≠ 0) (hxη : x ≠ η) (hxδ : x ≠ δu) (hxδn : x ≠ δu + η) :
    let lam : E → E := fun t => c₀ * t + c₁ * t ^ 2
    let l0 := η * δu * (η + δu)
    let l1 := η ^ 2 + δu ^ 2 + η * δu
    (z + lam x) ^ 3 / x + (z + lam (x + η)) ^ 3 / (x + η) +
      (z + lam (x + δu)) ^ 3 / (x + δu) + (z + lam (x + δu + η)) ^ 3 / (x + δu + η) =
      l0 * z ^ 3 / linPoly η δu x + c₁ ^ 2 * l0 * z + l0 * (c₁ * c₀ ^ 2 + l1 * c₁ ^ 3) := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  have hx1 : x + η ≠ 0 := fun h => hxη ((add_eq_zero_iff_E _ _).mp h)
  have hx2 : x + δu ≠ 0 := fun h => hxδ ((add_eq_zero_iff_E _ _).mp h)
  have hx3 : x + δu + η ≠ 0 := fun h => hxδn ((add_eq_zero_iff_E _ _).mp (by
    rw [show x + (δu + η) = x + δu + η by ring]; exact h))
  intro lam l0 l1
  have hexp : ∀ t : E, t ≠ 0 →
      (z + lam t) ^ 3 / t =
        z ^ 3 / t + z ^ 2 * (c₀ + c₁ * t) + z * (c₀ ^ 2 * t + c₁ ^ 2 * t ^ 3) +
          (c₀ ^ 3 * t ^ 2 + c₀ ^ 2 * c₁ * t ^ 3 + c₀ * c₁ ^ 2 * t ^ 4 + c₁ ^ 3 * t ^ 5) := by
    intro t ht
    dsimp only [lam]
    field_simp [ht]
    linear_combination (z ^ 2 * (c₀ * t + c₁ * t ^ 2) + z * (c₀ * t + c₁ * t ^ 2) ^ 2 +
      c₀ ^ 2 * c₁ * t ^ 4 + c₀ * c₁ ^ 2 * t ^ 5 + z * c₀ * c₁ * t ^ 3) * h2
  rw [hexp x hx0, hexp (x + η) hx1, hexp (x + δu) hx2, hexp (x + δu + η) hx3]
  have hinv : (1 : E) / x + 1 / (x + η) + 1 / (x + δu) + 1 / (x + δu + η) =
      l0 / linPoly η δu x := by
    rw [linPoly_eq_prod]
    field_simp [hx0, hx1, hx2, hx3]
    dsimp only [l0]
    linear_combination (2 * x ^ 3 + 3 * x ^ 2 * η + 3 * x ^ 2 * δu + x * η ^ 2 +
      3 * x * η * δu + x * δu ^ 2) * h2
  have hp0 : (1 : E) + 1 + 1 + 1 = 0 := by linear_combination 2 * h2
  have hp1 : x + (x + η) + (x + δu) + (x + δu + η) = 0 := by
    linear_combination (2 * x + η + δu) * h2
  have hp2 : x ^ 2 + (x + η) ^ 2 + (x + δu) ^ 2 + (x + δu + η) ^ 2 = 0 := by
    linear_combination (2 * x ^ 2 + 2 * x * η + 2 * x * δu + η ^ 2 + δu ^ 2 + η * δu) * h2
  have hp3 : x ^ 3 + (x + η) ^ 3 + (x + δu) ^ 3 + (x + δu + η) ^ 3 = l0 := by
    dsimp only [l0]
    linear_combination (2 * x ^ 3 + 3 * x ^ 2 * η + 3 * x ^ 2 * δu + 3 * x * η ^ 2 +
      3 * x * δu ^ 2 + 3 * x * η * δu + η ^ 3 + δu ^ 3 + η ^ 2 * δu + η * δu ^ 2) * h2
  have hp4 : x ^ 4 + (x + η) ^ 4 + (x + δu) ^ 4 + (x + δu + η) ^ 4 = 0 := by
    have h4 : ∀ a b : E, (a + b) ^ 4 = a ^ 4 + b ^ 4 := fun a b => by
      rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring, CharTwo.add_sq, CharTwo.add_sq]; ring
    rw [h4, h4, h4, h4]
    linear_combination (2 * x ^ 4 + η ^ 4 + δu ^ 4) * h2
  have hp5 : x ^ 5 + (x + η) ^ 5 + (x + δu) ^ 5 + (x + δu + η) ^ 5 = l0 * l1 := by
    have h5 : ∀ a b : E, (a + b) ^ 5 = (a ^ 4 + b ^ 4) * (a + b) := fun a b => by
      have h4 : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
        rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring, CharTwo.add_sq, CharTwo.add_sq]; ring
      rw [pow_succ, h4]
    have h53 : (x + δu + η) ^ 5 = (x ^ 4 + δu ^ 4 + η ^ 4) * (x + δu + η) := by
      have h4 : (x + δu + η) ^ 4 = x ^ 4 + δu ^ 4 + η ^ 4 := by
        rw [show (x + δu + η) ^ 4 = ((x + δu + η) ^ 2) ^ 2 by ring,
          CharTwo.add_sq, CharTwo.add_sq, CharTwo.add_sq, CharTwo.add_sq]; ring
      rw [pow_succ, h4]
    rw [h5 x η, h5 x δu, h53]
    dsimp only [l0, l1]
    linear_combination (2 * x ^ 5 + x ^ 4 * η + x ^ 4 * δu + x * η ^ 4 + x * δu ^ 4 +
      η ^ 5 + δu ^ 5 - η ^ 3 * δu ^ 2 - η ^ 2 * δu ^ 3) * h2
  calc (z ^ 3 / x + z ^ 2 * (c₀ + c₁ * x) + z * (c₀ ^ 2 * x + c₁ ^ 2 * x ^ 3) +
          (c₀ ^ 3 * x ^ 2 + c₀ ^ 2 * c₁ * x ^ 3 + c₀ * c₁ ^ 2 * x ^ 4 + c₁ ^ 3 * x ^ 5)) +
        (z ^ 3 / (x + η) + z ^ 2 * (c₀ + c₁ * (x + η)) +
          z * (c₀ ^ 2 * (x + η) + c₁ ^ 2 * (x + η) ^ 3) +
          (c₀ ^ 3 * (x + η) ^ 2 + c₀ ^ 2 * c₁ * (x + η) ^ 3 +
            c₀ * c₁ ^ 2 * (x + η) ^ 4 + c₁ ^ 3 * (x + η) ^ 5)) +
        (z ^ 3 / (x + δu) + z ^ 2 * (c₀ + c₁ * (x + δu)) +
          z * (c₀ ^ 2 * (x + δu) + c₁ ^ 2 * (x + δu) ^ 3) +
          (c₀ ^ 3 * (x + δu) ^ 2 + c₀ ^ 2 * c₁ * (x + δu) ^ 3 +
            c₀ * c₁ ^ 2 * (x + δu) ^ 4 + c₁ ^ 3 * (x + δu) ^ 5)) +
        (z ^ 3 / (x + δu + η) + z ^ 2 * (c₀ + c₁ * (x + δu + η)) +
          z * (c₀ ^ 2 * (x + δu + η) + c₁ ^ 2 * (x + δu + η) ^ 3) +
          (c₀ ^ 3 * (x + δu + η) ^ 2 + c₀ ^ 2 * c₁ * (x + δu + η) ^ 3 +
            c₀ * c₁ ^ 2 * (x + δu + η) ^ 4 + c₁ ^ 3 * (x + δu + η) ^ 5))
      = z ^ 3 * (1 / x + 1 / (x + η) + 1 / (x + δu) + 1 / (x + δu + η)) +
          z ^ 2 * c₀ * (1 + 1 + 1 + 1) +
          (z ^ 2 * c₁ + z * c₀ ^ 2) * (x + (x + η) + (x + δu) + (x + δu + η)) +
          c₀ ^ 3 * (x ^ 2 + (x + η) ^ 2 + (x + δu) ^ 2 + (x + δu + η) ^ 2) +
          (z * c₁ ^ 2 + c₀ ^ 2 * c₁) * (x ^ 3 + (x + η) ^ 3 + (x + δu) ^ 3 + (x + δu + η) ^ 3) +
          c₀ * c₁ ^ 2 * (x ^ 4 + (x + η) ^ 4 + (x + δu) ^ 4 + (x + δu + η) ^ 4) +
          c₁ ^ 3 * (x ^ 5 + (x + η) ^ 5 + (x + δu) ^ 5 + (x + δu + η) ^ 5) := by ring
    _ = l0 * z ^ 3 / linPoly η δu x + c₁ ^ 2 * l0 * z + l0 * (c₁ * c₀ ^ 2 + l1 * c₁ ^ 3) := by
          rw [hinv, hp0, hp1, hp2, hp3, hp4, hp5]; ring

/-- Trace adjoint `L*(Y) = ℓ₀ Y + (ℓ₁ Y)^{1/2} + Y^{1/4}` of `L(X) = X⁴ + ℓ₁ X² + ℓ₀ X`. -/
noncomputable def linAdj (η δu Y : E) : E :=
  (η * δu * (η + δu)) * Y + rt2 ((η ^ 2 + δu ^ 2 + η * δu) * Y) + rt4 Y

theorem tr_mul_linPoly (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (η δu Y x : E) :
    tr (Y * linPoly η δu x) = tr (linAdj η δu Y * x) := by
  unfold linPoly linAdj
  rw [mul_add, mul_add, map_add, map_add]
  have h1 : tr (Y * x ^ 4) = tr (rt4 Y * x) := tr_mul_pow_four tr htr_sq Y x
  have h2 : tr (Y * ((η ^ 2 + δu ^ 2 + η * δu) * x ^ 2)) =
      tr (rt2 ((η ^ 2 + δu ^ 2 + η * δu) * Y) * x) := by
    rw [show Y * ((η ^ 2 + δu ^ 2 + η * δu) * x ^ 2) =
      ((η ^ 2 + δu ^ 2 + η * δu) * Y) * x ^ 2 by ring]
    exact tr_mul_sq tr htr_sq _ x
  have h3 : Y * (η * δu * (η + δu) * x) = η * δu * (η + δu) * Y * x := by ring
  rw [h1, h2, h3]
  have hr : tr ((η * δu * (η + δu) * Y + rt2 ((η ^ 2 + δu ^ 2 + η * δu) * Y) + rt4 Y) * x) =
      tr (η * δu * (η + δu) * Y * x) + tr (rt2 ((η ^ 2 + δu ^ 2 + η * δu) * Y) * x) +
        tr (rt4 Y * x) := by
    rw [add_mul, add_mul, map_add, map_add]
  rw [hr]
  ring

/-- The equation `L*(Y(t)) = uTilde` has at most `12` solutions `t ∈ E` when `γ ≠ 0` and `ℓ₀ ≠ 0`. -/
theorem card_linAdj_cubic_le_twelve [DecidableEq E]
    (η δu γ wTilde uTilde : E) (hη : η ≠ 0) (hδu : δu ≠ 0) (hηδ : δu ≠ η) (hγ : γ ≠ 0) :
    (Finset.univ.filter (fun t : E =>
      linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) = uTilde)).card ≤ 12 := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  set l0 := η * δu * (η + δu)
  set l1 := η ^ 2 + δu ^ 2 + η * δu
  have hl0 : l0 ≠ 0 := mul_ne_zero (mul_ne_zero hη hδu)
    (fun h => hηδ ((add_eq_zero_iff_E _ _).mp (by rw [add_comm]; exact h)))
  set S := Finset.univ.filter (fun t : E => linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) = uTilde)
  let f : E → E := fun t => rt2 γ * t ^ 12 + wTilde * t ^ 8
  set P : E[X] := Polynomial.C (l0 ^ 4) * Polynomial.X ^ 4 +
    Polynomial.C (l1 ^ 2) * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (uTilde ^ 4)
  have hPdeg : P.natDegree = 4 := by
    have hlow : (Polynomial.C (l1 ^ 2) * Polynomial.X ^ 2 + Polynomial.X +
        Polynomial.C (uTilde ^ 4)).natDegree < 4 := by
      have h1 : (Polynomial.C (l1 ^ 2) * Polynomial.X ^ 2 + Polynomial.X).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_add_le _ _)
          (max_le (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp))
      have h2' : (Polynomial.C (l1 ^ 2) * Polynomial.X ^ 2 + Polynomial.X +
          Polynomial.C (uTilde ^ 4)).natDegree ≤ max 2 0 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le_max h1 (by simp))
      omega
    have hlead : (Polynomial.C (l0 ^ 4) * Polynomial.X ^ 4).natDegree = 4 := by
      rw [Polynomial.natDegree_C_mul (pow_ne_zero 4 hl0), Polynomial.natDegree_X_pow]
    rw [show P = Polynomial.C (l0 ^ 4) * Polynomial.X ^ 4 +
        (Polynomial.C (l1 ^ 2) * Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (uTilde ^ 4)) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hP0 : P ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hPdeg; omega
  set T := Finset.univ.filter (fun Y : E => P.eval Y = 0)
  have hTcard : T.card ≤ 4 := card_filter_eval_eq_zero_le P hP0 4 (le_of_eq hPdeg)
  have hmaps : ∀ t ∈ S, f t ∈ T := by
    intro t ht
    have hL : linAdj η δu (f t) = uTilde := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hpow4 : (linAdj η δu (f t)) ^ 4 = uTilde ^ 4 := congrArg (· ^ 4) hL
    have hexp : (linAdj η δu (f t)) ^ 4 = l0 ^ 4 * (f t) ^ 4 + l1 ^ 2 * (f t) ^ 2 + f t := by
      unfold linAdj
      have h4 : ∀ a b : E, (a + b) ^ 4 = a ^ 4 + b ^ 4 := fun a b => by
        rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring, CharTwo.add_sq, CharTwo.add_sq]; ring
      rw [h4, h4, mul_pow, show (rt2 (l1 * f t)) ^ 4 = ((rt2 (l1 * f t)) ^ 2) ^ 2 by ring,
        rt2_sq, mul_pow, rt4_pow_four]
      ring
    rw [← hexp, hpow4, add_self_E]
  have hfib : ∀ Y ∈ T, (S.filter (fun t => f t = Y)).card ≤ 3 := by
    intro Y _
    set s := rt4 Y
    set Q : E[X] := Polynomial.C (rt8 γ) * Polynomial.X ^ 3 +
      Polynomial.C (rt4 wTilde) * Polynomial.X ^ 2 + Polynomial.C s
    have hQdeg : Q.natDegree = 3 := by
      have hlow : (Polynomial.C (rt4 wTilde) * Polynomial.X ^ 2 + Polynomial.C s).natDegree < 3 := by
        calc (Polynomial.C (rt4 wTilde) * Polynomial.X ^ 2 + Polynomial.C s).natDegree
            ≤ max (Polynomial.C (rt4 wTilde) * Polynomial.X ^ 2).natDegree (Polynomial.C s).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ max 2 0 := max_le_max
              (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp)
          _ < 3 := by decide
      have hlead : (Polynomial.C (rt8 γ) * Polynomial.X ^ 3).natDegree = 3 := by
        rw [Polynomial.natDegree_C_mul (rt8_ne_zero hγ), Polynomial.natDegree_X_pow]
      rw [show Q = Polynomial.C (rt8 γ) * Polynomial.X ^ 3 +
          (Polynomial.C (rt4 wTilde) * Polynomial.X ^ 2 + Polynomial.C s) by ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
    have hQ0 : Q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hQdeg; omega
    have hsub : S.filter (fun t => f t = Y) ⊆ Finset.univ.filter (fun t : E => Q.eval t = 0) := by
      intro t ht
      have hft : f t = Y := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hpow4 : (rt8 γ * t ^ 3 + rt4 wTilde * t ^ 2 + s) ^ 4 = 0 := by
        have h4 : ∀ a b : E, (a + b) ^ 4 = a ^ 4 + b ^ 4 := fun a b => by
          rw [show (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 by ring, CharTwo.add_sq, CharTwo.add_sq]; ring
        have hrt84 : (rt8 γ) ^ 4 = rt2 γ := by
          unfold rt8 rt4
          rw [show (rt2 (rt2 (rt2 γ))) ^ 4 = ((rt2 (rt2 (rt2 γ))) ^ 2) ^ 2 by ring, rt2_sq, rt2_sq]
        rw [h4, h4, mul_pow, mul_pow, hrt84, rt4_pow_four, rt4_pow_four,
          ← pow_mul, ← pow_mul]
        change f t + Y = 0
        rw [hft, add_self_E]
      exact eq_zero_of_pow_eq_zero hpow4
    exact le_trans (Finset.card_le_card hsub) (card_filter_eval_eq_zero_le Q hQ0 3 (le_of_eq hQdeg))
  calc S.card ≤ T.card * 3 := card_le_mul_of_fiber_bound S T f 3 hmaps hfib
    _ ≤ 4 * 3 := Nat.mul_le_mul_right 3 hTcard
    _ = 12 := by norm_num

omit [CharP E 2] [Fintype E] in
private lemma four_subspace_char_sum (tr : E →+ ZMod 2) (η δu uTilde : E) :
    Char2Chowla.Part2.signZ2 (tr (uTilde * 0)) +
      Char2Chowla.Part2.signZ2 (tr (uTilde * η)) +
      Char2Chowla.Part2.signZ2 (tr (uTilde * δu)) +
      Char2Chowla.Part2.signZ2 (tr (uTilde * (δu + η))) =
    if tr (uTilde * η) = 0 ∧ tr (uTilde * δu) = 0 then 4 else 0 := by
  have hprod :
      Char2Chowla.Part2.signZ2 (tr (uTilde * 0)) +
        Char2Chowla.Part2.signZ2 (tr (uTilde * η)) +
        Char2Chowla.Part2.signZ2 (tr (uTilde * δu)) +
        Char2Chowla.Part2.signZ2 (tr (uTilde * (δu + η))) =
      (1 + Char2Chowla.Part2.signZ2 (tr (uTilde * η))) *
        (1 + Char2Chowla.Part2.signZ2 (tr (uTilde * δu))) := by
    rw [mul_zero, map_zero, Char2Chowla.Part2.signZ2_zero, mul_add, map_add,
      Char2Chowla.Part2.signZ2_add]
    ring
  rw [hprod]
  rcases Char2Chowla.Part17b.zmod2_dichotomy (tr (uTilde * η)) with h1 | h1 <;>
    rcases Char2Chowla.Part17b.zmod2_dichotomy (tr (uTilde * δu)) with h2 | h2 <;>
    simp [h1, h2, Char2Chowla.Part2.signZ2_zero, Char2Chowla.Part2.signZ2_one]

/-- Inner `y`-sum for the generic shift `δ_u ∉ {0, η}`: vanishes on `V_δ` and transforms via
`y = t⁸ L(x) + λ(x)` on `E \ V_δ`. -/
private lemma generic_inner_y_sum [DecidableEq E] (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (D η h01 δu δ₂ ζ₁ w x : E) (hη : η ≠ 0) (hδu : δu ≠ 0) (hηδ : δu ≠ η) :
    let l0 := η * δu * (η + δu)
    let l1 := η ^ 2 + δu ^ 2 + η * δu
    let c₀ := (h01 * δu ^ 2 + δ₂ * η ^ 2) / l0
    let c₁ := (h01 * δu + δ₂ * η) / l0
    let γ := l0 / D ^ 2
    let wTilde := w + c₁ ^ 2 * l0 / D ^ 2
    let uTilde := ζ₁ + w * c₀ + rt2 (w * c₁)
    let k0 := l0 * (c₁ * c₀ ^ 2 + l1 * c₁ ^ 3) / D ^ 2
    (∑ y : E, gXY tr D η h01 δu δ₂ x y * Char2Chowla.Part2.signZ2 (tr (ζ₁ * x + w * y))) =
      if x ∈ ({0, η, δu, δu + η} : Finset E) then 0 else
        Char2Chowla.Part2.signZ2 (tr k0) *
          ∑ t : E, Char2Chowla.Part2.signZ2 (tr ((linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde) * x)) := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  intro l0 l1 c₀ c₁ γ wTilde uTilde k0
  have hηδ' : η + δu ≠ 0 := fun h => hηδ ((add_eq_zero_iff_E _ _).mp (by rw [add_comm]; exact h))
  set lam : E → E := fun t => c₀ * t + c₁ * t ^ 2
  have hlam_add : ∀ a b : E, lam (a + b) = lam a + lam b := fun a b => by
    dsimp only [lam]; rw [CharTwo.add_sq]; ring
  have hlam_η : lam η = h01 := by
    dsimp only [lam, c₀, c₁, l0]; field_simp [hη, hδu, hηδ']
    linear_combination (δ₂ * η ^ 2) * h2
  have hlam_δ : lam δu = δ₂ := by
    dsimp only [lam, c₀, c₁, l0]; field_simp [hη, hδu, hηδ']
    linear_combination (h01 * δu ^ 2) * h2
  set V : Finset E := {0, η, δu, δu + η}
  have hV_mem : ∀ u : E, u ∈ V ↔ (u = 0 ∨ u = η ∨ u = δu ∨ u = δu + η) := fun u => by simp [V]
  by_cases hxV : x ∈ V
  · simp only [hxV, ↓reduceIte]
    refine Finset.sum_eq_zero (fun y _ => ?_)
    have hgx : gXY tr D η h01 δu δ₂ x y = 0 := by
      unfold gXY chiXY
      rcases (hV_mem x).mp hxV with hx | hx | hx | hx
      · rw [hx]; simp
      · rw [hx]; simp
      · rw [hx, add_self_E]; simp
      · rw [hx]
        have hsub : δu + η + δu = η := by linear_combination δu * h2
        simp [hsub]
    rw [hgx, zero_mul]
  · simp only [hxV, ↓reduceIte]
    have hx' := (hV_mem x).not.mp hxV
    push Not at hx'
    obtain ⟨hx0, hxη, hxδ, hxδn⟩ := hx'
    have hLx0 : linPoly η δu x ≠ 0 := (linPoly_ne_zero_iff η δu x).mpr ⟨hx0, hxη, hxδ, hxδn⟩
    have hcond1 : ¬ (x = 0 ∨ x = η) := by rintro (h | h); exacts [hx0 h, hxη h]
    have hcond2 : ¬ (x + δu = 0 ∨ x + δu = η) := by
      rintro (h | h)
      · exact hxδ ((add_eq_zero_iff_E _ _).mp h)
      · exact hxδn ((add_eq_zero_iff_E _ _).mp (by rw [show x + (δu + η) = x + δu + η by ring, h, add_self_E]))
    let e1 : E ≃ E := Equiv.addRight (lam x)
    let e2 : E ≃ E :=
      (((Char2Chowla.Part2.frobEquiv E).trans (Char2Chowla.Part2.frobEquiv E)).trans
        (Char2Chowla.Part2.frobEquiv E)).trans (Equiv.mulRight₀ (linPoly η δu x) hLx0)
    have he2_apply : ∀ t : E, e2 t = t ^ 8 * linPoly η δu x := fun t => by
      simp only [e2, Equiv.trans_apply, Char2Chowla.Part2.frobEquiv_apply, Equiv.mulRight₀_apply]
      ring
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (e2.trans e1).symm _ _ (fun y => ?_)
    set t := (e2.trans e1).symm y
    set z := t ^ 8 * linPoly η δu x
    have hy0 : y = z + lam x := by
      have h1 : (e2.trans e1) t = y := (e2.trans e1).apply_symm_apply y
      simpa [e1, he2_apply, z] using h1.symm
    unfold gXY chiXY
    simp only [hcond1, hcond2, ↓reduceIte]
    rw [← Char2Chowla.Part2.signZ2_add, ← Char2Chowla.Part2.signZ2_add,
      ← Char2Chowla.Part2.signZ2_add]
    congr 1
    have hy1 : y + h01 = z + lam (x + η) := by rw [hy0, hlam_add, hlam_η]; ring
    have hy2 : y + δ₂ = z + lam (x + δu) := by rw [hy0, hlam_add, hlam_δ]; ring
    have hy3 : y + δ₂ + h01 = z + lam (x + δu + η) := by
      rw [hy0, hlam_add, hlam_add, hlam_δ, hlam_η]; ring
    rw [hy3, hy2, hy1, hy0]
    have hcube := four_term_sheared_cube η δu c₀ c₁ x z hx0 hxη hxδ hxδn
    have hdiv :
        (z + lam x) ^ 3 / (D ^ 2 * x) + (z + lam (x + η)) ^ 3 / (D ^ 2 * (x + η)) +
          (z + lam (x + δu)) ^ 3 / (D ^ 2 * (x + δu)) +
          (z + lam (x + δu + η)) ^ 3 / (D ^ 2 * (x + δu + η)) =
        γ * z ^ 3 / linPoly η δu x + c₁ ^ 2 * l0 / D ^ 2 * z + k0 := by
      have hfact : ∀ a b : E, a / (D ^ 2 * b) = (a / b) / D ^ 2 := fun a b => by ring
      rw [hfact, hfact, hfact, hfact, ← add_div, ← add_div, ← add_div, hcube]
      dsimp only [γ, k0, l0, l1]; ring
    have htr_wlam : tr (w * lam x) = tr ((w * c₀ + rt2 (w * c₁)) * x) := by
      dsimp only [lam]
      rw [mul_add, map_add, show w * (c₁ * x ^ 2) = (w * c₁) * x ^ 2 by ring,
        tr_mul_sq tr htr_sq, add_mul, map_add, mul_assoc]
    have htr_z3 : tr (γ * z ^ 3 / linPoly η δu x) = tr (rt2 γ * t ^ 12 * linPoly η δu x) := by
      have hsq : γ * z ^ 3 / linPoly η δu x = (rt2 γ * t ^ 12 * linPoly η δu x) ^ 2 := by
        dsimp only [z]; field_simp [hLx0]; rw [rt2_sq]; ring
      rw [hsq, htr_sq]
    have htr_wz : tr (wTilde * z) = tr (wTilde * t ^ 8 * linPoly η δu x) := by
      dsimp only [z]; rw [mul_assoc]
    have htr_Y : tr ((rt2 γ * t ^ 12 + wTilde * t ^ 8) * linPoly η δu x) =
        tr (linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) * x) :=
      tr_mul_linPoly tr htr_sq η δu _ x
    have hsum4 :
        (z + lam x) ^ 3 / (D ^ 2 * x) + (z + lam (x + η)) ^ 3 / (D ^ 2 * (x + η)) +
          ((z + lam (x + δu)) ^ 3 / (D ^ 2 * (x + δu)) +
           (z + lam (x + δu + η)) ^ 3 / (D ^ 2 * (x + δu + η))) =
        γ * z ^ 3 / linPoly η δu x + c₁ ^ 2 * l0 / D ^ 2 * z + k0 := by
      rw [← add_assoc]; exact hdiv
    rw [← map_add, ← map_add, ← map_add, hsum4,
      map_add, map_add, show ζ₁ * x + w * (z + lam x) = ζ₁ * x + w * z + w * lam x by ring,
      map_add, map_add, htr_wlam]
    have hlin_comb : tr (c₁ ^ 2 * l0 / D ^ 2 * z) + tr (w * z) = tr (wTilde * z) := by
      rw [← map_add]; congr 1; dsimp only [wTilde]; ring
    have hu_comb : tr (ζ₁ * x) + tr ((w * c₀ + rt2 (w * c₁)) * x) = tr (uTilde * x) := by
      rw [← map_add]; congr 1; dsimp only [uTilde]; ring
    have hYL : tr (rt2 γ * t ^ 12 * linPoly η δu x) + tr (wTilde * t ^ 8 * linPoly η δu x) =
        tr (linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) * x) := by
      rw [← map_add, ← add_mul, htr_Y]
    conv_rhs => rw [add_mul, map_add]
    calc tr (γ * z ^ 3 / linPoly η δu x) + tr (c₁ ^ 2 * l0 / D ^ 2 * z) + tr k0 +
          (tr (ζ₁ * x) + tr (w * z) + tr ((w * c₀ + rt2 (w * c₁)) * x))
        = tr k0 + (tr (γ * z ^ 3 / linPoly η δu x) + (tr (c₁ ^ 2 * l0 / D ^ 2 * z) + tr (w * z))) +
            (tr (ζ₁ * x) + tr ((w * c₀ + rt2 (w * c₁)) * x)) := by ring
      _ = tr k0 + (tr (rt2 γ * t ^ 12 * linPoly η δu x) + tr (wTilde * t ^ 8 * linPoly η δu x)) +
            tr (uTilde * x) := by rw [hlin_comb, htr_z3, htr_wz, hu_comb]
      _ = tr k0 + (tr (linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) * x) + tr (uTilde * x)) := by
            rw [hYL]; ring

/-- Exact sum evaluation for the generic shift `δ_u ∉ {0, η}`:
`|walshXY| = |E| · |#{t : L*(Y(t)) = uTilde} - 4| · 1[uTilde ∈ V_δ^⊥]`. -/
private lemma abs_walshXY_generic_formula [DecidableEq E] (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (D η h01 δu δ₂ ζ₁ w : E) (hη : η ≠ 0) (hδu : δu ≠ 0) (hηδ : δu ≠ η) :
    let l0 := η * δu * (η + δu)
    let c₀ := (h01 * δu ^ 2 + δ₂ * η ^ 2) / l0
    let c₁ := (h01 * δu + δ₂ * η) / l0
    let γ := l0 / D ^ 2
    let wTilde := w + c₁ ^ 2 * l0 / D ^ 2
    let uTilde := ζ₁ + w * c₀ + rt2 (w * c₁)
    |walshXY tr D η h01 δu δ₂ ζ₁ w| =
      if tr (uTilde * η) = 0 ∧ tr (uTilde * δu) = 0 then
        (Fintype.card E : ℤ) *
          |((Finset.univ.filter (fun t : E => linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) = uTilde)).card : ℤ) - 4|
      else 0 := by
  have h2 : (2 : E) = 0 := two_eq_zero_E
  intro l0 c₀ c₁ γ wTilde uTilde
  set l1 := η ^ 2 + δu ^ 2 + η * δu
  set k0 := l0 * (c₁ * c₀ ^ 2 + l1 * c₁ ^ 3) / D ^ 2
  set V : Finset E := {0, η, δu, δu + η}
  have hV_mem : ∀ x : E, x ∈ V ↔ (x = 0 ∨ x = η ∨ x = δu ∨ x = δu + η) := fun x => by simp [V]
  have hswap : walshXY tr D η h01 δu δ₂ ζ₁ w =
      Char2Chowla.Part2.signZ2 (tr k0) *
        ∑ t : E,
          ((∑ x : E, Char2Chowla.Part2.signZ2 (tr ((linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde) * x))) -
           (∑ x ∈ V, Char2Chowla.Part2.signZ2 (tr ((linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde) * x)))) := by
    unfold walshXY
    simp_rw [generic_inner_y_sum tr htr_sq D η h01 δu δ₂ ζ₁ w _ hη hδu hηδ]
    have hite : (∑ x : E, if x ∈ V then (0 : ℤ) else
        Char2Chowla.Part2.signZ2 (tr k0) *
          ∑ t : E, Char2Chowla.Part2.signZ2 (tr ((linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde) * x))) =
        ∑ x ∈ Finset.univ.filter (fun x : E => x ∉ V),
          Char2Chowla.Part2.signZ2 (tr k0) *
            ∑ t : E, Char2Chowla.Part2.signZ2 (tr ((linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde) * x)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : x ∈ V <;> simp [hx]
    change (∑ x : E, if x ∈ V then (0 : ℤ) else
        Char2Chowla.Part2.signZ2 (tr k0) *
          ∑ t : E, Char2Chowla.Part2.signZ2 (tr ((linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde) * x))) = _
    rw [hite, ← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hcomp : ∀ f : E → ℤ, (∑ x ∈ Finset.univ.filter (fun x => x ∉ V), f x) =
        (∑ x : E, f x) - ∑ x ∈ V, f x := fun f => by
      have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E) (fun x => x ∈ V) f
      have hfV : Finset.univ.filter (fun x => x ∈ V) = V := by ext x; simp
      rw [hfV] at h; linarith
    exact hcomp _
  have hsumV : ∀ t : E,
      (∑ x ∈ V, Char2Chowla.Part2.signZ2 (tr ((linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde) * x))) =
        if tr (uTilde * η) = 0 ∧ tr (uTilde * δu) = 0 then 4 else 0 := by
    intro t
    have htr_eq : ∀ v ∈ V,
        tr ((linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde) * v) = tr (uTilde * v) := by
      intro v hv
      rw [add_mul, map_add, ← tr_mul_linPoly tr htr_sq η δu _ v]
      have hLv : linPoly η δu v = 0 := by
        rw [linPoly_eq_prod]
        rcases (hV_mem v).mp hv with rfl | rfl | rfl | rfl
        · simp
        · simp [add_self_E]
        · simp [add_self_E]
        · have : δu + η + δu + η = 0 := by linear_combination (δu + η) * h2
          simp [this]
      rw [hLv, mul_zero, map_zero, zero_add]
    rw [Finset.sum_congr rfl (fun v hv => congrArg Char2Chowla.Part2.signZ2 (htr_eq v hv))]
    have h01' : (0 : E) ∉ ({η, δu, δu + η} : Finset E) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hη.symm, hδu.symm, fun h => hηδ ((add_eq_zero_iff_E _ _).mp h.symm)⟩
    have hη2' : η ∉ ({δu, δu + η} : Finset E) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hηδ.symm, fun h => hδu (by linear_combination -h)⟩
    have hδ3' : δu ∉ ({δu + η} : Finset E) := by
      simp only [Finset.mem_singleton]
      exact fun h => hη (by linear_combination -h)
    change ∑ v ∈ insert (0 : E) (insert η (insert δu ({δu + η} : Finset E))),
      Char2Chowla.Part2.signZ2 (tr (uTilde * v)) = _
    rw [Finset.sum_insert h01', Finset.sum_insert hη2', Finset.sum_insert hδ3',
      Finset.sum_singleton, ← add_assoc, ← add_assoc]
    exact four_subspace_char_sum tr η δu uTilde
  rw [hswap, abs_mul, Char2Chowla.Part2.abs_signZ2, one_mul]
  simp_rw [Char2Chowla.Part2.sum_signZ2_mul tr htr_ne, hsumV]
  by_cases horth : tr (uTilde * η) = 0 ∧ tr (uTilde * δu) = 0
  · simp only [horth, and_self, ↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    have hcnt' : (∑ x : E, @ite ℤ (linAdj η δu (rt2 γ * x ^ 12 + wTilde * x ^ 8) + uTilde = 0)
        (Classical.propDecidable _) (Fintype.card E : ℤ) 0) =
        ((Finset.univ.filter (fun t : E => linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) = uTilde)).card : ℤ) *
          (Fintype.card E : ℤ) := by
      have heq : ∀ x : E,
          (@ite ℤ (linAdj η δu (rt2 γ * x ^ 12 + wTilde * x ^ 8) + uTilde = 0)
            (Classical.propDecidable _) (Fintype.card E : ℤ) 0) =
          (if linAdj η δu (rt2 γ * x ^ 12 + wTilde * x ^ 8) = uTilde then (Fintype.card E : ℤ) else 0) := by
        intro x
        by_cases h : linAdj η δu (rt2 γ * x ^ 12 + wTilde * x ^ 8) = uTilde
        · have h0 : linAdj η δu (rt2 γ * x ^ 12 + wTilde * x ^ 8) + uTilde = 0 := (add_eq_zero_iff_E _ _).mpr h
          rw [ite_eq_left_of_eq_true _ _ (eq_true h0), ite_eq_left_of_eq_true _ _ (eq_true h)]
        · have h0 : linAdj η δu (rt2 γ * x ^ 12 + wTilde * x ^ 8) + uTilde ≠ 0 :=
            fun hz => h ((add_eq_zero_iff_E _ _).mp hz)
          rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h)]
      rw [Finset.sum_congr rfl (fun x _ => heq x), ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hcnt',
      show ((Finset.univ.filter _).card : ℤ) * (Fintype.card E : ℤ) -
        (Fintype.card E : ℤ) * 4 = (Fintype.card E : ℤ) * (((Finset.univ.filter _).card : ℤ) - 4) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  · simp only [horth, ↓reduceIte, sub_zero]
    have hzero : ∀ t : E, linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) + uTilde ≠ 0 := by
      intro t h0
      have hL : linAdj η δu (rt2 γ * t ^ 12 + wTilde * t ^ 8) = uTilde := (add_eq_zero_iff_E _ _).mp h0
      apply horth
      constructor
      · rw [← hL, ← tr_mul_linPoly tr htr_sq η δu _ η, linPoly_eq_prod]; simp [add_self_E]
      · rw [← hL, ← tr_mul_linPoly tr htr_sq η δu _ δu, linPoly_eq_prod]; simp [add_self_E]
    simp [hzero]

/-- **Lemma 1 (generic case `δ_u ∉ {0, η}`)**: `|walshShift| ≤ 8 · |E|`. -/
theorem walshShift_abs_le_eight_card_generic (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ : E) (hD : D ≠ 0) (hη : h00 + σ ^ 2 * h01 ≠ 0)
    (hδu0 : δ₁ + σ ^ 2 * δ₂ ≠ 0) (hδuη : δ₁ + σ ^ 2 * δ₂ ≠ h00 + σ ^ 2 * h01) :
    |walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂| ≤ 8 * (Fintype.card E : ℤ) := by
  classical
  rw [abs_walshShift_eq_abs_walshXY,
    abs_walshXY_generic_formula tr htr_sq htr_ne D _ h01 _ δ₂ ζ₁ _ hη hδu0 hδuη]
  split_ifs
  · set η := h00 + σ ^ 2 * h01
    set δu := δ₁ + σ ^ 2 * δ₂
    set l0 := η * δu * (η + δu)
    set w := ζ₁ * σ ^ 2 + ζ₂
    set c₀ := (h01 * δu ^ 2 + δ₂ * η ^ 2) / l0
    set c₁ := (h01 * δu + δ₂ * η) / l0
    set wTilde := w + c₁ ^ 2 * l0 / D ^ 2
    set uTilde := ζ₁ + w * c₀ + rt2 (w * c₁)
    have hl0 : l0 ≠ 0 := mul_ne_zero (mul_ne_zero hη hδu0)
      (fun h => hδuη ((add_eq_zero_iff_E _ _).mp (by rw [add_comm]; exact h)))
    have hγ : l0 / D ^ 2 ≠ 0 := div_ne_zero hl0 (pow_ne_zero 2 hD)
    have h12 := card_linAdj_cubic_le_twelve η δu (l0 / D ^ 2) wTilde uTilde hη hδu0 hδuη hγ
    have habs : |((Finset.univ.filter (fun t : E =>
        linAdj η δu (rt2 (l0 / D ^ 2) * t ^ 12 + wTilde * t ^ 8) = uTilde)).card : ℤ) - 4| ≤ 8 := by
      rw [abs_le]; omega
    calc (Fintype.card E : ℤ) * |((Finset.univ.filter (fun t : E =>
            linAdj η δu (rt2 (l0 / D ^ 2) * t ^ 12 + wTilde * t ^ 8) = uTilde)).card : ℤ) - 4|
        ≤ (Fintype.card E : ℤ) * 8 := mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
      _ = 8 * (Fintype.card E : ℤ) := by ring
  · positivity

/-- **Lemma 1 (`W(8)`)**: For every `δ ∈ E² \ {0, h̄}`, `|walshShift| ≤ 8 · |E|`. -/
theorem walshShift_abs_le_eight_card (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ : E) (hD : D ≠ 0) (hη : h00 + σ ^ 2 * h01 ≠ 0)
    (hne0 : ¬ (δ₁ = 0 ∧ δ₂ = 0)) (hneh : ¬ (δ₁ = h00 ∧ δ₂ = h01)) :
    |walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂| ≤ 8 * (Fintype.card E : ℤ) := by
  by_cases h0 : δ₁ + σ ^ 2 * δ₂ = 0
  · have hδ₂ : δ₂ ≠ 0 := fun h => hne0 ⟨by rw [h, mul_zero, add_zero] at h0; exact h0, h⟩
    calc |walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂|
        ≤ 4 * (Fintype.card E : ℤ) :=
          walshShift_abs_le_four_card tr htr_sq htr_ne σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ hD hη (Or.inl ⟨h0, hδ₂⟩)
      _ ≤ 8 * (Fintype.card E : ℤ) := by linarith [Nat.cast_nonneg (α := ℤ) (Fintype.card E)]
  · by_cases h1 : δ₁ + σ ^ 2 * δ₂ = h00 + σ ^ 2 * h01
    · have hδ₂ : δ₂ ≠ h01 := fun h => hneh ⟨by
        rw [h] at h1; exact add_right_cancel h1, h⟩
      calc |walshShift tr σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂|
          ≤ 4 * (Fintype.card E : ℤ) :=
            walshShift_abs_le_four_card tr htr_sq htr_ne σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ hD hη (Or.inr ⟨h1, hδ₂⟩)
        _ ≤ 8 * (Fintype.card E : ℤ) := by linarith [Nat.cast_nonneg (α := ℤ) (Fintype.card E)]
    · exact walshShift_abs_le_eight_card_generic tr htr_sq htr_ne σ D h00 h01 δ₁ δ₂ ζ₁ ζ₂ hD hη h0 h1

end GenericShift

/-! ## §5. Polynomial-ring lift to `Part17e.localWalsh` at a good simple prime -/

section PolynomialLift

/-- Shifted local character on `(ZMod 2)[X]` at a prime `P`:
`g_{P, δ}(A, B) = χ_P(A, B) · χ_P(A + δ₁, B + δ₂)`. -/
noncomputable def chiPShift (F₁ h₀ δ₁ δ₂ : (ZMod 2)[X]) (P A B : (ZMod 2)[X]) : ℤ :=
  Char2Chowla.Part17c.chiP F₁ h₀ P A B *
    Char2Chowla.Part17c.chiP F₁ h₀ P (A + δ₁) (B + δ₂)

/-- `chiPShift` depends only on `(A mod P, B mod P)`. -/
theorem chiPShift_modByMonic (F₁ h₀ δ₁ δ₂ P A B : (ZMod 2)[X]) :
    chiPShift F₁ h₀ δ₁ δ₂ P A B =
      chiPShift F₁ h₀ δ₁ δ₂ P (A %ₘ P) (B %ₘ P) := by
  unfold chiPShift
  have h1 := Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P A B
  have h2 : Char2Chowla.Part17c.chiP F₁ h₀ P (A + δ₁) (B + δ₂) =
      Char2Chowla.Part17c.chiP F₁ h₀ P (A %ₘ P + δ₁) (B %ₘ P + δ₂) := by
    unfold Char2Chowla.Part17c.chiP
    split_ifs with hIrr
    · simp only [Char2Chowla.Part17c.chiPaux, Char2Chowla.Part17c.localPhiSimple,
        map_add, Char2Chowla.Part17c.mk_modByMonic]
    · rfl
  rw [h1, h2]

/-- `|chiPShift| ≤ 1`. -/
theorem abs_chiPShift_le_one (F₁ h₀ δ₁ δ₂ P A B : (ZMod 2)[X]) :
    |chiPShift F₁ h₀ δ₁ δ₂ P A B| ≤ 1 := by
  unfold chiPShift
  rw [abs_mul]
  calc |Char2Chowla.Part17c.chiP F₁ h₀ P A B| * |Char2Chowla.Part17c.chiP F₁ h₀ P (A + δ₁) (B + δ₂)|
      ≤ 1 * 1 := mul_le_mul (Char2Chowla.Part17c.abs_chiP_le_one F₁ h₀ P A B)
          (Char2Chowla.Part17c.abs_chiP_le_one F₁ h₀ P (A + δ₁) (B + δ₂)) (abs_nonneg _) (by decide)
    _ = 1 := one_mul 1

/-- **Polynomial-ring lift of Lemma 1 (`W(8)`)**: at any good simple prime `P ∥ F₁` (`P ∤ h₀`) and
any shift `(δ₁, δ₂)` not congruent modulo `P` to `(0, 0)` or `(split0 h₀, split1 h₀)`,
`|localWalsh P (chiPShift F₁ h₀ δ₁ δ₂) u t| ≤ 8 · 2 ^ deg P`. -/
theorem abs_localWalsh_chiPShift_le_eight {F₁ h₀ δ₁ δ₂ P : (ZMod 2)[X]}
    (hP : P.Monic) (hIrr : Irreducible P)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    (hne0 : ¬ (P ∣ δ₁ ∧ P ∣ δ₂))
    (hneh : ¬ (P ∣ (δ₁ + Char2Chowla.Part5.split0 h₀) ∧ P ∣ (δ₂ + Char2Chowla.Part5.split1 h₀)))
    (u t : (ZMod 2)[X]) :
    |Char2Chowla.Part17e.localWalsh P (chiPShift F₁ h₀ δ₁ δ₂) u t| ≤
      8 * (2 : ℤ) ^ P.natDegree := by
  have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  obtain ⟨ι, hι⟩ := Char2Chowla.Part17g.exists_inv_derivative hP h1 hIrr
  rw [Char2Chowla.Part17g.localWalsh_eq_walshAdjoin hP h1 (chiPShift F₁ h₀ δ₁ δ₂) hι u t]
  set p₁ : AdjoinRoot P := AdjoinRoot.mk P (ι * u)
  set p₂ : AdjoinRoot P := AdjoinRoot.mk P (ι * t)
  have hbridge : Char2Chowla.Part17g.walshAdjoin P hP (chiPShift F₁ h₀ δ₁ δ₂) p₁ p₂ =
      walshShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
        (Char2Chowla.Part17b.dLocal P F₁)
        (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀))
        (AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀))
        (AdjoinRoot.mk P δ₁) (AdjoinRoot.mk P δ₂) p₁ p₂ := by
    unfold Char2Chowla.Part17g.walshAdjoin walshShift
    rw [Finset.sum_comm]
    have hpt : ∀ (a b : Polynomial.degreeLT (ZMod 2) P.natDegree),
        chiPShift F₁ h₀ δ₁ δ₂ P a.1 b.1 *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) =
        gShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
          (Char2Chowla.Part17b.dLocal P F₁)
          (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀))
          (AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀))
          (AdjoinRoot.mk P δ₁) (AdjoinRoot.mk P δ₂) (AdjoinRoot.mk P a.1) (AdjoinRoot.mk P b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) := by
      intro a b
      congr 1
      unfold chiPShift gShift
      have hchi : ∀ A B : (ZMod 2)[X],
          Char2Chowla.Part17c.chiP F₁ h₀ P A B =
            chiGen (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
              (Char2Chowla.Part17b.dLocal P F₁)
              (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀))
              (AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀))
              (AdjoinRoot.mk P A) (AdjoinRoot.mk P B) := fun A B => by
        unfold Char2Chowla.Part17c.chiP
        simp only [hIrr, ↓reduceDIte]
        rw [Char2Chowla.Part17c.chiPaux_eq_chiPfield]
        unfold Char2Chowla.Part17c.chiPfield chiGen Char2Chowla.Part17b.etaLocal
        dsimp only
      rw [hchi a.1 b.1, hchi (a.1 + δ₁) (b.1 + δ₂), map_add, map_add]
    simp_rw [hpt]
    have hinner : ∀ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
          gShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
            (Char2Chowla.Part17b.dLocal P F₁)
            (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀))
            (AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀))
            (AdjoinRoot.mk P δ₁) (AdjoinRoot.mk P δ₂) (AdjoinRoot.mk P a.1) (AdjoinRoot.mk P b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1))) =
        ∑ b : AdjoinRoot P,
          gShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
            (Char2Chowla.Part17b.dLocal P F₁)
            (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀))
            (AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀))
            (AdjoinRoot.mk P δ₁) (AdjoinRoot.mk P δ₂) (AdjoinRoot.mk P a.1) b *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)) := fun a =>
      Char2Chowla.Part17c.sum_degreeLT_adjoinRoot P hP h1 (fun b =>
        gShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
          (Char2Chowla.Part17b.dLocal P F₁)
          (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀))
          (AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀))
          (AdjoinRoot.mk P δ₁) (AdjoinRoot.mk P δ₂) (AdjoinRoot.mk P a.1) b *
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
          (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)))
    simp_rw [hinner]
    exact Char2Chowla.Part17c.sum_degreeLT_adjoinRoot P hP h1 (fun a =>
      ∑ b : AdjoinRoot P,
        gShift (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
          (Char2Chowla.Part17b.dLocal P F₁)
          (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀))
          (AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀))
          (AdjoinRoot.mk P δ₁) (AdjoinRoot.mk P δ₂) a b *
        Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (p₁ * a + p₂ * b)))
  rw [hbridge]
  have hD : Char2Chowla.Part17b.dLocal P F₁ ≠ 0 :=
    Char2Chowla.Part17b.dLocal_ne_zero P F₁ hP1 hP2
  have hη : AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀) +
      (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
        AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀) ≠ 0 :=
    Char2Chowla.Part17b.etaLocal_ne_zero P h₀ hh0
  have hne0' : ¬ (AdjoinRoot.mk P δ₁ = 0 ∧ AdjoinRoot.mk P δ₂ = 0) := by
    rintro ⟨h1', h2'⟩
    exact hne0 ⟨AdjoinRoot.mk_eq_zero.mp h1', AdjoinRoot.mk_eq_zero.mp h2'⟩
  have hneh' : ¬ (AdjoinRoot.mk P δ₁ = AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀) ∧
      AdjoinRoot.mk P δ₂ = AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀)) := by
    rintro ⟨h1', h2'⟩
    have hd1 : P ∣ δ₁ + Char2Chowla.Part5.split0 h₀ := by
      rw [← AdjoinRoot.mk_eq_zero, map_add, h1', add_self_E]
    have hd2 : P ∣ δ₂ + Char2Chowla.Part5.split1 h₀ := by
      rw [← AdjoinRoot.mk_eq_zero, map_add, h2', add_self_E]
    exact hneh ⟨hd1, hd2⟩
  have hbound := walshShift_abs_le_eight_card (Char2Chowla.Part17b.trE P hP)
    (Char2Chowla.Part17b.trE_sq hP h1) (Char2Chowla.Part17b.trE_ne_zero hP h1 hIrr)
    (Char2Chowla.Part17b.sigmaRoot P) (Char2Chowla.Part17b.dLocal P F₁)
    (AdjoinRoot.mk P (Char2Chowla.Part5.split0 h₀))
    (AdjoinRoot.mk P (Char2Chowla.Part5.split1 h₀))
    (AdjoinRoot.mk P δ₁) (AdjoinRoot.mk P δ₂) p₁ p₂ hD hη hne0' hneh'
  rwa [Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP, Nat.cast_pow, Nat.cast_ofNat] at hbound

end PolynomialLift

end Char2Chowla.Part19a
