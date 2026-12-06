/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part19b1FibreVdCProp3
import Char2Chowla.Part20a2OddFibreVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 21a1: `T`-Restricted Boxes & Fibre van der Corput Bounds (Proposition `prop:vdc-restricted`)

This module formalizes the `T`-restricted Frobenius boxes `U_T` (even degree `2m`) and `U'_T`
(odd degree `2m + 1`), fixing the constant coefficient `A(0) = F₀(0) = a₀ ∈ ZMod 2`, together with
the unconditional `T`-restricted fibre van der Corput bounds (`prop:vdc-restricted` (i) and (ii))
over `(ZMod 2)[X]`:

1. **Restricted box bijections & fibre sums**: `evenResBoxEquiv`, `oddResBoxEquiv`,
   `evenResFibreSum`, `oddResFibreSum`, trivial bounds, and `a₀ ∈ {0, 1}` split identities.
2. **Unified `X`-twisted Cauchy–Schwarz and `W(8)` Fourier completion**:
   `resCorrSum`, `res_vdc_cauchy_schwarz_core`, `walsh2_mul_X_eq`, `abs_resCorrSum_le_w8`.
3. **Unified bad-shift counting & Step-4 assembly**:
   `card_resBadShift_fiber_le`, `proposition_even_restricted_vdc_sq`,
   `proposition_even_restricted_vdc`, `proposition_odd_restricted_vdc_sq`,
   `proposition_odd_restricted_vdc`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part21a1

open Polynomial Finset
open scoped Classical

/-! ## §1. `T`-Restricted Boxes & Fibre Sums -/

section RestrictedBoxes

/-- Dividing by `X` gives a bijection between `{u ∈ degreeLT n // u.coeff 0 = a₀}` and
`degreeLT (n - 1)` for `1 ≤ n`. -/
noncomputable def degreeLTCoeff0Equiv (a₀ : ZMod 2) {n : ℕ} (hn : 1 ≤ n) :
    {u : Polynomial.degreeLT (ZMod 2) n // u.1.coeff 0 = a₀} ≃
      Polynomial.degreeLT (ZMod 2) (n - 1) where
  toFun u := ⟨Polynomial.divX u.1.1, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [Polynomial.coeff_divX]
    exact Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT u.1.2 (by omega)⟩
  invFun a := ⟨⟨Polynomial.X * a.1 + Polynomial.C a₀, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro j hj
    rw [Polynomial.coeff_add, Polynomial.coeff_C, ite_eq_right (by omega : j ≠ 0), add_zero]
    cases j with
    | zero => omega
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      exact Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT a.2 (by omega)⟩, by
    simp⟩
  left_inv u := by
    apply Subtype.ext; apply Subtype.ext
    ext j
    cases j with
    | zero => simp [u.2]
    | succ k => simp [Polynomial.coeff_divX]
  right_inv a := by
    apply Subtype.ext
    ext j
    simp [Polynomial.coeff_divX]

/-- For `1 ≤ m`, the even-degree Frobenius basepoint `aShift m` has zero constant term. -/
theorem coeff_zero_aShift {m : ℕ} (hm : 1 ≤ m) :
    (Char2Chowla.Part17d.aShift m).coeff 0 = 0 := by
  unfold Char2Chowla.Part17d.aShift
  split_ifs with hE
  · have hpos : m / 2 ≠ 0 := by rcases hE with ⟨k, rfl⟩; omega
    rw [Polynomial.coeff_X_pow, ite_eq_right hpos.symm]
  · simp

/-- **`T`-restricted even-degree box bijection**:
`{F₀ ∈ MonicDeg m // F₀(0) = a₀} ≃ degreeLT ((m + 1) / 2 - 1) × degreeLT (m / 2)`. -/
noncomputable def evenResBoxEquiv (a₀ : ZMod 2) (m : ℕ) (hm : 1 ≤ m) :
    {F₀ : Char2Chowla.Part16.MonicDeg m // F₀.1.coeff 0 = a₀} ≃
      Polynomial.degreeLT (ZMod 2) ((m + 1) / 2 - 1) × Polynomial.degreeLT (ZMod 2) (m / 2) :=
  let e1 : {F₀ : Char2Chowla.Part16.MonicDeg m // F₀.1.coeff 0 = a₀} ≃
      {p : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) × Polynomial.degreeLT (ZMod 2) (m / 2) //
        p.1.1.coeff 0 = a₀} :=
    Equiv.subtypeEquiv (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm) (fun F₀ => by
      change F₀.1.coeff 0 = a₀ ↔
        (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part17d.aShift m).coeff 0 = a₀
      rw [Polynomial.coeff_add, Char2Chowla.Part17d.coeff_split0_eq, mul_zero,
        coeff_zero_aShift hm, add_zero])
  let e2 : {p : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) × Polynomial.degreeLT (ZMod 2) (m / 2) //
        p.1.1.coeff 0 = a₀} ≃
      {u : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) // u.1.coeff 0 = a₀} ×
        Polynomial.degreeLT (ZMod 2) (m / 2) :=
    { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), q.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  e1.trans (e2.trans (Equiv.prodCongr (degreeLTCoeff0Equiv a₀ (by omega)) (Equiv.refl _)))

theorem evenResBoxEquiv_split0_split1 (a₀ : ZMod 2) {m : ℕ} (hm : 1 ≤ m)
    (F₀ : {F : Char2Chowla.Part16.MonicDeg m // F.1.coeff 0 = a₀}) :
    Char2Chowla.Part5.split0 F₀.1.1 =
      Polynomial.X * (evenResBoxEquiv a₀ m hm F₀).1.1 +
        (Char2Chowla.Part17d.aShift m + Polynomial.C a₀) ∧
    Char2Chowla.Part5.split1 F₀.1.1 =
      (evenResBoxEquiv a₀ m hm F₀).2.1 + Char2Chowla.Part17d.bShift m := by
  have h1 : Polynomial.X * (evenResBoxEquiv a₀ m hm F₀).1.1 + Polynomial.C a₀ =
      Char2Chowla.Part5.split0 F₀.1.1 + Char2Chowla.Part17d.aShift m := by
    have hcoeff : (Char2Chowla.Part5.split0 F₀.1.1 + Char2Chowla.Part17d.aShift m).coeff 0 = a₀ := by
      rw [Polynomial.coeff_add, Char2Chowla.Part17d.coeff_split0_eq, mul_zero,
        coeff_zero_aShift hm, add_zero, F₀.2]
    ext j
    cases j with
    | zero => simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_zero, zero_add]; rw [← Polynomial.coeff_add, hcoeff]
    | succ k =>
      change (Polynomial.X * Polynomial.divX (Char2Chowla.Part5.split0 F₀.1.1 +
        Char2Chowla.Part17d.aShift m) + Polynomial.C a₀).coeff (k + 1) = _
      simp [Polynomial.coeff_divX]
  constructor
  · calc Char2Chowla.Part5.split0 F₀.1.1
        = Char2Chowla.Part5.split0 F₀.1.1 + Char2Chowla.Part17d.aShift m +
            Char2Chowla.Part17d.aShift m := by
          rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      _ = Polynomial.X * (evenResBoxEquiv a₀ m hm F₀).1.1 + Polynomial.C a₀ +
            Char2Chowla.Part17d.aShift m := by rw [← h1]
      _ = Polynomial.X * (evenResBoxEquiv a₀ m hm F₀).1.1 +
            (Char2Chowla.Part17d.aShift m + Polynomial.C a₀) := by ring
  · change Char2Chowla.Part5.split1 F₀.1.1 =
      Char2Chowla.Part5.split1 F₀.1.1 + Char2Chowla.Part17d.bShift m + Char2Chowla.Part17d.bShift m
    rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]

/-- **`T`-restricted odd-degree box bijection**:
`{F₀ ∈ degreeLT (m + 1) // F₀(0) = a₀} ≃ degreeLT (m / 2) × degreeLT ((m + 1) / 2)`. -/
noncomputable def oddResBoxEquiv (a₀ : ZMod 2) (m : ℕ) :
    {F₀ : Polynomial.degreeLT (ZMod 2) (m + 1) // F₀.1.coeff 0 = a₀} ≃
      Polynomial.degreeLT (ZMod 2) (m / 2) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) :=
  let e1 : {F₀ : Polynomial.degreeLT (ZMod 2) (m + 1) // F₀.1.coeff 0 = a₀} ≃
      {p : Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) //
        p.1.1.coeff 0 = a₀} :=
    Equiv.subtypeEquiv (Char2Chowla.Part20a1.oddBoxEquiv m) (fun F₀ => by
      change F₀.1.coeff 0 = a₀ ↔ (Char2Chowla.Part5.split0 F₀.1).coeff 0 = a₀
      rw [Char2Chowla.Part17d.coeff_split0_eq, mul_zero])
  let e2 : {p : Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) //
        p.1.1.coeff 0 = a₀} ≃
      {u : Polynomial.degreeLT (ZMod 2) (m / 2 + 1) // u.1.coeff 0 = a₀} ×
        Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) :=
    { toFun := fun p => (⟨p.1.1, p.2⟩, p.1.2)
      invFun := fun q => ⟨(q.1.1, q.2), q.1.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  e1.trans (e2.trans (Equiv.prodCongr (degreeLTCoeff0Equiv a₀ (by omega)) (Equiv.refl _)))

theorem oddResBoxEquiv_split0_split1 (a₀ : ZMod 2) (m : ℕ)
    (F₀ : {F : Polynomial.degreeLT (ZMod 2) (m + 1) // F.1.coeff 0 = a₀}) :
    Char2Chowla.Part5.split0 F₀.1.1 =
      Polynomial.X * (oddResBoxEquiv a₀ m F₀).1.1 + Polynomial.C a₀ ∧
    Char2Chowla.Part5.split1 F₀.1.1 = (oddResBoxEquiv a₀ m F₀).2.1 + 0 := by
  constructor
  · have hcoeff : (Char2Chowla.Part5.split0 F₀.1.1).coeff 0 = a₀ := by
      rw [Char2Chowla.Part17d.coeff_split0_eq, mul_zero, F₀.2]
    ext j
    cases j with
    | zero => simp [hcoeff]
    | succ k =>
      change (Char2Chowla.Part5.split0 F₀.1.1).coeff (k + 1) =
        (Polynomial.X * Polynomial.divX (Char2Chowla.Part5.split0 F₀.1.1) + Polynomial.C a₀).coeff (k + 1)
      simp [Polynomial.coeff_divX]
  · simp [oddResBoxEquiv, Char2Chowla.Part20a1.oddBoxEquiv]

/-- The `T`-restricted even-degree fibre sum `S_{even, a₀}(F₁; m)` over `F₀ ∈ MonicDeg m`
with `F₀(0) = A(0) = a₀`. -/
noncomputable def evenResFibreSum (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₀ => F₀.1.coeff 0 = a₀),
    Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2)

/-- The `T`-restricted odd-degree fibre sum `S_{odd, a₀}(F₁; m)` over `F₀ ∈ degreeLT (m + 1)`
with `F₀(0) = A(0) = a₀`. -/
noncomputable def oddResFibreSum (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter
      (fun F₀ => F₀.1.coeff 0 = a₀),
    Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2)

theorem evenResFibreSum_eq_subtype (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    evenResFibreSum a₀ m h₀ F₁ =
      ∑ F₀ : {F : Char2Chowla.Part16.MonicDeg m // F.1.coeff 0 = a₀},
        Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) := by
  unfold evenResFibreSum
  exact Finset.sum_subtype _ (fun _ => by simp) _

theorem oddResFibreSum_eq_subtype (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    oddResFibreSum a₀ m h₀ F₁ =
      ∑ F₀ : {F : Polynomial.degreeLT (ZMod 2) (m + 1) // F.1.coeff 0 = a₀},
        Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) := by
  unfold oddResFibreSum
  exact Finset.sum_subtype _ (fun _ => by simp) _

/-- Trivial bound `|S_{even, a₀}(F₁; m)| ≤ 2^(m - 1)` for `1 ≤ m`. -/
theorem abs_evenResFibreSum_le_pow (a₀ : ZMod 2) {m : ℕ} (hm : 1 ≤ m) (h₀ F₁ : (ZMod 2)[X]) :
    |evenResFibreSum a₀ m h₀ F₁| ≤ (2 : ℤ) ^ (m - 1) := by
  rw [evenResFibreSum_eq_subtype]
  calc _ ≤ ∑ _F₀ : {F : Char2Chowla.Part16.MonicDeg m // F.1.coeff 0 = a₀}, (1 : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₀ _ => ?_))
        rw [abs_mul]
        exact (mul_le_mul (Char2Chowla.Part17a.abs_muZMod2_le_one _)
          (Char2Chowla.Part17a.abs_muZMod2_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
    _ = (Fintype.card {F : Char2Chowla.Part16.MonicDeg m // F.1.coeff 0 = a₀} : ℤ) := by simp
    _ = (2 : ℤ) ^ (m - 1) := by
        rw [Fintype.card_congr (evenResBoxEquiv a₀ m hm), Fintype.card_prod,
          Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2,
          ← pow_add]
        push_cast; congr 1; omega

/-- Trivial bound `|S_{odd, a₀}(F₁; m)| ≤ 2^m`. -/
theorem abs_oddResFibreSum_le_pow (a₀ : ZMod 2) (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    |oddResFibreSum a₀ m h₀ F₁| ≤ (2 : ℤ) ^ m := by
  rw [oddResFibreSum_eq_subtype]
  calc _ ≤ ∑ _F₀ : {F : Polynomial.degreeLT (ZMod 2) (m + 1) // F.1.coeff 0 = a₀}, (1 : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₀ _ => ?_))
        rw [abs_mul]
        exact (mul_le_mul (Char2Chowla.Part17a.abs_muZMod2_le_one _)
          (Char2Chowla.Part17a.abs_muZMod2_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
    _ = (Fintype.card {F : Polynomial.degreeLT (ZMod 2) (m + 1) // F.1.coeff 0 = a₀} : ℤ) := by simp
    _ = (2 : ℤ) ^ m := by
        rw [Fintype.card_congr (oddResBoxEquiv a₀ m), Fintype.card_prod,
          Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2,
          ← pow_add]
        push_cast; congr 1; omega

/-- Over `ZMod 2`, `c ≠ 0 ↔ c = 1`. -/
theorem zmod2_ne_zero_iff_eq_one (c : ZMod 2) : c ≠ 0 ↔ c = 1 := by
  fin_cases c
  · exact ⟨fun h => absurd rfl h, fun h => absurd h.symm one_ne_zero⟩
  · exact ⟨fun _ => rfl, fun _ => one_ne_zero⟩

theorem fibreSum_eq_add_evenRes (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    Char2Chowla.Part19b1.fibreSum m h₀ F₁ =
      evenResFibreSum 0 m h₀ F₁ + evenResFibreSum 1 m h₀ F₁ := by
  unfold Char2Chowla.Part19b1.fibreSum evenResFibreSum
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m))
    (fun F₀ => F₀.1.coeff 0 = 0)]
  congr 1
  refine Finset.sum_congr (by ext F₀; simp [zmod2_ne_zero_iff_eq_one]) (fun _ _ => rfl)

theorem oddFibreSum_eq_add_oddRes (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    Char2Chowla.Part20a1.oddFibreSum m h₀ F₁ =
      oddResFibreSum 0 m h₀ F₁ + oddResFibreSum 1 m h₀ F₁ := by
  unfold Char2Chowla.Part20a1.oddFibreSum oddResFibreSum
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))) (fun F₀ => F₀.1.coeff 0 = 0)]
  congr 1
  refine Finset.sum_congr (by ext F₀; simp [zmod2_ne_zero_iff_eq_one]) (fun _ _ => rfl)

end RestrictedBoxes

/-! ## §2. Unified `T`-Restricted Correlation Sum, Cauchy–Schwarz & `X`-Twisted Completion -/

section RestrictedVdCCore

/-- Unified shifted `F_b`-correlation sum over the `T`-restricted affine box
`(X · degreeLT nA + A₀) × (degreeLT nB + B₀)`. -/
noncomputable def resCorrSum (nA nB : ℕ) (A₀ B₀ F₁ h₀ : (ZMod 2)[X])
    (S_b : Finset (ZMod 2)[X]) (δ₁ δ₂ : (ZMod 2)[X]) : ℤ :=
  ∑ a : Polynomial.degreeLT (ZMod 2) nA,
    ∑ b : Polynomial.degreeLT (ZMod 2) nB,
      ∏ P ∈ S_b,
        Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P (Polynomial.X * a.1 + A₀) (b.1 + B₀)

theorem abs_resCorrSum_le_pow (nA nB : ℕ) (A₀ B₀ F₁ h₀ : (ZMod 2)[X])
    (S_b : Finset (ZMod 2)[X]) (δ₁ δ₂ : (ZMod 2)[X]) :
    |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂| ≤ (2 : ℤ) ^ (nA + nB) := by
  unfold resCorrSum
  have hterm : ∀ (a : Polynomial.degreeLT (ZMod 2) nA) (b : Polynomial.degreeLT (ZMod 2) nB),
      |∏ P ∈ S_b, Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P (Polynomial.X * a.1 + A₀) (b.1 + B₀)| ≤ 1 :=
    fun a b => by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        (fun P _ => Char2Chowla.Part19a.abs_chiPShift_le_one F₁ h₀ δ₁ δ₂ P _ _)).trans_eq
        Finset.prod_const_one
  calc |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂|
      ≤ ∑ _a : Polynomial.degreeLT (ZMod 2) nA, ∑ _b : Polynomial.degreeLT (ZMod 2) nB, (1 : ℤ) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun b _ => hterm a b))))
    _ = (2 : ℤ) ^ nA * (2 : ℤ) ^ nB := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]
    _ = (2 : ℤ) ^ (nA + nB) := by rw [← pow_add]

private lemma mul_mem_degreeLT {F t : (ZMod 2)[X]} {d n : ℕ}
    (hFd : F.natDegree = d) (ht : t ∈ Polynomial.degreeLT (ZMod 2) (n - d)) (hdn : d ≤ n) :
    F * t ∈ Polynomial.degreeLT (ZMod 2) n := by
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : F * t = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    have htdeg : t.natDegree < n - d := by
      have h := Polynomial.mem_degreeLT.mp ht
      rw [Polynomial.degree_eq_natDegree ht0] at h; exact WithBot.coe_lt_coe.mp h
    have hlt : (F * t).natDegree < n := lt_of_le_of_lt Polynomial.natDegree_mul_le (by rw [hFd]; omega)
    rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hlt

theorem chiHcan_shift_eq {F₁ h₀ A B M t₁ t₂ : (ZMod 2)[X]}
    (hHM : Char2Chowla.Part17a.sqfullPart F₁ ∣ M) :
    Char2Chowla.Part17f.chiHcan F₁ h₀ (A + M * t₁) (B + M * t₂) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ A B := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hA : H ^ 1 ∣ (A + M * t₁) - A := by
    rw [pow_one, show A + M * t₁ - A = M * t₁ by ring]; exact dvd_mul_of_dvd_left hHM _
  have hB : H ^ 1 ∣ (B + M * t₂) - B := by
    rw [pow_one, show B + M * t₂ - B = M * t₂ by ring]; exact dvd_mul_of_dvd_left hHM _
  set G := A ^ 2 + Polynomial.X * B ^ 2
  set G' := (A + M * t₁) ^ 2 + Polynomial.X * (B + M * t₂) ^ 2
  have hGG' : H ^ 2 ∣ G' - G :=
    (Char2Chowla.Part2.double_frobenius_congruence_lift H (A + M * t₁) A (B + M * t₂) B 1 hA hB).1
  have hGG'' : H ^ 2 ∣ (G' + h₀) - (G + h₀) := by
    simpa [show (G' + h₀) - (G + h₀) = G' - G by ring] using hGG'
  have hc1 : IsCoprime G' H ↔ IsCoprime G H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG')
  have hc2 : IsCoprime (G' + h₀) H ↔ IsCoprime (G + h₀) H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG'')
  unfold Char2Chowla.Part17f.chiHcan; dsimp only
  by_cases h : IsCoprime G' H ∧ IsCoprime (G' + h₀) H
  · have h' : IsCoprime G H ∧ IsCoprime (G + h₀) H := ⟨hc1.mp h.1, hc2.mp h.2⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
    refine congrArg Char2Chowla.Part2.signZ2 ?_
    have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H G' - Char2Chowla.Part17f.invHsq H G := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.1.pow_right (n := 2)) ?_
      rw [show G' * (Char2Chowla.Part17f.invHsq H G' - Char2Chowla.Part17f.invHsq H G) =
        (G' * Char2Chowla.Part17f.invHsq H G' - 1) - (G * Char2Chowla.Part17f.invHsq H G - 1) -
          (G' - G) * Char2Chowla.Part17f.invHsq H G by ring]
      exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.1)
        (Char2Chowla.Part17f.invHsq_spec h'.1)) (dvd_mul_of_dvd_left hGG' _)
    have hW2 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H (G' + h₀) -
        Char2Chowla.Part17f.invHsq H (G + h₀) := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.2.pow_right (n := 2)) ?_
      rw [show (G' + h₀) * (Char2Chowla.Part17f.invHsq H (G' + h₀) -
            Char2Chowla.Part17f.invHsq H (G + h₀)) =
        ((G' + h₀) * Char2Chowla.Part17f.invHsq H (G' + h₀) - 1) -
          ((G + h₀) * Char2Chowla.Part17f.invHsq H (G + h₀) - 1) -
          ((G' + h₀) - (G + h₀)) * Char2Chowla.Part17f.invHsq H (G + h₀) by ring]
      exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.2)
        (Char2Chowla.Part17f.invHsq_spec h'.2)) (dvd_mul_of_dvd_left hGG'' _)
    rw [Char2Chowla.Part17c.phiH_congr hGG' hW1, Char2Chowla.Part17c.phiH_congr hGG'' hW2]
  · have h' : ¬ (IsCoprime G H ∧ IsCoprime (G + h₀) H) := fun ⟨h1, h2⟩ =>
      h ⟨hc1.mpr h1, hc2.mpr h2⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]

theorem chiP_shift_eq {F₁ h₀ P A B M t₁ t₂ : (ZMod 2)[X]}
    (hPmon : P.Monic) (hPM : P ∣ M) :
    Char2Chowla.Part17c.chiP F₁ h₀ P (A + M * t₁) (B + M * t₂) =
      Char2Chowla.Part17c.chiP F₁ h₀ P A B := by
  rw [Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P (A + M * t₁) (B + M * t₂),
    Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P A B]
  have h1 : (A + M * t₁) %ₘ P = A %ₘ P :=
    Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon
      (by rw [show A + M * t₁ - A = M * t₁ by ring]; exact dvd_mul_of_dvd_left hPM _)
  have h2 : (B + M * t₂) %ₘ P = B %ₘ P :=
    Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hPmon
      (by rw [show B + M * t₂ - B = M * t₂ by ring]; exact dvd_mul_of_dvd_left hPM _)
  rw [h1, h2]

private lemma expand_res_shifted_fb_sq {nA nB d_a : ℕ} {A₀ B₀ F₁ h₀ F_a : (ZMod 2)[X]}
    (S_b : Finset (ZMod 2)[X]) (hFa_deg : F_a.natDegree = d_a) (hdaA : d_a ≤ nA) (hdaB : d_a ≤ nB) :
    let U := Polynomial.degreeLT (ZMod 2) nA × Polynomial.degreeLT (ZMod 2) nB
    let T := Polynomial.degreeLT (ZMod 2) (nA - d_a) × Polynomial.degreeLT (ZMod 2) (nB - d_a)
    let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁ h₀ P A B
    (∑ x : U, (∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1)
        (x.2.1 + B₀ + F_a * t.2.1)) ^ 2) =
      (Fintype.card T : ℤ) *
        ∑ δ : T, resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1) := by
  intro U T fb
  let shiftU : T → U := fun t =>
    (⟨F_a * t.1.1, mul_mem_degreeLT hFa_deg t.1.2 hdaA⟩,
     ⟨F_a * t.2.1, mul_mem_degreeLT hFa_deg t.2.2 hdaB⟩)
  have hsq : ∀ x : U,
      (∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1)) ^ 2 =
      ∑ t : T, ∑ t' : T,
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1) (x.2.1 + B₀ + F_a * t'.2.1) := fun x => by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
  simp_rw [hsq]; rw [Finset.sum_comm]
  have hswap2 : ∀ t : T,
      (∑ x : U, ∑ t' : T,
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1) (x.2.1 + B₀ + F_a * t'.2.1)) =
      ∑ δ : T, resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1) := by
    intro t; rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun t' => ?_)
    have hre : (∑ x : U,
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1) (x.2.1 + B₀ + F_a * t'.2.1)) =
        ∑ x : U,
          fb (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
          fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * (t' + t).1.1)
            (x.2.1 + B₀ + F_a * (t' + t).2.1) := by
      refine Fintype.sum_equiv (Equiv.addRight (shiftU t)) _ _ (fun x => ?_)
      have hx1 : Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ =
          Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1 := by ring
      have hx2 : Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ + F_a * Polynomial.X * (t'.1.1 + t.1.1) =
          Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1 := by
        linear_combination (F_a * Polynomial.X * t.1.1) * Char2Chowla.Part17d.two_eq_zero_poly
      have hy1 : x.2.1 + F_a * t.2.1 + B₀ = x.2.1 + B₀ + F_a * t.2.1 := by ring
      have hy2 : x.2.1 + F_a * t.2.1 + B₀ + F_a * (t'.2.1 + t.2.1) = x.2.1 + B₀ + F_a * t'.2.1 := by
        linear_combination (F_a * t.2.1) * Char2Chowla.Part17d.two_eq_zero_poly
      change fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) *
          fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t'.1.1) (x.2.1 + B₀ + F_a * t'.2.1) =
        fb (Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀) (x.2.1 + F_a * t.2.1 + B₀) *
          fb (Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ + F_a * Polynomial.X * (t'.1.1 + t.1.1))
            (x.2.1 + F_a * t.2.1 + B₀ + F_a * (t'.2.1 + t.2.1))
      rw [hx2, hx1, hy2, hy1]
    rw [hre, Fintype.sum_prod_type]
    unfold resCorrSum
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    dsimp only [fb, Char2Chowla.Part19a.chiPShift]; rw [Finset.prod_mul_distrib]; rfl
  simp_rw [hswap2]; simp

/-- Unified Cauchy–Schwarz step for `T`-restricted boxes (even and odd). -/
theorem res_vdc_cauchy_schwarz_core {nA nB d_a : ℕ} {A₀ B₀ F₁ h₀ F_a : (ZMod 2)[X]}
    (S_b : Finset (ZMod 2)[X]) (hFa_deg : F_a.natDegree = d_a) (hdaA : d_a ≤ nA) (hdaB : d_a ≤ nB)
    (fa : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hfa_abs : ∀ A B, |fa A B| ≤ 1)
    (hfa_inv : ∀ A B t₁ t₂, fa (A + F_a * t₁) (B + F_a * t₂) = fa A B) :
    let U := Polynomial.degreeLT (ZMod 2) nA × Polynomial.degreeLT (ZMod 2) nB
    let fb : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => ∏ P ∈ S_b, Char2Chowla.Part17c.chiP F₁ h₀ P A B
    let S := ∑ x : U, fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) * fb (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀)
    S ^ 2 ≤ (2 : ℤ) ^ (2 * d_a) *
      ∑ t₁ : Polynomial.degreeLT (ZMod 2) (nA - d_a),
        ∑ t₂ : Polynomial.degreeLT (ZMod 2) (nB - d_a),
          |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * t₁.1) (F_a * t₂.1)| := by
  intro U fb S
  set T := Polynomial.degreeLT (ZMod 2) (nA - d_a) × Polynomial.degreeLT (ZMod 2) (nB - d_a)
  let shiftU : T → U := fun t =>
    (⟨F_a * t.1.1, mul_mem_degreeLT hFa_deg t.1.2 hdaA⟩,
     ⟨F_a * t.2.1, mul_mem_degreeLT hFa_deg t.2.2 hdaB⟩)
  have hS_shift : ∀ t : T, S =
      ∑ x : U, fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) := fun t => by
    dsimp only [S]
    refine (Fintype.sum_equiv (Equiv.addRight (shiftU t)) _ _ (fun x => ?_)).symm
    have hx1 : Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ =
        Polynomial.X * x.1.1 + A₀ + F_a * (Polynomial.X * t.1.1) := by ring
    have hx2 : Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀ =
        Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1 := by ring
    have hy : x.2.1 + F_a * t.2.1 + B₀ = x.2.1 + B₀ + F_a * t.2.1 := by ring
    change fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
        fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) =
      fa (Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀) (x.2.1 + F_a * t.2.1 + B₀) *
        fb (Polynomial.X * (x.1.1 + F_a * t.1.1) + A₀) (x.2.1 + F_a * t.2.1 + B₀)
    rw [hy, hx1, hfa_inv, ← hx1, hx2]
  have havg : (Fintype.card T : ℤ) * S =
      ∑ x : U, fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
        ∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) := by
    calc (Fintype.card T : ℤ) * S = ∑ _t : T, S := by simp
      _ = ∑ t : T, ∑ x : U, fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
            fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1) :=
          Finset.sum_congr rfl (fun t _ => hS_shift t)
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)
  have hCS : ((Fintype.card T : ℤ) * S) ^ 2 ≤
      (Fintype.card U : ℤ) * ∑ x : U,
        (∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1)
          (x.2.1 + B₀ + F_a * t.2.1)) ^ 2 := by
    rw [havg]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset U) (fun _ => (1 : ℤ))
      (fun x => fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀) *
        ∑ t : T, fb (Polynomial.X * x.1.1 + A₀ + F_a * Polynomial.X * t.1.1) (x.2.1 + B₀ + F_a * t.2.1))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (Nat.cast_nonneg _))
    rw [mul_pow]
    have hfa2 : (fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀)) ^ 2 ≤ 1 := by
      have h1 := hfa_abs (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀)
      rw [← sq_abs]; nlinarith [abs_nonneg (fa (Polynomial.X * x.1.1 + A₀) (x.2.1 + B₀))]
    exact (mul_le_mul_of_nonneg_right hfa2 (sq_nonneg _)).trans_eq (one_mul _)
  have hexpand := expand_res_shifted_fb_sq (nA := nA) (nB := nB) (A₀ := A₀) (B₀ := B₀)
    (F₁ := F₁) (h₀ := h₀) S_b hFa_deg hdaA hdaB
  have hcardU : (Fintype.card U : ℤ) = (2 : ℤ) ^ (nA + nB) := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; push_cast; rfl
  have hcardT : (Fintype.card T : ℤ) = (2 : ℤ) ^ (nA + nB - 2 * d_a) := by
    rw [Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2,
      Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]; push_cast; congr 1; omega
  have hTpos : (0 : ℤ) < (Fintype.card T : ℤ) := by rw [hcardT]; positivity
  have hU_eq : (Fintype.card U : ℤ) = (2 : ℤ) ^ (2 * d_a) * (Fintype.card T : ℤ) := by
    rw [hcardU, hcardT, ← pow_add]; congr 1; omega
  have hCS2 : (Fintype.card T : ℤ) ^ 2 * S ^ 2 ≤
      (Fintype.card T : ℤ) ^ 2 * ((2 : ℤ) ^ (2 * d_a) *
        ∑ δ : T, |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1)|) := by
    calc _ = ((Fintype.card T : ℤ) * S) ^ 2 := by ring
      _ ≤ (Fintype.card U : ℤ) * ((Fintype.card T : ℤ) *
            ∑ δ : T, resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1)) := by
          rw [← hexpand]; exact hCS
      _ ≤ (Fintype.card U : ℤ) * ((Fintype.card T : ℤ) *
            ∑ δ : T, |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b (F_a * Polynomial.X * δ.1.1) (F_a * δ.2.1)|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun δ _ => le_abs_self _)) hTpos.le) (Nat.cast_nonneg _)
      _ = _ := by rw [hU_eq]; ring
  have hfin := le_of_mul_le_mul_left hCS2 (pow_pos hTpos 2)
  rwa [Fintype.sum_prod_type] at hfin

/-- `X`-multiplication change of variables on the 2D Walsh transform modulo `M` when `IsCoprime X M`. -/
theorem walsh2_mul_X_eq {M Xinv : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (hinv : M ∣ Xinv * Polynomial.X - 1)
    (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hG : ∀ A B, G A B = G (A %ₘ M) (B %ₘ M))
    (v w : (ZMod 2)[X]) :
    Char2Chowla.Part17g.walsh2 M (fun A B => G (Polynomial.X * A) B) v w =
      Char2Chowla.Part17g.walsh2 M G (v * Xinv) w := by
  let e : Polynomial.degreeLT (ZMod 2) M.natDegree ≃ Polynomial.degreeLT (ZMod 2) M.natDegree :=
    { toFun := fun a => ⟨(Polynomial.X * a.1) %ₘ M, Char2Chowla.Part17e.modByMonic_mem_degreeLT' hM _⟩
      invFun := fun a => ⟨(Xinv * a.1) %ₘ M, Char2Chowla.Part17e.modByMonic_mem_degreeLT' hM _⟩
      left_inv := fun a => by
        apply Subtype.ext
        have hd1 : M ∣ (Polynomial.X * a.1) %ₘ M - Polynomial.X * a.1 :=
          Char2Chowla.Part17e.dvd_modByMonic_sub M _
        have hd2 : M ∣ Xinv * ((Polynomial.X * a.1) %ₘ M) - a.1 := by
          have heq : Xinv * ((Polynomial.X * a.1) %ₘ M) - a.1 =
              Xinv * ((Polynomial.X * a.1) %ₘ M - Polynomial.X * a.1) +
                (Xinv * Polynomial.X - 1) * a.1 := by ring
          rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hinv _)
        dsimp only
        rw [Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hM hd2,
          Polynomial.modByMonic_eq_self_iff hM]
        have hlt := Polynomial.mem_degreeLT.mp a.2
        rwa [Polynomial.degree_eq_natDegree hM.ne_zero]
      right_inv := fun a => by
        apply Subtype.ext
        have hd1 : M ∣ (Xinv * a.1) %ₘ M - Xinv * a.1 :=
          Char2Chowla.Part17e.dvd_modByMonic_sub M _
        have hd2 : M ∣ Polynomial.X * ((Xinv * a.1) %ₘ M) - a.1 := by
          have heq : Polynomial.X * ((Xinv * a.1) %ₘ M) - a.1 =
              Polynomial.X * ((Xinv * a.1) %ₘ M - Xinv * a.1) +
                (Xinv * Polynomial.X - 1) * a.1 := by ring
          rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hinv _)
        dsimp only
        rw [Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hM hd2,
          Polynomial.modByMonic_eq_self_iff hM]
        have hlt := Polynomial.mem_degreeLT.mp a.2
        rwa [Polynomial.degree_eq_natDegree hM.ne_zero] }
  unfold Char2Chowla.Part17g.walsh2
  refine Finset.sum_congr rfl (fun b _ => ?_)
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  have hGa : G (Polynomial.X * a.1) b.1 = G ((Polynomial.X * a.1) %ₘ M) b.1 := by
    rw [hG (Polynomial.X * a.1) b.1, hG ((Polynomial.X * a.1) %ₘ M) b.1,
      Polynomial.modByMonic_eq_self_iff hM |>.mpr (Polynomial.degree_modByMonic_lt _ hM)]
  have hres : Char2Chowla.Part17d.resChar M (v * a.1) =
      Char2Chowla.Part17d.resChar M (v * Xinv * ((Polynomial.X * a.1) %ₘ M)) := by
    symm
    refine Char2Chowla.Part17e.resChar_eq_of_dvd_sub hM h1 ?_
    have hd1 : M ∣ (Polynomial.X * a.1) %ₘ M - Polynomial.X * a.1 :=
      Char2Chowla.Part17e.dvd_modByMonic_sub M _
    have heq : v * Xinv * ((Polynomial.X * a.1) %ₘ M) - v * a.1 =
        (v * Xinv) * ((Polynomial.X * a.1) %ₘ M - Polynomial.X * a.1) +
          (Xinv * Polynomial.X - 1) * (v * a.1) := by ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hinv _)
  change G (Polynomial.X * a.1) b.1 * Char2Chowla.Part17d.resChar M (v * a.1) *
      Char2Chowla.Part17d.resChar M (w * b.1) =
    G ((Polynomial.X * a.1) %ₘ M) b.1 *
      Char2Chowla.Part17d.resChar M (v * Xinv * ((Polynomial.X * a.1) %ₘ M)) *
      Char2Chowla.Part17d.resChar M (w * b.1)
  rw [hGa, hres]

/-- **Unified `T`-restricted completion modulo `F_b` via `W(8)`**:
whenever `nA, nB ≤ deg F_b`, `1 ≤ deg F_b`, and `∀ P ∈ S_b, ¬ (X ∣ P)`,
`|resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂| ≤ 8^{|S_b|} · 2^{deg F_b} · 2^{∑_{P ∈ badSet} deg P}`. -/
theorem abs_resCorrSum_le_w8 {nA nB : ℕ} {A₀ B₀ h₀ F₁ δ₁ δ₂ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hXnot : ∀ P ∈ S_b, ¬ (Polynomial.X ∣ P))
    (hFb_deg1 : 1 ≤ (∏ P ∈ S_b, P).natDegree)
    (hnA : nA ≤ (∏ P ∈ S_b, P).natDegree) (hnB : nB ≤ (∏ P ∈ S_b, P).natDegree) :
    |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂| ≤
      (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ (∏ P ∈ S_b, P).natDegree *
        (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree) := by
  set F_b := ∏ P ∈ S_b, P
  have hSb_prime : ∀ P ∈ S_b, Prime P := fun P hP =>
    Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hSb hP)).1
  have hSb_mon : ∀ P ∈ S_b, P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hSb_prime P hP).ne_zero
  have hSb_deg : ∀ P ∈ S_b, 1 ≤ P.natDegree := fun P hP =>
    Irreducible.natDegree_pos (hSb_prime P hP).irreducible
  have hSb_cop : ∀ P ∈ S_b, ∀ Q ∈ S_b, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (hSb_prime P hP).ne_zero).mpr
      (fun D hD1 hD2 hDp => hne ((Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hSb_prime P hP) hD1).symm.trans
        (Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hSb_prime Q hQ) hD2)))).isCoprime
  have hFb_mon : F_b.Monic := Polynomial.monic_prod_of_monic S_b _ hSb_mon
  have hFb_deg_sum : F_b.natDegree = ∑ P ∈ S_b, P.natDegree :=
    Polynomial.natDegree_prod_of_monic S_b _ hSb_mon
  have hXcop : IsCoprime Polynomial.X F_b := by
    have hXnotFb : ¬ (Polynomial.X ∣ F_b) := fun hd => by
      obtain ⟨P, hP, hXP⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod Polynomial.prime_X hd
      exact hXnot P hP hXP
    exact Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hXnotFb
  obtain ⟨Xinv, k, hXk⟩ := hXcop
  have hinv_dvd : F_b ∣ Xinv * Polynomial.X - 1 := ⟨-k, by linear_combination hXk⟩
  let G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B =>
    ∏ P ∈ S_b, Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂ P A B
  have hG_per : ∀ A B, G A B = G (A %ₘ F_b) (B %ₘ F_b) := fun A B => by
    dsimp only [G]
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPF : P ∣ F_b := Finset.dvd_prod_of_mem (fun Q => Q) hP
    rw [Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P A B,
      Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P (A %ₘ F_b) (B %ₘ F_b),
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hSb_mon P hP) hPF,
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hSb_mon P hP) hPF]
  let Gt : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => G (Polynomial.X * A) B
  have hGt_per : ∀ A B, Gt A B = Gt (A %ₘ F_b) (B %ₘ F_b) := fun A B => by
    dsimp only [Gt]
    rw [hG_per (Polynomial.X * A) B, hG_per (Polynomial.X * (A %ₘ F_b)) (B %ₘ F_b),
      Polynomial.modByMonic_eq_self_iff hFb_mon |>.mpr (Polynomial.degree_modByMonic_lt B hFb_mon)]
    congr 1
    refine Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hFb_mon ?_
    have hd := Char2Chowla.Part17e.dvd_modByMonic_sub F_b A
    rw [show Polynomial.X * A - Polynomial.X * (A %ₘ F_b) = -Polynomial.X * (A %ₘ F_b - A) by ring]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨e, _, hfac⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S_b
    (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂) hSb_mon hSb_deg hSb_cop
    (fun P _ => Char2Chowla.Part19a.chiPShift_modByMonic F₁ h₀ δ₁ δ₂ P)
  set B : ℤ := (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ F_b.natDegree *
    (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree)
  have hwalsh_G : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F_b G v w| ≤ B := by
    intro v w
    have hcw : Char2Chowla.Part17g.walsh2 F_b G v w =
        Char2Chowla.Part17e.crtWalsh S_b (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂) v w := by
      unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh; rw [Finset.sum_comm]
    rw [hcw, hfac v w, Finset.abs_prod]
    have hpt : ∀ P ∈ S_b,
        |Char2Chowla.Part17e.localWalsh P (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
          ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
        8 * (2 : ℤ) ^ P.natDegree *
          (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) := by
      intro P hP
      by_cases hbad : P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂
      · simp only [hbad, ↓reduceIte]
        have htriv := Char2Chowla.Part17g.abs_localWalsh_le_card_sq
          (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
          (Char2Chowla.Part19a.abs_chiPShift_le_one F₁ h₀ δ₁ δ₂ P) ((v * e P) %ₘ P) ((w * e P) %ₘ P)
        have h8 : (2 : ℤ) ^ (2 * P.natDegree) ≤ 8 * (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree := by
          rw [show (2 : ℤ) ^ (2 * P.natDegree) = (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree by
            rw [← pow_add]; congr 1; omega]
          linarith [show (0 : ℤ) ≤ (2 : ℤ) ^ P.natDegree * (2 : ℤ) ^ P.natDegree by positivity]
        exact htriv.trans h8
      · simp only [hbad, ↓reduceIte, mul_one]
        have hmem := Finset.mem_filter.mp (hSb hP)
        have hP1 : P ∣ F₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos (hSb_prime P hP) hF₁).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
            (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hmem.1).1)
        have hP2 : ¬ (P ^ 2 ∣ F₁) := fun h2 => by
          have hm2 := (Char2Chowla.Part17a.pow_dvd_iff_mult_le (hSb_prime P hP) hF₁ 2).mp h2
          have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hmem.1).2; omega
        have hnot : ¬ ((P ∣ δ₁ ∧ P ∣ δ₂) ∨
            (P ∣ (δ₁ + Char2Chowla.Part5.split0 h₀) ∧ P ∣ (δ₂ + Char2Chowla.Part5.split1 h₀))) :=
          fun h => hbad (Finset.mem_filter.mpr ⟨hP, h⟩)
        exact Char2Chowla.Part19a.abs_localWalsh_chiPShift_le_eight (hSb_mon P hP)
          (hSb_prime P hP).irreducible hP1 hP2 hmem.2 (fun h => hnot (Or.inl h))
          (fun h => hnot (Or.inr h)) _ _
    calc ∏ P ∈ S_b, |Char2Chowla.Part17e.localWalsh P (Char2Chowla.Part19a.chiPShift F₁ h₀ δ₁ δ₂)
            ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
        ≤ ∏ P ∈ S_b, (8 * (2 : ℤ) ^ P.natDegree *
            (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hpt
      _ = (8 : ℤ) ^ S_b.card * (2 : ℤ) ^ (∑ P ∈ S_b, P.natDegree) *
            ∏ P ∈ S_b, (if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      _ = B := by
          have hfilt : (∏ P ∈ S_b, if P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ then (2 : ℤ) ^ P.natDegree else 1) =
              (2 : ℤ) ^ (∑ P ∈ Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂, P.natDegree) := by
            have hsub : Char2Chowla.Part19b1.badSet S_b h₀ δ₁ δ₂ ⊆ S_b := Finset.filter_subset _ _
            rw [← Finset.prod_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr hsub, Finset.prod_pow_eq_pow_sum]
          rw [hfilt, ← hFb_deg_sum]
  have hwalsh_Gt : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F_b Gt v w| ≤ B := fun v w => by
    rw [walsh2_mul_X_eq hFb_mon hFb_deg1 hinv_dvd G hG_per v w]; exact hwalsh_G (v * Xinv) w
  have hGeq : resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂ =
      ∑ a : Polynomial.degreeLT (ZMod 2) nA, ∑ b : Polynomial.degreeLT (ZMod 2) nB,
        Gt (a.1 + Xinv * A₀) (b.1 + B₀) := by
    unfold resCorrSum; refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    change G (Polynomial.X * a.1 + A₀) (b.1 + B₀) = G (Polynomial.X * (a.1 + Xinv * A₀)) (b.1 + B₀)
    rw [hG_per (Polynomial.X * a.1 + A₀) (b.1 + B₀), hG_per (Polynomial.X * (a.1 + Xinv * A₀)) (b.1 + B₀)]
    congr 1
    refine Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub hFb_mon ?_
    rw [show Polynomial.X * a.1 + A₀ - Polynomial.X * (a.1 + Xinv * A₀) =
      -(Xinv * Polynomial.X - 1) * A₀ by ring]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr hinv_dvd) _
  have hfour := Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hFb_mon hFb_deg1 Gt hGt_per
    hnA hnB (Xinv * A₀) B₀
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (2 * F_b.natDegree) := by positivity
  have hmul : (2 : ℤ) ^ (2 * F_b.natDegree) * |resCorrSum nA nB A₀ B₀ F₁ h₀ S_b δ₁ δ₂| ≤
      (2 : ℤ) ^ (2 * F_b.natDegree) * B := by
    conv_lhs => rw [← abs_of_pos h2pos, ← abs_mul]
    rw [hGeq, hfour, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ (nA + nB))]
    have hsum_le : |∑ v : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - nA),
        ∑ w : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - nB),
          Char2Chowla.Part17g.walsh2 F_b Gt v.1 w.1 *
            Char2Chowla.Part17d.resChar F_b (v.1 * (Xinv * A₀)) *
            Char2Chowla.Part17d.resChar F_b (w.1 * B₀)| ≤
        (2 : ℤ) ^ (F_b.natDegree - nA) * (2 : ℤ) ^ (F_b.natDegree - nB) * B := by
      calc _ ≤ ∑ _v : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - nA),
              ∑ _w : Polynomial.degreeLT (ZMod 2) (F_b.natDegree - nB), B :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun w _ => by
                rw [abs_mul, abs_mul, Char2Chowla.Part17g.abs_resChar_eq_one,
                  Char2Chowla.Part17g.abs_resChar_eq_one, mul_one, mul_one]
                exact hwalsh_Gt v.1 w.1))))
        _ = _ := by simp [Char2Chowla.Part16.card_degreeLT_zmod2, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    have hexp : (2 : ℤ) ^ (nA + nB) *
        ((2 : ℤ) ^ (F_b.natDegree - nA) * (2 : ℤ) ^ (F_b.natDegree - nB)) =
        (2 : ℤ) ^ (2 * F_b.natDegree) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ = ((2 : ℤ) ^ (nA + nB) *
          ((2 : ℤ) ^ (F_b.natDegree - nA) * (2 : ℤ) ^ (F_b.natDegree - nB))) * B := by ring
      _ = _ := by rw [hexp]
  exact le_of_mul_le_mul_left hmul h2pos

end RestrictedVdCCore

end Char2Chowla.Part21a1
