/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24b2CFibreFactorization
import Char2Chowla.Part25c2DAPBridge
import Char2Chowla.Part28a1LiouvilleDecomp

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 28b1: Dilated Local Phase Gauge Identity & Multi-Fibre CRT Split

Author: nap

Proves the **Quadratic-Dilation Gauge Invariance Theorem** over `(ZMod 2)[X]`:
1. At every irreducible `P ∤ d_i` with `P ∥ M_v` (`M_v = d_i * M_i`), the dilated local
   Double-Frobenius character `chiDilSingleP M_i d_i u_i P x` equals the undilated character
   `chiMultiP M_v {u_i} P x` multiplied by `signZ2 (dilQuadPhase P M_v d_i u_i x)`, where
   `dilQuadPhase` is a degree-`≤ 2` phase on `E_P × E_P` annihilated identically by any 3-step
   multiplicative finite difference `deltaList [δ₁, δ₂, δ₃]`.
2. At every shared prime `P ∣ D` (`P ∤ d_i`, `P ∥ M_i`) that is pole-free on the coset
   `x₀ + GAP α β D`, any 3 shifts in `GAP α β D` annihilate `chiDilSingleP` to `1` identically.
3. Combines both into `dilated_multi_fibre_crt_split`: on `x₀ + GAP α β D`, the dilated Möbius
   product factors as `ε * fR * ψ * (∏ B_r) * Qstar` with `fR` invariant on `subgroupAP_R` and
   `deltaList [d₁, d₂, d₃] ψ = 1`.

Every declaration is `≤ 140` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part28b1

open Polynomial Finset
open Char2Chowla.Part17a
open Char2Chowla.Part24a1
open Char2Chowla.Part24b1A
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2C
open Char2Chowla.Part25c1
open Char2Chowla.Part25c2ASub
open Char2Chowla.Part25c2D2
open Char2Chowla.Part28a1
open scoped Classical

/-! ## §1. Characteristic-2 Algebraic Identities & 3-Step Annihilation of Quadratic Phases -/

/-- Quadratic remainder term `(α Y^2 + α^2 z Y + α^3 z^2) / D^2` in characteristic 2. -/
noncomputable def dilQuadTerm {E : Type*} [Field E] (D α z Y : E) : E :=
  (α * Y ^ 2 + α ^ 2 * z * Y + α ^ 3 * z ^ 2) / D ^ 2

/-- In any field of characteristic 2, `(Y + α z)^3 / (D^2 z) = Y^3 / (D^2 z) + dilQuadTerm D α z Y`. -/
theorem char2_cube_expand_div {E : Type*} [Field E] [CharP E 2]
    (D α z Y : E) (hz : z ≠ 0) :
    (Y + α * z) ^ 3 / (D ^ 2 * z) = Y ^ 3 / (D ^ 2 * z) + dilQuadTerm D α z Y := by
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hcub : (Y + α * z) ^ 3 = Y ^ 3 + z * (α * Y ^ 2 + α ^ 2 * z * Y + α ^ 3 * z ^ 2) := by
    linear_combination (Y ^ 2 * (α * z) + Y * (α * z) ^ 2) * h2
  unfold dilQuadTerm
  rw [hcub, add_div]
  congr 1
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hz, hD]

/-- In any commutative ring of characteristic 2, the 3-step Boolean-cube sum of any bilinear form
`z * y` vanishes identically. -/
theorem sum_bits3_bilinear_eq_zero {E : Type*} [CommRing E] [CharP E 2]
    (z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃ : E) :
    (∑ ε : Fin 3 → Bool,
      (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) *
      (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      invFun := fun ε => (ε 0, ε 1, ε 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ε => funext fun i => by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p =>
      (z₀ + (if p.1 then z₁ else 0) + (if p.2.1 then z₂ else 0) + (if p.2.2 then z₃ else 0)) *
      (y₀ + (if p.1 then y₁ else 0) + (if p.2.1 then y₂ else 0) + (if p.2.2 then y₃ else 0)))
      _ (fun ⟨_, _, _⟩ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hexp :
      ((z₀ + z₁ + z₂ + z₃) * (y₀ + y₁ + y₂ + y₃) + (z₀ + z₁ + z₂) * (y₀ + y₁ + y₂) +
        ((z₀ + z₁ + z₃) * (y₀ + y₁ + y₃) + (z₀ + z₁) * (y₀ + y₁)) +
        ((z₀ + z₂ + z₃) * (y₀ + y₂ + y₃) + (z₀ + z₂) * (y₀ + y₂) +
          ((z₀ + z₃) * (y₀ + y₃) + z₀ * y₀))) =
      2 * (4 * z₀ * y₀ + 2 * z₀ * y₁ + 2 * z₀ * y₂ + 2 * z₀ * y₃ +
        2 * z₁ * y₀ + 2 * z₁ * y₁ + z₁ * y₂ + z₁ * y₃ +
        2 * z₂ * y₀ + z₂ * y₁ + 2 * z₂ * y₂ + z₂ * y₃ +
        2 * z₃ * y₀ + z₃ * y₁ + z₃ * y₂ + 2 * z₃ * y₃) := by ring
  rw [hexp, h2, zero_mul]

/-- 3-step Boolean-cube sum of `dilQuadTerm D α z Y` vanishes identically in char 2. -/
theorem sum_bits3_dilQuadTerm_eq_zero {E : Type*} [Field E] [CharP E 2]
    (D α z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃ : E) :
    (∑ ε : Fin 3 → Bool,
      dilQuadTerm D α
        (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0))
        (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
  unfold dilQuadTerm
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have h1 : (∑ ε : Fin 3 → Bool, α * (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0)) ^ 2) = 0 := by
    rw [← Finset.mul_sum]; simp_rw [sq]
    rw [sum_bits3_bilinear_eq_zero y₀ y₁ y₂ y₃ y₀ y₁ y₂ y₃, mul_zero]
  have h2 : (∑ ε : Fin 3 → Bool, α ^ 2 *
      (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) *
      (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_bits3_bilinear_eq_zero z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃, mul_zero]
  have h3 : (∑ ε : Fin 3 → Bool, α ^ 3 * (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) ^ 2) = 0 := by
    rw [← Finset.mul_sum]; simp_rw [sq]
    rw [sum_bits3_bilinear_eq_zero z₀ z₁ z₂ z₃ z₀ z₁ z₂ z₃, mul_zero]
  simp only [Finset.sum_add_distrib, h1, h2, h3, add_zero, zero_mul]

/-! ## §2. Dilated Local Double-Frobenius Gauge Identity -/

/-- Derivative of any polynomial over `ZMod 2` equals `(split1 F)^2`. -/
theorem derivative_eq_split1_sq (F : (ZMod 2)[X]) :
    Polynomial.derivative F = (Char2Chowla.Part5.split1 F) ^ 2 := by
  have hsp := Char2Chowla.Part5.frobenius_split_exists F
  conv_lhs => rw [hsp]
  rw [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul,
    Polynomial.derivative_X, one_mul, Polynomial.derivative_pow]
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

/-- Local `dLocal` scaling law: if `P ∣ M_i`, then `dLocal P (d_i * M_i) = etaLocal P d_i * dLocal P M_i`. -/
theorem dLocal_mul_of_dvd {P d_i M_i : (ZMod 2)[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (hPM : P ∣ M_i) :
    Char2Chowla.Part17b.dLocal P (d_i * M_i) =
      Char2Chowla.Part17b.etaLocal P d_i * Char2Chowla.Part17b.dLocal P M_i := by
  have hsq : (Char2Chowla.Part17b.dLocal P (d_i * M_i)) ^ 2 =
      (Char2Chowla.Part17b.etaLocal P d_i * Char2Chowla.Part17b.dLocal P M_i) ^ 2 := by
    rw [mul_pow, Char2Chowla.Part17b.etaLocal_sq]
    unfold Char2Chowla.Part17b.dLocal
    rw [← map_pow, ← map_pow, ← derivative_eq_split1_sq, ← derivative_eq_split1_sq,
      Polynomial.derivative_mul, map_add, map_mul, map_mul]
    have hM0 : AdjoinRoot.mk P M_i = 0 := AdjoinRoot.mk_eq_zero.mpr hPM
    rw [hM0, mul_zero, zero_add]
  have h0 : (Char2Chowla.Part17b.dLocal P (d_i * M_i) +
      Char2Chowla.Part17b.etaLocal P d_i * Char2Chowla.Part17b.dLocal P M_i) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
  exact (Char2Chowla.Part17b.add_eq_zero_iff_eq _ _).mp (eq_zero_of_pow_eq_zero h0)

/-- `split1` of a product `A * B` in `(ZMod 2)[X]`. -/
theorem split1_mul_zmod2 (A B : (ZMod 2)[X]) :
    Char2Chowla.Part5.split1 (A * B) =
      Char2Chowla.Part5.split0 A * Char2Chowla.Part5.split1 B +
      Char2Chowla.Part5.split1 A * Char2Chowla.Part5.split0 B := by
  have hA := Char2Chowla.Part5.frobenius_split_exists A
  have hB := Char2Chowla.Part5.frobenius_split_exists B
  have heq : (Char2Chowla.Part5.split0 (A * B)) ^ 2 + Polynomial.X * (Char2Chowla.Part5.split1 (A * B)) ^ 2 =
      (Char2Chowla.Part5.split0 A * Char2Chowla.Part5.split0 B +
        Polynomial.X * (Char2Chowla.Part5.split1 A * Char2Chowla.Part5.split1 B)) ^ 2 +
      Polynomial.X * (Char2Chowla.Part5.split0 A * Char2Chowla.Part5.split1 B +
        Char2Chowla.Part5.split1 A * Char2Chowla.Part5.split0 B) ^ 2 := by
    rw [← Char2Chowla.Part5.frobenius_split_exists (A * B), CharTwo.add_sq, CharTwo.add_sq]
    conv_lhs => rw [hA, hB]
    ring
  exact (Char2Chowla.Part5.frobenius_split_unique (F := A * B) heq).2

/-- Quadratic gauge phase (typeclass-explicit form) for `(P, M_v, d_i, u_i)` at `x`. -/
noncomputable def dilQuadPhaseAux (P M_v d_i u_i : (ZMod 2)[X]) (hP : P.Monic)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : ZMod 2 :=
  let D := Char2Chowla.Part17b.dLocal P M_v
  let δ := Char2Chowla.Part17b.etaLocal P d_i
  let α := AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) / δ
  let z := poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i
  let Y := AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i) +
    Char2Chowla.Part17b.sigmaRoot P * D
  Char2Chowla.Part17b.trE P hP (dilQuadTerm D α z Y)

/-- Plain quadratic gauge sign `(-1)^{dilQuadPhaseAux}` (always `±1`). -/
noncomputable def dilQuadSign (P M_v d_i u_i : (ZMod 2)[X])
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : ℤ :=
  if hIrr : Irreducible P then
    Char2Chowla.Part2.signZ2
      (@dilQuadPhaseAux P M_v d_i u_i (monic_of_ne_zero hIrr.ne_zero) ⟨hIrr⟩
        (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
        (Char2Chowla.Part17b.fintypeAdjoinRoot P (monic_of_ne_zero hIrr.ne_zero)) x)
  else 1

theorem abs_dilQuadSign (P M_v d_i u_i : (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
    |dilQuadSign P M_v d_i u_i x| = 1 := by
  unfold dilQuadSign; split_ifs
  · exact Char2Chowla.Part2.abs_signZ2 _
  · simp

/-- Any 3 shifts `δ₁, δ₂, δ₃` annihilate `dilQuadSign P M_v d_i u_i` identically to `1`. -/
theorem deltaList_three_dilQuadSign_eq_one (P M_v d_i u_i : (ZMod 2)[X])
    (δ₁ δ₂ δ₃ x : (ZMod 2)[X] × (ZMod 2)[X]) :
    deltaList [δ₁, δ₂, δ₃] (dilQuadSign P M_v d_i u_i) x = 1 := by
  rw [deltaList_eq_prod_bits]
  unfold dilQuadSign
  split_ifs with hIrr
  · have hP : P.Monic := monic_of_ne_zero hIrr.ne_zero
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
    rw [Char2Chowla.Part17f.prod_signZ2]
    unfold dilQuadPhaseAux
    rw [← map_sum (Char2Chowla.Part17b.trE P hP)]
    have hshift : ∀ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        bitShiftSum [δ₁, δ₂, δ₃] ε =
          (if ε 0 then δ₁ else 0) + (if ε 1 then δ₂ else 0) + (if ε 2 then δ₃ else 0) := fun ε => by
      unfold bitShiftSum; change (∑ i : Fin 3, if ε i then [δ₁, δ₂, δ₃][i] else 0) = _
      rw [Fin.sum_univ_three]; rfl
    have hsum0 : (∑ ε : Fin ([δ₁, δ₂, δ₃].length) → Bool,
        dilQuadTerm (Char2Chowla.Part17b.dLocal P M_v)
          (AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) / Char2Chowla.Part17b.etaLocal P d_i)
          (poleCoord P (x + bitShiftSum [δ₁, δ₂, δ₃] ε) + Char2Chowla.Part17b.etaLocal P u_i)
          (AdjoinRoot.mk P (x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 +
            AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i) +
            Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P M_v)) = 0 := by
      change (∑ ε : Fin 3 → Bool, _) = 0
      have hterm : ∀ ε : Fin 3 → Bool,
          dilQuadTerm (Char2Chowla.Part17b.dLocal P M_v)
            (AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) / Char2Chowla.Part17b.etaLocal P d_i)
            (poleCoord P (x + bitShiftSum [δ₁, δ₂, δ₃] ε) + Char2Chowla.Part17b.etaLocal P u_i)
            (AdjoinRoot.mk P (x + bitShiftSum [δ₁, δ₂, δ₃] ε).2 +
              AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i) +
              Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P M_v) =
          dilQuadTerm (Char2Chowla.Part17b.dLocal P M_v)
            (AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) / Char2Chowla.Part17b.etaLocal P d_i)
            ((poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) +
              (if ε 0 then poleCoord P δ₁ else 0) + (if ε 1 then poleCoord P δ₂ else 0) +
              (if ε 2 then poleCoord P δ₃ else 0))
            ((AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i) +
              Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P M_v) +
              (if ε 0 then AdjoinRoot.mk P δ₁.2 else 0) + (if ε 1 then AdjoinRoot.mk P δ₂.2 else 0) +
              (if ε 2 then AdjoinRoot.mk P δ₃.2 else 0)) := fun ε => by
        rw [hshift ε]
        have hp_ite : ∀ (b : Bool) (d : (ZMod 2)[X] × (ZMod 2)[X]),
            poleCoord P (if b then d else 0) = if b then poleCoord P d else 0 := fun b d => by
          cases b <;> simp [poleCoord]
        have hs_ite : ∀ (b : Bool) (d : (ZMod 2)[X] × (ZMod 2)[X]),
            AdjoinRoot.mk P (if b then d else (0 : (ZMod 2)[X] × (ZMod 2)[X])).2 =
              if b then AdjoinRoot.mk P d.2 else 0 := fun b d => by cases b <;> simp
        congr 1
        · rw [poleCoord_add, poleCoord_add, poleCoord_add, hp_ite, hp_ite, hp_ite]; ring
        · simp only [Prod.snd_add, map_add, hs_ite]; ring
      simp_rw [hterm]
      exact sum_bits3_dilQuadTerm_eq_zero _ _ _ _ _ _ _ _ _ _
    rw [hsum0, map_zero, Char2Chowla.Part2.signZ2_zero]
  · simp

/-- Single-factor dilated local character `chiMultiP M_i {0} P (splitPair ((frobNormMap x + u_i) /ₘ d_i))`. -/
noncomputable def chiDilSingleP (M_i d_i u_i P : (ZMod 2)[X])
    (x : (ZMod 2)[X] × (ZMod 2)[X]) : ℤ :=
  chiMultiP M_i {0} P (splitPair ((frobNormMap x + u_i) /ₘ d_i))

/-- **Quadratic-Dilation Gauge Invariance Theorem (Single Factor)**:
for irreducible `P ∤ d_i` with `P ∣ M_i`, whenever `d_i` is monic and `d_i ∣ frobNormMap x + u_i`:
`chiDilSingleP M_i d_i u_i P x = chiMultiP (d_i * M_i) {u_i} P x * dilQuadSign P (d_i * M_i) d_i u_i x`. -/
theorem chiDilSingleP_eq_undilated_mul_quad {P M_i d_i u_i : (ZMod 2)[X]}
    (hIrr : Irreducible P) (hdm : d_i.Monic) (hPnd : ¬ (P ∣ d_i)) (hPM : P ∣ M_i)
    {x : (ZMod 2)[X] × (ZMod 2)[X]} (hdvd : d_i ∣ frobNormMap x + u_i) :
    chiDilSingleP M_i d_i u_i P x =
      chiMultiP (d_i * M_i) {u_i} P x * dilQuadSign P (d_i * M_i) d_i u_i x := by
  have hP : P.Monic := monic_of_ne_zero hIrr.ne_zero
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  set A_i := (frobNormMap x + u_i) /ₘ d_i
  have hmul_eq : d_i * A_i = frobNormMap x + u_i := by
    have hdiv := Polynomial.modByMonic_add_div (frobNormMap x + u_i) d_i
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdvd, zero_add] at hdiv
  set δ := Char2Chowla.Part17b.etaLocal P d_i
  have hδ0 : δ ≠ 0 := fun h0 => hPnd (AdjoinRoot.mk_eq_zero.mp (by
    dsimp only [δ] at h0
    rw [← Char2Chowla.Part17b.etaLocal_sq P d_i, h0, zero_pow (by decide)]))
  have hpc_Ai : poleCoord P (splitPair A_i) = (poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) / δ := by
    rw [eq_div_iff hδ0]
    have hsq : (poleCoord P (splitPair A_i) * δ) ^ 2 = (poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) ^ 2 := by
      rw [mul_pow, poleCoord_sq, frobNormMap_splitPair, Char2Chowla.Part17b.etaLocal_sq,
        CharTwo.add_sq, poleCoord_sq, Char2Chowla.Part17b.etaLocal_sq, ← map_mul, ← map_add, mul_comm, hmul_eq]
    have h0 : (poleCoord P (splitPair A_i) * δ + (poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i)) ^ 2 = 0 := by
      rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
    exact (Char2Chowla.Part17b.add_eq_zero_iff_eq _ _).mp (eq_zero_of_pow_eq_zero h0)
  have hpole_iff : poleCoord P (splitPair A_i) ∈ poleSet P {0} ↔ poleCoord P x ∈ poleSet P {u_i} := by
    simp only [poleSet, Finset.image_singleton, Finset.mem_singleton, hpc_Ai]
    have heta0 : Char2Chowla.Part17b.etaLocal P 0 = 0 := by simp [Char2Chowla.Part17b.etaLocal, Char2Chowla.Part5.split0, Char2Chowla.Part5.split1]
    rw [heta0, div_eq_zero_iff, or_iff_left hδ0, Char2Chowla.Part17b.add_eq_zero_iff_eq]
  unfold chiDilSingleP chiMultiP dilQuadSign
  rw [dite_eq_left hIrr, dite_eq_left hIrr, dite_eq_left hIrr]
  unfold chiMultiPaux
  by_cases hp : poleCoord P x ∈ poleSet P {u_i}
  · rw [ite_eq_left (hpole_iff.mpr hp), ite_eq_left hp, zero_mul]
  · rw [ite_eq_right (fun h => hp (hpole_iff.mp h)), ite_eq_right hp, Finset.sum_singleton, Finset.sum_singleton,
      ← Char2Chowla.Part2.signZ2_add]
    congr 1
    have hz0 : poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i ≠ 0 := fun h0 =>
      hp (by simp only [poleSet, Finset.image_singleton, Finset.mem_singleton]; exact (Char2Chowla.Part17b.add_eq_zero_iff_eq _ _).mp h0)
    have hDM : Char2Chowla.Part17b.dLocal P (d_i * M_i) = δ * Char2Chowla.Part17b.dLocal P M_i :=
      dLocal_mul_of_dvd hPM
    have hsp1 : Char2Chowla.Part5.split0 d_i * Char2Chowla.Part5.split1 A_i +
        Char2Chowla.Part5.split1 d_i * Char2Chowla.Part5.split0 A_i = x.2 + Char2Chowla.Part5.split1 u_i := by
      rw [← split1_mul_zmod2, hmul_eq]
      have h1 := congrArg Prod.snd (splitPair_add (frobNormMap x) u_i)
      rw [splitPair_frobNormMap] at h1; exact h1
    have hbi : AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i) =
        (AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i)) / δ +
        (AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) / δ ^ 2) * (poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) := by
      have h1 : AdjoinRoot.mk P (Char2Chowla.Part5.split0 d_i) * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i) +
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) * AdjoinRoot.mk P (Char2Chowla.Part5.split0 A_i) =
          AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i) := by
        simpa only [map_add, map_mul] using congrArg (AdjoinRoot.mk P) hsp1
      have h2e : (2 : AdjoinRoot P) = 0 := by simpa using CharP.cast_eq_zero (AdjoinRoot P) 2
      have hai : AdjoinRoot.mk P (Char2Chowla.Part5.split0 A_i) =
          (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i) +
          (poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) / δ := by
        have h2 : AdjoinRoot.mk P (Char2Chowla.Part5.split0 A_i) +
            (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i) =
            (poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) / δ := hpc_Ai
        linear_combination h2 - (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i) * h2e
      have hδeq : δ = AdjoinRoot.mk P (Char2Chowla.Part5.split0 d_i) +
          (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) := rfl
      have hlin : δ * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i) =
          AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i) +
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) * ((poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) / δ) := by
        rw [hai] at h1
        linear_combination h1 + hδeq * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i) -
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) * ((poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) / δ) * h2e
      have hlin2 : δ ^ 2 * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i) =
          δ * (AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i)) +
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) * (poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) := by
        calc δ ^ 2 * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i)
            = δ * (δ * AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i)) := by ring
          _ = δ * (AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i)) +
              AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) * (δ * ((poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i) / δ)) := by
              rw [hlin]; ring
          _ = _ := by rw [mul_div_cancel₀ _ hδ0]
      field_simp [hδ0]; linear_combination hlin2
    unfold Char2Chowla.Part17c.localPhiSimple dilQuadPhaseAux
    rw [← map_add (Char2Chowla.Part17b.trE P hP)]
    congr 1
    set D := Char2Chowla.Part17b.dLocal P (d_i * M_i)
    set z := poleCoord P x + Char2Chowla.Part17b.etaLocal P u_i
    set Y := AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (Char2Chowla.Part5.split1 u_i) + Char2Chowla.Part17b.sigmaRoot P * D
    set α := AdjoinRoot.mk P (Char2Chowla.Part5.split1 d_i) / δ
    have hsp00 : Char2Chowla.Part5.split0 (0 : (ZMod 2)[X]) = 0 := by simp [Char2Chowla.Part5.split0]
    have hsp10 : Char2Chowla.Part5.split1 (0 : (ZMod 2)[X]) = 0 := by simp [Char2Chowla.Part5.split1]
    have hnum_eq : AdjoinRoot.mk P ((splitPair A_i).2 + Char2Chowla.Part5.split1 0) +
        Char2Chowla.Part17b.sigmaRoot P * Char2Chowla.Part17b.dLocal P M_i = (Y + α * z) / δ := by
      change AdjoinRoot.mk P (Char2Chowla.Part5.split1 A_i + Char2Chowla.Part5.split1 0) + _ = _
      rw [hsp10, add_zero, hbi, show Char2Chowla.Part17b.dLocal P M_i = D / δ from by rw [hDM, mul_div_cancel_left₀ _ hδ0]]
      dsimp only [Y, α, z]; field_simp [hδ0]; ring
    have hden_eq : (Char2Chowla.Part17b.dLocal P M_i) ^ 2 *
        (AdjoinRoot.mk P ((splitPair A_i).1 + Char2Chowla.Part5.split0 0) +
          (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P ((splitPair A_i).2 + Char2Chowla.Part5.split1 0)) =
        D ^ 2 * z / δ ^ 3 := by
      rw [hsp00, hsp10, add_zero, add_zero]
      have hpc' : AdjoinRoot.mk P (splitPair A_i).1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P (splitPair A_i).2 = z / δ := hpc_Ai
      rw [hpc', show Char2Chowla.Part17b.dLocal P M_i = D / δ from by rw [hDM, mul_div_cancel_left₀ _ hδ0]]
      field_simp [hδ0]
    have hrhs_eq : (AdjoinRoot.mk P (x.2 + Char2Chowla.Part5.split1 u_i) + Char2Chowla.Part17b.sigmaRoot P * D) ^ 3 /
        (D ^ 2 * (AdjoinRoot.mk P (x.1 + Char2Chowla.Part5.split0 u_i) +
          (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P (x.2 + Char2Chowla.Part5.split1 u_i))) =
        Y ^ 3 / (D ^ 2 * z) := by
      have h1 : AdjoinRoot.mk P (x.2 + Char2Chowla.Part5.split1 u_i) + Char2Chowla.Part17b.sigmaRoot P * D = Y := by
        dsimp only [Y]; rw [map_add]
      have h2 : AdjoinRoot.mk P (x.1 + Char2Chowla.Part5.split0 u_i) +
          (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P (x.2 + Char2Chowla.Part5.split1 u_i) = z := by
        dsimp only [z]; unfold poleCoord Char2Chowla.Part17b.etaLocal; simp only [map_add]; ring
      rw [h1, h2]
    rw [hnum_eq, hden_eq, hrhs_eq, ← char2_cube_expand_div D α z Y hz0]
    field_simp [hδ0]

/-! ## §3. Shared-Prime 3-Step Annihilation & `subgroupAP_R` Periodicity -/

/-- If `P ∣ D`, `¬ (P ∣ d_i)`, `d_i ∣ D`, `P ∣ M_i`, and `¬ (P ∣ A_i(x₀))`, then ANY 3 shifts in
`GAP α β D` annihilate `chiDilSingleP M_i d_i u_i P` identically to `1`. -/
theorem deltaList_three_chiDilSingleP_shared_eq_one {α β : ℕ} {D P M_i d_i u_i : (ZMod 2)[X]}
    (hIrr : Irreducible P) (hdm : d_i.Monic) (hdD : d_i ∣ D) (hPD : P ∣ D) (hPnd : ¬ (P ∣ d_i))
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) (hx0 : d_i ∣ frobNormMap x₀ + u_i)
    (hnp : ¬ (P ∣ (frobNormMap x₀ + u_i) /ₘ d_i))
    (d₁ d₂ d₃ g : GAP α β D) :
    deltaList [d₁, d₂, d₃] (fun y : GAP α β D => chiDilSingleP M_i d_i u_i P (x₀ + gboxVal y.1)) g = 1 := by
  have hPpr : Prime P := irreducible_iff_prime_zmod2.mp hIrr
  obtain ⟨c_i, hc_i⟩ := hdD
  have hPc : P ∣ c_i := (hPpr.dvd_or_dvd (hc_i ▸ hPD)).resolve_left hPnd
  have hquot_add : ∀ y : GAP α β D, (frobNormMap (x₀ + gboxVal y.1) + u_i) /ₘ d_i =
      (frobNormMap x₀ + u_i) /ₘ d_i + frobNormMap (gboxVal y.1) /ₘ d_i := fun y => by
    rw [frobNormMap_add]
    have h1 := Polynomial.modByMonic_add_div (frobNormMap x₀ + u_i) d_i
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hx0, zero_add] at h1
    have hy_dvd : d_i ∣ frobNormMap (gboxVal y.1) := dvd_trans ⟨c_i, hc_i⟩ y.2
    have h2 := Polynomial.modByMonic_add_div (frobNormMap (gboxVal y.1)) d_i
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hy_dvd, zero_add] at h2
    have hsum : frobNormMap x₀ + frobNormMap (gboxVal y.1) + u_i =
        d_i * ((frobNormMap x₀ + u_i) /ₘ d_i + frobNormMap (gboxVal y.1) /ₘ d_i) := by
      rw [mul_add, h1, h2]; ring
    rw [hsum, Polynomial.mul_divByMonic_cancel_left _ hdm]
  have hP_gap : ∀ y : GAP α β D, P ∣ frobNormMap (gboxVal y.1) /ₘ d_i := fun y => by
    obtain ⟨w, hw⟩ := y.2
    have hmul : frobNormMap (gboxVal y.1) = d_i * (c_i * w) := by rw [hw, hc_i]; ring
    rw [hmul, Polynomial.mul_divByMonic_cancel_left _ hdm]
    exact dvd_mul_of_dvd_left hPc w
  let qmap : GAP α β D → (ZMod 2)[X] × (ZMod 2)[X] := fun y =>
    splitPair (frobNormMap (gboxVal y.1) /ₘ d_i)
  have hqmap_add : ∀ y z : GAP α β D, qmap (y + z) = qmap y + qmap z := fun y z => by
    dsimp only [qmap]; rw [← splitPair_add]; congr 1
    have hy : d_i ∣ frobNormMap (gboxVal y.1) := dvd_trans ⟨c_i, hc_i⟩ y.2
    have hz : d_i ∣ frobNormMap (gboxVal z.1) := dvd_trans ⟨c_i, hc_i⟩ z.2
    have h1 := Polynomial.modByMonic_add_div (frobNormMap (gboxVal y.1)) d_i
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hy, zero_add] at h1
    have h2 := Polynomial.modByMonic_add_div (frobNormMap (gboxVal z.1)) d_i
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hz, zero_add] at h2
    have hsum : frobNormMap (gboxVal (y + z).1) = d_i * (frobNormMap (gboxVal y.1) /ₘ d_i + frobNormMap (gboxVal z.1) /ₘ d_i) := by
      change frobNormMap (gboxVal (y.1 + z.1)) = _
      rw [gboxVal_add, frobNormMap_add, mul_add, h1, h2]
    rw [hsum, Polynomial.mul_divByMonic_cancel_left _ hdm]
  have hfun_eq : ∀ y : GAP α β D, chiDilSingleP M_i d_i u_i P (x₀ + gboxVal y.1) =
      chiMultiP M_i {0} P (splitPair ((frobNormMap x₀ + u_i) /ₘ d_i) + qmap y) := fun y => by
    unfold chiDilSingleP; rw [hquot_add y, splitPair_add]
  have hdl : ∀ (l : List (GAP α β D)) (y : GAP α β D),
      deltaList l (fun z : GAP α β D => chiDilSingleP M_i d_i u_i P (x₀ + gboxVal z.1)) y =
      deltaList (l.map qmap) (chiMultiP M_i {0} P) (splitPair ((frobNormMap x₀ + u_i) /ₘ d_i) + qmap y) := by
    intro l; induction l with
    | nil => intro y; exact hfun_eq y
    | cons d rest ih =>
      intro y; simp only [List.map_cons, deltaList_cons]
      have h1 : deltaOne d (fun z : GAP α β D => chiDilSingleP M_i d_i u_i P (x₀ + gboxVal z.1)) =
          fun z : GAP α β D => deltaOne (qmap d) (chiMultiP M_i {0} P) (splitPair ((frobNormMap x₀ + u_i) /ₘ d_i) + qmap z) := by
        ext z; unfold deltaOne; dsimp only; rw [hfun_eq, hfun_eq, hqmap_add, ← add_assoc]
      rw [h1]
      have h2 : ∀ (m : List (GAP α β D)) (f : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ) (z : GAP α β D),
          deltaList m (fun w : GAP α β D => f (splitPair ((frobNormMap x₀ + u_i) /ₘ d_i) + qmap w)) z =
          deltaList (m.map qmap) f (splitPair ((frobNormMap x₀ + u_i) /ₘ d_i) + qmap z) := fun m => by
        induction m with
        | nil => intro f z; rfl
        | cons a ms ihm =>
          intro f z; simp only [List.map_cons, deltaList_cons]
          have ha : deltaOne a (fun w : GAP α β D => f (splitPair ((frobNormMap x₀ + u_i) /ₘ d_i) + qmap w)) =
              fun w : GAP α β D => deltaOne (qmap a) f (splitPair ((frobNormMap x₀ + u_i) /ₘ d_i) + qmap w) := by
            ext w; unfold deltaOne; dsimp only; rw [hqmap_add, ← add_assoc]
          rw [ha]; exact ihm (deltaOne (qmap a) f) z
      exact h2 rest (deltaOne (qmap d) (chiMultiP M_i {0} P)) y
  rw [hdl [d₁, d₂, d₃] g]
  simp only [List.map_cons, List.map_nil]
  rw [lem_3step_cubic_annihilation_local_plain hIrr
    (by dsimp only [qmap]; rw [frobNormMap_splitPair]; exact hP_gap d₁)
    (by dsimp only [qmap]; rw [frobNormMap_splitPair]; exact hP_gap d₂)
    (by dsimp only [qmap]; rw [frobNormMap_splitPair]; exact hP_gap d₃)]
  rw [ite_eq_left]
  intro u hu; rw [Finset.mem_singleton.mp hu, add_zero, frobNormMap_add, frobNormMap_splitPair]
  dsimp only [qmap]; rw [frobNormMap_splitPair]
  intro hPdvd
  have hsum : (frobNormMap x₀ + u_i) /ₘ d_i = ((frobNormMap x₀ + u_i) /ₘ d_i + frobNormMap (gboxVal g.1) /ₘ d_i) +
      frobNormMap (gboxVal g.1) /ₘ d_i := by
    rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
  exact hnp (hsum ▸ dvd_add hPdvd (hP_gap g))

private theorem dvd_of_forall_mult_le_b1 {A B : (ZMod 2)[X]} (hA : A.Monic) (hB : B ≠ 0)
    (h : ∀ P : (ZMod 2)[X], Prime P → mult A P ≤ mult B P) : A ∣ B := by
  rw [eq_prod_irredSupp hA.ne_zero]
  have hprod : ∀ s : Finset (ZMod 2)[X], (∀ P ∈ s, Prime P) →
      (∀ P ∈ s, P ^ mult A P ∣ B) → (∏ P ∈ s, P ^ mult A P) ∣ B := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert P t hPt ih =>
      intro hprs hall; rw [Finset.prod_insert hPt]
      have hPpr := hprs P (Finset.mem_insert_self _ _)
      have hcop : IsCoprime (P ^ mult A P) (∏ Q ∈ t, Q ^ mult A Q) :=
        IsCoprime.prod_right (fun Q hQt => (hPpr.irreducible.coprime_iff_not_dvd.mpr
          (fun hd => hPt (prime_dvd_prime_eq hPpr (hprs Q (Finset.mem_insert_of_mem hQt)) hd ▸ hQt))).pow)
      exact hcop.mul_dvd (hall P (Finset.mem_insert_self _ _))
        (ih (fun Q hQ => hprs Q (Finset.mem_insert_of_mem hQ))
          (fun Q hQ => hall Q (Finset.mem_insert_of_mem hQ)))
  refine hprod _ (fun P hP => prime_of_mem_irredSupp hP) (fun P hP => ?_)
  have hPpr := prime_of_mem_irredSupp hP
  exact (pow_dvd_iff_mult_le hPpr hB _).mpr (h P hPpr)

/-- Periodicity of `chiSingleHcan M_i 0 (splitPair (A_i(g)))` under `subgroupAP_R α β D R`. -/
theorem chiSingleHcan_dil_periodic {α β : ℕ} {D R d_i M_i u_i : (ZMod 2)[X]}
    (hdm : d_i.Monic) (hdD : d_i ∣ D) (hRm : R.Monic)
    (hsqfR : sqfullPart (d_i * M_i) ∣ R)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) (hx0 : d_i ∣ frobNormMap x₀ + u_i)
    (g y : GAP α β D) (hy : y ∈ subgroupAP_R α β D R) :
    chiSingleHcan M_i 0 (splitPair ((frobNormMap (x₀ + gboxVal (g + y).1) + u_i) /ₘ d_i)) =
      chiSingleHcan M_i 0 (splitPair ((frobNormMap (x₀ + gboxVal g.1) + u_i) /ₘ d_i)) := by
  set H := sqfullPart M_i
  have hHm : H.Monic := monic_of_ne_zero (sqfullPart_ne_zero M_i)
  have hR2 : R ^ 2 ∣ frobNormMap (gboxVal y.1) :=
    (sq_dvd_frobNorm_iff R (gboxVal y.1).1 (gboxVal y.1).2).mpr hy
  have hy_dvd : d_i ∣ frobNormMap (gboxVal y.1) := dvd_trans hdD y.2
  have hH2_dvd : H ^ 2 ∣ frobNormMap (gboxVal y.1) /ₘ d_i := by
    by_cases h0 : frobNormMap (gboxVal y.1) /ₘ d_i = 0
    · rw [h0]; exact dvd_zero _
    · have hne_y : frobNormMap (gboxVal y.1) ≠ 0 := fun hz => h0 (by rw [hz, Polynomial.zero_divByMonic])
      have hfac : frobNormMap (gboxVal y.1) = d_i * (frobNormMap (gboxVal y.1) /ₘ d_i) := by
        have hdiv := Polynomial.modByMonic_add_div (frobNormMap (gboxVal y.1)) d_i
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hy_dvd, zero_add] at hdiv
        exact hdiv.symm
      refine dvd_of_forall_mult_le_b1 (hHm.pow 2) h0 (fun P hP => ?_)
      by_cases hPH : P ∣ H
      · have hM0 : M_i ≠ 0 := by
          intro hm0; dsimp only [H] at hPH; rw [hm0] at hPH
          have : sqfullPart (0 : (ZMod 2)[X]) = 1 := by simp [sqfullPart, irredSupp]
          rw [this] at hPH; exact hP.not_isUnit (isUnit_of_dvd_one hPH)
        have hMP : 2 ≤ mult M_i P := by
          have hPmem : P ∈ (irredSupp M_i).filter (fun Q => mult M_i Q ≠ 1) := by
            dsimp only [H] at hPH; rw [sqfullPart_eq_prod_filter] at hPH
            obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod hP hPH
            have hQpr := prime_of_mem_irredSupp (Finset.mem_filter.mp hQ).1
            have hPQ1 : P ∣ Q := hP.dvd_of_dvd_pow hPQ
            rwa [prime_dvd_prime_eq hP hQpr hPQ1]
          have hpos := mult_pos_of_mem_irredSupp (Finset.mem_filter.mp hPmem).1
          have hne1 := (Finset.mem_filter.mp hPmem).2; omega
        have hHM : mult H P = mult M_i P := by
          have hle1 : mult H P ≤ mult M_i P := (pow_dvd_iff_mult_le hP hM0 _).mp
            (dvd_trans ((pow_dvd_iff_mult_le hP hHm.ne_zero _).mpr le_rfl)
              ⟨sqfreePart M_i, (eq_sqfreePart_mul_sqfullPart hM0).trans (mul_comm _ _)⟩)
          have hPmem : P ∈ (irredSupp M_i).filter (fun Q => mult M_i Q ≠ 1) :=
            Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult M_i P; omega)), by omega⟩
          have hle2 : mult M_i P ≤ mult H P := (pow_dvd_iff_mult_le hP hHm.ne_zero _).mp
            (by dsimp only [H]; rw [sqfullPart_eq_prod_filter]; exact Finset.dvd_prod_of_mem _ hPmem)
          omega
        have hMvP : mult (d_i * M_i) P = mult d_i P + mult M_i P := mult_mul hdm.ne_zero hM0 P
        have hPsqf : P ^ (mult d_i P + mult M_i P) ∣ sqfullPart (d_i * M_i) := by
          rw [sqfullPart_eq_prod_filter, ← hMvP]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
            ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult (d_i * M_i) P; omega)), by omega⟩)
        have hRP : mult d_i P + mult M_i P ≤ mult R P :=
          (pow_dvd_iff_mult_le hP hRm.ne_zero _).mp (dvd_trans hPsqf hsqfR)
        have hR2P : 2 * mult R P ≤ mult (frobNormMap (gboxVal y.1)) P := by
          have h1 : mult (R ^ 2) P = 2 * mult R P := by rw [sq, mult_mul hRm.ne_zero hRm.ne_zero]; ring
          exact (pow_dvd_iff_mult_le hP hne_y _).mp (dvd_trans ((pow_dvd_iff_mult_le hP (pow_ne_zero 2 hRm.ne_zero) _).mpr (le_of_eq h1.symm)) hR2)
        have hH2P : mult (H ^ 2) P = 2 * mult H P := by rw [sq, mult_mul hHm.ne_zero hHm.ne_zero]; ring
        have hfacP : mult (frobNormMap (gboxVal y.1)) P = mult d_i P + mult (frobNormMap (gboxVal y.1) /ₘ d_i) P := by
          conv_lhs => rw [hfac]
          exact mult_mul hdm.ne_zero h0 P
        omega
      · have h0H : mult (H ^ 2) P = 0 := by
          rw [sq, mult_mul hHm.ne_zero hHm.ne_zero]
          have : mult H P = 0 := by
            by_contra hne; exact hPH ((dvd_iff_mult_pos hP hHm.ne_zero).mpr (Nat.pos_of_ne_zero hne))
          omega
        omega
  set G1 := (frobNormMap (x₀ + gboxVal g.1) + u_i) /ₘ d_i
  set G2 := (frobNormMap (x₀ + gboxVal (g + y).1) + u_i) /ₘ d_i
  have hdiff : G2 - G1 = frobNormMap (gboxVal y.1) /ₘ d_i := by
    have h1 := Polynomial.modByMonic_add_div (frobNormMap (x₀ + gboxVal g.1) + u_i) d_i
    have hg_d : d_i ∣ frobNormMap (x₀ + gboxVal g.1) + u_i := by
      rw [frobNormMap_add, show frobNormMap x₀ + frobNormMap (gboxVal g.1) + u_i =
        (frobNormMap x₀ + u_i) + frobNormMap (gboxVal g.1) by ring]
      exact dvd_add hx0 (dvd_trans hdD g.2)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hg_d, zero_add] at h1
    have h2 := Polynomial.modByMonic_add_div (frobNormMap (x₀ + gboxVal (g + y).1) + u_i) d_i
    have hgy_d : d_i ∣ frobNormMap (x₀ + gboxVal (g + y).1) + u_i := by
      rw [frobNormMap_add, show frobNormMap x₀ + frobNormMap (gboxVal (g + y).1) + u_i =
        (frobNormMap x₀ + u_i) + frobNormMap (gboxVal (g + y).1) by ring]
      exact dvd_add hx0 (dvd_trans hdD (g + y).2)
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hgy_d, zero_add] at h2
    have h3 := Polynomial.modByMonic_add_div (frobNormMap (gboxVal y.1)) d_i
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hy_dvd, zero_add] at h3
    apply mul_left_cancel₀ hdm.ne_zero
    rw [mul_sub, h1, h2, h3]
    change (frobNormMap (x₀ + gboxVal (g.1 + y.1)) + u_i) - (frobNormMap (x₀ + gboxVal g.1) + u_i) = _
    rw [gboxVal_add, frobNormMap_add, frobNormMap_add, frobNormMap_add]; ring
  have hHsq : H ^ 2 ∣ G2 - G1 := hdiff ▸ hH2_dvd
  have hcop_iff : IsCoprime G2 H ↔ IsCoprime G1 H :=
    Char2Chowla.Part17f.isCoprime_of_dvd_sub (dvd_trans ⟨H, by ring⟩ hHsq)
  unfold chiSingleHcan; dsimp only
  rw [frobNormMap_splitPair, frobNormMap_splitPair, add_zero, add_zero]
  by_cases hc : IsCoprime G1 H
  · have hc' : IsCoprime G2 H := hcop_iff.mpr hc
    rw [ite_eq_left hc', ite_eq_left hc]
    have hWdiff : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H G2 - Char2Chowla.Part17f.invHsq H G1 := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hc.pow_right (n := 2)) ?_
      have heq : G1 * (Char2Chowla.Part17f.invHsq H G2 - Char2Chowla.Part17f.invHsq H G1) =
          (G2 * Char2Chowla.Part17f.invHsq H G2 - 1) - (G1 * Char2Chowla.Part17f.invHsq H G1 - 1) -
          (G2 - G1) * Char2Chowla.Part17f.invHsq H G2 := by ring
      rw [heq]; exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec hc') (Char2Chowla.Part17f.invHsq_spec hc))
        (dvd_mul_of_dvd_left hHsq _)
    exact congrArg Char2Chowla.Part2.signZ2 (Char2Chowla.Part17c.phiH_congr hHsq hWdiff)
  · rw [ite_eq_right (fun h => hc (hcop_iff.mp h)), ite_eq_right hc]

/-- Periodicity of `chiDilSingleP M_i d_i u_i P` under `subgroupAP_R α β D R` whenever
either `P ∣ d_i` (with `sqfullPart (d_i * M_i) ∣ R`) or `P ∣ R` with `¬ (P ∣ d_i)`. -/
theorem chiDilSingleP_periodic {α β : ℕ} {D R d_i M_i u_i P : (ZMod 2)[X]}
    (hdm : d_i.Monic) (hdD : d_i ∣ D) (hRm : R.Monic) (hM0 : M_i ≠ 0)
    (hP : P ∈ irredSupp (sqfreePart M_i))
    (hsqfR : sqfullPart (d_i * M_i) ∣ R) (hPR : P ∣ d_i ∨ P ∣ R)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) (hx0 : d_i ∣ frobNormMap x₀ + u_i)
    (g y : GAP α β D) (hy : y ∈ subgroupAP_R α β D R) :
    chiDilSingleP M_i d_i u_i P (x₀ + gboxVal (g + y).1) =
      chiDilSingleP M_i d_i u_i P (x₀ + gboxVal g.1) := by
  have hPpr := prime_of_mem_irredSupp hP
  have hPm : P.Monic := monic_of_ne_zero hPpr.ne_zero
  have hPM1 : mult M_i P = 1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP).2
  have hR2 : R ^ 2 ∣ frobNormMap (gboxVal y.1) :=
    (sq_dvd_frobNorm_iff R (gboxVal y.1).1 (gboxVal y.1).2).mpr hy
  have hy_dvd : d_i ∣ frobNormMap (gboxVal y.1) := dvd_trans hdD y.2
  have hP2_dvd : P ^ 2 ∣ frobNormMap (gboxVal y.1) /ₘ d_i := by
    by_cases h0 : frobNormMap (gboxVal y.1) /ₘ d_i = 0
    · rw [h0]; exact dvd_zero _
    · have hne_y : frobNormMap (gboxVal y.1) ≠ 0 := fun hz => h0 (by rw [hz, Polynomial.zero_divByMonic])
      have hfac : frobNormMap (gboxVal y.1) = d_i * (frobNormMap (gboxVal y.1) /ₘ d_i) := by
        have hdiv := Polynomial.modByMonic_add_div (frobNormMap (gboxVal y.1)) d_i
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hy_dvd, zero_add] at hdiv
        exact hdiv.symm
      have hR2P : 2 * mult R P ≤ mult (frobNormMap (gboxVal y.1)) P := by
        have h1 : mult (R ^ 2) P = 2 * mult R P := by rw [sq, mult_mul hRm.ne_zero hRm.ne_zero]; ring
        exact (pow_dvd_iff_mult_le hPpr hne_y _).mp (dvd_trans ((pow_dvd_iff_mult_le hPpr (pow_ne_zero 2 hRm.ne_zero) _).mpr (le_of_eq h1.symm)) hR2)
      have hfacP : mult (frobNormMap (gboxVal y.1)) P = mult d_i P + mult (frobNormMap (gboxVal y.1) /ₘ d_i) P := by
        conv_lhs => rw [hfac]
        exact mult_mul hdm.ne_zero h0 P
      have hRP : mult d_i P + 1 ≤ mult R P := by
        rcases hPR with hPd | hPR'
        · have hdp : 1 ≤ mult d_i P := (dvd_iff_mult_pos hPpr hdm.ne_zero).mp hPd
          have hMvP : mult (d_i * M_i) P = mult d_i P + 1 := by rw [mult_mul hdm.ne_zero hM0, hPM1]
          have hPsqf : P ^ (mult d_i P + 1) ∣ sqfullPart (d_i * M_i) := by
            rw [sqfullPart_eq_prod_filter, ← hMvP]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
              ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult (d_i * M_i) P; omega)), by omega⟩)
          exact (pow_dvd_iff_mult_le hPpr hRm.ne_zero _).mp (dvd_trans hPsqf hsqfR)
        · by_cases hPd : P ∣ d_i
          · have hdp : 1 ≤ mult d_i P := (dvd_iff_mult_pos hPpr hdm.ne_zero).mp hPd
            have hMvP : mult (d_i * M_i) P = mult d_i P + 1 := by rw [mult_mul hdm.ne_zero hM0, hPM1]
            have hPsqf : P ^ (mult d_i P + 1) ∣ sqfullPart (d_i * M_i) := by
              rw [sqfullPart_eq_prod_filter, ← hMvP]
              exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
                ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult (d_i * M_i) P; omega)), by omega⟩)
            exact (pow_dvd_iff_mult_le hPpr hRm.ne_zero _).mp (dvd_trans hPsqf hsqfR)
          · have hd0 : mult d_i P = 0 := by
              by_contra hne; exact hPd ((dvd_iff_mult_pos hPpr hdm.ne_zero).mpr (Nat.pos_of_ne_zero hne))
            have hr1 : 1 ≤ mult R P := (dvd_iff_mult_pos hPpr hRm.ne_zero).mp hPR'
            omega
      exact (pow_dvd_iff_mult_le hPpr h0 2).mpr (by omega)
  have hdiff : (frobNormMap (x₀ + gboxVal (g + y).1) + u_i) /ₘ d_i =
      (frobNormMap (x₀ + gboxVal g.1) + u_i) /ₘ d_i + frobNormMap (gboxVal y.1) /ₘ d_i := by
    have hg_d : d_i ∣ frobNormMap (x₀ + gboxVal g.1) + u_i := by
      rw [frobNormMap_add, show frobNormMap x₀ + frobNormMap (gboxVal g.1) + u_i =
        (frobNormMap x₀ + u_i) + frobNormMap (gboxVal g.1) by ring]
      exact dvd_add hx0 (dvd_trans hdD g.2)
    have h1 := Polynomial.modByMonic_add_div (frobNormMap (x₀ + gboxVal g.1) + u_i) d_i
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hg_d, zero_add] at h1
    have h3 := Polynomial.modByMonic_add_div (frobNormMap (gboxVal y.1)) d_i
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hy_dvd, zero_add] at h3
    have hsum : frobNormMap (x₀ + gboxVal (g + y).1) + u_i =
        d_i * ((frobNormMap (x₀ + gboxVal g.1) + u_i) /ₘ d_i + frobNormMap (gboxVal y.1) /ₘ d_i) := by
      change frobNormMap (x₀ + gboxVal (g.1 + y.1)) + u_i = _
      rw [gboxVal_add, frobNormMap_add, frobNormMap_add, mul_add, h1, h3, frobNormMap_add]; ring
    rw [hsum, Polynomial.mul_divByMonic_cancel_left _ hdm]
  unfold chiDilSingleP
  rw [hdiff, splitPair_add, chiMultiP_modByMonic, chiMultiP_modByMonic M_i {0} P (splitPair _)]
  obtain ⟨w, hw⟩ := hP2_dvd
  have hPsp : P ∣ (splitPair (frobNormMap (gboxVal y.1) /ₘ d_i)).1 ∧
      P ∣ (splitPair (frobNormMap (gboxVal y.1) /ₘ d_i)).2 := by
    rw [← sq_dvd_frobNorm_iff, show (splitPair _).1 ^ 2 + Polynomial.X * (splitPair _).2 ^ 2 =
      frobNormMap (splitPair (frobNormMap (gboxVal y.1) /ₘ d_i)) from rfl, frobNormMap_splitPair]
    exact ⟨w, hw⟩
  simp only [Prod.fst_add, Prod.snd_add, Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hPsp.1,
    (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hPsp.2, add_zero]

/-! ## §4. Dilated Multi-Fibre CRT Split on `GAP α β D` -/

private theorem prod_deltaList_three_eq_one {G ι : Type*} [AddCommMonoid G] (s : Finset ι)
    (f : ι → G → ℤ) (hf : ∀ i ∈ s, ∀ d₁ d₂ d₃ g, deltaList [d₁, d₂, d₃] (f i) g = 1)
    (d₁ d₂ d₃ g : G) : deltaList [d₁, d₂, d₃] (fun y => ∏ i ∈ s, f i y) g = 1 := by
  rw [deltaList_finset_prod]
  exact Finset.prod_eq_one (fun i hi => hf i hi d₁ d₂ d₃ g)

private theorem abs_finset_prod_eq_one_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| = 1) : |∏ i ∈ s, f i| = 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_eq_one hf

private theorem abs_finset_prod_le_one_int {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hf).trans_eq Finset.prod_const_one

private theorem chiProd_mul_cop {Mof : (ZMod 2)[X] → (ZMod 2)[X]}
    {Uof : (ZMod 2)[X] → Finset (ZMod 2)[X]} {A B : (ZMod 2)[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : (ZMod 2)[X] × (ZMod 2)[X]) :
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
      have hAB := (dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mpr (mult_pos_of_mem_irredSupp hP)
      rcases hPr.dvd_or_dvd hAB with h1 | h2
      · exact Or.inl (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hA).mp h1)))
      · exact Or.inr (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hB).mp h2)))
    · rintro (hPA | hPB)
      · have hPr := prime_of_mem_irredSupp hPA
        have h1 := (dvd_iff_mult_pos hPr hA).mpr (mult_pos_of_mem_irredSupp hPA)
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mp (dvd_mul_of_dvd_left h1 B)))
      · have hPr := prime_of_mem_irredSupp hPB
        have h2 := (dvd_iff_mult_pos hPr hB).mpr (mult_pos_of_mem_irredSupp hPB)
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mp (dvd_mul_of_dvd_right h2 A)))
  rw [hun, Finset.prod_union hdisj]

private theorem list_prod_monic_loc {Bs : List (ZMod 2)[X]} (h : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih => exact (h B List.mem_cons_self).mul (ih (fun Q hQ => h Q (List.mem_cons_of_mem B hQ)))

private theorem list_prod_isCoprime_loc {Bs : List (ZMod 2)[X]} {M : (ZMod 2)[X]}
    (h : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih => exact (h B List.mem_cons_self).mul_left (ih (fun Q hQ => h Q (List.mem_cons_of_mem B hQ)))

private theorem chiProd_list_prod_loc (Mof : (ZMod 2)[X] → (ZMod 2)[X])
    (Uof : (ZMod 2)[X] → Finset (ZMod 2)[X]) (x : (ZMod 2)[X] × (ZMod 2)[X])
    {Bs : List (ZMod 2)[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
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
    have hrestm := list_prod_monic_loc (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_loc (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProd_mul_cop hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

private theorem mem_irredSupp_sqfree_iff_of_not_dvd {d_i M_i P : (ZMod 2)[X]}
    (hdm : d_i.Monic) (hM0 : M_i ≠ 0) (hPnd : ¬ (P ∣ d_i)) :
    P ∈ irredSupp (sqfreePart M_i) ↔ P ∈ irredSupp (sqfreePart (d_i * M_i)) := by
  constructor <;> intro hP
  · have hPpr := prime_of_mem_irredSupp hP
    have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP).2
    have hd0 : mult d_i P = 0 := by
      by_contra hne; exact hPnd ((dvd_iff_mult_pos hPpr hdm.ne_zero).mpr (Nat.pos_of_ne_zero hne))
    have hmv1 : mult (d_i * M_i) P = 1 := by rw [mult_mul hdm.ne_zero hM0, hd0, zero_add, hm1]
    exact Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult (d_i * M_i) P; omega)), hmv1⟩
  · have hPpr := prime_of_mem_irredSupp hP
    have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP).2
    have hd0 : mult d_i P = 0 := by
      by_contra hne; exact hPnd ((dvd_iff_mult_pos hPpr hdm.ne_zero).mpr (Nat.pos_of_ne_zero hne))
    have hmv1 : mult M_i P = 1 := by
      have := mult_mul hdm.ne_zero hM0 (P := P); omega
    exact Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult M_i P; omega)), hmv1⟩

private noncomputable def dilatedS_sh {L : ℕ} (h d : Fin L → (ZMod 2)[X]) (F₁ R Bshared : (ZMod 2)[X])
    (i : Fin L) : Finset (ZMod 2)[X] :=
  (irredSupp (sqfreePart ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i))).filter
    (fun P => ¬ (P ∣ d i ∨ P ∣ R) ∧ P ∣ Bshared)

private noncomputable def dilatedS_cop {L : ℕ} (h d : Fin L → (ZMod 2)[X]) (F₁ R Bshared : (ZMod 2)[X])
    (i : Fin L) : Finset (ZMod 2)[X] :=
  (irredSupp (sqfreePart ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i))).filter
    (fun P => ¬ (P ∣ d i ∨ P ∣ R) ∧ ¬ (P ∣ Bshared))

private noncomputable def dilatedPsi {L m_box : ℕ} (h d : Fin L → (ZMod 2)[X]) (F₁ R Bshared : (ZMod 2)[X])
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) (g : GAP ((m_box + 1) / 2) (m_box / 2) (tupleLcm d)) : ℤ :=
  (∏ i : Fin L, ∏ P ∈ dilatedS_sh h d F₁ R Bshared i,
    chiDilSingleP ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) (d i) (Char2Chowla.Part5.split0 (h i)) P (x₀ + gboxVal g.1)) *
  (∏ i : Fin L, ∏ P ∈ dilatedS_cop h d F₁ R Bshared i,
    dilQuadSign P (F₁ + Char2Chowla.Part5.split1 (h i)) (d i) (Char2Chowla.Part5.split0 (h i)) (x₀ + gboxVal g.1))

private theorem dilated_crt_psi_props {L m_box j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hd : ∀ i, (d i).Monic) {F₁ : (ZMod 2)[X]}
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (hx0_dvd : ∀ i, d i ∣ frobNormMap x₀ + Char2Chowla.Part5.split0 (h i))
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁ m_box j₀)
    (hnopole : ∀ i : Fin L, ∀ P ∈ irredSupp (sqfreePart ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i)),
      P ∣ Sp.Bshared → ¬ (P ∣ (frobNormMap x₀ + Char2Chowla.Part5.split0 (h i)) /ₘ d i)) :
    (∀ g, |dilatedPsi (m_box := m_box) h d F₁ Sp.R Sp.Bshared x₀ g| = 1) ∧
    (∀ d₁ d₂ d₃ g, deltaList [d₁, d₂, d₃] (dilatedPsi (m_box := m_box) h d F₁ Sp.R Sp.Bshared x₀) g = 1) := by
  let D := tupleLcm d; let α := (m_box + 1) / 2; let β := m_box / 2
  let M_i : Fin L → (ZMod 2)[X] := fun i => (F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i
  let u_i : Fin L → (ZMod 2)[X] := fun i => Char2Chowla.Part5.split0 (h i)
  let v_i : Fin L → (ZMod 2)[X] := fun i => Char2Chowla.Part5.split1 (h i)
  let S_sh := dilatedS_sh h d F₁ Sp.R Sp.Bshared
  let S_cop := dilatedS_cop h d F₁ Sp.R Sp.Bshared
  have hψ_sh_abs : ∀ (g : GAP α β D) (i : Fin L), ∀ P ∈ S_sh i,
      |chiDilSingleP (M_i i) (d i) (u_i i) P (x₀ + gboxVal g.1)| = 1 := by
    intro g i P hP
    have hm := Finset.mem_filter.mp hP
    have hPpr := prime_of_mem_irredSupp hm.1
    have hIrr := irreducible_iff_prime_zmod2.mpr hPpr
    have hPnd : ¬ (P ∣ d i) := fun h' => hm.2.1 (Or.inl h')
    have hPD : P ∣ D := dvd_trans hm.2.2 Sp.hBsh_dvd
    have hnp := hnopole i P hm.1 hm.2.2
    obtain ⟨c_i, hc_i⟩ := dvd_tupleLcm hd i
    have hPc : P ∣ c_i := (hPpr.dvd_or_dvd (hc_i ▸ hPD)).resolve_left hPnd
    have hnp_g : ¬ (P ∣ (frobNormMap (x₀ + gboxVal g.1) + u_i i) /ₘ d i) := by
      have hquot : (frobNormMap (x₀ + gboxVal g.1) + u_i i) /ₘ d i =
          (frobNormMap x₀ + u_i i) /ₘ d i + frobNormMap (gboxVal g.1) /ₘ d i := by
        rw [frobNormMap_add]
        have h1 := Polynomial.modByMonic_add_div (frobNormMap x₀ + u_i i) (d i)
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (hx0_dvd i), zero_add] at h1
        have h2 := Polynomial.modByMonic_add_div (frobNormMap (gboxVal g.1)) (d i)
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (dvd_trans ⟨c_i, hc_i⟩ g.2), zero_add] at h2
        have hsum : frobNormMap x₀ + frobNormMap (gboxVal g.1) + u_i i =
            d i * ((frobNormMap x₀ + u_i i) /ₘ d i + frobNormMap (gboxVal g.1) /ₘ d i) := by
          rw [mul_add, h1, h2]; ring
        rw [hsum, Polynomial.mul_divByMonic_cancel_left _ (hd i)]
      have hPg : P ∣ frobNormMap (gboxVal g.1) /ₘ d i := by
        obtain ⟨w, hw⟩ := g.2
        have hDfac : D = d i * c_i := hc_i
        rw [show frobNormMap (gboxVal g.1) = d i * (c_i * w) by rw [hw, hDfac]; ring,
          Polynomial.mul_divByMonic_cancel_left _ (hd i)]
        exact dvd_mul_of_dvd_left hPc w
      rw [hquot]; intro hd'; apply hnp
      have hsum : (frobNormMap x₀ + u_i i) /ₘ d i =
          ((frobNormMap x₀ + u_i i) /ₘ d i + frobNormMap (gboxVal g.1) /ₘ d i) + frobNormMap (gboxVal g.1) /ₘ d i := by
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact hsum ▸ dvd_add hd' hPg
    unfold chiDilSingleP chiMultiP; rw [dite_eq_left hIrr]; unfold chiMultiPaux
    have hPmon := monic_of_ne_zero hIrr.ne_zero
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPmon
    have hnot : poleCoord P (splitPair ((frobNormMap (x₀ + gboxVal g.1) + u_i i) /ₘ d i)) ∉ poleSet P {0} := by
      rw [poleCoord_mem_poleSet_iff]; push Not; intro u hu
      rw [Finset.mem_singleton.mp hu, add_zero, frobNormMap_splitPair]; exact hnp_g
    rw [ite_eq_right hnot]; exact Char2Chowla.Part2.abs_signZ2 _
  refine ⟨fun g => ?_, fun d₁ d₂ d₃ g => ?_⟩
  · unfold dilatedPsi; rw [abs_mul]
    rw [abs_finset_prod_eq_one_int Finset.univ _ (fun i _ => abs_finset_prod_eq_one_int (S_sh i) _ (fun P hP => hψ_sh_abs g i P hP)),
      abs_finset_prod_eq_one_int Finset.univ _ (fun i _ => abs_finset_prod_eq_one_int (S_cop i) _ (fun P _ => abs_dilQuadSign P (F₁ + v_i i) (d i) (u_i i) _)),
      mul_one]
  · unfold dilatedPsi; rw [deltaList_mul]
    have h1 : deltaList [d₁, d₂, d₃] (fun y => ∏ i : Fin L, ∏ P ∈ S_sh i, chiDilSingleP (M_i i) (d i) (u_i i) P (x₀ + gboxVal y.1)) g = 1 :=
      prod_deltaList_three_eq_one Finset.univ _ (fun i _ a₁ a₂ a₃ y =>
        prod_deltaList_three_eq_one (S_sh i) _ (fun P hP b₁ b₂ b₃ z => by
          have hm := Finset.mem_filter.mp hP
          exact deltaList_three_chiDilSingleP_shared_eq_one
            (irreducible_iff_prime_zmod2.mpr (prime_of_mem_irredSupp hm.1)) (hd i) (dvd_tupleLcm hd i)
            (dvd_trans hm.2.2 Sp.hBsh_dvd) (fun h' => hm.2.1 (Or.inl h')) x₀ (hx0_dvd i) (hnopole i P hm.1 hm.2.2) b₁ b₂ b₃ z) a₁ a₂ a₃ y) d₁ d₂ d₃ g
    have hgen : ∀ (m : List (GAP α β D)) (f : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ) (w' : GAP α β D),
        deltaList m (fun z' : GAP α β D => f (x₀ + gboxVal z'.1)) w' =
        deltaList (m.map (fun q => gboxVal q.1)) f (x₀ + gboxVal w'.1) := fun m => by
      induction m with
      | nil => intro f w'; rfl
      | cons b ms ihm =>
        intro f w'; simp only [List.map_cons, deltaList_cons]
        have hb : deltaOne b (fun z' : GAP α β D => f (x₀ + gboxVal z'.1)) =
            fun z' : GAP α β D => deltaOne (gboxVal b.1) f (x₀ + gboxVal z'.1) := by
          ext z'; unfold deltaOne; dsimp only; rw [show (z' + b).1 = z'.1 + b.1 from rfl, gboxVal_add, ← add_assoc]
        rw [hb]; exact ihm (deltaOne (gboxVal b.1) f) w'
    have h2 : deltaList [d₁, d₂, d₃] (fun y => ∏ i : Fin L, ∏ P ∈ S_cop i, dilQuadSign P (F₁ + v_i i) (d i) (u_i i) (x₀ + gboxVal y.1)) g = 1 :=
      prod_deltaList_three_eq_one Finset.univ _ (fun i _ a₁ a₂ a₃ y =>
        prod_deltaList_three_eq_one (S_cop i) _ (fun P _ b₁ b₂ b₃ z => by
          rw [hgen [b₁, b₂, b₃] (dilQuadSign P (F₁ + v_i i) (d i) (u_i i)) z]
          simp only [List.map_cons, List.map_nil]
          exact deltaList_three_dilQuadSign_eq_one P (F₁ + v_i i) (d i) (u_i i) _ _ _ _) a₁ a₂ a₃ y) d₁ d₂ d₃ g
    rw [h1, h2, mul_one]

/-- Canonical fibre shift `v ∈ fibreShifts h` associated to a prime `P`. -/
noncomputable def dilatedVOf {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if hex : ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v)) then Classical.choose hex else 0

private theorem dilated_crt_local_props {L m_box j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hd : ∀ i, (d i).Monic) {F₁ : (ZMod 2)[X]}
    (hF1_dvd : ∀ i, d i ∣ F₁ + Char2Chowla.Part5.split1 (h i))
    (hMi_pos : ∀ i, ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      1 ≤ ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree)
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁ m_box j₀) :
    ∀ P ∈ irredSupp (Sp.Bs.prod * Sp.Qstar),
      P ∣ (F₁ + dilatedVOf h F₁ P) ∧ ¬ (P ^ 2 ∣ (F₁ + dilatedVOf h F₁ P)) ∧
      1 ≤ (uShiftsAt h (dilatedVOf h F₁ P)).card ∧ (uShiftsAt h (dilatedVOf h F₁ P)).card ≤ L ∧
      ∀ u₁ ∈ uShiftsAt h (dilatedVOf h F₁ P), ∀ u₂ ∈ uShiftsAt h (dilatedVOf h F₁ P), u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂) := by
  intro P hP
  have hBsm : Sp.Bs.prod.Monic := list_prod_monic_loc Sp.hBs_mon
  have hcop_BQ_R : IsCoprime (Sp.Bs.prod * Sp.Qstar) Sp.R :=
    (list_prod_isCoprime_loc Sp.hBsR).mul_left Sp.hQR
  have hMi_fac : ∀ i : Fin L, d i * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) =
      F₁ + Char2Chowla.Part5.split1 (h i) := fun i => by
    have hdiv := Polynomial.modByMonic_add_div (F₁ + Char2Chowla.Part5.split1 (h i)) (d i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (hF1_dvd i), zero_add] at hdiv
  have hM_mon : ∀ v ∈ fibreShifts h, (F₁ + v).Monic := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [← hMi_fac i]; exact (hd i).mul (hMi_pos i).1
  have hPpr := prime_of_mem_irredSupp hP
  have hPBQ : P ∣ Sp.Bs.prod * Sp.Qstar := (dvd_iff_mult_pos hPpr (hBsm.mul Sp.hQmon).ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
  have hPsub : P ∈ irredSupp ((Sp.Bshared :: Sp.Bs).prod * Sp.Qstar) := by
    have hd' : P ∣ (Sp.Bshared :: Sp.Bs).prod * Sp.Qstar := by
      rw [List.prod_cons, mul_assoc]; exact dvd_mul_of_dvd_right hPBQ _
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      ((dvd_iff_mult_pos hPpr ((Sp.hBsh_m.mul hBsm).mul Sp.hQmon).ne_zero).mp hd'))
  have hex := Sp.hsub P hPsub
  have hspec := Classical.choose_spec hex
  have hv_eq : dilatedVOf h F₁ P = Classical.choose hex := by unfold dilatedVOf; exact dite_eq_left hex
  have hPnb : ¬ (P ∣ badShiftPoly h) := fun hbad =>
    hPpr.not_isUnit (hcop_BQ_R.isUnit_of_dvd' hPBQ (dvd_trans hbad Sp.hbadR))
  have hM0 := (hM_mon (dilatedVOf h F₁ P) (hv_eq ▸ hspec.1)).ne_zero
  have hP1 : P ∣ F₁ + dilatedVOf h F₁ P := (dvd_iff_mult_pos hPpr hM0).mpr
    (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (hv_eq ▸ hspec.2)).1)
  have hP2 : ¬ (P ^ 2 ∣ F₁ + dilatedVOf h F₁ P) := fun h2 => by
    have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (hv_eq ▸ hspec.2)).2
    have hm2 := (pow_dvd_iff_mult_le hPpr hM0 2).mp h2; omega
  refine ⟨hP1, hP2, uShiftsAt_card_pos (hv_eq ▸ hspec.1), uShiftsAt_card_le h _, fun u₁ hu₁ u₂ hu₂ hne hd' =>
    hPnb (dvd_trans hd' (dvd_badShiftPoly_of_ne_uShift (hv_eq ▸ hspec.1) hu₁ hu₂ hne))⟩

private theorem dilated_crt_coprime_tail {L m_box j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (d i).Monic) {F₁ : (ZMod 2)[X]}
    (hF1_dvd : ∀ i, d i ∣ F₁ + Char2Chowla.Part5.split1 (h i))
    (hMi_pos : ∀ i, ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      1 ≤ ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree)
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁ m_box j₀)
    (y : (ZMod 2)[X] × (ZMod 2)[X]) :
    (∏ i : Fin L, ∏ P ∈ dilatedS_cop h d F₁ Sp.R Sp.Bshared i,
        chiMultiP (F₁ + Char2Chowla.Part5.split1 (h i)) {Char2Chowla.Part5.split0 (h i)} P y) =
      (Sp.Bs.map (fun B => chiProd (fun P => F₁ + dilatedVOf h F₁ P) (fun P => uShiftsAt h (dilatedVOf h F₁ P)) B y)).prod *
        chiProd (fun P => F₁ + dilatedVOf h F₁ P) (fun P => uShiftsAt h (dilatedVOf h F₁ P)) Sp.Qstar y := by
  let vOf := dilatedVOf h F₁
  let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + vOf P
  let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (vOf P)
  let M_i : Fin L → (ZMod 2)[X] := fun i => (F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i
  let S_cop := dilatedS_cop h d F₁ Sp.R Sp.Bshared
  let D := tupleLcm d
  let v_i : Fin L → (ZMod 2)[X] := fun i => Char2Chowla.Part5.split1 (h i)
  let u_i : Fin L → (ZMod 2)[X] := fun i => Char2Chowla.Part5.split0 (h i)
  have hBsm : Sp.Bs.prod.Monic := list_prod_monic_loc Sp.hBs_mon
  have hcop_BQ_R : IsCoprime (Sp.Bs.prod * Sp.Qstar) Sp.R :=
    (list_prod_isCoprime_loc Sp.hBsR).mul_left Sp.hQR
  have hcop_BQ_D : IsCoprime (Sp.Bs.prod * Sp.Qstar) D :=
    (list_prod_isCoprime_loc Sp.hBsQfn).mul_left Sp.hQQfn.symm
  have hMi_fac : ∀ i : Fin L, d i * M_i i = F₁ + v_i i := fun i => by
    have hdiv := Polynomial.modByMonic_add_div (F₁ + v_i i) (d i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (hF1_dvd i), zero_add] at hdiv
  have hM_mon : ∀ v ∈ fibreShifts h, (F₁ + v).Monic := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [← hMi_fac i]; exact (hd i).mul (hMi_pos i).1
  have hS_cop_eq : ∀ i : Fin L, S_cop i =
      (irredSupp (sqfreePart (F₁ + v_i i))).filter (fun P => ¬ (P ∣ Sp.R) ∧ ¬ (P ∣ Sp.Bshared)) := fun i => by
    ext P; simp only [S_cop, dilatedS_cop, Finset.mem_filter]; constructor
    · rintro ⟨hPM, hnot, hnbsh⟩
      exact ⟨by rw [← hMi_fac i]; exact (mem_irredSupp_sqfree_iff_of_not_dvd (hd i) (hMi_pos i).1.ne_zero (fun h' => hnot (Or.inl h'))).mp hPM,
        fun h' => hnot (Or.inr h'), hnbsh⟩
    · rintro ⟨hPF, hPnR, hnbsh⟩
      have hPpr := prime_of_mem_irredSupp hPF
      have hPnd : ¬ (P ∣ d i) := fun hPd => by
        rcases Sp.hcover (v_i i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) P hPF with hPR | hPB | hPQ
        · exact hPnR hPR
        · rw [List.prod_cons] at hPB
          rcases hPpr.dvd_or_dvd hPB with hsh | hBs
          · exact hnbsh hsh
          · exact hPpr.not_isUnit (hcop_BQ_D.isUnit_of_dvd' (dvd_mul_of_dvd_left hBs _) (dvd_trans hPd (dvd_tupleLcm hd i)))
        · exact hPpr.not_isUnit (hcop_BQ_D.isUnit_of_dvd' (dvd_mul_of_dvd_right hPQ _) (dvd_trans hPd (dvd_tupleLcm hd i)))
      exact ⟨(mem_irredSupp_sqfree_iff_of_not_dvd (hd i) (hMi_pos i).1.ne_zero hPnd).mpr (by rw [hMi_fac i]; exact hPF),
        fun h' => h'.elim hPnd hPnR, hnbsh⟩
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin L)), v_i i ∈ fibreShifts h :=
    fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  have hfib : ∀ v ∈ fibreShifts h,
      (∏ i ∈ Finset.univ.filter (fun i => v_i i = v), ∏ P ∈ S_cop i, chiMultiP (F₁ + v_i i) {u_i i} P y) =
      ∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ Sp.R) ∧ ¬ (P ∣ Sp.Bshared)),
        chiMultiP (F₁ + v) (uShiftsAt h v) P y := fun v hv => by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i => v_i i = v),
        (∏ P ∈ S_cop i, chiMultiP (F₁ + v_i i) {u_i i} P y) =
        ∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ Sp.R) ∧ ¬ (P ∣ Sp.Bshared)),
          chiMultiP (F₁ + v) {u_i i} P y := fun i hi => by
      have hveq : v_i i = v := (Finset.mem_filter.mp hi).2; rw [hS_cop_eq i, hveq]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_comm]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [← prod_chiMultiP_singleton (F₁ + v) (Finset.card_pos.mp (uShiftsAt_card_pos hv))]
    unfold uShiftsAt; symm; refine Finset.prod_image (fun i hi j hj heq => ?_)
    exact hinj (by rw [Char2Chowla.Part5.frobenius_split_exists (h i),
      Char2Chowla.Part5.frobenius_split_exists (h j), heq, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2])
  rw [Finset.prod_congr rfl hfib]
  have hdisj : ∀ v₁ ∈ fibreShifts h, ∀ v₂ ∈ fibreShifts h, v₁ ≠ v₂ →
      Disjoint ((irredSupp (sqfreePart (F₁ + v₁))).filter (fun P => ¬ (P ∣ Sp.R) ∧ ¬ (P ∣ Sp.Bshared)))
               ((irredSupp (sqfreePart (F₁ + v₂))).filter (fun P => ¬ (P ∣ Sp.R) ∧ ¬ (P ∣ Sp.Bshared))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hPpr := prime_of_mem_irredSupp (Finset.mem_filter.mp h1).1
    have hd1 : P ∣ F₁ + v₁ := (dvd_iff_mult_pos hPpr (hM_mon v₁ hv₁).ne_zero).mpr
      (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp h1).1).1)
    have hd2 : P ∣ F₁ + v₂ := (dvd_iff_mult_pos hPpr (hM_mon v₂ hv₂).ne_zero).mpr
      (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp h2).1).1)
    have hsum : v₁ + v₂ = (F₁ + v₁) + (F₁ + v₂) := by linear_combination -F₁ * Char2Chowla.Part17d.two_eq_zero_poly
    exact (Finset.mem_filter.mp h1).2.1 (dvd_trans (dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_badShiftPoly_of_ne_fibre hv₁ hv₂ hne)) Sp.hbadR)
  have hun_eq : (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ Sp.R) ∧ ¬ (P ∣ Sp.Bshared))) =
      irredSupp (Sp.Bs.prod * Sp.Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]; constructor
    · rintro ⟨v, hv, hPF, hPnR, hnbsh⟩
      have hPpr := prime_of_mem_irredSupp hPF
      rcases Sp.hcover v hv P hPF with hPR | hPB | hPQ
      · exact absurd hPR hPnR
      · rw [List.prod_cons] at hPB
        rcases hPpr.dvd_or_dvd hPB with hsh | hBs
        · exact absurd hsh hnbsh
        · exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPpr (hBsm.mul Sp.hQmon).ne_zero).mp (dvd_mul_of_dvd_left hBs _)))
      · exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPpr (hBsm.mul Sp.hQmon).ne_zero).mp (dvd_mul_of_dvd_right hPQ _)))
    · intro hP
      have hPpr := prime_of_mem_irredSupp hP
      have hPBQ : P ∣ Sp.Bs.prod * Sp.Qstar := (dvd_iff_mult_pos hPpr (hBsm.mul Sp.hQmon).ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
      have hPsub : P ∈ irredSupp ((Sp.Bshared :: Sp.Bs).prod * Sp.Qstar) := by
        have hd' : P ∣ (Sp.Bshared :: Sp.Bs).prod * Sp.Qstar := by rw [List.prod_cons, mul_assoc]; exact dvd_mul_of_dvd_right hPBQ _
        exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPpr ((Sp.hBsh_m.mul hBsm).mul Sp.hQmon).ne_zero).mp hd'))
      obtain ⟨v, hv, hPF⟩ := Sp.hsub P hPsub
      exact ⟨v, hv, hPF, fun hPR => hPpr.not_isUnit (hcop_BQ_R.isUnit_of_dvd' hPBQ hPR),
        fun hsh => hPpr.not_isUnit (hcop_BQ_D.isUnit_of_dvd' hPBQ (dvd_trans hsh Sp.hBsh_dvd))⟩
  have hv_eq : ∀ v ∈ fibreShifts h, ∀ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ Sp.R) ∧ ¬ (P ∣ Sp.Bshared)),
      vOf P = v := fun v hv P hP => by
    have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + w)) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    rw [show vOf P = Classical.choose hex by dsimp only [vOf]; unfold dilatedVOf; exact dite_eq_left hex]
    by_contra hne; have hPpr := prime_of_mem_irredSupp hm.1
    have hd1 : P ∣ F₁ + Classical.choose hex := (dvd_iff_mult_pos hPpr (hM_mon _ hspec.1).ne_zero).mpr
      (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hspec.2).1)
    have hd2 : P ∣ F₁ + v := (dvd_iff_mult_pos hPpr (hM_mon v hv).ne_zero).mpr
      (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hm.1).1)
    have hsum : Classical.choose hex + v = (F₁ + Classical.choose hex) + (F₁ + v) := by
      linear_combination -F₁ * Char2Chowla.Part17d.two_eq_zero_poly
    exact hm.2.1 (dvd_trans (dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_badShiftPoly_of_ne_fibre hspec.1 hv hne)) Sp.hbadR)
  have hprod_bi : (∏ v ∈ fibreShifts h, ∏ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => ¬ (P ∣ Sp.R) ∧ ¬ (P ∣ Sp.Bshared)),
      chiMultiP (F₁ + v) (uShiftsAt h v) P y) =
      ∏ P ∈ irredSupp (Sp.Bs.prod * Sp.Qstar), chiMultiP (Mof P) (Uof P) P y := by
    rw [← hun_eq, Finset.prod_biUnion (fun v₁ hv₁ v₂ hv₂ hne => hdisj v₁ hv₁ v₂ hv₂ hne)]
    exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
      dsimp only [Mof, Uof]; rw [hv_eq v hv P hP]))
  rw [hprod_bi]
  change chiProd Mof Uof (Sp.Bs.prod * Sp.Qstar) y = _
  rw [chiProd_mul_cop hBsm.ne_zero Sp.hQmon.ne_zero (list_prod_isCoprime_loc Sp.hBsQ),
    chiProd_list_prod_loc Mof Uof y Sp.hBs_mon Sp.hBs_pw]

private noncomputable def dilatedS_bad {L : ℕ} (h d : Fin L → (ZMod 2)[X]) (F₁ R : (ZMod 2)[X]) (i : Fin L) :
    Finset (ZMod 2)[X] :=
  (irredSupp (sqfreePart ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i))).filter (fun P => P ∣ d i ∨ P ∣ R)

private noncomputable def dilatedFR {L m_box : ℕ} (h d : Fin L → (ZMod 2)[X]) (F₁ R : (ZMod 2)[X])
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) (g : GAP ((m_box + 1) / 2) (m_box / 2) (tupleLcm d)) : ℤ :=
  ∏ i : Fin L,
    chiSingleHcan ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) 0
      (splitPair ((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i)) *
    ∏ P ∈ dilatedS_bad h d F₁ R i,
      chiDilSingleP ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) (d i) (Char2Chowla.Part5.split0 (h i)) P (x₀ + gboxVal g.1)

private theorem dilated_crt_pointwise_factor {L m_box j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (d i).Monic)
    {F₁ : (ZMod 2)[X]} (hF1_dvd : ∀ i, d i ∣ F₁ + Char2Chowla.Part5.split1 (h i))
    (hMi_pos : ∀ i, ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      1 ≤ ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (hx0_dvd : ∀ i, d i ∣ frobNormMap x₀ + Char2Chowla.Part5.split0 (h i))
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁ m_box j₀)
    (εof : Fin L → ℤ)
    (hsingle : ∀ (g : GAP ((m_box + 1) / 2) (m_box / 2) (tupleLcm d)) (i : Fin L),
      let M_i := (F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i
      let A_i := (frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i
      Char2Chowla.Part5.muZMod2 (A_i ^ 2 + Polynomial.X * M_i ^ 2) =
        εof i * chiSingleHcan M_i 0 (splitPair A_i) *
          ∏ P ∈ irredSupp (sqfreePart M_i), chiDilSingleP M_i (d i) (Char2Chowla.Part5.split0 (h i)) P (x₀ + gboxVal g.1))
    (g : GAP ((m_box + 1) / 2) (m_box / 2) (tupleLcm d)) :
    (∏ i : Fin L, Char2Chowla.Part5.muZMod2
      (((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
        Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2)) =
      (∏ i : Fin L, εof i) * dilatedFR (m_box := m_box) h d F₁ Sp.R x₀ g *
        dilatedPsi (m_box := m_box) h d F₁ Sp.R Sp.Bshared x₀ g *
        (Sp.Bs.map (fun B => chiProd (fun P => F₁ + dilatedVOf h F₁ P) (fun P => uShiftsAt h (dilatedVOf h F₁ P)) B (x₀ + gboxVal g.1))).prod *
        chiProd (fun P => F₁ + dilatedVOf h F₁ P) (fun P => uShiftsAt h (dilatedVOf h F₁ P)) Sp.Qstar (x₀ + gboxVal g.1) := by
  have hMi_fac : ∀ i : Fin L, d i * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) =
      F₁ + Char2Chowla.Part5.split1 (h i) := fun i => by
    have hdiv := Polynomial.modByMonic_add_div (F₁ + Char2Chowla.Part5.split1 (h i)) (d i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (hF1_dvd i), zero_add] at hdiv
  have hsingle_split : ∀ i : Fin L,
      Char2Chowla.Part5.muZMod2 (((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
        Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2) =
        εof i * (chiSingleHcan ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) 0
            (splitPair ((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i)) *
          ∏ P ∈ dilatedS_bad h d F₁ Sp.R i,
            chiDilSingleP ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) (d i) (Char2Chowla.Part5.split0 (h i)) P (x₀ + gboxVal g.1)) *
        (∏ P ∈ dilatedS_sh h d F₁ Sp.R Sp.Bshared i,
            chiDilSingleP ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) (d i) (Char2Chowla.Part5.split0 (h i)) P (x₀ + gboxVal g.1)) *
        (∏ P ∈ dilatedS_cop h d F₁ Sp.R Sp.Bshared i,
            dilQuadSign P (F₁ + Char2Chowla.Part5.split1 (h i)) (d i) (Char2Chowla.Part5.split0 (h i)) (x₀ + gboxVal g.1)) *
        (∏ P ∈ dilatedS_cop h d F₁ Sp.R Sp.Bshared i,
            chiMultiP (F₁ + Char2Chowla.Part5.split1 (h i)) {Char2Chowla.Part5.split0 (h i)} P (x₀ + gboxVal g.1)) := fun i => by
    rw [hsingle g i]
    set Mi := (F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i
    set ui := Char2Chowla.Part5.split0 (h i)
    set vi := Char2Chowla.Part5.split1 (h i)
    have hpart1 : (∏ P ∈ irredSupp (sqfreePart Mi), chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1)) =
        (∏ P ∈ dilatedS_bad h d F₁ Sp.R i, chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1)) *
        (∏ P ∈ (irredSupp (sqfreePart Mi)).filter (fun P => ¬ (P ∣ d i ∨ P ∣ Sp.R)),
          chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1)) := by
      have hp := (Finset.prod_filter_mul_prod_filter_not (irredSupp (sqfreePart Mi))
        (fun P => P ∣ d i ∨ P ∣ Sp.R) (fun P => chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1))).symm
      have hbad_eq : (irredSupp (sqfreePart Mi)).filter (fun P => P ∣ d i ∨ P ∣ Sp.R) =
          dilatedS_bad h d F₁ Sp.R i := by
        ext P; simp only [dilatedS_bad, Mi, Finset.mem_filter]
      rw [hbad_eq] at hp; exact hp
    have hpart2 : (∏ P ∈ (irredSupp (sqfreePart Mi)).filter (fun P => ¬ (P ∣ d i ∨ P ∣ Sp.R)),
          chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1)) =
        (∏ P ∈ dilatedS_sh h d F₁ Sp.R Sp.Bshared i, chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1)) *
        (∏ P ∈ dilatedS_cop h d F₁ Sp.R Sp.Bshared i, chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1)) := by
      have hp := (Finset.prod_filter_mul_prod_filter_not
        ((irredSupp (sqfreePart Mi)).filter (fun P => ¬ (P ∣ d i ∨ P ∣ Sp.R)))
        (fun P => P ∣ Sp.Bshared) (fun P => chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1))).symm
      have hsh_eq : ((irredSupp (sqfreePart Mi)).filter (fun P => ¬ (P ∣ d i ∨ P ∣ Sp.R))).filter (fun P => P ∣ Sp.Bshared) =
          dilatedS_sh h d F₁ Sp.R Sp.Bshared i := by
        ext P; simp only [dilatedS_sh, Mi, Finset.mem_filter, and_assoc]
      have hcop_eq : ((irredSupp (sqfreePart Mi)).filter (fun P => ¬ (P ∣ d i ∨ P ∣ Sp.R))).filter (fun P => ¬ P ∣ Sp.Bshared) =
          dilatedS_cop h d F₁ Sp.R Sp.Bshared i := by
        ext P; simp only [dilatedS_cop, Mi, Finset.mem_filter, and_assoc]
      rw [hsh_eq, hcop_eq] at hp; exact hp
    have hcop_rew : (∏ P ∈ dilatedS_cop h d F₁ Sp.R Sp.Bshared i, chiDilSingleP Mi (d i) ui P (x₀ + gboxVal g.1)) =
        (∏ P ∈ dilatedS_cop h d F₁ Sp.R Sp.Bshared i, dilQuadSign P (F₁ + vi) (d i) ui (x₀ + gboxVal g.1)) *
        (∏ P ∈ dilatedS_cop h d F₁ Sp.R Sp.Bshared i, chiMultiP (F₁ + vi) {ui} P (x₀ + gboxVal g.1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have hm := Finset.mem_filter.mp (by simpa only [dilatedS_cop] using hP)
      have hPpr := prime_of_mem_irredSupp hm.1
      have hPM : P ∣ Mi := (dvd_iff_mult_pos hPpr (hMi_pos i).1.ne_zero).mpr
        (mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hm.1).1)
      have hgx : d i ∣ frobNormMap (x₀ + gboxVal g.1) + ui := by
        rw [frobNormMap_add, show frobNormMap x₀ + frobNormMap (gboxVal g.1) + ui =
          (frobNormMap x₀ + ui) + frobNormMap (gboxVal g.1) by ring]
        exact dvd_add (hx0_dvd i) (dvd_trans (dvd_tupleLcm hd i) g.2)
      rw [chiDilSingleP_eq_undilated_mul_quad (irreducible_iff_prime_zmod2.mpr hPpr) (hd i)
        (fun h' => hm.2.1 (Or.inl h')) hPM hgx, hMi_fac i, mul_comm]
    rw [hpart1, hpart2, hcop_rew]
    simp only [mul_assoc]
  simp_rw [hsingle_split]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    dilated_crt_coprime_tail hinj hd hF1_dvd hMi_pos Sp (x₀ + gboxVal g.1)]
  unfold dilatedFR dilatedPsi
  simp only [mul_assoc]

private theorem dilatedFR_props {L m_box j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hd : ∀ i, (d i).Monic)
    {F₁ : (ZMod 2)[X]} (hF1_dvd : ∀ i, d i ∣ F₁ + Char2Chowla.Part5.split1 (h i))
    (hMi_pos : ∀ i, ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      1 ≤ ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (hx0_dvd : ∀ i, d i ∣ frobNormMap x₀ + Char2Chowla.Part5.split0 (h i))
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁ m_box j₀) :
    (∀ g, |dilatedFR (m_box := m_box) h d F₁ Sp.R x₀ g| ≤ 1) ∧
    (∀ g y, y ∈ subgroupAP_R ((m_box + 1) / 2) (m_box / 2) (tupleLcm d) Sp.R →
      dilatedFR (m_box := m_box) h d F₁ Sp.R x₀ (g + y) = dilatedFR (m_box := m_box) h d F₁ Sp.R x₀ g) := by
  have hMi_fac : ∀ i : Fin L, d i * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) =
      F₁ + Char2Chowla.Part5.split1 (h i) := fun i => by
    have hdiv := Polynomial.modByMonic_add_div (F₁ + Char2Chowla.Part5.split1 (h i)) (d i)
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr (hF1_dvd i), zero_add] at hdiv
  refine ⟨fun g => ?_, fun g y hy => ?_⟩
  · unfold dilatedFR
    exact abs_finset_prod_le_one_int Finset.univ _ (fun i _ => by
      rw [abs_mul]
      have h1 := abs_chiSingleHcan_le_one ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) 0
        (splitPair ((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i))
      have h2 := abs_finset_prod_le_one_int (dilatedS_bad h d F₁ Sp.R i)
        (fun P => chiDilSingleP ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) (d i)
          (Char2Chowla.Part5.split0 (h i)) P (x₀ + gboxVal g.1))
        (fun P _ => abs_chiMultiP_le_one _ _ _ _)
      exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1))
  · unfold dilatedFR
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hsqf_i : sqfullPart (d i * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i)) ∣ Sp.R := by
      rw [hMi_fac i]; exact Sp.hsqfR (Char2Chowla.Part5.split1 (h i)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact congrArg₂ (· * ·)
      (chiSingleHcan_dil_periodic (hd i) (dvd_tupleLcm hd i) Sp.hRm hsqf_i x₀ (hx0_dvd i) g y hy)
      (Finset.prod_congr rfl (fun P hP => by
        have hm := Finset.mem_filter.mp (by simpa only [dilatedS_bad] using hP)
        exact chiDilSingleP_periodic (hd i) (dvd_tupleLcm hd i) Sp.hRm (hMi_pos i).1.ne_zero
          hm.1 hsqf_i hm.2 x₀ (hx0_dvd i) g y hy))

/-- **Dilated Multi-Fibre CRT Split on `GAP α β D`**:
on any pole-free AP coset `x₀ + GAP α β D`, factors the dilated Möbius product into
`ε * fR * ψ * (∏_{r} chiProd B_r) * chiProd Qstar`, where `fR` is `subgroupAP_R`-invariant
and `ψ` is annihilated identically to `1` by any 3 shifts in `GAP α β D`. -/
theorem dilated_multi_fibre_crt_split {L m_box j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (d i).Monic)
    {F₁ : (ZMod 2)[X]} (hF1_dvd : ∀ i, d i ∣ F₁ + Char2Chowla.Part5.split1 (h i))
    (hMi_pos : ∀ i, ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      1 ≤ ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (hx0_dvd : ∀ i, d i ∣ frobNormMap x₀ + Char2Chowla.Part5.split0 (h i))
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁ m_box j₀)
    (εof : Fin L → ℤ) (hε_abs : ∀ i, |εof i| = 1)
    (hsingle : ∀ (g : GAP ((m_box + 1) / 2) (m_box / 2) (tupleLcm d)) (i : Fin L),
      let M_i := (F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i
      let A_i := (frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i
      Char2Chowla.Part5.muZMod2 (A_i ^ 2 + Polynomial.X * M_i ^ 2) =
        εof i * chiSingleHcan M_i 0 (splitPair A_i) *
          ∏ P ∈ irredSupp (sqfreePart M_i), chiDilSingleP M_i (d i) (Char2Chowla.Part5.split0 (h i)) P (x₀ + gboxVal g.1))
    (hnopole : ∀ i : Fin L, ∀ P ∈ irredSupp (sqfreePart ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i)),
      P ∣ Sp.Bshared → ¬ (P ∣ (frobNormMap x₀ + Char2Chowla.Part5.split0 (h i)) /ₘ d i)) :
    let D := tupleLcm d
    let α := (m_box + 1) / 2
    let β := m_box / 2
    let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + dilatedVOf h F₁ P
    let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (dilatedVOf h F₁ P)
    ∃ (ε : ℤ) (fR : GAP α β D → ℤ) (ψ : GAP α β D → ℤ),
      |ε| = 1 ∧
      (∀ g, |fR g| ≤ 1) ∧
      (∀ g y, y ∈ subgroupAP_R α β D Sp.R → fR (g + y) = fR g) ∧
      (∀ g, |ψ g| = 1) ∧
      (∀ d₁ d₂ d₃ g, deltaList [d₁, d₂, d₃] ψ g = 1) ∧
      (∀ P ∈ irredSupp (Sp.Bs.prod * Sp.Qstar),
        P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ 1 ≤ (Uof P).card ∧ (Uof P).card ≤ L ∧
        ∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
      ∀ g : GAP α β D,
        (∏ i : Fin L, Char2Chowla.Part5.muZMod2
          (((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
            Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2)) =
          ε * fR g * ψ g *
            (Sp.Bs.map (fun B => chiProd Mof Uof B (x₀ + gboxVal g.1))).prod *
            chiProd Mof Uof Sp.Qstar (x₀ + gboxVal g.1) := by
  have ⟨hψ1, hψ_d3⟩ := dilated_crt_psi_props hd x₀ hx0_dvd Sp hnopole
  have ⟨hfR1, hfR_inv⟩ := dilatedFR_props hd hF1_dvd hMi_pos x₀ hx0_dvd Sp
  exact ⟨∏ i : Fin L, εof i, dilatedFR (m_box := m_box) h d F₁ Sp.R x₀,
    dilatedPsi (m_box := m_box) h d F₁ Sp.R Sp.Bshared x₀,
    abs_finset_prod_eq_one_int Finset.univ εof (fun i _ => hε_abs i),
    hfR1, hfR_inv, hψ1, hψ_d3, dilated_crt_local_props hd hF1_dvd hMi_pos Sp,
    dilated_crt_pointwise_factor hinj hd hF1_dvd hMi_pos x₀ hx0_dvd Sp εof hsingle⟩

end Char2Chowla.Part28b1
