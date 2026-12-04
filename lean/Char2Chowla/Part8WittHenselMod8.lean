import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 8: Witt--Hensel mod-8 arithmetic and the exact differential collapse

This module formalizes the arithmetic and Hensel--Witt mod-8 machinery that underlies the
characteristic-2 quadratic collapse.  It is deliberately self-contained: it imports only
`Mathlib` modules, so it compiles on its own.

Contents.

1. `int_lift_deriv_splitting` -- the integral-lift Frobenius-split derivative identities and the
   top-coefficient identity `(F0 * F0' + X * F1 * F1').coeff (2m-1) = m`.
2. `hensel_mod8_factorization_exists` / `hensel_mod8_shift_invariance` -- the explicit mod-8
   Hensel factorization `(F1^2 + 2*A1 + 4*A2) * (1 + 2*B1 + 4*B2) = F1^2 + 2*G` and the
   invariance of `B1` under a perturbation `G ↦ G + dG` of degree below `2 * d`.
3. `signed_infinity_phase_mod4` -- the signed infinity-place phase `(-1)^m * (1 + 2m) ≡ 1`
   modulo 4, together with the parity `m * (2m-1) ≡ m` modulo 2 that produces the sign.
4. `det_one_add_two_X_add_four_Y_mod8` -- the mod-8 norm identity for `det (1 + 2X + 4Y)`.
5. `block_lower_tri_same_diag_char2` -- trace, characteristic polynomial and second
   characteristic coefficient of a block lower-triangular matrix with equal diagonal blocks
   in characteristic 2.
6. `char2_exact_differential_cancel` and `char2_squarefull_deriv_cube_vanish` -- the two exact
   differential identities and the squarefull cubic-derivative vanishing.
-/

namespace Char2Chowla.Part8

open Polynomial

/-! ## 1. Integral-lift derivative splitting -/

/-- A top-coefficient helper: if the degrees of `p` and `q` are bounded by `a` and `b`, then the
coefficient of `p * q` at `a + b` is the product of the top coefficients. -/
theorem coeff_mul_of_natDegree_le {R : Type*} [CommSemiring R] {p q : R[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    by_cases h1 : a < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : b < x.2 := by
        have hx1 : x.1 ≠ a := fun h' => hne (Prod.ext h' (by omega))
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro habs
    exact absurd (by simp [Finset.mem_antidiagonal]) habs

/-- **Integral-lift Frobenius-split derivative identities.**  For `F := F0 ^ 2 + X * F1 ^ 2`
and `Fh := (F0 + h0) ^ 2 + X * F1 ^ 2`, with `G := F0 * F0' + X * F1 * F1'` and
`dG := F0 * h0' + F0' * h0 + h0 * h0'`, one has `F' = F1 ^ 2 + 2 * G`,
`Fh = F + 2 * F0 * h0 + h0 ^ 2` and `Fh' = F1 ^ 2 + 2 * (G + dG)`. -/
theorem int_lift_deriv_splitting (F0 F1 h0 : ℤ[X]) :
    derivative (F0 ^ 2 + X * F1 ^ 2)
      = F1 ^ 2 + 2 * (F0 * derivative F0 + X * F1 * derivative F1) ∧
    (F0 + h0) ^ 2 + X * F1 ^ 2 = F0 ^ 2 + X * F1 ^ 2 + 2 * F0 * h0 + h0 ^ 2 ∧
    derivative ((F0 + h0) ^ 2 + X * F1 ^ 2)
      = F1 ^ 2 + 2 * (F0 * derivative F0 + X * F1 * derivative F1
          + (F0 * derivative h0 + derivative F0 * h0 + h0 * derivative h0)) := by
  refine ⟨?_, by ring, ?_⟩
  · simp only [derivative_add, derivative_mul, derivative_X, derivative_sq, Polynomial.C_ofNat]
    ring
  · simp only [derivative_add, derivative_mul, derivative_X, derivative_sq, Polynomial.C_ofNat]
    ring

/-- **Top-coefficient identity.**  If `F0` is monic of degree `m ≥ 1` and `deg F1 < m`, then
`F0 * F0' + X * F1 * F1'` has coefficient `m` in degree `2m - 1`. -/
theorem int_lift_G_coeff_top {F0 F1 : ℤ[X]} {m : ℕ}
    (h0 : F0.Monic) (hm : F0.natDegree = m) (hm1 : 1 ≤ m) (h1 : F1.natDegree < m) :
    (F0 * derivative F0 + X * F1 * derivative F1).coeff (2 * m - 1) = (m : ℤ) := by
  have hdF0 : (derivative F0).natDegree ≤ m - 1 := by
    have := Polynomial.natDegree_derivative_le F0
    omega
  have h1a : (F0 * derivative F0).coeff (2 * m - 1) = F0.coeff m * (derivative F0).coeff (m - 1) := by
    have : 2 * m - 1 = m + (m - 1) := by omega
    rw [this]
    exact coeff_mul_of_natDegree_le (by omega) hdF0
  have hcm : F0.coeff m = 1 := by
    rw [← hm, Polynomial.coeff_natDegree, h0.leadingCoeff]
  have hdm : (derivative F0).coeff (m - 1) = (m : ℤ) := by
    rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by omega, hcm]
    have : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
    rw [this]
    ring
  have hdF1 : (derivative F1).natDegree ≤ m - 1 := by
    have := Polynomial.natDegree_derivative_le F1
    omega
  have h1b : (X * (F1 * derivative F1)).coeff (2 * m - 1) = 0 := by
    rw [show 2 * m - 1 = (2 * m - 2) + 1 by omega, Polynomial.coeff_X_mul]
    rw [show 2 * m - 2 = (m - 1) + (m - 1) by omega]
    rw [coeff_mul_of_natDegree_le (by omega) hdF1]
    rw [Polynomial.coeff_derivative, show m - 1 + 1 = m by omega]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1]
    ring
  rw [Polynomial.coeff_add, mul_assoc X F1 (derivative F1), h1a, hcm, hdm, h1b]
  ring

/-! ## 2. Hensel--Weierstrass mod-8 factorization and shift invariance -/

/-- **Hensel mod-8 factorization.**  For a monic `F1` and any `G`, polynomial division by the monic
`F1 ^ 2` produces `A1 A2` of degree below `deg (F1 ^ 2)` and `B1 B2` with
`(F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2) ≡ F1 ^ 2 + 2 * G` modulo 8. -/
theorem hensel_mod8_factorization_exists (F1 G : ℤ[X]) (hF1 : F1.Monic) :
    ∃ A1 B1 A2 B2 : ℤ[X],
      A1.degree < (F1 ^ 2).degree ∧ A2.degree < (F1 ^ 2).degree ∧
      Polynomial.map (Int.castRingHom (ZMod 8))
        ((F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2))
        = Polynomial.map (Int.castRingHom (ZMod 8)) (F1 ^ 2 + 2 * G) := by
  have hP : (F1 ^ 2).Monic := hF1.pow 2
  let A1 : ℤ[X] := G %ₘ F1 ^ 2
  let B1 : ℤ[X] := G /ₘ F1 ^ 2
  let B2 : ℤ[X] := (A1 * B1) /ₘ F1 ^ 2
  let A2 : ℤ[X] := -(A1 * B1 %ₘ F1 ^ 2)
  have hGA : G = F1 ^ 2 * B1 + A1 := by
    have h := Polynomial.modByMonic_add_div G (F1 ^ 2)
    rw [add_comm] at h
    exact h.symm
  have hAB : A1 * B1 = F1 ^ 2 * B2 - A2 := by
    have h := Polynomial.modByMonic_add_div (A1 * B1) (F1 ^ 2)
    rw [add_comm] at h
    calc A1 * B1 = F1 ^ 2 * B2 + A1 * B1 %ₘ F1 ^ 2 := h.symm
      _ = F1 ^ 2 * B2 - A2 := by dsimp [A2]; ring
  have hid : (F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2)
      = F1 ^ 2 + 2 * G + 8 * (F1 ^ 2 * B2 + A1 * B2 + A2 * B1 + 2 * A2 * B2) := by
    calc (F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2)
        = F1 ^ 2 + 2 * (F1 ^ 2 * B1 + A1) + 4 * (F1 ^ 2 * B2 + A1 * B1 + A2)
            + 8 * (A1 * B2 + A2 * B1 + 2 * A2 * B2) := by ring
      _ = F1 ^ 2 + 2 * G + 8 * (F1 ^ 2 * B2 + A1 * B2 + A2 * B1 + 2 * A2 * B2) := by
            rw [← hGA, hAB]
            ring
  refine ⟨A1, B1, A2, B2, Polynomial.degree_modByMonic_lt G hP, ?_, ?_⟩
  · rw [Polynomial.degree_neg]
    exact Polynomial.degree_modByMonic_lt (A1 * B1) hP
  · let φ : ℤ[X] →+* (ZMod 8)[X] := Polynomial.mapRingHom (Int.castRingHom (ZMod 8))
    have h8 : φ 8 = 0 := by
      have : (8 : (ZMod 8)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 8)[X] 8)
      rw [map_ofNat, this]
    change φ ((F1 ^ 2 + 2 * A1 + 4 * A2) * (1 + 2 * B1 + 4 * B2)) = φ (F1 ^ 2 + 2 * G)
    rw [hid, map_add, map_mul, h8, zero_mul, add_zero]

/-- **Shift invariance of the first Hensel coefficient.**  If `deg dG < deg (F1 ^ 2)`, then
replacing `G` by `G + dG` leaves `B1 = G /ₘ F1 ^ 2` unchanged, and the correction
`(dG * B1) /ₘ F1 ^ 2` has degree at most `deg dG + deg B1 - 2 * deg F1`. -/
theorem hensel_mod8_shift_invariance (F1 G dG : ℤ[X]) (hF1 : F1.Monic)
    (hdG : dG.degree < (F1 ^ 2).degree) :
    (G + dG) /ₘ F1 ^ 2 = G /ₘ F1 ^ 2 ∧
    ((dG * (G /ₘ F1 ^ 2)) /ₘ F1 ^ 2).natDegree
      ≤ dG.natDegree + (G /ₘ F1 ^ 2).natDegree - 2 * F1.natDegree := by
  have hP : (F1 ^ 2).Monic := hF1.pow 2
  refine ⟨?_, ?_⟩
  · have h1 : G %ₘ F1 ^ 2 + dG + F1 ^ 2 * (G /ₘ F1 ^ 2) = G + dG := by
      have hm := Polynomial.modByMonic_add_div G (F1 ^ 2)
      rw [add_comm] at hm
      calc G %ₘ F1 ^ 2 + dG + F1 ^ 2 * (G /ₘ F1 ^ 2)
          = (F1 ^ 2 * (G /ₘ F1 ^ 2) + G %ₘ F1 ^ 2) + dG := by ring
        _ = G + dG := by rw [hm]
    have h2 : (G %ₘ F1 ^ 2 + dG).degree < (F1 ^ 2).degree :=
      lt_of_le_of_lt (Polynomial.degree_add_le _ _)
        (max_lt (Polynomial.degree_modByMonic_lt G hP) hdG)
    exact (Polynomial.div_modByMonic_unique (G /ₘ F1 ^ 2) (G %ₘ F1 ^ 2 + dG) hP ⟨h1, h2⟩).1
  · have hnd : ((dG * (G /ₘ F1 ^ 2)) /ₘ F1 ^ 2).natDegree
        = (dG * (G /ₘ F1 ^ 2)).natDegree - (F1 ^ 2).natDegree :=
      Polynomial.natDegree_divByMonic _ hP
    have hmul : (dG * (G /ₘ F1 ^ 2)).natDegree ≤ dG.natDegree + (G /ₘ F1 ^ 2).natDegree :=
      Polynomial.natDegree_mul_le
    have hpow : (F1 ^ 2).natDegree = 2 * F1.natDegree := Polynomial.natDegree_pow F1 2
    rw [hnd, hpow]
    exact Nat.sub_le_sub_right hmul _

/-- The arithmetic form of the degree check of the shift invariance: for `1 ≤ k ≤ g` and `d ≥ 1`,
the degree bound `(2d + k - g - 1) + (2k - 1) - 2d` is at most `2k - 2`. -/
theorem hensel_mod8_shift_degree_arith (d k g : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hkg : k ≤ g) :
    (2 * d + k - g - 1) + (2 * k - 1) - 2 * d ≤ 2 * k - 2 := by omega

/-! ## 3. The signed infinity-place phase modulo 4 -/

/-- **Signed infinity-place phase.**  The exponent `m * (2m - 1)` of the discriminant sign has
the parity of `m`, and the signed infinity factor `(-1)^m * (1 + 2m)` is always `1` modulo 4. -/
theorem signed_infinity_phase_mod4 (m : ℕ) :
    (m * (2 * m - 1)) % 2 = m % 2 ∧ (-1 : ℤ) ^ m * (1 + 2 * (m : ℤ)) ≡ 1 [ZMOD 4] := by
  refine ⟨?_, ?_⟩
  · rcases m with _ | m
    · simp
    · rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.mul_mod,
        show (2 * m + 1) % 2 = 1 by omega, mul_one, Nat.mod_mod]
  · rw [Int.modEq_iff_dvd]
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have hp : (-1 : ℤ) ^ (t + t) = 1 := by
        rw [show t + t = 2 * t by omega, pow_mul]
        simp
      refine ⟨-(t : ℤ), ?_⟩
      rw [hp]
      push_cast
      ring
    · have hp : (-1 : ℤ) ^ (2 * t + 1) = -1 := by
        rw [pow_succ, pow_mul]
        simp
      refine ⟨(t : ℤ) + 1, ?_⟩
      rw [hp]
      push_cast
      ring

/-- The unsigned factor `1 + 2m` is `3` modulo 4 whenever `m` is odd, so it cannot itself be of
the form `u^2 * (1 + 4κ)`. -/
theorem unsigned_infinity_phase_mod4_odd {m : ℕ} (hm : Odd m) :
    (1 + 2 * (m : ℤ)) % 4 = 3 := by
  obtain ⟨t, rfl⟩ := hm
  have : 1 + 2 * ((2 * t + 1 : ℕ) : ℤ) = 4 * (t : ℤ) + 3 := by
    push_cast
    ring
  rw [this]
  omega

/-! ## 4. The mod-8 norm identity for `det (1 + 2X + 4Y)` -/

/-- The second characteristic invariant `e₂` of an integer matrix, defined as the sum of its
`2 × 2` principal minors (the coefficient of `t²` in `det (1 + t • X)`). -/
def e2Mat {d : ℕ} (X : Matrix (Fin d) (Fin d) ℤ) : ℤ :=
  ∑ s ∈ Finset.univ.powersetCard 2,
    (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det

/-- `e₂` is exactly the coefficient of degree `d - 2` in the characteristic polynomial. -/
theorem e2Mat_eq_charpoly_coeff {d : ℕ} (hd : 2 ≤ d) (X : Matrix (Fin d) (Fin d) ℤ) :
    e2Mat X = X.charpoly.coeff (d - 2) := by
  unfold e2Mat
  have hk : 2 ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    omega
  have h := Matrix.charpoly_coeff_eq_sum_minors X 2 hk
  rw [Fintype.card_fin] at h
  rw [h]
  ring

/-- A principal minor of `X + 2 • Y` agrees with the corresponding principal minor of `X`
modulo 2. -/
theorem det_submatrix_add_two_smul_cast {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℤ)
    (s : Finset (Fin d)) :
    (((X + (2 : ℤ) • Y).submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det :
        ZMod 2)
      = ((X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det : ZMod 2) := by
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hm : (X + (2 : ℤ) • Y).map f = X.map f := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply]
    simp only [smul_eq_mul, f, Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    rw [h2, zero_mul, add_zero]
  have h1 : (((X + (2 : ℤ) • Y).submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det :
      ZMod 2)
      = (((X + (2 : ℤ) • Y).submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).map
          f).det := f.map_det _
  have h3 : ((X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det : ZMod 2)
      = ((X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).map f).det :=
    f.map_det _
  rw [h1, ← Matrix.submatrix_map, hm, Matrix.submatrix_map, ← h3]

/-- **The mod-8 norm identity.**  For `X Y : Matrix (Fin d) (Fin d) ℤ`,
`det (1 + 2X + 4Y) ≡ 1 + 2 * trace X + 4 * (trace Y + e₂(X))` modulo 8. -/
theorem det_one_add_two_X_add_four_Y_mod8 (d : ℕ) (X Y : Matrix (Fin d) (Fin d) ℤ) :
    ((1 + (2 : ℤ) • X + (4 : ℤ) • Y).det : ZMod 8)
      = ((1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + e2Mat X) : ℤ) : ZMod 8) := by
  let M : Matrix (Fin d) (Fin d) ℤ := X + (2 : ℤ) • Y
  have hM : (1 + (2 : ℤ) • X + (4 : ℤ) • Y : Matrix (Fin d) (Fin d) ℤ) = 1 + (2 : ℤ) • M := by
    ext i j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  let P : ℤ[X] := (1 + (Polynomial.X : ℤ[X]) • M.map Polynomial.C).det
  have hdet : (1 + (2 : ℤ) • M).det = 1 + Matrix.trace M * 2 + P.divX.divX.eval 2 * 2 ^ 2 :=
    Matrix.det_one_add_smul 2 M
  have hq : 4 * P.divX.divX.eval 2 ≡ 4 * P.coeff 2 [ZMOD 8] := by
    have h1 := congrArg (Polynomial.eval 2) (Polynomial.X_mul_divX_add P.divX.divX)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
      at h1
    have h2 : 4 * P.divX.divX.eval 2
        = 4 * P.divX.divX.coeff 0 + 8 * P.divX.divX.divX.eval 2 := by linarith
    have h3 : P.divX.divX.coeff 0 = P.coeff 2 := by
      rw [Polynomial.coeff_divX, Polynomial.coeff_divX]
    rw [h2, h3, Int.modEq_iff_dvd]
    exact ⟨-P.divX.divX.divX.eval 2, by ring⟩
  have hcoeff2 : P.coeff 2 = ∑ s ∈ Finset.univ.powersetCard 2,
      (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det :=
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors M 2
  have hminors : 4 * (∑ s ∈ Finset.univ.powersetCard 2,
        (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det)
      ≡ 4 * e2Mat X [ZMOD 8] := by
    unfold e2Mat
    rw [Int.modEq_iff_dvd]
    have hsum : 4 * (∑ s ∈ Finset.univ.powersetCard 2,
          (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det)
        - 4 * (∑ s ∈ Finset.univ.powersetCard 2,
          (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det)
        = ∑ s ∈ Finset.univ.powersetCard 2,
          (4 * (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det
            - 4 * (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hsum]
    refine Finset.dvd_sum fun s _ => ?_
    have hmod : (M.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det
        ≡ (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det [ZMOD 2] :=
      (ZMod.intCast_eq_intCast_iff _ _ 2).mp (det_submatrix_add_two_smul_cast X Y s)
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    exact ⟨t, by linear_combination 4 * ht⟩
  have htr : Matrix.trace M = Matrix.trace X + 2 * Matrix.trace Y := by
    simp only [M, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hq' : 4 * P.divX.divX.eval 2 ≡ 4 * e2Mat X [ZMOD 8] := by
    rw [hcoeff2] at hq
    exact hq.trans hminors
  have hmain : (1 + (2 : ℤ) • M).det
      ≡ 1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + e2Mat X) [ZMOD 8] := by
    rw [hdet]
    have e1 : P.divX.divX.eval 2 * 2 ^ 2 = 4 * P.divX.divX.eval 2 := by ring
    have e2 : Matrix.trace M * 2 = 2 * Matrix.trace X + 4 * Matrix.trace Y := by
      rw [htr]; ring
    rw [e1, e2]
    have hstep : 1 + (2 * Matrix.trace X + 4 * Matrix.trace Y) + 4 * P.divX.divX.eval 2
        ≡ 1 + (2 * Matrix.trace X + 4 * Matrix.trace Y) + 4 * e2Mat X [ZMOD 8] := by
      rw [Int.modEq_iff_dvd] at hq' ⊢
      obtain ⟨u, hu⟩ := hq'
      exact ⟨u, by linear_combination hu⟩
    calc 1 + (2 * Matrix.trace X + 4 * Matrix.trace Y) + 4 * P.divX.divX.eval 2
        ≡ 1 + (2 * Matrix.trace X + 4 * Matrix.trace Y) + 4 * e2Mat X [ZMOD 8] := hstep
      _ = 1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + e2Mat X) := by ring
  rw [ZMod.intCast_eq_intCast_iff, hM]
  exact hmain

/-! ## 5. Block lower-triangular matrices with equal diagonal blocks in characteristic 2 -/

/-- The block lower-triangular matrix with equal diagonal blocks. -/
def blockLT {d : ℕ} (A C : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) (ZMod 2) := Matrix.fromBlocks A 0 C A

/-- In characteristic 2, `(p ^ 2).coeff (2d - 2) = (p.coeff (d - 1)) ^ 2` for `p` of degree `d`. -/
theorem coeff_sq_top_char2 {d : ℕ} (p : (ZMod 2)[X]) (hp : p.natDegree = d) :
    (p ^ 2).coeff (2 * d - 2) = (p.coeff (d - 1)) ^ 2 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases le_or_gt d 1 with hd1 | hd2
  · have hn : 2 * d - 2 = 0 := by omega
    have hm : d - 1 = 0 := by omega
    rw [hn, hm, sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_one]
    ring
  · have hsub : ({d - 2, d - 1, d} : Finset ℕ) ⊆ Finset.range (2 * d - 2 + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]
      omega
    rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      have e1 : 2 * d - 2 - (d - 2) = d := by omega
      have e2 : 2 * d - 2 - (d - 1) = d - 1 := by omega
      have e3 : 2 * d - 2 - d = d - 2 := by omega
      rw [e1, e2, e3]
      have hx : p.coeff (d - 2) * p.coeff d + p.coeff d * p.coeff (d - 2) = 0 := by
        rw [mul_comm (p.coeff d) (p.coeff (d - 2)), ← two_mul, h2, zero_mul]
      calc p.coeff (d - 2) * p.coeff d
            + (p.coeff (d - 1) * p.coeff (d - 1) + p.coeff d * p.coeff (d - 2))
          = (p.coeff (d - 2) * p.coeff d + p.coeff d * p.coeff (d - 2))
              + p.coeff (d - 1) * p.coeff (d - 1) := by ring
        _ = p.coeff (d - 1) * p.coeff (d - 1) := by rw [hx, zero_add]
        _ = p.coeff (d - 1) ^ 2 := by ring
    · intro x hx hxnot
      rw [Finset.mem_range] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxnot
      by_cases hx1 : d < x
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < x), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2 * d - 2 - x),
          mul_zero]

/-- **Block lower-triangular matrix with equal diagonal blocks.**  Over `ZMod 2` the matrix
`fromBlocks A 0 C A` has trace `0`, characteristic polynomial `(charpoly A) ^ 2`, and its
coefficient in degree `2d - 2` (the `e₂` invariant) is `(trace A) ^ 2`. -/
theorem block_lower_tri_same_diag_char2 {d : ℕ} (hd : 1 ≤ d)
    (A C : Matrix (Fin d) (Fin d) (ZMod 2)) :
    Matrix.trace (blockLT A C) = 0 ∧
    (blockLT A C).charpoly = A.charpoly ^ 2 ∧
    (blockLT A C).charpoly.coeff (2 * d - 2) = (Matrix.trace A) ^ 2 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hneg : ∀ x : ZMod 2, -x = x := fun x => by
    have hx : x + x = 0 := by rw [← two_mul, h2, zero_mul]
    calc -x = -x + 0 := by ring
      _ = -x + (x + x) := by rw [hx]
      _ = x := by ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [blockLT, Matrix.trace, Matrix.diag_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂, Fintype.sum_sum_type]
    rw [← two_mul, h2, zero_mul]
  · unfold blockLT
    rw [Matrix.charpoly_fromBlocks_zero₁₂, sq]
  · have hch : (blockLT A C).charpoly = A.charpoly ^ 2 := by
      unfold blockLT
      rw [Matrix.charpoly_fromBlocks_zero₁₂, sq]
    have hdeg : A.charpoly.natDegree = d := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have htr : A.charpoly.coeff (d - 1) = Matrix.trace A := by
      have h := Matrix.trace_eq_neg_charpoly_coeff A
      rw [Fintype.card_fin] at h
      have h' : A.charpoly.coeff (d - 1) = -Matrix.trace A := by rw [h]; ring
      rw [h', hneg]
    rw [hch, coeff_sq_top_char2 A.charpoly hdeg, htr]

/-! ## 6. Exact differential identities and squarefull vanishing in characteristic 2 -/

/-- **Exact differential identity for the `(F1')^2` term.**  Clearing the denominators
`R^2 * F1^2` in the rational-function identity
`(F1')^2 * (Q^2 + T)^2 / F1^2 * (F1 * Q / R)' = d((F1')^2 * (Q^4 + T^2) * Q / (R * F1))`
gives the following polynomial identity over `(ZMod 2)[X]`. -/
theorem char2_exact_differential_cancel (F1 Q R : (ZMod 2)[X]) :
    (derivative F1) ^ 2 * (Q ^ 2 + X) ^ 2 *
        (derivative F1 * Q * R + F1 * derivative Q * R + F1 * Q * derivative R)
      = derivative ((derivative F1) ^ 2 * (Q ^ 4 + X ^ 2) * Q) * R * F1
        + (derivative F1) ^ 2 * (Q ^ 4 + X ^ 2) * Q * (derivative R * F1 + R * derivative F1) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  have h4 : (4 : (ZMod 2)[X]) = 0 := by
    have : (4 : (ZMod 2)[X]) = 2 * 2 := by norm_num
    rw [this, h2, zero_mul]
  have hsq : (Q ^ 2 + X) ^ 2 = Q ^ 4 + X ^ 2 := by
    have : (Q ^ 2 + X) ^ 2 = Q ^ 4 + 2 * (Q ^ 2 * X) + X ^ 2 := by ring
    rw [this, h2, zero_mul, add_zero]
  rw [hsq]
  simp only [derivative_mul, derivative_add, derivative_pow, derivative_X, Nat.cast_ofNat,
    Polynomial.C_ofNat, h2, h4]
  ring

/-- **Exact differential identity for the `(R')^2` term.**  Clearing the denominators
`R^2 * F1^2` in `(R')^2 * Q^2 / F1^2 * (F1 * Q / R)' = d((R')^2 * Q^3 / (R * F1))`. -/
theorem char2_exact_differential_cancel_R (F1 Q R : (ZMod 2)[X]) :
    (derivative R) ^ 2 * Q ^ 2 *
        (derivative F1 * Q * R + F1 * derivative Q * R + F1 * Q * derivative R)
      = derivative ((derivative R) ^ 2 * Q ^ 3) * R * F1
        + (derivative R) ^ 2 * Q ^ 3 * (derivative R * F1 + R * derivative F1) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  have h3 : (3 : (ZMod 2)[X]) = 1 := by
    have : (3 : (ZMod 2)[X]) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  have hq : Q ^ (3 - 1) = Q ^ 2 := by norm_num
  simp only [derivative_mul, derivative_pow, Nat.cast_ofNat, Polynomial.C_ofNat, h2, h3]
  rw [hq]
  ring

/-- **Squarefull cubic-derivative vanishing.**  If `P^e ∣ F1` with `e ≥ 2`, then
`P^(e+1) ∣ (F1')^3`; consequently the rational function `(F1')^3 / F1` is regular at every
squarefull prime of `F1`, and only simple factors contribute a quadratic term.  (The
irreducibility hypothesis is recorded for the application; the proof does not need it.) -/
theorem char2_squarefull_deriv_cube_vanish {F1 P : (ZMod 2)[X]} (hP : Irreducible P) {e : ℕ}
    (he : 2 ≤ e) (hdvd : P ^ e ∣ F1) : P ^ (e + 1) ∣ (derivative F1) ^ 3 := by
  have _ := hP
  obtain ⟨G, hG⟩ := hdvd
  have hder : derivative F1
      = Polynomial.C (e : ZMod 2) * P ^ (e - 1) * derivative P * G + P ^ e * derivative G := by
    rw [hG, derivative_mul, derivative_pow]
  by_cases he2 : Even e
  · have hce : (e : ZMod 2) = 0 := by
      rw [← ZMod.natCast_mod, Nat.even_iff.mp he2]
      simp
    have hd : derivative F1 = P ^ e * derivative G := by
      rw [hder, hce, map_zero, zero_mul, zero_mul, zero_mul, zero_add]
    have hle : e + 1 ≤ 3 * e := by omega
    rw [hd, mul_pow, ← pow_mul, Nat.mul_comm e 3]
    exact dvd_mul_of_dvd_left (pow_dvd_pow P hle) _
  · have hodd : Odd e := Nat.not_even_iff_odd.mp he2
    have hce : (e : ZMod 2) = 1 := by
      rw [← ZMod.natCast_mod, Nat.odd_iff.mp hodd]
      simp
    have hd : derivative F1 = P ^ (e - 1) * (derivative P * G + P * derivative G) := by
      rw [hder, hce, map_one, one_mul]
      have hp : P ^ e = P ^ (e - 1) * P := by
        rw [← pow_succ, show e - 1 + 1 = e by omega]
      rw [hp]
      ring
    have hle : e + 1 ≤ 3 * (e - 1) := by omega
    rw [hd, mul_pow, ← pow_mul, Nat.mul_comm (e - 1) 3]
    exact dvd_mul_of_dvd_left (pow_dvd_pow P hle) _

end Char2Chowla.Part8
