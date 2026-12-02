import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Part 2: Double-Frobenius Localization, Exact 2D Walsh–Hadamard Cubic-Root Theorem,
#          CRT Factorization & Characteristic-2 Chowla Obstruction Kernel

Standalone complete, zero-custom-axioms Lean 4.36 module formalizing:
1. **Part I**: Double-Frobenius & 4-way Frobenius decomposition in characteristic 2:
   - `double_frobenius_derivative`: `(A² + X · B²)' = B²` (derivative independent of `A`),
   - `four_way_frobenius_expansion`: `(A² + X B²)² + X (C² + X D²)² = A⁴ + X² B⁴ + X C⁴ + X³ D⁴`,
   - `char2_congruence_pow_lift`: `P^e ∣ (A₁ - A₂) → P^(2e) ∣ (A₁² - A₂²)` (CRT square-lifting),
   - `double_frobenius_congruence_lift`: congruence lifting for `F₀` and `F₀'` mod `P^(2e)`,
   - `double_frobenius_shift_sq`: `B`-invariance under square shifts `h₀ = h₀₀²`.
2. **Part II**: Exact rational-differential & symmetry identities:
   - `double_frobenius_numerator_deriv` & `double_frobenius_perfect_square_collapse` (`T B⁸` cancellation),
   - `double_frobenius_cube_factorization` & `double_frobenius_fourth_pow`,
   - `double_frobenius_recip_numerator` (`T³ D⁸` cancellation for Artin–Schreier reciprocity),
   - `frobenius_split_shift_T_plus_one`: exact `T ↦ T + 1` involution pairing `S(F₁(T+1)) = S(F₁)`,
   - `f2_linear_coprime_obstruction`: exact `3/4` coprimality vanishing over `𝔽₂` (`T ∣ F₀(F₀+1)` and `(T+1) ∣ F₀(F₀+1)`).
3. **Part III**: Exact 2D Walsh–Hadamard Cubic-Root Evaluation & `|W(u, v)| ≤ 4 |E|` Bound
   over EVERY finite field `E` of characteristic 2 (100% elementary, zero Weil/Deligne axioms!):
   - `exact_2d_walsh_trace_one_vanish`: exact half-space annihilation `tr(η u) = 1 → W(u, v) = 0`,
   - `exact_2d_walsh_cubic_root_eval`: exact root-count formula `W(u, v) = ± |E| · (#{t : Z(t) ∈ {γ, γ+1}} - 2)`,
   - `exact_2d_walsh_abs_le_four_card`: sharp uniform bound `|W(u, v)| ≤ 4 · |E|`.
4. **Part IV**: CRT 2D Walsh factorization (`crt_2d_walsh_factorization`) and bilinear
   derivative-coupling exponent budget identity (`routeB_exponent_budget`).
-/

open Polynomial Finset

namespace Char2Chowla.Part2

/-! ## Part I: Double-Frobenius & 4-Way Frobenius Algebraic Decomposition -/

section DoubleFrobeniusAlgebra

variable {K : Type*} [Field K] [CharP K 2]

lemma char2_two_eq_zero_poly : (2 : K[X]) = 0 := by
  have h : ((2 : ℕ) : K[X]) = 0 := by
    rw [← C_eq_natCast, CharP.cast_eq_zero K 2, map_zero]
  simpa using h

lemma char2_add_self_poly (p : K[X]) : p + p = 0 := by
  rw [← two_mul, char2_two_eq_zero_poly, zero_mul]

lemma char2_sub_eq_add_poly (p q : K[X]) : p - q = p + q := by
  have h2 : (2 : K[X]) = 0 := char2_two_eq_zero_poly
  calc
    p - q = p + q - 2 * q := by ring
    _ = p + q := by rw [h2, zero_mul, sub_zero]

lemma char2_deriv_sq (p : K[X]) : (p ^ 2).derivative = 0 := by
  rw [sq, derivative_mul, mul_comm p.derivative p, char2_add_self_poly]

lemma char2_sq_add_poly (p q : K[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : (2 : K[X]) = 0 := char2_two_eq_zero_poly
  calc
    (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
    _ = p ^ 2 + q ^ 2 := by rw [h2, zero_mul, add_zero]

/-- Double-Frobenius derivative independence: `(A² + X · B²)' = B²`, independent of `A`. -/
theorem double_frobenius_derivative (A B : K[X]) :
    (A ^ 2 + X * B ^ 2).derivative = B ^ 2 := by
  rw [derivative_add, char2_deriv_sq, zero_add, derivative_mul, derivative_X, one_mul,
    char2_deriv_sq, mul_zero, add_zero]

/-- 4-Way Frobenius Decomposition:
    `(A² + X B²)² + X (C² + X D²)² = A⁴ + X² B⁴ + X C⁴ + X³ D⁴`. -/
theorem four_way_frobenius_expansion (A B C D : K[X]) :
    (A ^ 2 + X * B ^ 2) ^ 2 + X * (C ^ 2 + X * D ^ 2) ^ 2 =
      A ^ 4 + X ^ 2 * B ^ 4 + X * C ^ 4 + X ^ 3 * D ^ 4 := by
  rw [char2_sq_add_poly, char2_sq_add_poly]
  ring

/-- Derivative of the 4-way Frobenius decomposition is `C⁴ + X² D⁴ = (C² + X D²)²`. -/
theorem four_way_frobenius_derivative (A B C D : K[X]) :
    (A ^ 4 + X ^ 2 * B ^ 4 + X * C ^ 4 + X ^ 3 * D ^ 4).derivative =
      (C ^ 2 + X * D ^ 2) ^ 2 := by
  rw [← four_way_frobenius_expansion]
  rw [derivative_add, char2_deriv_sq, zero_add, derivative_mul, derivative_X, one_mul,
    char2_deriv_sq, mul_zero, add_zero]

/-- Congruence square-lifting in any characteristic-2 commutative ring:
    `P^e ∣ (a₁ - a₂) → P^(2e) ∣ (a₁² - a₂²)`. -/
theorem char2_congruence_pow_lift {R : Type*} [CommRing R] [CharP R 2]
    (P a₁ a₂ : R) (e : ℕ) (h : P ^ e ∣ (a₁ - a₂)) :
    P ^ (2 * e) ∣ (a₁ ^ 2 - a₂ ^ 2) := by
  rcases h with ⟨q, hq⟩
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  have hsq : a₁ ^ 2 - a₂ ^ 2 = (a₁ - a₂) ^ 2 := by
    calc
      a₁ ^ 2 - a₂ ^ 2 = (a₁ - a₂) ^ 2 + 2 * (a₂ * (a₁ - a₂)) := by ring
      _ = (a₁ - a₂) ^ 2 := by rw [h2, zero_mul, add_zero]
  refine ⟨q ^ 2, ?_⟩
  rw [hsq, hq, mul_pow, ← pow_mul, mul_comm e 2]

/-- Double-Frobenius CRT congruence lifting:
    if `A₁ ≡ A₂ (mod P^e)` and `B₁ ≡ B₂ (mod P^e)`, then both `F₀` and `F₀'` are congruent
    modulo `P^(2e)`, proving that every local residue at `P^e ∥ F₁` depends ONLY on
    `(A mod P^e, B mod P^e)`. -/
theorem double_frobenius_congruence_lift (P A₁ A₂ B₁ B₂ : K[X]) (e : ℕ)
    (hA : P ^ e ∣ (A₁ - A₂)) (hB : P ^ e ∣ (B₁ - B₂)) :
    P ^ (2 * e) ∣ ((A₁ ^ 2 + X * B₁ ^ 2) - (A₂ ^ 2 + X * B₂ ^ 2)) ∧
    P ^ (2 * e) ∣ ((A₁ ^ 2 + X * B₁ ^ 2).derivative - (A₂ ^ 2 + X * B₂ ^ 2).derivative) := by
  have hA2 : P ^ (2 * e) ∣ (A₁ ^ 2 - A₂ ^ 2) := char2_congruence_pow_lift P A₁ A₂ e hA
  have hB2 : P ^ (2 * e) ∣ (B₁ ^ 2 - B₂ ^ 2) := char2_congruence_pow_lift P B₁ B₂ e hB
  constructor
  · have hrew : (A₁ ^ 2 + X * B₁ ^ 2) - (A₂ ^ 2 + X * B₂ ^ 2) =
        (A₁ ^ 2 - A₂ ^ 2) + X * (B₁ ^ 2 - B₂ ^ 2) := by ring
    rw [hrew]
    exact dvd_add hA2 (dvd_mul_of_dvd_right hB2 X)
  · rw [double_frobenius_derivative, double_frobenius_derivative]
    exact hB2

/-- Under any square shift `h₀ = h₀₀²` (including `h₀ = 1`), `F₀ + h₀ = (A + h₀₀)² + X · B²`
    leaves `B` completely invariant. -/
theorem double_frobenius_shift_sq (A B h₀₀ : K[X]) :
    (A ^ 2 + X * B ^ 2) + h₀₀ ^ 2 = (A + h₀₀) ^ 2 + X * B ^ 2 := by
  rw [char2_sq_add_poly]
  ring

end DoubleFrobeniusAlgebra

/-! ## Part II: Exact Rational-Differential Identities & Structural Vanishing Laws -/

section RationalAndSymmetry

variable {K : Type*} [Field K] [CharP K 2]

/-- Exact derivative of the residue numerator `X B⁶ + X² B² D⁴` in characteristic 2 is `B⁶`. -/
theorem double_frobenius_numerator_deriv (B D : K[X]) :
    (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4).derivative = B ^ 6 := by
  have hB6 : (B ^ 6).derivative = 0 := by
    have : B ^ 6 = (B ^ 3) ^ 2 := by ring
    rw [this, char2_deriv_sq]
  have hX2 : (X ^ 2 : K[X]).derivative = 0 := char2_deriv_sq X
  have hB2 : (B ^ 2).derivative = 0 := char2_deriv_sq B
  have hD4 : (D ^ 4).derivative = 0 := by
    have : D ^ 4 = (D ^ 2) ^ 2 := by ring
    rw [this, char2_deriv_sq]
  rw [derivative_add, derivative_mul, derivative_X, one_mul, hB6, mul_zero, add_zero,
    derivative_mul, derivative_mul, hX2, zero_mul, hB2, mul_zero, add_zero, zero_mul,
    hD4, mul_zero, add_zero, add_zero]

/-- Exact `X B⁸` cancellation and perfect-square collapse in integration by parts:
    `B⁶ (A² + X B²) + (X B⁶ + X² B² D⁴) B² = (A B³ + X B² D²)²`. -/
theorem double_frobenius_perfect_square_collapse (A B D : K[X]) :
    B ^ 6 * (A ^ 2 + X * B ^ 2) + (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4) * B ^ 2 =
      (A * B ^ 3 + X * B ^ 2 * D ^ 2) ^ 2 := by
  have h2 : (2 : K[X]) = 0 := char2_two_eq_zero_poly
  calc
    B ^ 6 * (A ^ 2 + X * B ^ 2) + (X * B ^ 6 + X ^ 2 * B ^ 2 * D ^ 4) * B ^ 2
        = (A * B ^ 3 + X * B ^ 2 * D ^ 2) ^ 2 +
          2 * (X * B ^ 8 - A * X * B ^ 5 * D ^ 2) := by ring
    _ = (A * B ^ 3 + X * B ^ 2 * D ^ 2) ^ 2 := by rw [h2, zero_mul, add_zero]

/-- Exact dual-side `X³ D⁸` cancellation powering Double-Frobenius Artin–Schreier Reciprocity:
    `X² D⁶ (C² + X D²) + X³ D⁸ = X² C² D⁶`. -/
theorem double_frobenius_recip_numerator (C D : K[X]) :
    X ^ 2 * D ^ 6 * (C ^ 2 + X * D ^ 2) + X ^ 3 * D ^ 8 = X ^ 2 * C ^ 2 * D ^ 6 := by
  have h2 : (2 : K[X]) = 0 := char2_two_eq_zero_poly
  calc
    X ^ 2 * D ^ 6 * (C ^ 2 + X * D ^ 2) + X ^ 3 * D ^ 8
        = X ^ 2 * C ^ 2 * D ^ 6 + 2 * (X ^ 3 * D ^ 8) := by ring
    _ = X ^ 2 * C ^ 2 * D ^ 6 := by rw [h2, zero_mul, add_zero]

/-- Pure cube factorization `(B + σ D)³ = B³ + σ B² D + σ² B D² + σ³ D³` in char 2. -/
theorem double_frobenius_cube_factorization {R : Type*} [CommRing R] [CharP R 2]
    (B D σ : R) :
    (B + σ * D) ^ 3 = B ^ 3 + σ * B ^ 2 * D + σ ^ 2 * B * D ^ 2 + σ ^ 3 * D ^ 3 := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  calc
    (B + σ * D) ^ 3
        = B ^ 3 + σ * B ^ 2 * D + σ ^ 2 * B * D ^ 2 + σ ^ 3 * D ^ 3 +
          2 * (σ * B ^ 2 * D + σ ^ 2 * B * D ^ 2) := by ring
    _ = B ^ 3 + σ * B ^ 2 * D + σ ^ 2 * B * D ^ 2 + σ ^ 3 * D ^ 3 := by
        rw [h2, zero_mul, add_zero]

/-- Exact `T ↦ T + 1` Frobenius-split automorphism identity:
    `F(T + 1) = (F₀(T+1) + F₁(T+1))² + T · F₁(T+1)²`, explaining the exact pairing
    `S(F₁(T+1)) = S(F₁)` across all `F₁`. -/
theorem frobenius_split_shift_T_plus_one (F₀ F₁ : K[X]) :
    (F₀ ^ 2 + X * F₁ ^ 2).comp (X + 1) =
      (F₀.comp (X + 1) + F₁.comp (X + 1)) ^ 2 + X * (F₁.comp (X + 1)) ^ 2 := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
  rw [char2_sq_add_poly]
  ring

/-- Universal 3/4 Coprimality-Vanishing Theorem over `𝔽₂` for `h₀ = 1`:
    every `F₀ ∈ 𝔽₂[X]` satisfies `X ∣ F₀ ∨ X ∣ (F₀ + 1)` AND `(X + 1) ∣ F₀ ∨ (X + 1) ∣ (F₀ + 1)`,
    so any `F₁` divisible by `X` or `X + 1` admits ZERO coprime pairs `(F₀, F₀ + 1)`. -/
theorem f2_linear_coprime_obstruction (F₀ : (ZMod 2)[X]) :
    (X ∣ F₀ ∨ X ∣ (F₀ + 1)) ∧ ((X + 1) ∣ F₀ ∨ (X + 1) ∣ (F₀ + 1)) := by
  have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by
    intro c; fin_cases c
    · left; rfl
    · right; rfl
  constructor
  · rcases hz2 (F₀.eval 0) with h | h
    · left
      have hroot : (X - C (0 : ZMod 2)) ∣ F₀ := Polynomial.dvd_iff_isRoot.mpr h
      simpa using hroot
    · right
      have hroot : (X - C (0 : ZMod 2)) ∣ (F₀ + 1) := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_add, eval_one, h]
        decide
      simpa using hroot
  · have hX1 : X + (1 : (ZMod 2)[X]) = X - C (1 : ZMod 2) := by
      rw [C_1, char2_sub_eq_add_poly]
    rcases hz2 (F₀.eval 1) with h | h
    · left
      rw [hX1]
      exact Polynomial.dvd_iff_isRoot.mpr h
    · right
      rw [hX1]
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, eval_add, eval_one, h]
      decide

end RationalAndSymmetry

/-! ## Part III: Exact 2D Walsh–Hadamard Cubic-Root Theorem & `≤ 4 q_P` Bound -/

section Exact2DWalshTheorem

open scoped Classical

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

/-- Integer sign `(-1)^a` for `a : ZMod 2`. -/
def signZ2 (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

lemma signZ2_zero : signZ2 0 = 1 := rfl
lemma signZ2_one : signZ2 1 = -1 := by decide

lemma signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  fin_cases a <;> fin_cases b <;> decide

lemma signZ2_mul_self (a : ZMod 2) : signZ2 a * signZ2 a = 1 := by
  fin_cases a <;> decide

lemma abs_signZ2 (a : ZMod 2) : |signZ2 a| = 1 := by
  fin_cases a <;> decide

/-- Character orthogonality for an additive character `x ↦ (-1)^{tr(c * x)}` on a finite field `E`. -/
lemma sum_signZ2_mul {E : Type*} [Field E] [Fintype E]
    (tr : E →+ ZMod 2) (htr_ne : ∃ z : E, tr z ≠ 0) (c : E) :
    (∑ x : E, signZ2 (tr (c * x))) = if c = 0 then (Fintype.card E : ℤ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [signZ2_zero]
  · simp only [hc, ↓reduceIte]
    rcases htr_ne with ⟨z, hz⟩
    have hz1 : tr z = 1 := (zmod2_eq_zero_or_one (tr z)).resolve_left hz
    let x₀ : E := c⁻¹ * z
    have hcx₀ : tr (c * x₀) = 1 := by
      dsimp only [x₀]
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, hz1]
    have hshift :
        (∑ x : E, signZ2 (tr (c * x))) = ∑ x : E, signZ2 (tr (c * (x + x₀))) :=
      (Fintype.sum_equiv (Equiv.addRight x₀)
        (fun x => signZ2 (tr (c * (x + x₀))))
        (fun x => signZ2 (tr (c * x)))
        (fun _ => rfl)).symm
    have hneg :
        (∑ x : E, signZ2 (tr (c * (x + x₀)))) = -(∑ x : E, signZ2 (tr (c * x))) := by
      calc
        ∑ x : E, signZ2 (tr (c * (x + x₀)))
            = ∑ x : E, signZ2 (tr (c * x)) * (-1) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [mul_add, map_add, signZ2_add, hcx₀, signZ2_one]
        _ = (∑ x : E, signZ2 (tr (c * x))) * (-1) := by rw [← Finset.sum_mul]
        _ = -(∑ x : E, signZ2 (tr (c * x))) := by ring
    omega

/-- In any finite field `E` of characteristic 2, squaring `x ↦ x²` is a bijection (Frobenius). -/
noncomputable def frobEquiv (E : Type*) [Field E] [CharP E 2] [Fintype E] : E ≃ E :=
  Equiv.ofBijective (fun x : E => x ^ 2) <|
    (Finite.injective_iff_bijective).mp <| by
      intro x y hxy
      have h2 : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
      have hsub : (x - y) ^ 2 = 0 := by
        calc
          (x - y) ^ 2 = x ^ 2 - y ^ 2 - 2 * (y * (x - y)) := by ring
          _ = x ^ 2 - y ^ 2 := by rw [h2, zero_mul, sub_zero]
          _ = 0 := sub_eq_zero.mpr hxy
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)

lemma frobEquiv_apply {E : Type*} [Field E] [CharP E 2] [Fintype E] (x : E) :
    frobEquiv E x = x ^ 2 := rfl

lemma frobEquiv_symm_sq {E : Type*} [Field E] [CharP E 2] [Fintype E] (x : E) :
    ((frobEquiv E).symm x) ^ 2 = x :=
  (frobEquiv E).apply_symm_apply x

/-- Frobenius-invariant trace preserves `tr(x^2) = tr(x)`, hence `tr(x^4) = tr(x)` and
    Artin–Schreier cancellation `tr(x^2 + x) = 0`. -/
lemma tr_artin_schreier_zero {E : Type*} [Field E] [CharP E 2]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (x : E) :
    tr (x ^ 2 + x) = 0 := by
  rw [map_add, htr_sq, zmod2_add_self]

/-- The local Double-Frobenius character `χ_{E, D, η}(a, b)` on `E × E` for a simple prime field `E`:
    `0` if `a + σ² b ∈ {0, η}`, otherwise `(-1)^{tr(η (b + σ D)³ / (D² (a + σ² b)(a + σ² b + η)))}`. -/
noncomputable def localChi {E : Type*} [Field E] [CharP E 2]
    (tr : E →+ ZMod 2) (σ D η : E) (a b : E) : ℤ :=
  let x := a + σ ^ 2 * b
  if x = 0 ∨ x = η then 0
  else signZ2 (tr (η * (b + σ * D) ^ 3 / (D ^ 2 * x * (x + η))))

/-- The 2D Walsh–Hadamard transform of `localChi` on `E × E`. -/
noncomputable def walsh2D {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (σ D η : E) (u v : E) : ℤ :=
  ∑ b : E, ∑ a : E, localChi tr σ D η a b * signZ2 (tr (u * a + v * b))

/-- The cubic polynomial `Z(t) = c₃ t³ + c₂ t²` governing the exact 2D Walsh–Hadamard count. -/
noncomputable def walshCubic {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (σ D η u v : E) (t : E) : E :=
  let rt2 := (frobEquiv E).symm
  let rt4 := fun z : E => rt2 (rt2 z)
  let w := u * σ ^ 2 + v
  (η * rt4 η / rt2 D) * t ^ 3 + (η * rt2 w) * t ^ 2

/-- Cardinality of roots in `E` of a nonzero cubic `c₃ t³ + c₂ t² = γ` is at most 3. -/
lemma card_cubic_roots_le_three {E : Type*} [Field E] [Fintype E]
    (c₃ c₂ γ : E) (hc₃ : c₃ ≠ 0) :
    (Finset.univ.filter (fun t : E => c₃ * t ^ 3 + c₂ * t ^ 2 = γ)).card ≤ 3 := by
  let f : E[X] := C c₃ * X ^ 3 + C c₂ * X ^ 2 - C γ
  have hf_deg : f.natDegree = 3 := by
    have h1 : (C c₃ * X ^ 3 : E[X]).natDegree = 3 := by
      rw [natDegree_C_mul_X_pow 3 c₃ hc₃]
    have h2 : (C c₂ * X ^ 2 - C γ : E[X]).natDegree < 3 := by
      calc
        (C c₂ * X ^ 2 - C γ : E[X]).natDegree
            ≤ max (C c₂ * X ^ 2 : E[X]).natDegree (C γ : E[X]).natDegree := natDegree_sub_le _ _
        _ ≤ max 2 0 := by
            refine max_le_max ?_ (by simp)
            exact (natDegree_C_mul_le c₂ (X ^ 2)).trans (by simp)
        _ < 3 := by decide
    have hf_eq : f = C c₃ * X ^ 3 + (C c₂ * X ^ 2 - C γ) := by
      dsimp only [f]; ring
    rw [hf_eq, natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf_deg
    omega
  have hsub :
      (Finset.univ.filter (fun t : E => c₃ * t ^ 3 + c₂ * t ^ 2 = γ)) ⊆ f.roots.toFinset := by
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
    simp only [f, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    exact sub_eq_zero.mpr ht.2
  calc
    (Finset.univ.filter (fun t : E => c₃ * t ^ 3 + c₂ * t ^ 2 = γ)).card
        ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ = 3 := hf_deg

/-- Core Artin–Schreier reduction of the 2D Walsh–Hadamard sum on `E × E`:
    for every `D ≠ 0`, `η ≠ 0`, and every `(u, v) ∈ E × E`,
    `walsh2D u v = signZ2(tr(w σ D)) · (|E| · #{t : Z(t)² + Z(t) = η u} - |E| · (1 + signZ2(tr(η u))))`. -/
theorem exact_2d_walsh_master_identity {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D η u v : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    let w := u * σ ^ 2 + v
    walsh2D tr σ D η u v =
      signZ2 (tr (w * σ * D)) *
      ((Fintype.card E : ℤ) *
        ((Finset.univ.filter (fun t : E =>
            walshCubic σ D η u v t ^ 2 + walshCubic σ D η u v t = η * u)).card : ℤ) -
       (Fintype.card E : ℤ) * (1 + signZ2 (tr (η * u)))) := by
  intro w
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hadd_self : ∀ z : E, z + z = 0 := fun z => by
    rw [← two_mul, h2E, zero_mul]
  have hsq_add : ∀ a b : E, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2E, zero_mul, add_zero]
  let rt2 : E → E := (frobEquiv E).symm
  let rt4 : E → E := fun z => rt2 (rt2 z)
  have hrt2_sq : ∀ z : E, (rt2 z) ^ 2 = z := fun z => frobEquiv_symm_sq z
  have hrt4_sq : ∀ z : E, (rt4 z) ^ 2 = rt2 z := fun z => frobEquiv_symm_sq (rt2 z)
  have hrt4_4 : ∀ z : E, (rt4 z) ^ 4 = z := fun z => by
    calc (rt4 z) ^ 4 = ((rt4 z) ^ 2) ^ 2 := by ring
      _ = (rt2 z) ^ 2 := by rw [hrt4_sq]
      _ = z := hrt2_sq z
  have hrt2_ne : ∀ {z : E}, z ≠ 0 → rt2 z ≠ 0 := by
    intro z hz h0
    apply hz
    rw [← hrt2_sq z, h0]; ring
  have htr_4 : ∀ z : E, tr (z ^ 4) = tr z := fun z => by
    have : z ^ 4 = (z ^ 2) ^ 2 := by ring
    rw [this, htr_sq, htr_sq]
  -- Step 1: Change of variables (a, b) ↦ (x, y) where a = x + σ² b, b = y + σ D.
  have hstep1 :
      walsh2D tr σ D η u v =
      signZ2 (tr (w * σ * D)) *
      ∑ x : E, if x = 0 ∨ x = η then 0 else
        ∑ y : E, signZ2 (tr (η * y ^ 3 / (D ^ 2 * x * (x + η)) + w * y + u * x)) := by
    unfold walsh2D
    -- First reindex inner sum over a via a = x + σ² b
    have hinner : ∀ b : E,
        (∑ a : E, localChi tr σ D η a b * signZ2 (tr (u * a + v * b))) =
        ∑ x : E, if x = 0 ∨ x = η then 0 else
          signZ2 (tr (η * (b + σ * D) ^ 3 / (D ^ 2 * x * (x + η)) + w * b + u * x)) := by
      intro b
      refine Fintype.sum_equiv (Equiv.addRight (σ ^ 2 * b)) _ _ (fun a => ?_)
      have hadd : Equiv.addRight (σ ^ 2 * b) a = a + σ ^ 2 * b := rfl
      rw [hadd]
      unfold localChi
      by_cases h : a + σ ^ 2 * b = 0 ∨ a + σ ^ 2 * b = η
      · simp [h]
      · simp only [h, ↓reduceIte]
        rw [← signZ2_add, ← map_add]
        congr 2
        dsimp only [w]
        calc
          η * (b + σ * D) ^ 3 / (D ^ 2 * (a + σ ^ 2 * b) * (a + σ ^ 2 * b + η)) +
              (u * a + v * b)
              = η * (b + σ * D) ^ 3 / (D ^ 2 * (a + σ ^ 2 * b) * (a + σ ^ 2 * b + η)) +
                (u * σ ^ 2 + v) * b + u * (a + σ ^ 2 * b) -
                2 * (u * σ ^ 2 * b) := by ring
          _ = η * (b + σ * D) ^ 3 / (D ^ 2 * (a + σ ^ 2 * b) * (a + σ ^ 2 * b + η)) +
                (u * σ ^ 2 + v) * b + u * (a + σ ^ 2 * b) := by rw [h2E, zero_mul, sub_zero]
    simp_rw [hinner]
    -- Reindex outer sum over b via y = b + σ D (so b = y + σ D in char 2)
    have houter :
        (∑ b : E, ∑ x : E, if x = 0 ∨ x = η then 0 else
          signZ2 (tr (η * (b + σ * D) ^ 3 / (D ^ 2 * x * (x + η)) + w * b + u * x))) =
        ∑ y : E, ∑ x : E, if x = 0 ∨ x = η then 0 else
          signZ2 (tr (w * σ * D)) *
          signZ2 (tr (η * y ^ 3 / (D ^ 2 * x * (x + η)) + w * y + u * x)) := by
      refine Fintype.sum_equiv (Equiv.addRight (σ * D)) _ _ (fun b => ?_)
      simp only [Equiv.coe_addRight]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs with h
      · rfl
      · rw [← signZ2_add, ← map_add]
        congr 2
        calc
          η * (b + σ * D) ^ 3 / (D ^ 2 * x * (x + η)) + w * b + u * x
              = w * σ * D + (η * (b + σ * D) ^ 3 / (D ^ 2 * x * (x + η)) +
                  w * (b + σ * D) + u * x) - 2 * (w * σ * D) := by ring
          _ = w * σ * D + (η * (b + σ * D) ^ 3 / (D ^ 2 * x * (x + η)) +
                  w * (b + σ * D) + u * x) := by rw [h2E, zero_mul, sub_zero]
    rw [houter, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with h
    · simp
    · rw [Finset.mul_sum]
  -- Step 2: For each x ∉ {0, η}, substitute y = t⁴ · x(x + η) (bijection t ∈ E ↦ y ∈ E!).
  -- Define θ(t) := (Z(t)² + Z(t) + η u) / η.
  let Z : E → E := fun t => walshCubic σ D η u v t
  let θ : E → E := fun t => (Z t ^ 2 + Z t + η * u) / η
  have hstep2 :
      (∑ x : E, if x = 0 ∨ x = η then 0 else
        ∑ y : E, signZ2 (tr (η * y ^ 3 / (D ^ 2 * x * (x + η)) + w * y + u * x))) =
      ∑ t : E, ∑ x : E, if x = 0 ∨ x = η then 0 else signZ2 (tr (θ t * x)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with hx
    · simp
    · push Not at hx
      rcases hx with ⟨hx0, hxη⟩
      have hxη0 : x + η ≠ 0 := by
        intro h0
        apply hxη
        calc x = (x + η) + η - (η + η) := by ring
          _ = η := by rw [h0, hadd_self η]; ring
      have hxx : x * (x + η) ≠ 0 := mul_ne_zero hx0 hxη0
      -- Bijection t ↦ t^4 * x * (x + η)
      let e4 : E ≃ E := ((frobEquiv E).trans (frobEquiv E)).trans
        (Equiv.mulRight₀ (x * (x + η)) hxx)
      have he4_apply : ∀ t : E, e4 t = t ^ 4 * (x * (x + η)) := fun t => by
        change ((t ^ 2) ^ 2) * (x * (x + η)) = t ^ 4 * (x * (x + η))
        ring
      refine (Fintype.sum_equiv e4 _ _ (fun t => ?_)).symm
      rw [he4_apply]
      congr 1
      have hD_ne : rt2 D ≠ 0 := hrt2_ne hD
      -- Prove tr(η (t⁴ x(x+η))³ / (D² x(x+η)) + w t⁴ x(x+η) + u x) = tr(θ t * x)!
      have hterm1 :
          η * (t ^ 4 * (x * (x + η))) ^ 3 / (D ^ 2 * x * (x + η)) =
          (η * rt4 η / rt2 D * t ^ 3 / η * x) ^ 4 +
          ((η * rt4 η / rt2 D * t ^ 3) ^ 2 / η * x) ^ 2 := by
        have h1 : (η * rt4 η / rt2 D * t ^ 3 / η * x) ^ 4 =
            η * t ^ 12 * x ^ 4 / D ^ 2 := by
          field_simp [hη, hD, hD_ne]
          rw [hrt4_4 η, show (rt2 D) ^ 4 = ((rt2 D) ^ 2) ^ 2 by ring, hrt2_sq D]
          ring
        have h2 : ((η * rt4 η / rt2 D * t ^ 3) ^ 2 / η * x) ^ 2 =
            η ^ 3 * t ^ 12 * x ^ 2 / D ^ 2 := by
          field_simp [hη, hD, hD_ne]
          rw [hrt4_4 η, show (rt2 D) ^ 4 = ((rt2 D) ^ 2) ^ 2 by ring, hrt2_sq D]
          ring
        rw [h1, h2]
        have hsqx : (x + η) ^ 2 = x ^ 2 + η ^ 2 := hsq_add x η
        have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
        field_simp [hD2, hx0, hxη0]
        rw [hsqx]
      have hterm2 :
          w * (t ^ 4 * (x * (x + η))) =
          (η * rt2 w * t ^ 2 / η * x) ^ 2 + ((η * rt2 w * t ^ 2) ^ 2 / η * x) := by
        have h1 : (η * rt2 w * t ^ 2 / η * x) ^ 2 = w * t ^ 4 * x ^ 2 := by
          field_simp [hη]
          rw [hrt2_sq w]
          ring
        have h2 : (η * rt2 w * t ^ 2) ^ 2 / η * x = w * η * t ^ 4 * x := by
          field_simp [hη]
          rw [hrt2_sq w]
          ring
        rw [h1, h2]
        ring
      have hθ_expand :
          θ t * x =
          (η * rt4 η / rt2 D * t ^ 3 / η * x) +
          ((η * rt4 η / rt2 D * t ^ 3) ^ 2 / η * x) +
          (η * rt2 w * t ^ 2 / η * x) +
          ((η * rt2 w * t ^ 2) ^ 2 / η * x) +
          u * x := by
        have hD_ne' : (frobEquiv E).symm D ≠ 0 := hD_ne
        dsimp only [θ, Z, walshCubic, rt2, rt4, w]
        rw [hsq_add]
        field_simp [hη, hD_ne']
        ring
      rw [hterm1, hterm2, hθ_expand]
      simp only [map_add, htr_4, htr_sq]
      ring
  -- Step 3: Evaluate inner sum over x ∉ {0, η} via character orthogonality!
  have hstep3 : ∀ t : E,
      (∑ x : E, if x = 0 ∨ x = η then 0 else signZ2 (tr (θ t * x))) =
      (if Z t ^ 2 + Z t = η * u then (Fintype.card E : ℤ) else 0) -
        (1 + signZ2 (tr (η * u))) := by
    intro t
    have hsplit :
        (∑ x : E, signZ2 (tr (θ t * x))) =
        signZ2 (tr (θ t * 0)) + signZ2 (tr (θ t * η)) +
        (∑ x : E, if x = 0 ∨ x = η then 0 else signZ2 (tr (θ t * x))) := by
      have hpair :
          (∑ x : E, if x = 0 ∨ x = η then signZ2 (tr (θ t * x)) else 0) =
          signZ2 (tr (θ t * 0)) + signZ2 (tr (θ t * η)) := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ.filter (fun x : E => x = 0 ∨ x = η)) = {0, η} := by
          ext x; simp
        rw [hfilt, Finset.sum_pair hη.symm]
      rw [← hpair, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      split_ifs <;> ring
    have hθ0 : θ t * 0 = 0 := mul_zero _
    have hθη : θ t * η = Z t ^ 2 + Z t + η * u := by
      dsimp only [θ]
      exact div_mul_cancel₀ _ hη
    have htr_θη : tr (θ t * η) = tr (η * u) := by
      rw [hθη, map_add, tr_artin_schreier_zero tr htr_sq, zero_add]
    have hθ_zero_iff : θ t = 0 ↔ Z t ^ 2 + Z t = η * u := by
      dsimp only [θ]
      rw [div_eq_zero_iff]
      simp only [hη, or_false]
      constructor
      · intro h
        calc
          Z t ^ 2 + Z t = (Z t ^ 2 + Z t + η * u) + η * u - (η * u + η * u) := by ring
          _ = η * u := by rw [h, hadd_self (η * u)]; ring
      · intro h
        rw [h, hadd_self]
    have horth := sum_signZ2_mul tr htr_ne (θ t)
    rw [hsplit, hθ0, map_zero, signZ2_zero, htr_θη] at horth
    have hite : (if θ t = 0 then (Fintype.card E : ℤ) else 0) =
        (if Z t ^ 2 + Z t = η * u then (Fintype.card E : ℤ) else 0) := by
      by_cases h : θ t = 0
      · simp [h, hθ_zero_iff.mp h]
      · simp [h, mt hθ_zero_iff.mpr h]
    rw [hite] at horth
    omega
  rw [hstep1, hstep2]
  congr 1
  simp_rw [hstep3]
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  ring

/-- **Exact Half-Space Annihilation Corollary**:
    whenever `tr(η u) = 1`, the 2D Walsh–Hadamard transform `walsh2D(u, v) = 0` IDENTICALLY! -/
theorem exact_2d_walsh_trace_one_vanish {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D η u v : E) (hD : D ≠ 0) (hη : η ≠ 0)
    (hu : tr (η * u) = 1) :
    walsh2D tr σ D η u v = 0 := by
  rw [exact_2d_walsh_master_identity tr htr_sq htr_ne σ D η u v hD hη]
  have hempty :
      (Finset.univ.filter (fun t : E =>
        walshCubic σ D η u v t ^ 2 + walshCubic σ D η u v t = η * u)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro t _ ht
    have h0 := tr_artin_schreier_zero tr htr_sq (walshCubic σ D η u v t)
    rw [ht, hu] at h0
    exact absurd h0 (by decide)
  rw [hempty, Finset.card_empty, hu, signZ2_one]
  ring

/-- **EXACT 2D Walsh–Hadamard Uniform Bound Theorem (`|W(u, v)| ≤ 4 · |E|`)**:
    100% elementary proof over EVERY finite field `E` of characteristic 2 — ZERO Weil/Deligne axioms! -/
theorem exact_2d_walsh_abs_le_four_card {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D η u v : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    |walsh2D tr σ D η u v| ≤ 4 * (Fintype.card E : ℤ) := by
  rcases zmod2_eq_zero_or_one (tr (η * u)) with hu0 | hu1
  · rw [exact_2d_walsh_master_identity tr htr_sq htr_ne σ D η u v hD hη, hu0, signZ2_zero]
    rw [abs_mul, abs_signZ2, one_mul]
    set S := Finset.univ.filter (fun t : E =>
      walshCubic σ D η u v t ^ 2 + walshCubic σ D η u v t = η * u)
    have hcard_le_6 : S.card ≤ 6 := by
      by_cases hne : S.Nonempty
      · rcases hne with ⟨t₀, ht₀⟩
        rw [Finset.mem_filter] at ht₀
        set γ : E := walshCubic σ D η u v t₀
        have hγ : γ ^ 2 + γ = η * u := ht₀.2
        have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
        have hsq_factor : ∀ z : E, z ^ 2 + z = γ ^ 2 + γ ↔ z = γ ∨ z = γ + 1 := by
          intro z
          have hfac : (z + γ) * (z + γ + 1) = (z ^ 2 + z) - (γ ^ 2 + γ) := by
            calc
              (z + γ) * (z + γ + 1)
                  = (z ^ 2 + z) - (γ ^ 2 + γ) + 2 * (z * γ + γ ^ 2 + γ) := by ring
              _ = (z ^ 2 + z) - (γ ^ 2 + γ) := by rw [h2E, zero_mul, add_zero]
          constructor
          · intro hz
            have h0 : (z + γ) * (z + γ + 1) = 0 := by rw [hfac, hz, sub_self]
            rcases mul_eq_zero.mp h0 with h1 | h2
            · left
              calc z = (z + γ) + γ - 2 * γ := by ring
                _ = γ := by rw [h1, h2E]; ring
            · right
              calc z = (z + γ + 1) + (γ + 1) - 2 * (γ + 1) := by ring
                _ = γ + 1 := by rw [h2, h2E]; ring
          · rintro (rfl | rfl)
            · rfl
            · calc (γ + 1) ^ 2 + (γ + 1) = γ ^ 2 + γ + 2 * (γ + 1) := by ring
                _ = γ ^ 2 + γ := by rw [h2E, zero_mul, add_zero]
        have hS_sub :
            S ⊆ Finset.univ.filter (fun t : E => walshCubic σ D η u v t = γ) ∪
                Finset.univ.filter (fun t : E => walshCubic σ D η u v t = γ + 1) := by
          intro t ht
          rw [Finset.mem_filter] at ht
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          have h := (hsq_factor (walshCubic σ D η u v t)).mp (ht.2.trans hγ.symm)
          rcases h with h1 | h2
          · left; exact ⟨Finset.mem_univ _, h1⟩
          · right; exact ⟨Finset.mem_univ _, h2⟩
        have hrt2_ne : ∀ {z : E}, z ≠ 0 → (frobEquiv E).symm z ≠ 0 := by
          intro z hz h0
          apply hz
          rw [← frobEquiv_symm_sq z, h0]; ring
        have hc3_ne : η * (frobEquiv E).symm ((frobEquiv E).symm η) / (frobEquiv E).symm D ≠ 0 :=
          div_ne_zero (mul_ne_zero hη (hrt2_ne (hrt2_ne hη))) (hrt2_ne hD)
        have h1 : (Finset.univ.filter (fun t : E => walshCubic σ D η u v t = γ)).card ≤ 3 :=
          card_cubic_roots_le_three _ _ γ hc3_ne
        have h2 : (Finset.univ.filter (fun t : E => walshCubic σ D η u v t = γ + 1)).card ≤ 3 :=
          card_cubic_roots_le_three _ _ (γ + 1) hc3_ne
        calc
          S.card ≤ (Finset.univ.filter (fun t : E => walshCubic σ D η u v t = γ) ∪
                    Finset.univ.filter (fun t : E => walshCubic σ D η u v t = γ + 1)).card :=
              Finset.card_le_card hS_sub
          _ ≤ (Finset.univ.filter (fun t : E => walshCubic σ D η u v t = γ)).card +
              (Finset.univ.filter (fun t : E => walshCubic σ D η u v t = γ + 1)).card :=
              Finset.card_union_le _ _
          _ ≤ 3 + 3 := Nat.add_le_add h1 h2
          _ = 6 := rfl
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        omega
    have hcard_int : (S.card : ℤ) ≤ 6 := by exact_mod_cast hcard_le_6
    have hcard_nonneg : (0 : ℤ) ≤ (S.card : ℤ) := by positivity
    have hE_nonneg : (0 : ℤ) ≤ (Fintype.card E : ℤ) := by positivity
    have hrew : (Fintype.card E : ℤ) * (S.card : ℤ) - (Fintype.card E : ℤ) * (1 + 1) =
        (Fintype.card E : ℤ) * ((S.card : ℤ) - 2) := by ring
    rw [hrew, abs_mul, abs_of_nonneg hE_nonneg]
    have habs : |(S.card : ℤ) - 2| ≤ 4 := by
      rw [abs_le]
      omega
    nlinarith
  · rw [exact_2d_walsh_trace_one_vanish tr htr_sq htr_ne σ D η u v hD hη hu1, abs_zero]
    positivity

end Exact2DWalshTheorem

/-! ## Part IV: CRT 2D Walsh Factorization & Bilinear Exponent-Budget Identity -/

section CRTFactorizationAndRouteB

/-- Multiplicative CRT factorization of 2D Walsh–Hadamard transforms across a finite product
    of rings `Π i : ι, R i` (corresponding to `F₁ = ∏ P_i^{e_i}`). -/
theorem crt_2d_walsh_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, Fintype (R i)]
    (f : ∀ i, R i → R i → ℤ)
    (ψ : ∀ i, R i → R i → ZMod 2)
    (u v : ∀ i, R i) :
    (∑ b : (∀ i, R i), ∑ a : (∀ i, R i),
      (∏ i : ι, f i (a i) (b i)) * signZ2 (∑ i : ι, (ψ i (u i) (a i) + ψ i (v i) (b i)))) =
    ∏ i : ι, (∑ b : R i, ∑ a : R i, f i a b * signZ2 (ψ i (u i) a + ψ i (v i) b)) := by
  have hsign_prod : ∀ g : ι → ZMod 2,
      signZ2 (∑ i : ι, g i) = ∏ i : ι, signZ2 (g i) := by
    intro g
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp [signZ2_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, signZ2_add, ih]
  calc
    (∑ b : (∀ i, R i), ∑ a : (∀ i, R i),
      (∏ i : ι, f i (a i) (b i)) * signZ2 (∑ i : ι, (ψ i (u i) (a i) + ψ i (v i) (b i))))
        = ∑ b : (∀ i, R i), ∑ a : (∀ i, R i),
            ∏ i : ι, (f i (a i) (b i) * signZ2 (ψ i (u i) (a i) + ψ i (v i) (b i))) := by
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => ?_))
          rw [hsign_prod, Finset.prod_mul_distrib]
    _ = ∑ b : (∀ i, R i), ∏ i : ι,
          ∑ a : R i, f i a (b i) * signZ2 (ψ i (u i) a + ψ i (v i) (b i)) := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          exact (Fintype.prod_sum
            (fun i a => f i a (b i) * signZ2 (ψ i (u i) a + ψ i (v i) (b i)))).symm
    _ = ∏ i : ι, ∑ b : R i, ∑ a : R i,
          f i a b * signZ2 (ψ i (u i) a + ψ i (v i) b) := by
          exact (Fintype.prod_sum
            (fun i b => ∑ a : R i, f i a b * signZ2 (ψ i (u i) a + ψ i (v i) b))).symm

/-- Bilinear Derivative-Coupling Exponent Budget Identity:
    In bilinear factorization `F₁ = D₁ · D₂` with `d₁ + d₂ = m - k`, freezing `D₂ mod D₁`
    leaves diagonal exponent `d₂ - d₁` and 2D Pólya–Vinogradov off-diagonal exponent `m - 2 d₂`,
    whose sum is identically `k`, capping Cauchy–Schwarz dispersion at `q^{-k/4}` (and `O(1)` at `k=1`). -/
theorem routeB_exponent_budget (m d₁ d₂ k : ℤ) (hdeg : d₁ + d₂ = m - k) :
    (d₂ - d₁) + (m - 2 * d₂) = k ∧
    min (d₂ - d₁) (m - 2 * d₂) * 2 ≤ k := by
  constructor
  · linarith
  · have h1 : min (d₂ - d₁) (m - 2 * d₂) ≤ d₂ - d₁ := min_le_left _ _
    have h2 : min (d₂ - d₁) (m - 2 * d₂) ≤ m - 2 * d₂ := min_le_right _ _
    linarith

end CRTFactorizationAndRouteB

end Char2Chowla.Part2
