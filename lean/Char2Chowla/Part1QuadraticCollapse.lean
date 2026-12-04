import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-!
# Part 1: Characteristic-2 Frobenius-Split Quadratic Collapse Core Kernel

Standalone complete, zero-custom-axioms Lean 4.36 module formalizing:
1. **Part I**: Characteristic-2 Frobenius-split squarefreeness equivalence
   `Squarefree (F₀² + X · F₁²) ↔ IsCoprime F₀ F₁` over every finite field `K` of char 2
   (including `F₂`, `F₄`, `F₈`, ..., `F_{2^r}`), plus simultaneous coset-pair squarefreeness
   for `(R + F₁ · Q)² + X · F₁²` and its shift by `h₀²`.
2. **Part II**: Algebraic core of the Quadratic Collapse Theorem:
   - Char-2 cubic-to-quadratic collapse `(u + v)³ + u³ + v³ = u²v + uv²` and vanishing
     of the third discrete difference `D_{u₁} D_{u₂} D_{u₃} (x ↦ x³) = 0`,
   - Bilinear polar form and third-difference vanishing for `Q ↦ ℓ(c · Q³)`,
   - Hensel derivative identity `F₁ F₁' + G' = (R')² + (F₁')²(Q² + X) + F₁²(Q')²` and
     exact derivative cancellation `(F₁ Q)' R + F₁ Q R' = R F₁' Q + F₁(R Q' + R' Q)`,
   - Mod-8 Witt/Stickelberger discriminant arithmetic in `ZMod 8`.
3. **Part III**: Exact Dickson character-sum evaluation theorem for arbitrary `F₂`-quadratic
   forms on finite-dimensional `F₂`-vector spaces:
   - `dickson_char_sum_sq`: Weyl-differencing exact evaluation of `(∑ x, (-1)^{q(x)})²`,
   - `alternating_rank_even_aux`: symplectic rank `dim(V) - dim(ker B) = 2ρ` is even,
   - `dickson_char_sum_exact`: `|∑ x, (-1)^{q(x)}| = 0 ∨ |∑ x, (-1)^{q(x)}| = 2^{N - ρ}`.
4. **Part IV**: Symplectic rank lower bound (`symplectic_rank_lower_bound`) used in the derivative-bounded Chowla theorem.
-/

open Polynomial Finset Module

namespace Char2Chowla.Part1

/-! ## Part I: Frobenius-Split Squarefreeness in Characteristic 2 -/

section FrobeniusSplit

variable {K : Type*} [Field K] [CharP K 2]

lemma char2_two_eq_zero_poly : (2 : K[X]) = 0 := by
  have h : ((2 : ℕ) : K[X]) = 0 := by
    rw [← C_eq_natCast, CharP.cast_eq_zero K 2, map_zero]
  simpa using h

lemma char2_add_self_poly (p : K[X]) : p + p = 0 := by
  rw [← two_mul, char2_two_eq_zero_poly, zero_mul]

lemma char2_deriv_sq (p : K[X]) : (p ^ 2).derivative = 0 := by
  rw [sq, derivative_mul, mul_comm p.derivative p, char2_add_self_poly]

/-- Fast elementary helper: `IsCoprime (a + z * b) b ↔ IsCoprime a b`. -/
lemma isCoprime_add_mul_iff {R : Type*} [CommRing R] (a b z : R) :
    IsCoprime (a + z * b) b ↔ IsCoprime a b := by
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨u, u * z + v, by linear_combination huv⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨u, v - u * z, by linear_combination huv⟩

/-- In characteristic 2, the derivative of `F₀² + X · F₁²` is identically `F₁²`. -/
theorem frobenius_split_derivative (F₀ F₁ : K[X]) :
    (F₀ ^ 2 + X * F₁ ^ 2).derivative = F₁ ^ 2 := by
  rw [derivative_add, char2_deriv_sq, zero_add, derivative_mul, derivative_X, one_mul,
    char2_deriv_sq, mul_zero, add_zero]

/-- In characteristic 2, `F₀² + X · F₁²` is separable iff `F₀` and `F₁` are coprime. -/
theorem frobenius_split_separable_iff_isCoprime (F₀ F₁ : K[X]) :
    Separable (F₀ ^ 2 + X * F₁ ^ 2) ↔ IsCoprime F₀ F₁ := by
  rw [Polynomial.Separable, frobenius_split_derivative, isCoprime_add_mul_iff]
  exact IsCoprime.pow_iff (m := 2) (n := 2) (by decide) (by decide)

/-- Over any finite field of characteristic 2 (every `𝔽_{2^r}`, including `𝔽₂`),
    `F₀² + X · F₁²` is squarefree iff `F₀` and `F₁` are coprime. -/
theorem frobenius_split_squarefree_iff_isCoprime [Finite K] (F₀ F₁ : K[X]) :
    Squarefree (F₀ ^ 2 + X * F₁ ^ 2) ↔ IsCoprime F₀ F₁ := by
  rw [← PerfectField.separable_iff_squarefree, frobenius_split_separable_iff_isCoprime]

/-- Along any Frobenius-split coset `F₀ = R + F₁ · Q` with `gcd(R, F₁) = gcd(R + h₀, F₁) = 1`,
    both `F_Q` and `F_Q + h₀²` are automatically squarefree for every `Q`. -/
theorem frobenius_split_coset_pair_squarefree [Finite K] (F₁ R h₀ Q : K[X])
    (hR : IsCoprime R F₁) (hRh : IsCoprime (R + h₀) F₁) :
    Squarefree ((R + F₁ * Q) ^ 2 + X * F₁ ^ 2) ∧
    Squarefree (((R + F₁ * Q) ^ 2 + X * F₁ ^ 2) + h₀ ^ 2) := by
  have h1 : IsCoprime (R + F₁ * Q) F₁ := by
    rw [mul_comm F₁ Q]
    exact (isCoprime_add_mul_iff R F₁ Q).2 hR
  have h2 : IsCoprime (R + h₀ + F₁ * Q) F₁ := by
    rw [mul_comm F₁ Q]
    exact (isCoprime_add_mul_iff (R + h₀) F₁ Q).2 hRh
  have hshift :
      ((R + F₁ * Q) ^ 2 + X * F₁ ^ 2) + h₀ ^ 2 = (R + h₀ + F₁ * Q) ^ 2 + X * F₁ ^ 2 := by
    have h2zero : (2 : K[X]) = 0 := char2_two_eq_zero_poly
    calc
      ((R + F₁ * Q) ^ 2 + X * F₁ ^ 2) + h₀ ^ 2
          = (R + h₀ + F₁ * Q) ^ 2 + X * F₁ ^ 2 + 2 * (-(R + F₁ * Q) * h₀) := by ring
      _ = (R + h₀ + F₁ * Q) ^ 2 + X * F₁ ^ 2 := by rw [h2zero, zero_mul, add_zero]
  refine ⟨(frobenius_split_squarefree_iff_isCoprime _ _).2 h1, ?_⟩
  rw [hshift]
  exact (frobenius_split_squarefree_iff_isCoprime _ _).2 h2

end FrobeniusSplit

/-! ## Part II: Quadratic Collapse Algebraic Core (Char-2 Cubic Collapse, Hensel Identity & Mod-8 Lift) -/

section AlgebraicCore

variable {A : Type*} [CommRing A] [CharP A 2]

lemma char2_two_eq_zero : (2 : A) = 0 := by
  exact_mod_cast CharP.cast_eq_zero A 2

lemma char2_add_self (a : A) : a + a = 0 := by
  rw [← two_mul, char2_two_eq_zero, zero_mul]

/-- Fundamental char-2 cubic polarization identity: `(u + v)³ + u³ + v³ = u²v + uv²`. -/
theorem char2_cube_polar (u v : A) :
    (u + v) ^ 3 + u ^ 3 + v ^ 3 = u ^ 2 * v + u * v ^ 2 := by
  have h2 : (2 : A) = 0 := char2_two_eq_zero
  calc
    (u + v) ^ 3 + u ^ 3 + v ^ 3
        = u ^ 2 * v + u * v ^ 2 + 2 * (u ^ 3 + u ^ 2 * v + u * v ^ 2 + v ^ 3) := by ring
    _ = u ^ 2 * v + u * v ^ 2 := by rw [h2, zero_mul, add_zero]

/-- In any commutative ring of characteristic 2, the third discrete difference of `x ↦ x³`
    vanishes identically. -/
theorem char2_cube_third_diff_eq_zero (x u₁ u₂ u₃ : A) :
    (x + u₁ + u₂ + u₃) ^ 3 + (x + u₁ + u₂) ^ 3 + (x + u₁ + u₃) ^ 3 + (x + u₂ + u₃) ^ 3 +
    (x + u₁) ^ 3 + (x + u₂) ^ 3 + (x + u₃) ^ 3 + x ^ 3 = 0 := by
  have h2 : (2 : A) = 0 := char2_two_eq_zero
  calc
    (x + u₁ + u₂ + u₃) ^ 3 + (x + u₁ + u₂) ^ 3 + (x + u₁ + u₃) ^ 3 + (x + u₂ + u₃) ^ 3 +
    (x + u₁) ^ 3 + (x + u₂) ^ 3 + (x + u₃) ^ 3 + x ^ 3
        = 2 * (4 * x ^ 3 + 6 * x ^ 2 * u₁ + 6 * x ^ 2 * u₂ + 6 * x ^ 2 * u₃ +
               6 * x * u₁ ^ 2 + 6 * x * u₂ ^ 2 + 6 * x * u₃ ^ 2 +
               6 * x * u₁ * u₂ + 6 * x * u₁ * u₃ + 6 * x * u₂ * u₃ +
               2 * u₁ ^ 3 + 2 * u₂ ^ 3 + 2 * u₃ ^ 3 +
               3 * u₁ ^ 2 * u₂ + 3 * u₁ ^ 2 * u₃ + 3 * u₁ * u₂ ^ 2 +
               3 * u₁ * u₃ ^ 2 + 3 * u₂ ^ 2 * u₃ + 3 * u₂ * u₃ ^ 2 +
               3 * u₁ * u₂ * u₃) := by ring
    _ = 0 := by rw [h2, zero_mul]

/-- Any `𝔽₂`-linear functional `ℓ : A →+ ZMod 2` composed with `Q ↦ c · Q³` has exact
    alternating bilinear polar form `(U, V) ↦ ℓ(c · (U V² + U² V))` and identically
    vanishing third discrete difference. -/
theorem char2_cubic_trace_polar (ℓ : A →+ ZMod 2) (c Q U V : A) :
    ℓ (c * (Q + U + V) ^ 3) + ℓ (c * (Q + U) ^ 3) + ℓ (c * (Q + V) ^ 3) + ℓ (c * Q ^ 3) =
    ℓ (c * (U * V ^ 2 + U ^ 2 * V)) := by
  rw [← map_add, ← map_add, ← map_add]
  congr 1
  have h2 : (2 : A) = 0 := char2_two_eq_zero
  calc
    c * (Q + U + V) ^ 3 + c * (Q + U) ^ 3 + c * (Q + V) ^ 3 + c * Q ^ 3
        = c * (U * V ^ 2 + U ^ 2 * V) +
          2 * c * (2 * Q ^ 3 + 3 * Q ^ 2 * U + 3 * Q ^ 2 * V + 3 * Q * U ^ 2 +
                   3 * Q * V ^ 2 + 3 * Q * U * V + U ^ 3 + V ^ 3 + U ^ 2 * V + U * V ^ 2) := by
          ring
    _ = c * (U * V ^ 2 + U ^ 2 * V) := by rw [h2, zero_mul, zero_mul, add_zero]

theorem char2_cubic_trace_third_diff (ℓ : A →+ ZMod 2) (c Q U₁ U₂ U₃ : A) :
    ℓ (c * (Q + U₁ + U₂ + U₃) ^ 3) + ℓ (c * (Q + U₁ + U₂) ^ 3) +
    ℓ (c * (Q + U₁ + U₃) ^ 3) + ℓ (c * (Q + U₂ + U₃) ^ 3) +
    ℓ (c * (Q + U₁) ^ 3) + ℓ (c * (Q + U₂) ^ 3) +
    ℓ (c * (Q + U₃) ^ 3) + ℓ (c * Q ^ 3) = 0 := by
  repeat rw [← map_add]
  have hfactor :
      c * (Q + U₁ + U₂ + U₃) ^ 3 + c * (Q + U₁ + U₂) ^ 3 +
      c * (Q + U₁ + U₃) ^ 3 + c * (Q + U₂ + U₃) ^ 3 +
      c * (Q + U₁) ^ 3 + c * (Q + U₂) ^ 3 +
      c * (Q + U₃) ^ 3 + c * Q ^ 3 =
      c * ((Q + U₁ + U₂ + U₃) ^ 3 + (Q + U₁ + U₂) ^ 3 + (Q + U₁ + U₃) ^ 3 + (Q + U₂ + U₃) ^ 3 +
           (Q + U₁) ^ 3 + (Q + U₂) ^ 3 + (Q + U₃) ^ 3 + Q ^ 3) := by ring
  rw [hfactor, char2_cube_third_diff_eq_zero, mul_zero, map_zero]

/-- Exact Hensel derivative identity in `K[X]` (char 2):
    for `F₀ = R + F₁ Q` and `G = F₀ F₀' + X F₁ F₁'`,
    `F₁ F₁' + G' = (R')² + (F₁')² (Q² + X) + F₁² (Q')²`. -/
theorem char2_hensel_derivative_identity {K : Type*} [Field K] [CharP K 2]
    (F₁ R Q : K[X]) :
    let F₀ := R + F₁ * Q
    let G := F₀ * F₀.derivative + X * F₁ * F₁.derivative
    F₁ * F₁.derivative + G.derivative =
      R.derivative ^ 2 + F₁.derivative ^ 2 * (Q ^ 2 + X) + F₁ ^ 2 * Q.derivative ^ 2 := by
  intro F₀ G
  have h2 : (2 : K[X]) = 0 := char2_two_eq_zero_poly
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have hderiv2 : ∀ p : K[X], p.derivative.derivative = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp [hp, hq]
    | monomial n a =>
      simp only [derivative_monomial]
      cases n with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ k =>
          have hmul : a * ((k + 1 + 1 : ℕ) : K) * ((k + 1 : ℕ) : K) = 0 := by
            rcases Nat.even_or_odd (k + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hk1 : ((k + 1 : ℕ) : K) = 0 := by
                rw [ht, Nat.cast_add, ← two_mul, h2K, zero_mul]
              rw [hk1, mul_zero]
            · have hk2 : ((k + 1 + 1 : ℕ) : K) = 0 := by
                have h2t : k + 1 + 1 = (t + 1) + (t + 1) := by omega
                rw [h2t, Nat.cast_add, ← two_mul, h2K, zero_mul]
              rw [hk2, mul_zero, zero_mul]
          simp only [Nat.add_sub_cancel]
          rw [hmul, monomial_zero_right]
  have hG' : G.derivative = F₀.derivative ^ 2 + F₁ * F₁.derivative + X * F₁.derivative ^ 2 := by
    dsimp only [G]
    rw [derivative_add, derivative_mul, derivative_mul, derivative_mul, derivative_X,
      hderiv2 F₀, hderiv2 F₁]
    ring
  have hF0' : F₀.derivative = R.derivative + F₁.derivative * Q + F₁ * Q.derivative := by
    dsimp only [F₀]
    rw [derivative_add, derivative_mul]
    ring
  rw [hG', hF0']
  calc
    F₁ * F₁.derivative +
        ((R.derivative + F₁.derivative * Q + F₁ * Q.derivative) ^ 2 +
          F₁ * F₁.derivative + X * F₁.derivative ^ 2)
        = R.derivative ^ 2 + F₁.derivative ^ 2 * (Q ^ 2 + X) + F₁ ^ 2 * Q.derivative ^ 2 +
          2 * (F₁ * F₁.derivative + R.derivative * F₁.derivative * Q +
               R.derivative * F₁ * Q.derivative + F₁.derivative * Q * F₁ * Q.derivative) := by
          ring
    _ = R.derivative ^ 2 + F₁.derivative ^ 2 * (Q ^ 2 + X) + F₁ ^ 2 * Q.derivative ^ 2 := by
        rw [h2, zero_mul, add_zero]

/-- Exact derivative numerator identity canceling the cubic term in `(1/2) Tr_E(X)`. -/
theorem char2_exact_derivative_numerator {K : Type*} [Field K] [CharP K 2]
    (F₁ R Q : K[X]) :
    (F₁ * Q).derivative * R + (F₁ * Q) * R.derivative =
      R * F₁.derivative * Q + F₁ * (R * Q.derivative + R.derivative * Q) := by
  rw [derivative_mul]
  ring

/-- Mod-8 Witt/Stickelberger discriminant unit multiplication and Artin-Schreier square invariance. -/
theorem mod8_unit_mul (a b c d : ZMod 8) :
    (1 + 2 * a + 4 * b) * (1 + 2 * c + 4 * d) =
      1 + 2 * (a + c) + 4 * (b + d + a * c) := by
  have h8 : (8 : ZMod 8) = 0 := by decide
  have h16 : (16 : ZMod 8) = 0 := by decide
  calc
    (1 + 2 * a + 4 * b) * (1 + 2 * c + 4 * d)
        = 1 + 2 * (a + c) + 4 * (b + d + a * c) +
          8 * (a * d + b * c) + 16 * (b * d) := by ring
    _ = 1 + 2 * (a + c) + 4 * (b + d + a * c) := by
        rw [h8, h16, zero_mul, zero_mul, add_zero, add_zero]

theorem mod8_sq_artin_schreier (u : ZMod 8) :
    (1 + 2 * u) ^ 2 = 1 + 4 * (u + u ^ 2) := by
  ring

end AlgebraicCore

/-! ## Part III: Exact Dickson Character-Sum Evaluation Theorem over `𝔽₂` -/

section DicksonTheorem

open scoped Classical

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma v_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (u : V) :
    u + u = 0 := by
  calc
    u + u = (1 : ZMod 2) • u + (1 : ZMod 2) • u := by rw [one_smul]
    _ = ((1 : ZMod 2) + 1) • u := by rw [← add_smul]
    _ = (0 : ZMod 2) • u := by rw [zmod2_add_self]
    _ = 0 := zero_smul _ _

/-- Integer sign `(-1)^a` for `a : ZMod 2`. -/
def signZ2 (a : ZMod 2) : ℤ :=
  if a = 0 then 1 else -1

lemma signZ2_zero : signZ2 0 = 1 := rfl
lemma signZ2_one : signZ2 1 = -1 := by decide

lemma signZ2_add (a b : ZMod 2) : signZ2 (a + b) = signZ2 a * signZ2 b := by
  fin_cases a <;> fin_cases b <;> decide

lemma signZ2_sq (a : ZMod 2) : signZ2 a * signZ2 a = 1 := by
  fin_cases a <;> decide

/-- Character orthogonality for any `AddMonoidHom` into `ZMod 2` on a finite `AddCommGroup`. -/
lemma sum_signZ2_addMonoidHom {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G →+ ZMod 2) :
    (∑ x : G, signZ2 (f x)) =
      if ∀ x : G, f x = 0 then (Fintype.card G : ℤ) else 0 := by
  classical
  by_cases h : ∀ x : G, f x = 0
  · simp [h, signZ2_zero]
  · simp only [h, ↓reduceIte]
    have hex : ∃ x₀ : G, f x₀ ≠ 0 := by
      by_contra hno
      apply h
      intro x
      by_contra hx
      exact hno ⟨x, hx⟩
    rcases hex with ⟨x₀, hx₀⟩
    have hfx₀ : f x₀ = 1 := (zmod2_eq_zero_or_one (f x₀)).resolve_left hx₀
    have hshift : (∑ x : G, signZ2 (f x)) = ∑ x : G, signZ2 (f (x + x₀)) := by
      exact (Fintype.sum_equiv (Equiv.addRight x₀)
        (fun x => signZ2 (f (x + x₀))) (fun x => signZ2 (f x)) (fun _ => rfl)).symm
    have hneg : (∑ x : G, signZ2 (f (x + x₀))) = -(∑ x : G, signZ2 (f x)) := by
      calc
        ∑ x : G, signZ2 (f (x + x₀))
            = ∑ x : G, signZ2 (f x) * (-1) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              rw [map_add, signZ2_add, hfx₀, signZ2_one]
        _ = (∑ x : G, signZ2 (f x)) * (-1) := by rw [← Finset.sum_mul]
        _ = -(∑ x : G, signZ2 (f x)) := by ring
    omega

/-- An `𝔽₂`-quadratic function on an `𝔽₂`-vector space `V`, specified by a function
    `q : V → ZMod 2` whose polar form `B(u, v) = q(u + v) + q(u) + q(v) + q(0)` is additive
    in the first argument (equivalently bilinear, since it is symmetric). -/
structure F2Quadratic (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] where
  toFun : V → ZMod 2
  polar_add_left : ∀ u₁ u₂ v : V,
    (toFun (u₁ + u₂ + v) + toFun (u₁ + u₂) + toFun v + toFun 0) =
    (toFun (u₁ + v) + toFun u₁ + toFun v + toFun 0) +
    (toFun (u₂ + v) + toFun u₂ + toFun v + toFun 0)

namespace F2Quadratic

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def polar (q : F2Quadratic V) (u v : V) : ZMod 2 :=
  q.toFun (u + v) + q.toFun u + q.toFun v + q.toFun 0

lemma polar_comm (q : F2Quadratic V) (u v : V) : q.polar u v = q.polar v u := by
  unfold polar
  rw [add_comm u v]
  ring

lemma polar_zero_left (q : F2Quadratic V) (v : V) : q.polar 0 v = 0 := by
  unfold polar
  rw [zero_add]
  calc
    q.toFun v + q.toFun 0 + q.toFun v + q.toFun 0
        = (q.toFun v + q.toFun v) + (q.toFun 0 + q.toFun 0) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polar_self (q : F2Quadratic V) (u : V) : q.polar u u = 0 := by
  unfold polar
  rw [v_add_self u]
  calc
    q.toFun 0 + q.toFun u + q.toFun u + q.toFun 0
        = (q.toFun 0 + q.toFun 0) + (q.toFun u + q.toFun u) := by ring
    _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]

lemma polar_add_left' (q : F2Quadratic V) (u₁ u₂ v : V) :
    q.polar (u₁ + u₂) v = q.polar u₁ v + q.polar u₂ v :=
  q.polar_add_left u₁ u₂ v

lemma polar_add_right' (q : F2Quadratic V) (u v₁ v₂ : V) :
    q.polar u (v₁ + v₂) = q.polar u v₁ + q.polar u v₂ := by
  rw [polar_comm, q.polar_add_left', q.polar_comm v₁ u, q.polar_comm v₂ u]

/-- Polar form packaged as a `LinearMap.BilinForm (ZMod 2) V`. -/
def polarBilin (q : F2Quadratic V) : LinearMap.BilinForm (ZMod 2) V :=
  LinearMap.mk₂ (ZMod 2) q.polar
    (fun u₁ u₂ v => q.polar_add_left' u₁ u₂ v)
    (fun c u v => by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [zero_smul, zero_smul, q.polar_zero_left]
      · rw [one_smul, one_smul])
    (fun u v₁ v₂ => q.polar_add_right' u v₁ v₂)
    (fun c u v => by
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [zero_smul, zero_smul, polar_comm, q.polar_zero_left]
      · rw [one_smul, one_smul])

/-- Radical (symplectic kernel) of the polar alternating bilinear form `B`. -/
def radical (q : F2Quadratic V) : Submodule (ZMod 2) V where
  carrier := {h : V | ∀ x : V, q.polar x h = 0}
  add_mem' := by
    intro h₁ h₂ hh₁ hh₂ x
    rw [q.polar_add_right', hh₁ x, hh₂ x, add_zero]
  zero_mem' := by
    intro x
    rw [polar_comm, q.polar_zero_left]
  smul_mem' := by
    intro c h hh x
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul, polar_comm, q.polar_zero_left]
    · rw [one_smul]; exact hh x

/-- Restriction of `h ↦ q(h) + q(0)` to `radical q` is an additive homomorphism into `ZMod 2`. -/
def radicalLinear (q : F2Quadratic V) : q.radical →+ ZMod 2 where
  toFun h := q.toFun h.1 + q.toFun 0
  map_zero' := zmod2_add_self (q.toFun 0)
  map_add' h₁ h₂ := by
    have hpol : q.polar h₁.1 h₂.1 = 0 := h₂.2 h₁.1
    unfold polar at hpol
    have h0 := zmod2_add_self (q.toFun 0)
    have h1 := zmod2_add_self (q.toFun h₁.1)
    have h2 := zmod2_add_self (q.toFun h₂.1)
    calc
      q.toFun (h₁.1 + h₂.1) + q.toFun 0
          = (q.toFun (h₁.1 + h₂.1) + q.toFun h₁.1 + q.toFun h₂.1 + q.toFun 0) +
            ((q.toFun h₁.1 + q.toFun 0) + (q.toFun h₂.1 + q.toFun 0)) -
            (q.toFun h₁.1 + q.toFun h₁.1) - (q.toFun h₂.1 + q.toFun h₂.1) -
            (q.toFun 0 + q.toFun 0) := by ring
      _ = (q.toFun h₁.1 + q.toFun 0) + (q.toFun h₂.1 + q.toFun 0) := by
            rw [hpol, h1, h2, h0]; ring

/-- Exact Weyl-differencing identity for `(∑ x, (-1)^{q(x)})²`. -/
theorem dickson_char_sum_sq [Fintype V] [DecidableEq V] (q : F2Quadratic V) :
    (∑ x : V, signZ2 (q.toFun x)) ^ 2 =
      if ∀ h : q.radical, q.toFun h.1 = q.toFun 0
      then (Fintype.card V : ℤ) * (Nat.card q.radical : ℤ)
      else 0 := by
  classical
  have hsq :
      (∑ x : V, signZ2 (q.toFun x)) ^ 2 =
      ∑ h : V, signZ2 (q.toFun h + q.toFun 0) * ∑ x : V, signZ2 (q.polar x h) := by
    calc
      (∑ x : V, signZ2 (q.toFun x)) ^ 2
          = (∑ x : V, signZ2 (q.toFun x)) * (∑ y : V, signZ2 (q.toFun y)) := sq _
      _ = ∑ x : V, ∑ y : V, signZ2 (q.toFun x) * signZ2 (q.toFun y) := by
          rw [Finset.sum_mul_sum]
      _ = ∑ x : V, ∑ h : V, signZ2 (q.toFun x) * signZ2 (q.toFun (x + h)) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          exact (Fintype.sum_equiv (Equiv.addLeft x)
            (fun h => signZ2 (q.toFun x) * signZ2 (q.toFun (x + h)))
            (fun y => signZ2 (q.toFun x) * signZ2 (q.toFun y))
            (fun _ => rfl)).symm
      _ = ∑ h : V, ∑ x : V, signZ2 (q.toFun x + q.toFun (x + h)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun x _ => ?_))
          rw [← signZ2_add]
      _ = ∑ h : V, ∑ x : V, signZ2 (q.toFun h + q.toFun 0) * signZ2 (q.polar x h) := by
          refine Finset.sum_congr rfl (fun h _ => Finset.sum_congr rfl (fun x _ => ?_))
          rw [← signZ2_add]
          congr 1
          unfold polar
          have hh := zmod2_add_self (q.toFun h)
          have h0 := zmod2_add_self (q.toFun 0)
          calc
            q.toFun x + q.toFun (x + h)
                = (q.toFun h + q.toFun 0) +
                  (q.toFun (x + h) + q.toFun x + q.toFun h + q.toFun 0) -
                  (q.toFun h + q.toFun h) - (q.toFun 0 + q.toFun 0) := by ring
            _ = (q.toFun h + q.toFun 0) +
                (q.toFun (x + h) + q.toFun x + q.toFun h + q.toFun 0) := by
                  rw [hh, h0]; ring
      _ = ∑ h : V, signZ2 (q.toFun h + q.toFun 0) * ∑ x : V, signZ2 (q.polar x h) := by
          refine Finset.sum_congr rfl (fun h _ => ?_)
          rw [← Finset.mul_sum]
  rw [hsq]
  have hinner : ∀ h : V,
      (∑ x : V, signZ2 (q.polar x h)) =
        if h ∈ q.radical then (Fintype.card V : ℤ) else 0 := by
    intro h
    let fh : V →+ ZMod 2 := (q.polarBilin.flip h).toAddMonoidHom
    have hfh : ∀ x, fh x = q.polar x h := fun _ => rfl
    simpa [hfh, radical] using sum_signZ2_addMonoidHom fh
  let _ : Fintype q.radical := Fintype.ofFinite q.radical
  have hreduce :
      (∑ h : V, signZ2 (q.toFun h + q.toFun 0) * ∑ x : V, signZ2 (q.polar x h)) =
      (Fintype.card V : ℤ) * ∑ h : q.radical, signZ2 (q.radicalLinear h) := by
    calc
      ∑ h : V, signZ2 (q.toFun h + q.toFun 0) * ∑ x : V, signZ2 (q.polar x h)
          = ∑ h : V, if h ∈ q.radical
              then (Fintype.card V : ℤ) * signZ2 (q.toFun h + q.toFun 0) else 0 := by
            refine Finset.sum_congr rfl (fun h _ => ?_)
            rw [hinner h]
            split_ifs <;> ring
      _ = ∑ h : q.radical, (Fintype.card V : ℤ) * signZ2 (q.radicalLinear h) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun h hh => ⟨h, (Finset.mem_filter.mp hh).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro _ _ _ _ hEq; exact congrArg Subtype.val hEq
            · intro h _
              exact ⟨h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, by cases h; rfl⟩
            · intro _ _; rfl
      _ = (Fintype.card V : ℤ) * ∑ h : q.radical, signZ2 (q.radicalLinear h) := by
            rw [← Finset.mul_sum]
  rw [hreduce, sum_signZ2_addMonoidHom q.radicalLinear]
  have hiff : (∀ h : q.radical, q.radicalLinear h = 0) ↔
      (∀ h : q.radical, q.toFun h.1 = q.toFun 0) := by
    constructor
    · intro h x
      have hx : q.toFun x.1 + q.toFun 0 = 0 := h x
      have h0 := zmod2_add_self (q.toFun 0)
      calc
        q.toFun x.1 = (q.toFun x.1 + q.toFun 0) + q.toFun 0 - (q.toFun 0 + q.toFun 0) := by ring
        _ = q.toFun 0 := by rw [hx, h0]; ring
    · intro h x
      change q.toFun x.1 + q.toFun 0 = 0
      rw [h x]
      exact zmod2_add_self _
  have hcard : (Fintype.card q.radical : ℤ) = (Nat.card q.radical : ℤ) := by
    rw [Nat.card_eq_fintype_card]
  by_cases hc : ∀ h : q.radical, q.toFun h.1 = q.toFun 0
  · simp [hc, hiff.mpr hc, hcard]
  · have hnc : ¬ ∀ h : q.radical, q.radicalLinear h = 0 := fun h => hc (hiff.mp h)
    split_ifs
    · exact (hnc ‹_›).elim
    · ring

end F2Quadratic

/-- Any alternating bilinear form on a finite-dimensional `𝔽₂`-vector space has EVEN
    symplectic rank `finrank V - finrank (ker B) = 2ρ`. -/
theorem alternating_rank_even_aux :
    ∀ n : ℕ, ∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V],
      Module.finrank (ZMod 2) V = n →
      ∀ (B : LinearMap.BilinForm (ZMod 2) V),
        (∀ x : V, B x x = 0) →
        Even (Module.finrank (ZMod 2) V -
              Module.finrank (ZMod 2) (LinearMap.ker B)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ _ hdim B halt
    have hsymm : ∀ x y : V, B x y = B y x := by
      intro x y
      have hxy := halt (x + y)
      simp only [map_add, LinearMap.add_apply, halt x, halt y, zero_add, add_zero] at hxy
      have h2 := zmod2_add_self (B y x)
      calc
        B x y = (B y x + B x y) + B y x - (B y x + B y x) := by ring
        _ = B y x := by rw [hxy, h2]; ring
    by_cases hzero : ∀ x y : V, B x y = 0
    · have hker : LinearMap.ker B = ⊤ := by
        ext x
        simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
        ext y
        exact hzero x y
      rw [hker, finrank_top, Nat.sub_self]
      exact ⟨0, rfl⟩
    · have hex : ∃ u v : V, B u v ≠ 0 := by
        by_contra hno
        apply hzero
        intro x y
        by_contra hxy
        exact hno ⟨x, y, hxy⟩
      rcases hex with ⟨u, v, huv⟩
      have huv1 : B u v = 1 := (zmod2_eq_zero_or_one (B u v)).resolve_left huv
      have hvu1 : B v u = 1 := by rw [hsymm, huv1]
      -- Orthogonal complement W = ker(w ↦ (B u w, B v w))
      let f : V →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        LinearMap.prod (B u) (B v)
      let W : Submodule (ZMod 2) V := LinearMap.ker f
      have hf_surj : Function.Surjective f := by
        rintro ⟨a, b⟩
        refine ⟨b • u + a • v, ?_⟩
        ext
        · simp [f, halt u, huv1]
        · simp [f, hvu1, halt v]
      have hdim_range : Module.finrank (ZMod 2) (LinearMap.range f) = 2 := by
        rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_prod,
          Module.finrank_self]
      have hdim_W : Module.finrank (ZMod 2) W + 2 = n := by
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        rw [hdim_range, hdim] at hrn
        change Module.finrank (ZMod 2) (LinearMap.ker f) + 2 = n
        omega
      -- Restrict B to W
      let B_W : LinearMap.BilinForm (ZMod 2) W :=
        LinearMap.flip (LinearMap.comp (LinearMap.flip (LinearMap.comp B W.subtype)) W.subtype)
      have hBW_apply : ∀ x y : W, B_W x y = B x.1 y.1 := fun _ _ => rfl
      have hBW_alt : ∀ x : W, B_W x x = 0 := fun x => halt x.1
      have hker_le_W : LinearMap.ker B ≤ W := by
        intro x hx
        rw [LinearMap.mem_ker] at hx
        change f x = 0
        ext
        · change B u x = 0
          rw [hsymm, hx]; rfl
        · change B v x = 0
          rw [hsymm, hx]; rfl
      have hker_equiv : Nonempty (LinearMap.ker B ≃ₗ[ZMod 2] LinearMap.ker B_W) := by
        refine ⟨{
          toFun := fun x => ⟨⟨x.1, hker_le_W x.2⟩, by
            rw [LinearMap.mem_ker]
            ext y
            change B x.1 y.1 = 0
            rw [LinearMap.mem_ker.mp x.2]; rfl⟩
          invFun := fun x => ⟨x.1.1, by
            rw [LinearMap.mem_ker]
            ext y
            let w : V := y + (B v y) • u + (B u y) • v
            have hw : w ∈ W := by
              change f w = 0
              ext
              · change B u w = 0
                simp only [w, map_add, map_smul, smul_eq_mul, halt u, mul_zero, add_zero, huv1,
                  mul_one]
                exact zmod2_add_self _
              · change B v w = 0
                simp only [w, map_add, map_smul, smul_eq_mul, halt v, mul_zero, add_zero, hvu1,
                  mul_one]
                exact zmod2_add_self _
            have hxw : B x.1.1 w = 0 := by
              have hx := LinearMap.mem_ker.mp x.2
              exact LinearMap.congr_fun hx ⟨w, hw⟩
            have hxu : B x.1.1 u = 0 := by
              rw [hsymm]
              exact congrArg Prod.fst (LinearMap.mem_ker.mp x.1.2)
            have hxv : B x.1.1 v = 0 := by
              rw [hsymm]
              exact congrArg Prod.snd (LinearMap.mem_ker.mp x.1.2)
            have hy : y = w + (B v y) • u + (B u y) • v := by
              dsimp only [w]
              have h1 := v_add_self ((B v y) • u)
              have h2 := v_add_self ((B u y) • v)
              calc
                y = y + 0 + 0 := by abel
                _ = y + ((B v y) • u + (B v y) • u) + ((B u y) • v + (B u y) • v) := by
                    rw [h1, h2]
                _ = (y + (B v y) • u + (B u y) • v) + (B v y) • u + (B u y) • v := by abel
            rw [hy, map_add, map_add, map_smul, map_smul, hxw, hxu, hxv]
            simp⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }⟩
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker B) =
          Module.finrank (ZMod 2) (LinearMap.ker B_W) :=
        hker_equiv.some.finrank_eq
      have hW_lt : Module.finrank (ZMod 2) W < n := by omega
      have hEvenW := ih (Module.finrank (ZMod 2) W) hW_lt W rfl B_W hBW_alt
      have hker_le : Module.finrank (ZMod 2) (LinearMap.ker B_W) ≤ Module.finrank (ZMod 2) W :=
        Submodule.finrank_le _
      rcases hEvenW with ⟨ρ, hρ⟩
      refine ⟨ρ + 1, ?_⟩
      rw [hdim, hker_dim]
      omega

/-- Exact Dickson Character-Sum Theorem for any `𝔽₂`-quadratic form `q` on a finite-dimensional
    `𝔽₂`-vector space `V`: setting `N = dim V` and `2ρ = dim V - dim(radical q)`,
    either the sum vanishes identically or `|∑ x, (-1)^{q(x)}| = 2^{N - ρ}`. -/
theorem dickson_char_sum_exact {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] (q : F2Quadratic V) :
    ∃ ρ : ℕ,
      2 * ρ = Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) q.radical ∧
      ((∑ x : V, signZ2 (q.toFun x)) = 0 ∨
       |∑ x : V, signZ2 (q.toFun x)| = (2 : ℤ) ^ (Module.finrank (ZMod 2) V - ρ)) := by
  classical
  have hker_eq : LinearMap.ker q.polarBilin = q.radical := by
    ext x
    constructor
    · intro hx y
      have := LinearMap.congr_fun hx y
      change q.polar x y = 0 at this
      rwa [q.polar_comm]
    · intro hx
      rw [LinearMap.mem_ker]
      ext y
      change q.polar x y = 0
      rw [q.polar_comm]
      exact hx y
  have heven := alternating_rank_even_aux (Module.finrank (ZMod 2) V) V rfl
    q.polarBilin q.polar_self
  rw [hker_eq] at heven
  rcases heven with ⟨ρ, hρ⟩
  refine ⟨ρ, by omega, ?_⟩
  have hsq := q.dickson_char_sum_sq
  by_cases hconst : ∀ h : q.radical, q.toFun h.1 = q.toFun 0
  · right
    rw [ite_eq_left_iff.mpr (fun h => (h hconst).elim)] at hsq
    have hcardV : Fintype.card V = 2 ^ Module.finrank (ZMod 2) V := by
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := V)
      simpa [ZMod.card] using this
    let _ : Fintype q.radical := Fintype.ofFinite q.radical
    have hcardR : Nat.card q.radical = 2 ^ Module.finrank (ZMod 2) q.radical := by
      rw [Nat.card_eq_fintype_card]
      have := Module.card_eq_pow_finrank (K := ZMod 2) (V := q.radical)
      simpa [ZMod.card] using this
    have hR_le : Module.finrank (ZMod 2) q.radical ≤ Module.finrank (ZMod 2) V :=
      Submodule.finrank_le _
    have hpow :
        (Fintype.card V : ℤ) * (Nat.card q.radical : ℤ) =
        ((2 : ℤ) ^ (Module.finrank (ZMod 2) V - ρ)) ^ 2 := by
      rw [hcardV, hcardR]
      push_cast
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    rw [hpow] at hsq
    have habs_sq : |∑ x : V, signZ2 (q.toFun x)| ^ 2 =
        ((2 : ℤ) ^ (Module.finrank (ZMod 2) V - ρ)) ^ 2 := by
      rw [sq_abs, hsq]
    have hnonneg1 : 0 ≤ |∑ x : V, signZ2 (q.toFun x)| := abs_nonneg _
    have hnonneg2 : (0 : ℤ) ≤ (2 : ℤ) ^ (Module.finrank (ZMod 2) V - ρ) := by positivity
    nlinarith
  · left
    rw [ite_eq_right_iff.mpr (fun h => (hconst h).elim)] at hsq
    exact sq_eq_zero_iff.mp hsq

end DicksonTheorem

/-! ## Part IV: Symplectic Rank Lower Bound (Derivative-Bounded Chowla Linear Algebra Core) -/

section SymplecticRankBound

/-- Dimension lower bound for the symplectic kernel:
    if `Φ : A →ₗ[K] A` and `V, W ≤ A` satisfy `dim W + dim V = dim A`, then
    `dim(V) - dim(V ∩ Φ⁻¹(W)) ≥ 2 dim(V) - dim(A) - dim(ker Φ)`. -/
theorem symplectic_rank_lower_bound {K A : Type*} [Field K] [AddCommGroup A] [Module K A]
    [FiniteDimensional K A] (Φ : A →ₗ[K] A) (V W : Submodule K A)
    (hW : Module.finrank K W + Module.finrank K V = Module.finrank K A) :
    2 * Module.finrank K V ≤
      (Module.finrank K V - Module.finrank K ↥(V ⊓ W.comap Φ)) +
      Module.finrank K A + Module.finrank K (LinearMap.ker Φ) := by
  let U : Submodule K A := V ⊓ W.comap Φ
  let ψ : U →ₗ[K] W :=
    { toFun := fun x => ⟨Φ x.1, x.2.2⟩
      map_add' := fun x y => by ext; exact map_add Φ x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul Φ c x.1 }
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange_le : Module.finrank K (LinearMap.range ψ) ≤ Module.finrank K W :=
    Submodule.finrank_le _
  let ι : LinearMap.ker ψ →ₗ[K] LinearMap.ker Φ :=
    { toFun := fun x => ⟨x.1.1, by
        rw [LinearMap.mem_ker]
        have hx := LinearMap.mem_ker.mp x.2
        exact congrArg Subtype.val hx⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι_inj : Function.Injective ι := by
    intro x y hxy
    have hval : x.1.1 = y.1.1 := congrArg (fun z : LinearMap.ker Φ => (z : A)) hxy
    apply Subtype.ext
    apply Subtype.ext
    exact hval
  have hker_le : Module.finrank K (LinearMap.ker ψ) ≤ Module.finrank K (LinearMap.ker Φ) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  have hinf_le : Module.finrank K U ≤ Module.finrank K V :=
    Submodule.finrank_mono inf_le_left
  change 2 * Module.finrank K V ≤
      (Module.finrank K V - Module.finrank K U) +
      Module.finrank K A + Module.finrank K (LinearMap.ker Φ)
  omega

end SymplecticRankBound

end Char2Chowla.Part1
