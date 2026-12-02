import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Part 3: Even-Order `2s`-Point Char-2 Quadratic Collapse, Partial-Fraction
Root-Count Bound, and Even-Moment Rademacher Reduction (Lean 4.36)

Standalone complete, zero-custom-axioms module formalizing:
1. **Part I — Even-Sum Universal-Term Cancellation, Odd-Parity Retention & `2s`-Point Polar Form**:
   - `even_sum_universal_cancel`: in any `AddCommGroup` with `2 • x = 0`, summing `2s` shifted
     copies cancels any universal shift-independent term `U`:
     `∑ j : Fin (2 * s), (U + Δ j) = ∑ j : Fin (2 * s), Δ j`.
   - `odd_sum_universal_retain`: summing `2s + 1` shifted copies retains `U` verbatim:
     `∑ j : Fin (2 * s + 1), (U + Δ j) = U + ∑ j : Fin (2 * s + 1), Δ j`.
   - `even_sum_cubic_trace_polar`, `even_sum_cubic_trace_third_diff`, and
     `even_sum_polar_alternating_bilinear`: exact polar form, vanishing third discrete
     difference, and alternating bilinearity for the `2s`-point cubic trace form
     `Q ↦ ∑ j : Fin (2 * s), ℓ (c j * Q ^ 3)` over any char-2 commutative ring `A`.
2. **Part II — Partial-Fraction Non-Vanishing & Root-Count Bound (`≤ 2s`)**:
   - Over ANY field `K` (including char 2), for any injective shift tuple `h : Fin (2 * s) → K`
     (`s ≥ 1`) and ANY `c : K` (both `c ≠ 0` and `c = 0`), the cleared polynomial
     `P_c(X) = ∑ j, ∏_{i ≠ j} (X + h_i) - c · ∏ j, (X + h_j)` is nonzero of degree `≤ 2s`
     (and `< 2s` when `c = 0`), hence the partial-fraction equation `∑ j, (r + h_j)⁻¹ = c`
     admits at most `2s` non-pole solutions `r ∈ K`.
3. **Part III — Squarefree Monomial Parity Reduction, Rademacher Even-Moment Identity &
   Antipodal Sign-Pattern Fourier Identity**:
   - Over any `±1` sign assignment `x : Fin L → ℤ` (`x_j ^ 2 = 1`), every monomial in
     `(∑ j, x j) ^ (2 * r)` reduces to an even-size subset product `∏ i ∈ S, x i` (`Even S.card`).
   - Subtracting the exact Rademacher expectation `E[(∑ ε_j)^{2r}]` leaves an exact nonnegative
     integer linear combination of `2s`-point correlations (`2 ≤ |S|`, `Even |S|`).
   - `antipodal_sign_pattern_fourier`: exact Fourier identity expressing the indicator of each
     antipodal sign-pattern pair `{ε, -ε}` as an average over all `2^(L-1)` even-size subsets.
-/

open Polynomial Finset BigOperators

namespace Char2Chowla.Part3

/-! ## Part I: Even-Sum Universal-Term Cancellation & `2s`-Point Cubic Polar Collapse -/

section EvenSumCollapse

/-- In any additive commutative group of exponent 2 (`2 • x = 0`), summing `2s` shifted copies
    cancels any shift-independent universal term `U`. -/
theorem even_sum_universal_cancel {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, 2 • x = 0) (s : ℕ) (U : G) (Δ : Fin (2 * s) → G) :
    (∑ j : Fin (2 * s), (U + Δ j)) = ∑ j : Fin (2 * s), Δ j := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hzero : (2 * s) • U = 0 := by
    rw [mul_nsmul, h2 U, smul_zero]
  rw [hzero, zero_add]

/-- Exact odd-parity dichotomy: summing `2s + 1` shifted copies retains the shift-independent
    universal term `U` untouched. -/
theorem odd_sum_universal_retain {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, 2 • x = 0) (s : ℕ) (U : G) (Δ : Fin (2 * s + 1) → G) :
    (∑ j : Fin (2 * s + 1), (U + Δ j)) = U + ∑ j : Fin (2 * s + 1), Δ j := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hone : (2 * s + 1) • U = U := by
    rw [add_nsmul, one_nsmul, mul_nsmul, h2 U, smul_zero, zero_add]
  rw [hone]

section Char2CubicForm

variable {A : Type*} [CommRing A] [CharP A 2]

private lemma char2_two_eq_zero : (2 : A) = 0 := by
  exact_mod_cast CharP.cast_eq_zero A 2

private lemma char2_add_self (a : A) : a + a = 0 := by
  rw [← two_mul, char2_two_eq_zero, zero_mul]

private lemma char2_cube_polar_elem (c Q U V : A) :
    c * (Q + U + V) ^ 3 + c * (Q + U) ^ 3 + c * (Q + V) ^ 3 + c * Q ^ 3 =
      c * (U * V ^ 2 + U ^ 2 * V) := by
  have h2 : (2 : A) = 0 := char2_two_eq_zero
  calc
    c * (Q + U + V) ^ 3 + c * (Q + U) ^ 3 + c * (Q + V) ^ 3 + c * Q ^ 3
        = c * (U * V ^ 2 + U ^ 2 * V) +
          2 * c * (2 * Q ^ 3 + 3 * Q ^ 2 * U + 3 * Q ^ 2 * V + 3 * Q * U ^ 2 +
                   3 * Q * V ^ 2 + 3 * Q * U * V + U ^ 3 + V ^ 3 + U ^ 2 * V + U * V ^ 2) := by
          ring
    _ = c * (U * V ^ 2 + U ^ 2 * V) := by rw [h2, zero_mul, zero_mul, add_zero]

private lemma char2_cube_third_diff_elem (x u₁ u₂ u₃ : A) :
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

/-- The `2s`-point cubic trace form `Q ↦ ∑ j : Fin (2 * s), ℓ (c j * Q ^ 3)` has exact
    polar form `(U, V) ↦ ℓ ((∑ j, c j) * (U * V² + U² * V))`. -/
theorem even_sum_cubic_trace_polar (ℓ : A →+ ZMod 2) (s : ℕ)
    (c : Fin (2 * s) → A) (Q U V : A) :
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U + V) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * (Q + V) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * Q ^ 3)) =
    ℓ ((∑ j : Fin (2 * s), c j) * (U * V ^ 2 + U ^ 2 * V)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin (2 * s),
      ℓ (c j * (Q + U + V) ^ 3) + ℓ (c j * (Q + U) ^ 3) +
      ℓ (c j * (Q + V) ^ 3) + ℓ (c j * Q ^ 3) =
      ℓ (c j * (U * V ^ 2 + U ^ 2 * V)) := by
    intro j
    rw [← map_add, ← map_add, ← map_add, char2_cube_polar_elem]
  simp_rw [hterm]
  rw [← map_sum, ← Finset.sum_mul]

/-- The third discrete difference `D_{U₁} D_{U₂} D_{U₃}` of the `2s`-point cubic trace form
    vanishes identically. -/
theorem even_sum_cubic_trace_third_diff (ℓ : A →+ ZMod 2) (s : ℕ)
    (c : Fin (2 * s) → A) (Q U₁ U₂ U₃ : A) :
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U₁ + U₂ + U₃) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U₁ + U₂) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U₁ + U₃) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U₂ + U₃) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U₁) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U₂) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * (Q + U₃) ^ 3)) +
    (∑ j : Fin (2 * s), ℓ (c j * Q ^ 3)) = 0 := by
  repeat rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  repeat rw [← map_add]
  have hfac :
      c j * (Q + U₁ + U₂ + U₃) ^ 3 + c j * (Q + U₁ + U₂) ^ 3 +
      c j * (Q + U₁ + U₃) ^ 3 + c j * (Q + U₂ + U₃) ^ 3 +
      c j * (Q + U₁) ^ 3 + c j * (Q + U₂) ^ 3 +
      c j * (Q + U₃) ^ 3 + c j * Q ^ 3 =
      c j * ((Q + U₁ + U₂ + U₃) ^ 3 + (Q + U₁ + U₂) ^ 3 +
             (Q + U₁ + U₃) ^ 3 + (Q + U₂ + U₃) ^ 3 +
             (Q + U₁) ^ 3 + (Q + U₂) ^ 3 + (Q + U₃) ^ 3 + Q ^ 3) := by ring
  rw [hfac, char2_cube_third_diff_elem, mul_zero, map_zero]

/-- The `2s`-point polar form `B(U, V) = ℓ((∑ j, c j) * (U V² + U² V))` is alternating,
    symmetric, and biadditive in both arguments. -/
theorem even_sum_polar_alternating_bilinear (ℓ : A →+ ZMod 2) (s : ℕ)
    (c : Fin (2 * s) → A) :
    let B : A → A → ZMod 2 := fun U V => ℓ ((∑ j : Fin (2 * s), c j) * (U * V ^ 2 + U ^ 2 * V))
    (∀ U : A, B U U = 0) ∧
    (∀ U V : A, B U V = B V U) ∧
    (∀ U₁ U₂ V : A, B (U₁ + U₂) V = B U₁ V + B U₂ V) ∧
    (∀ U V₁ V₂ : A, B U (V₁ + V₂) = B U V₁ + B U V₂) := by
  intro B
  have h2 : (2 : A) = 0 := char2_two_eq_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    dsimp only [B]
    have hUU : U * U ^ 2 + U ^ 2 * U = 0 := by
      calc U * U ^ 2 + U ^ 2 * U = 2 * U ^ 3 := by ring
      _ = 0 := by rw [h2, zero_mul]
    rw [hUU, mul_zero, map_zero]
  · intro U V
    dsimp only [B]
    congr 2
    ring
  · intro U₁ U₂ V
    dsimp only [B]
    rw [← map_add]
    congr 1
    have hexp : (U₁ + U₂) * V ^ 2 + (U₁ + U₂) ^ 2 * V =
        (U₁ * V ^ 2 + U₁ ^ 2 * V) + (U₂ * V ^ 2 + U₂ ^ 2 * V) := by
      calc (U₁ + U₂) * V ^ 2 + (U₁ + U₂) ^ 2 * V
          = (U₁ * V ^ 2 + U₁ ^ 2 * V) + (U₂ * V ^ 2 + U₂ ^ 2 * V) + 2 * (U₁ * U₂ * V) := by ring
      _ = (U₁ * V ^ 2 + U₁ ^ 2 * V) + (U₂ * V ^ 2 + U₂ ^ 2 * V) := by
            rw [h2, zero_mul, add_zero]
    rw [hexp, mul_add]
  · intro U V₁ V₂
    dsimp only [B]
    rw [← map_add]
    congr 1
    have hexp : U * (V₁ + V₂) ^ 2 + U ^ 2 * (V₁ + V₂) =
        (U * V₁ ^ 2 + U ^ 2 * V₁) + (U * V₂ ^ 2 + U ^ 2 * V₂) := by
      calc U * (V₁ + V₂) ^ 2 + U ^ 2 * (V₁ + V₂)
          = (U * V₁ ^ 2 + U ^ 2 * V₁) + (U * V₂ ^ 2 + U ^ 2 * V₂) + 2 * (U * V₁ * V₂) := by ring
      _ = (U * V₁ ^ 2 + U ^ 2 * V₁) + (U * V₂ ^ 2 + U ^ 2 * V₂) := by
            rw [h2, zero_mul, add_zero]
    rw [hexp, mul_add]

end Char2CubicForm

end EvenSumCollapse

/-! ## Part II: Partial-Fraction Non-Vanishing & Root-Count Bound (`≤ 2s`) -/

section PartialFractionRoots

variable {K : Type*} [Field K] [DecidableEq K]

/-- Denominator polynomial `D_h(X) = ∏ j, (X + h_j)`. -/
noncomputable def pfDenom {m : ℕ} (h : Fin m → K) : K[X] :=
  ∏ j : Fin m, (X + C (h j))

/-- Cleared numerator polynomial `N_h(X) = ∑ j, ∏_{i ≠ j} (X + h_i)`. -/
noncomputable def pfNumer {m : ℕ} (h : Fin m → K) : K[X] :=
  ∑ j : Fin m, ∏ i ∈ Finset.univ.erase j, (X + C (h i))

/-- Cleared partial-fraction equation polynomial `P_c(X) = N_h(X) - c · D_h(X)`. -/
noncomputable def pfCleared {m : ℕ} (h : Fin m → K) (c : K) : K[X] :=
  pfNumer h - C c * pfDenom h

omit [DecidableEq K] in
lemma pfDenom_eval {m : ℕ} (h : Fin m → K) (r : K) :
    (pfDenom h).eval r = ∏ j : Fin m, (r + h j) := by
  simp [pfDenom, Polynomial.eval_prod]

omit [DecidableEq K] in
lemma pfNumer_eval {m : ℕ} (h : Fin m → K) (r : K) :
    (pfNumer h).eval r = ∑ j : Fin m, ∏ i ∈ Finset.univ.erase j, (r + h i) := by
  unfold pfNumer
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp

omit [DecidableEq K] in
lemma pfDenom_natDegree_le {m : ℕ} (h : Fin m → K) :
    (pfDenom h).natDegree ≤ m := by
  unfold pfDenom
  calc
    (∏ j : Fin m, (X + C (h j))).natDegree
        ≤ ∑ j : Fin m, (X + C (h j)).natDegree := Polynomial.natDegree_prod_le _ _
    _ = ∑ _j : Fin m, 1 := Finset.sum_congr rfl (fun j _ => by
          rw [Polynomial.natDegree_X_add_C])
    _ = m := by simp

omit [DecidableEq K] in
lemma pfNumer_natDegree_le {m : ℕ} (h : Fin m → K) :
    (pfNumer h).natDegree ≤ m - 1 := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
  calc
    (∏ i ∈ Finset.univ.erase j, (X + C (h i))).natDegree
        ≤ ∑ i ∈ Finset.univ.erase j, (X + C (h i)).natDegree :=
          Polynomial.natDegree_prod_le _ _
    _ = ∑ _i ∈ Finset.univ.erase j, 1 := Finset.sum_congr rfl (fun i _ => by
          rw [Polynomial.natDegree_X_add_C])
    _ = (Finset.univ.erase j).card := by simp
    _ = m - 1 := by simp [Finset.card_erase_of_mem]

omit [DecidableEq K] in
/-- For every `c : K`, `deg(P_c) ≤ m`. -/
theorem pfCleared_natDegree_le {m : ℕ} (h : Fin m → K) (c : K) :
    (pfCleared h c).natDegree ≤ m := by
  unfold pfCleared
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
  · exact le_trans (pfNumer_natDegree_le h) (Nat.sub_le m 1)
  · exact le_trans (Polynomial.natDegree_C_mul_le c (pfDenom h)) (pfDenom_natDegree_le h)

omit [DecidableEq K] in
/-- Over ANY field `K` (including char 2!), if `m > 0` and `h : Fin m → K` is injective, then
    `P_c(X) = N_h(X) - c · D_h(X)` is NONZERO for EVERY `c : K` (both `c ≠ 0` and `c = 0`),
    because `P_c(-h_0) = ∏_{i ≠ 0} (h_i - h_0) ≠ 0`. -/
theorem pfCleared_ne_zero {m : ℕ} (hm : 0 < m) (h : Fin m → K)
    (hinj : Function.Injective h) (c : K) :
    pfCleared h c ≠ 0 := by
  intro hzero
  let j₀ : Fin m := ⟨0, hm⟩
  have heval0 : (pfCleared h c).eval (-h j₀) = 0 := by rw [hzero, Polynomial.eval_zero]
  have hD : (pfDenom h).eval (-h j₀) = 0 := by
    rw [pfDenom_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (neg_add_cancel (h j₀))
  have hN : (pfNumer h).eval (-h j₀) = ∏ i ∈ Finset.univ.erase j₀, (-h j₀ + h i) := by
    rw [pfNumer_eval]
    refine Finset.sum_eq_single j₀ ?_ ?_
    · intro j _ hj
      refine Finset.prod_eq_zero ?_ (neg_add_cancel (h j₀))
      exact Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ j₀⟩
    · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
  have hN_ne : (pfNumer h).eval (-h j₀) ≠ 0 := by
    rw [hN]
    refine Finset.prod_ne_zero_iff.mpr (fun i hi => ?_)
    have hine : i ≠ j₀ := (Finset.mem_erase.mp hi).1
    intro hsum
    have heq : h i = h j₀ := by
      have := eq_neg_of_add_eq_zero_right hsum
      simpa using this
    exact hine (hinj heq)
  have hP : (pfCleared h c).eval (-h j₀) = (pfNumer h).eval (-h j₀) := by
    simp [pfCleared, hD]
  rw [hP] at heval0
  exact hN_ne heval0

omit [DecidableEq K] in
/-- Any non-pole solution `r ∈ K` to `∑ j, (r + h_j)⁻¹ = c` is a root of `pfCleared h c`. -/
lemma pfCleared_isRoot_of_sum_inv_eq {m : ℕ} (h : Fin m → K) (c r : K)
    (hpole : ∀ j : Fin m, r + h j ≠ 0)
    (heq : (∑ j : Fin m, (r + h j)⁻¹) = c) :
    (pfCleared h c).IsRoot r := by
  rw [Polynomial.IsRoot, pfCleared, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, pfNumer_eval, pfDenom_eval]
  have hmul : (∑ j : Fin m, ∏ i ∈ Finset.univ.erase j, (r + h i)) =
      c * ∏ j : Fin m, (r + h j) := by
    rw [← heq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsplit : (∏ i : Fin m, (r + h i)) =
        (r + h j) * ∏ i ∈ Finset.univ.erase j, (r + h i) :=
      (Finset.mul_prod_erase Finset.univ (fun i => r + h i) (Finset.mem_univ j)).symm
    rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (hpole j), one_mul]
  rw [hmul, sub_self]

/-- **Partial-Fraction Root-Count Bound (`≤ 2s`)**: Over ANY field `K` (including char 2),
    for `s ≥ 1`, distinct shifts `h : Fin (2 * s) → K`, and ANY `c : K` (in particular every
    `c ≠ 0` AND also `c = 0`), the partial-fraction equation `∑ j, (r + h_j)⁻¹ = c` has
    at most `2s` non-pole solutions `r ∈ K`. -/
theorem partial_fraction_root_card_le_2s (s : ℕ) (hs : 1 ≤ s)
    (h : Fin (2 * s) → K) (hinj : Function.Injective h) (c : K)
    (S : Finset K)
    (hpoles : ∀ r ∈ S, ∀ j : Fin (2 * s), r + h j ≠ 0)
    (hsol : ∀ r ∈ S, (∑ j : Fin (2 * s), (r + h j)⁻¹) = c) :
    S.card ≤ 2 * s := by
  have hm : 0 < 2 * s := by omega
  have hne : pfCleared h c ≠ 0 := pfCleared_ne_zero hm h hinj c
  have hsub : S ⊆ (pfCleared h c).roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact pfCleared_isRoot_of_sum_inv_eq h c r (hpoles r hr) (hsol r hr)
  calc
    S.card ≤ (pfCleared h c).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (pfCleared h c).roots.card := Multiset.toFinset_card_le _
    _ ≤ (pfCleared h c).natDegree := Polynomial.card_roots' _
    _ ≤ 2 * s := pfCleared_natDegree_le h c

/-- Sharper bound at `c = 0`: `∑ j, (r + h_j)⁻¹ = 0` has at most `2s - 1` non-pole solutions
    over any field `K` (and in fact `≤ 2s - 2` in char 2). -/
theorem partial_fraction_zero_root_card_le (s : ℕ) (hs : 1 ≤ s)
    (h : Fin (2 * s) → K) (hinj : Function.Injective h)
    (S : Finset K)
    (hpoles : ∀ r ∈ S, ∀ j : Fin (2 * s), r + h j ≠ 0)
    (hsol : ∀ r ∈ S, (∑ j : Fin (2 * s), (r + h j)⁻¹) = 0) :
    S.card ≤ 2 * s - 1 := by
  have hm : 0 < 2 * s := by omega
  have hne : pfCleared h 0 ≠ 0 := pfCleared_ne_zero hm h hinj 0
  have hsub : S ⊆ (pfCleared h 0).roots.toFinset := by
    intro r hr
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact pfCleared_isRoot_of_sum_inv_eq h 0 r (hpoles r hr) (hsol r hr)
  have hdeg : (pfCleared h 0).natDegree ≤ 2 * s - 1 := by
    simpa [pfCleared] using pfNumer_natDegree_le h
  calc
    S.card ≤ (pfCleared h 0).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (pfCleared h 0).roots.card := Multiset.toFinset_card_le _
    _ ≤ (pfCleared h 0).natDegree := Polynomial.card_roots' _
    _ ≤ 2 * s - 1 := hdeg

end PartialFractionRoots

/-! ## Part III: Monomial Parity Reduction, Rademacher Even Moments & Sign Patterns -/

section EvenMoments

/-- Odd-multiplicity support of a tuple `f : Fin k → Fin L`. -/
def oddSupport {k L : ℕ} (f : Fin k → Fin L) : Finset (Fin L) :=
  Finset.univ.filter (fun i : Fin L => Odd (Finset.univ.filter (fun t : Fin k => f t = i)).card)

/-- For any tuple of EVEN length `2r`, its odd-multiplicity support has EVEN cardinality. -/
theorem oddSupport_card_even {L r : ℕ} (f : Fin (2 * r) → Fin L) :
    Even (oddSupport f).card := by
  have hsum : ∑ i : Fin L, (Finset.univ.filter (fun t : Fin (2 * r) => f t = i)).card = 2 * r := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (2 * r))))
      (t := (Finset.univ : Finset (Fin L))) (f := f) (fun _ _ => Finset.mem_univ _)
    simpa using h.symm
  have hmod : ((oddSupport f).card : ZMod 2) = 0 := by
    have h1 : ((oddSupport f).card : ZMod 2) =
        ∑ i : Fin L, ((Finset.univ.filter (fun t : Fin (2 * r) => f t = i)).card : ZMod 2) := by
      unfold oddSupport
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rcases Nat.even_or_odd (Finset.univ.filter (fun t : Fin (2 * r) => f t = i)).card with
        ⟨m, hm⟩ | ⟨m, hm⟩
      · have hnot : ¬ Odd (m + m) := by
          rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul m)
        rw [hm, ite_eq_right_iff.mpr (fun h => (hnot h).elim)]
        push_cast
        have h2z : (2 : ZMod 2) = 0 := by decide
        calc (0 : ZMod 2) = 2 * (m : ZMod 2) := by rw [h2z, zero_mul]
        _ = (m : ZMod 2) + (m : ZMod 2) := by ring
      · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
        rw [hm, ite_eq_left_iff.mpr (fun h => (h hodd).elim)]
        push_cast
        have h2z : (2 : ZMod 2) = 0 := by decide
        rw [h2z, zero_mul, zero_add]
    rw [h1, ← Nat.cast_sum, hsum]
    push_cast
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h2z, zero_mul]
  rw [ZMod.natCast_eq_zero_iff] at hmod
  exact even_iff_two_dvd.mpr hmod

private lemma pow_eq_of_sq_eq_one {R : Type*} [CommRing R] {a : R} (ha : a ^ 2 = 1) (n : ℕ) :
    a ^ n = if Odd n then a else 1 := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hnot : ¬ Odd (m + m) := by
      rw [← two_mul]; exact Nat.not_odd_iff_even.mpr (even_two_mul m)
    rw [hm, ite_eq_right_iff.mpr (fun h => (hnot h).elim), ← two_mul, pow_mul, ha, one_pow]
  · have hodd : Odd (2 * m + 1) := ⟨m, rfl⟩
    rw [hm, ite_eq_left_iff.mpr (fun h => (h hodd).elim), pow_succ, pow_mul, ha, one_pow, one_mul]

/-- Over any commutative ring `R`, if `x_i ^ 2 = 1` for all `i`, then every monomial
    `∏ t, x (f t)` reduces to `∏ i ∈ oddSupport f, x i`. -/
theorem prod_eq_prod_oddSupport {R : Type*} [CommRing R] {k L : ℕ}
    (x : Fin L → R) (hx : ∀ i : Fin L, x i ^ 2 = 1) (f : Fin k → Fin L) :
    (∏ t : Fin k, x (f t)) = ∏ i ∈ oddSupport f, x i := by
  have hfib : (∏ t : Fin k, x (f t)) =
      ∏ i : Fin L, ∏ t ∈ Finset.univ.filter (fun t : Fin k => f t = i), x (f t) := by
    exact (Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := f) (fun _ _ => Finset.mem_univ _) (fun t => x (f t))).symm
  rw [hfib]
  have hpow : ∀ i : Fin L,
      (∏ t ∈ Finset.univ.filter (fun t : Fin k => f t = i), x (f t)) =
      if Odd (Finset.univ.filter (fun t : Fin k => f t = i)).card then x i else 1 := by
    intro i
    calc
      (∏ t ∈ Finset.univ.filter (fun t : Fin k => f t = i), x (f t))
          = ∏ _t ∈ Finset.univ.filter (fun t : Fin k => f t = i), x i :=
            Finset.prod_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])
      _ = x i ^ (Finset.univ.filter (fun t : Fin k => f t = i)).card := Finset.prod_const _
      _ = if Odd (Finset.univ.filter (fun t : Fin k => f t = i)).card then x i else 1 :=
            pow_eq_of_sq_eq_one (hx i) _
  simp_rw [hpow]
  unfold oddSupport
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- Number of tuples `f : Fin (2 * r) → Fin L` whose odd-multiplicity support equals `S`. -/
def evenMomentCoeff (L r : ℕ) (S : Finset (Fin L)) : ℕ :=
  (Finset.univ.filter (fun f : Fin (2 * r) → Fin L => oddSupport f = S)).card

/-- **Exact Even-Power Sign-Function Expansion**: For any `x : Fin L → ℤ` with `x_i ^ 2 = 1`,
    `(∑ i, x i)^(2r)` splits into the constant `S = ∅` term plus a nonnegative integer linear
    combination of even-size `2s`-point correlations (`Even |S|`, `2 ≤ |S|`). -/
theorem even_power_sign_expansion {R : Type*} [CommRing R] (L r : ℕ)
    (x : Fin L → R) (hx : ∀ i : Fin L, x i ^ 2 = 1) :
    (∑ i : Fin L, x i) ^ (2 * r) =
      (evenMomentCoeff L r ∅ : R) +
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card ∧ 2 ≤ S.card),
        (evenMomentCoeff L r S : R) * ∏ i ∈ S, x i := by
  have hexp : (∑ i : Fin L, x i) ^ (2 * r) =
      ∑ f : Fin (2 * r) → Fin L, ∏ t : Fin (2 * r), x (f t) := by
    simpa using (Fintype.prod_sum (fun (_ : Fin (2 * r)) (i : Fin L) => x i))
  rw [hexp]
  have hred : (∑ f : Fin (2 * r) → Fin L, ∏ t : Fin (2 * r), x (f t)) =
      ∑ f : Fin (2 * r) → Fin L, ∏ i ∈ oddSupport f, x i :=
    Finset.sum_congr rfl (fun f _ => prod_eq_prod_oddSupport x hx f)
  rw [hred]
  let E : Finset (Finset (Fin L)) :=
    (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card)
  have hgroup :
      (∑ f : Fin (2 * r) → Fin L, ∏ i ∈ oddSupport f, x i) =
      ∑ S ∈ E, (evenMomentCoeff L r S : R) * ∏ i ∈ S, x i := by
    have hfib :
        (∑ f : Fin (2 * r) → Fin L, ∏ i ∈ oddSupport f, x i) =
        ∑ S ∈ E, ∑ f ∈ (Finset.univ : Finset (Fin (2 * r) → Fin L)).filter (fun f => oddSupport f = S),
          ∏ i ∈ oddSupport f, x i :=
      (Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin (2 * r) → Fin L))) (t := E)
        (g := fun f : Fin (2 * r) → Fin L => oddSupport f)
        (fun f _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, oddSupport_card_even f⟩)
        (fun f => ∏ i ∈ oddSupport f, x i)).symm
    rw [hfib]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    calc
      (∑ f ∈ Finset.univ.filter (fun f => oddSupport f = S), ∏ i ∈ oddSupport f, x i)
          = ∑ _f ∈ Finset.univ.filter (fun f => oddSupport f = S), ∏ i ∈ S, x i :=
            Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2])
      _ = (evenMomentCoeff L r S : R) * ∏ i ∈ S, x i := by
            rw [Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hgroup]
  have hmem0 : (∅ : Finset (Fin L)) ∈ E :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩
  rw [← Finset.add_sum_erase E _ hmem0]
  simp only [Finset.prod_empty, mul_one]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext S
  simp only [E, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, ⟨m, hm⟩⟩
    refine ⟨⟨m, hm⟩, ?_⟩
    have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    omega
  · rintro ⟨heven, hge2⟩
    refine ⟨?_, heven⟩
    intro hempty
    rw [hempty, Finset.card_empty] at hge2
    omega

/-- Rademacher sign `±1` encoded by `Bool`. -/
def radSign (b : Bool) : ℤ :=
  if b then 1 else -1

lemma radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> decide

/-- Exact orthogonality of i.i.d. fair Rademacher signs: for any nonempty subset `S`,
    `∑ ε : Fin L → Bool, ∏ i ∈ S, radSign (ε i) = 0`. -/
theorem rademacher_prod_sum_eq_zero {L : ℕ} (S : Finset (Fin L)) (hS : S.Nonempty) :
    (∑ ε : Fin L → Bool, ∏ i ∈ S, radSign (ε i)) = 0 := by
  have hrewrite :
      (∑ ε : Fin L → Bool, ∏ i ∈ S, radSign (ε i)) =
      ∑ ε : Fin L → Bool, ∏ i : Fin L, (if i ∈ S then radSign (ε i) else 1) := by
    refine Finset.sum_congr rfl (fun ε _ => ?_)
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext i
    simp
  have hfact :
      (∏ i : Fin L, ∑ b : Bool, (if i ∈ S then radSign b else 1)) =
      ∑ ε : Fin L → Bool, ∏ i : Fin L, (if i ∈ S then radSign (ε i) else 1) :=
    Fintype.prod_sum (fun (i : Fin L) (b : Bool) => if i ∈ S then radSign b else 1)
  rw [hrewrite, ← hfact]
  rcases hS with ⟨i₀, hi₀⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  simp [hi₀, radSign]

/-- Exact Rademacher `2r`-th even moment equals the empty-support combinatorial coefficient
    `evenMomentCoeff L r ∅`: `∑ ε, (∑ i, radSign (ε i))^(2r) = 2^L * evenMomentCoeff L r ∅`. -/
theorem rademacher_even_moment_sum (L r : ℕ) :
    (∑ ε : Fin L → Bool, (∑ i : Fin L, radSign (ε i)) ^ (2 * r)) =
      (2 ^ L : ℤ) * (evenMomentCoeff L r ∅ : ℤ) := by
  have hexp : ∀ ε : Fin L → Bool,
      (∑ i : Fin L, radSign (ε i)) ^ (2 * r) =
      (evenMomentCoeff L r ∅ : ℤ) +
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card ∧ 2 ≤ S.card),
        (evenMomentCoeff L r S : ℤ) * ∏ i ∈ S, radSign (ε i) :=
    fun ε => even_power_sign_expansion L r (fun i => radSign (ε i)) (fun i => radSign_sq (ε i))
  simp_rw [hexp]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  have hvanish :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card ∧ 2 ≤ S.card),
        ∑ ε : Fin L → Bool, (evenMomentCoeff L r S : ℤ) * ∏ i ∈ S, radSign (ε i)) = 0 := by
    refine Finset.sum_eq_zero (fun S hS => ?_)
    rw [← Finset.mul_sum]
    have hne : S.Nonempty := by
      have h2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2.2
      exact Finset.card_pos.mp (by omega)
    rw [rademacher_prod_sum_eq_zero S hne, mul_zero]
  rw [hvanish, add_zero]
  push_cast
  rfl

/-- **Exact Even-Moment Correlation Identity (Rademacher Moment Algebraic Core)**:
    For any `±1` sign assignment `x : Fin L → ℤ` (`x_i ^ 2 = 1`), subtracting the exact
    Rademacher even moment `E[(∑ ε_j)^{2r}]` leaves an exact nonnegative linear combination
    of `2s`-point correlations (`Even |S|`, `2 ≤ |S|`). -/
theorem even_moment_minus_rademacher_eq_even_correlations (L r : ℕ)
    (x : Fin L → ℤ) (hx : ∀ i : Fin L, x i ^ 2 = 1) :
    (((∑ i : Fin L, x i) ^ (2 * r) : ℤ) : ℚ) -
      (((∑ ε : Fin L → Bool, (∑ i : Fin L, radSign (ε i)) ^ (2 * r)) : ℤ) : ℚ) / (2 ^ L : ℚ) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card ∧ 2 ≤ S.card),
        (evenMomentCoeff L r S : ℚ) * ∏ i ∈ S, (x i : ℚ) := by
  have hrad :
      (((∑ ε : Fin L → Bool, (∑ i : Fin L, radSign (ε i)) ^ (2 * r)) : ℤ) : ℚ) / (2 ^ L : ℚ) =
      (evenMomentCoeff L r ∅ : ℚ) := by
    rw [rademacher_even_moment_sum]
    push_cast
    have hpow : (2 : ℚ) ^ L ≠ 0 := by positivity
    field_simp [hpow]
  rw [hrad]
  have hxQ : ∀ i : Fin L, (x i : ℚ) ^ 2 = 1 := by
    intro i; exact_mod_cast hx i
  have hQ := even_power_sign_expansion (R := ℚ) L r (fun i => (x i : ℚ)) hxQ
  push_cast
  rw [hQ]
  ring

/-- **Antipodal Sign-Pattern Fourier Identity (Antipodal Sign-Pattern Law)**:
    For `L ≥ 1` and any `y : Fin L → ℤ` with `y_i ^ 2 = 1` (representing `ε_i · μ(F + h_i²)`),
    summing `∏ i ∈ S, y i` over all `2^(L-1)` even-size subsets `S ⊆ Fin L` equals `2^(L-1)`
    if `y` is identically `+1` or `-1` (antipodal sign pattern `{ε, -ε}`), and `0` otherwise. -/
theorem antipodal_sign_pattern_fourier {L : ℕ} (hL : 0 < L)
    (y : Fin L → ℤ) (hy : ∀ i : Fin L, y i ^ 2 = 1) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card),
      ∏ i ∈ S, y i) =
    if (∀ i : Fin L, y i = 1) ∨ (∀ i : Fin L, y i = -1) then (2 ^ (L - 1) : ℤ) else 0 := by
  let i₀ : Fin L := ⟨0, hL⟩
  let T₀ : Finset (Fin L) := Finset.univ.erase i₀
  have hy_pm : ∀ i : Fin L, y i = 1 ∨ y i = -1 := by
    intro i
    have hsq : (y i - 1) * (y i + 1) = 0 := by linarith [hy i]
    rcases mul_eq_zero.mp hsq with h1 | h2
    · left; linarith
    · right; linarith
  -- Expand ∏ j ∈ T₀, (y i₀ * y j + 1) over powerset T₀ and match bijectively with even subsets
  have hprod_eq :
      (∏ j ∈ T₀, (y i₀ * y j + 1)) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card),
        ∏ i ∈ S, y i := by
    rw [Finset.prod_add]
    simp only [Finset.prod_const_one, mul_one]
    -- Bijection φ : T ↦ if Even T.card then T else insert i₀ T from T₀.powerset to even subsets
    refine Finset.sum_bij (fun T _ => if Even T.card then T else insert i₀ T) ?_ ?_ ?_ ?_
    · intro T hT
      have hnot : i₀ ∉ T := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hi)).1 rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases he : Even T.card
      · simp [he]
      · simp only [he, ↓reduceIte, Finset.card_insert_of_notMem hnot]
        rcases Nat.even_or_odd T.card with hE | ⟨m, hm⟩
        · exact (he hE).elim
        · exact ⟨m + 1, by omega⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 : i₀ ∉ T₁ := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ hi)).1 rfl
      have h2 : i₀ ∉ T₂ := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ hi)).1 rfl
      have hrem : ∀ T : Finset (Fin L), i₀ ∉ T →
          (if Even T.card then T else insert i₀ T).erase i₀ = T := by
        intro T hnot
        split_ifs
        · exact Finset.erase_eq_of_notMem hnot
        · exact Finset.erase_insert hnot
      have := congrArg (fun S => S.erase i₀) heq
      rwa [hrem T₁ h1, hrem T₂ h2] at this
    · intro S hS
      have hSev : Even S.card := (Finset.mem_filter.mp hS).2
      refine ⟨S.erase i₀, Finset.mem_powerset.mpr (fun x hx => by
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩), ?_⟩
      by_cases hi : i₀ ∈ S
      · have hnotEv : ¬ Even (S.erase i₀).card := by
          rw [Finset.card_erase_of_mem hi]
          rcases hSev with ⟨m, hm⟩
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi⟩
          rw [Nat.not_even_iff_odd]
          exact ⟨m - 1, by omega⟩
        simp [hnotEv, Finset.insert_erase hi]
      · simp [Finset.erase_eq_of_notMem hi, hSev]
    · intro T hT
      have hnot : i₀ ∉ T := fun hi => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hi)).1 rfl
      rw [Finset.prod_mul_distrib, Finset.prod_const, pow_eq_of_sq_eq_one (hy i₀) T.card]
      by_cases he : Even T.card
      · have hnotOdd : ¬ Odd T.card := Nat.not_odd_iff_even.mpr he
        simp [he, hnotOdd]
      · have hOdd : Odd T.card := Nat.not_even_iff_odd.mp he
        simp [he, hOdd, Finset.prod_insert hnot]
  rw [← hprod_eq]
  have hcardT₀ : T₀.card = L - 1 := by simp [T₀, Finset.card_erase_of_mem]
  by_cases hall : (∀ i : Fin L, y i = 1) ∨ (∀ i : Fin L, y i = -1)
  · rw [ite_eq_left_iff.mpr (fun h => (h hall).elim)]
    have hfac : ∀ j ∈ T₀, y i₀ * y j + 1 = 2 := by
      intro j _
      rcases hall with h1 | hm1
      · rw [h1 i₀, h1 j]; norm_num
      · rw [hm1 i₀, hm1 j]; norm_num
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, hcardT₀]
  · rw [ite_eq_right_iff.mpr (fun h => (hall h).elim)]
    have hex : ∃ j ∈ T₀, y j ≠ y i₀ := by
      by_contra hno
      push Not at hno
      rcases hy_pm i₀ with hi1 | him1
      · apply hall; left; intro i
        by_cases hi : i = i₀
        · rw [hi, hi1]
        · rw [hno i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), hi1]
      · apply hall; right; intro i
        by_cases hi : i = i₀
        · rw [hi, him1]
        · rw [hno i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), him1]
    rcases hex with ⟨j, hj, hne⟩
    refine Finset.prod_eq_zero hj ?_
    rcases hy_pm i₀ with hi1 | him1 <;> rcases hy_pm j with hj1 | hjm1
    · exact (hne (by rw [hi1, hj1])).elim
    · rw [hi1, hjm1]; norm_num
    · rw [him1, hj1]; norm_num
    · exact (hne (by rw [him1, hjm1])).elim

end EvenMoments

end Char2Chowla.Part3
