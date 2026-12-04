import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Basic.Real.Basic

/-!
# Part 7: End-to-end coset decomposition and Dickson bound over `(ZMod 2)[X]`

This module is the *end-to-end* characteristic-`2` coset bridge.  It is completely standalone:
it imports only `Mathlib` modules, defines its own polynomial Möbius function
`muZMod2 := @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _`, and proves

1. `coset_mobius_product_pm_one` / `coset_mobius_product_eq_zero_of_not_coprime` — on a
   coprime coset `(F₁, R mod F₁)` both `F_Q = (R + F₁ Q)² + X F₁²` and `F_Q + h₀²` are
   squarefree, so the two-point Möbius product is `±1`; on a non-coprime coset it vanishes.
2. `coset_mobius_sum_dickson_bound` — the self-contained Weyl-differencing / Dickson upper bound
   `|∑_Q (-1)^{q(Q)}| ≤ 2^{k-ρ}` for an `𝔽₂`-quadratic form with polar form of symplectic
   rank `2ρ` on `degreeLT (ZMod 2) k`.
3. `family_Fmd_card_exact` — the Frobenius-split family `F_{m,d}(𝔽₂)` has exactly
   `2^{m+d+1}` elements.
4. `family_Fmd_coset_decomposition` — the exact coset decomposition of the two-point correlation
   over `F_{m,d}(𝔽₂)` into residue classes `R mod F₁` and quotient boxes
   `degreeLT (ZMod 2) (m - F₁.natDegree)`.
5. `theorem_1_3_i_zmod2_assembly` — the assembly of the per-coset Dickson bounds together with
   the trivial tail into a normalized Theorem 1.3(i)-type bound, plus the concrete exact check
   `theorem_m1_exact`.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset

namespace Char2Chowla.Part7

/-! ## 0. Characteristic-`2` helpers -/

private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h : ((2 : ℕ) : (ZMod 2)[X]) = 0 := by
    rw [← C_eq_natCast, CharP.cast_eq_zero (ZMod 2) 2, map_zero]
  simpa using h

private lemma zmod2_poly_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  rw [← two_mul, two_eq_zero_poly, zero_mul]

/-- In characteristic `2`, `(p + q)² = p² + q²` in `(ZMod 2)[X]`. -/
private lemma char2_add_sq_poly (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  calc
    (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
    _ = p ^ 2 + q ^ 2 := by rw [two_eq_zero_poly, zero_mul, add_zero]

private lemma zmod2_poly_eq_of_add_eq_zero {p q : (ZMod 2)[X]} (h : p + q = 0) : p = q := by
  calc
    p = p + 0 := (add_zero p).symm
    _ = p + (q + q) := by rw [zmod2_poly_add_self q]
    _ = (p + q) + q := by rw [add_assoc]
    _ = 0 + q := by rw [h]
    _ = q := zero_add q

private lemma derivative_sq_eq_zero (p : (ZMod 2)[X]) : derivative (p ^ 2) = 0 := by
  rw [derivative_pow, Nat.cast_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero, zero_mul, zero_mul]

private lemma derivative_mul_self (p : (ZMod 2)[X]) : derivative (p * p) = 0 := by
  rw [← sq, derivative_sq_eq_zero]

private lemma zmod2_add_self (c : ZMod 2) : c + c = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- The characteristic-`2` rearrangement `e = u + a + b + c ⟹ a + u = e + b + c`. -/
private lemma zmod2_polar {e u a b c : ZMod 2} (h : e = u + a + b + c) : a + u = e + b + c := by
  calc
    a + u = u + a + (b + b) + (c + c) := by
      rw [zmod2_add_self b, zmod2_add_self c, add_zero, add_zero]; ring
    _ = (u + a + b + c) + b + c := by ring
    _ = e + b + c := by rw [← h]

/-! ## 1. Polynomial Möbius on `(ZMod 2)[X]` and the coset polynomial -/

/-- The Möbius function on the unique factorization monoid `(ZMod 2)[X]`. -/
noncomputable abbrev muZMod2 : (ZMod 2)[X] → ℤ :=
  @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _

/-- On a squarefree polynomial the Möbius function is `(-1)` to the number of prime factors. -/
theorem mu_eq_pow_factors (F : (ZMod 2)[X]) (hF : Squarefree F) :
    muZMod2 F = (-1) ^ (UniqueFactorizationMonoid.factors F).card := by
  unfold muZMod2
  exact hF.moebius_eq

/-- A non-squarefree polynomial has Möbius value `0`. -/
theorem mu_of_not_squarefree (F : (ZMod 2)[X]) (hF : ¬ Squarefree F) :
    muZMod2 F = 0 := by
  unfold muZMod2
  exact UniqueFactorizationMonoid.moebius_of_not_squarefree hF

/-- The polynomial Möbius function is multiplicative on coprime pairs. -/
theorem mu_mul_coprime (F G : (ZMod 2)[X]) (h : IsRelPrime F G) :
    muZMod2 (F * G) = muZMod2 F * muZMod2 G := by
  unfold muZMod2
  exact h.moebius_mul

/-- An irreducible polynomial has Möbius value `-1`. -/
theorem mu_irreducible (F : (ZMod 2)[X]) (hF : Irreducible F) :
    muZMod2 F = -1 := by
  unfold muZMod2
  exact hF.moebius_eq

private lemma neg_one_pow_eq_one_or_neg_one (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := by
  induction n with
  | zero => left; simp
  | succ m ih =>
    rcases ih with h | h
    · right; rw [pow_succ, h]; ring
    · left; rw [pow_succ, h]; ring

private lemma sqfree_mu_eq_one_or_neg_one (F : (ZMod 2)[X]) (hF : Squarefree F) :
    muZMod2 F = 1 ∨ muZMod2 F = -1 := by
  rw [mu_eq_pow_factors F hF]
  exact neg_one_pow_eq_one_or_neg_one _

/-- The coset polynomial `F_Q := (R + F₁ * Q)² + X * F₁²`. -/
noncomputable def cosetPoly (F₁ R Q : (ZMod 2)[X]) : (ZMod 2)[X] :=
  (R + F₁ * Q) ^ 2 + Polynomial.X * F₁ ^ 2

private lemma cosetPoly_add_shift (F₁ R h₀ Q : (ZMod 2)[X]) :
    cosetPoly F₁ R Q + h₀ ^ 2 = cosetPoly F₁ (R + h₀) Q := by
  unfold cosetPoly
  rw [char2_add_sq_poly R (F₁ * Q), char2_add_sq_poly (R + h₀) (F₁ * Q),
      char2_add_sq_poly R h₀]
  ring

private lemma isRelPrime_add_mul (R F₁ Q : (ZMod 2)[X]) (h : IsRelPrime R F₁) :
    IsRelPrime (R + F₁ * Q) F₁ := by
  intro c hc1 hc2
  apply h
  · have hR : R = (R + F₁ * Q) - F₁ * Q := by ring
    rw [hR]
    exact dvd_sub hc1 (dvd_mul_of_dvd_left hc2 Q)
  · exact hc2

private lemma derivative_cosetPoly (F₁ R Q : (ZMod 2)[X]) :
    derivative (cosetPoly F₁ R Q) = F₁ ^ 2 := by
  unfold cosetPoly
  rw [derivative_add, derivative_sq_eq_zero, zero_add, derivative_mul, derivative_X, one_mul,
      derivative_sq_eq_zero, mul_zero, add_zero]

private lemma isRelPrime_cosetPoly_sq (F₁ R Q : (ZMod 2)[X]) (h : IsRelPrime R F₁) :
    IsRelPrime (cosetPoly F₁ R Q) (F₁ ^ 2) := by
  intro c hc1 hc2
  apply (isRelPrime_add_mul R F₁ Q h).pow (m := 2) (n := 2)
  · have hA : cosetPoly F₁ R Q - Polynomial.X * F₁ ^ 2 = (R + F₁ * Q) ^ 2 := by
      unfold cosetPoly; ring
    rw [← hA]
    exact dvd_sub hc1 (dvd_mul_of_dvd_right hc2 Polynomial.X)
  · exact hc2

private lemma squarefree_cosetPoly {F₁ R Q : (ZMod 2)[X]} (h : IsRelPrime R F₁) :
    Squarefree (cosetPoly F₁ R Q) := by
  intro p hp
  have ⟨W, hW⟩ := hp
  have hd := derivative_cosetPoly F₁ R Q
  have hd2 : F₁ ^ 2 = p * p * derivative W := by
    rw [← hd, hW, derivative_mul, derivative_mul_self, zero_mul, zero_add]
  have hpF : p ∣ F₁ ^ 2 := ⟨p * derivative W, by rw [hd2]; ring⟩
  have hpQ : p ∣ cosetPoly F₁ R Q := dvd_of_mul_right_dvd hp
  exact isRelPrime_cosetPoly_sq F₁ R Q h hpQ hpF

private lemma not_squarefree_cosetPoly {F₁ R Q : (ZMod 2)[X]} (h : ¬ IsCoprime R F₁) :
    ¬ Squarefree (cosetPoly F₁ R Q) := by
  intro hsq
  have hrel : ¬ IsRelPrime R F₁ := by
    intro hr
    exact h (Iff.mp (isRelPrime_iff_isCoprime (R := (ZMod 2)[X]) (x := R) (y := F₁)) hr)
  obtain ⟨c, hcR, hcF, hnu⟩ : ∃ c, c ∣ R ∧ c ∣ F₁ ∧ ¬ IsUnit c := by
    by_contra hall
    exact hrel (fun d hdR hdF => by
      by_contra hnu
      exact hall ⟨d, hdR, hdF, hnu⟩)
  have hcA : c ∣ R + F₁ * Q := dvd_add hcR (dvd_mul_of_dvd_left hcF Q)
  have hc2 : c * c ∣ cosetPoly F₁ R Q := by
    unfold cosetPoly
    have h1 : c * c ∣ (R + F₁ * Q) ^ 2 := by
      rw [sq]; exact mul_dvd_mul hcA hcA
    have h2 : c * c ∣ Polynomial.X * F₁ ^ 2 := by
      have h3 : c * c ∣ F₁ ^ 2 := by rw [sq]; exact mul_dvd_mul hcF hcF
      exact dvd_mul_of_dvd_right h3 Polynomial.X
    exact dvd_add h1 h2
  exact hnu (hsq c hc2)

/-- **Headline 1.**  On a coprime coset `(F₁, R mod F₁)` the coset polynomial
`F_Q = (R + F₁ Q)² + X F₁²` and its `h₀²`-translate are both squarefree, hence their two-point
Möbius product is `±1`. -/
theorem coset_mobius_product_pm_one (F₁ R h₀ Q : (ZMod 2)[X])
    (hR : IsCoprime R F₁) (hR' : IsCoprime (R + h₀) F₁) :
    Squarefree (cosetPoly F₁ R Q) ∧
      Squarefree (cosetPoly F₁ R Q + h₀ ^ 2) ∧
      (muZMod2 (cosetPoly F₁ R Q) * muZMod2 (cosetPoly F₁ R Q + h₀ ^ 2) = 1 ∨
        muZMod2 (cosetPoly F₁ R Q) * muZMod2 (cosetPoly F₁ R Q + h₀ ^ 2) = -1) := by
  have h1 : Squarefree (cosetPoly F₁ R Q) := squarefree_cosetPoly hR.isRelPrime
  have h2 : Squarefree (cosetPoly F₁ R Q + h₀ ^ 2) := by
    rw [cosetPoly_add_shift]; exact squarefree_cosetPoly hR'.isRelPrime
  refine ⟨h1, h2, ?_⟩
  rcases sqfree_mu_eq_one_or_neg_one _ h1 with e1 | e1 <;>
    rcases sqfree_mu_eq_one_or_neg_one _ h2 with e2 | e2
  · left; rw [e1, e2]; ring
  · right; rw [e1, e2]; ring
  · right; rw [e1, e2]; ring
  · left; rw [e1, e2]; ring

/-- **Headline 1 (vanishing half).**  Off the coprime cosets the two-point Möbius product
vanishes. -/
theorem coset_mobius_product_eq_zero_of_not_coprime (F₁ R h₀ Q : (ZMod 2)[X])
    (h : ¬ IsCoprime R F₁ ∨ ¬ IsCoprime (R + h₀) F₁) :
    muZMod2 (cosetPoly F₁ R Q) * muZMod2 (cosetPoly F₁ R Q + h₀ ^ 2) = 0 := by
  rcases h with h1 | h2
  · rw [mu_of_not_squarefree _ (not_squarefree_cosetPoly h1), zero_mul]
  · rw [cosetPoly_add_shift, mu_of_not_squarefree _ (not_squarefree_cosetPoly h2), mul_zero]

/-! ## 2. Self-contained Dickson / Weyl-differencing upper bound -/

private def sigma2 : ZMod 2 → ℤ := fun c => if c = 0 then 1 else -1

private lemma sigma2_mul (a b : ZMod 2) : sigma2 (a + b) = sigma2 a * sigma2 b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma sigma2_eq_one_or (c : ZMod 2) : sigma2 c = 1 ∨ sigma2 c = -1 := by
  fin_cases c <;> decide

private lemma abs_sigma2 (c : ZMod 2) : |sigma2 c| = 1 := by
  fin_cases c <;> decide

noncomputable instance instFintypeDegreeLT (n : ℕ) :
    Fintype (Polynomial.degreeLT (ZMod 2) n) :=
  Fintype.ofEquiv (Fin n → ZMod 2) (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv.symm

private lemma card_degreeLT_zmod2 (n : ℕ) :
    Fintype.card (Polynomial.degreeLT (ZMod 2) n) = 2 ^ n := by
  rw [Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]

noncomputable instance instFintypeSubmodule {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (p : Submodule (ZMod 2) V) : Fintype ↥p :=
  @Fintype.ofFinite ↥p (Finite.of_injective (Subtype.val : ↥p → V) Subtype.val_injective)

/-- The radical map `y ↦ (x ↦ B x y)` of a bilinear form over `ZMod 2`. -/
def radicalMap {V : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) : V →ₗ[ZMod 2] (V →ₗ[ZMod 2] ZMod 2) := B.flip

private lemma mem_ker_radicalMap {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (y : V) :
    y ∈ LinearMap.ker (radicalMap B) ↔ ∀ x, B x y = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x
    have hx := congrArg (fun (φ : V →ₗ[ZMod 2] ZMod 2) => φ x) h
    simpa [radicalMap] using hx
  · intro h
    ext x
    simpa [radicalMap] using h x

/-- Weyl differencing step: the sign sum of an affine-linear form is either the full
cardinality (when the form vanishes identically) or `0`. -/
private lemma sum_sigma_linear {V : Type*} [Fintype V] [AddCommGroup V]
    (L : V → ZMod 2) (hL : ∀ x x₀ : V, L (x + x₀) = L x + L x₀) :
    (∑ x : V, sigma2 (L x)) = if (∀ x, L x = 0) then (Fintype.card V : ℤ) else 0 := by
  split_ifs with hall
  · simp [hall, sigma2]
  · obtain ⟨x₀, hx₀⟩ := not_forall.mp hall
    have h3 : sigma2 (L x₀) = -1 := by simp [sigma2, hx₀]
    have hsum : (∑ x : V, sigma2 (L x)) = -(∑ x : V, sigma2 (L x)) := by
      have h1 : (∑ x : V, sigma2 (L x)) = ∑ x : V, sigma2 (L (x + x₀)) :=
        (Fintype.sum_equiv (Equiv.addRight x₀) (fun x => sigma2 (L (x + x₀)))
          (fun x => sigma2 (L x)) (fun _ => rfl)).symm
      calc (∑ x : V, sigma2 (L x))
          = ∑ x : V, sigma2 (L (x + x₀)) := h1
        _ = ∑ x : V, sigma2 (L x) * sigma2 (L x₀) :=
            Finset.sum_congr rfl (fun x _ => by rw [hL, sigma2_mul])
        _ = (∑ x : V, sigma2 (L x)) * sigma2 (L x₀) := (Finset.sum_mul _ _ _).symm
        _ = -(∑ x : V, sigma2 (L x)) := by rw [h3]; ring
    omega

set_option linter.unusedVariables false in
/-- **Headline 2.**  Self-contained Dickson upper bound on the quadratic-form sign sum over
the quotient box `degreeLT (ZMod 2) k`: if the polar form `B(x,y) = q(x+y) + q(x) + q(y) + q(0)`
is `ZMod 2`-bilinear and alternating with symplectic rank `2ρ` (`k - finrank ker B = 2ρ`), then
`|(∑ Q, f Q)| ≤ 2^{k-ρ}` for `f Q = (-1)^{q Q}`. -/
theorem coset_mobius_sum_dickson_bound
    (k ρ : ℕ) (q : Polynomial.degreeLT (ZMod 2) k → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) (Polynomial.degreeLT (ZMod 2) k))
    (hB : ∀ x y, B x y = q (x + y) + q x + q y + q 0)
    (halt : ∀ x, B x x = 0)
    (hrank : k - Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) = 2 * ρ)
    (f : Polynomial.degreeLT (ZMod 2) k → ℤ)
    (hf : ∀ Q, f Q = if q Q = 0 then 1 else -1) :
    |(∑ Q : Polynomial.degreeLT (ZMod 2) k, (f Q : ℝ))| ≤ (2 : ℝ) ^ (k - ρ) := by
  let V := Polynomial.degreeLT (ZMod 2) k
  have hf' : ∀ Q : V, f Q = sigma2 (q Q) := fun Q => hf Q
  let S : ℤ := ∑ Q : V, f Q
  have hSS : S * S = ∑ y : V, ∑ x : V, f x * f (x + y) := by
    have h1 : S * S = ∑ x : V, ∑ y : V, f x * f (x + y) := by
      conv_lhs => rw [Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have hre' : (∑ y : V, f x * f y) = ∑ y : V, f x * f (y + x) :=
        (Fintype.sum_equiv (Equiv.addRight x) (fun y => f x * f (y + x)) (fun y => f x * f y)
          (fun _ => rfl)).symm
      rw [hre']
      exact Finset.sum_congr rfl (fun y _ => by rw [add_comm])
    rw [h1, Finset.sum_comm]
  have hterm : ∀ x y : V, f x * f (x + y) = f y * sigma2 (q 0) * sigma2 (B x y) := by
    intro x y
    have hpolar : q x + q (x + y) = B x y + q y + q 0 := zmod2_polar (hB x y)
    rw [hf' x, hf' (x + y), ← sigma2_mul, hpolar, sigma2_mul, sigma2_mul, hf' y]
    ring
  have horth : ∀ y : V, (∑ x : V, sigma2 (B x y)) =
      if (∀ x, B x y = 0) then (Fintype.card V : ℤ) else 0 := by
    intro y
    refine sum_sigma_linear (fun x => B x y) (fun x x₀ => ?_)
    rw [map_add, LinearMap.add_apply]
  have hSS2 : S * S = sigma2 (q 0) * (Fintype.card V : ℤ) *
      ∑ y : V, (if (∀ x, B x y = 0) then f y else 0) := by
    calc S * S = ∑ y : V, ∑ x : V, f x * f (x + y) := hSS
    _ = ∑ y : V, f y * sigma2 (q 0) * (∑ x : V, sigma2 (B x y)) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.sum_congr rfl (fun x _ => hterm x y), ← Finset.mul_sum]
    _ = ∑ y : V, f y * sigma2 (q 0) *
          (if (∀ x, B x y = 0) then (Fintype.card V : ℤ) else 0) := by
          refine Finset.sum_congr rfl (fun y _ => by rw [horth y])
    _ = sigma2 (q 0) * (Fintype.card V : ℤ) *
          ∑ y : V, (if (∀ x, B x y = 0) then f y else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          split_ifs <;> ring
  have hker : (∑ y : V, (if (∀ x, B x y = 0) then f y else 0)) =
      ∑ y : ↥(LinearMap.ker (radicalMap B)), f y.1 := by
    classical
    have h1 : (∑ y : V, (if (∀ x, B x y = 0) then f y else 0)) =
        ∑ y ∈ Finset.univ.filter (fun y => ∀ x, B x y = 0), f y := (Finset.sum_filter _ _).symm
    rw [h1]
    symm
    refine Finset.sum_bij (fun (y : ↥(LinearMap.ker (radicalMap B))) _ => y.1) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_ker_radicalMap B a.1).mp a.2⟩
    · intro a₁ _ a₂ _ h
      exact Subtype.ext h
    · intro b hb
      obtain ⟨_, hb2⟩ := Finset.mem_filter.mp hb
      exact ⟨⟨b, (mem_ker_radicalMap B b).mpr hb2⟩, Finset.mem_univ _, rfl⟩
    · intro a _
      rfl
  have hsum_abs : |∑ y : ↥(LinearMap.ker (radicalMap B)), f y.1| ≤
      (Fintype.card ↥(LinearMap.ker (radicalMap B)) : ℤ) := by
    calc |∑ y : ↥(LinearMap.ker (radicalMap B)), f y.1|
        ≤ ∑ y : ↥(LinearMap.ker (radicalMap B)), |f y.1| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _y : ↥(LinearMap.ker (radicalMap B)), (1 : ℤ) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [hf' y.1, abs_sigma2]
    _ = (Fintype.card ↥(LinearMap.ker (radicalMap B)) : ℤ) := by simp
  have hcardV : (Fintype.card V : ℤ) = 2 ^ k := by
    rw [card_degreeLT_zmod2]; push_cast; rfl
  have hcardK : (Fintype.card ↥(LinearMap.ker (radicalMap B)) : ℤ) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2)
      (V := ↥(LinearMap.ker (radicalMap B)))
    rw [ZMod.card] at hc
    exact_mod_cast hc
  have hSabs : |S * S| ≤
      2 ^ k * 2 ^ Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) := by
    rw [hSS2, hker]
    have h1 : |sigma2 (q 0) * (Fintype.card V : ℤ) *
        (∑ y : ↥(LinearMap.ker (radicalMap B)), f y.1)| =
        |sigma2 (q 0)| * (Fintype.card V : ℤ) *
          |∑ y : ↥(LinearMap.ker (radicalMap B)), f y.1| := by
      have hnn : (0 : ℤ) ≤ (Fintype.card V : ℤ) := Nat.cast_nonneg _
      rw [abs_mul, abs_mul, abs_of_nonneg hnn]
    rw [h1, abs_sigma2, one_mul, hcardV]
    calc (2 : ℤ) ^ k * |∑ y : ↥(LinearMap.ker (radicalMap B)), f y.1|
        ≤ 2 ^ k * (Fintype.card ↥(LinearMap.ker (radicalMap B)) : ℤ) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = 2 ^ k * 2 ^ Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) := by rw [hcardK]
  have hnonneg : 0 ≤ S * S := mul_self_nonneg S
  have hkk : (2 : ℤ) ^ k * 2 ^ Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) =
      (2 ^ (k - ρ) : ℤ) ^ 2 := by
    have hexp : k + Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) = (k - ρ) + (k - ρ) := by
      have hfinV : Module.finrank (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) = k := by
        rw [Module.finrank_eq_card_basis (Polynomial.degreeLT.basis (ZMod 2) k), Fintype.card_fin]
      have hle : Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) ≤ k := by
        calc Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B))
            ≤ Module.finrank (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) := Submodule.finrank_le _
          _ = k := hfinV
      have hk_eq : k = 2 * ρ + Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) :=
        (Nat.sub_eq_iff_eq_add hle).mp hrank
      have hsub : k - ρ = ρ + Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) := by omega
      calc k + Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B))
          = 2 * ρ + Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) +
              Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) := by omega
        _ = (ρ + Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B))) +
              (ρ + Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B))) := by ring
        _ = (k - ρ) + (k - ρ) := by rw [← hsub]
    calc (2 : ℤ) ^ k * 2 ^ Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B))
        = 2 ^ (k + Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B))) :=
            (pow_add 2 k _).symm
      _ = 2 ^ ((k - ρ) + (k - ρ)) := by rw [hexp]
      _ = 2 ^ (k - ρ) * 2 ^ (k - ρ) := pow_add 2 (k - ρ) (k - ρ)
      _ = (2 ^ (k - ρ)) ^ 2 := (sq _).symm
  have hSSle : S * S ≤ (2 ^ (k - ρ) : ℤ) ^ 2 := by
    have hle : |S * S| ≤ (2 ^ (k - ρ) : ℤ) ^ 2 := by rw [← hkk]; exact hSabs
    rw [← abs_of_nonneg hnonneg]; exact hle
  have hSle : |S| ≤ (2 ^ (k - ρ) : ℤ) := by
    have h := abs_le_of_sq_le_sq' (a := S) (b := (2 ^ (k - ρ) : ℤ)) (by rw [sq]; exact hSSle)
      (by positivity)
    exact abs_le.mpr h
  have hcast : |(S : ℝ)| ≤ ((2 ^ (k - ρ) : ℤ) : ℝ) := by
    rw [← Int.cast_abs]; exact Int.cast_le.mpr hSle
  have hsumcast : (∑ Q : V, (f Q : ℝ)) = (S : ℝ) := by simp [S]
  rw [hsumcast]
  refine hcast.trans_eq ?_
  push_cast
  rfl

/-! ## 3. The Frobenius-split family `F_{m,d}(𝔽₂)` -/

/-- Monic polynomials of degree `n` over `ZMod 2`. -/
abbrev MonicDeg (n : ℕ) : Type := {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n}

/-- The monic-degree-`n` equivalence with `R := ZMod 2` fixed explicitly. -/
noncomputable abbrev monicEquiv (n : ℕ) : MonicDeg n ≃ Polynomial.degreeLT (ZMod 2) n :=
  @Polynomial.monicEquivDegreeLT (ZMod 2) _ _ n

noncomputable instance instFintypeMonicDeg (n : ℕ) : Fintype (MonicDeg n) :=
  Fintype.ofEquiv (Polynomial.degreeLT (ZMod 2) n) (monicEquiv n).symm

/-- There are exactly `2^n` monic polynomials of degree `n` over `𝔽₂`. -/
theorem card_monic_deg_zmod2 (n : ℕ) : Fintype.card (MonicDeg n) = 2 ^ n := by
  rw [Fintype.card_congr (monicEquiv n),
      Fintype.card_congr (Polynomial.degreeLTEquiv (ZMod 2) n).toEquiv,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]

private lemma zmod2_sq (c : ZMod 2) : c ^ 2 = c := by
  have h : ∀ c : ZMod 2, c ^ 2 = c := by decide
  exact h c

private lemma sq_eq_expand_two (g : (ZMod 2)[X]) :
    g ^ 2 = Polynomial.expand (ZMod 2) 2 g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [char2_add_sq_poly, hp, hq, map_add]
  | monomial n a =>
    rw [Polynomial.expand_monomial]
    have hm : (monomial n a : (ZMod 2)[X]) ^ 2 = monomial (2 * n) (a ^ 2) := by
      have h1 : (monomial n a : (ZMod 2)[X]) = C a * X ^ n := (C_mul_X_pow_eq_monomial).symm
      have h2 : (monomial (2 * n) (a ^ 2) : (ZMod 2)[X]) = C (a ^ 2) * X ^ (2 * n) :=
        (C_mul_X_pow_eq_monomial).symm
      rw [h1, h2, mul_pow, ← C_pow, ← pow_mul, mul_comm n 2]
    rw [hm, zmod2_sq, mul_comm]

/-- **Frobenius splitting uniqueness.**  The representation `F = A² + X · B²` is unique. -/
theorem frobenius_split_unique {A B A' B' : (ZMod 2)[X]}
    (h : A ^ 2 + Polynomial.X * B ^ 2 = A' ^ 2 + Polynomial.X * B' ^ 2) : A = A' ∧ B = B' := by
  have hodd : ∀ k : ℕ, ¬ (2 ∣ 2 * k + 1) := by rintro k ⟨t, ht⟩; omega
  constructor
  · ext j
    have hkey : (A ^ 2 + Polynomial.X * B ^ 2).coeff (2 * j) =
        (A' ^ 2 + Polynomial.X * B' ^ 2).coeff (2 * j) := by rw [h]
    rw [coeff_add, coeff_add, sq_eq_expand_two A, sq_eq_expand_two A',
        coeff_expand_mul' (by decide : 0 < 2), coeff_expand_mul' (by decide : 0 < 2)] at hkey
    have hzB : (Polynomial.X * B ^ 2).coeff (2 * j) = 0 := by
      cases j with
      | zero => rw [Nat.mul_zero, coeff_X_mul_zero]
      | succ k =>
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [h2, coeff_X_mul, sq_eq_expand_two B, coeff_expand (by decide : 0 < 2),
            ite_eq_right (hodd k)]
    have hzB' : (Polynomial.X * B' ^ 2).coeff (2 * j) = 0 := by
      cases j with
      | zero => rw [Nat.mul_zero, coeff_X_mul_zero]
      | succ k =>
        have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [h2, coeff_X_mul, sq_eq_expand_two B', coeff_expand (by decide : 0 < 2),
            ite_eq_right (hodd k)]
    rw [hzB, hzB'] at hkey
    simp only [add_zero] at hkey
    exact hkey
  · ext j
    have hkey : (A ^ 2 + Polynomial.X * B ^ 2).coeff (2 * j + 1) =
        (A' ^ 2 + Polynomial.X * B' ^ 2).coeff (2 * j + 1) := by rw [h]
    rw [coeff_add, coeff_add, sq_eq_expand_two A, sq_eq_expand_two A',
        coeff_expand (by decide : 0 < 2), coeff_expand (by decide : 0 < 2),
        ite_eq_right (hodd j), ite_eq_right (hodd j), coeff_X_mul, coeff_X_mul,
        sq_eq_expand_two B, sq_eq_expand_two B',
        coeff_expand_mul' (by decide : 0 < 2), coeff_expand_mul' (by decide : 0 < 2)] at hkey
    simp only [zero_add] at hkey
    exact hkey

/-- The Frobenius-split family `F_{m,d}(𝔽₂) = {F₀² + X F₁² : F₀ ∈ M_m(𝔽₂), deg F₁ ≤ d}`. -/
def FamilyFmd (m d : ℕ) : Type :=
  {F : (ZMod 2)[X] // ∃ p : MonicDeg m × Polynomial.degreeLT (ZMod 2) (d + 1),
      F = p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2}

/-- The forward Frobenius splitting map `M_m(𝔽₂) × degreeLT (ZMod 2) (d+1) → F_{m,d}(𝔽₂)`. -/
noncomputable def fmdToFun (m d : ℕ) (p : MonicDeg m × Polynomial.degreeLT (ZMod 2) (d + 1)) :
    FamilyFmd m d := ⟨p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2, ⟨p, rfl⟩⟩

/-- The Frobenius splitting bijection `M_m(𝔽₂) × degreeLT (ZMod 2) (d+1) ≃ F_{m,d}(𝔽₂)`. -/
noncomputable def fmdEquiv (m d : ℕ) :
    MonicDeg m × Polynomial.degreeLT (ZMod 2) (d + 1) ≃ FamilyFmd m d where
  toFun := fmdToFun m d
  invFun F := Classical.choose F.2
  left_inv p := by
    have hq : p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 =
        (Classical.choose (fmdToFun m d p).2).1.1 ^ 2 +
          Polynomial.X * (Classical.choose (fmdToFun m d p).2).2.1 ^ 2 :=
      Classical.choose_spec (fmdToFun m d p).2
    have huniq := frobenius_split_unique hq
    exact Prod.ext (Subtype.ext huniq.1.symm) (Subtype.ext huniq.2.symm)
  right_inv F := Subtype.ext (Classical.choose_spec F.2).symm

noncomputable instance instFintypeFamilyFmd (m d : ℕ) : Fintype (FamilyFmd m d) :=
  Fintype.ofEquiv _ (fmdEquiv m d)

set_option linter.unusedVariables false in
/-- **Headline 3.**  The Frobenius-split family `F_{m,d}(𝔽₂)` has exactly `2^{m+d+1}` elements. -/
theorem family_Fmd_card_exact (m d : ℕ) (hd : d < m) :
    Fintype.card (FamilyFmd m d) = 2 ^ (m + d + 1) := by
  rw [← Fintype.card_congr (fmdEquiv m d), Fintype.card_prod,
      card_monic_deg_zmod2, card_degreeLT_zmod2, ← pow_add]
  congr 1

/-! ## 4. The exact coset decomposition -/

/-- The coset polynomial with the monic quotient lift `X^{m - deg F₁} + Q`. -/
noncomputable def cosetPolyMonic (m : ℕ) (F₁ R Q : (ZMod 2)[X]) : (ZMod 2)[X] :=
  (R + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q)) ^ 2 + Polynomial.X * F₁ ^ 2

private lemma cosetPolyMonic_eq_cosetPoly (m : ℕ) (F₁ R Q : (ZMod 2)[X]) :
    cosetPolyMonic m F₁ R Q = cosetPoly F₁ R (Polynomial.X ^ (m - F₁.natDegree) + Q) := rfl

private lemma eq_zero_of_mem_degreeLT_zero {p : (ZMod 2)[X]}
    (h : p ∈ Polynomial.degreeLT (ZMod 2) 0) : p = 0 := by
  by_contra hne
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hne] at h
  exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp h)

private lemma natDegree_lt_of_degree_lt {p : (ZMod 2)[X]} {n : ℕ} (hn : 1 ≤ n)
    (h : p.degree < (n : WithBot ℕ)) : p.natDegree < n := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [natDegree_zero]; omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr h

private lemma natDegree_lt_of_degree_lt' {p q : (ZMod 2)[X]} (hq : 1 ≤ q.natDegree)
    (h : p.degree < q.degree) : p.natDegree < q.natDegree := by
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hq
    omega
  rw [degree_eq_natDegree hq0] at h
  exact natDegree_lt_of_degree_lt hq h

private lemma monic_of_ne_zero_zmod2 {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic := by
  have hl : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have h : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  exact h p.leadingCoeff hl

private lemma cosetMap_monic {m : ℕ} {F₁ : (ZMod 2)[X]} (hF₁ : F₁ ≠ 0) (he : F₁.natDegree < m)
    (R : Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    (R.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1)).Monic ∧
      (R.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1)).natDegree = m := by
  let e := F₁.natDegree
  have hmon : F₁.Monic := monic_of_ne_zero_zmod2 hF₁
  have hXp : Polynomial.X ^ (m - e) ≠ 0 := pow_ne_zero (m - e) (X_ne_zero : (X : (ZMod 2)[X]) ≠ 0)
  have hFXmon : (F₁ * Polynomial.X ^ (m - e)).Monic := hmon.mul (monic_X_pow (m - e))
  have hFXne : F₁ * Polynomial.X ^ (m - e) ≠ 0 := mul_ne_zero hF₁ hXp
  have hFXdeg : (F₁ * Polynomial.X ^ (m - e)).natDegree = m := by
    rw [natDegree_mul hF₁ hXp, natDegree_X_pow]; omega
  have hQ : Q.1.degree < ((m - e : ℕ) : WithBot ℕ) := Polynomial.mem_degreeLT.mp Q.2
  have hR : R.1.degree < (e : WithBot ℕ) := Polynomial.mem_degreeLT.mp R.2
  have hsmall : (F₁ * Q.1 + R.1).degree < (F₁ * Polynomial.X ^ (m - e)).degree := by
    rw [degree_eq_natDegree hFXne, hFXdeg]
    calc (F₁ * Q.1 + R.1).degree
        ≤ max (F₁ * Q.1).degree R.1.degree := degree_add_le _ _
      _ < (m : WithBot ℕ) := by
          refine max_lt ?_ ?_
          · rcases eq_or_ne Q.1 0 with hq0 | hq0
            · rw [hq0, mul_zero, degree_zero]
              exact WithBot.bot_lt_coe m
            · rw [degree_mul, degree_eq_natDegree hF₁, degree_eq_natDegree hq0, ← Nat.cast_add]
              have hlt : F₁.natDegree + Q.1.natDegree < m := by
                have h1 := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hQ
                omega
              exact WithBot.coe_lt_coe.mpr hlt
          · calc R.1.degree < (e : WithBot ℕ) := hR
              _ ≤ (m : WithBot ℕ) := by exact_mod_cast le_of_lt he
  have heq : R.1 + F₁ * (Polynomial.X ^ (m - e) + Q.1) =
      F₁ * Polynomial.X ^ (m - e) + (F₁ * Q.1 + R.1) := by ring
  rw [heq]
  refine ⟨hFXmon.add_of_left hsmall, ?_⟩
  rw [natDegree_add_eq_left_of_natDegree_lt (natDegree_lt_of_degree_lt' (by omega) hsmall), hFXdeg]

private lemma cosetMap_injective {m : ℕ} {F₁ : (ZMod 2)[X]} (hF₁ : F₁ ≠ 0) :
    Function.Injective
      (fun p : Polynomial.degreeLT (ZMod 2) F₁.natDegree ×
        Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) =>
        p.1.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + p.2.1)) := by
  rintro ⟨R, Q⟩ ⟨R', Q'⟩ h
  have h' : R.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1) =
      R'.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q'.1) := h
  have h1 : R.1 + F₁ * Q.1 = R'.1 + F₁ * Q'.1 := by
    have h2 : R.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1) =
        (R.1 + F₁ * Q.1) + F₁ * Polynomial.X ^ (m - F₁.natDegree) := by ring
    have h3 : R'.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q'.1) =
        (R'.1 + F₁ * Q'.1) + F₁ * Polynomial.X ^ (m - F₁.natDegree) := by ring
    rw [h2, h3] at h'
    exact add_right_cancel h'
  have hRR : R.1 + R'.1 = F₁ * (Q.1 + Q'.1) := by
    have h0 : (R.1 + F₁ * Q.1) + (R'.1 + F₁ * Q'.1) = 0 := by rw [h1, zmod2_poly_add_self]
    calc R.1 + R'.1
        = (R.1 + R'.1) + ((F₁ * Q.1 + F₁ * Q'.1) + (F₁ * Q.1 + F₁ * Q'.1)) := by
            rw [zmod2_poly_add_self, add_zero]
      _ = (R.1 + F₁ * Q.1) + (R'.1 + F₁ * Q'.1) + (F₁ * Q.1 + F₁ * Q'.1) := by ring
      _ = 0 + (F₁ * Q.1 + F₁ * Q'.1) := by rw [h0]
      _ = F₁ * (Q.1 + Q'.1) := by ring
  have hQ : Q.1 = Q'.1 := by
    rcases Nat.eq_zero_or_pos F₁.natDegree with he0 | hepos
    · have hR0 : R.1 = 0 := by
        by_contra hne
        have hd' := R.2
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hne] at hd'
        have hd2 : R.1.natDegree < F₁.natDegree := WithBot.coe_lt_coe.mp hd'
        exact Nat.not_lt_zero _ (hd2.trans_eq he0)
      have hR0' : R'.1 = 0 := by
        by_contra hne
        have hd' := R'.2
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hne] at hd'
        have hd2 : R'.1.natDegree < F₁.natDegree := WithBot.coe_lt_coe.mp hd'
        exact Nat.not_lt_zero _ (hd2.trans_eq he0)
      rw [hR0, hR0', add_zero] at hRR
      exact zmod2_poly_eq_of_add_eq_zero ((mul_eq_zero.mp hRR.symm).resolve_left hF₁)
    · by_contra hne
      have hQQ : Q.1 + Q'.1 ≠ 0 := fun h0 => hne (zmod2_poly_eq_of_add_eq_zero h0)
      have hdeg1 : (F₁ * (Q.1 + Q'.1)).natDegree = F₁.natDegree + (Q.1 + Q'.1).natDegree :=
        natDegree_mul hF₁ hQQ
      have hdegR : (R.1 + R'.1).natDegree < F₁.natDegree := by
        calc (R.1 + R'.1).natDegree ≤ max R.1.natDegree R'.1.natDegree := natDegree_add_le _ _
        _ < F₁.natDegree := max_lt
            (natDegree_lt_of_degree_lt hepos (Polynomial.mem_degreeLT.mp R.2))
            (natDegree_lt_of_degree_lt hepos (Polynomial.mem_degreeLT.mp R'.2))
      rw [hRR] at hdegR
      omega
  have hR : R.1 = R'.1 := by
    calc R.1 = (R.1 + F₁ * Q.1) - F₁ * Q.1 := by ring
    _ = (R'.1 + F₁ * Q'.1) - F₁ * Q'.1 := by rw [h1, hQ]
    _ = R'.1 := by ring
  exact Prod.ext (Subtype.ext hR) (Subtype.ext hQ)

private lemma not_squarefree_sq_of_not_isUnit {p : (ZMod 2)[X]} (hnu : ¬ IsUnit p) :
    ¬ Squarefree (p ^ 2) := by
  intro hsq
  exact hnu (hsq p (by rw [sq]))

set_option linter.unusedVariables false in
/-- **Headline 4.**  The exact coset decomposition of the two-point correlation over
`F_{m,d}(𝔽₂)` into residue classes `R mod F₁` and quotient boxes
`degreeLT (ZMod 2) (m - F₁.natDegree)`, including the trivial `F₁ = 0` diagonal slice. -/
theorem family_Fmd_coset_decomposition (m d : ℕ) (hd : d < m) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∑ F : FamilyFmd m d, muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2)
    = ∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
        ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
          ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
            muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
              muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) := by
  let G : MonicDeg m → Polynomial.degreeLT (ZMod 2) (d + 1) → ℤ :=
    fun F₀ F₁ => muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
      muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2)
  have h1 : ∑ F : FamilyFmd m d, muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2)
      = ∑ p : MonicDeg m × Polynomial.degreeLT (ZMod 2) (d + 1), G p.1 p.2 :=
    Fintype.sum_equiv (fmdEquiv m d).symm
      (fun F : FamilyFmd m d => muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2))
      (fun p : MonicDeg m × Polynomial.degreeLT (ZMod 2) (d + 1) => G p.1 p.2)
      (fun F => by
        change muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2) =
          muZMod2 ((Classical.choose F.2).1.1 ^ 2 +
              Polynomial.X * (Classical.choose F.2).2.1 ^ 2) *
            muZMod2 ((Classical.choose F.2).1.1 ^ 2 +
              Polynomial.X * (Classical.choose F.2).2.1 ^ 2 + h₀ ^ 2)
        rw [← Classical.choose_spec F.2])
  have h2 : ∑ p : MonicDeg m × Polynomial.degreeLT (ZMod 2) (d + 1), G p.1 p.2
      = ∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1), ∑ F₀ : MonicDeg m, G F₀ F₁ := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [h1, h2]
  refine Finset.sum_congr rfl (fun F₁ _ => ?_)
  by_cases hF₁ : F₁.1 = 0
  · -- the `F₁ = 0` diagonal slice vanishes on both sides
    have hL : (∑ F₀ : MonicDeg m, G F₀ F₁) = 0 := by
      refine Finset.sum_eq_zero (fun F₀ _ => ?_)
      have hnu : ¬ IsUnit F₀.1 := by
        intro hu
        have hle : F₀.1.natDegree ≤ (1 : (ZMod 2)[X]).natDegree :=
          natDegree_le_of_dvd (isUnit_iff_dvd_one.mp hu) one_ne_zero
        rw [natDegree_one] at hle
        have hdeg : F₀.1.natDegree = m := F₀.2.2
        omega
      dsimp only [G]
      rw [hF₁, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero,
          mu_of_not_squarefree _ (not_squarefree_sq_of_not_isUnit hnu), zero_mul]
    rw [hL]
    symm
    refine Finset.sum_eq_zero (fun R _ => Finset.sum_eq_zero (fun Q _ => ?_))
    have hR0 : R.1 = 0 := by
      by_contra hne
      have hd' := R.2
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hne] at hd'
      have hd2 : R.1.natDegree < F₁.1.natDegree := WithBot.coe_lt_coe.mp hd'
      have hd3 : R.1.natDegree < (0 : (ZMod 2)[X]).natDegree := hd2.trans_eq (by rw [hF₁])
      rw [natDegree_zero] at hd3
      exact Nat.not_lt_zero _ hd3
    have hcs : cosetPolyMonic m F₁.1 R.1 Q.1 = 0 := by
      unfold cosetPolyMonic
      have e1 : F₁.1 * (Polynomial.X ^ (m - F₁.1.natDegree) + Q.1) = 0 :=
        mul_eq_zero_of_left hF₁ _
      have e2 : Polynomial.X * F₁.1 ^ 2 = 0 := by
        have : F₁.1 ^ 2 = 0 := by rw [hF₁]; ring
        rw [this, mul_zero]
      rw [e1, e2, hR0]
      simp
    rw [hcs, mu_of_not_squarefree 0 not_squarefree_zero, zero_mul]
  · -- `F₁ ≠ 0`: biject `M_m(𝔽₂)` with the residue/quotient boxes
    have he : F₁.1.natDegree < m := by
      have hd' : F₁.1.natDegree < d + 1 :=
        natDegree_lt_of_degree_lt (by omega) (Polynomial.mem_degreeLT.mp F₁.2)
      omega
    let φ : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree ×
        Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree) → MonicDeg m :=
      fun p => ⟨p.1.1 + F₁.1 * (Polynomial.X ^ (m - F₁.1.natDegree) + p.2.1),
        cosetMap_monic hF₁ he p.1 p.2⟩
    have hbij : Function.Bijective φ := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, ?_⟩
      · intro p p' h
        exact cosetMap_injective hF₁ (Subtype.ext_iff.mp h)
      · rw [Fintype.card_prod, card_degreeLT_zmod2, card_degreeLT_zmod2,
            card_monic_deg_zmod2, ← pow_add]
        congr 1; omega
    have h3 : (∑ F₀ : MonicDeg m, G F₀ F₁)
        = ∑ p : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree ×
            Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
          muZMod2 ((φ p).1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
            muZMod2 ((φ p).1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2) :=
      (Fintype.sum_equiv (Equiv.ofBijective φ hbij)
        (fun p : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree ×
            Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree) =>
          muZMod2 ((φ p).1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
            muZMod2 ((φ p).1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2))
        (fun F₀ : MonicDeg m => G F₀ F₁) (fun _ => rfl)).symm
    rw [h3, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun R _ => Finset.sum_congr rfl (fun Q _ => ?_))
    rfl

/-! ## 5. Theorem 1.3(i)-type assembly -/

private lemma abs_mu_le_one (F : (ZMod 2)[X]) : |muZMod2 F| ≤ 1 := by
  by_cases h : Squarefree F
  · rcases sqfree_mu_eq_one_or_neg_one F h with e | e <;> simp [e]
  · rw [mu_of_not_squarefree F h]; simp

open Classical in
/-- The unnormalized assembly: per-coset Dickson bounds on the bulk `F₁ ≠ 0 ∧ D ≤ deg F₁ ≤ d`
plus the trivial bound `2^m` on the lower-degree tail `F₁ = 0 ∨ deg F₁ < D`. -/
theorem coset_chowla_raw_bound
    (m d D : ℕ) (hd : d < m) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    (ρ : (ZMod 2)[X] → (ZMod 2)[X] → ℕ)
    (hcos : ∀ (F₁ R : (ZMod 2)[X]), F₁ ≠ 0 → D ≤ F₁.natDegree → F₁.natDegree ≤ d →
      R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree →
      IsCoprime R F₁ → IsCoprime (R + h₀) F₁ →
      ∃ (q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) → ZMod 2)
        (B : LinearMap.BilinForm (ZMod 2) (Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree))),
        (∀ x y, B x y = q (x + y) + q x + q y + q 0) ∧
        (∀ x, B x x = 0) ∧
        (m - F₁.natDegree) -
          Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) = 2 * ρ F₁ R ∧
        (∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
          muZMod2 (cosetPolyMonic m F₁ R Q.1) * muZMod2 (cosetPolyMonic m F₁ R Q.1 + h₀ ^ 2) =
            if q Q = 0 then 1 else -1)) :
    |(∑ F : FamilyFmd m d, (muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2) : ℝ))|
      ≤ (∑ F₁ ∈ Finset.univ.filter
            (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
              F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
          ∑ R ∈ Finset.univ.filter
              (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
                IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
            (2 : ℝ) ^ (m - F₁.1.natDegree - ρ F₁.1 R.1)) +
        (∑ _F₁ ∈ Finset.univ.filter
            (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
              F₁.1 = 0 ∨ F₁.1.natDegree < D),
          (2 : ℝ) ^ m) := by
  have hdecomp := family_Fmd_coset_decomposition m d hd h₀ hh₀
  have hcast : (∑ F : FamilyFmd m d, (muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2) : ℝ))
      = ∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
          ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ) := by
    have h0 : (∑ F : FamilyFmd m d, (muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2) : ℝ))
        = ((∑ F : FamilyFmd m d, muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2) : ℤ) : ℝ) := by
      simp [Int.cast_sum]
    rw [h0, hdecomp]
    simp [Int.cast_sum]
  rw [hcast]
  have hsplit : (∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
        ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
          ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
            ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
              muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ))
      = (∑ F₁ ∈ Finset.univ.filter
            (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
              F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
          ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)) +
        (∑ F₁ ∈ Finset.univ.filter
            (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
              ¬ (F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree)),
          ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hbulk : ∀ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
      (F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree) →
      |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
        ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
          ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
            muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)|
        ≤ ∑ R ∈ Finset.univ.filter
            (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
              IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
          (2 : ℝ) ^ (m - F₁.1.natDegree - ρ F₁.1 R.1) := by
    intro F₁ hdeg
    have hFdeg : F₁.1.natDegree ≤ d := by
      have h1 := natDegree_lt_of_degree_lt (by omega) (Polynomial.mem_degreeLT.mp F₁.2)
      omega
    calc |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)|
        ≤ ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            |∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            (if IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1
              then (2 : ℝ) ^ (m - F₁.1.natDegree - ρ F₁.1 R.1) else 0) := by
            refine Finset.sum_le_sum (fun R _ => ?_)
            split_ifs with hgood
            · obtain ⟨q, B, hB, halt, hrank, hq⟩ :=
                hcos F₁.1 R.1 hdeg.1 hdeg.2 hFdeg R.2 hgood.1 hgood.2
              exact coset_mobius_sum_dickson_bound (m - F₁.1.natDegree) (ρ F₁.1 R.1) q B
                hB halt hrank
                (fun Q => muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                  muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2)) hq
            · have hz : (∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                  ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                    muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)) = 0 := by
                refine Finset.sum_eq_zero (fun Q _ => ?_)
                have hb : ¬ IsCoprime R.1 F₁.1 ∨ ¬ IsCoprime (R.1 + h₀) F₁.1 := by
                  by_contra hnb
                  have hnb1 : IsCoprime R.1 F₁.1 := by
                    by_contra h1; exact hnb (Or.inl h1)
                  have hnb2 : IsCoprime (R.1 + h₀) F₁.1 := by
                    by_contra h2; exact hnb (Or.inr h2)
                  exact hgood ⟨hnb1, hnb2⟩
                have hzero : muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                    muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) = 0 := by
                  rw [cosetPolyMonic_eq_cosetPoly]
                  exact coset_mobius_product_eq_zero_of_not_coprime F₁.1 R.1 h₀
                    (Polynomial.X ^ (m - F₁.1.natDegree) + Q.1) hb
                rw [hzero]
                simp
              rw [hz, abs_zero]
      _ = ∑ R ∈ Finset.univ.filter
            (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
              IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
          (2 : ℝ) ^ (m - F₁.1.natDegree - ρ F₁.1 R.1) := (Finset.sum_filter _ _).symm
  have htail : ∀ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
      |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
        ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
          ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
            muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ m := by
    intro F₁
    have hFdeg : F₁.1.natDegree ≤ d := by
      have h1 := natDegree_lt_of_degree_lt (by omega) (Polynomial.mem_degreeLT.mp F₁.2)
      omega
    calc |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)|
        ≤ ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            |∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              |((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)| :=
            Finset.sum_le_sum (fun R _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            ∑ _Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun R _ => Finset.sum_le_sum (fun Q _ => ?_))
            rw [← Int.cast_abs]
            calc ((|muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                    muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2)| : ℤ) : ℝ)
                = ((|muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1)| *
                    |muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2)| : ℤ) : ℝ) := by rw [abs_mul]
              _ ≤ (((1 : ℤ) * (1 : ℤ) : ℤ) : ℝ) := Int.cast_le.mpr (mul_le_mul
                    (abs_mu_le_one _) (abs_mu_le_one _) (abs_nonneg _) (by norm_num))
              _ = 1 := by norm_cast
      _ = (Fintype.card (Polynomial.degreeLT (ZMod 2) F₁.1.natDegree) : ℝ) *
            (Fintype.card (Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree)) : ℝ) * 1 := by
            simp [Finset.sum_const, Finset.card_univ]
      _ = (2 : ℝ) ^ m := by
            rw [card_degreeLT_zmod2, card_degreeLT_zmod2]
            push_cast
            rw [mul_one, ← pow_add]
            congr 1; omega
  rw [hsplit]
  calc |(∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
            ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
              ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                  muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)) +
          (∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                ¬ (F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree)),
            ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
              ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                  muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ))|
      ≤ |∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
            ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
              ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                  muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)| +
        |∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                ¬ (F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree)),
            ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
              ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                  muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)| := abs_add_le _ _
    _ ≤ (∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
            ∑ R ∈ Finset.univ.filter
                (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
                  IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
              (2 : ℝ) ^ (m - F₁.1.natDegree - ρ F₁.1 R.1)) +
          (∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 = 0 ∨ F₁.1.natDegree < D),
            (2 : ℝ) ^ m) := by
        refine add_le_add ?_ ?_
        · calc |∑ F₁ ∈ Finset.univ.filter
                    (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                      F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
                  ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
                    ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                      ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                        muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)|
              ≤ ∑ F₁ ∈ Finset.univ.filter
                    (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                      F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
                  |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
                    ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                      ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                        muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ F₁ ∈ Finset.univ.filter
                    (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                      F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
                  ∑ R ∈ Finset.univ.filter
                      (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
                        IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
                    (2 : ℝ) ^ (m - F₁.1.natDegree - ρ F₁.1 R.1) :=
                  Finset.sum_le_sum (fun F₁ hF => hbulk F₁ (Finset.mem_filter.mp hF).2)
        · calc |∑ F₁ ∈ Finset.univ.filter
                    (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                      ¬ (F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree)),
                  ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
                    ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                      ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                        muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)|
              ≤ ∑ F₁ ∈ Finset.univ.filter
                    (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                      ¬ (F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree)),
                  |∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
                    ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
                      ((muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1) *
                        muZMod2 (cosetPolyMonic m F₁.1 R.1 Q.1 + h₀ ^ 2) : ℤ) : ℝ)| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ F₁ ∈ Finset.univ.filter
                    (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                      ¬ (F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree)),
                  (2 : ℝ) ^ m :=
                  Finset.sum_le_sum (fun F₁ _ => htail F₁)
            _ = ∑ F₁ ∈ Finset.univ.filter
                    (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                      F₁.1 = 0 ∨ F₁.1.natDegree < D),
                  (2 : ℝ) ^ m :=
                  Finset.sum_congr
                    (by ext F₁; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
                      not_and_or, not_not, not_le])
                    (fun _ _ => rfl)

open Classical in
set_option linter.unusedVariables false in
/-- **Headline 5.**  Normalized Theorem 1.3(i)-type bound: the two-point correlation over
`F_{m,d}(𝔽₂)`, normalized by `|F_{m,d}(𝔽₂)| = 2^{m+d+1}`, is bounded by the assembled
per-coset Dickson bounds on the bulk `F₁ ≠ 0 ∧ D ≤ deg F₁ ≤ d` (matching Theorem 3.1 when
`2 * D ≥ m + deg h₀`) plus the trivial lower-degree tail `2^m` per `F₁ = 0 ∨ deg F₁ < D`. -/
theorem theorem_1_3_i_zmod2_assembly
    (m d D : ℕ) (hd : d < m) (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    (ρ : (ZMod 2)[X] → (ZMod 2)[X] → ℕ)
    (hcos : ∀ (F₁ R : (ZMod 2)[X]), F₁ ≠ 0 → D ≤ F₁.natDegree → F₁.natDegree ≤ d →
      R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree →
      IsCoprime R F₁ → IsCoprime (R + h₀) F₁ →
      ∃ (q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) → ZMod 2)
        (B : LinearMap.BilinForm (ZMod 2) (Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree))),
        (∀ x y, B x y = q (x + y) + q x + q y + q 0) ∧
        (∀ x, B x x = 0) ∧
        (m - F₁.natDegree) -
          Module.finrank (ZMod 2) (LinearMap.ker (radicalMap B)) = 2 * ρ F₁ R ∧
        (∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
          muZMod2 (cosetPolyMonic m F₁ R Q.1) * muZMod2 (cosetPolyMonic m F₁ R Q.1 + h₀ ^ 2) =
            if q Q = 0 then 1 else -1)) :
    |(1 / (2 : ℝ) ^ (m + d + 1)) *
        (∑ F : FamilyFmd m d, (muZMod2 F.1 * muZMod2 (F.1 + h₀ ^ 2) : ℝ))|
      ≤ (1 / (2 : ℝ) ^ (m + d + 1)) *
        ((∑ F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 ≠ 0 ∧ D ≤ F₁.1.natDegree),
            ∑ R ∈ Finset.univ.filter
                (fun R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree =>
                  IsCoprime R.1 F₁.1 ∧ IsCoprime (R.1 + h₀) F₁.1),
              (2 : ℝ) ^ (m - F₁.1.natDegree - ρ F₁.1 R.1)) +
          (∑ _F₁ ∈ Finset.univ.filter
              (fun F₁ : Polynomial.degreeLT (ZMod 2) (d + 1) =>
                F₁.1 = 0 ∨ F₁.1.natDegree < D),
            (2 : ℝ) ^ m)) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact coset_chowla_raw_bound m d D hd h₀ hh₀ ρ hcos

/-! ## 6. Concrete exact check at `m = 1`, `d = 0`, `h₀ = 1` -/

private lemma natDegree_quad : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree!
  · rw [coeff_add, coeff_add, coeff_X_pow, coeff_X, coeff_one]
    decide

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  exact h c

private lemma quad_no_root : ∀ x : ZMod 2, ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]).IsRoot x := by
  intro x
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · simp [IsRoot, eval_add, eval_pow, eval_X, eval_one]
  · simp [IsRoot, eval_add, eval_pow, eval_X, eval_one]
    decide

private lemma irr_quad : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ quad_no_root
  rw [Finset.mem_Icc, natDegree_quad]
  decide

private lemma natDegree_lin : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · compute_degree!
  · rw [coeff_add, coeff_X, coeff_one]
    decide

private lemma irr_lin : Irreducible (X + 1 : (ZMod 2)[X]) := by
  apply irreducible_of_degree_eq_one
  have hne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h
    have h1 := natDegree_lin
    rw [h, natDegree_zero] at h1
    omega
  rw [degree_eq_natDegree hne, natDegree_lin]
  rfl

private lemma isRelPrime_X_X_add_one : IsRelPrime (X : (ZMod 2)[X]) (X + 1) := by
  refine irreducible_X.isRelPrime_iff_not_dvd.mpr ?_
  intro hdvd
  have h1 : (X : (ZMod 2)[X]) ∣ 1 := by
    have hsub : (1 : (ZMod 2)[X]) = (X + 1) - X := by ring
    rw [hsub]
    exact dvd_sub hdvd dvd_rfl
  exact irreducible_X.not_isUnit (isUnit_iff_dvd_one.mpr h1)

/-- **Concrete exact check.**  The `m = 1`, `d = 0` family `F_{1,0}(𝔽₂) = {X², (X+1)², X²+X,
X²+X+1}` with shift `h₀ = 1` has two-point correlation exactly `-2`. -/
theorem theorem_m1_exact :
    muZMod2 (X ^ 2) * muZMod2 (X ^ 2 + 1)
    + muZMod2 ((X + 1) ^ 2) * muZMod2 ((X + 1) ^ 2 + 1)
    + muZMod2 (X ^ 2 + X) * muZMod2 (X ^ 2 + X + 1)
    + muZMod2 (X ^ 2 + X + 1) * muZMod2 (X ^ 2 + X) = -2 := by
  have hsq : ((X + 1) ^ 2 : (ZMod 2)[X]) = X ^ 2 + 1 := by
    rw [char2_add_sq_poly, one_pow]
  have h1 : (X ^ 2 + 1 : (ZMod 2)[X]) = (X + 1) ^ 2 := hsq.symm
  have h2 : ((X + 1) ^ 2 + 1 : (ZMod 2)[X]) = X ^ 2 := by
    calc ((X + 1) ^ 2 + 1 : (ZMod 2)[X]) = X ^ 2 + 1 + 1 := by rw [hsq]
    _ = X ^ 2 + (1 + 1) := by ring
    _ = X ^ 2 + 0 := by rw [zmod2_poly_add_self]
    _ = X ^ 2 := add_zero _
  have h3 : (X ^ 2 + X : (ZMod 2)[X]) = X * (X + 1) := by ring
  have hm1 : muZMod2 (X ^ 2) = 0 :=
    mu_of_not_squarefree _ (not_squarefree_sq_of_not_isUnit irreducible_X.not_isUnit)
  have hm2 : muZMod2 ((X + 1) ^ 2) = 0 :=
    mu_of_not_squarefree _ (not_squarefree_sq_of_not_isUnit irr_lin.not_isUnit)
  have hm4 : muZMod2 (X ^ 2 + X + 1) = -1 := mu_irreducible _ irr_quad
  have hm3 : muZMod2 (X ^ 2 + X) = 1 := by
    rw [h3, mu_mul_coprime X (X + 1) isRelPrime_X_X_add_one, mu_irreducible X irreducible_X,
        mu_irreducible (X + 1) irr_lin]
    ring
  rw [h1, h2, hm1, hm2, hm3, hm4]
  ring
end Char2Chowla.Part7
