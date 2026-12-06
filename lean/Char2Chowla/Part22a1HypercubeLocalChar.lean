/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part2DoubleFrobenius
import Char2Chowla.Part5Char2PolyBridge
import Char2Chowla.Part16EndToEndFullSpaceChowla
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase
import Char2Chowla.Part17cDoubleFrobeniusGlobalBridge
import Char2Chowla.Part17dRegionIIIRegionIVAndFullSpaceUnconditional
import Char2Chowla.Part17fGlobalPhaseClosure
import Char2Chowla.Part18cFourNinthsTheorem
import Char2Chowla.Part19aW8LocalBound
import Char2Chowla.Part20a1OddLocalization
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 22a1: Hypercube Subspaces, Good-Prime Cardinality, and Local Hypercube Character

This module builds the foundations for **Theorem 1.2(i)** (unconditional elementary exponent-`1`
bounds for all `2^d`-point square hypercubes over `(ZMod 2)[X]`):

1. Iterated inverse Frobenius `rt2Pow` and trace adjoints over any finite field `E` of char `2`.
2. Abstract local hypercube character `chiHyper` on a `d`-dimensional `𝔽₂`-subspace `V ⊆ E`,
   `W_P`-translation invariance, and `(a, b) ↦ (x, y)` Walsh transform reduction.
3. Polynomial-ring `d`-dimensional `𝔽₂`-subspaces `V : Submodule (ZMod 2) (ZMod 2)[X]`,
   hypercube correlation `fullSpaceHypercubeCorr`, fibre sums `evenHypercubeFibreSum` /
   `oddHypercubeFibreSum`, good-prime injectivity `ν ↦ η_ν`, and the **unconditional good-prime
   inequality `2^d ≤ q_P` (`d ≤ deg P`)**.
4. **Lemma `lem:hypercube-char`** (`prod_chiP_eq_chiHyper`) and canonical even/odd Double-Frobenius
   box factorizations for arbitrary `2^d`-point hypercubes (`d ≥ 1`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part22a1

open Polynomial Finset

/-! ## §1. Iterated inverse Frobenius `rt2Pow` and trace helpers -/

section IteratedFrobenius

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

omit [Fintype E] in
theorem two_eq_zero_E : (2 : E) = 0 := by
  exact_mod_cast CharP.cast_eq_zero E 2

omit [Fintype E] in
theorem add_self_E (x : E) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

omit [Fintype E] in
theorem add_eq_zero_iff_E (a b : E) : a + b = 0 ↔ a = b :=
  Char2Chowla.Part17b.add_eq_zero_iff_eq a b

omit [Fintype E] in
theorem add_pow_two_pow (k : ℕ) (a b : E) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

omit [Fintype E] in
theorem sum_pow_two_pow {ι : Type*} (s : Finset ι) (f : ι → E) (k : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ k) = ∑ i ∈ s, (f i) ^ (2 ^ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_two_pow, ih, Finset.sum_insert ha]

/-- Iterated inverse Frobenius `x ↦ x^{2^{-k}}` on a finite field `E` of characteristic `2`. -/
noncomputable def rt2Pow : ℕ → E → E
  | 0, x => x
  | k + 1, x => Char2Chowla.Part19a.rt2 (rt2Pow k x)

theorem rt2Pow_zero (x : E) : rt2Pow 0 x = x := rfl

theorem rt2Pow_succ (k : ℕ) (x : E) :
    rt2Pow (k + 1) x = Char2Chowla.Part19a.rt2 (rt2Pow k x) := rfl

theorem rt2Pow_pow_two_pow (k : ℕ) (x : E) : (rt2Pow k x) ^ (2 ^ k) = x := by
  induction k with
  | zero => simp [rt2Pow]
  | succ k ih =>
    rw [rt2Pow_succ, pow_succ', pow_mul, Char2Chowla.Part19a.rt2_sq, ih]

theorem pow_two_pow_injective (k : ℕ) : Function.Injective (fun x : E => x ^ (2 ^ k)) := by
  intro a b h
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    apply (Char2Chowla.Part2.frobEquiv E).injective
    change (a ^ (2 ^ k)) ^ 2 = (b ^ (2 ^ k)) ^ 2
    rw [← pow_mul, ← pow_mul, ← pow_succ]
    exact h

theorem rt2Pow_of_pow_two_pow (k : ℕ) (x : E) : rt2Pow k (x ^ (2 ^ k)) = x :=
  pow_two_pow_injective k (rt2Pow_pow_two_pow k (x ^ (2 ^ k)))

theorem rt2Pow_add (k : ℕ) (a b : E) : rt2Pow k (a + b) = rt2Pow k a + rt2Pow k b := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, add_pow_two_pow, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

theorem rt2Pow_mul (k : ℕ) (a b : E) : rt2Pow k (a * b) = rt2Pow k a * rt2Pow k b := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, mul_pow, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

theorem rt2Pow_zero_arg (k : ℕ) : rt2Pow k (0 : E) = 0 := by
  apply pow_two_pow_injective k
  dsimp only
  rw [rt2Pow_pow_two_pow, zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))]

theorem rt2Pow_ne_zero {k : ℕ} {x : E} (hx : x ≠ 0) : rt2Pow k x ≠ 0 := fun h => by
  have h1 := rt2Pow_pow_two_pow k x
  rw [h, zero_pow (pow_ne_zero k (by decide : 2 ≠ 0))] at h1
  exact hx h1.symm

theorem rt2Pow_add_idx (a b : ℕ) (x : E) : rt2Pow (a + b) x = rt2Pow a (rt2Pow b x) := by
  apply pow_two_pow_injective (a + b)
  dsimp only
  rw [rt2Pow_pow_two_pow, pow_add, pow_mul, rt2Pow_pow_two_pow, rt2Pow_pow_two_pow]

omit [CharP E 2] [Fintype E] in
theorem tr_pow_two_pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (x : E) : tr (x ^ (2 ^ k)) = tr x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, htr_sq, ih]

theorem tr_rt2Pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (x : E) : tr (rt2Pow k x) = tr x := by
  rw [← tr_pow_two_pow tr htr_sq k (rt2Pow k x), rt2Pow_pow_two_pow]

theorem tr_mul_pow_two_pow (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (k : ℕ) (a x : E) : tr (a * x ^ (2 ^ k)) = tr (rt2Pow k a * x) := by
  rw [← tr_pow_two_pow tr htr_sq k (rt2Pow k a * x), mul_pow, rt2Pow_pow_two_pow]

/-- Bijection `x ↦ x^{2^k}` on a finite field `E` of characteristic `2`. -/
noncomputable def powTwoPowEquiv (k : ℕ) : E ≃ E where
  toFun x := x ^ (2 ^ k)
  invFun := rt2Pow k
  left_inv := rt2Pow_of_pow_two_pow k
  right_inv := rt2Pow_pow_two_pow k

end IteratedFrobenius

/-! ## §2. Finite-field `𝔽₂`-subspaces and abstract local hypercube character -/

section AbstractHypercubeChar

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]
noncomputable def subspaceFinset (V : Submodule (ZMod 2) E) : Finset E :=
  Finset.univ.filter (· ∈ V)

omit [CharP E 2] in
theorem mem_subspaceFinset (V : Submodule (ZMod 2) E) (x : E) :
    x ∈ subspaceFinset V ↔ x ∈ V := by
  simp [subspaceFinset]

omit [CharP E 2] in
/-- Cardinality of a `d`-dimensional `𝔽₂`-subspace `V ⊆ E`: `|V| = 2^{finrank V}`. -/
theorem card_subspaceFinset (V : Submodule (ZMod 2) E) :
    (subspaceFinset V).card = 2 ^ Module.finrank (ZMod 2) V := by
  have hcard : (subspaceFinset V).card = Fintype.card V := by
    rw [subspaceFinset, ← Fintype.card_subtype]
  rw [hcard]
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Character orthogonality over an `𝔽₂`-subspace `V ⊆ E`:
`∑_{η ∈ V} (-1)^{tr(u η)} = |V|` if `u ∈ V^⊥`, and `0` otherwise. -/
theorem sum_signZ2_subspace (tr : E →+ ZMod 2) (V : Submodule (ZMod 2) E) (u : E) :
    ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * η)) =
      if ∀ η ∈ V, tr (u * η) = 0 then ((subspaceFinset V).card : ℤ) else 0 := by
  by_cases hperp : ∀ η ∈ V, tr (u * η) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hperp)]
    calc ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * η))
        = ∑ _η ∈ subspaceFinset V, (1 : ℤ) :=
          Finset.sum_congr rfl (fun η hη => by
            rw [hperp η ((mem_subspaceFinset V η).mp hη)]; rfl)
      _ = ((subspaceFinset V).card : ℤ) := by simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hperp)]
    push Not at hperp
    obtain ⟨η₀, hη₀V, hne⟩ := hperp
    have h1 : tr (u * η₀) = 1 :=
      ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (tr (u * η₀))).resolve_left hne
    set S := ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * η))
    have hshift : S = -S := by
      have hre : S = ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * (η + η₀))) := by
        refine (Finset.sum_bij (fun η _ => η + η₀) ?_ ?_ ?_ ?_).symm
        · intro η hη
          rw [mem_subspaceFinset] at hη ⊢
          exact V.add_mem hη hη₀V
        · intro a _ b _ h; exact add_right_cancel h
        · intro η hη
          refine ⟨η + η₀, ?_, by rw [add_assoc, add_self_E, add_zero]⟩
          rw [mem_subspaceFinset] at hη ⊢
          exact V.add_mem hη hη₀V
        · intro η _; rfl
      calc S = ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (u * (η + η₀))) := hre
        _ = ∑ η ∈ subspaceFinset V, -(Char2Chowla.Part2.signZ2 (tr (u * η))) := by
            refine Finset.sum_congr rfl (fun η _ => ?_)
            rw [mul_add, map_add, h1, Char2Chowla.Part2.signZ2_add]
            change Char2Chowla.Part2.signZ2 _ * (-1 : ℤ) = _; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    omega

/-- Abstract local hypercube character `χ_P^V(a, b)` in Lemma `lem:hypercube-char`:
vanishes iff `x = a + σ² b ∈ V`, and otherwise equals
`(-1)^{tr (∑_{η ∈ V} (b + s(η) + σ D)³ / (D² (x + η)))}`. -/
noncomputable def chiHyper (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (a b : E) : ℤ :=
  let x := a + σ ^ 2 * b
  if x ∈ V then 0
  else Char2Chowla.Part2.signZ2
    (tr (∑ η ∈ subspaceFinset V, (b + s η + σ * D) ^ 3 / (D ^ 2 * (x + η))))

/-- Local hypercube character in `(x, y)` coordinates (`x = a + σ² b`, `y = b + σ D`). -/
noncomputable def chiHyperXY (tr : E →+ ZMod 2) (D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (x y : E) : ℤ :=
  if x ∈ V then 0
  else Char2Chowla.Part2.signZ2
    (tr (∑ η ∈ subspaceFinset V, (y + s η) ^ 3 / (D ^ 2 * (x + η))))

/-- 2D Walsh–Hadamard transform `χ̂_P^V(u, v)` of the local hypercube character. -/
noncomputable def walshHyper (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (u v : E) : ℤ :=
  ∑ a : E, ∑ b : E,
    chiHyper tr σ D V s a b * Char2Chowla.Part2.signZ2 (tr (u * a + v * b))

/-- Shifted local hypercube character `g_{V, δ}(a, b) = χ_P^V(a, b) · χ_P^V(a + δ₁, b + δ₂)`. -/
noncomputable def gHyperShift (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (δ₁ δ₂ a b : E) : ℤ :=
  chiHyper tr σ D V s a b * chiHyper tr σ D V s (a + δ₁) (b + δ₂)

/-- 2D Walsh–Hadamard transform of `g_{V, δ}`. -/
noncomputable def walshHyperShift (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (δ₁ δ₂ ζ₁ ζ₂ : E) : ℤ :=
  ∑ a : E, ∑ b : E,
    gHyperShift tr σ D V s δ₁ δ₂ a b * Char2Chowla.Part2.signZ2 (tr (ζ₁ * a + ζ₂ * b))

/-- `W_P`-invariance of `chiHyper`: translating `(a, b)` by `(r₀, s(η₀))` with `η₀ ∈ V`
and `r₀ + σ² s(η₀) = η₀` leaves `chiHyper` unchanged. -/
theorem chiHyper_W_invariant (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (hs_add : ∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂)
    {η₀ r₀ : E} (hη₀ : η₀ ∈ V) (hr₀ : r₀ + σ ^ 2 * s η₀ = η₀) (a b : E) :
    chiHyper tr σ D V s (a + r₀) (b + s η₀) = chiHyper tr σ D V s a b := by
  unfold chiHyper
  dsimp only
  have hx : (a + r₀) + σ ^ 2 * (b + s η₀) = (a + σ ^ 2 * b) + η₀ := by
    linear_combination hr₀
  rw [hx]
  have hmem : (a + σ ^ 2 * b) + η₀ ∈ V ↔ a + σ ^ 2 * b ∈ V := by
    constructor
    · intro h
      have h1 := V.add_mem h hη₀
      rwa [add_assoc, add_self_E, add_zero] at h1
    · intro h; exact V.add_mem h hη₀
  by_cases hc : a + σ ^ 2 * b ∈ V
  · simp only [hmem.mpr hc, hc, ↓reduceIte]
  · simp only [show ¬ (a + σ ^ 2 * b + η₀ ∈ V) from fun h => hc (hmem.mp h), hc, ↓reduceIte]
    congr 2
    refine Finset.sum_bij (fun η _ => η + η₀) ?_ ?_ ?_ ?_
    · intro η hη
      rw [mem_subspaceFinset] at hη ⊢; exact V.add_mem hη hη₀
    · intro x _ y _ h; exact add_right_cancel h
    · intro η hη
      refine ⟨η + η₀, ?_, by rw [add_assoc, add_self_E, add_zero]⟩
      rw [mem_subspaceFinset] at hη ⊢; exact V.add_mem hη hη₀
    · intro η hη
      have hηV : η ∈ V := (mem_subspaceFinset V η).mp hη
      rw [hs_add η hηV η₀ hη₀]
      congr 1
      · congr 1; ring
      · congr 1; ring

omit [CharP E 2] in
/-- `chiHyper` in `(x, y)` coordinates (`x = a + σ² b`, `y = b + σ D`). -/
theorem chiHyper_eq_chiHyperXY (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (a b : E) :
    chiHyper tr σ D V s a b = chiHyperXY tr D V s (a + σ ^ 2 * b) (b + σ * D) := by
  unfold chiHyper chiHyperXY
  dsimp only
  split_ifs
  · rfl
  · congr 2
    refine Finset.sum_congr rfl (fun η _ => ?_)
    congr 1; congr 1; ring

omit [CharP E 2] in
/-- `|chiHyper| ≤ 1`. -/
theorem abs_chiHyper_le_one (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (a b : E) : |chiHyper tr σ D V s a b| ≤ 1 := by
  unfold chiHyper; dsimp only
  split_ifs
  · simp
  · rw [Char2Chowla.Part2.abs_signZ2]

omit [CharP E 2] in
/-- `|walshHyperShift| ≤ |E|²` trivially for all shifts and frequencies. -/
theorem abs_walshHyperShift_le_card_sq (tr : E →+ ZMod 2) (σ D : E) (V : Submodule (ZMod 2) E)
    (s : E → E) (δ₁ δ₂ ζ₁ ζ₂ : E) :
    |walshHyperShift tr σ D V s δ₁ δ₂ ζ₁ ζ₂| ≤ (Fintype.card E : ℤ) ^ 2 := by
  unfold walshHyperShift
  calc |∑ a : E, ∑ b : E, gHyperShift tr σ D V s δ₁ δ₂ a b *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * a + ζ₂ * b))|
      ≤ ∑ a : E, ∑ b : E, |gHyperShift tr σ D V s δ₁ δ₂ a b *
          Char2Chowla.Part2.signZ2 (tr (ζ₁ * a + ζ₂ * b))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _a : E, ∑ _b : E, (1 : ℤ) := by
        refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
        rw [abs_mul, Char2Chowla.Part2.abs_signZ2, mul_one]
        unfold gHyperShift
        rw [abs_mul]
        exact (mul_le_mul (abs_chiHyper_le_one tr σ D V s a b)
          (abs_chiHyper_le_one tr σ D V s (a + δ₁) (b + δ₂))
          (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
    _ = (Fintype.card E : ℤ) ^ 2 := by simp [sq]

end AbstractHypercubeChar

/-! ## §3. Polynomial-ring hypercube subspaces, good primes, and `2^d ≤ q_P` -/

section PolynomialHypercube

open scoped Classical

/-- `split0` is additive on `(ZMod 2)[X]`. -/
theorem split0_add (f g : (ZMod 2)[X]) :
    Char2Chowla.Part5.split0 (f + g) =
      Char2Chowla.Part5.split0 f + Char2Chowla.Part5.split0 g := by
  ext j
  rw [Polynomial.coeff_add, Char2Chowla.Part17d.coeff_split0_eq,
    Char2Chowla.Part17d.coeff_split0_eq, Char2Chowla.Part17d.coeff_split0_eq,
    Polynomial.coeff_add]

/-- `split1` is additive on `(ZMod 2)[X]`. -/
theorem split1_add (f g : (ZMod 2)[X]) :
    Char2Chowla.Part5.split1 (f + g) =
      Char2Chowla.Part5.split1 f + Char2Chowla.Part5.split1 g := by
  ext j
  rw [Polynomial.coeff_add, Char2Chowla.Part17d.coeff_split1_eq,
    Char2Chowla.Part17d.coeff_split1_eq, Char2Chowla.Part17d.coeff_split1_eq,
    Polynomial.coeff_add]

theorem split0_zero : Char2Chowla.Part5.split0 0 = 0 := by
  ext j; rw [Char2Chowla.Part17d.coeff_split0_eq, Polynomial.coeff_zero, Polynomial.coeff_zero]

theorem split1_zero : Char2Chowla.Part5.split1 0 = 0 := by
  ext j; rw [Char2Chowla.Part17d.coeff_split1_eq, Polynomial.coeff_zero, Polynomial.coeff_zero]

/-- Any finite-dimensional `𝔽₂`-subspace `V` of `(ZMod 2)[X]` is finite as a set. -/
theorem finite_of_finiteDimensional (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : (V : Set (ZMod 2)[X]).Finite := by
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  have _ : Finite V := Finite.of_equiv _ e.symm
  exact Set.toFinite (V : Set (ZMod 2)[X])

/-- The `Finset` of elements of a finite-dimensional `𝔽₂`-subspace `V ⊆ (ZMod 2)[X]`. -/
noncomputable def hypercubeFinset (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : Finset (ZMod 2)[X] :=
  (finite_of_finiteDimensional V).toFinset

theorem mem_hypercubeFinset (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (ν : (ZMod 2)[X]) :
    ν ∈ hypercubeFinset V ↔ ν ∈ V :=
  Set.Finite.mem_toFinset _

theorem card_hypercubeFinset (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] :
    (hypercubeFinset V).card = 2 ^ Module.finrank (ZMod 2) V := by
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  have _ : Finite V := Finite.of_equiv _ e.symm
  let _ : Fintype V := Fintype.ofFinite V
  have hcard : (hypercubeFinset V).card = Fintype.card V := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1, (mem_hypercubeFinset V x.1).mp x.2⟩
        invFun := fun x => ⟨x.1, (mem_hypercubeFinset V x.1).mpr x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hcard]
  have e : V ≃ (Fin (Module.finrank (ZMod 2) V) → ZMod 2) :=
    (Module.finBasis (ZMod 2) V).equivFun.toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- Maximum degree `H_V = max_{ν ∈ V} deg ν`. -/
noncomputable def hypercubeMaxDeg (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : ℕ :=
  (hypercubeFinset V).sup Polynomial.natDegree

theorem natDegree_le_hypercubeMaxDeg (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] {ν : (ZMod 2)[X]} (hν : ν ∈ V) :
    ν.natDegree ≤ hypercubeMaxDeg V :=
  Finset.le_sup (f := Polynomial.natDegree) ((mem_hypercubeFinset V ν).mpr hν)

/-- Bad-prime product `B_V = ∏_{ν ∈ V \ {0}} ν`. -/
noncomputable def hypercubeBadPoly (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : (ZMod 2)[X] :=
  ∏ ν ∈ (hypercubeFinset V).erase 0, ν

theorem hypercubeBadPoly_ne_zero (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : hypercubeBadPoly V ≠ 0 := by
  unfold hypercubeBadPoly
  exact Finset.prod_ne_zero_iff.mpr (fun ν hν => (Finset.mem_erase.mp hν).1)

theorem not_dvd_of_not_dvd_badPoly (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] {P ν : (ZMod 2)[X]}
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) (hνV : ν ∈ V) (hν0 : ν ≠ 0) : ¬ (P ∣ ν) := fun hPν =>
  hPB (dvd_trans hPν (Finset.dvd_prod_of_mem (fun x => x)
    (Finset.mem_erase.mpr ⟨hν0, (mem_hypercubeFinset V ν).mpr hνV⟩)))

/-- Normalized full-space `2^d`-point square hypercube correlation over `M_n(𝔽₂)`:
`(1 / 2^n) ∑_{F ∈ M_n(𝔽₂)} ∏_{ν ∈ V} μ(F + ν²)`. -/
noncomputable def fullSpaceHypercubeCorr (n : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ F : Char2Chowla.Part16.MonicDeg n,
      ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)

/-- Even-degree hypercube fibre sum `S_V(F₁; m) = ∑_{F₀ ∈ M_m} ∏_{ν ∈ V} μ((F₀ + ν)² + X F₁²)`. -/
noncomputable def evenHypercubeFibreSum (m : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
    ∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2)

/-- Odd-degree hypercube fibre sum `S_V^{odd}(F₁; m) = ∑_{F₀ ∈ V_{m+1}} ∏_{ν ∈ V} μ((F₀ + ν)² + X F₁²)`. -/
noncomputable def oddHypercubeFibreSum (m : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
    ∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2)

theorem abs_fullSpaceHypercubeCorr_le_one (n : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] : |fullSpaceHypercubeCorr n V| ≤ 1 := by
  unfold fullSpaceHypercubeCorr
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)]
  have hsum : |∑ F : Char2Chowla.Part16.MonicDeg n,
      ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ n := by
    calc _ ≤ ∑ F : Char2Chowla.Part16.MonicDeg n,
            |((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _F : Char2Chowla.Part16.MonicDeg n, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun F _ => ?_)
          rw [← Int.cast_abs, Finset.abs_prod]
          have h1 : (∏ ν ∈ hypercubeFinset V, |Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2)|) ≤ 1 :=
            (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun ν _ => Char2Chowla.Part17a.abs_muZMod2_le_one _)).trans_eq Finset.prod_const_one
          exact_mod_cast h1
      _ = (2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]; simp
  calc (1 / (2 : ℝ) ^ n) * _ ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

theorem abs_evenHypercubeFibreSum_le_pow (m : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (F₁ : (ZMod 2)[X]) :
    |evenHypercubeFibreSum m V F₁| ≤ (2 : ℤ) ^ m := by
  unfold evenHypercubeFibreSum
  calc _ ≤ ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          |∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (1 : ℤ) := by
        refine Finset.sum_le_sum (fun F₀ _ => ?_)
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun ν _ => Char2Chowla.Part17a.abs_muZMod2_le_one _)).trans_eq Finset.prod_const_one
    _ = (2 : ℤ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]; simp

theorem abs_oddHypercubeFibreSum_le_pow (m : ℕ) (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (F₁ : (ZMod 2)[X]) :
    |oddHypercubeFibreSum m V F₁| ≤ (2 : ℤ) ^ (m + 1) := by
  unfold oddHypercubeFibreSum
  calc _ ≤ ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
          |∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F₀ : Polynomial.degreeLT (ZMod 2) (m + 1), (1 : ℤ) := by
        refine Finset.sum_le_sum (fun F₀ _ => ?_)
        rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun ν _ => Char2Chowla.Part17a.abs_muZMod2_le_one _)).trans_eq Finset.prod_const_one
    _ = (2 : ℤ) ^ (m + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]; simp

/-- Frobenius fibre decomposition of `fullSpaceHypercubeCorr (2 * m) V`. -/
theorem fullSpaceHypercubeCorr_even_frobenius (m : ℕ) (hm : 1 ≤ m)
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V] :
    fullSpaceHypercubeCorr (2 * m) V =
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, (evenHypercubeFibreSum m V F₁.1 : ℝ) := by
  unfold fullSpaceHypercubeCorr evenHypercubeFibreSum
  congr 1
  rw [Char2Chowla.Part16.full_space_sum_frobenius m hm
    (fun F => ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F + ν ^ 2) : ℤ) : ℝ)),
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun F₁ _ => ?_)
  push_cast
  refine Finset.sum_congr rfl (fun F₀ _ => ?_)
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  congr 2
  rw [CharTwo.add_sq]; ring

/-- Frobenius fibre decomposition of `fullSpaceHypercubeCorr (2 * m + 1) V`. -/
theorem fullSpaceHypercubeCorr_odd_frobenius (m : ℕ)
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V] :
    fullSpaceHypercubeCorr (2 * m + 1) V =
      (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, (oddHypercubeFibreSum m V F₁.1 : ℝ) := by
  unfold fullSpaceHypercubeCorr oddHypercubeFibreSum
  congr 1
  have hsum : (∑ F : Char2Chowla.Part16.MonicDeg (2 * m + 1),
      ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ)) =
      ∑ p : Polynomial.degreeLT (ZMod 2) (m + 1) × Char2Chowla.Part16.MonicDeg m,
        ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2
          (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + ν ^ 2) : ℤ) : ℝ) := by
    refine Fintype.sum_equiv (Char2Chowla.Part20a1.oddFrobSplitEquiv m) _ _ (fun F => ?_)
    have hsp := Char2Chowla.Part5.frobenius_split_exists F.1
    change ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2 (F.1 + ν ^ 2) : ℤ) : ℝ) =
      ((∏ ν ∈ hypercubeFinset V, Char2Chowla.Part5.muZMod2
        ((Char2Chowla.Part5.split0 F.1) ^ 2 + Polynomial.X * (Char2Chowla.Part5.split1 F.1) ^ 2 + ν ^ 2) : ℤ) : ℝ)
    rw [← hsp]
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun F₁ _ => ?_)
  push_cast
  refine Finset.sum_congr rfl (fun F₀ _ => ?_)
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  congr 2
  rw [CharTwo.add_sq]; ring

/-- `𝔽₂`-linear map `ν ↦ η_ν = (split0 ν mod P) + σ² (split1 ν mod P)` into `AdjoinRoot P`. -/
noncomputable def etaLinearMap (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (ZMod 2)[X] →ₗ[ZMod 2] AdjoinRoot P where
  toFun ν := Char2Chowla.Part17b.etaLocal P ν
  map_add' a b := by
    unfold Char2Chowla.Part17b.etaLocal
    rw [split0_add, split1_add, map_add, map_add]
    ring
  map_smul' c a := by
    fin_cases c
    · change Char2Chowla.Part17b.etaLocal P ((0 : ZMod 2) • a) = (0 : ZMod 2) • Char2Chowla.Part17b.etaLocal P a
      rw [zero_smul, zero_smul]
      unfold Char2Chowla.Part17b.etaLocal
      rw [split0_zero, split1_zero, map_zero, mul_zero, add_zero]
    · change Char2Chowla.Part17b.etaLocal P ((1 : ZMod 2) • a) = (1 : ZMod 2) • Char2Chowla.Part17b.etaLocal P a
      rw [one_smul, one_smul]

/-- Good-prime injectivity: if `P ∤ B_V`, then `ν ↦ η_ν` is injective on `V`. -/
theorem etaLinearMap_injOn (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) :
    Set.InjOn (etaLinearMap P) (V : Set (ZMod 2)[X]) := by
  intro ν₁ hν₁ ν₂ hν₂ hEq
  have hdiff0 : etaLinearMap P (ν₁ + ν₂) = 0 := by
    rw [map_add, hEq, add_self_E]
  have hsq : AdjoinRoot.mk P (ν₁ + ν₂) = 0 := by
    have h := Char2Chowla.Part17b.etaLocal_sq P (ν₁ + ν₂)
    change (etaLinearMap P (ν₁ + ν₂)) ^ 2 = _ at h
    rw [hdiff0, zero_pow (by decide : 2 ≠ 0)] at h
    exact h.symm
  have hdvd : P ∣ (ν₁ + ν₂) := (AdjoinRoot.mk_eq_zero (f := P) (g := ν₁ + ν₂)).mp hsq
  by_contra hne
  have hsum_ne : ν₁ + ν₂ ≠ 0 := fun h => hne ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h)
  exact not_dvd_of_not_dvd_badPoly V hPB (V.add_mem hν₁ hν₂) hsum_ne hdvd

/-- Local `𝔽₂`-subspace `V_P = {η_ν : ν ∈ V} ⊆ AdjoinRoot P`. -/
noncomputable def localSubspace (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) : Submodule (ZMod 2) (AdjoinRoot P) :=
  V.map (etaLinearMap P)

/-- Dimension preservation `dim_{𝔽₂}(V_P) = dim_{𝔽₂}(V)` at every good prime `P ∤ B_V`. -/
theorem finrank_localSubspace (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) :
    Module.finrank (ZMod 2) (localSubspace P V) = Module.finrank (ZMod 2) V := by
  have hinj : Function.Injective ((etaLinearMap P).domRestrict V) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ h
    exact Subtype.ext (etaLinearMap_injOn P V hPB ha hb h)
  have hrange : LinearMap.range ((etaLinearMap P).domRestrict V) = localSubspace P V := by
    ext x
    simp [localSubspace, Submodule.mem_map]
  rw [← hrange]
  exact LinearMap.finrank_range_of_inj hinj

/-- **Unconditional good-prime cardinality inequality `2^d ≤ q_P`**:
for every irreducible `P` with `P ∤ B_V`, `2^{dim V} ≤ |AdjoinRoot P|`. -/
theorem good_prime_card_ge_two_pow_d (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) :
    2 ^ Module.finrank (ZMod 2) V ≤ Fintype.card (AdjoinRoot P) := by
  rw [← finrank_localSubspace P V hPB, ← card_subspaceFinset (localSubspace P V)]
  exact (Finset.card_le_univ (subspaceFinset (localSubspace P V)))

/-- **Unconditional good-prime degree inequality `d ≤ deg P`**:
for every monic irreducible `P` with `P ∤ B_V`, `dim V ≤ deg P`. -/
theorem good_prime_deg_ge_d (P : (ZMod 2)[X]) (hP : P.Monic) (hIrr : Irreducible P)
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) :
    Module.finrank (ZMod 2) V ≤ P.natDegree := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  have h1 := good_prime_card_ge_two_pow_d P V hPB
  rw [Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP] at h1
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1

/-- Local shift map `s_P : AdjoinRoot P → AdjoinRoot P` sending `η_ν ↦ (split1 ν mod P)`. -/
noncomputable def localS (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) (η : AdjoinRoot P) : AdjoinRoot P :=
  if h : ∃ ν ∈ V, etaLinearMap P ν = η then
    AdjoinRoot.mk P (Char2Chowla.Part5.split1 h.choose)
  else 0

/-- Local shift map `r_P : AdjoinRoot P → AdjoinRoot P` sending `η_ν ↦ (split0 ν mod P)`. -/
noncomputable def localR (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) (η : AdjoinRoot P) : AdjoinRoot P :=
  if h : ∃ ν ∈ V, etaLinearMap P ν = η then
    AdjoinRoot.mk P (Char2Chowla.Part5.split0 h.choose)
  else 0

theorem localS_etaLinearMap (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) {ν : (ZMod 2)[X]} (hν : ν ∈ V) :
    localS P V (etaLinearMap P ν) = AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) := by
  unfold localS
  have hex : ∃ μ ∈ V, etaLinearMap P μ = etaLinearMap P ν := ⟨ν, hν, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hEq : hex.choose = ν :=
    etaLinearMap_injOn P V hPB hex.choose_spec.1 hν hex.choose_spec.2
  rw [hEq]

theorem localR_etaLinearMap (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) {ν : (ZMod 2)[X]} (hν : ν ∈ V) :
    localR P V (etaLinearMap P ν) = AdjoinRoot.mk P (Char2Chowla.Part5.split0 ν) := by
  unfold localR
  have hex : ∃ μ ∈ V, etaLinearMap P μ = etaLinearMap P ν := ⟨ν, hν, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hEq : hex.choose = ν :=
    etaLinearMap_injOn P V hPB hex.choose_spec.1 hν hex.choose_spec.2
  rw [hEq]

theorem localS_add (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V))
    {η₁ η₂ : AdjoinRoot P} (h₁ : η₁ ∈ localSubspace P V) (h₂ : η₂ ∈ localSubspace P V) :
    localS P V (η₁ + η₂) = localS P V η₁ + localS P V η₂ := by
  obtain ⟨ν₁, hν₁, rfl⟩ := h₁
  obtain ⟨ν₂, hν₂, rfl⟩ := h₂
  rw [← map_add, localS_etaLinearMap P V hPB (V.add_mem hν₁ hν₂),
    localS_etaLinearMap P V hPB hν₁, localS_etaLinearMap P V hPB hν₂,
    split1_add, map_add]

theorem localR_add_sigma_sq_localS (P : (ZMod 2)[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hPB : ¬ (P ∣ hypercubeBadPoly V))
    {η : AdjoinRoot P} (hη : η ∈ localSubspace P V) :
    localR P V η + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * localS P V η = η := by
  obtain ⟨ν, hν, rfl⟩ := hη
  rw [localR_etaLinearMap P V hPB hν, localS_etaLinearMap P V hPB hν]
  rfl

end PolynomialHypercube

/-! ## §4. Splitting `V = V' ⊔ (V' + δ₁)`, Lemma `lem:hypercube-char`, and Box Factorizations -/

section HypercubeCharAndFactorization

open scoped Classical

/-- Every nonzero finite-dimensional `𝔽₂`-subspace `V` splits as `V = V' ⊔ (V' + δ₁)`
for some `δ₁ ∈ V \ {0}` and complementary subspace `V' ≤ V` (`dim V' + 1 = dim V`). -/
theorem exists_hypercube_split (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ (δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X]),
      δ₁ ∈ V ∧ δ₁ ≠ 0 ∧ V' ≤ V ∧ δ₁ ∉ V' ∧
      (∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V') := by
  have hcard : 2 ≤ (hypercubeFinset V).card := by
    rw [card_hypercubeFinset]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  have hne : ((hypercubeFinset V).erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((mem_hypercubeFinset V 0).mpr V.zero_mem)]
    omega
  obtain ⟨δ₁, hδ₁_er⟩ := hne
  have hδ₁0 : δ₁ ≠ 0 := (Finset.mem_erase.mp hδ₁_er).1
  have hδ₁V : δ₁ ∈ V := (mem_hypercubeFinset V δ₁).mp (Finset.mem_erase.mp hδ₁_er).2
  let L : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {⟨δ₁, hδ₁V⟩}
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L
  let V' : Submodule (ZMod 2) (ZMod 2)[X] := W.map V.subtype
  have hV'le : V' ≤ V := fun x hx => by
    obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx; exact hy
  have hδ₁not : δ₁ ∉ V' := fun hmem => by
    obtain ⟨⟨y, hy⟩, hyW, hyEq⟩ := hmem
    have hEq : (⟨y, hy⟩ : V) = ⟨δ₁, hδ₁V⟩ := Subtype.ext hyEq
    have hL : (⟨δ₁, hδ₁V⟩ : V) ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have hW : (⟨δ₁, hδ₁V⟩ : V) ∈ W := hEq ▸ hyW
    have hbot : (⟨δ₁, hδ₁V⟩ : V) ∈ (⊥ : Submodule (ZMod 2) V) :=
      hcompl.inf_eq_bot ▸ ⟨hL, hW⟩
    have h0 : (⟨δ₁, hδ₁V⟩ : V) = 0 := by simpa using hbot
    exact hδ₁0 (congrArg Subtype.val h0)
  refine ⟨δ₁, V', hδ₁V, hδ₁0, hV'le, hδ₁not, fun ν => ⟨fun hν => ?_, fun h => ?_⟩⟩
  · have htop : (⟨ν, hν⟩ : V) ∈ L ⊔ W := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, haL, b, hbW, hab⟩ := Submodule.mem_sup.mp htop
    rw [Submodule.mem_span_singleton] at haL
    obtain ⟨c, rfl⟩ := haL
    rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c) with rfl | rfl
    · left
      rw [zero_smul, zero_add] at hab
      exact ⟨b, hbW, congrArg Subtype.val hab⟩
    · right
      rw [one_smul] at hab
      have h1 : δ₁ + b.1 = ν := congrArg Subtype.val hab
      have h2 : ν + δ₁ = b.1 := by
        rw [← h1, add_comm δ₁ b.1, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact ⟨b, hbW, h2.symm⟩
  · rcases h with h | h
    · exact hV'le h
    · have h1 := V.add_mem (hV'le h) hδ₁V
      have h2 : ν + δ₁ + δ₁ = ν := by
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      rwa [h2] at h1

theorem hypercubeFinset_eq_disjUnion_split {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (_hV'le : V' ≤ V) (_hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V') :
    hypercubeFinset V = hypercubeFinset V' ∪ (hypercubeFinset V').image (· + δ₁) ∧
      Disjoint (hypercubeFinset V') ((hypercubeFinset V').image (· + δ₁)) := by
  constructor
  · ext ν
    rw [mem_hypercubeFinset, hsplit, Finset.mem_union, mem_hypercubeFinset, Finset.mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · refine Or.inr ⟨ν + δ₁, (mem_hypercubeFinset V' _).mpr h, ?_⟩
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    · rintro (h | ⟨μ, hμ, rfl⟩)
      · exact Or.inl h
      · right
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        exact (mem_hypercubeFinset V' μ).mp hμ
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hx2
    have h1 := (mem_hypercubeFinset V' _).mp hx1
    have h2 := (mem_hypercubeFinset V' μ).mp hμ
    have h3 := V'.add_mem h1 h2
    have h4 : μ + δ₁ + μ = δ₁ := by
      rw [add_comm μ δ₁, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [h4] at h3
    exact hδ₁not h3

/-- Product of `f` over `V` factors as the product over `V'` of `f(ν) * f(ν + δ₁)`. -/
theorem prod_hypercube_split {α : Type*} [CommMonoid α]
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V') (f : (ZMod 2)[X] → α) :
    ∏ ν ∈ hypercubeFinset V, f ν =
      ∏ ν ∈ hypercubeFinset V', (f ν * f (ν + δ₁)) := by
  obtain ⟨hun, hdisj⟩ := hypercubeFinset_eq_disjUnion_split hV'le hδ₁V hδ₁not hsplit
  rw [hun, Finset.prod_union hdisj,
    Finset.prod_image (fun a _ b _ h => add_right_cancel h), Finset.prod_mul_distrib]

/-- Local hypercube character on `(ZMod 2)[X]` built from a complement split `(V', δ₁)`. -/
noncomputable def chiPHyper (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (P A B : (ZMod 2)[X]) : ℤ :=
  ∏ ν ∈ hypercubeFinset V',
    Char2Chowla.Part17c.chiP F₁ δ₁ P
      (A + Char2Chowla.Part5.split0 ν) (B + Char2Chowla.Part5.split1 ν)

/-- Squarefull-part hypercube character built from a complement split `(V', δ₁)`. -/
noncomputable def chiHcanHyper (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (A B : (ZMod 2)[X]) : ℤ :=
  ∏ ν ∈ hypercubeFinset V',
    Char2Chowla.Part17f.chiHcan F₁ δ₁
      (A + Char2Chowla.Part5.split0 ν) (B + Char2Chowla.Part5.split1 ν)

theorem abs_chiPHyper_le_one (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (P A B : (ZMod 2)[X]) :
    |chiPHyper F₁ δ₁ V' P A B| ≤ 1 := by
  unfold chiPHyper
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun ν _ => Char2Chowla.Part17c.abs_chiP_le_one F₁ δ₁ P _ _)).trans_eq Finset.prod_const_one

theorem abs_chiHcanHyper_le_one (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (A B : (ZMod 2)[X]) :
    |chiHcanHyper F₁ δ₁ V' A B| ≤ 1 := by
  unfold chiHcanHyper
  rw [Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun ν _ => ?_)).trans_eq Finset.prod_const_one
  unfold Char2Chowla.Part17f.chiHcan; dsimp only
  split_ifs <;> simp [Char2Chowla.Part2.abs_signZ2]

theorem chiPHyper_modByMonic (F₁ δ₁ : (ZMod 2)[X]) (V' : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V'] (P A B : (ZMod 2)[X]) :
    chiPHyper F₁ δ₁ V' P A B = chiPHyper F₁ δ₁ V' P (A %ₘ P) (B %ₘ P) := by
  unfold chiPHyper
  refine Finset.prod_congr rfl (fun ν _ => ?_)
  unfold Char2Chowla.Part17c.chiP
  split_ifs with hIrr
  · simp only [Char2Chowla.Part17c.chiPaux, Char2Chowla.Part17c.localPhiSimple,
      map_add, Char2Chowla.Part17c.mk_modByMonic]
  · rfl

private lemma finset_prod_signZ2 {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    ∏ i ∈ s, Char2Chowla.Part2.signZ2 (f i) = Char2Chowla.Part2.signZ2 (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Char2Chowla.Part2.signZ2]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Char2Chowla.Part2.signZ2_add]

/-- **Lemma `lem:hypercube-char`**: at any good simple prime `P ∥ F₁` (`P ∤ B_V`), the
polynomial-ring product `chiPHyper F₁ δ₁ V' P A B` coincides identically with the abstract
local hypercube character `chiHyper (trE P) (sigmaRoot P) (dLocal P F₁) (localSubspace P V)
(localS P V) (mk P A) (mk P B)`. -/
theorem prod_chiP_eq_chiHyper {F₁ P : (ZMod 2)[X]}
    (hP : P.Monic) (hIrr : Irreducible P)
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hPB : ¬ (P ∣ hypercubeBadPoly V)) (A B : (ZMod 2)[X]) :
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
    chiPHyper F₁ δ₁ V' P A B =
      chiHyper (Char2Chowla.Part17b.trE P hP) (Char2Chowla.Part17b.sigmaRoot P)
        (Char2Chowla.Part17b.dLocal P F₁) (localSubspace P V) (localS P V)
        (AdjoinRoot.mk P A) (AdjoinRoot.mk P B) := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
  set σ := Char2Chowla.Part17b.sigmaRoot P
  set D := Char2Chowla.Part17b.dLocal P F₁
  set tr := Char2Chowla.Part17b.trE P hP
  set x := AdjoinRoot.mk P A + σ ^ 2 * AdjoinRoot.mk P B
  have hfactor : ∀ ν ∈ hypercubeFinset V',
      Char2Chowla.Part17c.chiP F₁ δ₁ P
        (A + Char2Chowla.Part5.split0 ν) (B + Char2Chowla.Part5.split1 ν) =
      if x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁) then 0
      else Char2Chowla.Part2.signZ2
        (tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P ν) + σ * D) ^ 3 /
              (D ^ 2 * (x + etaLinearMap P ν))) +
         tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P (ν + δ₁)) + σ * D) ^ 3 /
              (D ^ 2 * (x + etaLinearMap P (ν + δ₁))))) := by
    intro ν hν
    have hνV : ν ∈ V := hV'le ((mem_hypercubeFinset V' ν).mp hν)
    have hνδV : ν + δ₁ ∈ V := V.add_mem hνV hδ₁V
    unfold Char2Chowla.Part17c.chiP
    rw [dite_eq_left_of_eq_true (eq_true hIrr), Char2Chowla.Part17c.chiPaux_eq_chiPfield]
    unfold Char2Chowla.Part17c.chiPfield
    dsimp only
    have hxν : AdjoinRoot.mk P (A + Char2Chowla.Part5.split0 ν) +
        σ ^ 2 * AdjoinRoot.mk P (B + Char2Chowla.Part5.split1 ν) = x + etaLinearMap P ν := by
      simp only [map_add, etaLinearMap, Char2Chowla.Part17b.etaLocal, x, LinearMap.coe_mk,
        AddHom.coe_mk]; ring
    have hηδ : Char2Chowla.Part17b.etaLocal P δ₁ = etaLinearMap P δ₁ := rfl
    have hcond : (x + etaLinearMap P ν = 0 ∨ x + etaLinearMap P ν + etaLinearMap P δ₁ = 0) ↔
        (x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁)) := by
      rw [add_eq_zero_iff_E, show x + etaLinearMap P ν + etaLinearMap P δ₁ =
        x + etaLinearMap P (ν + δ₁) by rw [map_add]; ring, add_eq_zero_iff_E]
    rw [hxν, hηδ]
    by_cases hc : x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁)
    · simp only [hcond.mpr hc, hc, ↓reduceIte]
    · simp only [show ¬ (x + etaLinearMap P ν = 0 ∨ x + etaLinearMap P ν + etaLinearMap P δ₁ = 0) from
        fun h => hc (hcond.mp h), hc, ↓reduceIte]
      rw [localS_etaLinearMap P V hPB hνV, localS_etaLinearMap P V hPB hνδV,
        split1_add, map_add (AdjoinRoot.mk P), map_add (AdjoinRoot.mk P)]
      have hn2 : AdjoinRoot.mk P B + AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) +
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 δ₁) + σ * D =
          AdjoinRoot.mk P B + (AdjoinRoot.mk P (Char2Chowla.Part5.split1 ν) +
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 δ₁)) + σ * D := by ring
      have hd2 : x + etaLinearMap P ν + etaLinearMap P δ₁ = x + etaLinearMap P (ν + δ₁) := by
        rw [map_add]; ring
      rw [hn2, hd2]
  unfold chiPHyper chiHyper
  dsimp only
  change (∏ ν ∈ hypercubeFinset V', _) = if x ∈ localSubspace P V then 0 else _
  rw [Finset.prod_congr rfl hfactor]
  by_cases hxV : x ∈ localSubspace P V
  · simp only [hxV, ↓reduceIte]
    obtain ⟨ν₀, hν₀V, hν₀eq⟩ := hxV
    rcases (hsplit ν₀).mp hν₀V with h1 | h2
    · refine Finset.prod_eq_zero ((mem_hypercubeFinset V' ν₀).mpr h1) ?_
      simp only [hν₀eq.symm, true_or, ↓reduceIte]
    · refine Finset.prod_eq_zero ((mem_hypercubeFinset V' (ν₀ + δ₁)).mpr h2) ?_
      have hadd : ν₀ + δ₁ + δ₁ = ν₀ := by
        rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      rw [hadd]
      simp only [hν₀eq.symm, or_true, ↓reduceIte]
  · simp only [hxV, ↓reduceIte]
    have hnone : ∀ ν ∈ hypercubeFinset V',
        ¬ (x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁)) := by
      intro ν hν h
      have hνV : ν ∈ V := hV'le ((mem_hypercubeFinset V' ν).mp hν)
      rcases h with h1 | h2
      · exact hxV ⟨ν, hνV, h1.symm⟩
      · exact hxV ⟨ν + δ₁, V.add_mem hνV hδ₁V, h2.symm⟩
    have hprod_ne : ∏ ν ∈ hypercubeFinset V',
        (if x = etaLinearMap P ν ∨ x = etaLinearMap P (ν + δ₁) then (0 : ℤ)
         else Char2Chowla.Part2.signZ2
           (tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P ν) + σ * D) ^ 3 /
                 (D ^ 2 * (x + etaLinearMap P ν))) +
            tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P (ν + δ₁)) + σ * D) ^ 3 /
                 (D ^ 2 * (x + etaLinearMap P (ν + δ₁)))))) =
        ∏ ν ∈ hypercubeFinset V',
          Char2Chowla.Part2.signZ2
            (tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P ν) + σ * D) ^ 3 /
                  (D ^ 2 * (x + etaLinearMap P ν))) +
             tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P (ν + δ₁)) + σ * D) ^ 3 /
                  (D ^ 2 * (x + etaLinearMap P (ν + δ₁))))) :=
      Finset.prod_congr rfl (fun ν hν => ite_eq_right_of_eq_false _ _ (eq_false (hnone ν hν)))
    rw [hprod_ne, finset_prod_signZ2]
    congr 1
    rw [map_sum]
    have hsum_V : ∑ η ∈ subspaceFinset (localSubspace P V),
        tr ((AdjoinRoot.mk P B + localS P V η + σ * D) ^ 3 / (D ^ 2 * (x + η))) =
        ∑ ν ∈ hypercubeFinset V,
          tr ((AdjoinRoot.mk P B + localS P V (etaLinearMap P ν) + σ * D) ^ 3 /
            (D ^ 2 * (x + etaLinearMap P ν))) := by
      refine (Finset.sum_bij (fun ν _ => etaLinearMap P ν) ?_ ?_ ?_ ?_).symm
      · intro ν hν
        rw [mem_subspaceFinset]; exact ⟨ν, (mem_hypercubeFinset V ν).mp hν, rfl⟩
      · intro a ha b hb h
        exact etaLinearMap_injOn P V hPB ((mem_hypercubeFinset V a).mp ha)
          ((mem_hypercubeFinset V b).mp hb) h
      · intro η hη
        obtain ⟨ν, hν, rfl⟩ := (mem_subspaceFinset (localSubspace P V) η).mp hη
        exact ⟨ν, (mem_hypercubeFinset V ν).mpr hν, rfl⟩
      · intro ν _; rfl
    rw [hsum_V]
    obtain ⟨hun, hdisj⟩ := hypercubeFinset_eq_disjUnion_split hV'le hδ₁V hδ₁not hsplit
    rw [hun, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => add_right_cancel h), ← Finset.sum_add_distrib]

/-- **Even-degree hypercube box factorization**: directly from `Part18c.box_factorization_canonical`
applied to every `F₀ + ν` (`ν ∈ V'`). -/
theorem even_hypercube_box_factorization {m : ℕ} {F₁ : (ZMod 2)[X]}
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmH : m + hypercubeMaxDeg V ≤ 2 * F₁.natDegree)
    (F₀ : Char2Chowla.Part16.MonicDeg m) :
    (∏ ν ∈ hypercubeFinset V,
        Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2) : ℤ) =
      chiHcanHyper F₁ δ₁ V' (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          chiPHyper F₁ δ₁ V' P (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) := by
  rw [prod_hypercube_split hV'le hδ₁V hδ₁not hsplit]
  have hmh : m + δ₁.natDegree ≤ 2 * F₁.natDegree :=
    le_trans (Nat.add_le_add_left (natDegree_le_hypercubeMaxDeg V hδ₁V) m) hmH
  have hfac : ∀ ν ∈ hypercubeFinset V',
      Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁ ^ 2) *
        Char2Chowla.Part5.muZMod2 ((F₀.1 + (ν + δ₁)) ^ 2 + Polynomial.X * F₁ ^ 2) =
      Char2Chowla.Part17f.chiHcan F₁ δ₁
          (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part5.split0 ν)
          (Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part5.split1 ν) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ δ₁ P
            (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part5.split0 ν)
            (Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part5.split1 ν) := by
    intro ν hν
    have hνV : ν ∈ V := hV'le ((mem_hypercubeFinset V' ν).mp hν)
    have hνlt : ν.natDegree < m := lt_of_le_of_lt (natDegree_le_hypercubeMaxDeg V hνV) (by omega)
    have hdeg_lt : ν.degree < F₀.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₀.2.1.ne_zero, F₀.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hνlt)
    let F₀ν : Char2Chowla.Part16.MonicDeg m :=
      ⟨F₀.1 + ν, F₀.2.1.add_of_left hdeg_lt,
        by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₀.2.2]; exact hνlt), F₀.2.2]⟩
    have hsq : (F₀.1 + (ν + δ₁)) ^ 2 + Polynomial.X * F₁ ^ 2 =
        F₀ν.1 ^ 2 + Polynomial.X * F₁ ^ 2 + δ₁ ^ 2 := by
      dsimp only [F₀ν]; rw [show F₀.1 + (ν + δ₁) = (F₀.1 + ν) + δ₁ by ring, CharTwo.add_sq]; ring
    rw [hsq]
    have hb := Char2Chowla.Part18c.box_factorization_canonical (h₀ := δ₁) hF₁ hd1 hdm hmh F₀ν
    dsimp only [F₀ν] at hb
    rw [split0_add, split1_add] at hb
    exact hb
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_comm]
  rfl

/-- **Odd-degree hypercube box factorization**: directly from `Part20a1.odd_box_factorization_canonical`
applied to every `F₀ + ν` (`ν ∈ V'`). -/
theorem odd_hypercube_box_factorization {m : ℕ}
    {V V' : Submodule (ZMod 2) (ZMod 2)[X]}
    [FiniteDimensional (ZMod 2) V] [FiniteDimensional (ZMod 2) V']
    {δ₁ : (ZMod 2)[X]} (hV'le : V' ≤ V) (hδ₁V : δ₁ ∈ V) (hδ₁not : δ₁ ∉ V')
    (hsplit : ∀ ν, ν ∈ V ↔ ν ∈ V' ∨ ν + δ₁ ∈ V')
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m)
    (hHm : hypercubeMaxDeg V ≤ m)
    (F₀ : Polynomial.degreeLT (ZMod 2) (m + 1)) :
    (∏ ν ∈ hypercubeFinset V,
        Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁.1 ^ 2) : ℤ) =
      chiHcanHyper F₁.1 δ₁ V' (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1),
          chiPHyper F₁.1 δ₁ V' P (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) := by
  rw [prod_hypercube_split hV'le hδ₁V hδ₁not hsplit]
  have hδm : δ₁.natDegree ≤ m := le_trans (natDegree_le_hypercubeMaxDeg V hδ₁V) hHm
  have hfac : ∀ ν ∈ hypercubeFinset V',
      Char2Chowla.Part5.muZMod2 ((F₀.1 + ν) ^ 2 + Polynomial.X * F₁.1 ^ 2) *
        Char2Chowla.Part5.muZMod2 ((F₀.1 + (ν + δ₁)) ^ 2 + Polynomial.X * F₁.1 ^ 2) =
      Char2Chowla.Part17f.chiHcan F₁.1 δ₁
          (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part5.split0 ν)
          (Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part5.split1 ν) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1),
          Char2Chowla.Part17c.chiP F₁.1 δ₁ P
            (Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part5.split0 ν)
            (Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part5.split1 ν) := by
    intro ν hν
    have hνV : ν ∈ V := hV'le ((mem_hypercubeFinset V' ν).mp hν)
    have hνlt : ν.natDegree < m + 1 := Nat.lt_succ_of_le
      (le_trans (natDegree_le_hypercubeMaxDeg V hνV) hHm)
    have hνmem : ν ∈ Polynomial.degreeLT (ZMod 2) (m + 1) := by
      rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hνlt)
    let F₀ν : Polynomial.degreeLT (ZMod 2) (m + 1) := ⟨F₀.1 + ν, add_mem F₀.2 hνmem⟩
    have hsq : (F₀.1 + (ν + δ₁)) ^ 2 + Polynomial.X * F₁.1 ^ 2 =
        F₀ν.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + δ₁ ^ 2 := by
      dsimp only [F₀ν]; rw [show F₀.1 + (ν + δ₁) = (F₀.1 + ν) + δ₁ by ring, CharTwo.add_sq]; ring
    rw [hsq]
    have hb := Char2Chowla.Part20a1.odd_box_factorization_canonical (h₀ := δ₁) hm F₁ hδm F₀ν
    dsimp only [F₀ν] at hb
    rw [split0_add, split1_add] at hb
    exact hb
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_comm]
  rfl

end HypercubeCharAndFactorization

end Char2Chowla.Part22a1
