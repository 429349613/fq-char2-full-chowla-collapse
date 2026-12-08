/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part1QuadraticCollapse
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27a1: General Characteristic-2 Finite Fields `K` (`q = 2^r`) — Frobenius Splitting, Trace, Möbius/Liouville & Polynomial Stratification

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`, so
`|K| = 2^r` for some `r ≥ 1`), this module establishes:
1. Field cardinality `qK K = 2 ^ rankK K`, bijectivity of Frobenius `x ↦ x²` with inverse
   ring homomorphism `sqrtK : K →+* K`, and additive field trace `trK : K →+ ZMod 2` via
   `Algebra.trace (ZMod 2) K`, proving `trK (x ^ 2) = trK x` and `∃ x, trK x ≠ 0`.
2. Unique Frobenius splitting `F = (split0K F)² + X * (split1K F)²` on `K[X]`, reusing
   `Part1.frobenius_split_squarefree_iff_isCoprime`.
3. Polynomial Möbius `muK` and Liouville `lambdaK` on `K[X]`, multiplicativity, and
   invariance under nonzero scalar scaling `C c * F`.
4. `MonicDegK K n`, `degreeLT` cardinalities `qK K ^ n`, even/odd Frobenius-split
   bijections, irreducible support `irredSuppK`, squarefree/squarefull decomposition,
   and irreducible count bounds `q^d / (2d) ≤ I_q(d) ≤ q^d / d`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part27a1

open Polynomial Finset
open scoped Classical

/-! ## §1. Characteristic-2 Finite Field `K`, Frobenius Inverse `sqrtK`, and Trace `trK` -/

section FieldChar2

variable {K : Type*} [Field K] [CharP K 2]

theorem two_eq_zero_K : (2 : K) = 0 := by
  exact_mod_cast CharP.cast_eq_zero K 2

theorem add_self_K (a : K) : a + a = 0 := by
  rw [← two_mul, two_eq_zero_K, zero_mul]

theorem sub_eq_add_K (a b : K) : a - b = a + b := by
  rw [sub_eq_add_neg]; congr 1
  symm; exact eq_neg_of_add_eq_zero_left (add_self_K b)

theorem add_eq_zero_iff_eq_K {a b : K} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [add_self_K, add_zero]
      _ = (a + b) + b := by ring
      _ = b := by rw [h, zero_add]
  · rintro rfl; exact add_self_K a

theorem two_eq_zero_polyK : (2 : K[X]) = 0 := Char2Chowla.Part1.char2_two_eq_zero_poly

theorem add_self_polyK (p : K[X]) : p + p = 0 := Char2Chowla.Part1.char2_add_self_poly p

theorem sub_eq_add_polyK (p q : K[X]) : p - q = p + q := by
  rw [sub_eq_add_neg]; congr 1
  symm; exact eq_neg_of_add_eq_zero_left (add_self_polyK q)

theorem add_eq_zero_iff_eq_polyK {p q : K[X]} : p + q = 0 ↔ p = q := by
  constructor
  · intro h
    calc p = p + (q + q) := by rw [add_self_polyK, add_zero]
      _ = (p + q) + q := by ring
      _ = q := by rw [h, zero_add]
  · rintro rfl; exact add_self_polyK p

theorem coeff_sq_even_K (p : K[X]) (j : ℕ) : (p ^ 2).coeff (2 * j) = (p.coeff j) ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [CharTwo.add_sq, Polynomial.coeff_add, ha, hb, Polynomial.coeff_add, CharTwo.add_sq]
  | monomial n c =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = j
    · subst h; simp [mul_comm]
    · have h2 : n * 2 ≠ 2 * j := by omega
      simp [h, h2]

theorem coeff_sq_odd_K (p : K[X]) (j : ℕ) : (p ^ 2).coeff (2 * j + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [CharTwo.add_sq, Polynomial.coeff_add, ha, hb, add_zero]
  | monomial n c =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne (by omega)

end FieldChar2

section FiniteFieldBasics

/-- Cardinality `q = |K|` of a finite field `K`. -/
def qK (K : Type*) [Fintype K] : ℕ := Fintype.card K

/-- Degree `r = [K : 𝔽₂]` so that `qK K = 2 ^ rankK K`. -/
noncomputable def rankK (K : Type*) [Field K] [Fintype K] [CharP K 2] : ℕ :=
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  Module.finrank (ZMod 2) K

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem qK_eq_two_pow_rankK : qK K = 2 ^ rankK K := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  simpa [qK, rankK, ZMod.card] using h

theorem one_le_rankK : 1 ≤ rankK K := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  exact Module.finrank_pos (R := ZMod 2) (M := K)

theorem two_le_qK : 2 ≤ qK K := by
  rw [qK_eq_two_pow_rankK]
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ rankK K := Nat.pow_le_pow_right (by norm_num) one_le_rankK

theorem qK_pos : 0 < qK K := by have := two_le_qK (K := K); omega

theorem qK_cast_ge_two : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)

theorem qK_cast_pos : (0 : ℝ) < (qK K : ℝ) := by have := qK_cast_ge_two (K := K); linarith

omit [CharP K 2] in
theorem pow_qK_eq_self (x : K) : x ^ qK K = x :=
  FiniteField.pow_card x

/-- Frobenius automorphism `x ↦ x²` on a finite characteristic-2 field `K`. -/
noncomputable def frobEquivK : K ≃+* K :=
  RingEquiv.ofBijective (frobenius K 2)
    ((Finite.injective_iff_bijective).mp (frobenius_inj K 2))

/-- Inverse Frobenius ring homomorphism `sqrtK : K →+* K` (`(sqrtK a)² = a`). -/
noncomputable def sqrtK : K →+* K :=
  (frobEquivK (K := K)).symm.toRingHom

@[simp] theorem sq_sqrtK (a : K) : (sqrtK a) ^ 2 = a := by
  have h : frobEquivK (sqrtK a) = a := (frobEquivK (K := K)).apply_symm_apply a
  change frobenius K 2 (sqrtK a) = a at h
  rwa [frobenius_def] at h

@[simp] theorem sqrtK_sq (a : K) : sqrtK (a ^ 2) = a := by
  have h : sqrtK (frobEquivK a) = a := (frobEquivK (K := K)).symm_apply_apply a
  change sqrtK (frobenius K 2 a) = a at h
  rwa [frobenius_def] at h

theorem sqrtK_injective : Function.Injective (sqrtK (K := K)) :=
  (frobEquivK (K := K)).symm.injective

theorem sqrtK_eq_zero_iff (a : K) : sqrtK a = 0 ↔ a = 0 := by
  constructor
  · intro h; rw [← sq_sqrtK a, h]; ring
  · rintro rfl; exact map_zero sqrtK

/-- Additive field trace `Tr_{K / 𝔽₂} : K →+ ZMod 2` via `Algebra.trace (ZMod 2) K`. -/
noncomputable def trK : K →+ ZMod 2 :=
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  (Algebra.trace (ZMod 2) K).toAddMonoidHom

theorem algebraMap_trK_eq_sum_pow (x : K) :
    let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
    algebraMap (ZMod 2) K (trK x) = ∑ i ∈ Finset.range (rankK K), x ^ (2 ^ i) := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K x
  have hcard : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simpa [trK, rankK, hcard] using h

theorem trK_sq (x : K) : trK (x ^ 2) = trK x := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  apply FaithfulSMul.algebraMap_injective (ZMod 2) K
  rw [algebraMap_trK_eq_sum_pow, algebraMap_trK_eq_sum_pow]
  have hpow : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := fun i => by
    rw [← pow_mul, pow_succ']
  simp_rw [hpow]
  have hshift : (∑ i ∈ Finset.range (rankK K), x ^ (2 ^ (i + 1))) + x ^ (2 ^ 0) =
      (∑ i ∈ Finset.range (rankK K), x ^ (2 ^ i)) + x ^ (2 ^ rankK K) := by
    have h1 := Finset.sum_range_succ (fun i => x ^ (2 ^ i)) (rankK K)
    have h2 := Finset.sum_range_succ' (fun i => x ^ (2 ^ i)) (rankK K)
    rw [h1] at h2
    exact h2.symm
  have hq : x ^ (2 ^ rankK K) = x := by rw [← qK_eq_two_pow_rankK]; exact pow_qK_eq_self x
  have h0 : x ^ (2 ^ 0) = x := by simp
  rw [h0, hq] at hshift
  exact add_right_cancel hshift

theorem trK_ne_zero : ∃ x : K, trK x ≠ 0 := by
  have hrc : ringChar K = 2 := CharP.ringChar_of_prime_eq_zero Nat.prime_two two_eq_zero_K
  suffices ∀ (p : ℕ) [CharP K p], ringChar K = p →
      ∃ x : K, @Algebra.trace (ZMod p) K _ _ (ZMod.algebra K p) x ≠ 0 by
    exact this 2 hrc
  intro p _ hp
  subst hp
  let _ : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
  have hnd := FiniteField.trace_to_zmod_nondegenerate K (a := (1 : K)) one_ne_zero
  obtain ⟨b, hb⟩ := hnd
  rw [one_mul] at hb
  exact ⟨b, hb⟩

theorem trK_one : trK (1 : K) = (rankK K : ZMod 2) := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  apply FaithfulSMul.algebraMap_injective (ZMod 2) K
  rw [algebraMap_trK_eq_sum_pow]
  simp [map_natCast]

end FiniteFieldBasics

/-! ## §2. Unique Frobenius Splitting on `K[X]` -/

section FrobeniusSplittingK

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Even Frobenius component `F₀` of `F ∈ K[X]`, with `(split0K F).coeff j = sqrtK (F.coeff (2j))`. -/
noncomputable def split0K (F : K[X]) : K[X] :=
  ∑ j ∈ Finset.range (F.natDegree / 2 + 1),
    Polynomial.C (sqrtK (F.coeff (2 * j))) * Polynomial.X ^ j

/-- Odd Frobenius component `F₁` of `F ∈ K[X]`, with `(split1K F).coeff j = sqrtK (F.coeff (2j+1))`. -/
noncomputable def split1K (F : K[X]) : K[X] :=
  ∑ j ∈ Finset.range ((F.natDegree + 1) / 2),
    Polynomial.C (sqrtK (F.coeff (2 * j + 1))) * Polynomial.X ^ j

theorem coeff_split0K (F : K[X]) (j : ℕ) :
    (split0K F).coeff j = sqrtK (F.coeff (2 * j)) := by
  unfold split0K
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < F.natDegree / 2 + 1
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [ite_eq_right (Ne.symm hkj), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero (fun k hk => by
      have := Finset.mem_range.mp hk; rw [ite_eq_right (by omega), mul_zero])]
    have hgt : F.natDegree < 2 * j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]

theorem coeff_split1K (F : K[X]) (j : ℕ) :
    (split1K F).coeff j = sqrtK (F.coeff (2 * j + 1)) := by
  unfold split1K
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hj : j < (F.natDegree + 1) / 2
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [ite_eq_right (Ne.symm hkj), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr hj) h
  · rw [Finset.sum_eq_zero (fun k hk => by
      have := Finset.mem_range.mp hk; rw [ite_eq_right (by omega), mul_zero])]
    have hgt : F.natDegree < 2 * j + 1 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, map_zero]

/-- Every polynomial `F ∈ K[X]` splits as `F = (split0K F)² + X · (split1K F)²`. -/
theorem frobenius_split_exists_K (F : K[X]) :
    F = (split0K F) ^ 2 + Polynomial.X * (split1K F) ^ 2 := by
  ext k
  rw [Polynomial.coeff_add]
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · cases j with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, add_zero]
      change F.coeff (2 * 0) = (split0K F ^ 2).coeff (2 * 0)
      rw [coeff_sq_even_K, coeff_split0K, sq_sqrtK]
    | succ m =>
      have h1 : (m + 1) + (m + 1) = 2 * (m + 1) := by ring
      have h2 : (m + 1) + (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, Polynomial.coeff_X_mul, ← h2, h1, coeff_sq_even_K, coeff_split0K, sq_sqrtK,
        coeff_sq_odd_K, add_zero]
  · rw [Polynomial.coeff_X_mul, coeff_sq_odd_K, zero_add,
      coeff_sq_even_K, coeff_split1K, sq_sqrtK]

omit [Fintype K] in
/-- Uniqueness of Frobenius splitting `F₀² + X · F₁²` over `K[X]`. -/
theorem frobenius_split_unique_K {F₀ F₁ G₀ G₁ : K[X]}
    (h : F₀ ^ 2 + Polynomial.X * F₁ ^ 2 = G₀ ^ 2 + Polynomial.X * G₁ ^ 2) :
    F₀ = G₀ ∧ F₁ = G₁ := by
  constructor
  · ext j
    have hc := congrArg (fun p : K[X] => p.coeff (2 * j)) h
    simp only [Polynomial.coeff_add, coeff_sq_even_K] at hc
    cases j with
    | zero =>
      simp only [mul_zero, Polynomial.coeff_X_mul_zero, add_zero] at hc
      exact (frobenius_inj K 2) (by simpa [frobenius_def] using hc)
    | succ m =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, coeff_sq_odd_K, coeff_sq_odd_K,
        add_zero, add_zero] at hc
      exact (frobenius_inj K 2) (by simpa [frobenius_def] using hc)
  · ext j
    have hc := congrArg (fun p : K[X] => p.coeff (2 * j + 1)) h
    simp only [Polynomial.coeff_add, coeff_sq_odd_K, zero_add, Polynomial.coeff_X_mul,
      coeff_sq_even_K] at hc
    exact (frobenius_inj K 2) (by simpa [frobenius_def] using hc)

theorem frobenius_split_exists_unique_K (F : K[X]) :
    ∃! p : K[X] × K[X], F = p.1 ^ 2 + Polynomial.X * p.2 ^ 2 := by
  refine ⟨(split0K F, split1K F), frobenius_split_exists_K F, ?_⟩
  rintro ⟨G₀, G₁⟩ hG
  have h := (frobenius_split_exists_K F).symm.trans hG
  obtain ⟨h0, h1⟩ := frobenius_split_unique_K h
  exact Prod.ext h0.symm h1.symm

/-- Reusing `Part1.frobenius_split_squarefree_iff_isCoprime`: squarefreeness iff coprime splits. -/
theorem frobenius_split_squarefree_iff_isCoprime_K (F₀ F₁ : K[X]) :
    Squarefree (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) ↔ IsCoprime F₀ F₁ :=
  Char2Chowla.Part1.frobenius_split_squarefree_iff_isCoprime F₀ F₁

theorem derivative_eq_split1K_sq (F : K[X]) : F.derivative = (split1K F) ^ 2 := by
  conv_lhs => rw [frobenius_split_exists_K F]
  exact Char2Chowla.Part1.frobenius_split_derivative (split0K F) (split1K F)

theorem split0K_add (F G : K[X]) : split0K (F + G) = split0K F + split0K G := by
  ext j; simp [coeff_split0K]

theorem split1K_add (F G : K[X]) : split1K (F + G) = split1K F + split1K G := by
  ext j; simp [coeff_split1K]

@[simp] theorem split0K_zero : split0K (0 : K[X]) = 0 := by ext j; simp [coeff_split0K]
@[simp] theorem split1K_zero : split1K (0 : K[X]) = 0 := by ext j; simp [coeff_split1K]

theorem split0K_C_mul (c : K) (F : K[X]) :
    split0K (Polynomial.C c * F) = Polynomial.C (sqrtK c) * split0K F := by
  ext j; simp [coeff_split0K]

theorem split1K_C_mul (c : K) (F : K[X]) :
    split1K (Polynomial.C c * F) = Polynomial.C (sqrtK c) * split1K F := by
  ext j; simp [coeff_split1K]

theorem split0K_frob (F₀ F₁ : K[X]) : split0K (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) = F₀ :=
  (frobenius_split_unique_K (frobenius_split_exists_K _).symm).1

theorem split1K_frob (F₀ F₁ : K[X]) : split1K (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) = F₁ :=
  (frobenius_split_unique_K (frobenius_split_exists_K _).symm).2

end FrobeniusSplittingK

/-! ## §3. Polynomial Möbius `muK` and Liouville `lambdaK` on `K[X]` -/

section MobiusLiouvilleK

variable {K : Type*} [Field K]

/-- Polynomial Möbius function `μ_K(F)` on `K[X]`. -/
noncomputable def muK (F : K[X]) : ℤ :=
  if Squarefree F then (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card else 0

/-- Polynomial Liouville function `λ_K(F)` on `K[X]`. -/
noncomputable def lambdaK (F : K[X]) : ℤ :=
  if F = 0 then 0 else (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors F).card

@[simp] theorem muK_zero : muK (0 : K[X]) = 0 := by
  simp [muK]

@[simp] theorem muK_one : muK (1 : K[X]) = 1 := by
  simp [muK]

theorem muK_of_not_squarefree {F : K[X]} (h : ¬ Squarefree F) : muK F = 0 := by
  simp [muK, h]

theorem abs_muK_le_one (F : K[X]) : |muK F| ≤ 1 := by
  unfold muK; split_ifs
  · rw [abs_neg_one_pow]
  · simp

theorem muK_irreducible {P : K[X]} (hP : Irreducible P) : muK P = -1 := by
  have hsf : Squarefree P := hP.squarefree
  have hcard : (UniqueFactorizationMonoid.normalizedFactors P).card = 1 := by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hP, Multiset.card_singleton]
  simp [muK, hsf, hcard]

theorem squarefree_mul_of_isCoprime {F G : K[X]} (hcop : IsCoprime F G)
    (hF : Squarefree F) (hG : Squarefree G) : Squarefree (F * G) := by
  have hFG0 : F * G ≠ 0 := mul_ne_zero hF.ne_zero hG.ne_zero
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hFG0,
    UniqueFactorizationMonoid.normalizedFactors_mul hF.ne_zero hG.ne_zero, Multiset.nodup_add]
  refine ⟨(UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hF.ne_zero).mp hF,
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hG.ne_zero).mp hG, ?_⟩
  rw [Multiset.disjoint_left]
  intro P hPF hPG
  have hIrr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hPF
  have hdF : P ∣ F := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPF
  have hdG : P ∣ G := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPG
  exact hIrr.not_isUnit (hcop.isUnit_of_dvd' hdF hdG)

theorem muK_mul_coprime {F G : K[X]} (hcop : IsCoprime F G) :
    muK (F * G) = muK F * muK G := by
  by_cases hsfF : Squarefree F
  · by_cases hsfG : Squarefree G
    · have hsfFG : Squarefree (F * G) := squarefree_mul_of_isCoprime hcop hsfF hsfG
      simp only [muK, hsfFG, hsfF, hsfG, ↓reduceIte,
        UniqueFactorizationMonoid.normalizedFactors_mul hsfF.ne_zero hsfG.ne_zero,
        Multiset.card_add, pow_add]
    · have hnot : ¬ Squarefree (F * G) := fun h => hsfG (h.squarefree_of_dvd (dvd_mul_left G F))
      simp [muK, hsfG, hnot]
  · have hnot : ¬ Squarefree (F * G) := fun h => hsfF (h.squarefree_of_dvd (dvd_mul_right F G))
    simp [muK, hsfF, hnot]

/-- Nonzero scalar scaling preserves `muK`: `muK (C c * F) = muK F` for `c ≠ 0`. -/
theorem muK_C_mul {c : K} (hc : c ≠ 0) (F : K[X]) :
    muK (Polynomial.C c * F) = muK F := by
  have hu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hcop : IsCoprime (Polynomial.C c) F := ⟨↑hu.unit⁻¹, 0, by simp⟩
  have hmuC : muK (Polynomial.C c) = 1 := by
    have hsf : Squarefree (Polynomial.C c) := hu.squarefree
    have hnf : UniqueFactorizationMonoid.normalizedFactors (Polynomial.C c) = 0 :=
      UniqueFactorizationMonoid.normalizedFactors_of_isUnit hu
    simp [muK, hsf, hnf]
  rw [muK_mul_coprime hcop, hmuC, one_mul]

@[simp] theorem lambdaK_zero : lambdaK (0 : K[X]) = 0 := by simp [lambdaK]
@[simp] theorem lambdaK_one : lambdaK (1 : K[X]) = 1 := by simp [lambdaK]

theorem lambdaK_eq_muK_of_squarefree {F : K[X]} (h : Squarefree F) :
    lambdaK F = muK F := by
  simp [lambdaK, muK, h, h.ne_zero]

theorem lambdaK_mul (F G : K[X]) : lambdaK (F * G) = lambdaK F * lambdaK G := by
  by_cases hF : F = 0
  · simp [hF, lambdaK]
  · by_cases hG : G = 0
    · simp [hG, lambdaK]
    · simp only [lambdaK, mul_ne_zero hF hG, hF, hG, ↓reduceIte,
        UniqueFactorizationMonoid.normalizedFactors_mul hF hG, Multiset.card_add, pow_add]

theorem lambdaK_C_mul {c : K} (hc : c ≠ 0) (F : K[X]) :
    lambdaK (Polynomial.C c * F) = lambdaK F := by
  have hu : IsUnit (Polynomial.C c) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
  have hlC : lambdaK (Polynomial.C c) = 1 := by
    simp [lambdaK, hu.ne_zero, UniqueFactorizationMonoid.normalizedFactors_of_isUnit hu]
  rw [lambdaK_mul, hlC, one_mul]

end MobiusLiouvilleK

/-! ## §4. `MonicDegK`, Cardinalities, Frobenius Split Bijections & Stratification -/

section StratificationGeneral

variable {K : Type*} [Field K]

/-- Monic polynomials of exact degree `n` over `K`. -/
abbrev MonicDegK (K : Type*) [Field K] (n : ℕ) :=
  {F : K[X] // F.Monic ∧ F.natDegree = n}

theorem natDegree_lt_of_mem_degreeLTK {n : ℕ} {p : K[X]} (hp : p ∈ Polynomial.degreeLT K n)
    (h0 : p ≠ 0) : p.natDegree < n := by
  have h := Polynomial.mem_degreeLT.mp hp
  rw [Polynomial.degree_eq_natDegree h0] at h
  exact WithBot.coe_lt_coe.mp h

theorem mem_degreeLTK_of_natDegree_lt {n : ℕ} {p : K[X]} (h : p.natDegree < n) :
    p ∈ Polynomial.degreeLT K n := by
  rw [Polynomial.mem_degreeLT]
  by_cases hp : p = 0
  · rw [hp, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hp]; exact WithBot.coe_lt_coe.mpr h

/-- Explicit bijection `degreeLT K n ≃ (Fin n → K)`. -/
noncomputable def degreeLTEquivFun (K : Type*) [Field K] (n : ℕ) :
    Polynomial.degreeLT K n ≃ (Fin n → K) where
  toFun p i := p.1.coeff i.1
  invFun f := ⟨∑ i : Fin n, Polynomial.C (f i) * Polynomial.X ^ i.1, by
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr (fun i _ => ?_)
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le i.1 (f i)) ?_
    exact WithBot.coe_lt_coe.mpr i.2⟩
  left_inv p := Subtype.ext (by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < n
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have : ¬ k = j.1 := fun h => hjk (Fin.ext h.symm)
        rw [ite_eq_right this, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega), mul_zero])]
      have hmem := Polynomial.mem_degreeLT.mp p.2
      exact ((Polynomial.degree_lt_iff_coeff_zero p.1 n).mp hmem k (by omega)).symm)
  right_inv f := funext fun i => by
    dsimp only
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have : ¬ i.1 = j.1 := fun h => hji (Fin.ext h.symm)
      rw [ite_eq_right this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Bijection `degreeLT K n ≃ MonicDegK K n` via `r ↦ X^n + r`. -/
noncomputable def degreeLTEquivMonicDegK (K : Type*) [Field K] (n : ℕ) :
    Polynomial.degreeLT K n ≃ MonicDegK K n where
  toFun r := ⟨Polynomial.X ^ n + r.1, by
    have hlt : r.1.degree < (Polynomial.X ^ n : K[X]).degree := by
      rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp r.2
    refine ⟨(Polynomial.monic_X_pow n).add_of_left hlt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩
  invFun F := ⟨F.1 - Polynomial.X ^ n, by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn
      have hlc : F.1.coeff k = 1 := by
        have h := F.2.1.coeff_natDegree; rwa [F.2.2] at h
      rw [ite_eq_left rfl, hlc, sub_self]
    · rw [ite_eq_right hkn, sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)]⟩
  left_inv r := Subtype.ext (by ring)
  right_inv F := Subtype.ext (by ring)

/-- `Fintype` instance for `Polynomial.degreeLT K n` when `K` is finite. -/
@[instance_reducible] noncomputable def fintypeDegreeLTK (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Fintype (Polynomial.degreeLT K n) :=
  Fintype.ofEquiv (Fin n → K) (degreeLTEquivFun K n).symm

/-- `Fintype` instance for `MonicDegK K n` when `K` is finite. -/
@[instance_reducible] noncomputable def fintypeMonicDegK (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    Fintype (MonicDegK K n) :=
  letI := fintypeDegreeLTK K n
  Fintype.ofEquiv (Polynomial.degreeLT K n) (degreeLTEquivMonicDegK K n)

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

theorem card_degreeLTK [Fintype K] (n : ℕ) :
    Fintype.card (Polynomial.degreeLT K n) = qK K ^ n := by
  rw [Fintype.card_congr (degreeLTEquivFun K n), Fintype.card_fun, Fintype.card_fin]; rfl

theorem card_monicDegK [Fintype K] (n : ℕ) :
    Fintype.card (MonicDegK K n) = qK K ^ n := by
  rw [← Fintype.card_congr (degreeLTEquivMonicDegK K n), card_degreeLTK]

/-- Irreducible (monic) prime support of `F ∈ K[X]`. -/
noncomputable def irredSuppK (F : K[X]) : Finset K[X] :=
  (UniqueFactorizationMonoid.normalizedFactors F).toFinset

/-- Prime multiplicity of `P` in `F ∈ K[X]`. -/
noncomputable def multK (F P : K[X]) : ℕ :=
  (UniqueFactorizationMonoid.normalizedFactors F).count P

theorem monic_of_mem_irredSuppK {F P : K[X]} (hP : P ∈ irredSuppK F) : P.Monic := by
  have hmem := Multiset.mem_toFinset.mp hP
  have hnorm : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hmem
  have hne : P ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem).ne_zero
  exact (Polynomial.normalize_eq_self_iff_monic hne).mp hnorm

theorem irreducible_of_mem_irredSuppK {F P : K[X]} (hP : P ∈ irredSuppK F) : Irreducible P :=
  UniqueFactorizationMonoid.irreducible_of_normalized_factor P (Multiset.mem_toFinset.mp hP)

theorem prime_of_mem_irredSuppK {F P : K[X]} (hP : P ∈ irredSuppK F) : Prime P :=
  UniqueFactorizationMonoid.prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)

theorem multK_pos_of_mem_irredSuppK {F P : K[X]} (hP : P ∈ irredSuppK F) : 0 < multK F P :=
  Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)

theorem mem_irredSuppK_iff {F P : K[X]} (hF : F ≠ 0) :
    P ∈ irredSuppK F ↔ P.Monic ∧ Irreducible P ∧ P ∣ F := by
  rw [irredSuppK, Multiset.mem_toFinset]
  constructor
  · intro hmem
    have hIrr := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hmem
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor P hmem
    have hdvd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem
    exact ⟨(Polynomial.normalize_eq_self_iff_monic hIrr.ne_zero).mp hnorm, hIrr, hdvd⟩
  · rintro ⟨hMon, hIrr, hdvd⟩
    obtain ⟨Q, hQmem, hQassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hF hIrr hdvd
    have hQm := monic_of_mem_irredSuppK (Multiset.mem_toFinset.mpr hQmem)
    have hEq : P = Q := by
      rw [← hMon.normalize_eq_self, ← hQm.normalize_eq_self]
      exact normalize_eq_normalize_iff.mpr ⟨hQassoc.dvd, hQassoc.symm.dvd⟩
    exact hEq ▸ hQmem

theorem associated_eq_of_monic {P Q : K[X]} (hP : P.Monic) (hQ : Q.Monic) (h : Associated P Q) :
    P = Q := by
  rw [← hP.normalize_eq_self, ← hQ.normalize_eq_self]
  exact normalize_eq_normalize_iff.mpr ⟨h.dvd, h.symm.dvd⟩

theorem multiset_prod_eq_prod_toFinset_pow (s : Multiset K[X]) :
    s.prod = ∏ P ∈ s.toFinset, P ^ s.count P := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      rw [← Finset.mul_prod_erase s.toFinset (fun P => P ^ s.count P) ha,
        ← Finset.mul_prod_erase s.toFinset (fun P => P ^ Multiset.count P (a ::ₘ s)) ha,
        ← mul_assoc, Multiset.count_cons_self, pow_succ']
      congr 1
      refine Finset.prod_congr rfl (fun P hP => ?_)
      rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp hP).1]
    · rw [Finset.prod_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (fun h => ha (Multiset.mem_toFinset.mpr h)), pow_one]
      congr 1
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have hne : P ≠ a := fun h => ha (h ▸ hP)
      rw [Multiset.count_cons_of_ne hne]

theorem monic_prime_dvd_prime_eq {P Q : K[X]} (hPm : P.Monic) (hQm : Q.Monic)
    (hP : Prime P) (hQ : Prime Q) (hdvd : P ∣ Q) : P = Q := by
  have hassoc : Associated P Q := by
    obtain ⟨u, hu⟩ := hdvd
    rcases hQ.irreducible.isUnit_or_isUnit hu with hPu | huu
    · exact absurd hPu hP.not_isUnit
    · exact associated_of_dvd_dvd ⟨u, hu⟩
        ⟨↑huu.unit⁻¹, by rw [hu, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  exact associated_eq_of_monic hPm hQm hassoc

theorem prod_normalizedFactors_monic {F : K[X]} (hF : F.Monic) :
    (UniqueFactorizationMonoid.normalizedFactors F).prod = F := by
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hF.ne_zero
  have hpm : (UniqueFactorizationMonoid.normalizedFactors F).prod.Monic := by
    have hgen : ∀ s : Multiset K[X], (∀ P ∈ s, P.Monic) → s.prod.Monic := fun s => by
      induction s using Multiset.induction_on with
      | empty => intro _; exact Polynomial.monic_one
      | cons a s ih =>
        intro hs; rw [Multiset.prod_cons]
        exact (hs a (Multiset.mem_cons_self a s)).mul (ih (fun P hP => hs P (Multiset.mem_cons_of_mem hP)))
    exact hgen _ (fun P hP => monic_of_mem_irredSuppK (Multiset.mem_toFinset.mpr hP))
  exact associated_eq_of_monic hpm hF hassoc

theorem monic_eq_prod_irredSuppK {F : K[X]} (hF : F.Monic) :
    F = ∏ P ∈ irredSuppK F, P ^ multK F P := by
  conv_lhs => rw [← prod_normalizedFactors_monic hF]
  exact multiset_prod_eq_prod_toFinset_pow (UniqueFactorizationMonoid.normalizedFactors F)

theorem pow_dvd_iff_multK_le {F P : K[X]} (hPm : P.Monic) (hP : Prime P) (hF : F ≠ 0) (k : ℕ) :
    P ^ k ∣ F ↔ k ≤ multK F P := by
  have hnorm : normalize P = P := hPm.normalize_eq_self
  have hnf_pk : ∀ n : ℕ, UniqueFactorizationMonoid.normalizedFactors (P ^ n) = Multiset.replicate n P := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero n hP.ne_zero) hP.ne_zero,
        ih, UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible, hnorm,
        Multiset.replicate_succ, add_comm, Multiset.singleton_add]
  have h1 : P ^ k ∣ F ↔ UniqueFactorizationMonoid.normalizedFactors (P ^ k) ≤
      UniqueFactorizationMonoid.normalizedFactors F :=
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k hP.ne_zero) hF
  rw [h1, hnf_pk k, Multiset.le_iff_count]
  constructor
  · intro h; simpa [multK] using h P
  · intro h q
    by_cases hq : q = P
    · subst hq; simpa [multK] using h
    · rw [Multiset.count_replicate, ite_eq_right (Ne.symm hq)]; exact Nat.zero_le _

theorem dvd_iff_multK_pos {F P : K[X]} (hPm : P.Monic) (hP : Prime P) (hF : F ≠ 0) :
    P ∣ F ↔ 0 < multK F P := by
  have := pow_dvd_iff_multK_le hPm hP hF 1
  rw [pow_one] at this
  exact this

/-- Squarefree part of `F ∈ K[X]` (product of simple monic irreducible factors). -/
noncomputable def sqfreePartK (F : K[X]) : K[X] :=
  ∏ P ∈ (irredSuppK F).filter (fun P => multK F P = 1), P

/-- Squarefull part of `F ∈ K[X]` (product of prime powers with multiplicity `≥ 2`). -/
noncomputable def sqfullPartK (F : K[X]) : K[X] :=
  ∏ P ∈ (irredSuppK F).filter (fun P => 2 ≤ multK F P), P ^ multK F P

theorem sqfreePartK_monic (F : K[X]) : (sqfreePartK F).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)

theorem sqfullPartK_monic (F : K[X]) : (sqfullPartK F).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)

theorem monic_eq_sqfreePartK_mul_sqfullPartK {F : K[X]} (hF : F.Monic) :
    F = sqfreePartK F * sqfullPartK F := by
  conv_lhs => rw [monic_eq_prod_irredSuppK hF]
  have hpart : irredSuppK F =
      (irredSuppK F).filter (fun P => multK F P = 1) ∪
      (irredSuppK F).filter (fun P => 2 ≤ multK F P) := by
    ext P; simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hP; have hpos := multK_pos_of_mem_irredSuppK hP
      by_cases h1 : multK F P = 1
      · exact Or.inl ⟨hP, h1⟩
      · exact Or.inr ⟨hP, by omega⟩
    · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
  have hdisj : Disjoint ((irredSuppK F).filter (fun P => multK F P = 1))
      ((irredSuppK F).filter (fun P => 2 ≤ multK F P)) := by
    rw [Finset.disjoint_left]; intro P h1 h2
    have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
  rw [hpart, Finset.prod_union hdisj]
  congr 1
  unfold sqfreePartK
  exact Finset.prod_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2, pow_one])

theorem sqfreePartK_squarefree (F : K[X]) : Squarefree (sqfreePartK F) := by
  unfold sqfreePartK
  have hgen : ∀ S : Finset K[X], (∀ P ∈ S, P.Monic ∧ Prime P) → Squarefree (∏ P ∈ S, P) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; rw [Finset.prod_empty]; exact squarefree_one
    | insert a s ha ih =>
      intro hS
      rw [Finset.prod_insert ha]
      have haP := hS a (Finset.mem_insert_self a s)
      have hsP : ∀ P ∈ s, P.Monic ∧ Prime P := fun P hP => hS P (Finset.mem_insert_of_mem hP)
      have hcop : IsCoprime a (∏ P ∈ s, P) := by
        refine IsCoprime.prod_right (fun P hP => ?_)
        refine haP.2.irreducible.coprime_iff_not_dvd.mpr (fun hdvd => ?_)
        have heq := monic_prime_dvd_prime_eq haP.1 (hsP P hP).1 haP.2 (hsP P hP).2 hdvd
        exact ha (heq ▸ hP)
      exact squarefree_mul_of_isCoprime hcop haP.2.irreducible.squarefree (ih hsP)
  exact hgen _ (fun P hP => ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1,
    prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1⟩)

theorem irredSuppK_prod_monic_primes (T : Finset K[X]) (hT : ∀ P ∈ T, P.Monic ∧ Prime P) :
    irredSuppK (∏ P ∈ T, P) = T := by
  have hmon : (∏ P ∈ T, P).Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => (hT P hP).1)
  ext Q
  rw [mem_irredSuppK_iff hmon.ne_zero]
  constructor
  · rintro ⟨hQm, hQirr, hdvd⟩
    have hQpr : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQirr
    have hex : ∃ P ∈ T, Q ∣ P := by
      clear hT hmon
      induction T using Finset.induction_on with
      | empty => simp at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hQpr.not_isUnit
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hdvd
        rcases hQpr.dvd_or_dvd hdvd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨P, hPs, hQP⟩ := ih h2; exact ⟨P, Finset.mem_insert_of_mem hPs, hQP⟩
    obtain ⟨P, hPT, hQP⟩ := hex
    have heq := monic_prime_dvd_prime_eq hQm (hT P hPT).1 hQpr (hT P hPT).2 hQP
    exact heq ▸ hPT
  · intro hQT
    exact ⟨(hT Q hQT).1, (hT Q hQT).2.irreducible, Finset.dvd_prod_of_mem _ hQT⟩

theorem mem_irredSuppK_sqfreePartK {F P : K[X]} :
    P ∈ irredSuppK (sqfreePartK F) ↔ P ∈ irredSuppK F ∧ multK F P = 1 := by
  unfold sqfreePartK
  rw [irredSuppK_prod_monic_primes _ (fun Q hQ =>
    ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1,
     prime_of_mem_irredSuppK (Finset.mem_filter.mp hQ).1⟩), Finset.mem_filter]

end StratificationGeneral

section StratificationChar2

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

attribute [local instance] fintypeDegreeLTK fintypeMonicDegK

/-- Even-degree Frobenius-split bijection `MonicDegK K (2m) ≃ MonicDegK K m × degreeLT K m`. -/
noncomputable def frobSplitEquivEvenK (m : ℕ) :
    MonicDegK K (2 * m) ≃ MonicDegK K m × Polynomial.degreeLT K m where
  toFun F :=
    ⟨⟨split0K F.1, by
      have hlc : F.1.coeff (2 * m) = 1 := by
        have h := F.2.1.coeff_natDegree; rwa [F.2.2] at h
      have h0deg : (split0K F.1).natDegree = m := by
        apply le_antisymm
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
          rw [coeff_split0K, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega), map_zero]
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [coeff_split0K, hlc, map_one]; exact one_ne_zero
      refine ⟨?_, h0deg⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, h0deg, coeff_split0K, hlc, map_one]⟩,
     ⟨split1K F.1, by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [coeff_split1K, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega), map_zero]⟩⟩
  invFun p := ⟨p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2, by
    have h0m : (p.1.1 ^ 2).Monic := p.1.2.1.pow 2
    have h0d : (p.1.1 ^ 2).natDegree = 2 * m := by rw [p.1.2.1.natDegree_pow, p.1.2.2]
    have h1lt : (Polynomial.X * p.2.1 ^ 2).degree < (p.1.1 ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree h0m.ne_zero, h0d]
      by_cases hp2 : p.2.1 = 0
      · rw [hp2, zero_pow (by decide), mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hlt := natDegree_lt_of_mem_degreeLTK p.2.2 hp2
        have hdeg2 : (Polynomial.X * p.2.1 ^ 2).natDegree = 1 + 2 * p.2.1.natDegree := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hp2),
            Polynomial.natDegree_X, Polynomial.natDegree_pow]
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hp2)), hdeg2]
        have hnat : 1 + 2 * p.2.1.natDegree < 2 * m := by omega
        exact WithBot.coe_lt_coe.mpr hnat
    exact ⟨h0m.add_of_left h1lt, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt h1lt, h0d]⟩⟩
  left_inv F := Subtype.ext (frobenius_split_exists_K F.1).symm
  right_inv p := Prod.ext (Subtype.ext (split0K_frob p.1.1 p.2.1)) (Subtype.ext (split1K_frob p.1.1 p.2.1))

/-- Odd-degree Frobenius-split bijection `MonicDegK K (2m+1) ≃ degreeLT K (m+1) × MonicDegK K m`. -/
noncomputable def frobSplitEquivOddK (m : ℕ) :
    MonicDegK K (2 * m + 1) ≃ Polynomial.degreeLT K (m + 1) × MonicDegK K m where
  toFun F :=
    ⟨⟨split0K F.1, by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [coeff_split0K, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega), map_zero]⟩,
     ⟨split1K F.1, by
      have hlc : F.1.coeff (2 * m + 1) = 1 := by
        have h := F.2.1.coeff_natDegree; rwa [F.2.2] at h
      have h1deg : (split1K F.1).natDegree = m := by
        apply le_antisymm
        · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => ?_)
          rw [coeff_split1K, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega), map_zero]
        · refine Polynomial.le_natDegree_of_ne_zero ?_
          rw [coeff_split1K, hlc, map_one]; exact one_ne_zero
      refine ⟨?_, h1deg⟩
      rw [Polynomial.Monic, Polynomial.leadingCoeff, h1deg, coeff_split1K, hlc, map_one]⟩⟩
  invFun p := ⟨p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2, by
    have h1m : (Polynomial.X * p.2.1 ^ 2).Monic := Polynomial.monic_X.mul (p.2.2.1.pow 2)
    have h1d : (Polynomial.X * p.2.1 ^ 2).natDegree = 2 * m + 1 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (p.2.2.1.pow 2).ne_zero,
        Polynomial.natDegree_X, p.2.2.1.natDegree_pow, p.2.2.2]; ring
    have h0lt : (p.1.1 ^ 2).degree < (Polynomial.X * p.2.1 ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree h1m.ne_zero, h1d]
      by_cases hp1 : p.1.1 = 0
      · rw [hp1, zero_pow (by decide), Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · have hlt := natDegree_lt_of_mem_degreeLTK p.1.2 hp1
        have hdeg2 : (p.1.1 ^ 2).natDegree = 2 * p.1.1.natDegree := Polynomial.natDegree_pow p.1.1 2
        rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hp1), hdeg2]
        have hnat : 2 * p.1.1.natDegree < 2 * m + 1 := by omega
        exact WithBot.coe_lt_coe.mpr hnat
    exact ⟨h1m.add_of_right h0lt, by rw [Polynomial.natDegree_add_eq_right_of_degree_lt h0lt, h1d]⟩⟩
  left_inv F := Subtype.ext (frobenius_split_exists_K F.1).symm
  right_inv p := Prod.ext (Subtype.ext (split0K_frob p.1.1 p.2.1)) (Subtype.ext (split1K_frob p.1.1 p.2.1))

/-- Finset of all monic irreducible polynomials of exact degree `d` over `K`. -/
noncomputable def monicIrredFinsetK (K : Type*) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  letI := fintypeMonicDegK K d
  ((Finset.univ : Finset (MonicDegK K d)).image Subtype.val).filter Irreducible

/-- Number `I_q(d)` of monic irreducible polynomials of degree `d` over `K`. -/
noncomputable def Iq (K : Type*) [Field K] [Fintype K] (d : ℕ) : ℕ :=
  (monicIrredFinsetK K d).card

/-- Finset of all monic irreducible polynomials of degree `1 ≤ deg P ≤ B` over `K`. -/
noncomputable def smoothPrimesK (K : Type*) [Field K] [Fintype K] (B : ℕ) : Finset K[X] :=
  (Finset.Icc 1 B).biUnion (monicIrredFinsetK K)

omit [CharP K 2] in
theorem mem_monicIrredFinsetK {d : ℕ} {P : K[X]} :
    P ∈ monicIrredFinsetK K d ↔ P.Monic ∧ P.natDegree = d ∧ Irreducible P := by
  unfold monicIrredFinsetK
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨Q, ⟨hQm, hQd⟩, rfl⟩, hIrr⟩; exact ⟨hQm, hQd, hIrr⟩
  · rintro ⟨hPm, hPd, hIrr⟩; exact ⟨⟨P, ⟨hPm, hPd⟩, rfl⟩, hIrr⟩

omit [CharP K 2] in
theorem mem_smoothPrimesK {B : ℕ} {P : K[X]} :
    P ∈ smoothPrimesK K B ↔ P.Monic ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ B ∧ Irreducible P := by
  unfold smoothPrimesK
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_monicIrredFinsetK]
  constructor
  · rintro ⟨d, ⟨h1, h2⟩, hPm, rfl, hIrr⟩; exact ⟨hPm, h1, h2, hIrr⟩
  · rintro ⟨hPm, h1, h2, hIrr⟩; exact ⟨P.natDegree, ⟨h1, h2⟩, hPm, rfl, hIrr⟩

private theorem pow_sub_one_dvd_iff_dvd {q : ℕ} (hq : 2 ≤ q) {a b : ℕ}
    (hdvd : q ^ a - 1 ∣ q ^ b - 1) : a ∣ b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases ha : a = 0
    · subst ha; simp at hdvd
      have h1 : q ^ b = 1 := by have := Nat.one_le_pow b q (by omega); omega
      have hb0 : b = 0 := by
        by_contra hne
        have : 2 ≤ q ^ b := le_trans hq (Nat.le_self_pow hne q)
        omega
      simp [hb0]
    · by_cases hlt : b < a
      · by_cases hb0 : b = 0
        · subst hb0; exact dvd_zero a
        · exfalso
          have hpos : 0 < q ^ b - 1 := by
            have : 2 ≤ q ^ b := le_trans hq (Nat.le_self_pow hb0 q); omega
          have hle := Nat.le_of_dvd hpos hdvd
          have hltq : q ^ b < q ^ a := Nat.pow_lt_pow_right (by omega) hlt
          omega
      · push Not at hlt
        have hrem : q ^ a - 1 ∣ q ^ (b - a) - 1 := by
          have hsub_id : q ^ b - 1 = q ^ (b - a) * (q ^ a - 1) + (q ^ (b - a) - 1) := by
            have h1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)
            have h2 : 1 ≤ q ^ (b - a) := Nat.one_le_pow _ _ (by omega)
            zify [h1, h2, Nat.one_le_pow b q (by omega)]
            rw [mul_sub, mul_one, ← pow_add, Nat.sub_add_cancel hlt]; ring
          rw [hsub_id] at hdvd
          exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp hdvd
        obtain ⟨t, ht⟩ := ih (b - a) (by omega) hrem
        exact ⟨t + 1, by rw [Nat.mul_succ]; omega⟩

theorem irreducible_dvd_X_pow_q_pow_sub_X_iff {P : K[X]} (hIrr : Irreducible P) {d : ℕ}
    (_hd : 1 ≤ d) :
    P ∣ Polynomial.X ^ (qK K ^ d) - Polynomial.X ↔ P.natDegree ∣ d := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  set E := AdjoinRoot P
  have hmf : Module.Finite K E := (AdjoinRoot.powerBasis hIrr.ne_zero).finite
  have hfinE : Finite E := Module.finite_of_finite K
  let _ : Fintype E := Fintype.ofFinite E
  have hfin : Module.finrank K E = P.natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hIrr.ne_zero),
      AdjoinRoot.powerBasis_dim hIrr.ne_zero]
  have hcardE : Fintype.card E = qK K ^ P.natDegree := by
    have h := Module.card_eq_pow_finrank (K := K) (V := E)
    simpa [qK, hfin] using h
  have hroot_dvd : P ∣ Polynomial.X ^ (qK K ^ d) - Polynomial.X ↔
      (AdjoinRoot.root P) ^ (qK K ^ d) = AdjoinRoot.root P := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
  rw [hroot_dvd]
  constructor
  · intro hfix
    have hsub : ∀ x : E, x ^ (qK K ^ d) = x := by
      intro x
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
      induction g using Polynomial.induction_on' with
      | add a b ha hb =>
        have hqpow : ∃ s, qK K ^ d = 2 ^ s := ⟨rankK K * d, by rw [qK_eq_two_pow_rankK, pow_mul]⟩
        obtain ⟨s, hs⟩ := hqpow
        let _ : CharP E 2 := charP_of_injective_algebraMap (algebraMap K E).injective 2
        rw [map_add, hs, add_pow_char_pow, ← hs, ha, hb]
      | monomial k c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C,
          AdjoinRoot.mk_X, mul_pow, ← pow_mul, mul_comm k, pow_mul, hfix]
        have hc : (AdjoinRoot.of P c) ^ (qK K ^ d) = AdjoinRoot.of P c := by
          rw [← map_pow]
          have hiter : ∀ t : ℕ, c ^ (qK K ^ t) = c := fun t => by
            induction t with
            | zero => simp
            | succ t ih => rw [pow_succ, pow_mul, ih, pow_qK_eq_self]
          rw [hiter d]
        rw [hc]
    have hdiv_pow : qK K ^ P.natDegree - 1 ∣ qK K ^ d - 1 := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
      have hord : orderOf g = qK K ^ P.natDegree - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          Fintype.card_units, hcardE]
      rw [← hord, orderOf_dvd_iff_pow_eq_one]
      ext
      have h1 : (g : E) ^ (qK K ^ d) = (g : E) := hsub g
      have h2 : (g : E) ^ (qK K ^ d - 1) * (g : E) = 1 * (g : E) := by
        rw [one_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ qK_pos), h1]
      simpa using mul_right_cancel₀ g.ne_zero h2
    exact pow_sub_one_dvd_iff_dvd (two_le_qK (K := K)) hdiv_pow
  · rintro ⟨t, ht⟩
    have hiter : ∀ k : ℕ, (AdjoinRoot.root P) ^ ((qK K ^ P.natDegree) ^ k) = AdjoinRoot.root P := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_mul, ih, ← hcardE]
        exact FiniteField.pow_card (AdjoinRoot.root P)
    rw [ht, pow_mul]
    exact hiter t

theorem sum_divisors_mul_Iq_eq_pow (d : ℕ) (hd : 1 ≤ d) :
    ∑ k ∈ Nat.divisors d, k * Iq K k = qK K ^ d := by
  set F : K[X] := Polynomial.X ^ (qK K ^ d) - Polynomial.X
  have h1lt : 1 < qK K ^ d := by
    have := two_le_qK (K := K)
    calc 1 < 2 := by decide
      _ ≤ qK K := this
      _ = qK K ^ 1 := (pow_one _).symm
      _ ≤ qK K ^ d := Nat.pow_le_pow_right (by omega) hd
  have hFm : F.Monic := by
    refine (Polynomial.monic_X_pow (qK K ^ d)).sub_of_left ?_
    rw [Polynomial.degree_X, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr h1lt
  have hFd : F.natDegree = qK K ^ d := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact h1lt),
      Polynomial.natDegree_X_pow]
  have hFder : F.derivative = -1 := by
    dsimp only [F]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have heven : 2 ∣ qK K ^ d := by
      rw [qK_eq_two_pow_rankK, ← pow_mul]
      exact dvd_pow_self 2 (by have := one_le_rankK (K := K); positivity)
    obtain ⟨t, ht⟩ := heven
    have hcast : ((qK K ^ d : ℕ) : K) = 0 := by
      rw [ht, Nat.cast_mul, show ((2 : ℕ) : K) = 0 from by simpa using two_eq_zero_K (K := K), zero_mul]
    rw [hcast, map_zero, zero_mul, zero_sub]
  have hFsf : Squarefree F := by
    rw [← PerfectField.separable_iff_squarefree, Polynomial.Separable, hFder]
    exact ⟨0, -1, by simp⟩
  have hsupp : irredSuppK F = (Nat.divisors d).biUnion (monicIrredFinsetK K) := by
    ext P
    rw [mem_irredSuppK_iff hFm.ne_zero, Finset.mem_biUnion]
    constructor
    · rintro ⟨hPm, hIrr, hdvd⟩
      exact ⟨P.natDegree, Nat.mem_divisors.mpr ⟨(irreducible_dvd_X_pow_q_pow_sub_X_iff hIrr hd).mp hdvd, by omega⟩,
        mem_monicIrredFinsetK.mpr ⟨hPm, rfl, hIrr⟩⟩
    · rintro ⟨k, hk, hPk⟩
      obtain ⟨hPm, hPd, hIrr⟩ := mem_monicIrredFinsetK.mp hPk
      exact ⟨hPm, hIrr, (irreducible_dvd_X_pow_q_pow_sub_X_iff hIrr hd).mpr (hPd ▸ (Nat.mem_divisors.mp hk).1)⟩
  have hmult1 : ∀ P ∈ irredSuppK F, multK F P = 1 := fun P hP => by
    have hpos := multK_pos_of_mem_irredSuppK hP
    by_contra hne1
    have hP2 : P ^ 2 ∣ F := (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hP)
      (prime_of_mem_irredSuppK hP) hFm.ne_zero 2).mpr (by omega)
    rw [sq] at hP2
    exact (irreducible_of_mem_irredSuppK hP).not_isUnit (hFsf P hP2)
  have hFprod : F = ∏ P ∈ irredSuppK F, P := by
    conv_lhs => rw [monic_eq_prod_irredSuppK hFm]
    exact Finset.prod_congr rfl (fun P hP => by rw [hmult1 P hP, pow_one])
  have hdeg : qK K ^ d = ∑ P ∈ (Nat.divisors d).biUnion (monicIrredFinsetK K), P.natDegree := by
    rw [← hFd, ← hsupp]
    conv_lhs => rw [hFprod]
    exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)
  have hdisj : (Nat.divisors d : Set ℕ).PairwiseDisjoint (monicIrredFinsetK K) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr (fun P ha hb =>
      hab ((mem_monicIrredFinsetK.mp ha).2.1.symm.trans (mem_monicIrredFinsetK.mp hb).2.1))
  rw [Finset.sum_biUnion hdisj] at hdeg
  rw [hdeg]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hsum : (∑ P ∈ monicIrredFinsetK K k, P.natDegree) = ∑ _P ∈ monicIrredFinsetK K k, k :=
    Finset.sum_congr rfl (fun P hP => (mem_monicIrredFinsetK.mp hP).2.1)
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]; rfl

/-- Elementary upper bound `d * I_q(d) ≤ q^d` for all `d ≥ 1`. -/
theorem Iq_upper_bound {d : ℕ} (hd : 1 ≤ d) : d * Iq K d ≤ qK K ^ d := by
  rw [← sum_divisors_mul_Iq_eq_pow (K := K) d hd]
  exact Finset.single_le_sum (f := fun k => k * Iq K k) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self d (by omega))

/-- Elementary lower bound `q^d ≤ 2 * d * I_q(d)` for all `d ≥ 1`. -/
theorem Iq_lower_bound {d : ℕ} (hd : 1 ≤ d) : qK K ^ d ≤ 2 * (d * Iq K d) := by
  have hq : 2 ≤ qK K := two_le_qK (K := K)
  have hsum := sum_divisors_mul_Iq_eq_pow (K := K) d hd
  have hself : d ∈ Nat.divisors d := Nat.mem_divisors_self d (by omega)
  have hsplit : qK K ^ d = d * Iq K d + ∑ k ∈ (Nat.divisors d).erase d, k * Iq K k := by
    rw [← hsum, ← Finset.add_sum_erase (Nat.divisors d) (fun k => k * Iq K k) hself]
  have hrest_le : (∑ k ∈ (Nat.divisors d).erase d, k * Iq K k) ≤ ∑ k ∈ Finset.Icc 1 (d / 2), qK K ^ k := by
    have hsub : (Nat.divisors d).erase d ⊆ Finset.Icc 1 (d / 2) := by
      intro k hk
      obtain ⟨hne, hkd⟩ := Finset.mem_erase.mp hk
      obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hkd
      have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd (by omega)
      obtain ⟨t, ht⟩ := hdvd
      have ht2 : 2 ≤ t := by
        by_contra hlt; interval_cases t
        · omega
        · simp at ht; exact hne ht.symm
      exact Finset.mem_Icc.mpr ⟨hkpos, by rw [ht]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by nlinarith)⟩
    calc ∑ k ∈ (Nat.divisors d).erase d, k * Iq K k
        ≤ ∑ k ∈ (Nat.divisors d).erase d, qK K ^ k := Finset.sum_le_sum (fun k hk =>
          Iq_upper_bound (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp hk).2).1 (by omega)))
      _ ≤ ∑ k ∈ Finset.Icc 1 (d / 2), qK K ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hgeom : ∀ N : ℕ, (qK K - 1) * ∑ k ∈ Finset.Icc 1 N, qK K ^ k ≤ qK K ^ (N + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add]
      have hstep : (qK K - 1) * qK K ^ (N + 1) + qK K ^ (N + 1) = qK K ^ (N + 2) := by
        zify [show 1 ≤ qK K by omega]; rw [pow_succ]; ring
      have hadd := Nat.add_le_add_left ih ((qK K - 1) * qK K ^ (N + 1))
      rw [hstep] at hadd
      exact hadd
  have htail_le : 2 * ∑ k ∈ Finset.Icc 1 (d / 2), qK K ^ k ≤ qK K ^ d := by
    by_cases hd1 : d = 1
    · subst hd1; simp
    · by_cases hd2 : d = 2
      · subst hd2; simp only [Nat.reduceDiv, Finset.Icc_self, Finset.sum_singleton, pow_one, sq]
        nlinarith
      · have hq1 : 1 ≤ qK K - 1 := by omega
        have hstep1 : ∑ k ∈ Finset.Icc 1 (d / 2), qK K ^ k ≤ qK K ^ (d / 2 + 1) :=
          le_trans (Nat.le_mul_of_pos_left _ hq1) (hgeom (d / 2))
        have h2le : 2 * qK K ^ (d / 2 + 1) ≤ qK K ^ d := by
          have hexp : d / 2 + 2 ≤ d := by omega
          calc 2 * qK K ^ (d / 2 + 1) ≤ qK K * qK K ^ (d / 2 + 1) := Nat.mul_le_mul_right _ hq
            _ = qK K ^ (d / 2 + 2) := by rw [← pow_succ']
            _ ≤ qK K ^ d := Nat.pow_le_pow_right (by omega) hexp
        omega
  omega

end StratificationChar2

end Char2Chowla.Part27a1
