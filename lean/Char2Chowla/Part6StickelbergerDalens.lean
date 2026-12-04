import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.Module.PID
import Mathlib.Tactic.ComputeDegree

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false

/-!
# Part 6: The Stickelberger–Dalén parity bridge

This module is the *arithmetic* half of the characteristic-2 Chowla-collapse blueprint.
It is deliberately self-contained: it imports only `Mathlib` modules and none of
`Char2Chowla.Part1`–`Part5`, so it can be compiled on its own.

Throughout, `Sp` and `Sm` denote the even and the odd permutation sums `S₊` and `S₋`.

It supplies five independent pieces, in the order of the paper's Section 6.

1. **Vandermonde–Dalén parity split** (`vander_split_identity`).  Over an arbitrary
   commutative ring the Vandermonde determinant
   `Δ(x) = ∏_{i<j} (x_j - x_i)` splits as `S₊ - S₋`, where `S₊` and `S₋` are the sums of
   `∏_i x_{σ(i)}^{i}` over the even and the odd permutations `σ`.  Consequently
   `Δ(x)^2 = (S₊ + S₋)^2 - 4·S₊·S₋`, which is the identity that makes the Dalén parity
   invariant visible after reduction modulo 4.

2. **Odd-lift discriminant modulo 8** (`odd_lift_disc_mod8_invariant`).  For an odd lift
   `u` of the leading coefficient and an integral lift `v` of the constant term, the
   discriminant form `u^2 - 4v` is a well-defined element of `ℤ/8ℤ` (it does not depend on
   the chosen lifts) and it records the parity of `v`: it is `1` exactly when `v` is even
   and `5` exactly when `v` is odd.

3. **Frobenius cycle Dalén invariant** (`frobenius_cycle_dalen_invariant`).  In a field of
   characteristic 2 with `S₊ + S₋ = 1`, the Frobenius `z ↦ z^2` either fixes `S₊` and `S₋`
   separately (odd degree), forcing `S₊·S₋ = 0`, or swaps them (even degree), forcing
   `S₊·S₋ ∈ {0, 1}` and in fact `S₊·S₋ = 1`.  Non-vacuity of both branches is recorded
   explicitly.

4. **The characteristic-2 Dalén parity invariant** (`dalen_multiplicativity_coprime`).
   `dalenInv F` is the parity of the number of even-degree normalized prime factors of
   `F ∈ (ZMod 2)[X]`.  It is multiplicative, and on an irreducible `P` it is the canonical
   quantity `(deg P + 1) mod 2`.

5. **The Stickelberger–Dalén Möbius bridge** (`stickelberger_dalen_moebius_zmod2`).  On a
   squarefree `F ∈ (ZMod 2)[X]` the polynomial Möbius function is
   `μ(F) = (-1)^{deg F} · (-1)^{dalenInv F}`.

Every declaration in this file depends only on `propext`, `Classical.choice` and
`Quot.sound`.
-/

open Polynomial Finset

namespace Char2Chowla.Part6

/-! ## 1. Vandermonde–Dalén parity split -/

/-- The monomial `∏_i x_{σ(i)}^{i}` attached to a permutation `σ` in the Leibniz expansion
of the Vandermonde determinant. -/
noncomputable def vanderTerm {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (σ : Equiv.Perm (Fin n)) : R :=
  ∏ i : Fin n, (x (σ i)) ^ (i : ℕ)

/-- The even permutation sum `S₊ = ∑_{sign σ = 1} ∏_i x_{σ(i)}^{i}`. -/
noncomputable def vanderEven {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), if Equiv.Perm.sign σ = 1 then vanderTerm x σ else 0

/-- The odd permutation sum `S₋ = ∑_{sign σ = -1} ∏_i x_{σ(i)}^{i}`. -/
noncomputable def vanderOdd {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∑ σ : Equiv.Perm (Fin n), if Equiv.Perm.sign σ = -1 then vanderTerm x σ else 0

/-- The Vandermonde determinant `Δ(x) = ∏_{i < j} (x_j - x_i)`. -/
noncomputable abbrev vanderDet {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)

/-- **Vandermonde–Dalén split.**  The Vandermonde determinant is the difference of the even
and the odd permutation sums. -/
theorem vanderDet_eq_even_sub_odd {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    vanderDet x = vanderEven x - vanderOdd x := by
  have hdet : vanderDet x =
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : R) * vanderTerm x σ := by
    unfold vanderDet
    rw [← Matrix.det_vandermonde x, Matrix.det_apply']
    rfl
  rw [hdet]
  unfold vanderEven vanderOdd
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · have h1 : (1 : ℤˣ) ≠ -1 := by decide
    simp [h, h1]
  · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    simp [h, h1]

/-- **Headline 1 (`vander_split_identity`).**  With `Δ = S₊ - S₋` the square of the
Vandermonde determinant is `(S₊ + S₋)^2 - 4·S₊·S₋`. -/
theorem vander_split_identity {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i)) ^ 2 =
      (vanderEven x + vanderOdd x) ^ 2 - 4 * vanderEven x * vanderOdd x := by
  change (vanderDet x) ^ 2 = (vanderEven x + vanderOdd x) ^ 2 - 4 * vanderEven x * vanderOdd x
  rw [vanderDet_eq_even_sub_odd]
  ring

/-! ## 2. The odd-lift discriminant modulo 8 -/

/-- For odd `u`, `u^2 - 1` is divisible by `8`. -/
private lemma odd_sq_sub_one_dvd_eight (u : ℤ) (hu : u % 2 = 1) : (8 : ℤ) ∣ u ^ 2 - 1 := by
  obtain ⟨a, rfl⟩ : ∃ a, u = 2 * a + 1 := ⟨(u - 1) / 2, by omega⟩
  have h : (2 * a + 1) ^ 2 - 1 = 4 * (a * (a + 1)) := by ring
  obtain ⟨k, hk⟩ : ∃ k, a * (a + 1) = 2 * k := by
    rcases Int.even_or_odd a with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (2 * t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  exact ⟨k, by rw [h, hk]; ring⟩

/-- **Headline 2 (`odd_lift_disc_mod8_invariant`).**  For an odd lift `u` and an integral
lift `v`, the discriminant form `u^2 - 4v` modulo `8` is independent of the chosen lifts and
records the parity of `v`. -/
theorem odd_lift_disc_mod8_invariant (u v u' v' : ℤ) (hu : u % 2 = 1)
    (hu' : (u - u') % 2 = 0) (hv : (v - v') % 2 = 0) :
    (u ^ 2 - 4 * v) ≡ (u' ^ 2 - 4 * v') [ZMOD 8] ∧
      ((u ^ 2 - 4 * v) % 8 = 1 ↔ Even v) ∧
      ((u ^ 2 - 4 * v) % 8 = 5 ↔ Odd v) := by
  have hu2 : u' % 2 = 1 := by omega
  obtain ⟨c, hc⟩ : ∃ c, u ^ 2 - 1 = 8 * c := odd_sq_sub_one_dvd_eight u hu
  obtain ⟨c', hc'⟩ : ∃ c', u' ^ 2 - 1 = 8 * c' := odd_sq_sub_one_dvd_eight u' hu2
  obtain ⟨d, hd⟩ : ∃ d, v - v' = 2 * d := ⟨(v - v') / 2, by omega⟩
  have hshift : u ^ 2 - 4 * v = 8 * c + 1 - 4 * v := by
    calc u ^ 2 - 4 * v = (u ^ 2 - 1) + 1 - 4 * v := by ring
      _ = 8 * c + 1 - 4 * v := by rw [hc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨c' - c + d, ?_⟩
    have hdiff : (u' ^ 2 - 4 * v') - (u ^ 2 - 4 * v) =
        (u' ^ 2 - 1) - (u ^ 2 - 1) + 4 * (v - v') := by ring
    rw [hdiff, hc, hc', hd]
    ring
  · rw [hshift]
    constructor
    · intro _
      have hmod : v % 2 = 0 := by omega
      exact ⟨v / 2, by omega⟩
    · rintro ⟨t, ht⟩
      rw [ht]
      omega
  · rw [hshift]
    constructor
    · intro _
      have hmod : v % 2 = 1 := by omega
      exact ⟨(v - 1) / 2, by omega⟩
    · rintro ⟨t, ht⟩
      rw [ht]
      omega

/-! ## 3. The Frobenius cycle Dalén invariant -/

/-- In a field of characteristic 2, `z ^ 2 = z` forces `z ∈ {0, 1}`. -/
theorem char2_sq_eq_self_cases {L : Type*} [Field L] [CharP L 2] {z : L}
    (hz : z ^ 2 = z) : z = 0 ∨ z = 1 := by
  have h : z * (z - 1) = 0 := by
    calc z * (z - 1) = z ^ 2 - z := by ring
      _ = 0 := by rw [hz, sub_self]
  rcases mul_eq_zero.mp h with h0 | h0
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h0)

/-- The Frobenius swap case forces `S₊·S₋` to be a fixed point of `z ↦ z^2`. -/
theorem dalen_prod_sq_eq_self {L : Type*} [Field L] [CharP L 2] {Sp Sm : L}
    (hp : Sp ^ 2 = Sm) (hm : Sm ^ 2 = Sp) : (Sp * Sm) ^ 2 = Sp * Sm := by
  calc (Sp * Sm) ^ 2 = Sp ^ 2 * Sm ^ 2 := by ring
    _ = Sm * Sp := by rw [hp, hm]
    _ = Sp * Sm := mul_comm _ _

set_option linter.unusedVariables false in
/-- **Headline 3 (`frobenius_cycle_dalen_invariant`).**  Let `L` be a field of characteristic
2 and let `Sp + Sm = 1`.

* If the Frobenius fixes `Sp` and `Sm` separately then `Sp·Sm = 0`.
* If the Frobenius swaps `Sp` and `Sm` then `Sp·Sm ∈ {0, 1}`.
* If in addition `Sp ≠ Sm` then `Sp·Sm = 1`. -/
theorem frobenius_cycle_dalen_invariant {L : Type*} [Field L] [CharP L 2] (Sp Sm : L)
    (hsum : Sp + Sm = 1) :
    (Sp ^ 2 = Sp ∧ Sm ^ 2 = Sm → Sp * Sm = 0) ∧
      (Sp ^ 2 = Sm ∧ Sm ^ 2 = Sp → Sp * Sm = 0 ∨ Sp * Sm = 1) ∧
      (Sp ^ 2 = Sm ∧ Sm ^ 2 = Sp ∧ Sp ≠ Sm → Sp * Sm = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hp, hm⟩
    rcases char2_sq_eq_self_cases hp with h1 | h1 <;>
      rcases char2_sq_eq_self_cases hm with h2 | h2
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
    · exfalso
      have htwo : (2 : L) = 0 := CharP.cast_eq_zero L 2
      have h11 : (1 : L) + 1 = 0 := by
        calc (1 : L) + 1 = (2 : L) := by ring
          _ = 0 := htwo
      rw [h1, h2] at hsum
      exact zero_ne_one (h11.symm.trans hsum)
  · rintro ⟨hp, hm⟩
    exact char2_sq_eq_self_cases (dalen_prod_sq_eq_self hp hm)
  · rintro ⟨hp, hm, hne⟩
    rcases char2_sq_eq_self_cases (dalen_prod_sq_eq_self hp hm) with h0 | h1
    · exfalso
      rcases mul_eq_zero.mp h0 with h | h
      · have hS : Sm = 0 := by rw [← hp, h]; simp
        have h0 : (0 : L) = 1 := by
          rw [h, hS] at hsum
          calc (0 : L) = 0 + 0 := (zero_add 0).symm
            _ = 1 := hsum
        exact zero_ne_one h0
      · have hS : Sp = 0 := by rw [← hm, h]; simp
        have h0 : (0 : L) = 1 := by
          rw [h, hS] at hsum
          calc (0 : L) = 0 + 0 := (zero_add 0).symm
            _ = 1 := hsum
        exact zero_ne_one h0
    · exact h1

/-- Non-vacuity of the Frobenius-fixed branch: `(Sp, Sm) = (1, 0)` over `ZMod 2`. -/
theorem frobenius_cycle_dalen_fixed_nonvacuous :
    (1 : ZMod 2) + 0 = 1 ∧ (1 : ZMod 2) ^ 2 = 1 ∧ (0 : ZMod 2) ^ 2 = 0 ∧
      (1 : ZMod 2) * 0 = 0 := by decide

/-- Non-vacuity of the Frobenius-swap branch: any primitive cube root of unity `ω` in a
characteristic-2 field realizes `(Sp, Sm) = (ω, ω^2)`. -/
theorem frobenius_cycle_dalen_swap_realized {L : Type*} [Field L] [CharP L 2] (ω : L)
    (hω : ω ^ 2 + ω + 1 = 0) :
    ω + ω ^ 2 = 1 ∧ (ω ^ 2) ^ 2 = ω ∧ ω ^ 2 + ω = 1 ∧ ω * ω ^ 2 = 1 ∧ ω ≠ ω ^ 2 := by
  have htwo : (2 : L) = 0 := CharP.cast_eq_zero L 2
  have hneg : (-1 : L) = 1 := by
    have h11 : (1 : L) + 1 = 0 := by
      calc (1 : L) + 1 = (2 : L) := by ring
        _ = 0 := htwo
    calc (-1 : L) = -1 + 0 := by ring
      _ = -1 + (1 + 1) := by rw [h11]
      _ = 1 := by ring
  have h1 : ω ^ 2 + ω = 1 := by
    have ha : ω ^ 2 + ω = -1 := by
      calc ω ^ 2 + ω = (ω ^ 2 + ω + 1) - 1 := by ring
        _ = 0 - 1 := by rw [hω]
        _ = -1 := by ring
    rw [ha, hneg]
  have h2 : ω ^ 2 = ω + 1 := by
    have hb : ω ^ 2 = -(ω + 1) := by
      calc ω ^ 2 = (ω ^ 2 + ω + 1) - (ω + 1) := by ring
        _ = 0 - (ω + 1) := by rw [hω]
        _ = -(ω + 1) := by ring
    rw [hb]
    calc -(ω + 1) = (-1 : L) * (ω + 1) := by ring
      _ = 1 * (ω + 1) := by rw [hneg]
      _ = ω + 1 := one_mul _
  have h3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = ω * ω ^ 2 := by ring
      _ = ω * (ω + 1) := by rw [h2]
      _ = ω ^ 2 + ω := by ring
      _ = 1 := h1
  refine ⟨?_, ?_, h1, ?_, ?_⟩
  · rw [add_comm]; exact h1
  · calc (ω ^ 2) ^ 2 = ω ^ 4 := by ring
      _ = ω * ω ^ 3 := by ring
      _ = ω := by rw [h3, mul_one]
  · calc ω * ω ^ 2 = ω ^ 3 := by ring
      _ = 1 := h3
  · intro h
    have hk : ω + 1 = ω := by
      rw [← h2]
      exact h.symm
    have h0 : (1 : L) = 0 := by
      calc (1 : L) = (ω + 1) - ω := by ring
        _ = ω - ω := by rw [hk]
        _ = 0 := sub_self ω
    exact one_ne_zero h0

/-- A primitive cube root of unity exists in some field of characteristic 2: take
`(ZMod 2)[X]/(X^2 + X + 1)`.  This certifies that the swap branch above is not vacuous. -/
theorem exists_char2_field_prim_cube_root :
    ∃ (L : Type) (_ : Field L) (_ : CharP L 2) (ω : L), ω ^ 2 + ω + 1 = 0 := by
  let f : (ZMod 2)[X] := X ^ 2 + X + 1
  have hdeg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree
    decide
  have hf_irr : Irreducible f := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [Finset.mem_Icc, hdeg]
      decide
    · intro x
      simp only [f, IsRoot, eval_add, eval_pow, eval_X, eval_one]
      revert x
      decide
  let I : Ideal (ZMod 2)[X] := Ideal.span {f}
  have hI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hf_irr
  have hmem : ∀ x : ℕ, (x : (ZMod 2)[X]) ∈ I → (x : (ZMod 2)[X]) = 0 := by
    intro x hx
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨q, hq⟩ := hx
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      exact hq
    · exfalso
      have h1 : (x : (ZMod 2)[X]).natDegree = 0 := Polynomial.natDegree_natCast x
      have h2 : (f * q).natDegree = f.natDegree + q.natDegree :=
        Polynomial.natDegree_mul hf_irr.ne_zero hq0
      rw [hq, h2, hdeg] at h1
      omega
  have hchar : CharP ((ZMod 2)[X] ⧸ I) 2 := CharP.quotient' 2 I hmem
  let L : Type := (ZMod 2)[X] ⧸ I
  haveI : I.IsMaximal := hI
  letI : Field L := Ideal.Quotient.field I
  letI : CharP L 2 := hchar
  let ω : (ZMod 2)[X] ⧸ I := Ideal.Quotient.mk I (X : (ZMod 2)[X])
  refine ⟨L, inferInstance, inferInstance, ω, ?_⟩
  change (Ideal.Quotient.mk I (X : (ZMod 2)[X])) ^ 2 +
      (Ideal.Quotient.mk I (X : (ZMod 2)[X])) + 1 = 0
  have hgoal : Ideal.Quotient.mk I ((X : (ZMod 2)[X]) ^ 2 + (X : (ZMod 2)[X]) + 1) =
      (Ideal.Quotient.mk I (X : (ZMod 2)[X])) ^ 2 +
        (Ideal.Quotient.mk I (X : (ZMod 2)[X])) + 1 := by
    simp only [map_pow, map_add, map_one]
  rw [← hgoal]
  change Ideal.Quotient.mk I f = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton f)

/-! ## 4. The characteristic-2 Dalén parity invariant on `(ZMod 2)[X]` -/

/-- The Möbius function on the unique factorization monoid `(ZMod 2)[X]`. -/
noncomputable abbrev muZMod2 : (ZMod 2)[X] → ℤ :=
  @UniqueFactorizationMonoid.moebius (ZMod 2)[X] _ _

/-- The characteristic-2 Dalén parity invariant: the parity of the number of even-degree
normalized prime factors of `F`. -/
noncomputable def dalenInv (F : (ZMod 2)[X]) : ZMod 2 :=
  (((UniqueFactorizationMonoid.normalizedFactors F).filter
      (fun P => P.natDegree % 2 = 0)).card : ZMod 2)

private lemma nat_cast_zmod2_eq (n : ℕ) : ((n : ℕ) : ZMod 2) = if n % 2 = 0 then 0 else 1 := by
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_eq_left h]
    have h1 : n = 2 * (n / 2) := by omega
    rw [h1, Nat.cast_mul, h2, zero_mul]
  · have h' : n % 2 ≠ 0 := by omega
    rw [ite_eq_right h']
    have h1 : n = 2 * (n / 2) + 1 := by omega
    rw [h1, Nat.cast_add, Nat.cast_mul, h2, zero_mul, zero_add, Nat.cast_one]

private lemma nat_add_one_cast_zmod2 (n : ℕ) :
    ((n + 1 : ℕ) : ZMod 2) = if n % 2 = 0 then 1 else 0 := by
  rw [nat_cast_zmod2_eq]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have h' : (n + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_right h', ite_eq_left h]
  · have h' : (n + 1) % 2 = 0 := by omega
    have h'' : n % 2 ≠ 0 := by omega
    rw [ite_eq_left h', ite_eq_right h'']

/-- **Canonical characterization on irreducibles.**  For an irreducible `P`,
`dalenInv P = (deg P + 1) mod 2`. -/
theorem dalenInv_irreducible (P : (ZMod 2)[X]) (hP : Irreducible P) :
    dalenInv P = ((P.natDegree + 1 : ℕ) : ZMod 2) := by
  unfold dalenInv
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hP, Multiset.filter_singleton,
      Polynomial.natDegree_normalize, nat_add_one_cast_zmod2]
  by_cases h : P.natDegree % 2 = 0 <;> simp [h]

/-- `dalenInv 1 = 0`. -/
theorem dalenInv_one : dalenInv 1 = 0 := by
  unfold dalenInv
  simp

/-- The Dalén parity invariant is multiplicative on arbitrary nonzero pairs. -/
theorem dalenInv_mul_of_ne_zero (F G : (ZMod 2)[X]) (hF : F ≠ 0) (hG : G ≠ 0) :
    dalenInv (F * G) = dalenInv F + dalenInv G := by
  unfold dalenInv
  rw [UniqueFactorizationMonoid.normalizedFactors_mul hF hG, Multiset.filter_add,
      Multiset.card_add, Nat.cast_add]

set_option linter.unusedVariables false in
/-- **Headline 4 (`dalen_multiplicativity_coprime`).**  For coprime squarefree
`F, G ∈ (ZMod 2)[X]` the Dalén parity invariant is additive. -/
theorem dalen_multiplicativity_coprime (F G : (ZMod 2)[X]) (hF : Squarefree F)
    (hG : Squarefree G) (h : IsRelPrime F G) :
    dalenInv (F * G) = dalenInv F + dalenInv G :=
  dalenInv_mul_of_ne_zero F G hF.ne_zero hG.ne_zero

/-! ## 5. The Stickelberger–Dalén Möbius bridge -/

/-- Every normalized prime factor is monic. -/
private lemma monic_of_mem_normalizedFactors {F : (ZMod 2)[X]} {P : (ZMod 2)[X]}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors F) : P.Monic := by
  have hP0 : P ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP).ne_zero
  have hn : normalize P = P := UniqueFactorizationMonoid.normalize_normalized_factor P hP
  rw [← hn]
  exact Polynomial.monic_normalize hP0

/-- The degree of a nonzero polynomial is the sum of the degrees of its normalized prime
factors. -/
theorem natDegree_eq_sum_normalizedFactors (F : (ZMod 2)[X]) (hF : F ≠ 0) :
    F.natDegree =
      ((UniqueFactorizationMonoid.normalizedFactors F).map Polynomial.natDegree).sum := by
  have hmonic : ∀ P ∈ UniqueFactorizationMonoid.normalizedFactors F, P.Monic :=
    fun _ hP => monic_of_mem_normalizedFactors hP
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hF
  have hprod0 : (UniqueFactorizationMonoid.normalizedFactors F).prod ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hu
    exact hF hu.symm
  have hu0 : (u : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu
    exact hF hu.symm
  have hdeg : F.natDegree = (UniqueFactorizationMonoid.normalizedFactors F).prod.natDegree := by
    calc F.natDegree
        = ((UniqueFactorizationMonoid.normalizedFactors F).prod * (u : (ZMod 2)[X])).natDegree := by
          rw [hu]
      _ = (UniqueFactorizationMonoid.normalizedFactors F).prod.natDegree +
            (u : (ZMod 2)[X]).natDegree := Polynomial.natDegree_mul hprod0 hu0
      _ = (UniqueFactorizationMonoid.normalizedFactors F).prod.natDegree := by
          rw [Polynomial.natDegree_coe_units, add_zero]
  rw [hdeg, Polynomial.natDegree_multiset_prod_of_monic _ hmonic]

/-- In `ZMod 2` subtraction is addition. -/
private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hbb : b + b = 0 := by
    calc b + b = 2 * b := by ring
      _ = 0 := by rw [h2, zero_mul]
  rw [sub_eq_add_neg]
  congr 1
  calc -b = -b + 0 := by ring
    _ = -b + (b + b) := by rw [hbb]
    _ = b := by ring

private lemma zmod2_eq_add_of_eq_add {a b c : ZMod 2} (h : a = b + c) : c = b + a := by
  calc c = b + c - b := by ring
    _ = a - b := by rw [← h]
    _ = a + b := zmod2_sub_eq_add a b
    _ = b + a := add_comm a b

/-- The multiset identity behind the Dalén parity invariant, in `ZMod 2`. -/
private lemma multiset_card_cast_zmod2 (s : Multiset (ZMod 2)[X]) :
    (s.card : ZMod 2) = (((s.map Polynomial.natDegree).sum : ℕ) : ZMod 2) +
      (((s.filter (fun P => P.natDegree % 2 = 0)).card : ℕ) : ZMod 2) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
    by_cases h : a.natDegree % 2 = 0
    · have ha : (a.natDegree : ZMod 2) = 0 := by rw [nat_cast_zmod2_eq, ite_eq_left h]
      rw [ite_eq_left h]
      simp only [Multiset.card_add, Multiset.card_singleton, Nat.cast_add, Nat.cast_one]
      rw [ih, ha]
      ring
    · have ha : (a.natDegree : ZMod 2) = 1 := by rw [nat_cast_zmod2_eq, ite_eq_right h]
      rw [ite_eq_right h]
      simp only [Multiset.card_add, Multiset.card_zero, Nat.cast_add, Nat.cast_zero]
      rw [ih, ha]
      ring

/-- **Canonical characterization.**  `dalenInv F` is the parity of
`deg F + #normalized prime factors of F`. -/
theorem dalenInv_eq_natDegree_add_card (F : (ZMod 2)[X]) (hF : F ≠ 0) :
    dalenInv F =
      ((F.natDegree + (UniqueFactorizationMonoid.normalizedFactors F).card : ℕ) : ZMod 2) := by
  have hs := multiset_card_cast_zmod2 (UniqueFactorizationMonoid.normalizedFactors F)
  rw [← natDegree_eq_sum_normalizedFactors F hF] at hs
  have key := zmod2_eq_add_of_eq_add hs
  unfold dalenInv
  rw [Nat.cast_add]
  exact key

private lemma neg_one_pow_eq_of_mod_two_eq {m n : ℕ} (h : m % 2 = n % 2) :
    (-1 : ℤ) ^ m = (-1 : ℤ) ^ n := by
  have hm : m = 2 * (m / 2) + m % 2 := by omega
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  conv_lhs => rw [hm]
  conv_rhs => rw [hn]
  rw [h, pow_add, pow_add, pow_mul, pow_mul]
  simp

/-- **Headline 5 (`stickelberger_dalen_moebius_zmod2`).**  For every squarefree
`F ∈ (ZMod 2)[X]`, `μ(F) = (-1)^{deg F} · (-1)^{dalenInv F}`. -/
theorem stickelberger_dalen_moebius_zmod2 (F : (ZMod 2)[X]) (hF : Squarefree F) :
    muZMod2 F = (-1 : ℤ) ^ F.natDegree * (-1 : ℤ) ^ (dalenInv F).val := by
  have hF0 : F ≠ 0 := hF.ne_zero
  have hcard : (UniqueFactorizationMonoid.factors F).card =
      (UniqueFactorizationMonoid.normalizedFactors F).card := by
    rw [UniqueFactorizationMonoid.normalizedFactors, Multiset.card_map]
  have hval : (dalenInv F).val =
      (F.natDegree + (UniqueFactorizationMonoid.normalizedFactors F).card) % 2 := by
    rw [dalenInv_eq_natDegree_add_card F hF0, ZMod.val_natCast]
  have hpar : (UniqueFactorizationMonoid.normalizedFactors F).card % 2 =
      (F.natDegree + (dalenInv F).val) % 2 := by
    rw [hval]
    omega
  unfold muZMod2
  rw [hF.moebius_eq, hcard, ← pow_add]
  exact neg_one_pow_eq_of_mod_two_eq hpar

set_option linter.unusedVariables false in
/-- The monic-squarefree specialization of `stickelberger_dalen_moebius_zmod2`. -/
theorem stickelberger_dalen_moebius_zmod2_monic (F : (ZMod 2)[X]) (hF : Squarefree F)
    (hmon : F.Monic) :
    muZMod2 F = (-1 : ℤ) ^ F.natDegree * (-1 : ℤ) ^ (dalenInv F).val :=
  stickelberger_dalen_moebius_zmod2 F hF

/-- Sanity check: `μ` vanishes off the squarefree locus. -/
theorem muZMod2_of_not_squarefree (F : (ZMod 2)[X]) (hF : ¬ Squarefree F) : muZMod2 F = 0 := by
  unfold muZMod2
  exact UniqueFactorizationMonoid.moebius_of_not_squarefree hF

end Char2Chowla.Part6
