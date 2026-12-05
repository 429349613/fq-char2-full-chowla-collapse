import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 13: Unconditional Stickelberger--Swan--Dalén mod-8 discriminant theorem over `ℤ[X]`

This module is standalone: it imports only `Mathlib` modules.
-/

namespace Char2Chowla.Part13

open Polynomial Matrix

/-! ## 0. Basic definitions -/

/-- The signed discriminant `(-1)^{n(n-1)/2} Res(F, F')` over an arbitrary commutative ring. -/
noncomputable def signedDiscAux {R : Type*} [CommRing R] (F : R[X]) : R :=
  if F.natDegree = 0 then 1
  else (-1 : R) ^ (F.natDegree * (F.natDegree - 1) / 2) *
    Polynomial.resultant F (Polynomial.derivative F) F.natDegree
      (Polynomial.derivative F).natDegree

/-- The signed discriminant of an integer polynomial. -/
noncomputable def signedDisc (F : ℤ[X]) : ℤ := signedDiscAux F

/-- The Vieta vector of a polynomial of nominal degree `n`. -/
def vietaVecAux {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) : Fin n → R :=
  fun i => (-1 : R) ^ ((i : ℕ) + 1) * F.coeff (n - 1 - (i : ℕ))

/-- The Vieta vector of a polynomial. -/
def vietaVec {R : Type*} [CommRing R] (F : R[X]) : Fin F.natDegree → R :=
  vietaVecAux F F.natDegree

/-- The Dalén invariant: the parity of the number of even-degree normalized irreducible
factors of a polynomial over `ℤ/2`. -/
noncomputable def dalenInv (f : (ZMod 2)[X]) : ZMod 2 :=
  ((UniqueFactorizationMonoid.factors f).filter (fun P => P.natDegree % 2 = 0)).card

/-! ## 1. The universal Vandermonde symmetric split -/

/-- The Vandermonde monomial attached to a permutation. -/
noncomputable def vanderTerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : MvPolynomial (Fin n) ℤ :=
  ∏ i : Fin n, MvPolynomial.X (σ i) ^ (i : ℕ)

/-- The sum of Vandermonde monomials over a permutation property. -/
noncomputable def vanderSum (n : ℕ) (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    MvPolynomial (Fin n) ℤ :=
  ∑ σ ∈ Finset.univ.filter P, vanderTerm n σ

/-- The even part of the Vandermonde determinant expansion. -/
noncomputable def vanderEven (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  vanderSum n (fun σ => Equiv.Perm.sign σ = 1)

/-- The odd part of the Vandermonde determinant expansion. -/
noncomputable def vanderOdd (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  vanderSum n (fun σ => Equiv.Perm.sign σ = -1)

theorem rename_vanderTerm (n : ℕ) (τ σ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (vanderTerm n σ) = vanderTerm n (τ * σ) := by
  simp [vanderTerm, map_prod, MvPolynomial.rename_X]

theorem rename_vanderSum (n : ℕ) (τ : Equiv.Perm (Fin n))
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P] :
    MvPolynomial.rename τ (vanderSum n P) = vanderSum n (fun σ => P (τ⁻¹ * σ)) := by
  unfold vanderSum
  rw [map_sum]
  refine Finset.sum_bij (fun σ _ => τ * σ) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simpa using hσ
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ' hσ'
    refine ⟨τ⁻¹ * σ', ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ' ⊢
    simpa using hσ'
  · intro σ _
    exact rename_vanderTerm n τ σ

theorem rename_vanderEven (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (vanderEven n) =
      if Equiv.Perm.sign τ = 1 then vanderEven n else vanderOdd n := by
  unfold vanderEven
  rw [rename_vanderSum]
  split_ifs with h
  · congr 1; ext σ
    simp [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  · have h' : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
      · exact absurd h1 h
      · exact h1
    congr 1; ext σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simp [h', hσ, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]

theorem rename_vanderOdd (n : ℕ) (τ : Equiv.Perm (Fin n)) :
    MvPolynomial.rename τ (vanderOdd n) =
      if Equiv.Perm.sign τ = 1 then vanderOdd n else vanderEven n := by
  unfold vanderOdd
  rw [rename_vanderSum]
  split_ifs with h
  · congr 1; ext σ
    simp [h, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
  · have h' : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1
      · exact absurd h1 h
      · exact h1
    congr 1; ext σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
      simp [h', hσ, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]

theorem isSymmetric_vanderEven_add_vanderOdd (n : ℕ) :
    (vanderEven n + vanderOdd n).IsSymmetric := by
  intro τ
  rw [map_add, rename_vanderEven, rename_vanderOdd]
  split_ifs with h
  · rfl
  · ring

theorem isSymmetric_vanderEven_mul_vanderOdd (n : ℕ) :
    (vanderEven n * vanderOdd n).IsSymmetric := by
  intro τ
  rw [map_mul, rename_vanderEven, rename_vanderOdd]
  split_ifs with h
  · rfl
  · ring

/-- **Step 1.**  The universal Vandermonde symmetric split: there are integer polynomials
`S_n, P_n` in the elementary symmetric functions representing `vanderEven n + vanderOdd n`
and `vanderEven n * vanderOdd n`, and the Vandermonde determinant squared is
`S_n ^ 2 - 4 P_n`. -/
theorem vander_split_symm_poly (n : ℕ) :
    ∃ (S P : MvPolynomial (Fin n) ℤ),
      (MvPolynomial.esymmAlgHom (Fin n) ℤ n S).val = vanderEven n + vanderOdd n ∧
      (MvPolynomial.esymmAlgHom (Fin n) ℤ n P).val = vanderEven n * vanderOdd n ∧
      (vanderEven n - vanderOdd n) ^ 2 =
        (vanderEven n + vanderOdd n) ^ 2 - 4 * (vanderEven n * vanderOdd n) := by
  let e := MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)
  refine ⟨e.symm ⟨vanderEven n + vanderOdd n, isSymmetric_vanderEven_add_vanderOdd n⟩,
    e.symm ⟨vanderEven n * vanderOdd n, isSymmetric_vanderEven_mul_vanderOdd n⟩, ?_, ?_, ?_⟩
  · exact congrArg Subtype.val (AlgEquiv.apply_symm_apply e _)
  · exact congrArg Subtype.val (AlgEquiv.apply_symm_apply e _)
  · ring

/-! ## 2. Evaluation of the Vandermonde split and the split-polynomial discriminant -/

private theorem aeval_vanderTerm {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    MvPolynomial.aeval v (vanderTerm n σ) = ∏ i : Fin n, v (σ i) ^ (i : ℕ) := by
  unfold vanderTerm
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, MvPolynomial.aeval_X]

theorem eval_vanderEven_sub_vanderOdd {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    MvPolynomial.aeval v (vanderEven n - vanderOdd n) = (Matrix.vandermonde v).det := by
  rw [Matrix.det_apply]
  simp only [Matrix.vandermonde_apply]
  have hE : MvPolynomial.aeval v (vanderEven n) =
      ∑ σ ∈ Finset.univ.filter (fun σ => Equiv.Perm.sign σ = 1),
        ∏ i : Fin n, v (σ i) ^ (i : ℕ) := by
    unfold vanderEven vanderSum
    rw [map_sum]
    exact Finset.sum_congr rfl fun σ _ => aeval_vanderTerm v σ
  have hO : MvPolynomial.aeval v (vanderOdd n) =
      ∑ σ ∈ Finset.univ.filter (fun σ => Equiv.Perm.sign σ = -1),
        ∏ i : Fin n, v (σ i) ^ (i : ℕ) := by
    unfold vanderOdd vanderSum
    rw [map_sum]
    exact Finset.sum_congr rfl fun σ _ => aeval_vanderTerm v σ
  rw [map_sub, hE, hO]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, ite_eq_left rfl, ite_eq_right (by decide : ¬((1 : ℤˣ) = -1)), one_smul, sub_zero]
  · rw [h, ite_eq_right (by decide : ¬((-1 : ℤˣ) = 1)), ite_eq_left rfl]
    simp [Units.smul_def]

theorem eval_vanderEven_sub_vanderOdd_eq_prod {R : Type*} [CommRing R] (n : ℕ) (v : Fin n → R) :
    MvPolynomial.aeval v (vanderEven n - vanderOdd n) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  rw [eval_vanderEven_sub_vanderOdd, Matrix.det_vandermonde]

private theorem prod_Iio_eq_prod_Ioi {R : Type*} [CommMonoid R] {n : ℕ}
    (f : Fin n → Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i := by
  rw [Finset.prod_sigma' Finset.univ (fun i : Fin n => Finset.Iio i) f,
      Finset.prod_sigma' Finset.univ (fun i : Fin n => Finset.Ioi i) (fun i j => f j i)]
  refine Finset.prod_bij (fun p _ => (⟨p.2, p.1⟩ : Σ _ : Fin n, Fin n)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
    exact hp
  · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp h
    have h2' : i₁ = i₂ := eq_of_heq h2
    cases h1; cases h2'; rfl
  · rintro ⟨i, j⟩ hp
    refine ⟨⟨j, i⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, Finset.mem_Ioi, true_and] at hp ⊢
    exact hp
  · rintro ⟨i, j⟩ _; rfl

private theorem prod_erase_sub {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (v i - v j) =
      (-1 : R) ^ (n * (n - 1) / 2) * (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by
  have hsplit : ∀ i : Fin n, ∏ j ∈ Finset.univ.erase i, (v i - v j) =
      (∏ j ∈ Finset.Iio i, (v i - v j)) * (∏ j ∈ Finset.Ioi i, (v i - v j)) := by
    intro i
    have h : (Finset.univ : Finset (Fin n)).erase i = Finset.Iio i ∪ Finset.Ioi i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi]
      exact ne_iff_lt_or_gt
    have hd : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_irrefl j (lt_trans (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2))
    rw [h, Finset.prod_union hd]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  have hA : ∏ i : Fin n, ∏ j ∈ Finset.Iio i, (v i - v j) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) :=
    prod_Iio_eq_prod_Ioi (fun i j => v i - v j)
  have hB : ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) =
      (-1 : R) ^ (n * (n - 1) / 2) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
    have hneg : ∀ i : Fin n, ∏ j ∈ Finset.Ioi i, (v i - v j) =
        (∏ _j ∈ Finset.Ioi i, (-1 : R)) * ∏ j ∈ Finset.Ioi i, (v j - v i) := by
      intro i
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      ring
    simp_rw [hneg, Finset.prod_mul_distrib]
    have hc : ∏ i : Fin n, ∏ _j ∈ Finset.Ioi i, (-1 : R) = (-1 : R) ^ (n * (n - 1) / 2) := by
      simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum, Fin.card_Ioi]
      rw [Fin.sum_univ_eq_sum_range (fun k => n - 1 - k) n,
        Finset.sum_range_reflect (fun k => k) n, Finset.sum_range_id]
    rw [hc]
  rw [hA, hB]
  ring

private theorem eval_derivative_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin n → R) (k : Fin n) :
    (Polynomial.derivative (∏ i : Fin n, (X - C (v i)))).eval (v k) =
      ∏ j ∈ Finset.univ.erase k, (v k - v j) := by
  have hterm : ∀ a : Fin n,
      ((∏ b ∈ Finset.univ.erase a, (X - C (v b))) * derivative (X - C (v a))).eval (v k) =
        ∏ b ∈ Finset.univ.erase a, (v k - v b) := by
    intro a
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hd : (derivative (X - C (v a))).eval (v k) = 1 := by
      simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    rw [hd, mul_one]
    refine Finset.prod_congr rfl fun b _ => by simp
  rw [Polynomial.derivative_prod_finset]
  have hsum : (∑ a : Fin n, (∏ b ∈ Finset.univ.erase a, (X - C (v b))) *
      derivative (X - C (v a))).eval (v k) =
      ∑ a : Fin n, ∏ b ∈ Finset.univ.erase a, (v k - v b) :=
    (map_sum (Polynomial.evalRingHom (v k)) _ _).trans
      (Finset.sum_congr rfl fun a _ => hterm a)
  rw [hsum]
  refine Finset.sum_eq_single k ?_ ?_
  · intro a _ hak
    have hmem : k ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hak.symm, Finset.mem_univ k⟩
    exact Finset.prod_eq_zero hmem (sub_self _)
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private theorem monic_prod_X_sub_C {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    (∏ i : Fin n, (X - C (v i))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (v i)

private theorem natDegree_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (v : Fin n → R) : (∏ i : Fin n, (X - C (v i))).natDegree = n := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (v i)]
  simp

/-- **The discriminant of a split polynomial.**  For any `v : Fin n → R`, the signed
discriminant of `∏ i, (X - C (v i))` is the square of the Vandermonde product. -/
theorem signedDiscAux_prod_X_sub_C {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (v : Fin n → R) :
    signedDiscAux (∏ i : Fin n, (X - C (v i))) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by
  set F : R[X] := ∏ i : Fin n, (X - C (v i))
  have hdeg : F.natDegree = n := natDegree_prod_X_sub_C v
  have hres : Polynomial.resultant F (Polynomial.derivative F) F.natDegree
      (Polynomial.derivative F).natDegree =
      ∏ i : Fin n, (Polynomial.derivative F).eval (v i) := by
    have h := Polynomial.resultant_prod_left Finset.univ (fun i : Fin n => X - C (v i))
      (Polynomial.derivative F) (Polynomial.derivative F).natDegree
      (by simp [Polynomial.leadingCoeff_X_sub_C]) le_rfl
    have hF : (∏ i ∈ (Finset.univ : Finset (Fin n)), (X - C (v i))) = F := rfl
    rw [hF] at h
    rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left, le_rfl]
  unfold signedDiscAux
  by_cases hn : F.natDegree = 0
  · rw [ite_eq_left hn]
    have hn0 : n = 0 := hdeg.symm.trans hn
    subst hn0
    rw [Finset.univ_eq_empty, Finset.prod_empty, one_pow]
  · rw [ite_eq_right hn, hres, hdeg]
    have h2 : ∏ i : Fin n, (Polynomial.derivative F).eval (v i) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (v i - v j) :=
      Finset.prod_congr rfl fun i _ => eval_derivative_prod_X_sub_C v i
    rw [h2, prod_erase_sub v]
    have hsign : (-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    calc (-1 : R) ^ (n * (n - 1) / 2) * ((-1 : R) ^ (n * (n - 1) / 2) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2)
        = ((-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2)) *
          (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by ring
      _ = (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)) ^ 2 := by rw [hsign, one_mul]

/-! ## 3. The `S ^ 2 - 4 P` formula for a general monic integer polynomial -/

/-- The universal polynomial in the elementary symmetric functions representing
`vanderEven n + vanderOdd n`. -/
noncomputable def symmS (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  Classical.choose (vander_split_symm_poly n)

/-- The universal polynomial in the elementary symmetric functions representing
`vanderEven n * vanderOdd n`. -/
noncomputable def symmP (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  Classical.choose (Classical.choose_spec (vander_split_symm_poly n))

theorem symmS_spec (n : ℕ) :
    (MvPolynomial.esymmAlgHom (Fin n) ℤ n (symmS n)).val = vanderEven n + vanderOdd n :=
  (Classical.choose_spec (Classical.choose_spec (vander_split_symm_poly n))).1

theorem symmP_spec (n : ℕ) :
    (MvPolynomial.esymmAlgHom (Fin n) ℤ n (symmP n)).val = vanderEven n * vanderOdd n :=
  (Classical.choose_spec (Classical.choose_spec (vander_split_symm_poly n))).2.1

theorem vander_split_sq (n : ℕ) :
    (vanderEven n - vanderOdd n) ^ 2 =
      (vanderEven n + vanderOdd n) ^ 2 - 4 * (vanderEven n * vanderOdd n) :=
  (Classical.choose_spec (Classical.choose_spec (vander_split_symm_poly n))).2.2

private theorem exists_fin_of_multiset {α : Type*} {n : ℕ} (s : Multiset α) (hs : s.card = n) :
    ∃ v : Fin n → α, s = Multiset.ofList (List.ofFn v) := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep s
  have hl' : Multiset.ofList l = s := hl
  have hlen : l.length = n := by
    have h1 : (Multiset.ofList l).card = n := by rw [hl']; exact hs
    rwa [Multiset.coe_card] at h1
  obtain rfl : n = l.length := hlen.symm
  exact ⟨l.get, by rw [← hl', List.ofFn_get]⟩

private theorem prod_map_ofFn {α β : Type*} [CommMonoid β] {n : ℕ} (v : Fin n → α) (f : α → β) :
    ((Multiset.ofList (List.ofFn v)).map f).prod = ∏ i : Fin n, f (v i) := by
  rw [Multiset.map_coe, Multiset.prod_coe, List.ofFn_eq_map, List.map_map, ← List.ofFn_eq_map,
    List.prod_ofFn]
  rfl

private theorem natDegree_map_of_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {F : R[X]} (hF : F.Monic) : (F.map φ).natDegree = F.natDegree := by
  apply le_antisymm
  · exact Polynomial.natDegree_map_le
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hF.leadingCoeff, map_one]
    exact one_ne_zero

private theorem map_signedDiscAux {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (hinj : Function.Injective φ) (F : R[X]) :
    φ (signedDiscAux F) = signedDiscAux (F.map φ) := by
  unfold signedDiscAux
  rw [Polynomial.natDegree_map_eq_of_injective hinj F, Polynomial.derivative_map,
    Polynomial.natDegree_map_eq_of_injective hinj (Polynomial.derivative F)]
  by_cases h : F.natDegree = 0
  · rw [ite_eq_left h, ite_eq_left h, map_one]
  · rw [ite_eq_right h, ite_eq_right h, Polynomial.resultant_map_map, map_mul, map_pow, map_neg,
      map_one]

private theorem aeval_aeval {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → R)
    (g : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval v (MvPolynomial.aeval g p) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval v (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]

private theorem aeval_algebraMap {n : ℕ} {R : Type*} [CommRing R] (w : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun i => algebraMap ℤ R (w i)) p =
      algebraMap ℤ R (MvPolynomial.aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]

private theorem aeval_eq_eval_int {n : ℕ} (w : Fin n → ℤ) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval w p = MvPolynomial.eval w p := rfl

private theorem map_sq_sub_four_mul {R : Type*} [CommRing R] (φ : ℤ →+* R) (a b : ℤ) :
    (φ a) ^ 2 - 4 * (φ b) = φ (a ^ 2 - 4 * b) := by
  rw [map_sub, map_pow, map_mul, map_ofNat]

private theorem aeval_esymm_eq_vieta {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (i : Fin n) :
    MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1)) =
      (-1 : R) ^ ((i : ℕ) + 1) * (∏ j : Fin n, (X - C (v j))).coeff (n - 1 - (i : ℕ)) := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  have hcard : Multiset.card (Finset.univ.val.map v) = n := by simp
  have hk : n - 1 - (i : ℕ) ≤ Multiset.card (Finset.univ.val.map v) := by
    rw [hcard]; omega
  have h := Multiset.prod_X_sub_C_coeff (Finset.univ.val.map v) hk
  rw [hcard] at h
  have hsub : n - (n - 1 - (i : ℕ)) = (i : ℕ) + 1 := by omega
  rw [hsub] at h
  have hprod : ((Finset.univ.val.map v).map (fun t => X - C t)).prod =
      ∏ j : Fin n, (X - C (v j)) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [hprod] at h
  have hsign : (-1 : R) ^ ((i : ℕ) + 1) * (-1 : R) ^ ((i : ℕ) + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have h2 := congrArg (fun x => (-1 : R) ^ ((i : ℕ) + 1) * x) h
  rw [← mul_assoc, hsign, one_mul] at h2
  exact h2.symm

private theorem aeval_vander_split {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (A B : R) (hA : MvPolynomial.aeval v (vanderEven n + vanderOdd n) = A)
    (hB : MvPolynomial.aeval v (vanderEven n * vanderOdd n) = B) :
    (MvPolynomial.aeval v (vanderEven n - vanderOdd n)) ^ 2 = A ^ 2 - 4 * B := by
  rw [← map_pow, vander_split_sq n, map_sub, map_pow, map_mul, map_ofNat, hA, hB]

/-- **Step 2.**  For every monic `F : ℤ[X]`, the signed discriminant is
`S ^ 2 - 4 P` where `S, P` are the universal symmetric polynomials evaluated at the Vieta
vector of `F`. -/
theorem signedDisc_eq_sq_sub_four_mul {F : ℤ[X]} (hF : F.Monic) :
    signedDisc F = (MvPolynomial.eval (vietaVec F) (symmS F.natDegree)) ^ 2 -
      4 * (MvPolynomial.eval (vietaVec F) (symmP F.natDegree)) := by
  set n := F.natDegree
  let FQ : ℚ[X] := F.map (algebraMap ℤ ℚ)
  let L := FQ.SplittingField
  let FL : L[X] := FQ.map (algebraMap ℚ L)
  have hFLsplit : FL.Splits := Polynomial.SplittingField.splits FQ
  have hFLmonic : FL.Monic := (hF.map (algebraMap ℤ ℚ)).map (algebraMap ℚ L)
  have hFLdeg : FL.natDegree = n := by
    rw [natDegree_map_of_monic (algebraMap ℚ L) (hF.map (algebraMap ℤ ℚ)),
        natDegree_map_of_monic (algebraMap ℤ ℚ) hF]
  have hcard : FL.roots.card = n := by
    rw [← hFLsplit.natDegree_eq_card_roots, hFLdeg]
  obtain ⟨v, hv⟩ := exists_fin_of_multiset FL.roots hcard
  have hFLprod : FL = ∏ i : Fin n, (X - C (v i)) := by
    have h1 : FL = (FL.roots.map (fun a => X - C a)).prod := by
      have h2 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        hFLsplit.natDegree_eq_card_roots.symm
      rw [hFLmonic.leadingCoeff, map_one, one_mul] at h2
      exact h2.symm
    rw [h1, hv]
    exact prod_map_ofFn v (fun a => X - C a)
  have hcomp : (algebraMap ℚ L).comp (algebraMap ℤ ℚ) = algebraMap ℤ L := RingHom.ext fun _ => rfl
  have hmap : F.map (algebraMap ℤ L) = FL := by
    rw [← hcomp]
    exact (Polynomial.map_map (algebraMap ℤ ℚ) (algebraMap ℚ L) F).symm
  have hinjL : Function.Injective (algebraMap ℤ L) := by
    intro a b h
    have h' : (a : L) = (b : L) := by
      have ha : algebraMap ℤ L a = (a : L) := rfl
      have hb : algebraMap ℤ L b = (b : L) := rfl
      rw [← ha, ← hb]; exact h
    exact Int.cast_injective h'
  have ha : algebraMap ℤ L (signedDisc F) = signedDiscAux FL := by
    unfold signedDisc
    rw [map_signedDiscAux (algebraMap ℤ L) hinjL F, hmap]
  have hb : signedDiscAux FL = (MvPolynomial.aeval v (vanderEven n - vanderOdd n)) ^ 2 := by
    rw [hFLprod, signedDiscAux_prod_X_sub_C v]
    exact congrArg (· ^ 2) (eval_vanderEven_sub_vanderOdd_eq_prod n v).symm
  have hvieta : (fun i : Fin n =>
        MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) =
      (fun i : Fin n => algebraMap ℤ L (vietaVec F i)) := by
    ext i
    have h1 : MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1)) =
        (-1 : L) ^ ((i : ℕ) + 1) * (∏ j : Fin n, (X - C (v j))).coeff (n - 1 - (i : ℕ)) :=
      aeval_esymm_eq_vieta v i
    have hcoeff : (∏ j : Fin n, (X - C (v j))).coeff (n - 1 - (i : ℕ)) =
        algebraMap ℤ L (F.coeff (n - 1 - (i : ℕ))) := by
      rw [← hFLprod, ← hmap]
      exact Polynomial.coeff_map (algebraMap ℤ L) (n - 1 - (i : ℕ))
    have h3 : (-1 : L) ^ ((i : ℕ) + 1) * algebraMap ℤ L (F.coeff (n - 1 - (i : ℕ))) =
        algebraMap ℤ L (vietaVec F i) := by
      change (-1 : L) ^ ((i : ℕ) + 1) * algebraMap ℤ L (F.coeff (n - 1 - (i : ℕ))) =
        algebraMap ℤ L ((-1 : ℤ) ^ ((i : ℕ) + 1) * F.coeff (n - 1 - (i : ℕ)))
      rw [map_mul, map_pow, map_neg, map_one]
    have h2 : (-1 : L) ^ ((i : ℕ) + 1) * (∏ j : Fin n, (X - C (v j))).coeff (n - 1 - (i : ℕ)) =
        (-1 : L) ^ ((i : ℕ) + 1) * algebraMap ℤ L (F.coeff (n - 1 - (i : ℕ))) := by
      rw [hcoeff]
    exact h1.trans (h2.trans h3)
  have hc : MvPolynomial.aeval v (vanderEven n + vanderOdd n) =
      algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmS n)) := by
    have hS : vanderEven n + vanderOdd n =
        MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))
          (symmS n) := by
      rw [← symmS_spec n, MvPolynomial.esymmAlgHom_apply]
    have hS2 : MvPolynomial.aeval v
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))
          (symmS n)) =
        MvPolynomial.aeval (fun i : Fin n =>
          MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) (symmS n) :=
      aeval_aeval v _ _
    have hfin : MvPolynomial.aeval (fun i : Fin n => algebraMap ℤ L (vietaVec F i)) (symmS n) =
        algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmS n)) := by
      have h := aeval_algebraMap (R := L) (vietaVec F) (symmS n)
      rw [aeval_eq_eval_int] at h
      exact h
    rw [hS, hS2, hvieta]
    exact hfin
  have hd : MvPolynomial.aeval v (vanderEven n * vanderOdd n) =
      algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmP n)) := by
    have hP : vanderEven n * vanderOdd n =
        MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))
          (symmP n) := by
      rw [← symmP_spec n, MvPolynomial.esymmAlgHom_apply]
    have hP2 : MvPolynomial.aeval v
        (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))
          (symmP n)) =
        MvPolynomial.aeval (fun i : Fin n =>
          MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))) (symmP n) :=
      aeval_aeval v _ _
    have hfin : MvPolynomial.aeval (fun i : Fin n => algebraMap ℤ L (vietaVec F i)) (symmP n) =
        algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmP n)) := by
      have h := aeval_algebraMap (R := L) (vietaVec F) (symmP n)
      rw [aeval_eq_eval_int] at h
      exact h
    rw [hP, hP2, hvieta]
    exact hfin
  have hsplit : (MvPolynomial.aeval v (vanderEven n - vanderOdd n)) ^ 2 =
      (algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmS n))) ^ 2 -
        4 * (algebraMap ℤ L (MvPolynomial.eval (vietaVec F) (symmP n))) :=
    aeval_vander_split v _ _ hc hd
  apply hinjL
  rw [ha, hb, hsplit, map_sq_sub_four_mul (R := L) (algebraMap ℤ L)]

private theorem signedDisc_eq_sq_sub_four_mul_aux {F : ℤ[X]} (hF : F.Monic) {n : ℕ}
    (hn : F.natDegree = n) :
    signedDisc F = (MvPolynomial.eval (vietaVecAux F n) (symmS n)) ^ 2 -
      4 * (MvPolynomial.eval (vietaVecAux F n) (symmP n)) := by
  subst hn
  exact signedDisc_eq_sq_sub_four_mul hF

/-! ## 4. Universal lift-invariance modulo 8 -/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem natDegree_derivative_of_monic {F : ℤ[X]} (hF : F.Monic) (hn : 1 ≤ F.natDegree) :
    (Polynomial.derivative F).natDegree = F.natDegree - 1 := by
  apply le_antisymm (Polynomial.natDegree_derivative_le F)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, Polynomial.coeff_natDegree,
    hF.leadingCoeff, one_mul]
  omega

private theorem map_eval_mv {n : ℕ} {R : Type*} [CommRing R] (v : Fin n → ℤ)
    (p : MvPolynomial (Fin n) ℤ) :
    algebraMap ℤ R (MvPolynomial.eval v p) =
      MvPolynomial.aeval (fun i => algebraMap ℤ R (v i)) p := by
  rw [← aeval_eq_eval_int v p]
  exact (aeval_algebraMap (R := R) v p).symm

private theorem signedDiscAux_cast_zmod2 {F : ℤ[X]} (hF : F.Monic) (hn : 1 ≤ F.natDegree) :
    ((signedDiscAux F : ℤ) : ZMod 2) =
      Polynomial.resultant (F.map (Int.castRingHom (ZMod 2)))
        (Polynomial.derivative (F.map (Int.castRingHom (ZMod 2)))) F.natDegree (F.natDegree - 1) := by
  have hdeg : (Polynomial.derivative F).natDegree = F.natDegree - 1 :=
    natDegree_derivative_of_monic hF hn
  have h1 : signedDiscAux F = (-1 : ℤ) ^ (F.natDegree * (F.natDegree - 1) / 2) *
      Polynomial.resultant F (Polynomial.derivative F) F.natDegree (F.natDegree - 1) := by
    unfold signedDiscAux
    rw [ite_eq_right (by intro h; omega : F.natDegree ≠ 0), hdeg]
  have hres : ((Polynomial.resultant F (Polynomial.derivative F) F.natDegree (F.natDegree - 1) : ℤ) :
      ZMod 2) =
      Polynomial.resultant (F.map (Int.castRingHom (ZMod 2)))
        ((Polynomial.derivative F).map (Int.castRingHom (ZMod 2))) F.natDegree (F.natDegree - 1) := by
    change (Int.castRingHom (ZMod 2))
      (Polynomial.resultant F (Polynomial.derivative F) F.natDegree (F.natDegree - 1)) = _
    rw [Polynomial.resultant_map_map]
  rw [h1, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, hres, ← Polynomial.derivative_map]
  have h2 : (-1 : ZMod 2) = 1 := by decide
  rw [h2, one_pow, one_mul]

/-- **Oddness of the signed discriminant.**  If the mod-2 reduction of a monic `F` is
squarefree, then `signedDisc F` is odd. -/
theorem odd_signedDisc_of_squarefree_mod2 {F : ℤ[X]} (hF : F.Monic)
    (hsq : Squarefree (F.map (Int.castRingHom (ZMod 2)))) : Odd (signedDisc F) := by
  by_cases hn0 : F.natDegree = 0
  · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF hn0
    unfold signedDisc signedDiscAux
    rw [hF1]
    simp
  · have hn : 1 ≤ F.natDegree := by omega
    let f : (ZMod 2)[X] := F.map (Int.castRingHom (ZMod 2))
    have hcop : IsCoprime f (Polynomial.derivative f) :=
      (PerfectField.separable_iff_squarefree).mpr hsq
    have hne : Polynomial.resultant f (Polynomial.derivative f) ≠ 0 :=
      Polynomial.resultant_ne_zero f (Polynomial.derivative f) hcop
    have hdegf : f.natDegree = F.natDegree := natDegree_map_of_monic _ hF
    have hdle : (Polynomial.derivative f).natDegree ≤ F.natDegree - 1 := by
      have := Polynomial.natDegree_derivative_le f
      omega
    have hne2 : Polynomial.resultant f (Polynomial.derivative f) F.natDegree
        (F.natDegree - 1) ≠ 0 := by
      have hk : F.natDegree - 1 = (Polynomial.derivative f).natDegree +
          (F.natDegree - 1 - (Polynomial.derivative f).natDegree) := by omega
      rw [hk, Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl]
      have hlc : f.coeff F.natDegree = 1 := by
        rw [← hdegf, Polynomial.coeff_natDegree]
        exact (hF.map (Int.castRingHom (ZMod 2))).leadingCoeff
      rw [hlc, one_pow, one_mul, ← hdegf]
      exact hne
    have hcast : ((signedDisc F : ℤ) : ZMod 2) =
        Polynomial.resultant f (Polynomial.derivative f) F.natDegree (F.natDegree - 1) :=
      signedDiscAux_cast_zmod2 hF hn
    have hone : ((signedDisc F : ℤ) : ZMod 2) = 1 := by
      rw [hcast]
      have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h2 _ hne2
    have hmod : signedDisc F ≡ 1 [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hone
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
    exact ⟨-k, by omega⟩

/-- **Step 3.**  Universal lift-invariance modulo `8`: two monic integer polynomials of the
same degree with the same squarefree mod-2 reduction have the same signed discriminant
modulo `8`. -/
theorem signedDisc_mod8_lift_invariant {F₁ F₂ : ℤ[X]} (hF₁ : F₁.Monic) (hF₂ : F₂.Monic)
    (hdeg : F₁.natDegree = F₂.natDegree)
    (hmod : F₁.map (Int.castRingHom (ZMod 2)) = F₂.map (Int.castRingHom (ZMod 2)))
    (hsq : Squarefree (F₁.map (Int.castRingHom (ZMod 2)))) :
    (signedDisc F₁ : ZMod 8) = (signedDisc F₂ : ZMod 8) := by
  set n := F₁.natDegree
  have hd1 : signedDisc F₁ = (MvPolynomial.eval (vietaVecAux F₁ n) (symmS n)) ^ 2 -
      4 * (MvPolynomial.eval (vietaVecAux F₁ n) (symmP n)) :=
    signedDisc_eq_sq_sub_four_mul_aux hF₁ rfl
  have hd2 : signedDisc F₂ = (MvPolynomial.eval (vietaVecAux F₂ n) (symmS n)) ^ 2 -
      4 * (MvPolynomial.eval (vietaVecAux F₂ n) (symmP n)) :=
    signedDisc_eq_sq_sub_four_mul_aux hF₂ hdeg.symm
  set S₁ := MvPolynomial.eval (vietaVecAux F₁ n) (symmS n)
  set Q₁ := MvPolynomial.eval (vietaVecAux F₁ n) (symmP n)
  set S₂ := MvPolynomial.eval (vietaVecAux F₂ n) (symmS n)
  set Q₂ := MvPolynomial.eval (vietaVecAux F₂ n) (symmP n)
  have hvv : (fun i : Fin n => algebraMap ℤ (ZMod 2) (vietaVecAux F₁ n i)) =
      (fun i : Fin n => algebraMap ℤ (ZMod 2) (vietaVecAux F₂ n i)) := by
    ext i
    simp only [vietaVecAux, map_mul, map_pow, map_neg, map_one]
    congr 1
    have hc := congrArg (fun G : (ZMod 2)[X] => G.coeff (n - 1 - (i : ℕ))) hmod
    simp only [Polynomial.coeff_map] at hc
    exact hc
  have hS : algebraMap ℤ (ZMod 2) S₁ = algebraMap ℤ (ZMod 2) S₂ := by
    rw [map_eval_mv, map_eval_mv, hvv]
  have hQ : algebraMap ℤ (ZMod 2) Q₁ = algebraMap ℤ (ZMod 2) Q₂ := by
    rw [map_eval_mv, map_eval_mv, hvv]
  have hSmod : S₁ ≡ S₂ [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hS
  have hQmod : Q₁ ≡ Q₂ [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hQ
  have hOdd1 : Odd (signedDisc F₁) := odd_signedDisc_of_squarefree_mod2 hF₁ hsq
  have hS1odd : Odd S₁ := by
    obtain ⟨d, hd⟩ := hOdd1
    have hcast : ((signedDisc F₁ : ℤ) : ZMod 2) = ((S₁ : ℤ) : ZMod 2) ^ 2 := by
      rw [hd1]
      push_cast
      have h4 : (4 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul, sub_zero]
    have h1 : ((signedDisc F₁ : ℤ) : ZMod 2) = 1 := by
      have h2 : (signedDisc F₁ : ℤ) = 2 * d + 1 := hd
      rw [h2]
      push_cast
      have h22 : (2 : ZMod 2) = 0 := by decide
      rw [h22, zero_mul, zero_add]
    have hsq1 : ((S₁ : ℤ) : ZMod 2) ^ 2 = 1 := by rw [← hcast, h1]
    have h3 : ∀ x : ZMod 2, x ^ 2 = 1 → x = 1 := by decide
    have h4 : ((S₁ : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
      rw [h3 _ hsq1]
      decide
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp h4)
    exact ⟨-k, by omega⟩
  have hS2odd : Odd S₂ := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hSmod
    obtain ⟨d, hd⟩ := hS1odd
    exact ⟨d + k, by omega⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, S₁ - S₂ = 2 * a := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hSmod
    exact ⟨-k, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, S₁ + S₂ = 2 * b := by
    obtain ⟨d, hd⟩ := hS1odd
    obtain ⟨e, he⟩ := hS2odd
    exact ⟨d + e + 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, a * b = 2 * c := by
    have hab : a + b = S₁ := by omega
    obtain ⟨d, hd⟩ := hS1odd
    rcases Int.even_or_odd a with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨u * b, by rw [hu]; ring⟩
    · have hb2 : b = 2 * (d - u) := by omega
      exact ⟨(2 * u + 1) * (d - u), by rw [hu, hb2]; ring⟩
  have h8S : (8 : ℤ) ∣ S₁ ^ 2 - S₂ ^ 2 := by
    refine ⟨c, ?_⟩
    calc S₁ ^ 2 - S₂ ^ 2 = (S₁ - S₂) * (S₁ + S₂) := by ring
      _ = (2 * a) * (2 * b) := by rw [ha, hb]
      _ = 4 * (a * b) := by ring
      _ = 4 * (2 * c) := by rw [hc]
      _ = 8 * c := by ring
  have h8Q : (8 : ℤ) ∣ 4 * (Q₁ - Q₂) := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hQmod
    refine ⟨-k, ?_⟩
    have : Q₁ - Q₂ = -(2 * k) := by omega
    rw [this]
    ring
  have h8 : (8 : ℤ) ∣ signedDisc F₁ - signedDisc F₂ := by
    obtain ⟨u, hu⟩ := h8S
    obtain ⟨v, hv⟩ := h8Q
    refine ⟨u - v, ?_⟩
    rw [hd1, hd2]
    calc (S₁ ^ 2 - 4 * Q₁) - (S₂ ^ 2 - 4 * Q₂)
        = (S₁ ^ 2 - S₂ ^ 2) - 4 * (Q₁ - Q₂) := by ring
      _ = 8 * u - 4 * (Q₁ - Q₂) := by rw [hu]
      _ = 8 * u - 8 * v := by rw [hv]
      _ = 8 * (u - v) := by ring
  obtain ⟨k, hk⟩ := h8
  exact (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (Int.modEq_iff_dvd.mpr ⟨-k, by omega⟩)

/-! ## 5. The irreducible base case via the finite-field Frobenius cycle -/

/-- The Frobenius endomorphism `x ↦ x ^ 2` of a commutative ring in which `2 = 0`. -/
private noncomputable def frob2 (K : Type*) [CommRing K] (h2 : (2 : K) = 0) : K →+* K where
  toFun x := x ^ 2
  map_one' := one_pow 2
  map_mul' x y := by ring
  map_zero' := zero_pow (by decide : 2 ≠ 0)
  map_add' x y := by
    calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
      _ = x ^ 2 + y ^ 2 := by rw [h2]; ring

/-- The `j`-th iterate of `frob2`, as a ring homomorphism. -/
private noncomputable def frob2Pow (K : Type*) [CommRing K] (h2 : (2 : K) = 0) :
    ℕ → K →+* K
  | 0 => RingHom.id K
  | j + 1 => (frob2 K h2).comp (frob2Pow K h2 j)

private theorem frob2Pow_apply {K : Type*} [CommRing K] (h2 : (2 : K) = 0) (j : ℕ) (x : K) :
    frob2Pow K h2 j x = x ^ (2 ^ j) := by
  induction j with
  | zero => simp [frob2Pow]
  | succ j ih =>
    simp only [frob2Pow, RingHom.comp_apply, ih]
    change (x ^ (2 ^ j)) ^ 2 = x ^ (2 ^ (j + 1))
    rw [← pow_mul, pow_succ]

private theorem frob2Pow_fixes {K : Type*} [CommRing K] (h2 : (2 : K) = 0) {F : Type*}
    [CommRing F] (ψ : F →+* K) (hψ : ∀ c, frob2 K h2 (ψ c) = ψ c) (j : ℕ) (c : F) :
    frob2Pow K h2 j (ψ c) = ψ c := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [frob2Pow, RingHom.comp_apply, ih, hψ]

private theorem map_aeval_mv {n : ℕ} {K : Type*} [CommRing K] (φ : K →+* K)
    (hφ : ∀ z : ℤ, φ (algebraMap ℤ K z) = algebraMap ℤ K z) (v : Fin n → K)
    (p : MvPolynomial (Fin n) ℤ) :
    φ (MvPolynomial.aeval v p) = MvPolynomial.aeval (fun i => φ (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, hφ]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]

private theorem aeval_rename_comp {n : ℕ} {K : Type*} [CommRing K] (v : Fin n → K)
    (τ : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun i => v (τ i)) p = MvPolynomial.aeval v (MvPolynomial.rename τ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.rename_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, hp]

private theorem sq_cast_zmod8_of_odd {s : ℤ} (hs : Odd s) : (s : ZMod 8) ^ 2 = 1 := by
  obtain ⟨t, ht⟩ := hs
  have h8 : (8 : ZMod 8) = 0 := by decide
  rcases Int.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
  · have ht' : t = 2 * u := by omega
    rw [ht, ht']
    push_cast
    calc ((2 : ZMod 8) * (2 * (u : ZMod 8)) + 1) ^ 2
        = 8 * (2 * (u : ZMod 8) ^ 2 + (u : ZMod 8)) + 1 := by ring
      _ = 1 := by rw [h8]; ring
  · have ht' : t = 2 * u + 1 := by omega
    rw [ht, ht']
    push_cast
    calc ((2 : ZMod 8) * (2 * (u : ZMod 8) + 1) + 1) ^ 2
        = 8 * (2 * (u : ZMod 8) ^ 2 + 3 * (u : ZMod 8) + 1) + 1 := by ring
      _ = 1 := by rw [h8]; ring

private theorem four_mul_cast_zmod8 (q : ℤ) :
    4 * (q : ZMod 8) = if (q : ZMod 2) = 0 then 0 else 4 := by
  have h8 : (8 : ZMod 8) = 0 := by decide
  have h2z : (2 : ZMod 2) = 0 := by decide
  rcases Int.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
  · have h0 : (q : ZMod 2) = 0 := by
      have hq : q = 2 * t := by omega
      rw [hq]; push_cast; rw [h2z, zero_mul]
    rw [ite_eq_left h0]
    have hq : q = 2 * t := by omega
    rw [hq]; push_cast
    calc (4 : ZMod 8) * (2 * (t : ZMod 8)) = 8 * (t : ZMod 8) := by ring
      _ = 0 := by rw [h8]; ring
  · have h1 : (q : ZMod 2) = 1 := by
      have hq : q = 2 * t + 1 := by omega
      rw [hq]; push_cast; rw [h2z, zero_mul, zero_add]
    rw [ite_eq_right (by intro h; rw [h] at h1; exact absurd h1 (by decide))]
    have hq : q = 2 * t + 1 := by omega
    rw [hq]; push_cast
    calc (4 : ZMod 8) * (2 * (t : ZMod 8) + 1) = 8 * (t : ZMod 8) + 4 := by ring
      _ = 4 := by rw [h8]; ring

section Frobenius

variable {p : (ZMod 2)[X]}

/-- A `Fintype` structure on `AdjoinRoot p` coming from the power basis. -/
@[instance_reducible]
private noncomputable instance instFintypeAdjoinRoot [hp : Fact (Irreducible p)] :
    Fintype (AdjoinRoot p) :=
  Fintype.ofEquiv (Fin p.natDegree → ZMod 2)
    (AdjoinRoot.powerBasis hp.out.ne_zero).basis.equivFun.symm.toEquiv

/-- The cardinality of the field `AdjoinRoot p` for irreducible `p`. -/
private theorem card_adjoinRoot [Fact (Irreducible p)] :
    Fintype.card (AdjoinRoot p) = 2 ^ p.natDegree := by
  have hp : Irreducible p := Fact.out
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot p), ZMod.card,
    (AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]

private theorem two_eq_zero_adjoinRoot : (2 : AdjoinRoot p) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  have h2 : (2 : AdjoinRoot p) = algebraMap (ZMod 2) (AdjoinRoot p) 2 := by
    rw [map_ofNat]
  rw [h2, h, map_zero]

private theorem frob2_fixes_algebraMap (h2 : (2 : AdjoinRoot p) = 0) (c : ZMod 2) :
    frob2 (AdjoinRoot p) h2 (algebraMap (ZMod 2) (AdjoinRoot p) c) =
      algebraMap (ZMod 2) (AdjoinRoot p) c := by
  change (algebraMap (ZMod 2) (AdjoinRoot p) c) ^ 2 = _
  rw [← map_pow]
  have hc : c ^ 2 = c := by revert c; decide
  rw [hc]

private theorem aeval_root_eq_zero : Polynomial.aeval (AdjoinRoot.root p) p = 0 := by
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]

private theorem frob2Pow_aeval (h2 : (2 : AdjoinRoot p) = 0) (j : ℕ) (x : AdjoinRoot p)
    (q : (ZMod 2)[X]) :
    frob2Pow (AdjoinRoot p) h2 j (Polynomial.aeval x q) =
      Polynomial.aeval (frob2Pow (AdjoinRoot p) h2 j x) q := by
  have hfix : (frob2Pow (AdjoinRoot p) h2 j).comp (algebraMap (ZMod 2) (AdjoinRoot p)) =
      algebraMap (ZMod 2) (AdjoinRoot p) := by
    ext c
    exact frob2Pow_fixes h2 (algebraMap (ZMod 2) (AdjoinRoot p)) (frob2_fixes_algebraMap h2) j c
  change (frob2Pow (AdjoinRoot p) h2 j)
    (Polynomial.eval₂ (algebraMap (ZMod 2) (AdjoinRoot p)) x q) =
    Polynomial.eval₂ (algebraMap (ZMod 2) (AdjoinRoot p)) (frob2Pow (AdjoinRoot p) h2 j x) q
  rw [Polynomial.hom_eval₂, hfix]

private theorem aeval_frob_root (h2 : (2 : AdjoinRoot p) = 0) (j : ℕ) :
    Polynomial.aeval (frob2Pow (AdjoinRoot p) h2 j (AdjoinRoot.root p)) p = 0 := by
  rw [← frob2Pow_aeval h2 j (AdjoinRoot.root p) p, aeval_root_eq_zero, map_zero]

private theorem root_pow_two_pow_ne (hp : Irreducible p) {k : ℕ} (hk0 : 0 < k)
    (hkd : k < p.natDegree) :
    (AdjoinRoot.root p) ^ (2 ^ k) ≠ AdjoinRoot.root p := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let K := AdjoinRoot p
  have h2 : (2 : K) = 0 := two_eq_zero_adjoinRoot
  intro heq
  have hφα : frob2Pow K h2 k (AdjoinRoot.root p) = AdjoinRoot.root p := by
    rw [frob2Pow_apply h2 k (AdjoinRoot.root p), heq]
  have hφid : ∀ x : K, frob2Pow K h2 k x = x := by
    intro x
    obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective x
    have hx : x = Polynomial.aeval (AdjoinRoot.root p) q := by
      rw [← hq, AdjoinRoot.aeval_eq]
    rw [hx, frob2Pow_aeval h2 k (AdjoinRoot.root p) q, hφα]
  have hall : ∀ x : K, x ^ (2 ^ k) = x := by
    intro x
    rw [← frob2Pow_apply h2 k x, hφid x]
  let q : K[X] := X ^ (2 ^ k) - X
  have hq0 : q ≠ 0 := by
    intro hq
    have hc : q.coeff (2 ^ k) = 0 := by rw [hq]; simp
    have hc1 : q.coeff (2 ^ k) = 1 := by
      have hne : 2 ^ k ≠ 1 := by
        have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk0
        omega
      have h1 : (X ^ (2 ^ k) : K[X]).coeff (2 ^ k) = 1 := by
        rw [Polynomial.coeff_X_pow, ite_eq_left rfl]
      have h2' : (X : K[X]).coeff (2 ^ k) = 0 := by
        rw [Polynomial.coeff_X, ite_eq_right (by omega : ¬(1 = 2 ^ k))]
      simp only [q, Polynomial.coeff_sub, h1, h2', sub_zero]
    rw [hc1] at hc
    exact one_ne_zero hc
  have hmem : ∀ x : K, x ∈ q.roots := by
    intro x
    rw [Polynomial.mem_roots hq0, Polynomial.IsRoot.def]
    simp only [q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hall x, sub_self]
  have hcard : Fintype.card K ≤ q.roots.card := by
    have hsub : (Finset.univ : Finset K) ⊆ q.roots.toFinset := by
      intro x _
      rw [Multiset.mem_toFinset]
      exact hmem x
    have h1 : Fintype.card K ≤ q.roots.toFinset.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card hsub
    have h2' : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    omega
  have hdeg : q.roots.card ≤ 2 ^ k := by
    have h1 := Polynomial.card_roots' q
    have h2' : q.natDegree ≤ 2 ^ k := by
      calc q.natDegree ≤ max (X ^ (2 ^ k) : K[X]).natDegree X.natDegree :=
            Polynomial.natDegree_sub_le _ _
        _ = 2 ^ k := by
            rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
            have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk0
            omega
    omega
  have hcardK : Fintype.card K = 2 ^ p.natDegree := card_adjoinRoot
  have hlt : 2 ^ k < 2 ^ p.natDegree := Nat.pow_lt_pow_right (by decide : 1 < 2) hkd
  omega

private theorem root_pow_eq_imp (hp : Irreducible p) {i j : ℕ} (hij : i < j)
    (hjd : j < p.natDegree)
    (h : (AdjoinRoot.root p) ^ (2 ^ i) = (AdjoinRoot.root p) ^ (2 ^ j)) : False := by
  have : Fact (Irreducible p) := ⟨hp⟩
  have hcardK : Fintype.card (AdjoinRoot p) = 2 ^ p.natDegree := card_adjoinRoot
  set k := i + p.natDegree - j
  have hk0 : 0 < k := by omega
  have hkd : k < p.natDegree := by omega
  have h2 : ((AdjoinRoot.root p) ^ (2 ^ i)) ^ (2 ^ (p.natDegree - j)) =
      ((AdjoinRoot.root p) ^ (2 ^ j)) ^ (2 ^ (p.natDegree - j)) := by rw [h]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add] at h2
  have hexp1 : i + (p.natDegree - j) = k := by omega
  have hexp2 : j + (p.natDegree - j) = p.natDegree := by omega
  rw [hexp1, hexp2] at h2
  have hα : (AdjoinRoot.root p) ^ (2 ^ p.natDegree) = AdjoinRoot.root p := by
    rw [← hcardK]; exact FiniteField.pow_card (AdjoinRoot.root p)
  rw [hα] at h2
  exact root_pow_two_pow_ne hp hk0 hkd h2

private theorem injective_roots (hp : Irreducible p) :
    Function.Injective (fun j : Fin p.natDegree => (AdjoinRoot.root p) ^ (2 ^ (j : ℕ))) := by
  intro i j hij
  by_contra hne
  have hval : (i : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact root_pow_eq_imp hp hlt j.isLt hij
  · exact root_pow_eq_imp hp hgt i.isLt hij.symm

/-- The mod-2 irreducible polynomial `p` splits over `AdjoinRoot p` with roots
`α, α ^ 2, …, α ^ (2 ^ (d - 1))`. -/
private theorem map_prod_roots (hp : Irreducible p) (hpm : p.Monic) :
    p.map (algebraMap (ZMod 2) (AdjoinRoot p)) =
      ∏ j : Fin p.natDegree, (X - C ((AdjoinRoot.root p) ^ (2 ^ (j : ℕ)))) := by
  have : Fact (Irreducible p) := ⟨hp⟩
  let K := AdjoinRoot p
  let r : Fin p.natDegree → K := fun j => (AdjoinRoot.root p) ^ (2 ^ (j : ℕ))
  have h2 : (2 : K) = 0 := two_eq_zero_adjoinRoot
  have hr_inj : Function.Injective r := injective_roots hp
  let pK : K[X] := p.map (algebraMap (ZMod 2) K)
  have hpKmonic : pK.Monic := hpm.map (algebraMap (ZMod 2) K)
  have hpKdeg : pK.natDegree = p.natDegree := natDegree_map_of_monic _ hpm
  have hpK0 : pK ≠ 0 := hpKmonic.ne_zero
  have hroot : ∀ j : Fin p.natDegree, r j ∈ pK.roots := by
    intro j
    rw [Polynomial.mem_roots hpK0, Polynomial.IsRoot.def]
    have hev : Polynomial.eval (r j) pK = Polynomial.aeval (r j) p := by
      simp only [pK, Polynomial.eval_map, Polynomial.aeval_def]
    rw [hev]
    have hrj : r j = frob2Pow K h2 (j : ℕ) (AdjoinRoot.root p) := by
      rw [frob2Pow_apply]
    rw [hrj]
    exact aeval_frob_root h2 (j : ℕ)
  have hle : Finset.univ.val.map r ≤ pK.roots := by
    rw [Multiset.le_iff_count]
    intro a
    have hnodup : (Finset.univ.val.map r).Nodup := by
      rw [Multiset.nodup_map_iff_inj_on Finset.univ.nodup]
      intro x _ y _ hxy
      exact hr_inj hxy
    by_cases ha : a ∈ pK.roots
    · have h1 : 1 ≤ pK.roots.count a := Multiset.one_le_count_iff_mem.mpr ha
      have h3 : (Finset.univ.val.map r).count a ≤ 1 :=
        (Multiset.nodup_iff_count_le_one.mp hnodup) a
      omega
    · have h0 : (Finset.univ.val.map r).count a = 0 := by
        rw [Multiset.count_eq_zero]
        intro hm
        obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hm
        exact ha (hj ▸ hroot j)
      omega
  have hcardle : pK.roots.card ≤ (Finset.univ.val.map r).card := by
    have h1 := Polynomial.card_roots' pK
    have h2' : (Finset.univ.val.map r).card = p.natDegree := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    omega
  have heq : Finset.univ.val.map r = pK.roots := Multiset.eq_of_le_of_card_le hle hcardle
  have hcardroots : pK.roots.card = pK.natDegree := by
    rw [hpKdeg, ← heq, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hprod : pK = (pK.roots.map (fun a => X - C a)).prod := by
    have h3 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcardroots
    rw [hpKmonic.leadingCoeff, map_one, one_mul] at h3
    exact h3.symm
  change pK = ∏ j : Fin p.natDegree, (X - C (r j))
  rw [hprod, ← heq, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

private theorem aeval_algebraMap_zmod2 {n : ℕ} {K : Type*} [CommRing K] [Algebra (ZMod 2) K]
    [IsScalarTower ℤ (ZMod 2) K] (w : Fin n → ZMod 2) (p : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.aeval (fun i => algebraMap (ZMod 2) K (w i)) p =
      algebraMap (ZMod 2) K (MvPolynomial.aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
    exact IsScalarTower.algebraMap_apply ℤ (ZMod 2) K a
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hp]

end Frobenius

/-! ## 6. The irreducible base case -/

section IrreducibleBase

variable {p : (ZMod 2)[X]}

/-- The Frobenius orbit `α, α ^ 2, α ^ 4, …` of the root of `p` in `AdjoinRoot p`. -/
private noncomputable def frobRoots (p : (ZMod 2)[X]) (d : ℕ) :
    Fin d → AdjoinRoot p := fun j => (AdjoinRoot.root p) ^ (2 ^ (j : ℕ))

private theorem injective_algebraMap_adjoinRoot [Fact (Irreducible p)] :
    Function.Injective (algebraMap (ZMod 2) (AdjoinRoot p)) := by
  have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  intro x y h
  rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
  · rfl
  · exfalso
    exact zero_ne_one ((map_zero (algebraMap (ZMod 2) (AdjoinRoot p))).symm.trans
      (h.trans (map_one (algebraMap (ZMod 2) (AdjoinRoot p)))))
  · exfalso
    exact zero_ne_one (((map_one (algebraMap (ZMod 2) (AdjoinRoot p))).symm.trans
      (h.trans (map_zero (algebraMap (ZMod 2) (AdjoinRoot p))))).symm)
  · rfl

private theorem natDegree_pos_of_irreducible (hirr : Irreducible p) : 1 ≤ p.natDegree := by
  by_contra h
  have hd0 : p.natDegree = 0 := by omega
  have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hunit : IsUnit p := by
    rw [hpC]
    refine Polynomial.isUnit_C.mpr (IsUnit.mk0 _ ?_)
    intro hc
    exact hirr.ne_zero (by rw [hpC, hc, map_zero])
  exact hirr.not_isUnit hunit

/-- Frobenius on the orbit is the cyclic shift `i ↦ i + 1` in `Fin d`. -/
private theorem frobRoots_sq [Fact (Irreducible p)] {d : ℕ} [NeZero d] (hd : d = p.natDegree)
    (i : Fin d) : (frobRoots p d i) ^ 2 = frobRoots p d (i + 1) := by
  simp only [frobRoots]
  rw [← pow_mul]
  have hv : ((i + 1 : Fin d) : ℕ) = ((i : ℕ) + 1) % d := by
    rw [Fin.val_add, Fin.val_one']
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hv]
  by_cases hi : (i : ℕ) + 1 < d
  · rw [Nat.mod_eq_of_lt hi]
    exact congrArg (fun n => (AdjoinRoot.root p) ^ n) (pow_succ 2 (i : ℕ)).symm
  · have hi' : (i : ℕ) + 1 = d := by omega
    rw [hi', Nat.mod_self]
    have hexp : 2 ^ (i : ℕ) * 2 = 2 ^ d := by rw [← pow_succ, hi']
    rw [hexp, pow_zero, pow_one]
    have hcardK : Fintype.card (AdjoinRoot p) = 2 ^ d := by rw [card_adjoinRoot, hd]
    have hα : (AdjoinRoot.root p) ^ (2 ^ d) = AdjoinRoot.root p := by
      rw [← hcardK]; exact FiniteField.pow_card _
    exact hα

/-- The mod-2 signed discriminant of an irreducible polynomial is `1`. -/
private theorem signedDiscAux_irreducible_eq_one (hirr : Irreducible p) (hd1 : 1 ≤ p.natDegree) :
    signedDiscAux p = 1 := by
  have hsq : Squarefree p :=
    (PerfectField.separable_iff_squarefree).mp (PerfectField.separable_of_irreducible hirr)
  unfold signedDiscAux
  rw [ite_eq_right (by omega : p.natDegree ≠ 0)]
  have hcop : IsCoprime p (Polynomial.derivative p) :=
    (PerfectField.separable_iff_squarefree).mpr hsq
  have hne : Polynomial.resultant p (Polynomial.derivative p) p.natDegree
      (Polynomial.derivative p).natDegree ≠ 0 :=
    Polynomial.resultant_ne_zero p (Polynomial.derivative p) hcop
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [h1, one_pow, one_mul]
  have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h2 _ hne

/-- In `AdjoinRoot p` the sum of the even and odd Vandermonde parts is `1`. -/
private theorem vander_even_add_odd_eq_one (hirr : Irreducible p) (hpm : p.Monic) :
    MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) +
      MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree) = 1 := by
  have : Fact (Irreducible p) := ⟨hirr⟩
  have h2 : (2 : AdjoinRoot p) = 0 := two_eq_zero_adjoinRoot
  set E := MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree)
  set O := MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree)
  have hneg1 : (-1 : AdjoinRoot p) = 1 := by
    calc (-1 : AdjoinRoot p) = -1 + 2 := by rw [h2]; ring
      _ = 1 := by ring
  have hsub : E - O = E + O := by
    have hy : O + O = 0 := by rw [← two_mul, h2, zero_mul]
    have hneg : -O = O := neg_eq_of_add_eq_zero_left hy
    rw [sub_eq_add_neg, hneg]
  set V := ∏ i : Fin p.natDegree, ∏ j ∈ Finset.Ioi i,
    (frobRoots p p.natDegree j - frobRoots p p.natDegree i)
  have hV : E - O = V := by
    rw [← map_sub]
    exact eval_vanderEven_sub_vanderOdd_eq_prod p.natDegree (frobRoots p p.natDegree)
  have hpK : p.map (algebraMap (ZMod 2) (AdjoinRoot p)) =
      ∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j)) := map_prod_roots hirr hpm
  have hsp : signedDiscAux p = 1 :=
    signedDiscAux_irreducible_eq_one hirr (natDegree_pos_of_irreducible hirr)
  have hV2 : V ^ 2 = 1 := by
    have hva : V ^ 2 =
        signedDiscAux (∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j))) := by
      rw [signedDiscAux_prod_X_sub_C (frobRoots p p.natDegree)]
    rw [hva, ← hpK, ← map_signedDiscAux (algebraMap (ZMod 2) (AdjoinRoot p))
      injective_algebraMap_adjoinRoot p, hsp, map_one]
  have hV1 : V = 1 := by
    have hfac : (V - 1) * (V + 1) = 0 := by
      calc (V - 1) * (V + 1) = V ^ 2 - 1 := by ring
        _ = 0 := by rw [hV2]; ring
    rcases mul_eq_zero.mp hfac with h | h
    · exact sub_eq_zero.mp h
    · have h' : V = -1 := eq_neg_of_add_eq_zero_left h
      rw [h', hneg1]
  rw [← hsub, hV, hV1]

/-- Squaring the even Vandermonde part in `AdjoinRoot p` exchanges it with the odd part exactly
when `p.natDegree` is even. -/
private theorem vander_even_sq [Fact (Irreducible p)] (hd1 : 1 ≤ p.natDegree) :
    MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) ^ 2 =
      if p.natDegree % 2 = 0 then
        MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree)
      else MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) := by
  have : NeZero p.natDegree := ⟨by omega⟩
  have h2 : (2 : AdjoinRoot p) = 0 := two_eq_zero_adjoinRoot
  have hφ : ∀ z : ℤ, frob2 (AdjoinRoot p) h2 (algebraMap ℤ (AdjoinRoot p) z) =
      algebraMap ℤ (AdjoinRoot p) z := by
    intro z
    have hz : algebraMap ℤ (AdjoinRoot p) z =
        algebraMap (ZMod 2) (AdjoinRoot p) ((z : ℤ) : ZMod 2) := by
      rw [map_intCast]; rfl
    rw [hz]
    exact frob2_fixes_algebraMap h2 _
  have hfrE : MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) ^ 2 =
      MvPolynomial.aeval (fun i => (frobRoots p p.natDegree i) ^ 2)
        (vanderEven p.natDegree) :=
    map_aeval_mv (frob2 (AdjoinRoot p) h2) hφ (frobRoots p p.natDegree)
      (vanderEven p.natDegree)
  have hfun : (fun i : Fin p.natDegree => (frobRoots p p.natDegree i) ^ 2) =
      (fun i : Fin p.natDegree => frobRoots p p.natDegree (finRotate p.natDegree i)) := by
    ext i
    have hfr : finRotate p.natDegree i = i + 1 := finRotate_apply i
    rw [hfr]
    exact frobRoots_sq rfl i
  have hstep : MvPolynomial.aeval
        (fun i : Fin p.natDegree => (frobRoots p p.natDegree i) ^ 2)
        (vanderEven p.natDegree) =
      MvPolynomial.aeval (frobRoots p p.natDegree)
        (if Equiv.Perm.sign (finRotate p.natDegree) = 1 then vanderEven p.natDegree
          else vanderOdd p.natDegree) :=
    Eq.trans (congrArg (fun f : Fin p.natDegree → AdjoinRoot p =>
        MvPolynomial.aeval f (vanderEven p.natDegree)) hfun)
      (Eq.trans (aeval_rename_comp (frobRoots p p.natDegree) (finRotate p.natDegree)
          (vanderEven p.natDegree))
        (congrArg (MvPolynomial.aeval (frobRoots p p.natDegree))
          (rename_vanderEven p.natDegree (finRotate p.natDegree))))
  rw [hfrE, hstep]
  by_cases hpar : p.natDegree % 2 = 0
  · have hsc : Equiv.Perm.sign (finRotate p.natDegree) = -1 := by
      rw [sign_finRotate]
      obtain ⟨t, ht⟩ : ∃ t, p.natDegree - 1 = 2 * t + 1 := ⟨(p.natDegree - 1) / 2, by omega⟩
      rw [ht]
      simp [pow_add, pow_mul]
    rw [ite_eq_right (by rw [hsc]; decide : Equiv.Perm.sign (finRotate p.natDegree) ≠ 1),
      ite_eq_left hpar]
  · have hsc : Equiv.Perm.sign (finRotate p.natDegree) = 1 := by
      rw [sign_finRotate]
      obtain ⟨t, ht⟩ : ∃ t, p.natDegree - 1 = 2 * t := ⟨(p.natDegree - 1) / 2, by omega⟩
      rw [ht]
      simp [pow_mul]
    rw [ite_eq_left hsc, ite_eq_right hpar]

/-- The product of the two Vandermonde parts in `AdjoinRoot p`. -/
private theorem vander_even_mul_odd [Fact (Irreducible p)] (hirr : Irreducible p) (hpm : p.Monic)
    (hd1 : 1 ≤ p.natDegree) :
    MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree) *
      MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree) =
      if p.natDegree % 2 = 0 then 1 else 0 := by
  have h2 : (2 : AdjoinRoot p) = 0 := two_eq_zero_adjoinRoot
  set E := MvPolynomial.aeval (frobRoots p p.natDegree) (vanderEven p.natDegree)
  set O := MvPolynomial.aeval (frobRoots p p.natDegree) (vanderOdd p.natDegree)
  have hEO : E + O = 1 := vander_even_add_odd_eq_one hirr hpm
  have hE2 : E ^ 2 = if p.natDegree % 2 = 0 then O else E := vander_even_sq hd1
  have hnegE : -E = E := neg_eq_of_add_eq_zero_left (by rw [← two_mul, h2, zero_mul])
  have hO : O = E + 1 := by
    calc O = (E + O) - E := by ring
      _ = 1 - E := by rw [hEO]
      _ = 1 + -E := by rw [sub_eq_add_neg]
      _ = 1 + E := by rw [hnegE]
      _ = E + 1 := by ring
  rw [hO, mul_add, mul_one, ← sq, hE2]
  by_cases hpar : p.natDegree % 2 = 0
  · rw [ite_eq_left hpar, ite_eq_left hpar, add_comm]
    exact hEO
  · rw [ite_eq_right hpar, ite_eq_right hpar, ← two_mul, h2, zero_mul]

/-- The Vandermonde product in `AdjoinRoot p` is the mod-2 value of the universal polynomial
`P_d` evaluated at the Vieta vector of an integer lift of `p`. -/
private theorem vander_mul_odd_eq_vieta [Fact (Irreducible p)] (hirr : Irreducible p)
    (hpm : p.Monic) {P : ℤ[X]} (hPmap : P.map (Int.castRingHom (ZMod 2)) = p) :
    MvPolynomial.aeval (frobRoots p p.natDegree)
        (vanderEven p.natDegree * vanderOdd p.natDegree) =
      algebraMap (ZMod 2) (AdjoinRoot p)
        (MvPolynomial.aeval
          (fun i : Fin p.natDegree =>
            ((vietaVecAux P p.natDegree i : ℤ) : ZMod 2)) (symmP p.natDegree)) := by
  have hpK : p.map (algebraMap (ZMod 2) (AdjoinRoot p)) =
      ∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j)) := map_prod_roots hirr hpm
  have hP1 : vanderEven p.natDegree * vanderOdd p.natDegree =
      MvPolynomial.aeval
        (fun i : Fin p.natDegree => MvPolynomial.esymm (Fin p.natDegree) ℤ ((i : ℕ) + 1))
        (symmP p.natDegree) := by
    rw [← symmP_spec p.natDegree, MvPolynomial.esymmAlgHom_apply]
  have hstep : MvPolynomial.aeval (frobRoots p p.natDegree)
        (vanderEven p.natDegree * vanderOdd p.natDegree) =
      MvPolynomial.aeval
        (fun i : Fin p.natDegree => MvPolynomial.aeval (frobRoots p p.natDegree)
          (MvPolynomial.esymm (Fin p.natDegree) ℤ ((i : ℕ) + 1)))
        (symmP p.natDegree) :=
    Eq.trans (congrArg (MvPolynomial.aeval (frobRoots p p.natDegree)) hP1) (aeval_aeval _ _ _)
  have hvieta : (fun i : Fin p.natDegree => MvPolynomial.aeval (frobRoots p p.natDegree)
        (MvPolynomial.esymm (Fin p.natDegree) ℤ ((i : ℕ) + 1))) =
      (fun i : Fin p.natDegree =>
        algebraMap (ZMod 2) (AdjoinRoot p) ((vietaVecAux P p.natDegree i : ℤ) : ZMod 2)) := by
    ext i
    have h1 : MvPolynomial.aeval (frobRoots p p.natDegree)
        (MvPolynomial.esymm (Fin p.natDegree) ℤ ((i : ℕ) + 1)) =
        (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) *
          (∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j))).coeff
            (p.natDegree - 1 - (i : ℕ)) :=
      aeval_esymm_eq_vieta (frobRoots p p.natDegree) i
    have h2 : (∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j))).coeff
          (p.natDegree - 1 - (i : ℕ)) =
        algebraMap (ZMod 2) (AdjoinRoot p) (p.coeff (p.natDegree - 1 - (i : ℕ))) :=
      (congrArg (fun q : (AdjoinRoot p)[X] => q.coeff (p.natDegree - 1 - (i : ℕ))) hpK).symm.trans
        (Polynomial.coeff_map (algebraMap (ZMod 2) (AdjoinRoot p)) (p.natDegree - 1 - (i : ℕ)))
    have h3 : (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) *
          algebraMap (ZMod 2) (AdjoinRoot p) (p.coeff (p.natDegree - 1 - (i : ℕ))) =
        algebraMap (ZMod 2) (AdjoinRoot p)
          ((-1 : ZMod 2) ^ ((i : ℕ) + 1) * p.coeff (p.natDegree - 1 - (i : ℕ))) := by
      rw [map_mul, map_pow, map_neg, map_one]
    have hcoef : p.coeff (p.natDegree - 1 - (i : ℕ)) =
        ((P.coeff (p.natDegree - 1 - (i : ℕ)) : ℤ) : ZMod 2) :=
      (congrArg (fun q : (ZMod 2)[X] => q.coeff (p.natDegree - 1 - (i : ℕ))) hPmap).symm.trans
        (Polynomial.coeff_map (Int.castRingHom (ZMod 2)) (p.natDegree - 1 - (i : ℕ)))
    have h2' : (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) *
          (∏ j : Fin p.natDegree, (X - C (frobRoots p p.natDegree j))).coeff
            (p.natDegree - 1 - (i : ℕ)) =
        (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) *
          algebraMap (ZMod 2) (AdjoinRoot p) (p.coeff (p.natDegree - 1 - (i : ℕ))) :=
      congrArg (fun x => (-1 : AdjoinRoot p) ^ ((i : ℕ) + 1) * x) h2
    have h4 : algebraMap (ZMod 2) (AdjoinRoot p)
          ((-1 : ZMod 2) ^ ((i : ℕ) + 1) * p.coeff (p.natDegree - 1 - (i : ℕ))) =
        algebraMap (ZMod 2) (AdjoinRoot p) ((vietaVecAux P p.natDegree i : ℤ) : ZMod 2) := by
      congr 1
      unfold vietaVecAux
      rw [hcoef]
      push_cast
      rfl
    exact h1.trans (h2'.trans (h3.trans h4))
  rw [hstep, hvieta]
  exact aeval_algebraMap_zmod2 _ _

end IrreducibleBase

/-- **Step 4.**  The irreducible base case of the Stickelberger--Swan--Dalén theorem: for a monic
`P : ℤ[X]` whose mod-2 reduction is irreducible of degree `d`, the signed discriminant is
`5` modulo `8` when `d` is even and `1` modulo `8` when `d` is odd. -/
theorem stickelberger_irreducible_mod8 {P : ℤ[X]} (hP : P.Monic)
    (hirr : Irreducible (P.map (Int.castRingHom (ZMod 2)))) :
    (signedDisc P : ZMod 8) =
      if (P.map (Int.castRingHom (ZMod 2))).natDegree % 2 = 0 then 5 else 1 := by
  let p : (ZMod 2)[X] := P.map (Int.castRingHom (ZMod 2))
  change (signedDisc P : ZMod 8) = if p.natDegree % 2 = 0 then 5 else 1
  have hpm : p.Monic := hP.map (Int.castRingHom (ZMod 2))
  have hdP : p.natDegree = P.natDegree := natDegree_map_of_monic _ hP
  have hd1 : 1 ≤ p.natDegree := natDegree_pos_of_irreducible hirr
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hsq : Squarefree p :=
    (PerfectField.separable_iff_squarefree).mp (PerfectField.separable_of_irreducible hirr)
  have hOddP : Odd (signedDisc P) := odd_signedDisc_of_squarefree_mod2 hP hsq
  have hsd2 : ((signedDisc P : ℤ) : ZMod 2) = 1 := by
    obtain ⟨t, ht⟩ := hOddP
    rw [ht]; push_cast
    have h22 : (2 : ZMod 2) = 0 := by decide
    rw [h22, zero_mul, zero_add]
  let S : ℤ := MvPolynomial.eval (vietaVecAux P p.natDegree) (symmS p.natDegree)
  let Q : ℤ := MvPolynomial.eval (vietaVecAux P p.natDegree) (symmP p.natDegree)
  have hvieta : MvPolynomial.aeval (frobRoots p p.natDegree)
        (vanderEven p.natDegree * vanderOdd p.natDegree) =
      algebraMap (ZMod 2) (AdjoinRoot p) ((Q : ℤ) : ZMod 2) := by
    rw [vander_mul_odd_eq_vieta hirr hpm rfl]
    exact congrArg (algebraMap (ZMod 2) (AdjoinRoot p))
      (map_eval_mv (R := ZMod 2) (vietaVecAux P p.natDegree) (symmP p.natDegree)).symm
  have hmul : algebraMap (ZMod 2) (AdjoinRoot p) ((Q : ℤ) : ZMod 2) =
      algebraMap (ZMod 2) (AdjoinRoot p) (if p.natDegree % 2 = 0 then 1 else 0) := by
    rw [← hvieta, map_mul, vander_even_mul_odd hirr hpm hd1]
    by_cases hpar : p.natDegree % 2 = 0
    · rw [ite_eq_left hpar, ite_eq_left hpar, map_one]
    · rw [ite_eq_right hpar, ite_eq_right hpar, map_zero]
  have hQ2 : ((Q : ℤ) : ZMod 2) = if p.natDegree % 2 = 0 then 1 else 0 :=
    injective_algebraMap_adjoinRoot hmul
  have hSP : signedDisc P = S ^ 2 - 4 * Q :=
    signedDisc_eq_sq_sub_four_mul_aux hP hdP.symm
  have hSodd : Odd S := by
    have hcast : ((signedDisc P : ℤ) : ZMod 2) = ((S : ℤ) : ZMod 2) ^ 2 := by
      rw [hSP]
      push_cast
      have h4 : (4 : ZMod 2) = 0 := by decide
      rw [h4, zero_mul, sub_zero]
    have hsq1 : ((S : ℤ) : ZMod 2) ^ 2 = 1 := by rw [← hcast, hsd2]
    have h3 : ∀ x : ZMod 2, x ^ 2 = 1 → x = 1 := by decide
    have h4 : ((S : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
      rw [h3 _ hsq1]
      decide
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp h4)
    exact ⟨-k, by omega⟩
  have hfin : (signedDisc P : ZMod 8) = 1 - 4 * (Q : ZMod 8) := by
    rw [hSP]
    push_cast
    rw [sq_cast_zmod8_of_odd hSodd]
  rw [hfin, four_mul_cast_zmod8 Q, hQ2]
  by_cases hpar : p.natDegree % 2 = 0
  · rw [ite_eq_left hpar, ite_eq_left hpar]
    decide
  · rw [ite_eq_right hpar, ite_eq_right hpar]
    decide

/-! ## 7. Multiplicativity of the signed discriminant -/

private theorem two_mul_div_two_pred (m : ℕ) : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
  Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)

private theorem natDegree_expand {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (n₁ + n₂) * (n₁ + n₂ - 1) / 2 = n₁ * (n₁ - 1) / 2 + n₂ * (n₂ - 1) / 2 + n₁ * n₂ := by
  obtain ⟨a, rfl⟩ : ∃ a, n₁ = a + 1 := ⟨n₁ - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n₂ = b + 1 := ⟨n₂ - 1, by omega⟩
  have e1 : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
  have e2 : a + 1 - 1 = a := by omega
  have e3 : b + 1 - 1 = b := by omega
  set M := (a + 1 + (b + 1)) * (a + 1 + (b + 1) - 1)
  set M₁ := (a + 1) * (a + 1 - 1)
  set M₂ := (b + 1) * (b + 1 - 1)
  set P := (a + 1) * (b + 1)
  have hA : 2 * (M / 2) = M := two_mul_div_two_pred _
  have hB : 2 * (M₁ / 2) = M₁ := two_mul_div_two_pred _
  have hC : 2 * (M₂ / 2) = M₂ := two_mul_div_two_pred _
  have hD : M = M₁ + M₂ + 2 * P := by
    simp only [M, M₁, M₂, P, e1, e2, e3]
    ring
  omega

/-- Multiplicativity of the signed discriminant, with the squared resultant as correction term. -/
private theorem signedDiscAux_mul {F₁ F₂ : ℤ[X]} (h₁ : F₁.Monic) (h₂ : F₂.Monic)
    (hn₁ : 1 ≤ F₁.natDegree) (hn₂ : 1 ≤ F₂.natDegree) :
    signedDiscAux (F₁ * F₂) = signedDiscAux F₁ * signedDiscAux F₂ *
      (Polynomial.resultant F₁ F₂) ^ 2 := by
  set n₁ := F₁.natDegree
  set n₂ := F₂.natDegree
  set N := n₁ + n₂
  have hN : (F₁ * F₂).natDegree = N := h₁.natDegree_mul h₂
  have hd₁ : (Polynomial.derivative F₁).natDegree = n₁ - 1 :=
    natDegree_derivative_of_monic h₁ hn₁
  have hd₂ : (Polynomial.derivative F₂).natDegree = n₂ - 1 :=
    natDegree_derivative_of_monic h₂ hn₂
  have hdN : (Polynomial.derivative (F₁ * F₂)).natDegree ≤ N - 1 := by
    rw [Polynomial.derivative_mul]
    have hA : (Polynomial.derivative F₁ * F₂).natDegree ≤ N - 1 := by
      have := Polynomial.natDegree_mul_le (p := Polynomial.derivative F₁) (q := F₂)
      omega
    have hB : (F₁ * Polynomial.derivative F₂).natDegree ≤ N - 1 := by
      have := Polynomial.natDegree_mul_le (p := F₁) (q := Polynomial.derivative F₂)
      omega
    have := Polynomial.natDegree_add_le (Polynomial.derivative F₁ * F₂)
      (F₁ * Polynomial.derivative F₂)
    omega
  have hresN : Polynomial.resultant (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N
      (Polynomial.derivative (F₁ * F₂)).natDegree =
      Polynomial.resultant (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N (N - 1) := by
    symm
    have hk : N - 1 = (Polynomial.derivative (F₁ * F₂)).natDegree +
        (N - 1 - (Polynomial.derivative (F₁ * F₂)).natDegree) := by omega
    rw [hk, Polynomial.resultant_add_right_deg (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N
      ((Polynomial.derivative (F₁ * F₂)).natDegree)
      (N - 1 - (Polynomial.derivative (F₁ * F₂)).natDegree) le_rfl]
    have hmon : (F₁ * F₂).coeff N = 1 := by
      rw [← hN, Polynomial.coeff_natDegree, (h₁.mul h₂).leadingCoeff]
    rw [hmon, one_pow, one_mul]
  have hsd₁ : signedDiscAux F₁ = (-1 : ℤ) ^ (n₁ * (n₁ - 1) / 2) *
      Polynomial.resultant F₁ (Polynomial.derivative F₁) n₁ (n₁ - 1) := by
    unfold signedDiscAux
    rw [ite_eq_right (by omega : n₁ ≠ 0), hd₁]
  have hsd₂ : signedDiscAux F₂ = (-1 : ℤ) ^ (n₂ * (n₂ - 1) / 2) *
      Polynomial.resultant F₂ (Polynomial.derivative F₂) n₂ (n₂ - 1) := by
    unfold signedDiscAux
    rw [ite_eq_right (by omega : n₂ ≠ 0), hd₂]
  have hsdN : signedDiscAux (F₁ * F₂) = (-1 : ℤ) ^ (N * (N - 1) / 2) *
      Polynomial.resultant (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N (N - 1) := by
    unfold signedDiscAux
    rw [ite_eq_right (by omega : (F₁ * F₂).natDegree ≠ 0), hN, hresN]
  have hR1 : Polynomial.resultant (F₁ * F₂) (Polynomial.derivative (F₁ * F₂)) N (N - 1) =
      Polynomial.resultant F₁ (Polynomial.derivative (F₁ * F₂)) n₁ (N - 1) *
        Polynomial.resultant F₂ (Polynomial.derivative (F₁ * F₂)) n₂ (N - 1) :=
    Polynomial.resultant_mul_left F₁ F₂ (Polynomial.derivative (F₁ * F₂)) (N - 1) hdN
  have hR2 : Polynomial.resultant F₁ (Polynomial.derivative (F₁ * F₂)) n₁ (N - 1) =
      Polynomial.resultant F₁ (Polynomial.derivative F₁ * F₂) n₁ (N - 1) := by
    have hder : Polynomial.derivative (F₁ * F₂) =
        Polynomial.derivative F₁ * F₂ + F₁ * Polynomial.derivative F₂ :=
      Polynomial.derivative_mul
    rw [hder]
    exact Polynomial.resultant_add_mul_right F₁ (Polynomial.derivative F₁ * F₂)
      (Polynomial.derivative F₂) n₁ (N - 1) (by omega) le_rfl
  have hR3 : Polynomial.resultant F₁ (Polynomial.derivative F₁ * F₂) n₁ (N - 1) =
      Polynomial.resultant F₁ (Polynomial.derivative F₁) n₁ (n₁ - 1) *
        Polynomial.resultant F₁ F₂ n₁ n₂ := by
    have h := Polynomial.resultant_mul_right F₁ (Polynomial.derivative F₁) F₂ n₁ le_rfl
    have hdeg : (Polynomial.derivative F₁).natDegree + F₂.natDegree = N - 1 := by omega
    rw [hdeg, hd₁] at h
    exact h
  have hR4 : Polynomial.resultant F₂ (Polynomial.derivative (F₁ * F₂)) n₂ (N - 1) =
      Polynomial.resultant F₂ (F₁ * Polynomial.derivative F₂) n₂ (N - 1) := by
    have hder : Polynomial.derivative (F₁ * F₂) =
        Polynomial.derivative F₁ * F₂ + F₁ * Polynomial.derivative F₂ :=
      Polynomial.derivative_mul
    rw [hder, add_comm, mul_comm (Polynomial.derivative F₁) F₂]
    exact Polynomial.resultant_add_mul_right F₂ (F₁ * Polynomial.derivative F₂)
      (Polynomial.derivative F₁) n₂ (N - 1) (by omega) le_rfl
  have hR5 : Polynomial.resultant F₂ (F₁ * Polynomial.derivative F₂) n₂ (N - 1) =
      Polynomial.resultant F₂ F₁ n₂ n₁ *
        Polynomial.resultant F₂ (Polynomial.derivative F₂) n₂ (n₂ - 1) := by
    have h := Polynomial.resultant_mul_right F₂ F₁ (Polynomial.derivative F₂) n₂ le_rfl
    have hdeg : F₁.natDegree + (Polynomial.derivative F₂).natDegree = N - 1 := by omega
    rw [hdeg, hd₂] at h
    exact h
  have hcomm : Polynomial.resultant F₂ F₁ n₂ n₁ =
      (-1 : ℤ) ^ (n₂ * n₁) * Polynomial.resultant F₁ F₂ n₁ n₂ :=
    Polynomial.resultant_comm F₂ F₁ n₂ n₁
  have hexp : N * (N - 1) / 2 = n₁ * (n₁ - 1) / 2 + n₂ * (n₂ - 1) / 2 + n₁ * n₂ :=
    natDegree_expand hn₁ hn₂
  have halg : ∀ (a b c : ℕ) (A B D : ℤ), (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * (-1 : ℤ) ^ c *
      (A * B * ((-1 : ℤ) ^ c * B * D)) =
      ((-1 : ℤ) ^ a * A) * ((-1 : ℤ) ^ b * D) * B ^ 2 := by
    intro a b c A B D
    have hsign : (-1 : ℤ) ^ c * (-1 : ℤ) ^ c = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    calc (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * (-1 : ℤ) ^ c * (A * B * ((-1 : ℤ) ^ c * B * D))
        = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * ((-1 : ℤ) ^ c * (-1 : ℤ) ^ c) * (A * B * B * D) := by
          ring
      _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ b * 1 * (A * B * B * D) := by rw [hsign]
      _ = ((-1 : ℤ) ^ a * A) * ((-1 : ℤ) ^ b * D) * B ^ 2 := by ring
  calc signedDiscAux (F₁ * F₂)
      = (-1 : ℤ) ^ (N * (N - 1) / 2) *
          ((Polynomial.resultant F₁ (Polynomial.derivative F₁) n₁ (n₁ - 1) *
            Polynomial.resultant F₁ F₂ n₁ n₂) *
           ((-1 : ℤ) ^ (n₂ * n₁) * Polynomial.resultant F₁ F₂ n₁ n₂ *
            Polynomial.resultant F₂ (Polynomial.derivative F₂) n₂ (n₂ - 1))) := by
        rw [hsdN, hR1, hR2, hR3, hR4, hR5, hcomm]
    _ = ((-1 : ℤ) ^ (n₁ * (n₁ - 1) / 2) *
          Polynomial.resultant F₁ (Polynomial.derivative F₁) n₁ (n₁ - 1)) *
        ((-1 : ℤ) ^ (n₂ * (n₂ - 1) / 2) *
          Polynomial.resultant F₂ (Polynomial.derivative F₂) n₂ (n₂ - 1)) *
        (Polynomial.resultant F₁ F₂ n₁ n₂) ^ 2 := by
        rw [mul_comm n₂ n₁, hexp, pow_add, pow_add]
        exact halg _ _ _ _ _ _
    _ = signedDiscAux F₁ * signedDiscAux F₂ * (Polynomial.resultant F₁ F₂) ^ 2 := by
        rw [hsd₁, hsd₂]

/-! ## 8. The full Stickelberger--Swan--Dalén theorem -/

private theorem eq_one_of_isUnit_zmod2_poly {c : (ZMod 2)[X]} (h : IsUnit c) : c = 1 := by
  obtain ⟨d, hd⟩ := h
  have h1 : c * (↑(d⁻¹ : (ZMod 2)[X]ˣ)) = 1 := by
    rw [← hd]; simp
  have hdeg : c.natDegree = 0 := by
    have hc0 : c ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
    have hd0 : ((↑(d⁻¹ : (ZMod 2)[X]ˣ) : (ZMod 2)[X])) ≠ 0 := by
      intro h
      rw [h, mul_zero] at h1
      exact zero_ne_one h1
    have h2 := Polynomial.natDegree_mul hc0 hd0
    rw [h1] at h2
    have h0 : (1 : (ZMod 2)[X]).natDegree = 0 := by simp
    rw [h0] at h2
    omega
  have hc : c = C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hne : c.coeff 0 ≠ 0 := by
    intro h0
    have hcz : c = 0 := by rw [hc, h0, map_zero]
    rw [hcz, zero_mul] at h1
    exact zero_ne_one h1
  have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [hc, h2 _ hne, map_one]

private theorem monic_of_irreducible_zmod2 {P : (ZMod 2)[X]} (h : Irreducible P) : P.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff]
  have hne : P.leadingCoeff ≠ 0 := by
    intro hc
    exact h.ne_zero (Polynomial.leadingCoeff_eq_zero.mp hc)
  have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact h2 _ hne

private theorem isCoprime_of_ne_irreducible {P Q : (ZMod 2)[X]} (hP : Irreducible P)
    (hQ : Irreducible Q) (hne : P ≠ Q) : IsCoprime P Q := by
  rw [hP.coprime_iff_not_dvd]
  rintro ⟨c, hc⟩
  rcases hQ.isUnit_or_isUnit hc with hu | hu
  · exact hP.not_isUnit hu
  · rw [eq_one_of_isUnit_zmod2_poly hu, mul_one] at hc
    exact hne hc.symm

private theorem natCast_zmod2_eq_zero_iff (m : ℕ) : ((m : ZMod 2) = 0) ↔ m % 2 = 0 := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ((k + k : ℕ) : ZMod 2) = 0 := by
      have hk : k + k = 2 * k := by omega
      rw [hk, Nat.cast_mul, Nat.cast_ofNat]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    have h2 : (k + k) % 2 = 0 := by omega
    exact ⟨fun _ => h2, fun _ => h1⟩
  · have h1 : ((2 * k + 1 : ℕ) : ZMod 2) ≠ 0 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, zero_add]
      decide
    have h2 : (2 * k + 1) % 2 ≠ 0 := by omega
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- The canonical monic integer lift of a polynomial over `ZMod 2`. -/
private noncomputable def liftZMod2 (p : (ZMod 2)[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), C ((p.coeff k).val : ℤ) * X ^ k

private theorem liftZMod2_coeff (p : (ZMod 2)[X]) (k : ℕ) :
    (liftZMod2 p).coeff k = ((p.coeff k).val : ℤ) := by
  unfold liftZMod2
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [ite_eq_right (by omega : ¬(k = j)), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    simp only [ZMod.val_zero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_right (by omega : ¬(k = j)), mul_zero]

private theorem liftZMod2_map (p : (ZMod 2)[X]) :
    (liftZMod2 p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k
  rw [Polynomial.coeff_map, liftZMod2_coeff]
  change (((p.coeff k).val : ℤ) : ZMod 2) = p.coeff k
  exact ZMod.natCast_zmod_val (p.coeff k)

private theorem liftZMod2_natDegree_le (p : (ZMod 2)[X]) :
    (liftZMod2 p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZMod2_coeff]
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hk
  rw [h0]
  simp

private theorem liftZMod2_natDegree (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (liftZMod2 p).natDegree = p.natDegree := by
  apply le_antisymm (liftZMod2_natDegree_le p)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [liftZMod2_coeff, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

private theorem liftZMod2_monic (p : (ZMod 2)[X]) (hpm : p.Monic) : (liftZMod2 p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftZMod2_coeff,
    liftZMod2_natDegree p hpm, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

/-- Multiplicativity of the signed discriminant modulo `8` for mod-2-coprime factors. -/
private theorem signedDisc_mul_mod8 {F₁ F₂ : ℤ[X]} (h₁ : F₁.Monic) (h₂ : F₂.Monic)
    (hn₁ : 1 ≤ F₁.natDegree) (hn₂ : 1 ≤ F₂.natDegree)
    (hcop : IsCoprime (F₁.map (Int.castRingHom (ZMod 2)))
      (F₂.map (Int.castRingHom (ZMod 2)))) :
    (signedDisc (F₁ * F₂) : ZMod 8) = (signedDisc F₁ : ZMod 8) * (signedDisc F₂ : ZMod 8) := by
  have hmul := signedDiscAux_mul h₁ h₂ hn₁ hn₂
  unfold signedDisc
  rw [hmul]
  push_cast
  have hR : ((Polynomial.resultant F₁ F₂ : ℤ) : ZMod 8) ^ 2 = 1 := by
    apply sq_cast_zmod8_of_odd
    have hmap : ((Polynomial.resultant F₁ F₂ : ℤ) : ZMod 2) =
        Polynomial.resultant (F₁.map (Int.castRingHom (ZMod 2)))
          (F₂.map (Int.castRingHom (ZMod 2))) := by
      have hd1 : (F₁.map (Int.castRingHom (ZMod 2))).natDegree = F₁.natDegree :=
        natDegree_map_of_monic _ h₁
      have hd2 : (F₂.map (Int.castRingHom (ZMod 2))).natDegree = F₂.natDegree :=
        natDegree_map_of_monic _ h₂
      have h := Polynomial.resultant_map_map F₁ F₂ F₁.natDegree F₂.natDegree
        (Int.castRingHom (ZMod 2))
      rw [hd1, hd2]
      exact h.symm
    have hne : Polynomial.resultant (F₁.map (Int.castRingHom (ZMod 2)))
        (F₂.map (Int.castRingHom (ZMod 2))) ≠ 0 :=
      Polynomial.resultant_ne_zero _ _ hcop
    have h1 : ((Polynomial.resultant F₁ F₂ : ℤ) : ZMod 2) = 1 := by
      rw [hmap]
      have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact h2 _ hne
    have h3 : ((Polynomial.resultant F₁ F₂ : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2) := by
      rw [h1]; decide
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp h3)
    exact ⟨-k, by omega⟩
  rw [hR, mul_one]

/-- Multiplicativity of the signed discriminant modulo `8` over a finite product. -/
private theorem signedDisc_prod_mod8 {ι : Type*} [DecidableEq ι] (S : Finset ι) (P : ι → ℤ[X])
    (hmon : ∀ i ∈ S, (P i).Monic) (hdeg : ∀ i ∈ S, 1 ≤ (P i).natDegree)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      IsCoprime ((P i).map (Int.castRingHom (ZMod 2)))
        ((P j).map (Int.castRingHom (ZMod 2)))) :
    (signedDisc (∏ i ∈ S, P i) : ZMod 8) = ∏ i ∈ S, (signedDisc (P i) : ZMod 8) := by
  induction S using Finset.induction with
  | empty =>
    simp [signedDisc, signedDiscAux]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    by_cases hs : s = ∅
    · subst hs
      simp
    · have hmon' : (∏ i ∈ s, P i).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i hi => hmon i (Finset.mem_insert_of_mem hi)
      have hdeg' : 1 ≤ (∏ i ∈ s, P i).natDegree := by
        rw [Polynomial.natDegree_prod_of_monic _ _
          fun i hi => hmon i (Finset.mem_insert_of_mem hi)]
        obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have h1 : 1 ≤ (P b).natDegree := hdeg b (Finset.mem_insert_of_mem hb)
        have h2 : (P b).natDegree ≤ ∑ i ∈ s, (P i).natDegree :=
          Finset.single_le_sum (f := fun i => (P i).natDegree) (fun i _ => Nat.zero_le _) hb
        omega
      have hcop' : IsCoprime ((P a).map (Int.castRingHom (ZMod 2)))
          ((∏ i ∈ s, P i).map (Int.castRingHom (ZMod 2))) := by
        rw [Polynomial.map_prod]
        exact IsCoprime.prod_right fun i hi =>
          hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
            (fun h => has (h ▸ hi))
      rw [signedDisc_mul_mod8 (hmon a (Finset.mem_insert_self a s)) hmon'
        (hdeg a (Finset.mem_insert_self a s)) hdeg' hcop']
      rw [ih (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
        (fun i hi => hdeg i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)]

private theorem prod_five_pow {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℕ) :
    ∏ i ∈ S, (if d i % 2 = 0 then (5 : ZMod 8) else 1) =
      if (S.filter (fun i => d i % 2 = 0)).card % 2 = 0 then 1 else 5 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, ih, Finset.filter_insert]
    set m := (s.filter (fun i => d i % 2 = 0)).card
    have hnotmem : a ∉ s.filter (fun i => d i % 2 = 0) :=
      fun h => has (Finset.mem_filter.mp h).1
    by_cases h : d a % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem hnotmem]
      by_cases hc : m % 2 = 0
      · rw [ite_eq_left hc, ite_eq_right (by omega : ¬((m + 1) % 2 = 0))]
        decide
      · rw [ite_eq_right hc, ite_eq_left (by omega : (m + 1) % 2 = 0)]
        decide
    · rw [ite_eq_right h, ite_eq_right h]
      by_cases hc : m % 2 = 0
      · rw [ite_eq_left hc]
        decide
      · rw [ite_eq_right hc]
        decide

private theorem sum_odd_card {ι : Type*} [DecidableEq ι] (S : Finset ι) (d : ι → ℕ) :
    (∑ i ∈ S, (1 + d i)) % 2 = (S.filter (fun i => d i % 2 = 0)).card % 2 := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.filter_insert]
    by_cases h : d a % 2 = 0
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp [has]), Nat.add_mod, ih]
      omega
    · rw [ite_eq_right h, Nat.add_mod, ih]
      omega

private theorem neg_one_pow_mod (m : ℕ) : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m % 2) := by
  conv_lhs => rw [← Nat.mod_add_div m 2]
  rw [pow_add, pow_mul]
  have h : (-1 : ℤ) ^ 2 = 1 := by decide
  rw [h, one_pow, mul_one]

private theorem nodup_factors_of_squarefree {f : (ZMod 2)[X]} (hfm : f.Monic)
    (hsq : Squarefree f) : (UniqueFactorizationMonoid.factors f).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro P
  by_contra hgt
  have h2 : 2 ≤ (UniqueFactorizationMonoid.factors f).count P := by omega
  have hmem : P ∈ UniqueFactorizationMonoid.factors f :=
    Multiset.one_le_count_iff_mem.mp (by omega)
  have hle : Multiset.replicate 2 P ≤ UniqueFactorizationMonoid.factors f := by
    rw [Multiset.le_iff_count]
    intro Q
    by_cases hQP : Q = P
    · subst hQP; simp; omega
    · simp [hQP]
  have hdvd : P * P ∣ (UniqueFactorizationMonoid.factors f).prod := by
    have := Multiset.prod_dvd_prod_of_le hle
    simpa [Multiset.prod_replicate] using this
  have hassoc := UniqueFactorizationMonoid.factors_prod hfm.ne_zero
  obtain ⟨c, hc⟩ := hassoc
  have hc1 : (c : (ZMod 2)[X]) = 1 := eq_one_of_isUnit_zmod2_poly c.isUnit
  have hprod' : (UniqueFactorizationMonoid.factors f).prod = f := by
    calc (UniqueFactorizationMonoid.factors f).prod
        = (UniqueFactorizationMonoid.factors f).prod * ↑c := by rw [hc1, mul_one]
      _ = f := hc
  have hPPdvd : P * P ∣ f := by rw [← hprod']; exact hdvd
  have hirrP : Irreducible P := UniqueFactorizationMonoid.irreducible_of_factor P hmem
  exact hirrP.not_isUnit (hsq P hPPdvd)

private theorem prod_factors_toFinset {f : (ZMod 2)[X]} (hfm : f.Monic)
    (hnodup : (UniqueFactorizationMonoid.factors f).Nodup) :
    ∏ P ∈ (UniqueFactorizationMonoid.factors f).toFinset, P = f := by
  have hassoc := UniqueFactorizationMonoid.factors_prod hfm.ne_zero
  obtain ⟨c, hc⟩ := hassoc
  have hc1 : (c : (ZMod 2)[X]) = 1 := eq_one_of_isUnit_zmod2_poly c.isUnit
  have hprod' : (UniqueFactorizationMonoid.factors f).prod = f := by
    calc (UniqueFactorizationMonoid.factors f).prod
        = (UniqueFactorizationMonoid.factors f).prod * ↑c := by rw [hc1, mul_one]
      _ = f := hc
  rw [Finset.prod_eq_multiset_prod]
  simp only [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup, Multiset.map_id']
  exact hprod'

/-- **Step 5.**  The full unconditional Stickelberger--Swan--Dalén theorem. -/
theorem stickelberger_swan_mod8_unconditional (F : ℤ[X]) (hF : F.Monic)
    (hsq : Squarefree (F.map (Int.castRingHom (ZMod 2)))) :
    (signedDisc F : ZMod 8) =
      if dalenInv (F.map (Int.castRingHom (ZMod 2))) = 0 then 1 else 5 := by
  let f : (ZMod 2)[X] := F.map (Int.castRingHom (ZMod 2))
  have hfm : f.Monic := hF.map (Int.castRingHom (ZMod 2))
  have hfdeg : f.natDegree = F.natDegree := natDegree_map_of_monic _ hF
  have hsqf : Squarefree f := hsq
  by_cases hn0 : F.natDegree = 0
  · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF hn0
    have hf1 : f = 1 := by
      change F.map (Int.castRingHom (ZMod 2)) = 1
      rw [hF1, Polynomial.map_one]
    have hsd : signedDisc F = 1 := by
      rw [hF1]; unfold signedDisc signedDiscAux; simp
    have hd : dalenInv f = 0 := by
      rw [hf1]; unfold dalenInv
      rw [UniqueFactorizationMonoid.factors_one]
      simp
    change (signedDisc F : ZMod 8) = if dalenInv f = 0 then 1 else 5
    rw [hsd, hd]
    decide
  · have hn : 1 ≤ F.natDegree := by omega
    set S := (UniqueFactorizationMonoid.factors f).toFinset
    have hnodup : (UniqueFactorizationMonoid.factors f).Nodup :=
      nodup_factors_of_squarefree hfm hsqf
    have hirr : ∀ P ∈ S, Irreducible P := fun P hP =>
      UniqueFactorizationMonoid.irreducible_of_factor P (Multiset.mem_toFinset.mp hP)
    have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_irreducible_zmod2 (hirr P hP)
    have hSdeg : ∀ P ∈ S, 1 ≤ P.natDegree := fun P hP => natDegree_pos_of_irreducible (hirr P hP)
    have hprod : ∏ P ∈ S, P = f := prod_factors_toFinset hfm hnodup
    let G : ℤ[X] := ∏ P ∈ S, liftZMod2 P
    have hGmon : G.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun P hP => liftZMod2_monic P (hSmon P hP)
    have hGdeg : G.natDegree = f.natDegree := by
      simp only [G]
      rw [Polynomial.natDegree_prod_of_monic _ _ fun P hP => liftZMod2_monic P (hSmon P hP)]
      have h1 : (∑ P ∈ S, (liftZMod2 P).natDegree) = ∑ P ∈ S, P.natDegree :=
        Finset.sum_congr rfl fun P hP => liftZMod2_natDegree P (hSmon P hP)
      rw [h1, ← Polynomial.natDegree_prod_of_monic _ _ hSmon, hprod]
    have hGmap : G.map (Int.castRingHom (ZMod 2)) = f := by
      simp only [G, Polynomial.map_prod, liftZMod2_map]
      exact hprod
    have hcop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q →
        IsCoprime ((liftZMod2 P).map (Int.castRingHom (ZMod 2)))
          ((liftZMod2 Q).map (Int.castRingHom (ZMod 2))) := by
      intro P hP Q hQ hne
      rw [liftZMod2_map, liftZMod2_map]
      exact isCoprime_of_ne_irreducible (hirr P hP) (hirr Q hQ) hne
    have h1 : (signedDisc F : ZMod 8) = (signedDisc G : ZMod 8) :=
      signedDisc_mod8_lift_invariant hF hGmon (by omega) (hGmap.symm) hsq
    have h2 : (signedDisc G : ZMod 8) = ∏ P ∈ S, (signedDisc (liftZMod2 P) : ZMod 8) :=
      signedDisc_prod_mod8 S (fun P => liftZMod2 P)
        (fun P hP => liftZMod2_monic P (hSmon P hP))
        (fun P hP => by rw [liftZMod2_natDegree P (hSmon P hP)]; exact hSdeg P hP) hcop
    have h3 : ∏ P ∈ S, (signedDisc (liftZMod2 P) : ZMod 8) =
        ∏ P ∈ S, (if P.natDegree % 2 = 0 then (5 : ZMod 8) else 1) := by
      refine Finset.prod_congr rfl fun P hP => ?_
      have hirrP : Irreducible ((liftZMod2 P).map (Int.castRingHom (ZMod 2))) := by
        rw [liftZMod2_map]; exact hirr P hP
      have h := stickelberger_irreducible_mod8 (liftZMod2_monic P (hSmon P hP)) hirrP
      have hmapdeg : ((liftZMod2 P).map (Int.castRingHom (ZMod 2))).natDegree = P.natDegree := by
        rw [liftZMod2_map]
      rw [hmapdeg] at h
      exact h
    have h4 : ∏ P ∈ S, (if P.natDegree % 2 = 0 then (5 : ZMod 8) else 1) =
        if (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 = 0 then 1 else 5 :=
      prod_five_pow S (fun P => P.natDegree)
    have h5 : dalenInv f = ((S.filter (fun P => P.natDegree % 2 = 0)).card : ZMod 2) := by
      unfold dalenInv
      have hcard : (S.filter (fun P => P.natDegree % 2 = 0)).card =
          ((UniqueFactorizationMonoid.factors f).filter
            (fun P => P.natDegree % 2 = 0)).card := by
        rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup.filter _)]
      rw [hcard]
    change (signedDisc F : ZMod 8) = if dalenInv f = 0 then 1 else 5
    rw [h1, h2, h3, h4]
    by_cases hc : (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 = 0
    · have h5' : dalenInv f = 0 := by
        rw [h5]; exact (natCast_zmod2_eq_zero_iff _).mpr hc
      rw [ite_eq_left hc, ite_eq_left h5']
    · have h5' : dalenInv f ≠ 0 := by
        rw [h5]; exact mt (natCast_zmod2_eq_zero_iff _).mp hc
      rw [ite_eq_right hc, ite_eq_right h5']

/-- **Step 5.**  The Möbius-function form of the Stickelberger--Swan--Dalén theorem. -/
theorem stickelberger_moebius_from_signedDisc_mod8 (F : ℤ[X]) (hF : F.Monic)
    (hsq : Squarefree (F.map (Int.castRingHom (ZMod 2)))) :
    (if (signedDisc F : ZMod 8) = 1 then (1 : ℤ) else -1) =
      UniqueFactorizationMonoid.moebius (F.map (Int.castRingHom (ZMod 2))) *
        (-1 : ℤ) ^ F.natDegree := by
  let f : (ZMod 2)[X] := F.map (Int.castRingHom (ZMod 2))
  have hfm : f.Monic := hF.map (Int.castRingHom (ZMod 2))
  have hfdeg : f.natDegree = F.natDegree := natDegree_map_of_monic _ hF
  have hsqf : Squarefree f := hsq
  set S := (UniqueFactorizationMonoid.factors f).toFinset
  have hnodup : (UniqueFactorizationMonoid.factors f).Nodup :=
    nodup_factors_of_squarefree hfm hsqf
  have hirr : ∀ P ∈ S, Irreducible P := fun P hP =>
    UniqueFactorizationMonoid.irreducible_of_factor P (Multiset.mem_toFinset.mp hP)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_irreducible_zmod2 (hirr P hP)
  have hprod : ∏ P ∈ S, P = f := prod_factors_toFinset hfm hnodup
  have hdeg : f.natDegree = ∑ P ∈ S, P.natDegree := by
    rw [← hprod, Polynomial.natDegree_prod_of_monic _ _ hSmon]
  have hcard : (UniqueFactorizationMonoid.factors f).card = S.card :=
    (Multiset.toFinset_card_of_nodup hnodup).symm
  have hpar : (S.card + f.natDegree) % 2 =
      (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 := by
    rw [hdeg]
    have h1 : S.card + ∑ P ∈ S, P.natDegree = ∑ P ∈ S, (1 + P.natDegree) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, add_comm]
    rw [h1]
    exact sum_odd_card S (fun P => P.natDegree)
  have hmoeb : UniqueFactorizationMonoid.moebius f =
      (-1 : ℤ) ^ (UniqueFactorizationMonoid.factors f).card := hsqf.moebius_eq
  have hsign : (-1 : ℤ) ^ (S.card + f.natDegree) =
      (-1 : ℤ) ^ ((S.filter (fun P => P.natDegree % 2 = 0)).card) := by
    rw [neg_one_pow_mod (S.card + f.natDegree),
      neg_one_pow_mod ((S.filter (fun P => P.natDegree % 2 = 0)).card), hpar]
  have hsd := stickelberger_swan_mod8_unconditional F hF hsq
  change (if (signedDisc F : ZMod 8) = 1 then (1 : ℤ) else -1) =
    UniqueFactorizationMonoid.moebius f * (-1 : ℤ) ^ F.natDegree
  rw [hmoeb, hcard, ← hfdeg, ← pow_add, hsign]
  by_cases hc : (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 = 0
  · have h5 : dalenInv f = 0 := by
      unfold dalenInv
      have hcardf : (S.filter (fun P => P.natDegree % 2 = 0)).card =
          ((UniqueFactorizationMonoid.factors f).filter
            (fun P => P.natDegree % 2 = 0)).card := by
        rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup.filter _)]
      rw [← hcardf]
      exact (natCast_zmod2_eq_zero_iff _).mpr hc
    have hsd1 : (signedDisc F : ZMod 8) = 1 := by
      rw [hsd]; exact ite_eq_left h5
    rw [ite_eq_left hsd1, neg_one_pow_mod ((S.filter (fun P => P.natDegree % 2 = 0)).card), hc]
    decide
  · have h5 : dalenInv f ≠ 0 := by
      unfold dalenInv
      have hcardf : (S.filter (fun P => P.natDegree % 2 = 0)).card =
          ((UniqueFactorizationMonoid.factors f).filter
            (fun P => P.natDegree % 2 = 0)).card := by
        rw [← Multiset.toFinset_filter, Multiset.toFinset_card_of_nodup (hnodup.filter _)]
      rw [← hcardf]
      exact mt (natCast_zmod2_eq_zero_iff _).mp hc
    have hsd5 : (signedDisc F : ZMod 8) = 5 := by
      rw [hsd]; exact ite_eq_right h5
    have h51 : (5 : ZMod 8) ≠ 1 := by decide
    rw [hsd5, ite_eq_right h51, neg_one_pow_mod ((S.filter (fun P => P.natDegree % 2 = 0)).card)]
    have hmod : (S.filter (fun P => P.natDegree % 2 = 0)).card % 2 = 1 := by omega
    rw [hmod]
    decide

end Char2Chowla.Part13