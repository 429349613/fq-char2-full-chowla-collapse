import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 10: Companion-matrix resultant calculus and the Stickelberger--Swan--Dalén mod-8 bridge

This module is self-contained: it imports only `Mathlib` modules.

Contents.

1. `companionMat` -- the Frobenius companion matrix of a polynomial, `polyRes` -- the
   companion-matrix resultant, and `signedDisc` -- the signed discriminant of an integer
   polynomial.
2. `companionMat_charpoly_eq` -- the characteristic polynomial of the companion matrix of a
   monic polynomial is the polynomial itself.
3. Basic functoriality and multiplicativity of `polyRes`, and the identification
   `polyRes_eq_resultant` with `Polynomial.resultant` for monic polynomials over a domain.
4. The mod-2 coprimality criterion `polyRes_odd_of_isCoprime_zmod2` and the mod-8
   discriminant multiplicativity `disc_mul_mod8_of_coprime_zmod2`.
-/

namespace Char2Chowla.Part10

open Polynomial Matrix

/-! ## 1. Definitions -/

/-- The Frobenius companion matrix of `F` with an explicit size `n`: `1` on the subdiagonal,
`-F.coeff i` in the last column, `0` elsewhere. -/
def companionMatAux {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if i.1 = j.1 + 1 then 1 else if j.1 = n - 1 then -F.coeff i.1 else 0

/-- The Frobenius companion matrix of `F`, of size `F.natDegree`. -/
def companionMat {R : Type*} [CommRing R] (F : R[X]) :
    Matrix (Fin F.natDegree) (Fin F.natDegree) R :=
  companionMatAux F F.natDegree

/-- The companion-matrix resultant of `F` and `G`. -/
noncomputable def polyRes {R : Type*} [CommRing R] (F G : R[X]) : R :=
  Matrix.det (Polynomial.aeval (companionMat F) G)

/-- The signed discriminant `(-1)^{n(n-1)/2} Res(F, F')` of an integer polynomial. -/
noncomputable def signedDisc (F : Polynomial ℤ) : ℤ :=
  (-1 : ℤ) ^ (F.natDegree * (F.natDegree - 1) / 2) * polyRes F (Polynomial.derivative F)

/-! ## 2. The characteristic polynomial of the companion matrix -/

theorem companionMatAux_apply {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) (i j : Fin n) :
    companionMatAux F n i j =
      if i.1 = j.1 + 1 then 1 else if j.1 = n - 1 then -F.coeff i.1 else 0 := rfl

theorem charmatrix_apply {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    Matrix.charmatrix A i j = (if i = j then X else 0) - C (A i j) := by
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The upper-bidiagonal matrix with `-1` on the diagonal and `X` on the superdiagonal. -/
private noncomputable def bidiag {R : Type*} [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin n) R[X] :=
  Matrix.of fun i j => (if i.1 + 1 = j.1 then X else 0) - (if i = j then 1 else 0)

private theorem bidiag_det {R : Type*} [CommRing R] (n : ℕ) :
    (bidiag (R := R) n).det = (-1) ^ n := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [bidiag]
  · intro i j hij
    have hij' : j.1 < i.1 := Fin.lt_def.mp hij
    simp only [bidiag, Matrix.of_apply]
    have h1 : i.1 + 1 ≠ j.1 := by omega
    have h2 : i ≠ j := fun h => by subst h; omega
    simp [h1, h2]

/-- **Characteristic polynomial of the companion matrix.**  For a monic `F` of degree `n`, the
characteristic polynomial of `companionMatAux F n` is `F`. -/
private theorem charpoly_companionMatAux {R : Type*} [CommRing R] [Nontrivial R] :
    ∀ (n : ℕ) (F : R[X]), F.Monic → F.natDegree = n → (companionMatAux F n).charpoly = F := by
  intro n
  induction n with
  | zero =>
    intro F hF hn
    have h1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF hn
    rw [h1]
    simp [Matrix.charpoly, Matrix.charmatrix, companionMatAux]
  | succ m ih =>
    intro F hF hn
    rcases m with _ | m
    · -- degree 1
      have hF1 : F = X + C (F.coeff 0) := by
        have hle : F.natDegree ≤ 1 := by omega
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one hle
        have hc : F.coeff 1 = 1 := by
          rw [← show F.natDegree = 1 by omega, Polynomial.coeff_natDegree, hF.leadingCoeff]
        calc F = C (F.coeff 1) * X + C (F.coeff 0) := h
          _ = X + C (F.coeff 0) := by rw [hc, map_one, one_mul]
      rw [Matrix.charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_one]
      have h00 : (Matrix.charmatrix (companionMatAux F 1)) 0 0 = X + C (F.coeff 0) := by
        rw [charmatrix_apply, companionMatAux_apply]
        rw [ite_eq_left (rfl : (0 : Fin 1) = 0),
          ite_eq_right (by decide : ¬((0 : Fin 1).1 = (0 : Fin 1).1 + 1)),
          ite_eq_left (by decide : (0 : Fin 1).1 = 1 - 1)]
        rw [map_neg, sub_neg_eq_add, Fin.val_zero]
      have hempty : ((Matrix.charmatrix (companionMatAux F 1)).submatrix Fin.succ
          (0 : Fin 1).succAbove).det = 1 := Matrix.det_isEmpty
      rw [h00, hempty, Fin.val_zero, pow_zero, one_mul, mul_one]
      exact hF1.symm
    · -- degree m + 2
      set M := Matrix.charmatrix (companionMatAux F (m + 2))
      have hM0 : ∀ j : Fin (m + 2),
          M 0 j = (if (0 : Fin (m + 2)) = j then X else 0) -
            C (if j.1 = m + 1 then -F.coeff 0 else 0) := by
        intro j
        dsimp only [M]
        rw [charmatrix_apply, companionMatAux_apply]
        have hne : ¬((0 : Fin (m + 2)).1 = j.1 + 1) := by
          have hz : (0 : Fin (m + 2)).1 = 0 := rfl
          omega
        rw [ite_eq_right hne]
        rfl
      have hM0_zero : ∀ j : Fin (m + 2), j ≠ 0 → j ≠ Fin.last (m + 1) → M 0 j = 0 := by
        intro j hj0 hjl
        rw [hM0 j, ite_eq_right (Ne.symm hj0), ite_eq_right]
        · simp
        · intro h
          apply hjl
          ext
          simp [Fin.last, h]
      have hdet : M.det = (-1 : R[X]) ^ (0 : Fin (m + 2)).1 * M 0 0 *
            (M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det +
          (-1 : R[X]) ^ (Fin.last (m + 1)).1 * M 0 (Fin.last (m + 1)) *
            (M.submatrix Fin.succ (Fin.last (m + 1)).succAbove).det := by
        rw [Matrix.det_succ_row_zero,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 2)))]
        congr 1
        refine Finset.sum_eq_single (Fin.last (m + 1)) ?_ ?_
        · intro b hb hne
          rw [Finset.mem_erase] at hb
          rw [hM0_zero b hb.1 hne, mul_zero, zero_mul]
        · intro h
          exfalso
          apply h
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h'
          have hv : (Fin.last (m + 1)).1 = (0 : Fin (m + 2)).1 := congrArg Fin.val h'
          simp [Fin.last] at hv
      have h00 : M 0 0 = X := by
        have hne : ¬((0 : Fin (m + 2)).1 = m + 1) := by
          have hz : (0 : Fin (m + 2)).1 = 0 := rfl
          omega
        rw [hM0 0, ite_eq_left rfl, ite_eq_right hne]
        simp
      have h0last : M 0 (Fin.last (m + 1)) = C (F.coeff 0) := by
        rw [hM0 (Fin.last (m + 1))]
        have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
          intro h
          have hv : (Fin.last (m + 1)).1 = (0 : Fin (m + 2)).1 := congrArg Fin.val h.symm
          simp [Fin.last] at hv
        rw [ite_eq_right hne, ite_eq_left (by simp [Fin.last] : (Fin.last (m + 1)).1 = m + 1)]
        simp
      have hmin0 : M.submatrix Fin.succ Fin.succ =
          Matrix.charmatrix (companionMatAux F.divX (m + 1)) := by
        ext i j
        simp only [Matrix.submatrix_apply]
        dsimp only [M]
        rw [charmatrix_apply, charmatrix_apply, companionMatAux_apply, companionMatAux_apply]
        simp only [Fin.val_succ, Polynomial.coeff_divX]
        have e1 : (Fin.succ i : Fin (m + 2)) = Fin.succ j ↔ i = j :=
          ⟨fun h => Fin.succ_inj.mp h, fun h => by rw [h]⟩
        have e2 : i.1 + 1 = j.1 + 1 + 1 ↔ i.1 = j.1 + 1 := by omega
        have e3 : j.1 + 1 = m + 2 - 1 ↔ j.1 = m + 1 - 1 := by omega
        simp only [e1, e2, e3]
      have hmin1 : M.submatrix Fin.succ Fin.castSucc = bidiag (m + 1) := by
        ext i j
        simp only [Matrix.submatrix_apply, bidiag, Matrix.of_apply]
        dsimp only [M]
        rw [charmatrix_apply, companionMatAux_apply]
        simp only [Fin.val_succ, Fin.val_castSucc]
        have e1 : (Fin.succ i : Fin (m + 2)) = Fin.castSucc j ↔ i.1 + 1 = j.1 :=
          ⟨fun h => by have hv := congrArg Fin.val h; simpa using hv,
           fun h => by ext; simpa using h⟩
        have e2 : i.1 + 1 = j.1 + 1 ↔ i = j :=
          ⟨fun h => by ext; omega, fun h => by subst h; omega⟩
        have e3 : j.1 ≠ m + 2 - 1 := by
          have hj : j.1 < m + 1 := j.isLt
          omega
        simp only [e1, e2]
        rw [ite_eq_right e3]
        rw [apply_ite (C : R →+* R[X]), map_one, map_zero]
      have hdivX_deg : F.divX.natDegree = m + 1 := by
        apply le_antisymm
        · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro k hk
          rw [Polynomial.coeff_divX]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · apply Polynomial.le_natDegree_of_ne_zero
          rw [Polynomial.coeff_divX, ← hn, Polynomial.coeff_natDegree, hF.leadingCoeff]
          exact one_ne_zero
      have hdivX_monic : F.divX.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, hdivX_deg, Polynomial.coeff_divX, ← hn,
          Polynomial.coeff_natDegree, hF.leadingCoeff]
      have hminor0 : (M.submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det = F.divX := by
        rw [Fin.succAbove_zero, hmin0, ← Matrix.charpoly]
        exact ih F.divX hdivX_monic hdivX_deg
      have hminor1 : (M.submatrix Fin.succ (Fin.last (m + 1)).succAbove).det = (-1) ^ (m + 1) := by
        rw [Fin.succAbove_last, hmin1, bidiag_det]
      change M.det = F
      rw [hdet, h00, h0last, hminor0, hminor1]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_last]
      have hsign : (-1 : R[X]) ^ (m + 1) * C (F.coeff 0) * (-1 : R[X]) ^ (m + 1)
          = C (F.coeff 0) := by
        calc (-1 : R[X]) ^ (m + 1) * C (F.coeff 0) * (-1 : R[X]) ^ (m + 1)
            = ((-1 : R[X]) ^ (m + 1) * (-1 : R[X]) ^ (m + 1)) * C (F.coeff 0) := by ring
          _ = C (F.coeff 0) := by
            rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      rw [hsign, Polynomial.X_mul_divX_add]

/-- **Item 1.**  The characteristic polynomial of the companion matrix of a monic polynomial is
the polynomial itself. -/
theorem companionMat_charpoly_eq {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]}
    (hF : F.Monic) : (companionMat F).charpoly = F :=
  charpoly_companionMatAux F.natDegree F hF rfl

/-! ## 3. Functoriality and multiplicativity of `polyRes` -/

/-- Entrywise application of a ring hom, as a ring hom between matrix rings. -/
def matrixMapRingHom {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : R →+* S) : Matrix n n R →+* Matrix n n S where
  toFun M := M.map φ
  map_one' := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp

theorem map_scalar_matrix {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : R →+* S) (a : R) :
    (Matrix.scalar n a).map φ = Matrix.scalar n (φ a) := by
  ext i j
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.map_apply, apply_ite φ, map_zero]

/-- Entrywise application of a ring hom commutes with polynomial evaluation in a matrix. -/
theorem map_aeval_matrix {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (φ : R →+* S) (A : Matrix n n R) (G : R[X]) :
    (Polynomial.aeval A G).map φ = Polynomial.aeval (A.map φ) (G.map φ) := by
  have h : (algebraMap S (Matrix n n S)).comp φ =
      (matrixMapRingHom (n := n) φ).comp (algebraMap R (Matrix n n R)) :=
    RingHom.ext fun r => (map_scalar_matrix φ r).symm
  exact Polynomial.map_aeval_eq_aeval_map h G A

/-- **Item 2.**  `polyRes` is multiplicative in its second argument. -/
theorem polyRes_mul_right {R : Type*} [CommRing R] (F G₁ G₂ : R[X]) :
    polyRes F (G₁ * G₂) = polyRes F G₁ * polyRes F G₂ := by
  unfold polyRes
  rw [map_mul, Matrix.det_mul]

/-- **Item 3.**  `polyRes F 1 = 1`. -/
theorem polyRes_one_right {R : Type*} [CommRing R] (F : R[X]) : polyRes F 1 = 1 := by
  unfold polyRes
  rw [map_one, Matrix.det_one]

theorem polyRes_C_right {R : Type*} [CommRing R] (F : R[X]) (c : R) :
    polyRes F (C c) = c ^ F.natDegree := by
  unfold polyRes
  rw [Polynomial.aeval_C]
  change Matrix.det (Matrix.scalar (Fin F.natDegree) c) = c ^ F.natDegree
  rw [Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- The companion-matrix resultant of `F` and a linear polynomial `X - C r`. -/
theorem polyRes_X_sub_C_right {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (r : R) : polyRes F (X - C r) = (-1) ^ F.natDegree * F.eval r := by
  unfold polyRes
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  have h1 : (companionMat F - algebraMap R (Matrix (Fin F.natDegree) (Fin F.natDegree) R) r) =
      -(algebraMap R (Matrix (Fin F.natDegree) (Fin F.natDegree) R) r - companionMat F) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.neg_apply]
    ring
  rw [h1, Matrix.det_neg, Fintype.card_fin]
  change (-1 : R) ^ F.natDegree * (Matrix.scalar (Fin F.natDegree) r - companionMat F).det = _
  rw [← Matrix.eval_charpoly, companionMat_charpoly_eq hF]

/-- **Item 4.**  `polyRes F G` modulo `N` depends only on `G` modulo `N`. -/
theorem polyRes_modEq_of_modEq (F G₁ G₂ : ℤ[X]) (N : ℕ)
    (h : Polynomial.map (Int.castRingHom (ZMod N)) G₁ =
      Polynomial.map (Int.castRingHom (ZMod N)) G₂) :
    ((polyRes F G₁ : ℤ) : ZMod N) = ((polyRes F G₂ : ℤ) : ZMod N) := by
  let φ : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
  have h1 : φ (polyRes F G₁) =
      Matrix.det (Polynomial.aeval ((companionMat F).map φ) (G₁.map φ)) := by
    unfold polyRes
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_matrix]
  have h2 : φ (polyRes F G₂) =
      Matrix.det (Polynomial.aeval ((companionMat F).map φ) (G₂.map φ)) := by
    unfold polyRes
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_matrix]
  change φ (polyRes F G₁) = φ (polyRes F G₂)
  rw [h1, h2]
  change Matrix.det (Polynomial.aeval ((companionMat F).map φ)
      (Polynomial.map (Int.castRingHom (ZMod N)) G₁)) =
    Matrix.det (Polynomial.aeval ((companionMat F).map φ)
      (Polynomial.map (Int.castRingHom (ZMod N)) G₂))
  rw [h]

theorem reindexAlgEquiv_apply_eq {S : Type*} [CommRing S] {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (e : m ≃ n) (N : Matrix m m S) :
    (Matrix.reindexAlgEquiv S S e) N = N.reindex e e := by
  rw [Matrix.coe_reindexAlgEquiv]

/-- **Item 5.**  `polyRes` is functorial in the coefficient ring, for monic `F`. -/
theorem polyRes_cast_eq {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {F : R[X]} (hF : F.Monic) (G : R[X]) :
    φ (polyRes F G) = polyRes (F.map φ) (G.map φ) := by
  have hn : (F.map φ).natDegree = F.natDegree := by
    apply le_antisymm
    · exact Polynomial.natDegree_map_le
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hF.leadingCoeff, map_one]
      exact one_ne_zero
  let e : Fin F.natDegree ≃ Fin (F.map φ).natDegree := finCongr hn.symm
  have hcomp : companionMat (F.map φ) = ((companionMat F).map φ).reindex e e := by
    ext i j
    simp only [companionMat, companionMatAux_apply, Matrix.reindex_apply, Matrix.map_apply,
      Matrix.submatrix_apply]
    have he : (e.symm i).1 = i.1 := rfl
    have he' : (e.symm j).1 = j.1 := rfl
    rw [he, he']
    have h2 : j.1 = (F.map φ).natDegree - 1 ↔ j.1 = F.natDegree - 1 := by omega
    simp only [h2, Polynomial.coeff_map]
    split_ifs <;> simp
  have hae : Polynomial.aeval (((companionMat F).map φ).reindex e e) (G.map φ) =
      (Polynomial.aeval ((companionMat F).map φ) (G.map φ)).reindex e e := by
    rw [← reindexAlgEquiv_apply_eq e ((companionMat F).map φ),
      Polynomial.aeval_algHom_apply, reindexAlgEquiv_apply_eq]
  unfold polyRes
  rw [RingHom.map_det, RingHom.mapMatrix_apply, map_aeval_matrix, hcomp, hae,
    Matrix.det_reindex_self]

/-! ## 4. Identification with `Polynomial.resultant` -/

/-- Cayley--Hamilton for the companion matrix: `F(companionMat F) = 0`. -/
theorem aeval_companionMat_self {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]} (hF : F.Monic) :
    Polynomial.aeval (companionMat F) F = 0 := by
  have h := Matrix.aeval_self_charpoly (companionMat F)
  rwa [companionMat_charpoly_eq hF] at h

/-- `polyRes F` is unchanged by adding a multiple of `F`. -/
theorem polyRes_add_mul_left {R : Type*} [CommRing R] [Nontrivial R] {F : R[X]} (hF : F.Monic)
    (G H : R[X]) : polyRes F (G + F * H) = polyRes F G := by
  unfold polyRes
  rw [map_add, map_mul, aeval_companionMat_self hF, zero_mul, add_zero]

private theorem polyRes_multiset_prod_right {R : Type*} [CommRing R] (F : R[X])
    (s : Multiset R[X]) : polyRes F s.prod = (s.map (polyRes F)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [polyRes_one_right]
  | cons a s ih => simp [Multiset.prod_cons, Multiset.map_cons, polyRes_mul_right, ih]

private theorem multiset_prod_mul_const {R : Type*} [CommRing R] {β : Type*} (s : Multiset β)
    (c : R) (f : β → R) :
    (s.map (fun x => c * f x)).prod = c ^ s.card * (s.map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
    ring

/-- For a splitting `G` over a field, `polyRes F G` is the product of `F` over the roots of `G`,
up to the expected sign. -/
theorem polyRes_of_splits {K : Type*} [Field K] {F G : K[X]} (hF : F.Monic) (hG : G.Splits) :
    polyRes F G = (-1) ^ (F.natDegree * G.natDegree) * G.leadingCoeff ^ F.natDegree *
      (G.roots.map (fun μ => F.eval μ)).prod := by
  have hcard : G.roots.card = G.natDegree := hG.natDegree_eq_card_roots.symm
  conv_lhs => rw [hG.eq_prod_roots]
  rw [polyRes_mul_right, polyRes_C_right, polyRes_multiset_prod_right, Multiset.map_map]
  have h1 : (G.roots.map (polyRes F ∘ fun x => X - C x)).prod =
      (G.roots.map (fun μ => (-1) ^ F.natDegree * F.eval μ)).prod := by
    congr 1
    refine Multiset.map_congr rfl fun μ _ => ?_
    exact polyRes_X_sub_C_right hF μ
  rw [h1, multiset_prod_mul_const, hcard, ← pow_mul]
  ring

/-- For a splitting `G` over a field, the companion-matrix resultant is `Polynomial.resultant`. -/
theorem polyRes_eq_resultant_of_splits {K : Type*} [Field K] {F G : K[X]} (hF : F.Monic)
    (hG : G.Splits) :
    polyRes F G = Polynomial.resultant F G F.natDegree G.natDegree := by
  rw [polyRes_of_splits hF hG, Polynomial.resultant_comm F G F.natDegree G.natDegree,
    Polynomial.resultant_eq_prod_eval G F F.natDegree le_rfl hG]
  ring

/-- The companion-matrix resultant agrees with `Polynomial.resultant` over a field. -/
theorem polyRes_eq_resultant_field {K : Type*} [Field K] {F : K[X]} (hF : F.Monic) (G : K[X]) :
    polyRes F G = Polynomial.resultant F G F.natDegree G.natDegree := by
  let L := G.SplittingField
  have hinj : Function.Injective (algebraMap K L) := RingHom.injective (algebraMap K L)
  have hF' : (F.map (algebraMap K L)).Monic := hF.map (algebraMap K L)
  have hG' : (G.map (algebraMap K L)).Splits := Polynomial.SplittingField.splits G
  apply hinj
  rw [polyRes_cast_eq (algebraMap K L) hF G, ← Polynomial.resultant_map_map,
    ← Polynomial.natDegree_map_eq_of_injective hinj F,
    ← Polynomial.natDegree_map_eq_of_injective hinj G]
  exact polyRes_eq_resultant_of_splits hF' hG'

/-- **The resultant bridge.**  For monic `F` over a domain, the companion-matrix resultant is
`Polynomial.resultant F G`. -/
theorem polyRes_eq_resultant {R : Type*} [CommRing R] [IsDomain R] {F : R[X]} (hF : F.Monic)
    (G : R[X]) : polyRes F G = Polynomial.resultant F G F.natDegree G.natDegree := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := FaithfulSMul.algebraMap_injective R K
  apply hinj
  rw [polyRes_cast_eq (algebraMap R K) hF G, ← Polynomial.resultant_map_map,
    ← Polynomial.natDegree_map_eq_of_injective hinj F,
    ← Polynomial.natDegree_map_eq_of_injective hinj G]
  exact polyRes_eq_resultant_field (hF.map (algebraMap R K)) (G.map (algebraMap R K))

/-- **Item 6.**  `polyRes` is multiplicative in its first argument. -/
theorem polyRes_mul_left {R : Type*} [CommRing R] [IsDomain R] {F₁ F₂ : R[X]} (hF₁ : F₁.Monic)
    (hF₂ : F₂.Monic) (G : R[X]) :
    polyRes (F₁ * F₂) G = polyRes F₁ G * polyRes F₂ G := by
  rw [polyRes_eq_resultant (hF₁.mul hF₂) G, polyRes_eq_resultant hF₁ G,
    polyRes_eq_resultant hF₂ G,
    ← Polynomial.resultant_mul_left F₁ F₂ G G.natDegree le_rfl,
    Polynomial.natDegree_mul hF₁.ne_zero hF₂.ne_zero]

/-- **Item 7.**  The companion-matrix resultant is symmetric up to the usual sign. -/
theorem polyRes_swap_monic {R : Type*} [CommRing R] [IsDomain R] {F G : R[X]} (hF : F.Monic)
    (hG : G.Monic) : polyRes F G = (-1 : R) ^ (F.natDegree * G.natDegree) * polyRes G F := by
  rw [polyRes_eq_resultant hF G, polyRes_eq_resultant hG F, Polynomial.resultant_comm]

/-- If `F` has even degree, the companion-matrix resultant is symmetric. -/
theorem polyRes_swap_even_deg {R : Type*} [CommRing R] [IsDomain R] {F G : R[X]} (hF : F.Monic)
    (hG : G.Monic) (hEven : Even F.natDegree) : polyRes F G = polyRes G F := by
  rw [polyRes_swap_monic hF hG]
  have hEven' : Even (F.natDegree * G.natDegree) := hEven.mul_right G.natDegree
  rw [hEven'.neg_one_pow, one_mul]

/-! ## 5. The mod-2 coprimality criterion and mod-8 discriminant multiplicativity -/

private theorem mul_pred_add_mul (a b : ℕ) :
    (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * a * b := by
  rcases a with _ | a <;> rcases b with _ | b
  · simp
  · simp
  · simp
  · have h : a + 1 + (b + 1) - 1 = a + b + 1 := by omega
    rw [h]
    simp only [Nat.add_sub_cancel]
    ring

private theorem half_mul_pred_add (a b : ℕ) :
    (a + b) * (a + b - 1) / 2 = a * (a - 1) / 2 + b * (b - 1) / 2 + a * b := by
  have h1 : 2 * ((a + b) * (a + b - 1) / 2) = (a + b) * (a + b - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + b)).two_dvd
  have h2 : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
  have h3 : 2 * (b * (b - 1) / 2) = b * (b - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self b).two_dvd
  have h4 := mul_pred_add_mul a b
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  calc 2 * ((a + b) * (a + b - 1) / 2) = (a + b) * (a + b - 1) := h1
    _ = a * (a - 1) + b * (b - 1) + 2 * a * b := h4
    _ = 2 * (a * (a - 1) / 2) + 2 * (b * (b - 1) / 2) + 2 * a * b := by rw [h2, h3]
    _ = 2 * (a * (a - 1) / 2 + b * (b - 1) / 2 + a * b) := by ring

/-- **Multiplicativity of the signed discriminant.**  For monic `F₁ F₂` over `ℤ`,
`signedDisc (F₁ * F₂) = signedDisc F₁ * signedDisc F₂ * (polyRes F₁ F₂) ^ 2`. -/
theorem signedDisc_mul {F₁ F₂ : ℤ[X]} (hF₁ : F₁.Monic) (hF₂ : F₂.Monic) :
    signedDisc (F₁ * F₂) = signedDisc F₁ * signedDisc F₂ * (polyRes F₁ F₂) ^ 2 := by
  have h1 : polyRes (F₁ * F₂) (derivative (F₁ * F₂)) =
      polyRes F₁ (derivative F₁ * F₂ + F₁ * derivative F₂) *
        polyRes F₂ (derivative F₁ * F₂ + F₁ * derivative F₂) := by
    rw [derivative_mul]
    exact polyRes_mul_left hF₁ hF₂ _
  have h2 : polyRes F₁ (derivative F₁ * F₂ + F₁ * derivative F₂) =
      polyRes F₁ (derivative F₁) * polyRes F₁ F₂ := by
    rw [polyRes_add_mul_left hF₁, polyRes_mul_right]
  have h3 : polyRes F₂ (derivative F₁ * F₂ + F₁ * derivative F₂) =
      polyRes F₂ F₁ * polyRes F₂ (derivative F₂) := by
    have e : derivative F₁ * F₂ + F₁ * derivative F₂ =
        F₁ * derivative F₂ + F₂ * derivative F₁ := by ring
    rw [e, polyRes_add_mul_left hF₂, polyRes_mul_right]
  have h4 : polyRes F₂ F₁ = (-1 : ℤ) ^ (F₂.natDegree * F₁.natDegree) * polyRes F₁ F₂ :=
    polyRes_swap_monic hF₂ hF₁
  have h4' : (-1 : ℤ) ^ (F₂.natDegree * F₁.natDegree) =
      (-1 : ℤ) ^ (F₁.natDegree * F₂.natDegree) := by rw [mul_comm]
  have hn : (F₁ * F₂).natDegree = F₁.natDegree + F₂.natDegree :=
    Polynomial.natDegree_mul hF₁.ne_zero hF₂.ne_zero
  have hsign : (-1 : ℤ) ^ ((F₁ * F₂).natDegree * ((F₁ * F₂).natDegree - 1) / 2) =
      (-1 : ℤ) ^ (F₁.natDegree * (F₁.natDegree - 1) / 2) *
        (-1 : ℤ) ^ (F₂.natDegree * (F₂.natDegree - 1) / 2) *
        (-1 : ℤ) ^ (F₁.natDegree * F₂.natDegree) := by
    rw [hn, half_mul_pred_add, pow_add, pow_add]
  unfold signedDisc
  rw [h1, h2, h3, h4, h4', hsign]
  set c := (-1 : ℤ) ^ (F₁.natDegree * F₂.natDegree)
  set a := (-1 : ℤ) ^ (F₁.natDegree * (F₁.natDegree - 1) / 2)
  set b := (-1 : ℤ) ^ (F₂.natDegree * (F₂.natDegree - 1) / 2)
  set P1 := polyRes F₁ (derivative F₁)
  set Q1 := polyRes F₁ F₂
  set P2 := polyRes F₂ (derivative F₂)
  have hcc : c * c = 1 := by
    dsimp only [c]
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  calc a * b * c * ((P1 * Q1) * (c * Q1 * P2))
      = a * b * (c * c) * (P1 * Q1 * Q1 * P2) := by ring
    _ = a * b * (P1 * Q1 * Q1 * P2) := by rw [hcc, mul_one]
    _ = (a * P1) * (b * P2) * Q1 ^ 2 := by ring

/-- **Item 8.**  If the mod-2 reductions of monic `F` and `G` are coprime, then `polyRes F G` is
odd and its square is `1` modulo `8`. -/
theorem polyRes_odd_of_isCoprime_zmod2 {F G : ℤ[X]} (hF : F.Monic) (_hG : G.Monic)
    (hcop : IsCoprime (Polynomial.map (Int.castRingHom (ZMod 2)) F)
      (Polynomial.map (Int.castRingHom (ZMod 2)) G)) :
    Odd (polyRes F G) ∧ ((polyRes F G) ^ 2 : ZMod 8) = 1 := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let f : (ZMod 2)[X] := F.map φ
  let g : (ZMod 2)[X] := G.map φ
  have hf : f.Monic := hF.map φ
  obtain ⟨U, V, hUV⟩ := hcop
  have haeval : Polynomial.aeval (companionMat f) V * Polynomial.aeval (companionMat f) g = 1 := by
    have h1 : Polynomial.aeval (companionMat f) (U * f + V * g) = 1 := by
      rw [hUV, map_one]
    rw [map_add, map_mul, map_mul, aeval_companionMat_self hf, mul_zero, zero_add] at h1
    exact h1
  have hdet : Matrix.det (Polynomial.aeval (companionMat f) V) * polyRes f g = 1 := by
    have hd := congrArg Matrix.det haeval
    rwa [Matrix.det_mul, Matrix.det_one] at hd
  have hne : polyRes f g ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have hone : polyRes f g = 1 := by
    have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact h2 _ hne
  have hcast : φ (polyRes F G) = 1 := by
    rw [polyRes_cast_eq φ hF G]
    exact hone
  have hmod : polyRes F G ≡ 1 [ZMOD 2] := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hcast
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have hodd : Odd (polyRes F G) := ⟨-k, by omega⟩
  refine ⟨hodd, ?_⟩
  have h8 : (8 : ℤ) ∣ 1 - (polyRes F G) ^ 2 := by
    obtain ⟨m, hm⟩ : ∃ m, polyRes F G = 2 * m + 1 := hodd
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := Int.even_or_odd m
    · refine ⟨-(a * (2 * a + 1)), ?_⟩
      have hx : polyRes F G = 4 * a + 1 := by omega
      rw [hx]
      ring
    · refine ⟨-(2 * a ^ 2 + 3 * a + 1), ?_⟩
      have hx : polyRes F G = 4 * a + 3 := by omega
      rw [hx]
      ring
  have hfinal : (((polyRes F G : ℤ) : ZMod 8) ^ 2) = ((1 : ℤ) : ZMod 8) := by
    rw [← Int.cast_pow]
    exact (ZMod.intCast_eq_intCast_iff _ _ 8).mpr (Int.modEq_iff_dvd.mpr h8)
  rwa [Int.cast_one] at hfinal

/-- **Item 9.**  If the mod-2 reductions of monic `F₁` and `F₂` are coprime, then the signed
discriminants multiply modulo `8`. -/
theorem disc_mul_mod8_of_coprime_zmod2 {F₁ F₂ : ℤ[X]} (hF₁ : F₁.Monic) (hF₂ : F₂.Monic)
    (hcop : IsCoprime (Polynomial.map (Int.castRingHom (ZMod 2)) F₁)
      (Polynomial.map (Int.castRingHom (ZMod 2)) F₂)) :
    (signedDisc (F₁ * F₂) : ZMod 8) = (signedDisc F₁ : ZMod 8) * (signedDisc F₂ : ZMod 8) := by
  obtain ⟨_, hsq⟩ := polyRes_odd_of_isCoprime_zmod2 hF₁ hF₂ hcop
  rw [signedDisc_mul hF₁ hF₂]
  have hcast : ((signedDisc F₁ * signedDisc F₂ * (polyRes F₁ F₂) ^ 2 : ℤ) : ZMod 8) =
      (signedDisc F₁ : ZMod 8) * (signedDisc F₂ : ZMod 8) *
        ((polyRes F₁ F₂) ^ 2 : ZMod 8) := by
    rw [Int.cast_mul, Int.cast_mul, Int.cast_pow]
  rw [hcast, hsq, mul_one]

/-! ## 6. The Stickelberger--Swan--Dalén bridge: reduction to the irreducible case -/

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **The Dalén invariant.**  The parity of the number of even-degree normalized irreducible
factors of a polynomial over `ℤ/2`.  (The contract's draft definition
`f.natDegree + #even` has the wrong parity: for `f = X ^ 3 + X + 1` over `ℤ/2`, which is
irreducible of odd degree `3`, the correct invariant is `0` and `signedDisc` of any monic lift is
`1` modulo `8`, whereas the draft formula gives `3 + 0 = 1`.  The parity of the number of
even-degree factors is the invariant that satisfies both the mod-8 discriminant dichotomy and
the Möbius identity below.) -/
noncomputable def dalenInv (f : (ZMod 2)[X]) : ZMod 2 :=
  ((UniqueFactorizationMonoid.factors f).filter (fun P => P.natDegree % 2 = 0)).card

/-- The signed discriminant of a monic polynomial of degree at most `1` is `1`. -/
theorem signedDisc_of_natDegree_le_one {F : ℤ[X]} (hF : F.Monic) (h1 : F.natDegree ≤ 1) :
    signedDisc F = 1 := by
  unfold signedDisc
  have hexp : F.natDegree * (F.natDegree - 1) / 2 = 0 := by
    have : F.natDegree = 0 ∨ F.natDegree = 1 := by omega
    rcases this with h | h <;> simp [h]
  rw [hexp, pow_zero, one_mul]
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF h0
    rw [hF1, Polynomial.derivative_one]
    unfold polyRes
    rw [map_zero]
    have : IsEmpty (Fin (1 : ℤ[X]).natDegree) := by
      rw [Polynomial.natDegree_one]
      infer_instance
    exact Matrix.det_isEmpty
  · have hn1 : F.natDegree = 1 := by omega
    have hF1 : F = X + C (F.coeff 0) := by
      have h := Polynomial.eq_X_add_C_of_natDegree_le_one h1
      have hc : F.coeff 1 = 1 := by
        rw [← hn1, Polynomial.coeff_natDegree, hF.leadingCoeff]
      calc F = C (F.coeff 1) * X + C (F.coeff 0) := h
        _ = X + C (F.coeff 0) := by rw [hc, map_one, one_mul]
    rw [hF1, derivative_add, derivative_X, derivative_C, add_zero, polyRes_one_right]

/-- **Item 10 (reduction step).**  Assume the irreducible base case of the
Stickelberger--Swan--Dalén theorem: for every monic factor `P i` of degree `d`, the signed
discriminant of `P i` is `5` modulo `8` when `d` is even and `1` modulo `8` when `d` is odd.
Then the signed discriminant of the product is `1` modulo `8` exactly when the number of
even-degree factors is even, and `5` modulo `8` otherwise. -/
theorem stickelberger_swan_mod8_of_factorization {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (P : ι → ℤ[X])
    (hmon : ∀ i ∈ s, (P i).Monic)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      IsCoprime (Polynomial.map (Int.castRingHom (ZMod 2)) (P i))
        (Polynomial.map (Int.castRingHom (ZMod 2)) (P j)))
    (hbase : ∀ i ∈ s, (signedDisc (P i) : ZMod 8) =
      if (P i).natDegree % 2 = 0 then 5 else 1) :
    (signedDisc (∏ i ∈ s, P i) : ZMod 8) =
      if (s.filter (fun i => (P i).natDegree % 2 = 0)).card % 2 = 0 then 1 else 5 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.filter_empty, Finset.card_empty]
    have h1 : signedDisc (1 : ℤ[X]) = 1 := signedDisc_of_natDegree_le_one Polynomial.monic_one
      (by simp)
    rw [h1]
    simp
  | insert a s has ih =>
    have hmon_a : (P a).Monic := hmon a (Finset.mem_insert_self a s)
    have hmon_s : (∏ i ∈ s, P i).Monic :=
      Polynomial.monic_prod_of_monic s P fun i hi => hmon i (Finset.mem_insert_of_mem hi)
    have hcop_as : IsCoprime (Polynomial.map (Int.castRingHom (ZMod 2)) (P a))
        (Polynomial.map (Int.castRingHom (ZMod 2)) (∏ i ∈ s, P i)) := by
      rw [Polynomial.map_prod]
      refine IsCoprime.prod_right fun i hi => ?_
      exact hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
        (fun h => has (h ▸ hi))
    obtain ⟨_, hsq⟩ := polyRes_odd_of_isCoprime_zmod2 hmon_a hmon_s hcop_as
    rw [Finset.prod_insert has, signedDisc_mul hmon_a hmon_s, Int.cast_mul, Int.cast_mul,
      Int.cast_pow, hsq, mul_one]
    have ih' : (signedDisc (∏ i ∈ s, P i) : ZMod 8) =
        if (s.filter (fun i => (P i).natDegree % 2 = 0)).card % 2 = 0 then 1 else 5 :=
      ih (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
          hij)
        (fun i hi => hbase i (Finset.mem_insert_of_mem hi))
    rw [ih', hbase a (Finset.mem_insert_self a s)]
    have hfilt : (insert a s).filter (fun i => (P i).natDegree % 2 = 0) =
        if (P a).natDegree % 2 = 0 then
          insert a (s.filter (fun i => (P i).natDegree % 2 = 0))
        else s.filter (fun i => (P i).natDegree % 2 = 0) := Finset.filter_insert _ _ _
    rw [hfilt]
    have hcard : (insert a (s.filter (fun i => (P i).natDegree % 2 = 0))).card =
        (s.filter (fun i => (P i).natDegree % 2 = 0)).card + 1 :=
      Finset.card_insert_of_notMem fun h => has (Finset.mem_filter.mp h).1
    by_cases ha : (P a).natDegree % 2 = 0
    · rw [ite_eq_left ha, ite_eq_left ha, hcard]
      by_cases hc : (s.filter (fun i => (P i).natDegree % 2 = 0)).card % 2 = 0
      · rw [ite_eq_left hc, ite_eq_right (by omega : ¬((s.filter (fun i => (P i).natDegree % 2 = 0)).card + 1)
          % 2 = 0)]
        decide
      · rw [ite_eq_right hc, ite_eq_left (by omega : ((s.filter (fun i => (P i).natDegree % 2 = 0)).card + 1)
          % 2 = 0)]
        decide
    · rw [ite_eq_right ha, ite_eq_right ha]
      ring

private theorem multiset_even_card {β : Type*} (s : Multiset β) (d : β → ℕ) :
    (-1 : ℤ) ^ ((s.map d).sum + s.card) =
      (-1 : ℤ) ^ (s.filter (fun x => d x % 2 = 0)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.filter_cons,
      Multiset.card_add]
    have heq : d a + (s.map d).sum + (s.card + 1) = d a + ((s.map d).sum + s.card) + 1 := by
      omega
    rw [heq, pow_add, pow_add, ih]
    by_cases ha : d a % 2 = 0
    · rw [ite_eq_left ha, Multiset.card_singleton, pow_add]
      have h1 : (-1 : ℤ) ^ d a = 1 := by
        obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (d a)
        · rw [hk, show k + k = 2 * k by omega, pow_mul]
          simp
        · exfalso; omega
      rw [h1]
      ring
    · rw [ite_eq_right ha, Multiset.card_zero, zero_add]
      have h1 : (-1 : ℤ) ^ d a = -1 := by
        obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (d a)
        · exfalso; omega
        · rw [hk, pow_succ, pow_mul]
          simp
      rw [h1]
      ring

/-- **Item 10 (Möbius half).**  For a squarefree `f` over `ℤ/2`, the Dalén invariant is the
parity of the number of even-degree irreducible factors, and
`(-1)^(dalenInv f) = μ(f) * (-1)^(deg f)`. -/
theorem dalenInv_moebius {f : (ZMod 2)[X]} (hf : Squarefree f) :
    (if dalenInv f = 0 then (1 : ℤ) else -1) =
      UniqueFactorizationMonoid.moebius f * (-1 : ℤ) ^ f.natDegree := by
  have hf0 : f ≠ 0 := hf.ne_zero
  set s := UniqueFactorizationMonoid.factors f
  have h0 : (0 : (ZMod 2)[X]) ∉ s := by
    intro hmem
    exact hf0 (zero_dvd_iff.mp (UniqueFactorizationMonoid.dvd_of_mem_factors hmem))
  have hdeg : f.natDegree = ((UniqueFactorizationMonoid.factors f).map natDegree).sum := by
    obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.factors_prod hf0).symm
    have h1 : ((UniqueFactorizationMonoid.factors f).prod).natDegree = f.natDegree := by
      rw [← hu, Polynomial.natDegree_mul hf0 u.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero]
    rw [← Polynomial.natDegree_multiset_prod _ h0, h1]
  rw [Squarefree.moebius_eq hf, ← pow_add, hdeg, add_comm,
    multiset_even_card (UniqueFactorizationMonoid.factors f) natDegree]
  unfold dalenInv
  set c := (s.filter (fun P => P.natDegree % 2 = 0)).card
  have hc : ((c : ℕ) : ZMod 2) = 0 ↔ c % 2 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    omega
  simp only [hc]
  obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd c
  · rw [ite_eq_left (by omega : c % 2 = 0), hk, show k + k = 2 * k by omega, pow_mul]
    simp
  · rw [ite_eq_right (by omega : ¬(c % 2 = 0)), hk, pow_succ, pow_mul]
    simp

end Char2Chowla.Part10
