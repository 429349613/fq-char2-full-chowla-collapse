import Char2Chowla.Part8WittHenselMod8
import Char2Chowla.Part10StickelbergerResultantBridge
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part15bFinitePlaceEulerCollapse

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Matrix

namespace Char2Chowla.Part15c

/-!
# Part 15c: the per-factor mod-8 Euler bridge

This module discharges the per-factor identification

`polyRes (henselA F̃₀ F̃₁) (frobLift F̃₀ F̃₁) ≡ 1 + 4 · finTrace F₁ R V q  (mod 8)`

for **general** monic lifts `F̃₀, F̃₁ : ℤ[X]`, and instantiates
`Part15b.finite_place_polyRes_mod8_quadratic_coset_of_bridge` with it.

The proof follows three steps.

1. **Explicit `X` over `ℤ`.**  Writing `A = henselA F̃₀ F̃₁`, `Ā = A mod 8` and choosing a
   Bézout inverse `a` of `F̃₀ mod 8` modulo `Ā`, the matrix
   `X := aeval (companionMat A) P_Z`, where `P_Z` is the `0/1/…/7`-lift of
   `P_X := -(a · a · T · A₁) ∈ (ZMod 8)[X]`, satisfies
   `polyRes A F̃ ≡ 1 + 2 Tr X + 4 (Tr Y + e₂ X) (mod 8)` with `Tr X`, `Tr Y` even.
2. **Exact integer trace.**  `Tr X = 2 · resInf (D_A · P_Z) A` over `ℤ`, so
   `(Tr X / 2) mod 2 = resInf (D_A mod 2 · P_Z mod 2) (F₁²)`, which is the first summand of
   `finTrace`.
3. **Exact `e₂(X) mod 2`.**  Using `charpoly (aeval (companionMat (F₁²)) p) =
   charpoly (aeval (companionMat F₁) p) ^ 2` (proved through `polyRes` multiplicativity), we
   get `e₂(X) mod 2 = resInf (F₁' · P_Z mod 2) F₁`, the second summand of `finTrace`.
-/

/-! ## 0. Elementary helpers -/

/-- `resInf` only depends on the class of the numerator modulo `A`. -/
private lemma resInf_eq_of_dvd {N₁ N₂ A : (ZMod 2)[X]} (hA : A.Monic) (h1 : 1 ≤ A.natDegree)
    (h : A ∣ N₁ - N₂) : Part11.resInf N₁ A = Part11.resInf N₂ A := by
  obtain ⟨c, hc⟩ := h
  have hN : N₁ = N₂ + A * c := by linear_combination hc
  rw [hN, Part11.resInf_add]
  have hz : Part11.resInf (A * c) A = 0 := by
    rw [Part11.resInf_eq_coeff h1, (Polynomial.modByMonic_eq_zero_iff_dvd hA).mpr ⟨c, rfl⟩,
      Polynomial.coeff_zero]
  rw [hz, add_zero]

/-- The characteristic-2 variant: `A ∣ N₁ + N₂` also suffices. -/
private lemma resInf_eq_of_dvd_add {N₁ N₂ A : (ZMod 2)[X]} (hA : A.Monic) (h1 : 1 ≤ A.natDegree)
    (h : A ∣ N₁ + N₂) : Part11.resInf N₁ A = Part11.resInf N₂ A := by
  refine resInf_eq_of_dvd hA h1 ?_
  have hneg : -N₂ = N₂ :=
    neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero N₂)
  rw [sub_eq_add_neg, hneg]
  exact h

/-- `1 + 4 n` modulo `8` is `1` or `5` according to the parity of `n`. -/
private lemma one_add_four_eq (n : ℤ) :
    ((1 + 4 * n : ℤ) : ZMod 8) = if ((n : ℤ) : ZMod 2) = 0 then 1 else 5 := by
  have hcases : ((n : ℤ) : ZMod 2) = 0 ∨ ((n : ℤ) : ZMod 2) ≠ 0 := by
    by_cases h : ((n : ℤ) : ZMod 2) = 0
    · exact Or.inl h
    · exact Or.inr h
  rcases hcases with h0 | h1
  · simp only [h0, eq_self, ↓reduceIte]
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h3 : (1 + 4 * (k + k) : ℤ) = 1 + 8 * k := by ring
      rw [h3]
      push_cast
      have h8 : (8 : ZMod 8) = 0 := by decide
      rw [h8, zero_mul, add_zero]
    · have h2 : ((2 * k + 1 : ℤ) : ZMod 2) = 1 := by
        push_cast
        have h2' : (2 : ZMod 2) = 0 := by decide
        rw [h2', zero_mul, zero_add]
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      exact absurd (h2.symm.trans h0) h10
  · simp only [h1, ↓reduceIte]
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h2 : ((k + k : ℤ) : ZMod 2) = 0 := by
        have : (k + k : ℤ) = 2 * k := by ring
        rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨k, by ring⟩
      exact absurd h2 h1
    · have h3 : (1 + 4 * (2 * k + 1) : ℤ) = 5 + 8 * k := by ring
      rw [h3]
      push_cast
      have h8 : (8 : ZMod 8) = 0 := by decide
      rw [h8, zero_mul, add_zero]

/-! ## 1. The characteristic polynomial of a polynomial in a companion matrix -/

/-- The companion matrix commutes with coefficient-wise ring maps, up to reindexing. -/
private lemma companionMat_map {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (φ : R →+* S) {B : R[X]} (hB : B.Monic) :
    Part10.companionMat (B.map φ) =
      ((Part10.companionMat B).map φ).reindex (finCongr (hB.natDegree_map φ).symm)
        (finCongr (hB.natDegree_map φ).symm) := by
  have hn : (B.map φ).natDegree = B.natDegree := hB.natDegree_map φ
  let e : Fin B.natDegree ≃ Fin (B.map φ).natDegree := finCongr hn.symm
  ext i j
  simp only [Part10.companionMat, Part10.companionMatAux_apply, Matrix.reindex_apply,
    Matrix.map_apply, Matrix.submatrix_apply]
  have he : (e.symm i).1 = i.1 := rfl
  have he' : (e.symm j).1 = j.1 := rfl
  rw [he, he']
  have h2 : j.1 = (B.map φ).natDegree - 1 ↔ j.1 = B.natDegree - 1 := by omega
  simp only [h2, Polynomial.coeff_map]
  split_ifs <;> simp

/-- `polyRes` over `R[X]` of `B.map C` is the determinant of `G` evaluated at the entrywise
`C`-lift of `companionMat B`. -/
private lemma polyRes_map_C {R : Type*} [CommRing R] [Nontrivial R] {B : R[X]} (hB : B.Monic)
    (G : R[X][X]) :
    Part10.polyRes (B.map (Polynomial.C : R →+* R[X])) G =
      Matrix.det (Polynomial.aeval ((Part10.companionMat B).map (Polynomial.C : R →+* R[X])) G) := by
  let ι : R →+* R[X] := Polynomial.C
  let e : Fin B.natDegree ≃ Fin (B.map ι).natDegree := finCongr (hB.natDegree_map ι).symm
  unfold Part10.polyRes
  rw [companionMat_map ι hB, ← Part10.reindexAlgEquiv_apply_eq e ((Part10.companionMat B).map ι),
    Polynomial.aeval_algHom_apply, Part10.reindexAlgEquiv_apply_eq, Matrix.det_reindex_self]

/-- **The characteristic polynomial of `p(companionMat B)` as a resultant.**  For a monic `B`,
`charpoly (aeval (companionMat B) p)` is the resultant, computed over the coefficient ring
`R[X]`, of `B.map C` and `C X - p.map C`. -/
private lemma charpoly_aeval_companionMat {R : Type*} [CommRing R] [Nontrivial R] {B : R[X]}
    (hB : B.Monic) (p : R[X]) :
    (Polynomial.aeval (Part10.companionMat B) p).charpoly =
      Part10.polyRes (B.map (Polynomial.C : R →+* R[X]))
        (Polynomial.C (Polynomial.X : R[X]) - p.map (Polynomial.C : R →+* R[X])) := by
  rw [polyRes_map_C hB, map_sub, Polynomial.aeval_C, ← Part10.map_aeval_matrix]
  unfold Matrix.charpoly Matrix.charmatrix
  rfl

/-- **Characteristic polynomial of `p(companionMat (F₁²))`.**  Over `ZMod 2`, for monic `F₁`,
the characteristic polynomial of `p` acting on `(ZMod 2)[X]/(F₁²)` is the square of the
characteristic polynomial of `p` acting on `(ZMod 2)[X]/(F₁)`. -/
private theorem charpoly_aeval_companionMat_sq {F₁ : (ZMod 2)[X]} (hF₁ : F₁.Monic)
    (p : (ZMod 2)[X]) :
    (Polynomial.aeval (Part10.companionMat (F₁ ^ 2)) p).charpoly =
      (Polynomial.aeval (Part10.companionMat F₁) p).charpoly ^ 2 := by
  let ι : ZMod 2 →+* (ZMod 2)[X] := Polynomial.C
  have h1 := charpoly_aeval_companionMat (hF₁.pow 2) p
  have h2 := charpoly_aeval_companionMat hF₁ p
  rw [h1, Polynomial.map_pow, sq, Part10.polyRes_mul_left (hF₁.map ι) (hF₁.map ι) _, ← h2]
  ring

/-! ## 2. Coefficientwise lifts and the exact integer trace -/

/-- Coefficientwise `0/1/.../7`-lift `(ZMod 8)[X] -> Z[X]`. -/
private noncomputable def liftZ8 (p : (ZMod 8)[X]) : ℤ[X] :=
  ∑ i ∈ p.support, Polynomial.C ((p.coeff i).val : ℤ) * Polynomial.X ^ i

private lemma coeff_liftZ8 (p : (ZMod 8)[X]) (j : ℕ) :
    (liftZ8 p).coeff j = ((p.coeff j).val : ℤ) := by
  unfold liftZ8
  rw [Part11.coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro habs
      exact absurd hj habs
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hj]
      simp
    · intro i hi
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      simp [hij]

private lemma map_liftZ8 (p : (ZMod 8)[X]) :
    (liftZ8 p).map (Int.castRingHom (ZMod 8)) = p := by
  ext j
  rw [Polynomial.coeff_map, coeff_liftZ8]
  change ((p.coeff j).val : ZMod 8) = p.coeff j
  exact ZMod.natCast_zmod_val (p.coeff j)

/-- The companion matrices of `Part10` and `Part11` agree. -/
private lemma companionMat_eq (A : ℤ[X]) :
    Part11.companionMat A = Part10.companionMat A := by
  ext i j
  rw [Part11.companionMat_apply_ite]
  rfl

/-- **Exact integer trace.**  If `A' = 2 D` over `ℤ`, then
`Tr (p (companionMat A)) = 2 · resInf (D p) A`. -/
private lemma trace_aeval_companionMat {A D : ℤ[X]} (hA : A.Monic) (h1 : 1 ≤ A.natDegree)
    (hderiv : derivative A = 2 * D) (p : ℤ[X]) :
    Matrix.trace (Polynomial.aeval (Part10.companionMat A) p) =
      2 * Part11.resInf (D * p) A := by
  rw [← companionMat_eq, Part11.euler_trace_formula_companion hA h1, Part11.resInf_eq_coeff h1,
    hderiv]
  have e : 2 * D * p = D * p + D * p := by ring
  rw [e, add_modByMonic, Polynomial.coeff_add]
  ring

/-! ## 3. The mod-8 norm expansion with explicit integer matrices -/

/-- **The mod-8 norm expansion.**  For the Hensel factor `A` and the Frobenius-split lift
`F̃`, and for any Bézout pair `a, b` of `F̃₀ mod 8` and `A mod 8`, the explicit integer matrices
`X := aeval (companionMat A) P_Z` and `Y := aeval (companionMat A) Q_Z` satisfy
`polyRes A F̃ ≡ 1 + 2 Tr X + 4 (Tr Y + e₂ X) (mod 8)`. -/
private theorem norm_data (F₀ F₁ : ℤ[X]) (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree)
    (hcop : IsCoprime (F₀.map (Int.castRingHom (ZMod 2))) (F₁.map (Int.castRingHom (ZMod 2))))
    (a b : (ZMod 8)[X])
    (hab : a * F₀.map (Int.castRingHom (ZMod 8)) +
      b * (Part15b.henselA F₀ F₁).map (Int.castRingHom (ZMod 8)) = 1) :
    let A := Part15b.henselA F₀ F₁
    let X : Matrix (Fin A.natDegree) (Fin A.natDegree) ℤ :=
      Polynomial.aeval (Part10.companionMat A)
        (liftZ8 (-(a * a * (Polynomial.X * (Part15b.henselA1 F₀ F₁).map
          (Int.castRingHom (ZMod 8))))))
    let Y : Matrix (Fin A.natDegree) (Fin A.natDegree) ℤ :=
      Polynomial.aeval (Part10.companionMat A)
        (liftZ8 (-(a * a * (Polynomial.X * (Part15b.henselA2 F₀ F₁).map
          (Int.castRingHom (ZMod 8))))))
    ((Part10.polyRes A (Part15b.frobLift F₀ F₁) : ℤ) : ZMod 8) =
      1 + 2 * Int.cast (Matrix.trace X) +
        4 * (Int.cast (Matrix.trace Y) + Int.cast (Part8.e2Mat X)) := by
  intro A X Y
  let φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let φ8 : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  have hA : A.Monic := Part15b.henselA_monic hF₁ hd₁
  let Ā : (ZMod 8)[X] := A.map φ8
  let M : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := (Part10.companionMat A).map φ8
  have hAeval0 : Polynomial.aeval M Ā = 0 := by
    dsimp only [M, Ā]
    rw [← Part10.map_aeval_matrix, Part10.aeval_companionMat_self hA]
    simp
  have hres : ∀ G : ℤ[X],
      ((Part10.polyRes A G : ℤ) : ZMod 8) = Matrix.det (Polynomial.aeval M (G.map φ8)) := by
    intro G
    change φ8 (Part10.polyRes A G) = _
    unfold Part10.polyRes
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Part10.map_aeval_matrix]
  let a₁ : (ZMod 8)[X] := Polynomial.X * (Part15b.henselA1 F₀ F₁).map φ8
  let a₂ : (ZMod 8)[X] := Polynomial.X * (Part15b.henselA2 F₀ F₁).map φ8
  have hF : (Part15b.frobLift F₀ F₁).map φ8 =
      (F₀.map φ8) ^ 2 - (a₁ + a₁) - ((a₂ + a₂) + (a₂ + a₂)) + Polynomial.X * Ā := by
    dsimp only [Ā, A, a₁, a₂]
    have hc := congrArg (Polynomial.map φ8) (Part15b.frobLift_eq_hensel F₀ F₁)
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X] at hc
    rw [hc]
    ring
  let U : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M (F₀.map φ8)
  let N₁ : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M a₁
  let N₂ : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M a₂
  have hdetF : Polynomial.aeval M ((Part15b.frobLift F₀ F₁).map φ8) =
      U ^ 2 - (2 : ZMod 8) • N₁ - (4 : ZMod 8) • N₂ := by
    rw [hF]
    simp only [map_add, map_sub, map_pow, map_mul, hAeval0, mul_zero, add_zero]
    have hsm : (4 : ZMod 8) • (aeval M) a₂ = (2 : ZMod 8) • ((2 : ZMod 8) • (aeval M) a₂) := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← two_smul (ZMod 8), ← two_smul (ZMod 8), ← two_smul (ZMod 8), hsm]
  let Pa : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M a
  have hUPa : U * Pa = 1 := by
    have hab' : F₀.map φ8 * a + Ā * b = 1 := by
      rw [mul_comm (F₀.map φ8) a, mul_comm Ā b, hab]
    have h1 : Polynomial.aeval M (F₀.map φ8 * a + Ā * b) = 1 := by
      rw [hab', map_one]
    simp only [map_add, map_mul, hAeval0, zero_mul, add_zero] at h1
    exact h1
  let W : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := U ^ 2
  let Wi : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Pa * Pa
  have hWWi : W * Wi = 1 := by
    calc U ^ 2 * (Pa * Pa) = U * (U * Pa) * Pa := by simp only [sq, Matrix.mul_assoc]
      _ = U * 1 * Pa := by rw [hUPa]
      _ = 1 := by rw [Matrix.mul_one, hUPa]
  let P_X : (ZMod 8)[X] := -(a * a * a₁)
  let Q_X : (ZMod 8)[X] := -(a * a * a₂)
  let Xm : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M P_X
  let Ym : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M Q_X
  have hXm : Xm = -(Wi * N₁) := by
    dsimp only [Xm, P_X, Wi, N₁, Pa, a₁]
    simp only [map_neg, map_mul, Polynomial.aeval_X]
  have hYm : Ym = -(Wi * N₂) := by
    dsimp only [Ym, Q_X, Wi, N₂, Pa, a₂]
    simp only [map_neg, map_mul, Polynomial.aeval_X]
  have hWX : W * Xm = -N₁ := by
    rw [hXm, Matrix.mul_neg, ← Matrix.mul_assoc, hWWi, Matrix.one_mul]
  have hWY : W * Ym = -N₂ := by
    rw [hYm, Matrix.mul_neg, ← Matrix.mul_assoc, hWWi, Matrix.one_mul]
  have hfac : Polynomial.aeval M ((Part15b.frobLift F₀ F₁).map φ8) =
      W * (1 + (2 : ZMod 8) • Xm + (4 : ZMod 8) • Ym) := by
    rw [hdetF]
    calc U ^ 2 - (2 : ZMod 8) • N₁ - (4 : ZMod 8) • N₂
        = W * 1 + (2 : ZMod 8) • (W * Xm) + (4 : ZMod 8) • (W * Ym) := by
            rw [hWX, hWY, Matrix.mul_one]
            simp only [smul_neg]
            dsimp only [W]
            abel
      _ = W * (1 + (2 : ZMod 8) • Xm + (4 : ZMod 8) • Ym) := by
            rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul]
  have hdetU : Matrix.det U = ((Part10.polyRes A F₀ : ℤ) : ZMod 8) := by
    dsimp only [U]
    rw [hres F₀]
  have hcop2 : IsCoprime (F₀.map φ2) (A.map φ2) := by
    have hA2 : A.map φ2 = (F₁.map φ2) ^ 2 := Part15b.henselA_map_zmod2 F₀ F₁
    rw [hA2]
    exact hcop.pow_right (n := 2)
  have hdetU2 : Matrix.det U ^ 2 = 1 := by
    rw [hdetU]
    exact (Part10.polyRes_odd_of_isCoprime_zmod2 hA hF₀ hcop2.symm).2
  have hdet_eq : Matrix.det (Polynomial.aeval M ((Part15b.frobLift F₀ F₁).map φ8)) =
      Matrix.det (1 + (2 : ZMod 8) • Xm + (4 : ZMod 8) • Ym) := by
    rw [hfac, Matrix.det_mul]
    have hWdet : Matrix.det W = Matrix.det U ^ 2 := by
      dsimp only [W]
      rw [Matrix.det_pow]
    rw [hWdet, hdetU2, one_mul]
  have hX : X.map φ8 = Xm := by
    dsimp only [X, Xm, M, P_X, a₁]
    rw [Part10.map_aeval_matrix, map_liftZ8]
  have hY : Y.map φ8 = Ym := by
    dsimp only [Y, Ym, M, Q_X, a₂]
    rw [Part10.map_aeval_matrix, map_liftZ8]
  have hmap1 : (1 + (2 : ℤ) • X + (4 : ℤ) • Y).map φ8 =
      1 + (2 : ZMod 8) • Xm + (4 : ZMod 8) • Ym := by
    ext i j
    have hXij : φ8 (X i j) = Xm i j := congrArg (fun N => N i j) hX
    have hYij : φ8 (Y i j) = Ym i j := congrArg (fun N => N i j) hY
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, map_add, map_mul, map_ofNat]
    split_ifs <;> simp [hXij, hYij]
  have hdet8 : Matrix.det (1 + (2 : ZMod 8) • Xm + (4 : ZMod 8) • Ym) =
      ((1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + Part8.e2Mat X) : ℤ) : ZMod 8) := by
    rw [← hmap1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Part8.det_one_add_two_X_add_four_Y_mod8 A.natDegree X Y
  rw [hres (Part15b.frobLift F₀ F₁), hdet_eq, hdet8]
  push_cast
  ring

/-! ## 4. Reduction modulo 2 -/

/-- Coefficientwise `0/1`-lift `(ZMod 2)[X] -> Z[X]`. -/
private noncomputable def liftZ2 (p : (ZMod 2)[X]) : ℤ[X] :=
  ∑ i ∈ p.support, Polynomial.C ((p.coeff i).val : ℤ) * Polynomial.X ^ i

private lemma coeff_liftZ2 (p : (ZMod 2)[X]) (j : ℕ) :
    (liftZ2 p).coeff j = ((p.coeff j).val : ℤ) := by
  unfold liftZ2
  rw [Part11.coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hj : j ∈ p.support
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro habs
      exact absurd hj habs
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hj]
      simp
    · intro i hi
      have hij : j ≠ i := fun h => hj (h ▸ hi)
      simp [hij]

private lemma map_liftZ2 (p : (ZMod 2)[X]) :
    (liftZ2 p).map (Int.castRingHom (ZMod 2)) = p := by
  ext j
  rw [Polynomial.coeff_map, coeff_liftZ2]
  change ((p.coeff j).val : ZMod 2) = p.coeff j
  exact ZMod.natCast_zmod_val (p.coeff j)

private lemma map_int_zmod2 (c : ℤ) (hc : (2 : ℤ) ∣ c) :
    (Polynomial.C c).map (Int.castRingHom (ZMod 2)) = 0 := by
  rw [Polynomial.map_C]
  have e2 : Int.castRingHom (ZMod 2) c = 0 := by
    change ((c : ℤ) : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc
  rw [e2, map_zero]

private lemma ofNat_zmod8_poly (n : ℕ) (h : (n : ZMod 8) = 0) : (n : (ZMod 8)[X]) = 0 := by
  have e : (n : (ZMod 8)[X]) = Polynomial.C (n : ZMod 8) := by simp
  rw [e, h, map_zero]

/-- **Hensel lifting of coprimality.**  If the mod-2 reductions of `p` and `q` are coprime, then
so are their mod-8 reductions. -/
private theorem isCoprime_zmod8_of_zmod2 (p q : ℤ[X])
    (h : IsCoprime (p.map (Int.castRingHom (ZMod 2))) (q.map (Int.castRingHom (ZMod 2)))) :
    IsCoprime (p.map (Int.castRingHom (ZMod 8))) (q.map (Int.castRingHom (ZMod 8))) := by
  let φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let φ8 : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  obtain ⟨u, v, huv⟩ := h
  let U : ℤ[X] := liftZ2 u
  let V : ℤ[X] := liftZ2 v
  let w : ℤ[X] := U * p + V * q - 1
  have hw : w.map φ2 = 0 := by
    dsimp only [w, U, V]
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      map_liftZ2, map_liftZ2, Polynomial.map_one, huv, sub_self]
  have hdiv : ∀ j : ℕ, ∃ k : ℤ, w.coeff j = 2 * k := by
    intro j
    have h0 : ((w.coeff j : ℤ) : ZMod 2) = 0 := by
      have hc := congrArg (fun t : (ZMod 2)[X] => t.coeff j) hw
      simpa [Polynomial.coeff_map, φ2] using hc
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (w.coeff j) 2).mp h0
    exact ⟨k, hk⟩
  let g : ℕ → ℤ := fun j => Classical.choose (hdiv j)
  have hg : ∀ j : ℕ, w.coeff j = 2 * g j := fun j => Classical.choose_spec (hdiv j)
  let W : ℤ[X] := ∑ j ∈ w.support, Polynomial.C (g j) * Polynomial.X ^ j
  have hW : 2 * W = w := by
    ext j
    have h2 : (2 * W : ℤ[X]) = Polynomial.C 2 * W := by simp
    rw [h2, Polynomial.coeff_C_mul, Part11.coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hj : j ∈ w.support
    · rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        exact (hg j).symm
      · intro i _ hij
        simp [hij.symm]
      · intro habs
        exact absurd hj habs
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hj]
        simp
      · intro i hi
        have hij : j ≠ i := fun h => hj (h ▸ hi)
        simp [hij]
  have hbez : U * p + V * q = 1 + 2 * W := by
    have : U * p + V * q - 1 = 2 * W := hW.symm
    linear_combination this
  let u8 : (ZMod 8)[X] := U.map φ8
  let v8 : (ZMod 8)[X] := V.map φ8
  let w8 : (ZMod 8)[X] := W.map φ8
  have hbez8 : u8 * p.map φ8 + v8 * q.map φ8 = 1 + 2 * w8 := by
    have hc := congrArg (Polynomial.map φ8) hbez
    simpa [Polynomial.map_add, Polynomial.map_mul, u8, v8, w8] using hc
  have hunit : (1 + 2 * w8) ^ 4 = 1 := by
    have h8 : (8 : (ZMod 8)[X]) = 0 := ofNat_zmod8_poly 8 (by decide)
    have h24 : (24 : (ZMod 8)[X]) = 0 := ofNat_zmod8_poly 24 (by decide)
    have h32 : (32 : (ZMod 8)[X]) = 0 := ofNat_zmod8_poly 32 (by decide)
    have h16 : (16 : (ZMod 8)[X]) = 0 := ofNat_zmod8_poly 16 (by decide)
    have hexp : (1 + 2 * w8) ^ 4 =
        1 + 8 * w8 + 24 * w8 ^ 2 + 32 * w8 ^ 3 + 16 * w8 ^ 4 := by ring
    rw [hexp, h8, h24, h32, h16]
    simp
  refine ⟨(1 + 2 * w8) ^ 3 * u8, (1 + 2 * w8) ^ 3 * v8, ?_⟩
  calc (1 + 2 * w8) ^ 3 * u8 * p.map φ8 + (1 + 2 * w8) ^ 3 * v8 * q.map φ8
      = (1 + 2 * w8) ^ 3 * (u8 * p.map φ8 + v8 * q.map φ8) := by ring
    _ = (1 + 2 * w8) ^ 3 * (1 + 2 * w8) := by rw [hbez8]
    _ = (1 + 2 * w8) ^ 4 := by ring
    _ = 1 := hunit

/-- `resInf` over `ℤ` reduces to `resInf` over `ZMod 2`. -/
private lemma resInf_cast_zmod2 {A : ℤ[X]} (hA : A.Monic) (h1 : 1 ≤ A.natDegree) (N : ℤ[X]) :
    ((Part11.resInf N A : ℤ) : ZMod 2) =
      Part11.resInf (N.map (Int.castRingHom (ZMod 2))) (A.map (Int.castRingHom (ZMod 2))) := by
  let φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have h1' : 1 ≤ (A.map φ2).natDegree := by rw [hA.natDegree_map φ2]; exact h1
  change φ2 (Part11.resInf N A) = Part11.resInf (N.map φ2) (A.map φ2)
  rw [Part11.resInf_eq_coeff h1, Part11.resInf_eq_coeff h1', hA.natDegree_map φ2,
    ← Polynomial.coeff_map, Polynomial.map_modByMonic φ2 hA]

/-- In characteristic 2, `A ∣ N₁ + N₂` is the same as `A ∣ N₁ - N₂`. -/
private lemma dvd_sub_of_dvd_add {A N₁ N₂ : (ZMod 2)[X]} (h : A ∣ N₁ + N₂) : A ∣ N₁ - N₂ := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have e : N₁ - N₂ = N₁ + N₂ := by
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero N₂)]
  rw [e, hc]

/-- If `a = b + c` in characteristic 2, then `a + c = b`. -/
private lemma char2_eq_of_eq_add {a b c : (ZMod 2)[X]} (h : a = b + c) : a + c = b := by
  have hc := CharTwo.add_self_eq_zero c
  calc a + c = (b + c) + c := by rw [h]
    _ = b + (c + c) := by ring
    _ = b + 0 := by rw [hc]
    _ = b := add_zero b

/-- **`u² ≡ V² (mod F₁²)`.**  If `u` inverts `R + F₁ q` and `V` inverts `R` modulo `F₁²`, and
`R` is coprime to `F₁`, then `u²` and `V²` agree modulo `F₁²`. -/
private lemma sq_bezout_eq {F₁ R q V u : (ZMod 2)[X]} (hcop : IsCoprime R F₁)
    (hV : F₁ ^ 2 ∣ R * V - 1) (hu : F₁ ^ 2 ∣ u * (R + F₁ * q) - 1) :
    F₁ ^ 2 ∣ u ^ 2 + V ^ 2 := by
  have hF₀sq : (R + F₁ * q) ^ 2 = R ^ 2 + F₁ ^ 2 * q ^ 2 := by
    rw [Part11.sq_add_char2, mul_pow]
  obtain ⟨c, hc⟩ := hu
  obtain ⟨d, hd⟩ := hV
  have hu1 : u * (R + F₁ * q) = 1 + F₁ ^ 2 * c := by linear_combination hc
  have hv1 : R * V = 1 + F₁ ^ 2 * d := by linear_combination hd
  have hu2 : u ^ 2 * (R + F₁ * q) ^ 2 = 1 + F₁ ^ 2 * (F₁ ^ 2 * c ^ 2) := by
    have e : u ^ 2 * (R + F₁ * q) ^ 2 = (u * (R + F₁ * q)) ^ 2 := by ring
    rw [e, hu1, Part11.sq_add_char2, one_pow, mul_pow]
    ring
  have hv2 : R ^ 2 * V ^ 2 = 1 + F₁ ^ 2 * (F₁ ^ 2 * d ^ 2) := by
    have e : R ^ 2 * V ^ 2 = (R * V) ^ 2 := by ring
    rw [e, hv1, Part11.sq_add_char2, one_pow, mul_pow]
    ring
  have hu4 : u ^ 2 * R ^ 2 = 1 + F₁ ^ 2 * (F₁ ^ 2 * c ^ 2 + u ^ 2 * q ^ 2) := by
    have key : u ^ 2 * R ^ 2 = u ^ 2 * (R + F₁ * q) ^ 2 + u ^ 2 * (F₁ ^ 2 * q ^ 2) := by
      rw [hF₀sq]
      have h2 := CharTwo.add_self_eq_zero (u ^ 2 * (F₁ ^ 2 * q ^ 2))
      calc u ^ 2 * R ^ 2
          = u ^ 2 * R ^ 2 + 0 := (add_zero _).symm
        _ = u ^ 2 * R ^ 2 + (u ^ 2 * (F₁ ^ 2 * q ^ 2) + u ^ 2 * (F₁ ^ 2 * q ^ 2)) := by rw [h2]
        _ = u ^ 2 * (R ^ 2 + F₁ ^ 2 * q ^ 2) + u ^ 2 * (F₁ ^ 2 * q ^ 2) := by ring
    rw [key, hu2]
    ring
  have hsum : R ^ 2 * (u ^ 2 + V ^ 2) =
      F₁ ^ 2 * (F₁ ^ 2 * c ^ 2 + u ^ 2 * q ^ 2 + F₁ ^ 2 * d ^ 2) := by
    have h1 := CharTwo.add_self_eq_zero (1 : (ZMod 2)[X])
    calc R ^ 2 * (u ^ 2 + V ^ 2)
        = u ^ 2 * R ^ 2 + R ^ 2 * V ^ 2 := by ring
      _ = (1 + F₁ ^ 2 * (F₁ ^ 2 * c ^ 2 + u ^ 2 * q ^ 2)) +
            (1 + F₁ ^ 2 * (F₁ ^ 2 * d ^ 2)) := by rw [hu4, hv2]
      _ = (1 + 1) + F₁ ^ 2 * (F₁ ^ 2 * c ^ 2 + u ^ 2 * q ^ 2) +
            F₁ ^ 2 * (F₁ ^ 2 * d ^ 2) := by ring
      _ = 0 + F₁ ^ 2 * (F₁ ^ 2 * c ^ 2 + u ^ 2 * q ^ 2) +
            F₁ ^ 2 * (F₁ ^ 2 * d ^ 2) := by rw [h1]
      _ = F₁ ^ 2 * (F₁ ^ 2 * c ^ 2 + u ^ 2 * q ^ 2 + F₁ ^ 2 * d ^ 2) := by ring
  exact ((hcop.pow_left (m := 2)).pow_right (n := 2)).symm.dvd_of_dvd_mul_left
    ⟨F₁ ^ 2 * c ^ 2 + u ^ 2 * q ^ 2 + F₁ ^ 2 * d ^ 2, hsum⟩

/-! ## 5. The `e₂` invariant modulo 2 -/

private lemma companionMat_eq' {R : Type*} [CommRing R] (A : R[X]) :
    Part11.companionMat A = Part10.companionMat A := by
  ext i j
  rw [Part11.companionMat_apply_ite]
  rfl

private lemma e2Mat_cast_zmod2 {d : ℕ} (hd : 2 ≤ d) (N : Matrix (Fin d) (Fin d) ℤ) :
    ((Part8.e2Mat N : ℤ) : ZMod 2) =
      (N.map (Int.castRingHom (ZMod 2))).charpoly.coeff (d - 2) := by
  rw [Part8.e2Mat_eq_charpoly_coeff hd, Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

/-- The characteristic polynomial of `p(companionMat A)` reduced modulo 2. -/
private lemma charpoly_aeval_map {A : ℤ[X]} (hA : A.Monic) (p : ℤ[X]) :
    ((Polynomial.aeval (Part10.companionMat A) p).map (Int.castRingHom (ZMod 2))).charpoly =
      (Polynomial.aeval (Part10.companionMat (A.map (Int.castRingHom (ZMod 2))))
        (p.map (Int.castRingHom (ZMod 2)))).charpoly := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let e : Fin A.natDegree ≃ Fin (A.map φ).natDegree := finCongr (hA.natDegree_map φ).symm
  have hcm : Part10.companionMat (A.map φ) = ((Part10.companionMat A).map φ).reindex e e :=
    companionMat_map φ hA
  have h1 : ((Part10.companionMat A).map φ) =
      (Part10.companionMat (A.map φ)).reindex e.symm e.symm := by
    rw [hcm]
    apply Matrix.ext
    intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    have hi : e.symm (e.symm.symm i) = i := by simp
    have hj : e.symm (e.symm.symm j) = j := by simp
    rw [hi, hj]
  rw [Part10.map_aeval_matrix, h1,
    ← Part10.reindexAlgEquiv_apply_eq e.symm (Part10.companionMat (A.map φ)),
    Polynomial.aeval_algHom_apply, Part10.reindexAlgEquiv_apply_eq, Matrix.charpoly_reindex]

/-- **The `e₂` invariant modulo 2.**  For a monic `F₁` of degree `d₁ ≥ 1`, any integer matrix
`N` whose mod-2 reduction is `p(companionMat (F₁²))` has `e₂(N) ≡ resInf (F₁' p) F₁ (mod 2)`. -/
private lemma e2_cast_zmod2 {F₁ : (ZMod 2)[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (p : (ZMod 2)[X]) {d : ℕ} (hd : d = (F₁ ^ 2).natDegree)
    (N : Matrix (Fin d) (Fin d) ℤ)
    (hN : (N.map (Int.castRingHom (ZMod 2))).charpoly =
      (Polynomial.aeval (Part10.companionMat (F₁ ^ 2)) p).charpoly) :
    ((Part8.e2Mat N : ℤ) : ZMod 2) = Part11.resInf (derivative F₁ * p) F₁ := by
  have h2d : 2 ≤ d := by rw [hd, Polynomial.natDegree_pow]; omega
  have hidx : d - 2 = 2 * F₁.natDegree - 2 := by rw [hd, Polynomial.natDegree_pow]
  have : Nonempty (Fin F₁.natDegree) := ⟨⟨0, by omega⟩⟩
  rw [e2Mat_cast_zmod2 h2d N, hN, charpoly_aeval_companionMat_sq hF₁ p, hidx]
  have hdeg : (Polynomial.aeval (Part10.companionMat F₁) p).charpoly.natDegree = F₁.natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  rw [Part8.coeff_sq_top_char2 _ hdeg]
  have htr : (Polynomial.aeval (Part10.companionMat F₁) p).charpoly.coeff (F₁.natDegree - 1) =
      Matrix.trace (Polynomial.aeval (Part10.companionMat F₁) p) := by
    have h := Matrix.trace_eq_neg_charpoly_coeff (Polynomial.aeval (Part10.companionMat F₁) p)
    rw [Fintype.card_fin] at h
    have hneg : ∀ x : ZMod 2, -x = x := fun x => by
      have hx : x + x = 0 := CharTwo.add_self_eq_zero x
      calc -x = -x + 0 := by ring
        _ = -x + (x + x) := by rw [hx]
        _ = x := by ring
    rw [h, hneg]
  rw [htr, ← companionMat_eq', Part11.euler_trace_formula_companion hF₁ hd₁,
    Part11.resInf_eq_coeff hd₁]
  have hsq : ∀ x : ZMod 2, x ^ 2 = x := fun x => by fin_cases x <;> rfl
  rw [hsq]

/-! ## 6. The per-factor Euler identification -/

/-- If `u + w · A = 1` in characteristic 2, then `A ∣ u - 1`. -/
private lemma dvd_sub_one_of_add {A u w : (ZMod 2)[X]} (h : u + w * A = 1) : A ∣ u - 1 := by
  refine ⟨w, ?_⟩
  have hw := CharTwo.add_self_eq_zero (w * A)
  calc u - 1 = u - 1 + 0 := (add_zero _).symm
    _ = u - 1 + (w * A + w * A) := by rw [hw]
    _ = (u + w * A) + w * A - 1 := by ring
    _ = 1 + w * A - 1 := by rw [h]
    _ = A * w := by ring

/-- **The per-factor mod-8 Euler identification.**  For general monic lifts `F̃₀`, `F̃₁` with
`F̃₁ ≡ F₁`, `F̃₀ ≡ R + F₁ q (mod 2)`, `R` coprime to `F₁` and `V` the Bézout inverse of `R`
modulo `F₁²`, the mod-8 resultant of the Hensel factor and the Frobenius-split lift is
`1 + 4 · finTrace F₁ R V q`. -/
theorem finite_place_euler_factor_bridge
    («F̃₀» «F̃₁» : ℤ[X]) (F₁ R q V : (ZMod 2)[X])
    (hM₀ : «F̃₀».Monic) (hM₁ : «F̃₁».Monic) (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hmap₁ : «F̃₁».map (Int.castRingHom (ZMod 2)) = F₁)
    (hmap₀ : «F̃₀».map (Int.castRingHom (ZMod 2)) = R + F₁ * q)
    (hcop : IsCoprime R F₁) (hV : F₁ ^ 2 ∣ R * V - 1) :
    ((Part10.polyRes (Part15b.henselA «F̃₀» «F̃₁») (Part15b.frobLift «F̃₀» «F̃₁») : ℤ) : ZMod 8) =
      if Part15b.finTrace F₁ R V q = 0 then 1 else 5 := by
  let φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let φ8 : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  let ψ : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have hψφ : ψ.comp φ8 = φ2 := by
    ext n
    simp [φ8, φ2, ψ]
  -- basic degree and reduction data
  have hF₁d : F₁.natDegree = «F̃₁».natDegree := by
    have h := hM₁.natDegree_map φ2
    rwa [hmap₁] at h
  have hd₁' : 1 ≤ «F̃₁».natDegree := by omega
  set A := Part15b.henselA «F̃₀» «F̃₁»
  have hA : A.Monic := Part15b.henselA_monic hM₁ hd₁'
  have hAn : A.natDegree = 2 * F₁.natDegree := by
    rw [Part15b.henselA_natDegree hM₁ hd₁', hF₁d]
  have hA2 : A.map φ2 = F₁ ^ 2 := by
    rw [Part15b.henselA_map_zmod2, hmap₁]
  have hn1 : 1 ≤ A.natDegree := by omega
  have hF₁sq : (F₁ ^ 2).Monic := hF₁.pow 2
  have hF₁sqd : (F₁ ^ 2).natDegree = 2 * F₁.natDegree := by rw [Polynomial.natDegree_pow]
  have hn1sq : 1 ≤ (F₁ ^ 2).natDegree := by omega
  have hF₁dvd : F₁ ∣ F₁ ^ 2 := by rw [sq]; exact dvd_mul_right F₁ F₁
  -- coprimality lifts
  have hcop' : IsCoprime («F̃₀».map φ2) («F̃₁».map φ2) := by
    rw [hmap₀, hmap₁]
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u, v - q * u, ?_⟩
    linear_combination huv
  have hcop2 : IsCoprime («F̃₀».map φ2) (A.map φ2) := by
    rw [hA2, ← hmap₁]
    exact hcop'.pow_right (n := 2)
  obtain ⟨a, b, hab0⟩ := isCoprime_zmod8_of_zmod2 «F̃₀» A hcop2
  have hab : a * «F̃₀».map φ8 + b * A.map φ8 = 1 := by linear_combination hab0
  -- the explicit integer matrices
  let A₁Z : ℤ[X] := Part15b.henselA1 «F̃₀» «F̃₁»
  let A₂Z : ℤ[X] := Part15b.henselA2 «F̃₀» «F̃₁»
  let P_X : (ZMod 8)[X] := -(a * a * (Polynomial.X * A₁Z.map φ8))
  let Q_X : (ZMod 8)[X] := -(a * a * (Polynomial.X * A₂Z.map φ8))
  let P_Z : ℤ[X] := liftZ8 P_X
  let Q_Z : ℤ[X] := liftZ8 Q_X
  let Xm : Matrix (Fin A.natDegree) (Fin A.natDegree) ℤ :=
    Polynomial.aeval (Part10.companionMat A) P_Z
  let Ym : Matrix (Fin A.natDegree) (Fin A.natDegree) ℤ :=
    Polynomial.aeval (Part10.companionMat A) Q_Z
  have hnorm : ((Part10.polyRes A (Part15b.frobLift «F̃₀» «F̃₁») : ℤ) : ZMod 8) =
      1 + 2 * Int.cast (Matrix.trace Xm) +
        4 * (Int.cast (Matrix.trace Ym) + Int.cast (Part8.e2Mat Xm)) :=
    norm_data «F̃₀» «F̃₁» hM₀ hM₁ hd₁' hcop' a b hab
  -- the exact integer traces
  let D_A : ℤ[X] := «F̃₁» * derivative «F̃₁» + derivative A₁Z + 2 * derivative A₂Z
  have hderivA : derivative A = 2 * D_A := by
    dsimp only [A, D_A, A₁Z, A₂Z]
    unfold Part15b.henselA
    have e1 : «F̃₁» ^ 2 = «F̃₁» * «F̃₁» := sq «F̃₁»
    have e2 : (2 : ℤ[X]) * Part15b.henselA1 «F̃₀» «F̃₁» =
        Part15b.henselA1 «F̃₀» «F̃₁» + Part15b.henselA1 «F̃₀» «F̃₁» := by ring
    have e4 : (4 : ℤ[X]) * Part15b.henselA2 «F̃₀» «F̃₁» =
        (Part15b.henselA2 «F̃₀» «F̃₁» + Part15b.henselA2 «F̃₀» «F̃₁») +
          (Part15b.henselA2 «F̃₀» «F̃₁» + Part15b.henselA2 «F̃₀» «F̃₁») := by ring
    rw [e1, e2, e4]
    simp only [derivative_add, derivative_mul]
    ring
  have hTrX : Matrix.trace Xm = 2 * Part11.resInf (D_A * P_Z) A :=
    trace_aeval_companionMat hA hn1 hderivA P_Z
  have hTrY : Matrix.trace Ym = 2 * Part11.resInf (D_A * Q_Z) A :=
    trace_aeval_companionMat hA hn1 hderivA Q_Z
  -- the mod-2 data
  let F₀m : (ZMod 2)[X] := «F̃₀».map φ2
  let A₁₂ : (ZMod 2)[X] := A₁Z.map φ2
  let D₂ : (ZMod 2)[X] := D_A.map φ2
  let P₂ : (ZMod 2)[X] := P_Z.map φ2
  let ā : (ZMod 2)[X] := a.map ψ
  let G₂ : (ZMod 2)[X] := F₀m * derivative F₀m + Polynomial.X * F₁ * derivative F₁
  let Dfin : (ZMod 2)[X] := (derivative F₀m) ^ 2 + Polynomial.X * (derivative F₁) ^ 2
  let Afacfin : (ZMod 2)[X] := (derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2 +
    (derivative F₁) ^ 2 * q ^ 2
  let Bfin : (ZMod 2)[X] := R * derivative R + R * derivative F₁ * q +
    F₁ * (R * derivative q + derivative R * q + derivative F₁ * q ^ 2 +
      Polynomial.X * derivative F₁)
  have hF₀m : F₀m = R + F₁ * q := hmap₀
  have hF₀m' : derivative F₀m = derivative R + derivative F₁ * q + F₁ * derivative q := by
    rw [hF₀m, Polynomial.derivative_add, Polynomial.derivative_mul]
    ring
  have hA₁₂ : A₁₂ = G₂ %ₘ F₁ ^ 2 := by
    dsimp only [A₁₂, A₁Z, G₂, F₀m]
    unfold Part15b.henselA1 Part15b.frobG
    rw [Polynomial.map_modByMonic φ2 (hM₁.pow 2), Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X, ← Polynomial.derivative_map,
      ← Polynomial.derivative_map, Polynomial.map_pow, hmap₀, hmap₁]
  have hD₂ : D₂ = F₁ * derivative F₁ + derivative A₁₂ := by
    dsimp only [D₂, D_A, A₁₂, A₁Z, A₂Z]
    have h2 : ((2 : ℤ[X]) * derivative (Part15b.henselA2 «F̃₀» «F̃₁»)).map φ2 = 0 := by
      have e : (2 : ℤ[X]) = Polynomial.C 2 := by simp
      rw [e, Polynomial.map_mul, map_int_zmod2 2 (by decide), zero_mul]
    rw [Polynomial.map_add, Polynomial.map_add, h2, add_zero, Polynomial.map_mul,
      ← Polynomial.derivative_map, hmap₁, ← Polynomial.derivative_map]
  have hP₂ : P₂ = ā ^ 2 * Polynomial.X * A₁₂ := by
    have step1 : P₂ = P_X.map ψ := by
      dsimp only [P₂, P_Z]
      rw [← hψφ, ← Polynomial.map_map, map_liftZ8]
    rw [step1]
    dsimp only [P_X, ā, A₁₂, A₁Z]
    rw [Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_map, hψφ]
    have hneg : -(a.map ψ * a.map ψ * (Polynomial.X * (Part15b.henselA1 «F̃₀» «F̃₁»).map φ2)) =
        a.map ψ * a.map ψ * (Polynomial.X * (Part15b.henselA1 «F̃₀» «F̃₁»).map φ2) :=
      neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)
    rw [hneg, sq]
    ring
  -- the Bézout inverse modulo `F₁²`
  have hā : F₁ ^ 2 ∣ ā * F₀m - 1 := by
    have hc := congrArg (Polynomial.map ψ) hab
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_one,
      Polynomial.map_map, Polynomial.map_map, hψφ, hmap₀, hA2] at hc
    rw [hF₀m]
    exact dvd_sub_one_of_add hc
  have hāV : F₁ ^ 2 ∣ ā ^ 2 + V ^ 2 := by
    refine sq_bezout_eq (q := q) (u := ā) hcop hV ?_
    rwa [← hF₀m]
  -- the congruences modulo `F₁²`
  have hQex : ∃ Q, G₂ = A₁₂ + F₁ ^ 2 * Q :=
    ⟨G₂ /ₘ F₁ ^ 2, by rw [hA₁₂]; exact (Polynomial.modByMonic_add_div G₂ (F₁ ^ 2)).symm⟩
  have hD₂dvd : F₁ ^ 2 ∣ D₂ + Dfin := by
    obtain ⟨Q, hQ⟩ := hQex
    have hdsq : derivative (F₁ ^ 2) = 0 := by
      rw [sq, Polynomial.derivative_mul]
      have e : derivative F₁ * F₁ + F₁ * derivative F₁ =
          derivative F₁ * F₁ + derivative F₁ * F₁ := by ring
      rw [e, CharTwo.add_self_eq_zero]
    have hdQ : derivative G₂ = derivative A₁₂ + F₁ ^ 2 * derivative Q := by
      rw [hQ, Polynomial.derivative_add, Polynomial.derivative_mul, hdsq, zero_mul, zero_add]
    have hdG : derivative G₂ = (derivative F₀m) ^ 2 + F₁ * derivative F₁ +
        Polynomial.X * (derivative F₁) ^ 2 := by
      have h1 : derivative (F₀m * derivative F₀m) = (derivative F₀m) ^ 2 := by
        rw [Polynomial.derivative_mul, Part11.derivative_derivative_eq_zero_char2, mul_zero,
          add_zero]
        ring
      have h2 : derivative (Polynomial.X * F₁ * derivative F₁) =
          F₁ * derivative F₁ + Polynomial.X * (derivative F₁) ^ 2 := by
        have e1 : Polynomial.X * F₁ * derivative F₁ = (Polynomial.X * F₁) * derivative F₁ := rfl
        rw [e1, Polynomial.derivative_mul]
        have e2 : derivative (Polynomial.X * F₁) = F₁ + Polynomial.X * derivative F₁ := by
          rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
        rw [e2, Part11.derivative_derivative_eq_zero_char2, mul_zero, add_zero]
        ring
      dsimp only [G₂]
      rw [Polynomial.derivative_add, h1, h2]
      ring
    have hdA : derivative A₁₂ = derivative G₂ + F₁ ^ 2 * derivative Q :=
      (char2_eq_of_eq_add hdQ).symm
    refine ⟨derivative Q, ?_⟩
    rw [hD₂, hdA, hdG]
    dsimp only [Dfin]
    linear_combination CharTwo.add_self_eq_zero (F₁ * derivative F₁) +
      CharTwo.add_self_eq_zero ((derivative F₀m) ^ 2) +
      CharTwo.add_self_eq_zero (Polynomial.X * (derivative F₁) ^ 2)
  have hA₁₂dvd : F₁ ^ 2 ∣ A₁₂ + G₂ := by
    obtain ⟨Q, hQ⟩ := hQex
    refine ⟨Q, ?_⟩
    have c := CharTwo.add_self_eq_zero A₁₂
    calc A₁₂ + G₂ = A₁₂ + (A₁₂ + F₁ ^ 2 * Q) := by rw [hQ]
      _ = (A₁₂ + A₁₂) + F₁ ^ 2 * Q := by ring
      _ = 0 + F₁ ^ 2 * Q := by rw [c]
      _ = F₁ ^ 2 * Q := by ring
  have hAfacdvd : F₁ ^ 2 ∣ Dfin + Afacfin := by
    have hsq : (derivative F₀m) ^ 2 = (derivative R) ^ 2 + (derivative F₁) ^ 2 * q ^ 2 +
        F₁ ^ 2 * (derivative q) ^ 2 := by
      rw [hF₀m']
      have e : (derivative R + derivative F₁ * q + F₁ * derivative q) ^ 2 =
          (derivative R) ^ 2 + (derivative F₁ * q) ^ 2 + (F₁ * derivative q) ^ 2 := by
        rw [Part11.sq_add_char2, Part11.sq_add_char2]
      rw [e, mul_pow, mul_pow]
    refine ⟨(derivative q) ^ 2, ?_⟩
    dsimp only [Dfin, Afacfin]
    rw [hsq]
    linear_combination CharTwo.add_self_eq_zero ((derivative R) ^ 2) +
      CharTwo.add_self_eq_zero ((derivative F₁) ^ 2 * q ^ 2) +
      CharTwo.add_self_eq_zero (Polynomial.X * (derivative F₁) ^ 2)
  have hBfindvd : F₁ ^ 2 ∣ G₂ + Bfin := by
    refine ⟨q * derivative q, ?_⟩
    dsimp only [G₂, Bfin]
    rw [hF₀m', hF₀m]
    linear_combination CharTwo.add_self_eq_zero (R * derivative R) +
      CharTwo.add_self_eq_zero (R * derivative F₁ * q) +
      CharTwo.add_self_eq_zero (F₁ * (R * derivative q)) +
      CharTwo.add_self_eq_zero (F₁ * (derivative R * q)) +
      CharTwo.add_self_eq_zero (F₁ * (derivative F₁ * q ^ 2)) +
      CharTwo.add_self_eq_zero (Polynomial.X * F₁ * derivative F₁)
  have hP₂dvd : F₁ ^ 2 ∣ P₂ + V ^ 2 * Polynomial.X * A₁₂ := by
    have e : P₂ + V ^ 2 * Polynomial.X * A₁₂ = (ā ^ 2 + V ^ 2) * Polynomial.X * A₁₂ := by
      rw [hP₂]; ring
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hāV Polynomial.X) A₁₂
  -- the first summand of `finTrace`
  have hd1 : F₁ ^ 2 ∣ D₂ * P₂ + Dfin * P₂ := by
    have e : D₂ * P₂ + Dfin * P₂ = (D₂ + Dfin) * P₂ := by ring
    rw [e]; exact dvd_mul_of_dvd_left hD₂dvd P₂
  have hd2 : F₁ ^ 2 ∣ Dfin * P₂ + Dfin * (V ^ 2 * Polynomial.X * A₁₂) := by
    have e : Dfin * P₂ + Dfin * (V ^ 2 * Polynomial.X * A₁₂) =
        Dfin * (P₂ + V ^ 2 * Polynomial.X * A₁₂) := by ring
    rw [e]; exact dvd_mul_of_dvd_right hP₂dvd Dfin
  have hd3 : F₁ ^ 2 ∣ Dfin * (V ^ 2 * Polynomial.X * A₁₂) +
      Dfin * (V ^ 2 * Polynomial.X * G₂) := by
    have e : Dfin * (V ^ 2 * Polynomial.X * A₁₂) + Dfin * (V ^ 2 * Polynomial.X * G₂) =
        Dfin * V ^ 2 * Polynomial.X * (A₁₂ + G₂) := by ring
    rw [e]; exact dvd_mul_of_dvd_right hA₁₂dvd (Dfin * V ^ 2 * Polynomial.X)
  have hd4 : F₁ ^ 2 ∣ Dfin * (V ^ 2 * Polynomial.X * G₂) +
      Afacfin * (V ^ 2 * Polynomial.X * G₂) := by
    have e : Dfin * (V ^ 2 * Polynomial.X * G₂) + Afacfin * (V ^ 2 * Polynomial.X * G₂) =
        (Dfin + Afacfin) * (V ^ 2 * Polynomial.X * G₂) := by ring
    rw [e]; exact dvd_mul_of_dvd_left hAfacdvd (V ^ 2 * Polynomial.X * G₂)
  have hd5 : F₁ ^ 2 ∣ Afacfin * (V ^ 2 * Polynomial.X * G₂) +
      Afacfin * (V ^ 2 * Polynomial.X * Bfin) := by
    have e : Afacfin * (V ^ 2 * Polynomial.X * G₂) + Afacfin * (V ^ 2 * Polynomial.X * Bfin) =
        Afacfin * V ^ 2 * Polynomial.X * (G₂ + Bfin) := by ring
    rw [e]; exact dvd_mul_of_dvd_right hBfindvd (Afacfin * V ^ 2 * Polynomial.X)
  have hsumm1 : Part11.resInf (D₂ * P₂) (F₁ ^ 2) =
      Part11.resInf (Polynomial.X * V ^ 2 * Afacfin * Bfin) (F₁ ^ 2) := by
    calc Part11.resInf (D₂ * P₂) (F₁ ^ 2)
        = Part11.resInf (Dfin * P₂) (F₁ ^ 2) := resInf_eq_of_dvd_add hF₁sq hn1sq hd1
      _ = Part11.resInf (Dfin * (V ^ 2 * Polynomial.X * A₁₂)) (F₁ ^ 2) :=
          resInf_eq_of_dvd_add hF₁sq hn1sq hd2
      _ = Part11.resInf (Dfin * (V ^ 2 * Polynomial.X * G₂)) (F₁ ^ 2) :=
          resInf_eq_of_dvd_add hF₁sq hn1sq hd3
      _ = Part11.resInf (Afacfin * (V ^ 2 * Polynomial.X * G₂)) (F₁ ^ 2) :=
          resInf_eq_of_dvd_add hF₁sq hn1sq hd4
      _ = Part11.resInf (Afacfin * (V ^ 2 * Polynomial.X * Bfin)) (F₁ ^ 2) :=
          resInf_eq_of_dvd_add hF₁sq hn1sq hd5
      _ = Part11.resInf (Polynomial.X * V ^ 2 * Afacfin * Bfin) (F₁ ^ 2) := by
          congr 1
          ring
  -- the second summand of `finTrace`
  have hV' : F₁ ∣ R * V - 1 := dvd_trans hF₁dvd hV
  have hāV' : F₁ ∣ ā ^ 2 + V ^ 2 := dvd_trans hF₁dvd hāV
  have hA₁₂' : F₁ ∣ A₁₂ + G₂ := dvd_trans hF₁dvd hA₁₂dvd
  have hG₂' : F₁ ∣ G₂ + F₀m * derivative F₀m := by
    refine ⟨Polynomial.X * derivative F₁, ?_⟩
    dsimp only [G₂]
    linear_combination CharTwo.add_self_eq_zero (F₀m * derivative F₀m)
  have hF₀m'' : F₁ ∣ F₀m * derivative F₀m + R * (derivative R + derivative F₁ * q) := by
    refine ⟨R * derivative q + derivative R * q + derivative F₁ * q ^ 2 + F₁ * q * derivative q,
      ?_⟩
    rw [hF₀m', hF₀m]
    linear_combination CharTwo.add_self_eq_zero (R * derivative R) +
      CharTwo.add_self_eq_zero (R * derivative F₁ * q)
  have hVR : F₁ ∣ V ^ 2 * R + V := by
    obtain ⟨w, hw⟩ := hV'
    refine ⟨V * w, ?_⟩
    have key : V ^ 2 * R + V = V * (R * V - 1) := by
      have c := CharTwo.add_self_eq_zero V
      calc V ^ 2 * R + V = V * (R * V) + V := by ring
        _ = V * (R * V) - V := by rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left c]
        _ = V * (R * V - 1) := by ring
    rw [key, hw]
    ring
  have hP₂dvd' : F₁ ∣ P₂ + V ^ 2 * Polynomial.X * A₁₂ := dvd_trans hF₁dvd hP₂dvd
  have he1 : F₁ ∣ derivative F₁ * P₂ + derivative F₁ * (V ^ 2 * Polynomial.X * A₁₂) := by
    have e : derivative F₁ * P₂ + derivative F₁ * (V ^ 2 * Polynomial.X * A₁₂) =
        derivative F₁ * (P₂ + V ^ 2 * Polynomial.X * A₁₂) := by ring
    rw [e]; exact dvd_mul_of_dvd_right hP₂dvd' (derivative F₁)
  have he2 : F₁ ∣ derivative F₁ * (V ^ 2 * Polynomial.X * A₁₂) +
      derivative F₁ * (V ^ 2 * Polynomial.X * G₂) := by
    have e : derivative F₁ * (V ^ 2 * Polynomial.X * A₁₂) +
        derivative F₁ * (V ^ 2 * Polynomial.X * G₂) =
        derivative F₁ * V ^ 2 * Polynomial.X * (A₁₂ + G₂) := by ring
    rw [e]; exact dvd_mul_of_dvd_right hA₁₂' (derivative F₁ * V ^ 2 * Polynomial.X)
  have he3 : F₁ ∣ derivative F₁ * (V ^ 2 * Polynomial.X * G₂) +
      derivative F₁ * (V ^ 2 * Polynomial.X * (F₀m * derivative F₀m)) := by
    have e : derivative F₁ * (V ^ 2 * Polynomial.X * G₂) +
        derivative F₁ * (V ^ 2 * Polynomial.X * (F₀m * derivative F₀m)) =
        derivative F₁ * V ^ 2 * Polynomial.X * (G₂ + F₀m * derivative F₀m) := by ring
    rw [e]; exact dvd_mul_of_dvd_right hG₂' (derivative F₁ * V ^ 2 * Polynomial.X)
  have he4 : F₁ ∣ derivative F₁ * (V ^ 2 * Polynomial.X * (F₀m * derivative F₀m)) +
      derivative F₁ * (V ^ 2 * Polynomial.X * (R * (derivative R + derivative F₁ * q))) := by
    have e : derivative F₁ * (V ^ 2 * Polynomial.X * (F₀m * derivative F₀m)) +
        derivative F₁ * (V ^ 2 * Polynomial.X * (R * (derivative R + derivative F₁ * q))) =
        derivative F₁ * V ^ 2 * Polynomial.X *
          (F₀m * derivative F₀m + R * (derivative R + derivative F₁ * q)) := by ring
    rw [e]; exact dvd_mul_of_dvd_right hF₀m'' (derivative F₁ * V ^ 2 * Polynomial.X)
  have he5 : F₁ ∣ derivative F₁ * (V ^ 2 * Polynomial.X * (R * (derivative R + derivative F₁ * q))) +
      derivative F₁ * (Polynomial.X * V * (derivative R + derivative F₁ * q)) := by
    have e : derivative F₁ * (V ^ 2 * Polynomial.X * (R * (derivative R + derivative F₁ * q))) +
        derivative F₁ * (Polynomial.X * V * (derivative R + derivative F₁ * q)) =
        derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * q) * (V ^ 2 * R + V) := by
      ring
    rw [e]
    exact dvd_mul_of_dvd_right hVR (derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * q))
  have hsumm2 : Part11.resInf (derivative F₁ * P₂) F₁ =
      Part11.resInf (derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * q) * V) F₁ := by
    calc Part11.resInf (derivative F₁ * P₂) F₁
        = Part11.resInf (derivative F₁ * (V ^ 2 * Polynomial.X * A₁₂)) F₁ :=
          resInf_eq_of_dvd_add hF₁ hd₁ he1
      _ = Part11.resInf (derivative F₁ * (V ^ 2 * Polynomial.X * G₂)) F₁ :=
          resInf_eq_of_dvd_add hF₁ hd₁ he2
      _ = Part11.resInf (derivative F₁ * (V ^ 2 * Polynomial.X * (F₀m * derivative F₀m))) F₁ :=
          resInf_eq_of_dvd_add hF₁ hd₁ he3
      _ = Part11.resInf (derivative F₁ * (V ^ 2 * Polynomial.X *
            (R * (derivative R + derivative F₁ * q)))) F₁ :=
          resInf_eq_of_dvd_add hF₁ hd₁ he4
      _ = Part11.resInf (derivative F₁ * (Polynomial.X * V * (derivative R + derivative F₁ * q)))
            F₁ :=
          resInf_eq_of_dvd_add hF₁ hd₁ he5
      _ = Part11.resInf (derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * q) * V)
            F₁ := by
          congr 1
          ring
  -- the trace and `e₂` reductions
  have hK : ((Part11.resInf (D_A * P_Z) A : ℤ) : ZMod 2) =
      Part11.resInf (D₂ * P₂) (F₁ ^ 2) := by
    have h := resInf_cast_zmod2 hA hn1 (D_A * P_Z)
    rw [hA2, Polynomial.map_mul] at h
    exact h
  have hN : (Xm.map φ2).charpoly =
      (Polynomial.aeval (Part10.companionMat (F₁ ^ 2)) P₂).charpoly := by
    have h := charpoly_aeval_map hA P_Z
    rw [hA2] at h
    exact h
  have he2X : ((Part8.e2Mat Xm : ℤ) : ZMod 2) = Part11.resInf (derivative F₁ * P₂) F₁ :=
    e2_cast_zmod2 hF₁ hd₁ P₂ (by rw [hAn, hF₁sqd]) Xm hN
  -- assemble
  have hfin : ((Part11.resInf (D_A * P_Z) A + Part8.e2Mat Xm : ℤ) : ZMod 2) =
      Part15b.finTrace F₁ R V q := by
    rw [Int.cast_add, hK, he2X, hsumm1, hsumm2]
    unfold Part15b.finTrace
    rfl
  have hmain : ((Part10.polyRes A (Part15b.frobLift «F̃₀» «F̃₁») : ℤ) : ZMod 8) =
      ((1 + 4 * (Part11.resInf (D_A * P_Z) A + Part8.e2Mat Xm) : ℤ) : ZMod 8) := by
    rw [hnorm, hTrX, hTrY]
    have h8 : (8 : ZMod 8) = 0 := by decide
    calc (1 : ZMod 8) + 2 * Int.cast (2 * Part11.resInf (D_A * P_Z) A) +
          4 * (Int.cast (2 * Part11.resInf (D_A * Q_Z) A) + Int.cast (Part8.e2Mat Xm))
        = 1 + 4 * (Int.cast (Part11.resInf (D_A * P_Z) A) + Int.cast (Part8.e2Mat Xm)) +
            8 * Int.cast (Part11.resInf (D_A * Q_Z) A) := by push_cast; ring
      _ = 1 + 4 * (Int.cast (Part11.resInf (D_A * P_Z) A) + Int.cast (Part8.e2Mat Xm)) := by
            rw [h8, zero_mul, add_zero]
      _ = ((1 + 4 * (Part11.resInf (D_A * P_Z) A + Part8.e2Mat Xm) : ℤ) : ZMod 8) := by
            push_cast
            ring
  rw [hmain, one_add_four_eq, hfin]

/-! ## 7. The unconditional coset form -/

private lemma liftZMod2'_coeff (p : (ZMod 2)[X]) (k : ℕ) :
    (Part15b.liftZMod2' p).coeff k = ((p.coeff k).val : ℤ) := by
  unfold Part15b.liftZMod2'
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

private lemma liftZMod2'_map (p : (ZMod 2)[X]) :
    (Part15b.liftZMod2' p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k
  rw [Polynomial.coeff_map, liftZMod2'_coeff]
  change (((p.coeff k).val : ℤ) : ZMod 2) = p.coeff k
  exact ZMod.natCast_zmod_val (p.coeff k)

private lemma liftZMod2'_natDegree_le (p : (ZMod 2)[X]) :
    (Part15b.liftZMod2' p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZMod2'_coeff]
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h0]
  simp

private lemma liftZMod2'_natDegree (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (Part15b.liftZMod2' p).natDegree = p.natDegree :=
  le_antisymm (liftZMod2'_natDegree_le p) (by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [liftZMod2'_coeff, Polynomial.coeff_natDegree, hpm.leadingCoeff]
    decide)

private lemma liftZMod2'_monic (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (Part15b.liftZMod2' p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftZMod2'_coeff,
    liftZMod2'_natDegree p hpm, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

/-- **Theorem 3.1, Step 3 (coset form), unconditional.**  Instantiating the per-factor Euler
identification of `finite_place_euler_factor_bridge` for `F̃₀(Q) = R̃ + F̃₁ · Q̃_m(Q)` and for its
shift `F̃₀_h(Q)`, the product of the two mod-8 resultants is `1` or `5` according to an explicit
`q_fin`, whose second discrete difference on the box `degreeLT (ZMod 2) (m - deg F₁)` is the
polar alternating form `polarBilin (m - deg F₁) F₁ W`. -/
theorem finite_place_polyRes_mod8_quadratic_coset
    (m : ℕ) (F₁ R h₀ : (ZMod 2)[X]) (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hm : F₁.natDegree < m)
    (hR : R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (hh₀ : h₀ ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (hcop : IsCoprime R F₁) (hcoph : IsCoprime (R + h₀) F₁)
    (V Vh : (ZMod 2)[X]) (hV : F₁ ^ 2 ∣ R * V - 1) (hVh : F₁ ^ 2 ∣ (R + h₀) * Vh - 1) :
    ∃ (W : (ZMod 2)[X])
      (q_fin : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) → ZMod 2),
      (∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        ((Part10.polyRes (Part15b.henselA (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁))
            (Part15b.frobLift (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁)) : ℤ) : ZMod 8) *
          ((Part10.polyRes (Part15b.henselA (Part15b.cosetF0h F₁ R h₀ m Q) (Part15b.liftZMod2' F₁))
            (Part15b.frobLift (Part15b.cosetF0h F₁ R h₀ m Q) (Part15b.liftZMod2' F₁)) : ℤ) :
            ZMod 8) =
          if q_fin Q = 0 then 1 else 5) ∧
      (∀ U W' : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        q_fin (U + W') + q_fin U + q_fin W' + q_fin 0 =
          Part15b.polarBilin (m - F₁.natDegree) F₁ W U W') := by
  refine Part15b.finite_place_polyRes_mod8_quadratic_coset_of_bridge m F₁ R h₀ hF₁ hd₁ hm hR hh₀
    hcop hcoph V Vh hV hVh ?_ ?_
  · intro Q
    have hM : (Part15b.cosetF0 F₁ R m Q).Monic :=
      (Part15b.cosetF0_monic hF₁ hd₁ hR m hm Q).1
    exact finite_place_euler_factor_bridge (Part15b.cosetF0 F₁ R m Q) (Part15b.liftZMod2' F₁)
      F₁ R (Polynomial.X ^ (m - F₁.natDegree) + Q.1) V hM (liftZMod2'_monic F₁ hF₁) hF₁ hd₁
      (liftZMod2'_map F₁) (Part15b.cosetF0_map_zmod2 F₁ R m Q) hcop hV
  · intro Q
    have hM : (Part15b.cosetF0h F₁ R h₀ m Q).Monic :=
      (Part15b.cosetF0h_monic hF₁ hd₁ hR hh₀ m hm Q).1
    exact finite_place_euler_factor_bridge (Part15b.cosetF0h F₁ R h₀ m Q) (Part15b.liftZMod2' F₁)
      F₁ (R + h₀) (Polynomial.X ^ (m - F₁.natDegree) + Q.1) Vh hM (liftZMod2'_monic F₁ hF₁) hF₁
      hd₁ (liftZMod2'_map F₁) (Part15b.cosetF0h_map_zmod2 F₁ R h₀ m Q) hcoph hVh

end Char2Chowla.Part15c
