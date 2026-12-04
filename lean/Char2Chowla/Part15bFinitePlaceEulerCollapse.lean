import Char2Chowla.Part1QuadraticCollapse
import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part8WittHenselMod8
import Char2Chowla.Part10StickelbergerResultantBridge
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part13StickelbergerMod8Unconditional

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Matrix

namespace Char2Chowla.Part15b

/-!
# Part 15b: Finite-place mod-8 Euler collapse and the polar symplectic rank

This module formalizes **Theorem 3.1 Steps 3 & 4** purely over `ℤ[X]`, `(ZMod 8)[X]` and
`(ZMod 2)[X]`, independently of `Part15a`.

The Hensel data are *identical* to the ones of `Part15a` (Wave 92-B1), so that the two modules
compose: for monic lifts `F̃₀` of degree `m` and `F̃₁` of degree `d₁ < m`,

* `F̃ := F̃₀ ^ 2 + X * F̃₁ ^ 2`, `G := F̃₀ * F̃₀' + X * F̃₁ * F̃₁'`,
* `B₁ := G /ₘ F̃₁ ^ 2`, `A₁ := G %ₘ F̃₁ ^ 2`,
* `B₂ := (-A₁ * B₁) /ₘ F̃₁ ^ 2`, `A₂ := (-A₁ * B₁) %ₘ F̃₁ ^ 2`,
* `A := F̃₁ ^ 2 + 2 * A₁ + 4 * A₂`, `B := 1 + 2 * B₁ + 4 * B₂`.
-/

/-! ## 1. The explicit mod-8 Hensel data (identical to `Part15a`) -/

/-- The Frobenius-split integer lift `F̃₀² + X F̃₁²`. -/
noncomputable def frobLift (F₀ F₁ : ℤ[X]) : ℤ[X] := F₀ ^ 2 + Polynomial.X * F₁ ^ 2

/-- `G := F̃₀ F̃₀' + X F̃₁ F̃₁'`, so that `F̃' = F̃₁² + 2 G`. -/
noncomputable def frobG (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  F₀ * derivative F₀ + Polynomial.X * F₁ * derivative F₁

/-- First Hensel quotient `B₁ := G /ₘ F̃₁²`. -/
noncomputable def henselB1 (F₀ F₁ : ℤ[X]) : ℤ[X] := frobG F₀ F₁ /ₘ F₁ ^ 2

/-- First Hensel remainder `A₁ := G %ₘ F̃₁²`. -/
noncomputable def henselA1 (F₀ F₁ : ℤ[X]) : ℤ[X] := frobG F₀ F₁ %ₘ F₁ ^ 2

/-- Second Hensel quotient `B₂ := (-A₁ B₁) /ₘ F̃₁²`. -/
noncomputable def henselB2 (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  (-(henselA1 F₀ F₁ * henselB1 F₀ F₁)) /ₘ F₁ ^ 2

/-- Second Hensel remainder `A₂ := (-A₁ B₁) %ₘ F̃₁²`. -/
noncomputable def henselA2 (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  (-(henselA1 F₀ F₁ * henselB1 F₀ F₁)) %ₘ F₁ ^ 2

/-- The monic Hensel factor `A := F̃₁² + 2 A₁ + 4 A₂` of degree `2 d₁`. -/
noncomputable def henselA (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  F₁ ^ 2 + 2 * henselA1 F₀ F₁ + 4 * henselA2 F₀ F₁

/-- The infinity-place Hensel factor `B := 1 + 2 B₁ + 4 B₂`. -/
noncomputable def henselB (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  1 + 2 * henselB1 F₀ F₁ + 4 * henselB2 F₀ F₁

/-- The Frobenius-split lift rewritten through the Hensel factor:
`F̃ = F̃₀² - 2 X A₁ - 4 X A₂ + X A`. -/
theorem frobLift_eq_hensel (F₀ F₁ : ℤ[X]) :
    frobLift F₀ F₁ =
      F₀ ^ 2 - 2 * (Polynomial.X * henselA1 F₀ F₁) - 4 * (Polynomial.X * henselA2 F₀ F₁)
        + Polynomial.X * henselA F₀ F₁ := by
  unfold frobLift henselA
  ring

/-- `F̃' = F̃₁² + 2 G`. -/
theorem derivative_frobLift (F₀ F₁ : ℤ[X]) :
    derivative (frobLift F₀ F₁) = F₁ ^ 2 + 2 * frobG F₀ F₁ := by
  unfold frobLift frobG
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X]
  simp only [Nat.cast_ofNat, map_ofNat, one_mul]
  ring

theorem frobG_decomp (F₀ F₁ : ℤ[X]) :
    henselA1 F₀ F₁ + F₁ ^ 2 * henselB1 F₀ F₁ = frobG F₀ F₁ := by
  unfold henselA1 henselB1
  exact modByMonic_add_div (frobG F₀ F₁) (F₁ ^ 2)

theorem henselA2_decomp (F₀ F₁ : ℤ[X]) :
    henselA2 F₀ F₁ + F₁ ^ 2 * henselB2 F₀ F₁ =
      -(henselA1 F₀ F₁ * henselB1 F₀ F₁) := by
  unfold henselA2 henselB2
  exact modByMonic_add_div _ _

/-! ### Degree, monicity and the mod-2 reduction of `A` -/

private lemma degree_lt_of_natDegree_lt {p q : ℤ[X]} (h : p.natDegree < q.natDegree) :
    p.degree < q.degree := by
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at h
    omega
  rw [degree_eq_natDegree hq0]
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h)

private lemma degree_two_mul_le {p : ℤ[X]} : (2 * p).degree ≤ p.degree := by
  have h : (2 : ℤ[X]) * p = p + p := by ring
  rw [h]
  exact le_trans (degree_add_le _ _) (le_of_eq (max_self _))

private lemma degree_four_mul_le {p : ℤ[X]} : (4 * p).degree ≤ p.degree := by
  have h : (4 : ℤ[X]) * p = (p + p) + (p + p) := by ring
  rw [h]
  exact le_trans (degree_add_le _ _)
    (max_le (le_trans (degree_add_le _ _) (le_of_eq (max_self _)))
      (le_trans (degree_add_le _ _) (le_of_eq (max_self _))))

private lemma natDegree_two_mul_le {p : ℤ[X]} : (2 * p).natDegree ≤ p.natDegree := by
  have h : (2 : ℤ[X]) * p = p + p := by ring
  rw [h]
  exact le_trans (natDegree_add_le _ _) (le_of_eq (max_self _))

private lemma natDegree_four_mul_le {p : ℤ[X]} : (4 * p).natDegree ≤ p.natDegree := by
  have h : (4 : ℤ[X]) * p = (p + p) + (p + p) := by ring
  rw [h]
  exact le_trans (natDegree_add_le _ _)
    (max_le (le_trans (natDegree_add_le _ _) (le_of_eq (max_self _)))
      (le_trans (natDegree_add_le _ _) (le_of_eq (max_self _))))

theorem henselA1_natDegree_lt {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    (henselA1 F₀ F₁).natDegree < (F₁ ^ 2).natDegree := by
  unfold henselA1
  refine natDegree_modByMonic_lt _ (hF₁.pow 2) ?_
  intro h
  have := congrArg Polynomial.natDegree h
  rw [natDegree_pow, natDegree_one] at this
  omega

theorem henselA2_natDegree_lt {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    (henselA2 F₀ F₁).natDegree < (F₁ ^ 2).natDegree := by
  unfold henselA2
  refine natDegree_modByMonic_lt _ (hF₁.pow 2) ?_
  intro h
  have := congrArg Polynomial.natDegree h
  rw [natDegree_pow, natDegree_one] at this
  omega

/-- `A` is monic of degree `2 d₁`. -/
theorem henselA_monic {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    (henselA F₀ F₁).Monic := by
  unfold henselA
  have h1 : (2 * henselA1 F₀ F₁).degree < (F₁ ^ 2).degree :=
    lt_of_le_of_lt degree_two_mul_le
      (degree_lt_of_natDegree_lt (henselA1_natDegree_lt hF₁ hd₁))
  have h2 : (4 * henselA2 F₀ F₁).degree < (F₁ ^ 2 + 2 * henselA1 F₀ F₁).degree := by
    rw [degree_add_eq_left_of_degree_lt h1]
    exact lt_of_le_of_lt degree_four_mul_le
      (degree_lt_of_natDegree_lt (henselA2_natDegree_lt hF₁ hd₁))
  exact ((hF₁.pow 2).add_of_left h1).add_of_left h2

theorem henselA_natDegree {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    (henselA F₀ F₁).natDegree = 2 * F₁.natDegree := by
  unfold henselA
  have h1 : (2 * henselA1 F₀ F₁).natDegree < (F₁ ^ 2).natDegree :=
    lt_of_le_of_lt natDegree_two_mul_le (henselA1_natDegree_lt hF₁ hd₁)
  have h2 : (4 * henselA2 F₀ F₁).natDegree < (F₁ ^ 2 + 2 * henselA1 F₀ F₁).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt h1]
    exact lt_of_le_of_lt natDegree_four_mul_le (henselA2_natDegree_lt hF₁ hd₁)
  rw [natDegree_add_eq_left_of_natDegree_lt h2, natDegree_add_eq_left_of_natDegree_lt h1,
    natDegree_pow]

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

/-- The mod-2 reduction of `A` is the square `F₁²`. -/
theorem henselA_map_zmod2 (F₀ F₁ : ℤ[X]) :
    (henselA F₀ F₁).map (Int.castRingHom (ZMod 2)) =
      (F₁.map (Int.castRingHom (ZMod 2))) ^ 2 := by
  unfold henselA
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
    Polynomial.map_mul]
  have h2 : (2 : ℤ[X]) = Polynomial.C 2 := by simp
  have h4 : (4 : ℤ[X]) = Polynomial.C 4 := by simp
  rw [h2, h4, map_int_zmod2 2 (by decide), map_int_zmod2 4 (by decide)]
  simp

/-! ## 2. Coprimality lifts from `ZMod 2` to `ZMod 8` -/

/-- Coefficientwise lift `(ZMod 2)[X] → ℤ[X]`. -/
private noncomputable def liftZ (p : (ZMod 2)[X]) : ℤ[X] :=
  ∑ i ∈ p.support, Polynomial.C ((p.coeff i).val : ℤ) * Polynomial.X ^ i

private lemma coeff_liftZ (p : (ZMod 2)[X]) (j : ℕ) :
    (liftZ p).coeff j = ((p.coeff j).val : ℤ) := by
  unfold liftZ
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

private lemma map_liftZ (p : (ZMod 2)[X]) :
    (liftZ p).map (Int.castRingHom (ZMod 2)) = p := by
  ext j
  rw [Polynomial.coeff_map, coeff_liftZ]
  change ((p.coeff j).val : ZMod 2) = p.coeff j
  exact ZMod.natCast_zmod_val (p.coeff j)

/-- **Hensel lifting of coprimality.**  If the mod-2 reductions of `p` and `q` are coprime, then
so are their mod-8 reductions. -/
private theorem isCoprime_zmod8_of_zmod2 (p q : ℤ[X])
    (h : IsCoprime (p.map (Int.castRingHom (ZMod 2))) (q.map (Int.castRingHom (ZMod 2)))) :
    IsCoprime (p.map (Int.castRingHom (ZMod 8))) (q.map (Int.castRingHom (ZMod 8))) := by
  let φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let φ8 : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  obtain ⟨u, v, huv⟩ := h
  let U : ℤ[X] := liftZ u
  let V : ℤ[X] := liftZ v
  let w : ℤ[X] := U * p + V * q - 1
  have hw : w.map φ2 = 0 := by
    dsimp only [w, U, V]
    rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      map_liftZ, map_liftZ, Polynomial.map_one, huv, sub_self]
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

/-! ## 3. The mod-8 norm expansion of `polyRes A F̃` -/

/-- The companion matrices of `Part10` and `Part11` agree. -/
private lemma companionMat_eq (A : (ZMod 8)[X]) :
    Part11.companionMat A = Part10.companionMat A := by
  ext i j
  rw [Part11.companionMat_apply_ite]
  rfl

/-- **Trace parity.**  If the derivative of the monic `Ā ∈ (ZMod 8)[X]` reduces to `0` modulo `2`,
then the trace of `y(companionMat Ā)` is even for every `y`. -/
private lemma trace_zmod8_even (Ā : (ZMod 8)[X]) (hĀ : Ā.Monic) (hd : 1 ≤ Ā.natDegree)
    (hderiv : (derivative Ā).map (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) = 0)
    (y : (ZMod 8)[X]) :
    ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
      (Matrix.trace (Polynomial.aeval (Part10.companionMat Ā) y)) = 0 := by
  rw [← companionMat_eq, Part11.euler_trace_formula_companion hĀ hd, ← Polynomial.coeff_map]
  rw [Polynomial.map_modByMonic (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) hĀ,
    Polynomial.map_mul, hderiv, zero_mul, Polynomial.zero_modByMonic, Polynomial.coeff_zero]

/-- **The mod-8 norm data.**  This is the strengthened form of `polyRes_A_mod8_trace_e2`: it also
records that the two traces `Tr_E(X)` and `Tr_E(Y)` are even. -/
private theorem exists_norm_data (F₀ F₁ : ℤ[X]) (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree)
    (hcop : IsCoprime (F₀.map (Int.castRingHom (ZMod 2))) (F₁.map (Int.castRingHom (ZMod 2)))) :
    ∃ (X Y : Matrix (Fin (henselA F₀ F₁).natDegree) (Fin (henselA F₀ F₁).natDegree) ℤ),
      ((Part10.polyRes (henselA F₀ F₁) (frobLift F₀ F₁) : ℤ) : ZMod 8) =
        1 + 2 * Int.cast (Matrix.trace X) +
          4 * (Int.cast (Matrix.trace Y) + Int.cast (Part8.e2Mat X)) ∧
      ((Matrix.trace X : ℤ) : ZMod 2) = 0 ∧
      ((Matrix.trace Y : ℤ) : ZMod 2) = 0 := by
  let φ2 : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let φ8 : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  have hnt8 : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  set A := henselA F₀ F₁
  have hA : A.Monic := henselA_monic hF₁ hd₁
  let Ā : (ZMod 8)[X] := A.map φ8
  have hĀ : Ā.Monic := hA.map φ8
  have hn : Ā.natDegree = A.natDegree := by
    apply le_antisymm (Polynomial.natDegree_map_le)
    apply Polynomial.le_natDegree_of_ne_zero
    rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, hA.leadingCoeff, map_one]
    decide
  let e : Fin Ā.natDegree ≃ Fin A.natDegree := finCongr hn
  let M : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) :=
    (Part10.companionMat Ā).reindex e e
  have hae : ∀ p : (ZMod 8)[X],
      Polynomial.aeval M p = (Polynomial.aeval (Part10.companionMat Ā) p).reindex e e := by
    intro p
    dsimp only [M]
    rw [← Part10.reindexAlgEquiv_apply_eq e (Part10.companionMat Ā),
      Polynomial.aeval_algHom_apply, Part10.reindexAlgEquiv_apply_eq]
  have hAeval0 : Polynomial.aeval M Ā = 0 := by
    rw [hae, Part10.aeval_companionMat_self hĀ]
    simp
  have hdetM : ∀ p : (ZMod 8)[X], Matrix.det (Polynomial.aeval M p) =
      Matrix.det (Polynomial.aeval (Part10.companionMat Ā) p) := by
    intro p
    rw [hae p, Matrix.det_reindex_self]
  have hres : φ8 (Part10.polyRes A (frobLift F₀ F₁)) =
      Matrix.det (Polynomial.aeval M ((frobLift F₀ F₁).map φ8)) := by
    rw [Part10.polyRes_cast_eq φ8 hA (frobLift F₀ F₁)]
    unfold Part10.polyRes
    exact (hdetM _).symm
  let a₁ : (ZMod 8)[X] := Polynomial.X * (henselA1 F₀ F₁).map φ8
  let a₂ : (ZMod 8)[X] := Polynomial.X * (henselA2 F₀ F₁).map φ8
  have hF : (frobLift F₀ F₁).map φ8 =
      (F₀.map φ8) ^ 2 - (a₁ + a₁) - ((a₂ + a₂) + (a₂ + a₂)) + Polynomial.X * Ā := by
    dsimp only [Ā, A, a₁, a₂]
    have hc := congrArg (Polynomial.map φ8) (frobLift_eq_hensel F₀ F₁)
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_ofNat, Polynomial.map_X] at hc
    rw [hc]
    ring
  let U : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M (F₀.map φ8)
  let N₁ : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M a₁
  let N₂ : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := Polynomial.aeval M a₂
  have hdetF : Polynomial.aeval M ((frobLift F₀ F₁).map φ8) =
      U ^ 2 - (2 : ZMod 8) • N₁ - (4 : ZMod 8) • N₂ := by
    rw [hF]
    simp only [map_add, map_sub, map_pow, map_mul, hAeval0, mul_zero, add_zero]
    have hsm : (4 : ZMod 8) • (aeval M) a₂ = (2 : ZMod 8) • ((2 : ZMod 8) • (aeval M) a₂) := by
      ext i j
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [← two_smul (ZMod 8), ← two_smul (ZMod 8), ← two_smul (ZMod 8), hsm]
  -- the Bézout inverse of the unit `F̃₀` in `E`
  have hcop2 : IsCoprime (F₀.map φ2) (A.map φ2) := by
    have hA2 : A.map φ2 = (F₁.map φ2) ^ 2 := henselA_map_zmod2 F₀ F₁
    rw [hA2]
    exact hcop.pow_right (n := 2)
  have hcop8 : IsCoprime (F₀.map φ8) Ā := isCoprime_zmod8_of_zmod2 F₀ A hcop2
  obtain ⟨a, b, hab⟩ := hcop8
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
  let Xm : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := -(Wi * N₁)
  let Ym : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := -(Wi * N₂)
  have hWX : W * Xm = -N₁ := by
    dsimp only [Xm]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hWWi, Matrix.one_mul]
  have hWY : W * Ym = -N₂ := by
    dsimp only [Ym]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hWWi, Matrix.one_mul]
  have hfac : Polynomial.aeval M ((frobLift F₀ F₁).map φ8) =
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
  have hdetU : Matrix.det U = φ8 (Part10.polyRes A F₀) := by
    dsimp only [U]
    rw [hdetM, Part10.polyRes_cast_eq φ8 hA F₀]
    rfl
  have hdetU2 : Matrix.det U ^ 2 = 1 := by
    rw [hdetU]
    have hsq := (Part10.polyRes_odd_of_isCoprime_zmod2 hA hF₀ hcop2.symm).2
    exact hsq
  have hdet_eq : Matrix.det (Polynomial.aeval M ((frobLift F₀ F₁).map φ8)) =
      Matrix.det (1 + (2 : ZMod 8) • Xm + (4 : ZMod 8) • Ym) := by
    rw [hfac, Matrix.det_mul]
    have hWdet : Matrix.det W = Matrix.det U ^ 2 := by
      dsimp only [W]
      rw [Matrix.det_pow]
    rw [hWdet, hdetU2, one_mul]
  let X : Matrix (Fin A.natDegree) (Fin A.natDegree) ℤ := Xm.map (fun c => (c.val : ℤ))
  let Y : Matrix (Fin A.natDegree) (Fin A.natDegree) ℤ := Ym.map (fun c => (c.val : ℤ))
  have hX : X.map φ8 = Xm := by
    ext i j
    simp only [X, Matrix.map_apply, φ8, Int.coe_castRingHom]
    exact ZMod.natCast_zmod_val (Xm i j)
  have hY : Y.map φ8 = Ym := by
    ext i j
    simp only [Y, Matrix.map_apply, φ8, Int.coe_castRingHom]
    exact ZMod.natCast_zmod_val (Ym i j)
  have hmap1 : (1 + (2 : ℤ) • X + (4 : ℤ) • Y).map φ8 =
      1 + (2 : ZMod 8) • Xm + (4 : ZMod 8) • Ym := by
    ext i j
    have hXij : φ8 (X i j) = Xm i j := congrArg (fun N => N i j) hX
    have hYij : φ8 (Y i j) = Ym i j := congrArg (fun N => N i j) hY
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, map_add, map_mul, map_ofNat]
    split_ifs <;> simp [hXij, hYij]
  have hdet8 : Matrix.det (1 + (2 : ZMod 8) • Xm + (4 : ZMod 8) • Ym) =
      φ8 (1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + Part8.e2Mat X)) := by
    rw [← hmap1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Part8.det_one_add_two_X_add_four_Y_mod8 A.natDegree X Y
  have hmain : φ8 (Part10.polyRes A (frobLift F₀ F₁)) =
      1 + 2 * Int.cast (Matrix.trace X) +
        4 * (Int.cast (Matrix.trace Y) + Int.cast (Part8.e2Mat X)) := by
    rw [hres, hdet_eq, hdet8]
    change ((1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + Part8.e2Mat X) : ℤ) : ZMod 8) = _
    push_cast
    ring
  -- the trace parity: `derivative Ā` reduces to `0` modulo 2
  have hderivA : derivative A =
      (F₁ * derivative F₁ + derivative (henselA1 F₀ F₁) + 2 * derivative (henselA2 F₀ F₁)) +
      (F₁ * derivative F₁ + derivative (henselA1 F₀ F₁) + 2 * derivative (henselA2 F₀ F₁)) := by
    dsimp only [A]
    unfold henselA
    have e1 : F₁ ^ 2 = F₁ * F₁ := sq F₁
    have e2 : (2 : ℤ[X]) * henselA1 F₀ F₁ = henselA1 F₀ F₁ + henselA1 F₀ F₁ := by ring
    have e4 : (4 : ℤ[X]) * henselA2 F₀ F₁ =
        (henselA2 F₀ F₁ + henselA2 F₀ F₁) + (henselA2 F₀ F₁ + henselA2 F₀ F₁) := by ring
    rw [e1, e2, e4]
    simp only [derivative_add, derivative_mul]
    ring
  have hself : ∀ p : (ZMod 2)[X], p + p = 0 := by
    intro p
    have : p + p = (2 : (ZMod 2)[X]) * p := by ring
    rw [this]
    have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
    rw [h2, zero_mul]
  have hderiv8 : (derivative Ā).map (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) = 0 := by
    rw [show derivative Ā = (derivative A).map φ8 from Polynomial.derivative_map A φ8,
      hderivA, Polynomial.map_map, Polynomial.map_add]
    exact hself _
  have hn1 : 1 ≤ Ā.natDegree := by
    rw [hn, henselA_natDegree hF₁ hd₁]
    omega
  have htrM : ∀ p : (ZMod 8)[X], Matrix.trace (Polynomial.aeval M p) =
      Matrix.trace (Polynomial.aeval (Part10.companionMat Ā) p) := by
    intro p
    rw [hae p]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun i => Polynomial.aeval (Part10.companionMat Ā) p i i)
  have htrX : ((Matrix.trace X : ℤ) : ZMod 2) = 0 := by
    have h1 : ((Matrix.trace X : ℤ) : ZMod 8) = Matrix.trace Xm := by
      simp only [X, Matrix.trace, Matrix.diag_apply, Matrix.map_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ZMod.natCast_zmod_val (Xm i i)
    have hXm : Xm = Polynomial.aeval M (-(a * a * a₁)) := by
      dsimp only [Xm, Wi, N₁, Pa, a₁]
      simp only [map_neg, map_mul, Polynomial.aeval_X]
    have h3 : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (((Matrix.trace X : ℤ) : ZMod 8)) =
        ((Matrix.trace X : ℤ) : ZMod 2) :=
      map_intCast (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) (Matrix.trace X)
    rw [h1] at h3
    rw [← h3, hXm, htrM]
    exact trace_zmod8_even Ā hĀ hn1 hderiv8 _
  have htrY : ((Matrix.trace Y : ℤ) : ZMod 2) = 0 := by
    have h1 : ((Matrix.trace Y : ℤ) : ZMod 8) = Matrix.trace Ym := by
      simp only [Y, Matrix.trace, Matrix.diag_apply, Matrix.map_apply]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ZMod.natCast_zmod_val (Ym i i)
    have hYm : Ym = Polynomial.aeval M (-(a * a * a₂)) := by
      dsimp only [Ym, Wi, N₂, Pa, a₂]
      simp only [map_neg, map_mul, Polynomial.aeval_X]
    have h3 : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (((Matrix.trace Y : ℤ) : ZMod 8)) =
        ((Matrix.trace Y : ℤ) : ZMod 2) :=
      map_intCast (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)) (Matrix.trace Y)
    rw [h1] at h3
    rw [← h3, hYm, htrM]
    exact trace_zmod8_even Ā hĀ hn1 hderiv8 _
  exact ⟨X, Y, hmain, htrX, htrY⟩

/-- **Theorem 3.1, Step 3 (norm expansion).**  For the Hensel factor `A = F̃₁² + 2 A₁ + 4 A₂` and
the Frobenius-split lift `F̃ = F̃₀² + X F̃₁²`, there are explicit integer matrices `X`, `Y` (the
matrices of multiplication by `-X A₁ / F̃₀²` and `-X A₂ / F̃₀²` on `E = (ZMod 8)[X]/(A)`) such
that
`polyRes A F̃ ≡ 1 + 2 · Tr_E(X) + 4 · (Tr_E(Y) + e₂(M_X))` modulo `8`. -/
theorem polyRes_A_mod8_trace_e2 (F₀ F₁ : ℤ[X]) (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree)
    (hcop : IsCoprime (F₀.map (Int.castRingHom (ZMod 2))) (F₁.map (Int.castRingHom (ZMod 2)))) :
    ∃ (X Y : Matrix (Fin (henselA F₀ F₁).natDegree) (Fin (henselA F₀ F₁).natDegree) ℤ),
      ((Part10.polyRes (henselA F₀ F₁) (frobLift F₀ F₁) : ℤ) : ZMod 8) =
        1 + 2 * Int.cast (Matrix.trace X) +
          4 * (Int.cast (Matrix.trace Y) + Int.cast (Part8.e2Mat X)) := by
  obtain ⟨X, Y, h, _, _⟩ := exists_norm_data F₀ F₁ hF₀ hF₁ hd₁ hcop
  exact ⟨X, Y, h⟩

/-! ## 4. The split basis of `(ZMod 2)[X]/(F₁ ^ 2)` and the `blockLT` structure -/

/-- The `i`-th coordinate of `p` in the split basis `{1, …, T^(d₁-1), F₁, …, T^(d₁-1) F₁}` of
`(ZMod 2)[X]/(F₁ ^ 2)`, read off the `T^i`-part. -/
noncomputable def splitCoord1 (F₁ : (ZMod 2)[X]) (p : (ZMod 2)[X]) (i : Fin F₁.natDegree) :
    ZMod 2 :=
  ((p %ₘ F₁ ^ 2) %ₘ F₁).coeff i.1

/-- The `i`-th coordinate of `p` in the split basis, read off the `T^i F₁`-part. -/
noncomputable def splitCoord2 (F₁ : (ZMod 2)[X]) (p : (ZMod 2)[X]) (i : Fin F₁.natDegree) :
    ZMod 2 :=
  (((p %ₘ F₁ ^ 2) - (p %ₘ F₁ ^ 2) %ₘ F₁) /ₘ F₁).coeff i.1

/-- The split basis vectors `T^j` and `T^j F₁`. -/
noncomputable def splitBasisVec (F₁ : (ZMod 2)[X]) :
    Fin F₁.natDegree ⊕ Fin F₁.natDegree → (ZMod 2)[X]
  | Sum.inl j => Polynomial.X ^ j.1
  | Sum.inr j => Polynomial.X ^ j.1 * F₁

/-- The matrix of multiplication by `T` on `(ZMod 2)[X]/(F₁ ^ 2)` in the split basis. -/
noncomputable def mulMatX (F₁ : (ZMod 2)[X]) :
    Matrix (Fin F₁.natDegree ⊕ Fin F₁.natDegree) (Fin F₁.natDegree ⊕ Fin F₁.natDegree) (ZMod 2) :=
  Matrix.of fun i j =>
    match i, j with
    | Sum.inl i, _ => splitCoord1 F₁ (Polynomial.X * splitBasisVec F₁ j) i
    | Sum.inr i, _ => splitCoord2 F₁ (Polynomial.X * splitBasisVec F₁ j) i

/-- The lower-left block of the multiplication matrix of `T`: it records the `T^(d₁-1) ↦ F₁`
transition. -/
def shiftBlock (d : ℕ) : Matrix (Fin d) (Fin d) (ZMod 2) :=
  Matrix.of fun i j => if j.1 = d - 1 ∧ i.1 = 0 then 1 else 0

/-- **Theorem 3.1, Step 3 (`blockLT` trace and `e₂` elimination).**  For a monic `F₁` of degree
`d₁ ≥ 1`, the matrix of multiplication by `T` on `(ZMod 2)[X]/(F₁ ^ 2)` in the split basis
`{1, …, T^(d₁-1), F₁, …, T^(d₁-1) F₁}` is `Part8.blockLT (companionMat F₁) C`.  Consequently its
trace vanishes, its characteristic polynomial is `F₁ ^ 2`, and its `e₂` invariant is
`(Tr_{(ZMod 2)[X]/(F₁)}(T)) ^ 2`.  For every integer lift `N` of this matrix, `Tr_E(X)` is even
(so `4 · Tr_E(Y) = 0` in `ZMod 8` for the `A₂`-part) and `e₂(N)` reduces to
`(Tr_{(ZMod 2)[X]/(F₁)}(T)) ^ 2` modulo `2`. -/
theorem blockLT_trace_and_e2_elimination {F₁ : (ZMod 2)[X]} (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) :
    mulMatX F₁ = Part8.blockLT (Part10.companionMat F₁) (shiftBlock F₁.natDegree) ∧
    Matrix.trace (mulMatX F₁) = 0 ∧
    (mulMatX F₁).charpoly = F₁ ^ 2 ∧
    (mulMatX F₁).charpoly.coeff (2 * F₁.natDegree - 2) =
      (Matrix.trace (Part10.companionMat F₁)) ^ 2 ∧
    ∀ N : Matrix (Fin F₁.natDegree ⊕ Fin F₁.natDegree)
        (Fin F₁.natDegree ⊕ Fin F₁.natDegree) ℤ,
      N.map (Int.castRingHom (ZMod 2)) = mulMatX F₁ →
      (4 : ZMod 8) * Int.cast (Matrix.trace N) = 0 ∧
      (∃ k : ZMod 8, Int.cast (Matrix.trace N) = 2 * k) ∧
      ((∑ s ∈ (Finset.univ : Finset (Fin F₁.natDegree ⊕ Fin F₁.natDegree)).powersetCard 2,
          (N.submatrix (Subtype.val : s → Fin F₁.natDegree ⊕ Fin F₁.natDegree)
            (Subtype.val : s → Fin F₁.natDegree ⊕ Fin F₁.natDegree)).det : ℤ) : ZMod 2) =
        (Matrix.trace (Part10.companionMat F₁)) ^ 2 := by
  let r : (ZMod 2)[X] := Polynomial.X ^ F₁.natDegree - F₁
  have hF₁sq : (F₁ ^ 2).Monic := hF₁.pow 2
  have hF₁sq_deg : (F₁ ^ 2).natDegree = 2 * F₁.natDegree := by rw [natDegree_pow]
  have hmod_self : F₁ %ₘ F₁ = 0 := (modByMonic_eq_zero_iff_dvd hF₁).mpr ⟨1, by ring⟩
  have hmod_sq_self : F₁ ^ 2 %ₘ F₁ ^ 2 = 0 :=
    (modByMonic_eq_zero_iff_dvd hF₁sq).mpr ⟨1, by ring⟩
  have hmod_mul : ∀ k : ℕ, (F₁ * Polynomial.X ^ k) %ₘ F₁ = 0 :=
    fun k => (modByMonic_eq_zero_iff_dvd hF₁).mpr ⟨Polynomial.X ^ k, by ring⟩
  have hdiv_self : F₁ /ₘ F₁ = 1 := by
    have := mul_divByMonic_cancel_left 1 hF₁
    simpa using this
  have hmod_r : (r * F₁) %ₘ F₁ = 0 := (modByMonic_eq_zero_iff_dvd hF₁).mpr ⟨r, by ring⟩
  -- basic facts about `r = T^(F₁.natDegree) - F₁`
  have hcd : F₁.coeff F₁.natDegree = 1 := hF₁.coeff_natDegree
  have hr_deg : r.natDegree < F₁.natDegree := by
    refine lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr ?_) (by omega : F₁.natDegree - 1 < F₁.natDegree)
    intro m hm
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases hmd : m = F₁.natDegree
    · simp [hmd, hcd]
    · simp [hmd, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F₁.natDegree < m)]
  have hr_coeff : ∀ i : Fin F₁.natDegree, r.coeff i.1 = -F₁.coeff i.1 := by
    intro i
    simp only [r, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    simp [show i.1 ≠ F₁.natDegree by omega]
  have hXdeg : Polynomial.X ^ F₁.natDegree = F₁ + r := by
    dsimp only [r]
    ring
  have hXj : ∀ j : Fin F₁.natDegree,
      (Polynomial.X * Polynomial.X ^ j.1 : (ZMod 2)[X]) = Polynomial.X ^ (j.1 + 1) := by
    intro j
    ring
  have hmodsq : ∀ j : Fin F₁.natDegree,
      (Polynomial.X ^ (j.1 + 1) : (ZMod 2)[X]) %ₘ F₁ ^ 2 = Polynomial.X ^ (j.1 + 1) := by
    intro j
    exact Part11.modByMonic_eq_self_of_natDegree_lt hF₁sq
      (by rw [natDegree_X_pow, hF₁sq_deg]; omega)
  -- coordinate computations
  have hc1 : ∀ (j : Fin F₁.natDegree) (i : Fin F₁.natDegree),
      splitCoord1 F₁ (Polynomial.X * Polynomial.X ^ j.1) i =
        Part10.companionMat F₁ i j := by
    intro j i
    unfold splitCoord1
    rw [hXj j, hmodsq j]
    by_cases hj : j.1 + 1 < F₁.natDegree
    · have hmod1 : (Polynomial.X ^ (j.1 + 1) : (ZMod 2)[X]) %ₘ F₁ = Polynomial.X ^ (j.1 + 1) :=
        Part11.modByMonic_eq_self_of_natDegree_lt hF₁ (by rw [natDegree_X_pow]; omega)
      rw [hmod1, Polynomial.coeff_X_pow]
      unfold Part10.companionMat Part10.companionMatAux
      rw [Matrix.of_apply]
      have hnot : j.1 ≠ F₁.natDegree - 1 := by omega
      by_cases hij : i.1 = j.1 + 1
      · simp [hij]
      · simp [hij, hnot]
    · rw [show j.1 + 1 = F₁.natDegree by omega, hXdeg, add_modByMonic,
        hmod_self, zero_add,
        Part11.modByMonic_eq_self_of_natDegree_lt hF₁ hr_deg, hr_coeff i]
      unfold Part10.companionMat Part10.companionMatAux
      rw [Matrix.of_apply]
      have hne : i.1 ≠ j.1 + 1 := by omega
      have hj1 : j.1 = F₁.natDegree - 1 := by omega
      simp only [hne, ↓reduceIte]
      simp only [hj1, ↓reduceIte]
  have hc2 : ∀ (j : Fin F₁.natDegree) (i : Fin F₁.natDegree),
      splitCoord2 F₁ (Polynomial.X * Polynomial.X ^ j.1) i = shiftBlock F₁.natDegree i j := by
    intro j i
    unfold splitCoord2
    rw [hXj j, hmodsq j]
    by_cases hj : j.1 + 1 < F₁.natDegree
    · have hmod1 : (Polynomial.X ^ (j.1 + 1) : (ZMod 2)[X]) %ₘ F₁ = Polynomial.X ^ (j.1 + 1) :=
        Part11.modByMonic_eq_self_of_natDegree_lt hF₁ (by rw [natDegree_X_pow]; omega)
      rw [hmod1, sub_self, zero_divByMonic, Polynomial.coeff_zero]
      unfold shiftBlock
      rw [Matrix.of_apply]
      have hnot : j.1 ≠ F₁.natDegree - 1 := by omega
      simp [hnot]
    · rw [show j.1 + 1 = F₁.natDegree by omega, hXdeg, add_modByMonic,
        hmod_self, zero_add,
        Part11.modByMonic_eq_self_of_natDegree_lt hF₁ hr_deg]
      have hsub : F₁ + r - r = F₁ := by ring
      rw [hsub, hdiv_self, Polynomial.coeff_one]
      unfold shiftBlock
      rw [Matrix.of_apply]
      have hj1 : j.1 = F₁.natDegree - 1 := by omega
      simp [hj1]
  have hd1 : ∀ (j : Fin F₁.natDegree) (i : Fin F₁.natDegree),
      splitCoord1 F₁ (Polynomial.X * (Polynomial.X ^ j.1 * F₁)) i = 0 := by
    intro j i
    unfold splitCoord1
    have hrew : (Polynomial.X * (Polynomial.X ^ j.1 * F₁) : (ZMod 2)[X]) =
        F₁ * Polynomial.X ^ (j.1 + 1) := by ring
    rw [hrew]
    by_cases hj : j.1 + 1 < F₁.natDegree
    · have hmod2 : (F₁ * Polynomial.X ^ (j.1 + 1) : (ZMod 2)[X]) %ₘ F₁ ^ 2 =
          F₁ * Polynomial.X ^ (j.1 + 1) := by
        refine Part11.modByMonic_eq_self_of_natDegree_lt hF₁sq ?_
        have hle : (F₁ * Polynomial.X ^ (j.1 + 1)).natDegree ≤ F₁.natDegree + (j.1 + 1) := by
          calc (F₁ * Polynomial.X ^ (j.1 + 1)).natDegree
              ≤ F₁.natDegree + (Polynomial.X ^ (j.1 + 1)).natDegree := natDegree_mul_le
            _ = F₁.natDegree + (j.1 + 1) := by rw [natDegree_X_pow]
        omega
      rw [hmod2, hmod_mul (j.1 + 1), Polynomial.coeff_zero]
    · have hjeq : j.1 + 1 = F₁.natDegree := by omega
      have hmod2 : (F₁ * Polynomial.X ^ (j.1 + 1) : (ZMod 2)[X]) %ₘ F₁ ^ 2 = r * F₁ := by
        rw [hjeq, hXdeg]
        have hexp : F₁ * (F₁ + r) = F₁ ^ 2 + r * F₁ := by ring
        rw [hexp, add_modByMonic, hmod_sq_self, zero_add]
        refine Part11.modByMonic_eq_self_of_natDegree_lt hF₁sq ?_
        have hle : (r * F₁).natDegree ≤ r.natDegree + F₁.natDegree := natDegree_mul_le
        omega
      rw [hmod2, hmod_r, Polynomial.coeff_zero]
  have hd2 : ∀ (j : Fin F₁.natDegree) (i : Fin F₁.natDegree),
      splitCoord2 F₁ (Polynomial.X * (Polynomial.X ^ j.1 * F₁)) i =
        Part10.companionMat F₁ i j := by
    intro j i
    unfold splitCoord2
    have hrew : (Polynomial.X * (Polynomial.X ^ j.1 * F₁) : (ZMod 2)[X]) =
        F₁ * Polynomial.X ^ (j.1 + 1) := by ring
    by_cases hj : j.1 + 1 < F₁.natDegree
    · have hmod2 : (F₁ * Polynomial.X ^ (j.1 + 1) : (ZMod 2)[X]) %ₘ F₁ ^ 2 =
          F₁ * Polynomial.X ^ (j.1 + 1) := by
        refine Part11.modByMonic_eq_self_of_natDegree_lt hF₁sq ?_
        have hle : (F₁ * Polynomial.X ^ (j.1 + 1)).natDegree ≤ F₁.natDegree + (j.1 + 1) := by
          calc (F₁ * Polynomial.X ^ (j.1 + 1)).natDegree
              ≤ F₁.natDegree + (Polynomial.X ^ (j.1 + 1)).natDegree := natDegree_mul_le
            _ = F₁.natDegree + (j.1 + 1) := by rw [natDegree_X_pow]
        omega
      rw [hrew, hmod2, hmod_mul (j.1 + 1),
        sub_zero, mul_divByMonic_cancel_left (Polynomial.X ^ (j.1 + 1)) hF₁, Polynomial.coeff_X_pow]
      unfold Part10.companionMat Part10.companionMatAux
      rw [Matrix.of_apply]
      have hnot : j.1 ≠ F₁.natDegree - 1 := by omega
      by_cases hij : i.1 = j.1 + 1
      · simp [hij]
      · simp [hij, hnot]
    · have hjeq : j.1 + 1 = F₁.natDegree := by omega
      have hmod2 : (F₁ * Polynomial.X ^ (j.1 + 1) : (ZMod 2)[X]) %ₘ F₁ ^ 2 = r * F₁ := by
        rw [hjeq, hXdeg]
        have hexp : F₁ * (F₁ + r) = F₁ ^ 2 + r * F₁ := by ring
        rw [hexp, add_modByMonic, hmod_sq_self, zero_add]
        refine Part11.modByMonic_eq_self_of_natDegree_lt hF₁sq ?_
        have hle : (r * F₁).natDegree ≤ r.natDegree + F₁.natDegree := natDegree_mul_le
        omega
      have hrF : r * F₁ = F₁ * r := mul_comm r F₁
      rw [hrew, hmod2, hmod_r, sub_zero, hrF, mul_divByMonic_cancel_left r hF₁, hr_coeff i]
      unfold Part10.companionMat Part10.companionMatAux
      rw [Matrix.of_apply]
      have hne : i.1 ≠ j.1 + 1 := by omega
      have hj1 : j.1 = F₁.natDegree - 1 := by omega
      simp only [hne, ↓reduceIte]
      simp only [hj1, ↓reduceIte]
  have hblock : mulMatX F₁ = Part8.blockLT (Part10.companionMat F₁) (shiftBlock F₁.natDegree) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [mulMatX, Matrix.of_apply, splitBasisVec, Part8.blockLT, Matrix.fromBlocks_apply₁₁]
        exact hc1 j i
      | inr j =>
        simp only [mulMatX, Matrix.of_apply, splitBasisVec, Part8.blockLT, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply]
        exact hd1 j i
    | inr i =>
      cases j with
      | inl j =>
        simp only [mulMatX, Matrix.of_apply, splitBasisVec, Part8.blockLT, Matrix.fromBlocks_apply₂₁]
        exact hc2 j i
      | inr j =>
        simp only [mulMatX, Matrix.of_apply, splitBasisVec, Part8.blockLT, Matrix.fromBlocks_apply₂₂]
        exact hd2 j i
  have htri := Part8.block_lower_tri_same_diag_char2 hd₁ (Part10.companionMat F₁) (shiftBlock F₁.natDegree)
  have hchar : (mulMatX F₁).charpoly = F₁ ^ 2 := by
    rw [hblock, htri.2.1, Part10.companionMat_charpoly_eq hF₁]
  have he2 : (mulMatX F₁).charpoly.coeff (2 * F₁.natDegree - 2) =
      (Matrix.trace (Part10.companionMat F₁)) ^ 2 := by
    rw [hblock]
    exact htri.2.2
  have htr : Matrix.trace (mulMatX F₁) = 0 := by
    rw [hblock]
    exact htri.1
  refine ⟨hblock, htr, hchar, he2, ?_⟩
  intro N hN
  have htrN : ((Matrix.trace N : ℤ) : ZMod 2) = 0 := by
    have hc : Matrix.trace (N.map (Int.castRingHom (ZMod 2))) = Matrix.trace (mulMatX F₁) :=
      congrArg (fun M => Matrix.trace M) hN
    have hmap : Matrix.trace (N.map (Int.castRingHom (ZMod 2))) =
        ((Matrix.trace N : ℤ) : ZMod 2) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, Int.coe_castRingHom]
      exact (map_sum (Int.castRingHom (ZMod 2)) (fun i => N i i) Finset.univ).symm
    rw [← hmap, hc]
    exact htr
  have hdiv : (2 : ℤ) ∣ Matrix.trace N := by
    have : ((Matrix.trace N : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := by
      rw [htrN]
      simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (Matrix.trace N) 2).mp this
  have hk : ((Matrix.trace N : ℤ) : ZMod 8) =
      2 * (((Matrix.trace N / 2 : ℤ) : ZMod 8)) := by
    have hq : Matrix.trace N = 2 * (Matrix.trace N / 2) := by
      obtain ⟨k, hk⟩ := hdiv
      have : Matrix.trace N / 2 = k := by omega
      rw [this, hk]
    conv_lhs => rw [hq]
    push_cast
    ring
  have h4 : (4 : ZMod 8) * Int.cast (Matrix.trace N) = 0 := by
    rw [hk]
    have h8 : (8 : ZMod 8) = 0 := by decide
    calc (4 : ZMod 8) * (2 * ((Matrix.trace N / 2 : ℤ) : ZMod 8))
        = (8 : ZMod 8) * ((Matrix.trace N / 2 : ℤ) : ZMod 8) := by ring
      _ = 0 := by rw [h8, zero_mul]
  have he2N : ((∑ s ∈ (Finset.univ : Finset (Fin F₁.natDegree ⊕ Fin F₁.natDegree)).powersetCard 2,
        (N.submatrix (Subtype.val : s → Fin F₁.natDegree ⊕ Fin F₁.natDegree)
          (Subtype.val : s → Fin F₁.natDegree ⊕ Fin F₁.natDegree)).det : ℤ) : ZMod 2) =
      (Matrix.trace (Part10.companionMat F₁)) ^ 2 := by
    have hcard : 2 ≤ Fintype.card (Fin F₁.natDegree ⊕ Fin F₁.natDegree) := by
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
    have hmin := Matrix.charpoly_coeff_eq_sum_minors N 2 hcard
    rw [Fintype.card_sum, Fintype.card_fin] at hmin
    have hsum : (∑ s ∈ (Finset.univ : Finset (Fin F₁.natDegree ⊕ Fin F₁.natDegree)).powersetCard 2,
        (N.submatrix (Subtype.val : s → Fin F₁.natDegree ⊕ Fin F₁.natDegree)
          (Subtype.val : s → Fin F₁.natDegree ⊕ Fin F₁.natDegree)).det) = N.charpoly.coeff (F₁.natDegree + F₁.natDegree - 2) := by
      rw [hmin]
      ring
    rw [hsum]
    have hcast : ((N.charpoly.coeff (F₁.natDegree + F₁.natDegree - 2) : ℤ) : ZMod 2) =
        ((N.charpoly).map (Int.castRingHom (ZMod 2))).coeff (F₁.natDegree + F₁.natDegree - 2) := by
      rw [Polynomial.coeff_map]
      rfl
    rw [hcast, ← Matrix.charpoly_map, hN]
    have h2' : F₁.natDegree + F₁.natDegree - 2 = 2 * F₁.natDegree - 2 := by omega
    rw [h2']
    exact he2
  exact ⟨h4, ⟨((Matrix.trace N / 2 : ℤ) : ZMod 8), hk⟩, he2N⟩

/-! ## 5. The finite-place mod-8 product collapse -/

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

/-- **Theorem 3.1, Step 3 (finite-place collapse).**  For the Hensel factors attached to `F̃₀` and
to its shift `F̃₀ + h̃₀`, the product of the two mod-8 resultants is `1` or `5`, namely
`1 + 4 · q_fin` for the explicit finite-place quadratic invariant `q_fin`.  The identity is
unconditional: no hypothesis on the trace terms is assumed, the parity of `Tr_E(X)` is derived
from the fact that `A ≡ F₁² (mod 2)` has zero derivative. -/
theorem finite_place_polyRes_mod8_quadratic (F₀ F₁ h₀ : ℤ[X])
    (hF₀ : F₀.Monic) (hF₀h : (F₀ + h₀).Monic) (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hcop : IsCoprime (F₀.map (Int.castRingHom (ZMod 2))) (F₁.map (Int.castRingHom (ZMod 2))))
    (hcoph : IsCoprime ((F₀ + h₀).map (Int.castRingHom (ZMod 2)))
      (F₁.map (Int.castRingHom (ZMod 2)))) :
    ∃ (q_fin : ZMod 2)
      (X Y : Matrix (Fin (henselA F₀ F₁).natDegree) (Fin (henselA F₀ F₁).natDegree) ℤ)
      (Xh Yh : Matrix (Fin (henselA (F₀ + h₀) F₁).natDegree)
        (Fin (henselA (F₀ + h₀) F₁).natDegree) ℤ),
      ((Part10.polyRes (henselA F₀ F₁) (frobLift F₀ F₁) : ℤ) : ZMod 8) *
        ((Part10.polyRes (henselA (F₀ + h₀) F₁) (frobLift (F₀ + h₀) F₁) : ℤ) : ZMod 8) =
        (if q_fin = 0 then 1 else 5) ∧
      q_fin = (((Matrix.trace X + Matrix.trace Xh) / 2 + Matrix.trace Y + Part8.e2Mat X
        + Matrix.trace Yh + Part8.e2Mat Xh : ℤ) : ZMod 2) ∧
      ((Part10.polyRes (henselA F₀ F₁) (frobLift F₀ F₁) : ℤ) : ZMod 8) =
        1 + 2 * Int.cast (Matrix.trace X) +
          4 * (Int.cast (Matrix.trace Y) + Int.cast (Part8.e2Mat X)) ∧
      ((Part10.polyRes (henselA (F₀ + h₀) F₁) (frobLift (F₀ + h₀) F₁) : ℤ) : ZMod 8) =
        1 + 2 * Int.cast (Matrix.trace Xh) +
          4 * (Int.cast (Matrix.trace Yh) + Int.cast (Part8.e2Mat Xh)) := by
  obtain ⟨X, Y, hX, hXev, _⟩ := exists_norm_data F₀ F₁ hF₀ hF₁ hd₁ hcop
  obtain ⟨Xh, Yh, hXh, hXhev, _⟩ := exists_norm_data (F₀ + h₀) F₁ hF₀h hF₁ hd₁ hcoph
  set t := Matrix.trace X
  set th := Matrix.trace Xh
  set a := Matrix.trace Y + Part8.e2Mat X
  set ah := Matrix.trace Yh + Part8.e2Mat Xh
  set u := t / 2
  set uh := th / 2
  set n := u + uh + a + ah
  have hdiv : (2 : ℤ) ∣ t := by
    have : ((t : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := by rw [hXev]; simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd t 2).mp this
  have hdivh : (2 : ℤ) ∣ th := by
    have : ((th : ℤ) : ZMod 2) = ((0 : ℤ) : ZMod 2) := by rw [hXhev]; simp
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd th 2).mp this
  have ht : t = 2 * u := by
    obtain ⟨k, hk⟩ := hdiv
    have hk' : t / 2 = k := by omega
    change t = 2 * (t / 2)
    rw [hk', hk]
  have hth : th = 2 * uh := by
    obtain ⟨k, hk⟩ := hdivh
    have hk' : th / 2 = k := by omega
    change th = 2 * (th / 2)
    rw [hk', hk]
  have hsum : (Matrix.trace X + Matrix.trace Xh) / 2 = u + uh := by
    change (t + th) / 2 = u + uh
    rw [ht, hth]
    omega
  have hn_eq : n = (Matrix.trace X + Matrix.trace Xh) / 2 + Matrix.trace Y + Part8.e2Mat X
      + Matrix.trace Yh + Part8.e2Mat Xh := by
    dsimp only [n, a, ah]
    rw [hsum]
    ring
  refine ⟨((n : ℤ) : ZMod 2), X, Y, Xh, Yh, ?_, by rw [hn_eq], hX, hXh⟩
  have hz : (1 + 2 * t + 4 * a) * (1 + 2 * th + 4 * ah) =
      1 + 4 * n + 16 * (u * uh + u * ah + a * uh + a * ah) := by
    rw [ht, hth]
    dsimp only [n]
    ring
  calc ((Part10.polyRes (henselA F₀ F₁) (frobLift F₀ F₁) : ℤ) : ZMod 8) *
        ((Part10.polyRes (henselA (F₀ + h₀) F₁) (frobLift (F₀ + h₀) F₁) : ℤ) : ZMod 8)
      = ((1 + 2 * t + 4 * a : ℤ) : ZMod 8) * ((1 + 2 * th + 4 * ah : ℤ) : ZMod 8) := by
          rw [hX, hXh]
          dsimp only [a, ah]
          push_cast
          ring
    _ = (((1 + 2 * t + 4 * a) * (1 + 2 * th + 4 * ah) : ℤ) : ZMod 8) := by rw [Int.cast_mul]
    _ = ((1 + 4 * n + 16 * (u * uh + u * ah + a * uh + a * ah) : ℤ) : ZMod 8) := by rw [hz]
    _ = ((1 + 4 * n : ℤ) : ZMod 8) := by
          push_cast
          have h16 : (16 : ZMod 8) = 0 := by decide
          rw [h16, zero_mul, add_zero]
    _ = (if ((n : ℤ) : ZMod 2) = 0 then 1 else 5) := one_add_four_eq n

/-! ## 6. The polar alternating form and its symplectic rank -/

/-- The raw polar form of the finite-place cubic `Q ↦ resInf (W Q³) F₁` of eq. (3.4). -/
private noncomputable def polarRaw (F₁ W U V : (ZMod 2)[X]) : ZMod 2 :=
  Part11.resInf (W * (U * V ^ 2 + U ^ 2 * V)) F₁

private lemma polarRaw_comm (F₁ W U V : (ZMod 2)[X]) :
    polarRaw F₁ W U V = polarRaw F₁ W V U := by
  unfold polarRaw
  have : W * (U * V ^ 2 + U ^ 2 * V) = W * (V * U ^ 2 + V ^ 2 * U) := by ring
  rw [this]

private lemma polarRaw_add_left (F₁ W U₁ U₂ V : (ZMod 2)[X]) :
    polarRaw F₁ W (U₁ + U₂) V = polarRaw F₁ W U₁ V + polarRaw F₁ W U₂ V := by
  unfold polarRaw
  have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  have hsq : (U₁ + U₂) ^ 2 = U₁ ^ 2 + U₂ ^ 2 := by
    have : (U₁ + U₂) ^ 2 = U₁ ^ 2 + U₂ ^ 2 + 2 * (U₁ * U₂) := by ring
    rw [this]
    have : 2 * (U₁ * U₂) = 0 := by
      have : 2 * (U₁ * U₂) = (2 : (ZMod 2)[X]) * (U₁ * U₂) := by ring
      rw [this, h2, zero_mul]
    rw [this, add_zero]
  have hid : W * ((U₁ + U₂) * V ^ 2 + (U₁ + U₂) ^ 2 * V) =
      W * (U₁ * V ^ 2 + U₁ ^ 2 * V) + W * (U₂ * V ^ 2 + U₂ ^ 2 * V) := by
    rw [hsq]
    ring
  rw [hid, Part11.resInf_add]

private lemma polarRaw_smul_left (F₁ W : (ZMod 2)[X]) (c : ZMod 2) (U V : (ZMod 2)[X]) :
    polarRaw F₁ W (c • U) V = c * polarRaw F₁ W U V := by
  unfold polarRaw
  have hcsq : c ^ 2 = c := by fin_cases c <;> rfl
  have hsm : c • U = Polynomial.C c * U := (Polynomial.C_mul' c U).symm
  have hid : W * ((Polynomial.C c * U) * V ^ 2 + (Polynomial.C c * U) ^ 2 * V) =
      Polynomial.C c * (W * (U * V ^ 2 + U ^ 2 * V)) := by
    have hC2 : (Polynomial.C c) ^ 2 = Polynomial.C c := by rw [← map_pow, hcsq]
    calc W * ((Polynomial.C c * U) * V ^ 2 + (Polynomial.C c * U) ^ 2 * V)
        = W * (Polynomial.C c * U * V ^ 2 + (Polynomial.C c) ^ 2 * U ^ 2 * V) := by ring
      _ = W * (Polynomial.C c * U * V ^ 2 + Polynomial.C c * U ^ 2 * V) := by rw [hC2]
      _ = Polynomial.C c * (W * (U * V ^ 2 + U ^ 2 * V)) := by ring
  rw [hsm, hid, Polynomial.C_mul', Part11.resInf_smul]

private lemma polarRaw_add_right (F₁ W U V₁ V₂ : (ZMod 2)[X]) :
    polarRaw F₁ W U (V₁ + V₂) = polarRaw F₁ W U V₁ + polarRaw F₁ W U V₂ := by
  rw [polarRaw_comm, polarRaw_add_left, polarRaw_comm F₁ W V₁ U, polarRaw_comm F₁ W V₂ U]

private lemma polarRaw_smul_right (F₁ W : (ZMod 2)[X]) (c : ZMod 2) (U V : (ZMod 2)[X]) :
    polarRaw F₁ W U (c • V) = c * polarRaw F₁ W U V := by
  rw [polarRaw_comm, polarRaw_smul_left, polarRaw_comm]

/-- The polar form of eq. (3.4) as a `ZMod 2`-bilinear form on the box `degreeLT (ZMod 2) k`. -/
noncomputable def polarBilin (k : ℕ) (F₁ W : (ZMod 2)[X]) :
    LinearMap.BilinForm (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) :=
  LinearMap.mk₂ (ZMod 2)
    (fun U V => polarRaw F₁ W U.1 V.1)
    (fun U₁ U₂ V => by
      have h := polarRaw_add_left F₁ W U₁.1 U₂.1 V.1
      simp only [Submodule.coe_add] at h ⊢
      exact h)
    (fun c U V => by
      have h := polarRaw_smul_left F₁ W c U.1 V.1
      simp only [Submodule.coe_smul] at h ⊢
      rw [h, smul_eq_mul])
    (fun U V₁ V₂ => by
      have h := polarRaw_add_right F₁ W U.1 V₁.1 V₂.1
      simp only [Submodule.coe_add] at h ⊢
      exact h)
    (fun c U V => by
      have h := polarRaw_smul_right F₁ W c U.1 V.1
      simp only [Submodule.coe_smul] at h ⊢
      rw [h, smul_eq_mul])

/-- **Theorem 3.1, Step 4 (symplectic rank).**  The polar form `B_fin` of the finite-place cubic
is alternating, so its symplectic rank `k - finrank (ker B_fin)` is even, `= 2 ρ`.  If the form is
not identically zero -- which is the case, for instance, for `F₁ = X² + X + 1`, `W = X`,
`k = 2`, `U = 1`, `V = X` -- then `2 ≤ 2 ρ`, so the rank lower bound is nontrivial. -/
theorem finite_place_polar_rank_lower_bound (k : ℕ) (F₁ W : (ZMod 2)[X])
    (hnd : ∃ U V : Polynomial.degreeLT (ZMod 2) k, polarRaw F₁ W U.1 V.1 ≠ 0) :
    ∃ ρ : ℕ,
      k - Module.finrank (ZMod 2)
          (LinearMap.ker (Part7.radicalMap (polarBilin k F₁ W))) = 2 * ρ ∧
      2 ≤ 2 * ρ := by
  set B := polarBilin k F₁ W
  have halt : ∀ x, B x x = 0 := by
    intro x
    change polarRaw F₁ W x.1 x.1 = 0
    unfold polarRaw
    have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
    have hid : W * (x.1 * x.1 ^ 2 + x.1 ^ 2 * x.1) = 0 := by
      have : x.1 * x.1 ^ 2 + x.1 ^ 2 * x.1 = (2 : (ZMod 2)[X]) * x.1 ^ 3 := by ring
      rw [this, h2, zero_mul, mul_zero]
    rw [hid, Part11.resInf_zero]
  have hsymm : ∀ x y, B x y = B y x := fun x y => polarRaw_comm F₁ W x.1 y.1
  have hker : LinearMap.ker B = LinearMap.ker (Part7.radicalMap B) := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.ext_iff]
    constructor
    · intro h y
      change B y x = 0
      rw [← hsymm]
      exact h y
    · intro h y
      rw [hsymm]
      exact h y
  have hdim : Module.finrank (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) = k := by
    rw [(Polynomial.degreeLTEquiv (ZMod 2) k).finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_self]
  have hev : Even (k - Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B))) := by
    have h := Part1.alternating_rank_even_aux k (Polynomial.degreeLT (ZMod 2) k) hdim B halt
    rw [hdim, hker] at h
    exact h
  obtain ⟨ρ, hρ⟩ := hev
  refine ⟨ρ, by omega, ?_⟩
  obtain ⟨U, V, hUV⟩ := hnd
  have hU : U ∉ LinearMap.ker B := by
    intro h
    have h1 : B U V = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp h) V
    exact hUV h1
  have hne : LinearMap.ker B ≠ ⊤ := by
    intro htop
    rw [htop] at hU
    exact hU (Submodule.mem_top)
  have hlt : Module.finrank (ZMod 2) (LinearMap.ker B) < k := by
    have h := Submodule.finrank_lt hne
    rwa [hdim] at h
  have hlt' : Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B)) < k := by
    have h1 : Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B)) =
        Module.finrank (ZMod 2) (LinearMap.ker B) :=
      congrArg (fun S : Submodule (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) =>
        Module.finrank (ZMod 2) S) hker.symm
    rw [h1]
    exact hlt
  omega


/-- **The rank lower bound is nontrivial.**  The nondegeneracy hypothesis of
`finite_place_polar_rank_lower_bound` is satisfied for `F₁ = X² + X + 1`, `W = X`, `k = 2` and the
pair `U = 1`, `V = X`: there `B_fin U V = 1`, so the symplectic rank is at least `2`. -/
theorem polarBilin_nontrivial_example :
    ∃ ρ : ℕ,
      2 - Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap
          (polarBilin 2 (Polynomial.X ^ 2 + Polynomial.X + 1) Polynomial.X))) = 2 * ρ ∧
      2 ≤ 2 * ρ := by
  have h1mem : (1 : (ZMod 2)[X]) ∈ Polynomial.degreeLT (ZMod 2) 2 := by
    rw [Polynomial.mem_degreeLT]
    simp
  have hXmem : (Polynomial.X : (ZMod 2)[X]) ∈ Polynomial.degreeLT (ZMod 2) 2 := by
    rw [Polynomial.mem_degreeLT]
    simp
  set P : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
  have hdeg : P.natDegree = 2 := by
    apply le_antisymm
    · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
      intro m hm
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one]
      simp [show m ≠ 2 by omega, show 1 ≠ m by omega, show m ≠ 0 by omega]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_one]
      simp
  have hmonic : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]
    simp
  have hP0 : P ≠ 0 := by
    intro h
    have hc := congrArg (fun q : (ZMod 2)[X] => q.coeff 2) h
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one, Polynomial.coeff_zero] at hc
    simp at hc
  have hPdeg : P.degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hP0, hdeg]
    rfl
  have hmod : (Polynomial.X ^ 3 + Polynomial.X ^ 2 : (ZMod 2)[X]) %ₘ P = Polynomial.X := by
    obtain ⟨_, hr⟩ := Polynomial.div_modByMonic_unique Polynomial.X Polynomial.X hmonic
      ⟨by
        have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
        have hexp : (Polynomial.X : (ZMod 2)[X]) + P * Polynomial.X =
            Polynomial.X ^ 3 + Polynomial.X ^ 2 + 2 * Polynomial.X := by
          dsimp only [P]
          ring
        rw [hexp, h2, zero_mul, add_zero],
       by
        rw [Polynomial.degree_X, hPdeg]
        exact WithBot.coe_lt_coe.mpr (by norm_num)⟩
    exact hr
  apply finite_place_polar_rank_lower_bound 2 P Polynomial.X
  refine ⟨⟨1, h1mem⟩, ⟨Polynomial.X, hXmem⟩, ?_⟩
  unfold polarRaw
  rw [Part11.resInf_eq_coeff (by rw [hdeg]; omega)]
  have hN : (Polynomial.X * ((1 : (ZMod 2)[X]) * Polynomial.X ^ 2 +
      (1 : (ZMod 2)[X]) ^ 2 * Polynomial.X) : (ZMod 2)[X]) =
      Polynomial.X ^ 3 + Polynomial.X ^ 2 := by ring
  rw [hN, hmod, hdeg, Polynomial.coeff_X]
  simp


/-! ## 7. The pure `(ZMod 2)[X]` derivative core

This section formalizes the **pure `(ZMod 2)[X]` polynomial-derivative proof** of the
finite-place cubic collapse: no `FractionRing`, no local residues, no partial fractions, and
**no separability hypothesis on `F₁`** (so it applies to squarefull `F₁` as well).

The two key one-line facts are

* `resInf_derivative_sq_zmod2` : `(F₁²)' = 0` in characteristic 2, so `resInf (H') (F₁²) = 0`;
* `resInf_mul_self_sq` : `resInf (P · F₁) (F₁²) = resInf P F₁` for monic `F₁`.

Together with the exact derivative `V' ≡ R' V² (mod F₁²)` of the Bézout inverse `R V ≡ 1`, they
turn the degree-3 part of the Euler trace into the pure cubic `resInf ((F₁')² V Q_m³) F₁`.
-/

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

/-- **`resInf (H') (F₁²) = 0`**: an exact derivative has zero residue at a square modulus,
because `(F₁²)' = 0` in characteristic 2.  No separability hypothesis is needed. -/
private lemma resInf_derivative_sq_zmod2 {F₁ H : (ZMod 2)[X]} (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) :
    Part11.resInf (derivative H) (F₁ ^ 2) = 0 := by
  have hsq : (F₁ ^ 2).Monic := hF₁.pow 2
  have hdeg : (F₁ ^ 2).natDegree = 2 * F₁.natDegree := by rw [Polynomial.natDegree_pow]
  have h1 : 1 ≤ (F₁ ^ 2).natDegree := by omega
  have hdA : derivative (F₁ ^ 2) = 0 := by
    rw [sq, Polynomial.derivative_mul]
    have e : derivative F₁ * F₁ + F₁ * derivative F₁ =
        derivative F₁ * F₁ + derivative F₁ * F₁ := by ring
    rw [e, CharTwo.add_self_eq_zero]
  have hH : H = H %ₘ F₁ ^ 2 + F₁ ^ 2 * (H /ₘ F₁ ^ 2) :=
    (Polynomial.modByMonic_add_div H (F₁ ^ 2)).symm
  have hdH : derivative H =
      derivative (H %ₘ F₁ ^ 2) + F₁ ^ 2 * derivative (H /ₘ F₁ ^ 2) := by
    conv_lhs => rw [hH]
    rw [Polynomial.derivative_add, Polynomial.derivative_mul, hdA, zero_mul, zero_add]
  rw [hdH, Part11.resInf_add]
  have hz : Part11.resInf (F₁ ^ 2 * derivative (H /ₘ F₁ ^ 2)) (F₁ ^ 2) = 0 := by
    rw [Part11.resInf_eq_coeff h1, (Polynomial.modByMonic_eq_zero_iff_dvd hsq).mpr ⟨_, rfl⟩,
      Polynomial.coeff_zero]
  have hz2 : Part11.resInf (derivative (H %ₘ F₁ ^ 2)) (F₁ ^ 2) = 0 := by
    refine Part11.resInf_eq_zero_of_natDegree_add_two_le hsq ?_
    have hlt : (H %ₘ F₁ ^ 2).natDegree < (F₁ ^ 2).natDegree := by
      refine Polynomial.natDegree_modByMonic_lt H hsq ?_
      intro h
      have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_one] at this
      omega
    have hdl : (derivative (H %ₘ F₁ ^ 2)).natDegree ≤ (H %ₘ F₁ ^ 2).natDegree - 1 :=
      Polynomial.natDegree_derivative_le _
    omega
  rw [hz, hz2, add_zero]

/-- **`resInf (P · F₁) (F₁²) = resInf P F₁`** for monic `F₁` of positive degree. -/
private lemma resInf_mul_self_sq {F₁ P : (ZMod 2)[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    Part11.resInf (P * F₁) (F₁ ^ 2) = Part11.resInf P F₁ := by
  have hsq : (F₁ ^ 2).Monic := hF₁.pow 2
  have hdeg : (F₁ ^ 2).natDegree = 2 * F₁.natDegree := by rw [Polynomial.natDegree_pow]
  have h1 : 1 ≤ (F₁ ^ 2).natDegree := by omega
  rw [Part11.resInf_eq_coeff h1, Part11.resInf_eq_coeff hd₁]
  have hP : P * F₁ = (P %ₘ F₁) * F₁ + F₁ ^ 2 * (P /ₘ F₁) := by
    conv_lhs => rw [(Polynomial.modByMonic_add_div P F₁).symm]
    ring
  rw [hP, Polynomial.add_modByMonic]
  have hz : (F₁ ^ 2 * (P /ₘ F₁)) %ₘ F₁ ^ 2 = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hsq).mpr ⟨P /ₘ F₁, rfl⟩
  rw [hz, add_zero]
  have hlt : (P %ₘ F₁).natDegree ≤ F₁.natDegree - 1 := by
    have : (P %ₘ F₁).natDegree < F₁.natDegree := by
      refine Polynomial.natDegree_modByMonic_lt P hF₁ ?_
      intro h
      have := congrArg Polynomial.natDegree h
      rw [Polynomial.natDegree_one] at this
      omega
    omega
  have hself : ((P %ₘ F₁) * F₁) %ₘ F₁ ^ 2 = (P %ₘ F₁) * F₁ := by
    refine Part11.modByMonic_eq_self_of_natDegree_lt hsq ?_
    have : ((P %ₘ F₁) * F₁).natDegree ≤ (P %ₘ F₁).natDegree + F₁.natDegree :=
      Polynomial.natDegree_mul_le
    omega
  rw [hself, hdeg]
  have hidx : 2 * F₁.natDegree - 1 = (F₁.natDegree - 1) + F₁.natDegree := by omega
  rw [hidx, Part11.coeff_mul_of_le (P %ₘ F₁) F₁ hlt (le_refl _),
    Polynomial.coeff_natDegree, hF₁.leadingCoeff, mul_one]

/-! ### The degree-3 numerator and the derivative identity -/

/-- The degree-3 numerator `N_deg3(q)` of the Euler trace expansion. -/
noncomputable def Ndeg3 (F₁ R V q : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.X * (derivative F₁) ^ 3 * R * q ^ 3 * V ^ 2 +
    Polynomial.X * (derivative F₁) ^ 2 * F₁ * (R * derivative q + derivative R * q) * q ^ 2 * V ^ 2

/-- **The 1-line derivative collapse.**  For any Bézout inverse `V` of `R` modulo `F₁²`,
`resInf (Ndeg3 F₁ R V q) (F₁²) = resInf ((F₁')² · V · q³) F₁`. -/
private lemma resInf_Ndeg3 {F₁ R V q : (ZMod 2)[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hV : F₁ ^ 2 ∣ R * V - 1) :
    Part11.resInf (Ndeg3 F₁ R V q) (F₁ ^ 2) =
      Part11.resInf ((derivative F₁) ^ 2 * V * q ^ 3) F₁ := by
  have hsq : (F₁ ^ 2).Monic := hF₁.pow 2
  have hdeg : (F₁ ^ 2).natDegree = 2 * F₁.natDegree := by rw [Polynomial.natDegree_pow]
  have h1 : 1 ≤ (F₁ ^ 2).natDegree := by omega
  have hdF1sq : derivative ((derivative F₁) ^ 2) = 0 := by
    rw [sq, Polynomial.derivative_mul]
    have e : derivative (derivative F₁) * derivative F₁ +
        derivative F₁ * derivative (derivative F₁) =
        derivative F₁ * derivative (derivative F₁) +
        derivative F₁ * derivative (derivative F₁) := by ring
    rw [e, CharTwo.add_self_eq_zero]
  have hdq2 : derivative (q ^ 2) = 0 := by
    rw [sq, Polynomial.derivative_mul]
    have e : derivative q * q + q * derivative q = derivative q * q + derivative q * q := by ring
    rw [e, CharTwo.add_self_eq_zero]
  have hdq3 : derivative (q ^ 3) = q ^ 2 * derivative q := by
    have e : q ^ 3 = q ^ 2 * q := by ring
    rw [e, Polynomial.derivative_mul, hdq2, zero_mul, zero_add]
  set H : (ZMod 2)[X] := Polynomial.X * (derivative F₁) ^ 2 * V * q ^ 3 * F₁
  have hdH : derivative H =
      (derivative F₁) ^ 2 * V * q ^ 3 * F₁ +
      Polynomial.X * (derivative F₁) ^ 2 * derivative V * q ^ 3 * F₁ +
      Polynomial.X * (derivative F₁) ^ 2 * V * q ^ 2 * derivative q * F₁ +
      Polynomial.X * (derivative F₁) ^ 2 * V * q ^ 3 * derivative F₁ := by
    have e1 : derivative (Polynomial.X * (derivative F₁) ^ 2) = (derivative F₁) ^ 2 := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, hdF1sq, mul_zero, add_zero]
    have e2 : derivative (Polynomial.X * (derivative F₁) ^ 2 * V) =
        (derivative F₁) ^ 2 * V + Polynomial.X * (derivative F₁) ^ 2 * derivative V := by
      rw [Polynomial.derivative_mul, e1]
    have e3 : derivative (Polynomial.X * (derivative F₁) ^ 2 * V * q ^ 3) =
        (derivative F₁) ^ 2 * V * q ^ 3 +
        Polynomial.X * (derivative F₁) ^ 2 * derivative V * q ^ 3 +
        Polynomial.X * (derivative F₁) ^ 2 * V * q ^ 2 * derivative q := by
      rw [Polynomial.derivative_mul, e2, hdq3]
      ring
    dsimp only [H]
    rw [Polynomial.derivative_mul, e3]
    ring
  -- the derivative of the Bézout relation
  have hRV2 : F₁ ^ 2 ∣ R * V ^ 2 + V := by
    obtain ⟨W, hW⟩ := hV
    refine ⟨W * V, ?_⟩
    have h1 : -((1 : (ZMod 2)[X])) = 1 :=
      neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero 1)
    have hW' : R * V + 1 = F₁ ^ 2 * W := by
      have : R * V - 1 = R * V + 1 := by rw [sub_eq_add_neg, h1]
      rw [← this, hW]
    have e : R * V ^ 2 + V = (R * V + 1) * V := by ring
    rw [e, hW']
    ring
  have hdV : F₁ ^ 2 ∣ derivative V + derivative R * V ^ 2 := by
    obtain ⟨W, hW⟩ := hV
    have hdsq : derivative (F₁ ^ 2) = 0 := by
      rw [sq, Polynomial.derivative_mul]
      have e : derivative F₁ * F₁ + F₁ * derivative F₁ =
          derivative F₁ * F₁ + derivative F₁ * F₁ := by ring
      rw [e, CharTwo.add_self_eq_zero]
    have hder : derivative R * V + R * derivative V = F₁ ^ 2 * derivative W := by
      have hd := congrArg derivative hW
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_one,
        sub_zero, Polynomial.derivative_mul, hdsq, zero_mul, zero_add] at hd
      exact hd
    refine ⟨derivative W * V + W * derivative V, ?_⟩
    calc derivative V + derivative R * V ^ 2
        = (R * V) * derivative V + derivative R * V ^ 2 - (R * V - 1) * derivative V := by ring
      _ = (derivative R * V + R * derivative V) * V - (R * V - 1) * derivative V := by ring
      _ = F₁ ^ 2 * derivative W * V - F₁ ^ 2 * W * derivative V := by rw [hder, hW]
      _ = F₁ ^ 2 * (derivative W * V + W * derivative V) := by
            have hneg : -(F₁ ^ 2 * W * derivative V) = F₁ ^ 2 * W * derivative V :=
              neg_eq_of_add_eq_zero_left (CharTwo.add_self_eq_zero _)
            rw [sub_eq_add_neg, hneg]
            ring
  -- replace `derivative V` by `derivative R * V ^ 2` inside `resInf (derivative H)`
  obtain ⟨cV, hcV⟩ := hdV
  obtain ⟨cR, hcR⟩ := hRV2
  set T1 : (ZMod 2)[X] := (derivative F₁) ^ 2 * V * q ^ 3 * F₁
  set T2' : (ZMod 2)[X] := Polynomial.X * (derivative F₁) ^ 2 * derivative V * q ^ 3 * F₁
  set T2 : (ZMod 2)[X] := Polynomial.X * (derivative F₁) ^ 2 * (derivative R * V ^ 2) * q ^ 3 * F₁
  set T3 : (ZMod 2)[X] := Polynomial.X * (derivative F₁) ^ 2 * V * q ^ 2 * derivative q * F₁
  set T4 : (ZMod 2)[X] := Polynomial.X * (derivative F₁) ^ 2 * V * q ^ 3 * derivative F₁
  have hT2 : Part11.resInf T2' (F₁ ^ 2) = Part11.resInf T2 (F₁ ^ 2) := by
    refine resInf_eq_of_dvd_add hsq h1 ⟨Polynomial.X * (derivative F₁) ^ 2 * q ^ 3 * F₁ * cV, ?_⟩
    calc T2' + T2
        = Polynomial.X * (derivative F₁) ^ 2 * q ^ 3 * F₁ *
            (derivative V + derivative R * V ^ 2) := by dsimp only [T2', T2]; ring
      _ = Polynomial.X * (derivative F₁) ^ 2 * q ^ 3 * F₁ * (F₁ ^ 2 * cV) := by rw [hcV]
      _ = F₁ ^ 2 * (Polynomial.X * (derivative F₁) ^ 2 * q ^ 3 * F₁ * cV) := by ring
  have hdHsplit : Part11.resInf (derivative H) (F₁ ^ 2) =
      Part11.resInf T1 (F₁ ^ 2) + Part11.resInf T2' (F₁ ^ 2) +
        Part11.resInf T3 (F₁ ^ 2) + Part11.resInf T4 (F₁ ^ 2) := by
    have e : derivative H = T1 + T2' + T3 + T4 := by rw [hdH]
    rw [e, Part11.resInf_add, Part11.resInf_add, Part11.resInf_add]
  -- `Ndeg3` agrees with `T2 + T3 + T4` modulo `F₁²`
  set U1 : (ZMod 2)[X] := Polynomial.X * (derivative F₁) ^ 3 * R * q ^ 3 * V ^ 2
  set U2 : (ZMod 2)[X] := Polynomial.X * (derivative F₁) ^ 2 * F₁ * R * derivative q * q ^ 2 * V ^ 2
  set U3 : (ZMod 2)[X] := Polynomial.X * (derivative F₁) ^ 2 * F₁ * derivative R * q * q ^ 2 * V ^ 2
  have hU1 : Part11.resInf U1 (F₁ ^ 2) = Part11.resInf T4 (F₁ ^ 2) := by
    refine resInf_eq_of_dvd_add hsq h1 ⟨Polynomial.X * (derivative F₁) ^ 3 * q ^ 3 * cR, ?_⟩
    calc U1 + T4
        = Polynomial.X * (derivative F₁) ^ 3 * q ^ 3 * (R * V ^ 2 + V) := by
            dsimp only [U1, T4]; ring
      _ = Polynomial.X * (derivative F₁) ^ 3 * q ^ 3 * (F₁ ^ 2 * cR) := by rw [hcR]
      _ = F₁ ^ 2 * (Polynomial.X * (derivative F₁) ^ 3 * q ^ 3 * cR) := by ring
  have hU2 : Part11.resInf U2 (F₁ ^ 2) = Part11.resInf T3 (F₁ ^ 2) := by
    refine resInf_eq_of_dvd_add hsq h1
      ⟨Polynomial.X * (derivative F₁) ^ 2 * F₁ * derivative q * q ^ 2 * cR, ?_⟩
    calc U2 + T3
        = Polynomial.X * (derivative F₁) ^ 2 * F₁ * derivative q * q ^ 2 * (R * V ^ 2 + V) := by
            dsimp only [U2, T3]; ring
      _ = Polynomial.X * (derivative F₁) ^ 2 * F₁ * derivative q * q ^ 2 * (F₁ ^ 2 * cR) := by
            rw [hcR]
      _ = F₁ ^ 2 * (Polynomial.X * (derivative F₁) ^ 2 * F₁ * derivative q * q ^ 2 * cR) := by ring
  have hU3 : U3 = T2 := by dsimp only [U3, T2]; ring
  have hNsplit : Part11.resInf (Ndeg3 F₁ R V q) (F₁ ^ 2) =
      Part11.resInf U1 (F₁ ^ 2) + Part11.resInf U2 (F₁ ^ 2) + Part11.resInf U3 (F₁ ^ 2) := by
    have e : Ndeg3 F₁ R V q = U1 + U2 + U3 := by
      unfold Ndeg3; dsimp only [U1, U2, U3]; ring
    rw [e, Part11.resInf_add, Part11.resInf_add]
  -- `resInf (derivative H) (F₁²) = 0`
  have hzero : Part11.resInf (derivative H) (F₁ ^ 2) = 0 := resInf_derivative_sq_zmod2 hF₁ hd₁
  have hT1 : Part11.resInf T1 (F₁ ^ 2) =
      Part11.resInf ((derivative F₁) ^ 2 * V * q ^ 3) F₁ := resInf_mul_self_sq hF₁ hd₁
  have hsum : Part11.resInf T1 (F₁ ^ 2) + Part11.resInf T2 (F₁ ^ 2) +
      Part11.resInf T3 (F₁ ^ 2) + Part11.resInf T4 (F₁ ^ 2) = 0 := by
    rw [← hT2, ← hdHsplit, hzero]
  have hN : Part11.resInf (Ndeg3 F₁ R V q) (F₁ ^ 2) =
      Part11.resInf T2 (F₁ ^ 2) + Part11.resInf T3 (F₁ ^ 2) + Part11.resInf T4 (F₁ ^ 2) := by
    rw [hNsplit, hU1, hU2, hU3]
    ring
  rw [hN]
  calc Part11.resInf T2 (F₁ ^ 2) + Part11.resInf T3 (F₁ ^ 2) + Part11.resInf T4 (F₁ ^ 2)
      = 0 + (Part11.resInf T2 (F₁ ^ 2) + Part11.resInf T3 (F₁ ^ 2) +
          Part11.resInf T4 (F₁ ^ 2)) := (zero_add _).symm
    _ = (Part11.resInf T1 (F₁ ^ 2) + Part11.resInf T2 (F₁ ^ 2) +
          Part11.resInf T3 (F₁ ^ 2) + Part11.resInf T4 (F₁ ^ 2)) +
        (Part11.resInf T2 (F₁ ^ 2) + Part11.resInf T3 (F₁ ^ 2) +
          Part11.resInf T4 (F₁ ^ 2)) := by rw [hsum]
    _ = Part11.resInf T1 (F₁ ^ 2) +
        ((Part11.resInf T2 (F₁ ^ 2) + Part11.resInf T2 (F₁ ^ 2)) +
          (Part11.resInf T3 (F₁ ^ 2) + Part11.resInf T3 (F₁ ^ 2)) +
          (Part11.resInf T4 (F₁ ^ 2) + Part11.resInf T4 (F₁ ^ 2))) := by ring
    _ = Part11.resInf T1 (F₁ ^ 2) := by
        have ha := CharTwo.add_self_eq_zero (Part11.resInf T2 (F₁ ^ 2))
        have hb := CharTwo.add_self_eq_zero (Part11.resInf T3 (F₁ ^ 2))
        have hc := CharTwo.add_self_eq_zero (Part11.resInf T4 (F₁ ^ 2))
        rw [ha, hb, hc]
        ring
    _ = Part11.resInf ((derivative F₁) ^ 2 * V * q ^ 3) F₁ := hT1

/-! ## 8. The affine/cubic decomposition and the polar form

We now expand the finite-place Euler trace form
`finTrace F₁ R V q = resInf (X V² (S + (F₁')² q²) G_q) (F₁²) + resInf (F₁' X (R' + F₁' q) V) F₁`
with `F₀ = R + F₁ q`, `S = (R')² + X (F₁')²` and
`G_q = R R' + R F₁' q + F₁ (R q' + R' q + F₁' q² + X F₁')`.

The pure ring identity `theta_ring` shows that this is
`c₀ + c₁ q + c₂ q' + c₃ q² + c₄ q⁴ + Ndeg3 F₁ R V q`, and `resInf_Ndeg3` turns the last term into
the pure cubic `resInf ((F₁')² V q³) F₁`.  Since `q = X^k + Q` and `q ↦ q`, `q ↦ q'`,
`q ↦ q²`, `q ↦ q⁴` are all `𝔽₂`-additive in `Q`, the second discrete difference of `finTrace`
in `Q` is exactly the polar form `resInf ((F₁')² V (U V² + U² V)) F₁`.
-/

/-- The pure ring identity behind the Euler-trace expansion.  Valid over any commutative ring
(treating `q` and `dq` as independent atoms). -/
private lemma theta_ring {S : Type*} [CommRing S] (X_ Rr F₁ q dq V : S[X]) :
    X_ * V ^ 2 *
        (((derivative Rr) ^ 2 + X_ * (derivative F₁) ^ 2) + (derivative F₁) ^ 2 * q ^ 2) *
        (Rr * derivative Rr + Rr * derivative F₁ * q +
          F₁ * (Rr * dq + derivative Rr * q + derivative F₁ * q ^ 2 + X_ * derivative F₁)) =
      X_ * V ^ 2 * (((derivative Rr) ^ 2 + X_ * (derivative F₁) ^ 2) * (Rr * derivative Rr) +
          ((derivative Rr) ^ 2 + X_ * (derivative F₁) ^ 2) * F₁ * (X_ * derivative F₁)) +
      X_ * V ^ 2 * (((derivative Rr) ^ 2 + X_ * (derivative F₁) ^ 2) * Rr * derivative F₁ +
          ((derivative Rr) ^ 2 + X_ * (derivative F₁) ^ 2) * F₁ * derivative Rr) * q +
      X_ * V ^ 2 * (((derivative Rr) ^ 2 + X_ * (derivative F₁) ^ 2) * F₁ * Rr) * dq +
      X_ * V ^ 2 * (((derivative Rr) ^ 2 + X_ * (derivative F₁) ^ 2) * F₁ * derivative F₁ +
          (derivative F₁) ^ 2 * (Rr * derivative Rr) +
          (derivative F₁) ^ 2 * F₁ * (X_ * derivative F₁)) * q ^ 2 +
      X_ * V ^ 2 * ((derivative F₁) ^ 2 * F₁ * derivative F₁) * q ^ 4 +
      (X_ * (derivative F₁) ^ 3 * Rr * q ^ 3 * V ^ 2 +
        X_ * (derivative F₁) ^ 2 * F₁ * (Rr * dq + derivative Rr * q) * q ^ 2 * V ^ 2) := by
  ring

/-- The constant coefficient `c₀` of the Euler-trace expansion. -/
private noncomputable def thetaC0 (F₁ R V : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.X * V ^ 2 * (((derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2) *
      (R * derivative R) +
    ((derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2) * F₁ *
      (Polynomial.X * derivative F₁))

/-- The linear coefficient `c₁`. -/
private noncomputable def thetaC1 (F₁ R V : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.X * V ^ 2 * (((derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2) * R *
      derivative F₁ +
    ((derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2) * F₁ * derivative R)

/-- The coefficient `c₂` of the derivative of `q`. -/
private noncomputable def thetaC2 (F₁ R V : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.X * V ^ 2 * (((derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2) * F₁ * R)

/-- The coefficient `c₃` of `q²`. -/
private noncomputable def thetaC3 (F₁ R V : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.X * V ^ 2 * (((derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2) * F₁ *
      derivative F₁ +
    (derivative F₁) ^ 2 * (R * derivative R) +
    (derivative F₁) ^ 2 * F₁ * (Polynomial.X * derivative F₁))

/-- The coefficient `c₄` of `q⁴`. -/
private noncomputable def thetaC4 (F₁ _R V : (ZMod 2)[X]) : (ZMod 2)[X] :=
  Polynomial.X * V ^ 2 * ((derivative F₁) ^ 2 * F₁ * derivative F₁)

/-- **The finite-place Euler trace form.**  For `F₀ = R + F₁ q` with `R` of degree `< deg F₁`
and `V` the inverse of `R` modulo `F₁²`, this is the mod-2 invariant
`φ(R, q) = Tr_E(X)/2 + e₂(M_X)` of the Hensel factor `A = F̃₁² + 2 A₁ + 4 A₂`. -/
noncomputable def finTrace (F₁ R V q : (ZMod 2)[X]) : ZMod 2 :=
  Part11.resInf (Polynomial.X * V ^ 2 *
      (((derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2) +
        (derivative F₁) ^ 2 * q ^ 2) *
      (R * derivative R + R * derivative F₁ * q +
        F₁ * (R * derivative q + derivative R * q + derivative F₁ * q ^ 2 +
          Polynomial.X * derivative F₁))) (F₁ ^ 2) +
  Part11.resInf (derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * q) * V) F₁

/-- The decomposition of `finTrace` into its `𝔽₂`-affine part and the pure cubic. -/
private lemma finTrace_eq {F₁ R V q : (ZMod 2)[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hV : F₁ ^ 2 ∣ R * V - 1) :
    finTrace F₁ R V q =
      Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
      Part11.resInf (thetaC1 F₁ R V * q) (F₁ ^ 2) +
      Part11.resInf (thetaC2 F₁ R V * derivative q) (F₁ ^ 2) +
      Part11.resInf (thetaC3 F₁ R V * q ^ 2) (F₁ ^ 2) +
      Part11.resInf (thetaC4 F₁ R V * q ^ 4) (F₁ ^ 2) +
      Part11.resInf ((derivative F₁) ^ 2 * V * q ^ 3) F₁ +
      Part11.resInf (derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * q) * V) F₁ := by
  have e : Polynomial.X * V ^ 2 *
      (((derivative R) ^ 2 + Polynomial.X * (derivative F₁) ^ 2) +
        (derivative F₁) ^ 2 * q ^ 2) *
      (R * derivative R + R * derivative F₁ * q +
        F₁ * (R * derivative q + derivative R * q + derivative F₁ * q ^ 2 +
          Polynomial.X * derivative F₁)) =
      thetaC0 F₁ R V + thetaC1 F₁ R V * q + thetaC2 F₁ R V * derivative q +
      thetaC3 F₁ R V * q ^ 2 + thetaC4 F₁ R V * q ^ 4 + Ndeg3 F₁ R V q := by
    unfold thetaC0 thetaC1 thetaC2 thetaC3 thetaC4 Ndeg3
    exact theta_ring Polynomial.X R F₁ q (derivative q) V
  unfold finTrace
  rw [e]
  simp only [Part11.resInf_add]
  rw [resInf_Ndeg3 hF₁ hd₁ hV]

/-! ### Additivity in characteristic 2 -/

private lemma char2_pow4_add (a b : (ZMod 2)[X]) : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
    _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [Part11.sq_add_char2 a b]
    _ = (a ^ 2) ^ 2 + (b ^ 2) ^ 2 := Part11.sq_add_char2 (a ^ 2) (b ^ 2)
    _ = a ^ 4 + b ^ 4 := by ring

/-- The second discrete difference of `Q ↦ c · f (X^k + Q)` vanishes for `𝔽₂`-additive `f`. -/
private lemma second_diff_add (k : ℕ) (c : (ZMod 2)[X])
    (f : (ZMod 2)[X] → (ZMod 2)[X]) (hf : ∀ a b, f (a + b) = f a + f b)
    (U W : (ZMod 2)[X]) :
    c * f (Polynomial.X ^ k + U + W) + c * f (Polynomial.X ^ k + U) +
      c * f (Polynomial.X ^ k + W) + c * f (Polynomial.X ^ k) = 0 := by
  have h1 : f (Polynomial.X ^ k + U + W) = f (Polynomial.X ^ k + U) + f W := by
    have e : Polynomial.X ^ k + U + W = (Polynomial.X ^ k + U) + W := by ring
    rw [e, hf]
  have h2 : f (Polynomial.X ^ k + U) = f (Polynomial.X ^ k) + f U := hf _ _
  have h3 : f (Polynomial.X ^ k + W) = f (Polynomial.X ^ k) + f W := hf _ _
  rw [h1, h2, h3]
  set a := f (Polynomial.X ^ k)
  set b := f U
  set d := f W
  have e : c * (a + b + d) + c * (a + b) + c * (a + d) + c * a =
      c * ((a + a) + (a + a) + (b + b) + (d + d)) := by ring
  rw [e]
  have ha := CharTwo.add_self_eq_zero a
  have hb := CharTwo.add_self_eq_zero b
  have hd := CharTwo.add_self_eq_zero d
  rw [ha, hb, hd]
  ring

/-- Four copies of a constant `resInf` cancel. -/
private lemma resInf_const_zero {c A : (ZMod 2)[X]} :
    Part11.resInf c A + Part11.resInf c A + Part11.resInf c A + Part11.resInf c A = 0 := by
  rw [← Part11.resInf_add, ← Part11.resInf_add, ← Part11.resInf_add]
  have h : c + c + c + c = 0 := by
    have e : c + c + c + c = (c + c) + (c + c) := by ring
    rw [e, CharTwo.add_self_eq_zero]
  rw [h, Part11.resInf_zero]

/-- A four-term `resInf` family whose numerators sum to zero. -/
private lemma resInf_quad_zero {c A : (ZMod 2)[X]} (N₀ N₁ N₂ N₃ : (ZMod 2)[X])
    (h : c * N₃ + c * N₂ + c * N₁ + c * N₀ = 0) :
    Part11.resInf (c * N₃) A + Part11.resInf (c * N₂) A +
      Part11.resInf (c * N₁) A + Part11.resInf (c * N₀) A = 0 := by
  rw [← Part11.resInf_add, ← Part11.resInf_add, ← Part11.resInf_add, h, Part11.resInf_zero]

/-- The characteristic-2 cancellation `a + b + d + (a + b) + (a + d) + a = 0`. -/
private lemma char2_six_cancel {a b d : (ZMod 2)[X]} :
    a + b + d + (a + b) + (a + d) + a = 0 := by
  have e : a + b + d + (a + b) + (a + d) + a = (a + a) + (a + a) + (b + b) + (d + d) := by ring
  rw [e]
  have ha := CharTwo.add_self_eq_zero a
  have hb := CharTwo.add_self_eq_zero b
  have hd := CharTwo.add_self_eq_zero d
  rw [ha, hb, hd]
  ring

/-- **The finite-place cubic collapse.**  With `F₀(Q) = R + F₁ (X^k + Q)`, the second discrete
difference of the mod-2 Euler invariant `finTrace` is the explicit polar form
`resInf ((F₁')² V (U V² + U² V)) F₁`.  This is Theorem 3.1, Step 3, in its pure `(ZMod 2)[X]`
form; it holds for **every** monic `F₁` of positive degree, including squarefull `F₁`. -/
theorem finite_place_trace_cubic_polar {F₁ R V : (ZMod 2)[X]} (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hV : F₁ ^ 2 ∣ R * V - 1) (k : ℕ) (U W : (ZMod 2)[X]) :
    finTrace F₁ R V (Polynomial.X ^ k + U + W) + finTrace F₁ R V (Polynomial.X ^ k + U) +
      finTrace F₁ R V (Polynomial.X ^ k + W) + finTrace F₁ R V (Polynomial.X ^ k) =
      Part11.resInf ((derivative F₁) ^ 2 * V * (U * W ^ 2 + U ^ 2 * W)) F₁ := by
  set q0 : (ZMod 2)[X] := Polynomial.X ^ k
  set qU : (ZMod 2)[X] := q0 + U
  set qW : (ZMod 2)[X] := q0 + W
  set qUW : (ZMod 2)[X] := q0 + U + W
  have hqUW : qUW = qU + W := by dsimp only [qUW, qU]
  have hqU : qU = q0 + U := rfl
  have hqW : qW = q0 + W := rfl
  have hq0 : qUW + qU + qW + q0 = 0 := by
    rw [hqUW, hqU, hqW]
    exact char2_six_cancel
  have hA : Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
      Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
      Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
      Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) = 0 := resInf_const_zero
  have hB : Part11.resInf (thetaC1 F₁ R V * qUW) (F₁ ^ 2) +
      Part11.resInf (thetaC1 F₁ R V * qU) (F₁ ^ 2) +
      Part11.resInf (thetaC1 F₁ R V * qW) (F₁ ^ 2) +
      Part11.resInf (thetaC1 F₁ R V * q0) (F₁ ^ 2) = 0 := by
    refine resInf_quad_zero q0 qW qU qUW ?_
    have e : thetaC1 F₁ R V * qUW + thetaC1 F₁ R V * qU + thetaC1 F₁ R V * qW +
        thetaC1 F₁ R V * q0 = thetaC1 F₁ R V * (qUW + qU + qW + q0) := by ring
    rw [e, hq0, mul_zero]
  have hC : Part11.resInf (thetaC2 F₁ R V * derivative qUW) (F₁ ^ 2) +
      Part11.resInf (thetaC2 F₁ R V * derivative qU) (F₁ ^ 2) +
      Part11.resInf (thetaC2 F₁ R V * derivative qW) (F₁ ^ 2) +
      Part11.resInf (thetaC2 F₁ R V * derivative q0) (F₁ ^ 2) = 0 := by
    refine resInf_quad_zero (derivative q0) (derivative qW) (derivative qU) (derivative qUW) ?_
    have hd : derivative qUW + derivative qU + derivative qW + derivative q0 = 0 := by
      have h1 : derivative qUW = derivative qU + derivative W := by
        rw [hqUW, Polynomial.derivative_add]
      have h2 : derivative qU = derivative q0 + derivative U := by
        rw [hqU, Polynomial.derivative_add]
      have h3 : derivative qW = derivative q0 + derivative W := by
        rw [hqW, Polynomial.derivative_add]
      rw [h1, h2, h3]
      exact char2_six_cancel
    have e : thetaC2 F₁ R V * derivative qUW + thetaC2 F₁ R V * derivative qU +
        thetaC2 F₁ R V * derivative qW + thetaC2 F₁ R V * derivative q0 =
        thetaC2 F₁ R V * (derivative qUW + derivative qU + derivative qW + derivative q0) := by
      ring
    rw [e, hd, mul_zero]
  have hD : Part11.resInf (thetaC3 F₁ R V * qUW ^ 2) (F₁ ^ 2) +
      Part11.resInf (thetaC3 F₁ R V * qU ^ 2) (F₁ ^ 2) +
      Part11.resInf (thetaC3 F₁ R V * qW ^ 2) (F₁ ^ 2) +
      Part11.resInf (thetaC3 F₁ R V * q0 ^ 2) (F₁ ^ 2) = 0 := by
    refine resInf_quad_zero (q0 ^ 2) (qW ^ 2) (qU ^ 2) (qUW ^ 2) ?_
    have hs : qUW ^ 2 + qU ^ 2 + qW ^ 2 + q0 ^ 2 = 0 := by
      have h1 : qUW ^ 2 = qU ^ 2 + W ^ 2 := by rw [hqUW, Part11.sq_add_char2]
      have h2 : qU ^ 2 = q0 ^ 2 + U ^ 2 := by rw [hqU, Part11.sq_add_char2]
      have h3 : qW ^ 2 = q0 ^ 2 + W ^ 2 := by rw [hqW, Part11.sq_add_char2]
      rw [h1, h2, h3]
      exact char2_six_cancel
    have e : thetaC3 F₁ R V * qUW ^ 2 + thetaC3 F₁ R V * qU ^ 2 +
        thetaC3 F₁ R V * qW ^ 2 + thetaC3 F₁ R V * q0 ^ 2 =
        thetaC3 F₁ R V * (qUW ^ 2 + qU ^ 2 + qW ^ 2 + q0 ^ 2) := by ring
    rw [e, hs, mul_zero]
  have hE : Part11.resInf (thetaC4 F₁ R V * qUW ^ 4) (F₁ ^ 2) +
      Part11.resInf (thetaC4 F₁ R V * qU ^ 4) (F₁ ^ 2) +
      Part11.resInf (thetaC4 F₁ R V * qW ^ 4) (F₁ ^ 2) +
      Part11.resInf (thetaC4 F₁ R V * q0 ^ 4) (F₁ ^ 2) = 0 := by
    refine resInf_quad_zero (q0 ^ 4) (qW ^ 4) (qU ^ 4) (qUW ^ 4) ?_
    have hs : qUW ^ 4 + qU ^ 4 + qW ^ 4 + q0 ^ 4 = 0 := by
      have h1 : qUW ^ 4 = qU ^ 4 + W ^ 4 := by rw [hqUW, char2_pow4_add]
      have h2 : qU ^ 4 = q0 ^ 4 + U ^ 4 := by rw [hqU, char2_pow4_add]
      have h3 : qW ^ 4 = q0 ^ 4 + W ^ 4 := by rw [hqW, char2_pow4_add]
      rw [h1, h2, h3]
      exact char2_six_cancel
    have e : thetaC4 F₁ R V * qUW ^ 4 + thetaC4 F₁ R V * qU ^ 4 +
        thetaC4 F₁ R V * qW ^ 4 + thetaC4 F₁ R V * q0 ^ 4 =
        thetaC4 F₁ R V * (qUW ^ 4 + qU ^ 4 + qW ^ 4 + q0 ^ 4) := by ring
    rw [e, hs, mul_zero]
  have hG : Part11.resInf (derivative F₁ * Polynomial.X *
        (derivative R + derivative F₁ * qUW) * V) F₁ +
      Part11.resInf (derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * qU) * V) F₁ +
      Part11.resInf (derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * qW) * V) F₁ +
      Part11.resInf (derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * q0) * V) F₁ =
      0 := by
    rw [← Part11.resInf_add, ← Part11.resInf_add, ← Part11.resInf_add]
    set c : (ZMod 2)[X] := derivative F₁ * Polynomial.X * derivative R * V
    set d : (ZMod 2)[X] := derivative F₁ * Polynomial.X * derivative F₁ * V
    have e : derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * qUW) * V +
        derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * qU) * V +
        derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * qW) * V +
        derivative F₁ * Polynomial.X * (derivative R + derivative F₁ * q0) * V =
        (c + c) + (c + c) + d * (qUW + qU + qW + q0) := by
      dsimp only [c, d]
      ring
    rw [e, hq0, mul_zero, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]
    exact Part11.resInf_zero F₁
  have hF : Part11.resInf ((derivative F₁) ^ 2 * V * qUW ^ 3) F₁ +
      Part11.resInf ((derivative F₁) ^ 2 * V * qU ^ 3) F₁ +
      Part11.resInf ((derivative F₁) ^ 2 * V * qW ^ 3) F₁ +
      Part11.resInf ((derivative F₁) ^ 2 * V * q0 ^ 3) F₁ =
      Part11.resInf ((derivative F₁) ^ 2 * V * (U * W ^ 2 + U ^ 2 * W)) F₁ := by
    rw [← Part11.resInf_add, ← Part11.resInf_add, ← Part11.resInf_add]
    congr 1
    have e : (derivative F₁) ^ 2 * V * qUW ^ 3 + (derivative F₁) ^ 2 * V * qU ^ 3 +
        (derivative F₁) ^ 2 * V * qW ^ 3 + (derivative F₁) ^ 2 * V * q0 ^ 3 =
        (derivative F₁) ^ 2 * V * ((q0 + U + W) ^ 3 + (q0 + U) ^ 3 + (q0 + W) ^ 3 + q0 ^ 3) := by
      dsimp only [qUW, qU, qW]
      ring
    rw [e, Part11.char2_polar_cubic]
  calc finTrace F₁ R V qUW + finTrace F₁ R V qU + finTrace F₁ R V qW + finTrace F₁ R V q0
      = (Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
          Part11.resInf (thetaC1 F₁ R V * qUW) (F₁ ^ 2) +
          Part11.resInf (thetaC2 F₁ R V * derivative qUW) (F₁ ^ 2) +
          Part11.resInf (thetaC3 F₁ R V * qUW ^ 2) (F₁ ^ 2) +
          Part11.resInf (thetaC4 F₁ R V * qUW ^ 4) (F₁ ^ 2) +
          Part11.resInf ((derivative F₁) ^ 2 * V * qUW ^ 3) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qUW) * V) F₁) +
        (Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
          Part11.resInf (thetaC1 F₁ R V * qU) (F₁ ^ 2) +
          Part11.resInf (thetaC2 F₁ R V * derivative qU) (F₁ ^ 2) +
          Part11.resInf (thetaC3 F₁ R V * qU ^ 2) (F₁ ^ 2) +
          Part11.resInf (thetaC4 F₁ R V * qU ^ 4) (F₁ ^ 2) +
          Part11.resInf ((derivative F₁) ^ 2 * V * qU ^ 3) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qU) * V) F₁) +
        (Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
          Part11.resInf (thetaC1 F₁ R V * qW) (F₁ ^ 2) +
          Part11.resInf (thetaC2 F₁ R V * derivative qW) (F₁ ^ 2) +
          Part11.resInf (thetaC3 F₁ R V * qW ^ 2) (F₁ ^ 2) +
          Part11.resInf (thetaC4 F₁ R V * qW ^ 4) (F₁ ^ 2) +
          Part11.resInf ((derivative F₁) ^ 2 * V * qW ^ 3) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qW) * V) F₁) +
        (Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
          Part11.resInf (thetaC1 F₁ R V * q0) (F₁ ^ 2) +
          Part11.resInf (thetaC2 F₁ R V * derivative q0) (F₁ ^ 2) +
          Part11.resInf (thetaC3 F₁ R V * q0 ^ 2) (F₁ ^ 2) +
          Part11.resInf (thetaC4 F₁ R V * q0 ^ 4) (F₁ ^ 2) +
          Part11.resInf ((derivative F₁) ^ 2 * V * q0 ^ 3) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * q0) * V) F₁) := by
          rw [finTrace_eq hF₁ hd₁ hV, finTrace_eq hF₁ hd₁ hV, finTrace_eq hF₁ hd₁ hV,
            finTrace_eq hF₁ hd₁ hV]
    _ = (Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) + Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) +
          Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2) + Part11.resInf (thetaC0 F₁ R V) (F₁ ^ 2)) +
        (Part11.resInf (thetaC1 F₁ R V * qUW) (F₁ ^ 2) +
          Part11.resInf (thetaC1 F₁ R V * qU) (F₁ ^ 2) +
          Part11.resInf (thetaC1 F₁ R V * qW) (F₁ ^ 2) +
          Part11.resInf (thetaC1 F₁ R V * q0) (F₁ ^ 2)) +
        (Part11.resInf (thetaC2 F₁ R V * derivative qUW) (F₁ ^ 2) +
          Part11.resInf (thetaC2 F₁ R V * derivative qU) (F₁ ^ 2) +
          Part11.resInf (thetaC2 F₁ R V * derivative qW) (F₁ ^ 2) +
          Part11.resInf (thetaC2 F₁ R V * derivative q0) (F₁ ^ 2)) +
        (Part11.resInf (thetaC3 F₁ R V * qUW ^ 2) (F₁ ^ 2) +
          Part11.resInf (thetaC3 F₁ R V * qU ^ 2) (F₁ ^ 2) +
          Part11.resInf (thetaC3 F₁ R V * qW ^ 2) (F₁ ^ 2) +
          Part11.resInf (thetaC3 F₁ R V * q0 ^ 2) (F₁ ^ 2)) +
        (Part11.resInf (thetaC4 F₁ R V * qUW ^ 4) (F₁ ^ 2) +
          Part11.resInf (thetaC4 F₁ R V * qU ^ 4) (F₁ ^ 2) +
          Part11.resInf (thetaC4 F₁ R V * qW ^ 4) (F₁ ^ 2) +
          Part11.resInf (thetaC4 F₁ R V * q0 ^ 4) (F₁ ^ 2)) +
        (Part11.resInf ((derivative F₁) ^ 2 * V * qUW ^ 3) F₁ +
          Part11.resInf ((derivative F₁) ^ 2 * V * qU ^ 3) F₁ +
          Part11.resInf ((derivative F₁) ^ 2 * V * qW ^ 3) F₁ +
          Part11.resInf ((derivative F₁) ^ 2 * V * q0 ^ 3) F₁) +
        (Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qUW) * V) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qU) * V) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qW) * V) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * q0) * V) F₁) := by ring
    _ = 0 + 0 + 0 + 0 + 0 +
        (Part11.resInf ((derivative F₁) ^ 2 * V * qUW ^ 3) F₁ +
          Part11.resInf ((derivative F₁) ^ 2 * V * qU ^ 3) F₁ +
          Part11.resInf ((derivative F₁) ^ 2 * V * qW ^ 3) F₁ +
          Part11.resInf ((derivative F₁) ^ 2 * V * q0 ^ 3) F₁) +
        (Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qUW) * V) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qU) * V) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * qW) * V) F₁ +
          Part11.resInf (derivative F₁ * Polynomial.X *
            (derivative R + derivative F₁ * q0) * V) F₁) := by rw [hA, hB, hC, hD, hE]
    _ = Part11.resInf ((derivative F₁) ^ 2 * V * (U * W ^ 2 + U ^ 2 * W)) F₁ := by
          rw [hF, hG]
          ring

/-! ## 9. The coset parametrization `F̃₀(Q) = R̃ + F̃₁ · Q̃_m(Q)`

We now package the `Q`-parametrized coset.  For fixed `F₁ R h₀ : (ZMod 2)[X]` and `m > deg F₁`,
every `Q` in the box `degreeLT (ZMod 2) (m - deg F₁)` gives the monic lift
`F̃₀(Q) = R̃ + F̃₁ · liftZMod2' (X^(m - deg F₁) + Q)` of degree `m`, and the shifted
`F̃₀_h(Q) = F̃₀(Q) + h̃₀`.
-/

/-- Coefficientwise `0/1` lift `(ZMod 2)[X] → ℤ[X]`. -/
noncomputable def liftZMod2' (p : (ZMod 2)[X]) : ℤ[X] :=
  ∑ k ∈ Finset.range (p.natDegree + 1), Polynomial.C ((p.coeff k).val : ℤ) * Polynomial.X ^ k

private lemma liftZMod2'_coeff (p : (ZMod 2)[X]) (k : ℕ) :
    (liftZMod2' p).coeff k = ((p.coeff k).val : ℤ) := by
  unfold liftZMod2'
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
    (liftZMod2' p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k
  rw [Polynomial.coeff_map, liftZMod2'_coeff]
  change (((p.coeff k).val : ℤ) : ZMod 2) = p.coeff k
  exact ZMod.natCast_zmod_val (p.coeff k)

private lemma liftZMod2'_natDegree_le (p : (ZMod 2)[X]) :
    (liftZMod2' p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZMod2'_coeff]
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h0]
  simp

private lemma liftZMod2'_natDegree (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (liftZMod2' p).natDegree = p.natDegree := by
  apply le_antisymm (liftZMod2'_natDegree_le p)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [liftZMod2'_coeff, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

private lemma liftZMod2'_monic (p : (ZMod 2)[X]) (hpm : p.Monic) : (liftZMod2' p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftZMod2'_coeff,
    liftZMod2'_natDegree p hpm, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

/-- `Q̃_m(Q) := liftZMod2' (X^k + Q)`. -/
noncomputable def cosetQm (k : ℕ) (Q : Polynomial.degreeLT (ZMod 2) k) : ℤ[X] :=
  liftZMod2' (Polynomial.X ^ k + Q.1)

/-- `F̃₀(Q) := R̃ + F̃₁ · Q̃_m(Q)`, the monic lift of degree `m`. -/
noncomputable def cosetF0 (F₁ R : (ZMod 2)[X]) (m : ℕ)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) : ℤ[X] :=
  liftZMod2' R + liftZMod2' F₁ * cosetQm (m - F₁.natDegree) Q

/-- `F̃₀_h(Q) := F̃₀(Q) + h̃₀`. -/
noncomputable def cosetF0h (F₁ R h₀ : (ZMod 2)[X]) (m : ℕ)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) : ℤ[X] :=
  cosetF0 F₁ R m Q + liftZMod2' h₀

private lemma mem_degreeLT_natDegree_le {k : ℕ} {p : (ZMod 2)[X]}
    (hp : p ∈ Polynomial.degreeLT (ZMod 2) k) : p.natDegree ≤ k - 1 := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero] at hp
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  exact hp n (by omega)

private lemma cosetQm_monic (k : ℕ) (hk : 1 ≤ k) (Q : Polynomial.degreeLT (ZMod 2) k) :
    (Polynomial.X ^ k + Q.1 : (ZMod 2)[X]).Monic ∧
      (Polynomial.X ^ k + Q.1 : (ZMod 2)[X]).natDegree = k := by
  have hQ : (Q.1 : (ZMod 2)[X]).natDegree ≤ k - 1 := mem_degreeLT_natDegree_le Q.2
  have hcoeff : (Polynomial.X ^ k + Q.1 : (ZMod 2)[X]).coeff k = 1 := by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q.1).natDegree < k)]
    simp
  have hle : (Polynomial.X ^ k + Q.1 : (ZMod 2)[X]).natDegree ≤ k := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (Q.1).natDegree < n)]
    simp [show n ≠ k by omega]
  have hge : k ≤ (Polynomial.X ^ k + Q.1 : (ZMod 2)[X]).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; decide)
  have hdeg : (Polynomial.X ^ k + Q.1 : (ZMod 2)[X]).natDegree = k := le_antisymm hle hge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcoeff], hdeg⟩

/-- `F̃₀(Q)` is monic of degree `m`. -/
theorem cosetF0_monic {F₁ R : (ZMod 2)[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hR : R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree) (m : ℕ) (hm : F₁.natDegree < m)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    (cosetF0 F₁ R m Q).Monic ∧ (cosetF0 F₁ R m Q).natDegree = m := by
  have hk : 1 ≤ m - F₁.natDegree := by omega
  obtain ⟨hqM, hqd⟩ := cosetQm_monic (m - F₁.natDegree) hk Q
  have hqM' : (cosetQm (m - F₁.natDegree) Q).Monic := liftZMod2'_monic _ hqM
  have hqd' : (cosetQm (m - F₁.natDegree) Q).natDegree = m - F₁.natDegree := by
    unfold cosetQm
    rw [liftZMod2'_natDegree _ hqM, hqd]
  have hF₁' : (liftZMod2' F₁).Monic := liftZMod2'_monic F₁ hF₁
  have hF₁d : (liftZMod2' F₁).natDegree = F₁.natDegree := liftZMod2'_natDegree F₁ hF₁
  have hprod : (liftZMod2' F₁ * cosetQm (m - F₁.natDegree) Q).Monic := hF₁'.mul hqM'
  have hprodd : (liftZMod2' F₁ * cosetQm (m - F₁.natDegree) Q).natDegree = m := by
    rw [hF₁'.natDegree_mul hqM', hF₁d, hqd']
    omega
  have hRdeg : (liftZMod2' R).natDegree < m := by
    have h1 : (liftZMod2' R).natDegree ≤ R.natDegree := liftZMod2'_natDegree_le R
    have h2 : R.natDegree ≤ F₁.natDegree - 1 := mem_degreeLT_natDegree_le hR
    omega
  have hlt : (liftZMod2' R).natDegree <
      (liftZMod2' F₁ * cosetQm (m - F₁.natDegree) Q).natDegree := by omega
  have hdeg : (cosetF0 F₁ R m Q).natDegree = m := by
    unfold cosetF0
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, hprodd]
  have hmonic : (cosetF0 F₁ R m Q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    unfold cosetF0
    rw [Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (liftZMod2' R).natDegree < m)]
    have h1 : (liftZMod2' F₁ * cosetQm (m - F₁.natDegree) Q).coeff m = 1 := by
      have h2 : (liftZMod2' F₁ * cosetQm (m - F₁.natDegree) Q).coeff
          (liftZMod2' F₁ * cosetQm (m - F₁.natDegree) Q).natDegree = 1 := by
        rw [Polynomial.coeff_natDegree, hprod.leadingCoeff]
      rwa [hprodd] at h2
    rw [h1]
    ring
  exact ⟨hmonic, hdeg⟩

/-- `F̃₀_h(Q)` is monic of degree `m` when `deg h₀ < deg F₁`. -/
theorem cosetF0h_monic {F₁ R h₀ : (ZMod 2)[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hR : R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (hh₀ : h₀ ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (m : ℕ) (hm : F₁.natDegree < m)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    (cosetF0h F₁ R h₀ m Q).Monic ∧ (cosetF0h F₁ R h₀ m Q).natDegree = m := by
  obtain ⟨hM, hd⟩ := cosetF0_monic hF₁ hd₁ hR m hm Q
  have hhdeg : (liftZMod2' h₀).natDegree < m := by
    have h1 : (liftZMod2' h₀).natDegree ≤ h₀.natDegree := liftZMod2'_natDegree_le h₀
    have h2 : h₀.natDegree ≤ F₁.natDegree - 1 := mem_degreeLT_natDegree_le hh₀
    omega
  have hlt : (liftZMod2' h₀).natDegree < (cosetF0 F₁ R m Q).natDegree := by omega
  have hdeg : (cosetF0h F₁ R h₀ m Q).natDegree = m := by
    unfold cosetF0h
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hd]
  have hmonic : (cosetF0h F₁ R h₀ m Q).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    unfold cosetF0h
    rw [Polynomial.coeff_add,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (liftZMod2' h₀).natDegree < m)]
    have h1 : (cosetF0 F₁ R m Q).coeff m = 1 := by
      have h2 : (cosetF0 F₁ R m Q).coeff (cosetF0 F₁ R m Q).natDegree = 1 := by
        rw [Polynomial.coeff_natDegree, hM.leadingCoeff]
      rwa [hd] at h2
    rw [h1]
    ring
  exact ⟨hmonic, hdeg⟩

/-- The mod-2 reduction of `F̃₀(Q)` is `R + F₁ · (X^k + Q)`. -/
theorem cosetF0_map_zmod2 (F₁ R : (ZMod 2)[X]) (m : ℕ)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    (cosetF0 F₁ R m Q).map (Int.castRingHom (ZMod 2)) =
      R + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1) := by
  unfold cosetF0 cosetQm
  rw [Polynomial.map_add, Polynomial.map_mul, liftZMod2'_map, liftZMod2'_map, liftZMod2'_map]

/-- The mod-2 reduction of `F̃₀_h(Q)` is `R + h₀ + F₁ · (X^k + Q)`. -/
theorem cosetF0h_map_zmod2 (F₁ R h₀ : (ZMod 2)[X]) (m : ℕ)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    (cosetF0h F₁ R h₀ m Q).map (Int.castRingHom (ZMod 2)) =
      (R + h₀) + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1) := by
  unfold cosetF0h
  rw [Polynomial.map_add, liftZMod2'_map, cosetF0_map_zmod2]
  ring

private lemma isCoprime_add_mul_left' {R F q : (ZMod 2)[X]} (h : IsCoprime R F) :
    IsCoprime (R + F * q) F := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, v - q * u, ?_⟩
  linear_combination huv

/-- `F̃₀(Q)` is coprime to `F̃₁` modulo `2`. -/
theorem cosetF0_isCoprime {F₁ R : (ZMod 2)[X]} (hcop : IsCoprime R F₁) (m : ℕ)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    IsCoprime ((cosetF0 F₁ R m Q).map (Int.castRingHom (ZMod 2)))
      ((liftZMod2' F₁).map (Int.castRingHom (ZMod 2))) := by
  rw [cosetF0_map_zmod2, liftZMod2'_map]
  exact isCoprime_add_mul_left' hcop

/-- `F̃₀_h(Q)` is coprime to `F̃₁` modulo `2`. -/
theorem cosetF0h_isCoprime {F₁ R h₀ : (ZMod 2)[X]} (hcoph : IsCoprime (R + h₀) F₁) (m : ℕ)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    IsCoprime ((cosetF0h F₁ R h₀ m Q).map (Int.castRingHom (ZMod 2)))
      ((liftZMod2' F₁).map (Int.castRingHom (ZMod 2))) := by
  rw [cosetF0h_map_zmod2, liftZMod2'_map]
  exact isCoprime_add_mul_left' hcoph

/-! ### The `Q`-parametrized coset theorem -/

/-- The product of two `1`-or-`5` values is `1` or `5` according to the sum of the two
`ZMod 2`-invariants. -/
private lemma mul_one_five (a b : ZMod 2) :
    (if a = 0 then (1 : ZMod 8) else 5) * (if b = 0 then 1 else 5) =
      if a + b = 0 then 1 else 5 := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Theorem 3.1, Step 3 (coset form), conditional on the per-factor Euler identification.**
Given the two finite-place Euler identifications
`polyRes (henselA F̃₀ F̃₁) (frobLift F̃₀ F̃₁) ≡ 1 + 4 · finTrace F₁ R V (X^k + Q) (mod 8)`
for `F̃₀` and for its shift `F̃₀ + h̃₀`, the product of the two mod-8 resultants is
`if q_fin Q = 0 then 1 else 5` for an explicit `q_fin`, and the second discrete difference of
`q_fin` on the box `degreeLT (ZMod 2) (m - deg F₁)` is exactly the polar alternating form
`polarBilin (m - deg F₁) F₁ W` with `W = (F₁')² (V_R + V_{R+h₀})`. -/
theorem finite_place_polyRes_mod8_quadratic_coset_of_bridge
    (m : ℕ) (F₁ R h₀ : (ZMod 2)[X]) (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (_hm : F₁.natDegree < m)
    (_hR : R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (_hh₀ : h₀ ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (_hcop : IsCoprime R F₁) (_hcoph : IsCoprime (R + h₀) F₁)
    (V Vh : (ZMod 2)[X]) (hV : F₁ ^ 2 ∣ R * V - 1) (hVh : F₁ ^ 2 ∣ (R + h₀) * Vh - 1)
    (hphi : ∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
      ((Part10.polyRes (henselA (cosetF0 F₁ R m Q) (liftZMod2' F₁))
          (frobLift (cosetF0 F₁ R m Q) (liftZMod2' F₁)) : ℤ) : ZMod 8) =
        if finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + Q.1) = 0 then 1 else 5)
    (hphih : ∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
      ((Part10.polyRes (henselA (cosetF0h F₁ R h₀ m Q) (liftZMod2' F₁))
          (frobLift (cosetF0h F₁ R h₀ m Q) (liftZMod2' F₁)) : ℤ) : ZMod 8) =
        if finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + Q.1) = 0 then 1 else 5) :
    ∃ (W : (ZMod 2)[X])
      (q_fin : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) → ZMod 2),
      (∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        ((Part10.polyRes (henselA (cosetF0 F₁ R m Q) (liftZMod2' F₁))
            (frobLift (cosetF0 F₁ R m Q) (liftZMod2' F₁)) : ℤ) : ZMod 8) *
          ((Part10.polyRes (henselA (cosetF0h F₁ R h₀ m Q) (liftZMod2' F₁))
            (frobLift (cosetF0h F₁ R h₀ m Q) (liftZMod2' F₁)) : ℤ) : ZMod 8) =
          if q_fin Q = 0 then 1 else 5) ∧
      (∀ U W' : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        q_fin (U + W') + q_fin U + q_fin W' + q_fin 0 =
          polarBilin (m - F₁.natDegree) F₁ W U W') := by
  refine ⟨(derivative F₁) ^ 2 * (V + Vh),
    fun Q => finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + Q.1) +
      finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + Q.1), ?_, ?_⟩
  · intro Q
    rw [hphi Q, hphih Q, mul_one_five]
  · intro U W'
    have hpolar : polarBilin (m - F₁.natDegree) F₁ ((derivative F₁) ^ 2 * (V + Vh)) U W' =
        polarRaw F₁ ((derivative F₁) ^ 2 * (V + Vh)) U.1 W'.1 := rfl
    rw [hpolar]
    have h1 := finite_place_trace_cubic_polar hF₁ hd₁ hV (m - F₁.natDegree) U.1 W'.1
    have h2 := finite_place_trace_cubic_polar hF₁ hd₁ hVh (m - F₁.natDegree) U.1 W'.1
    dsimp only
    simp only [Submodule.coe_add, Submodule.coe_zero]
    have harg1 : Polynomial.X ^ (m - F₁.natDegree) + (U.1 + W'.1) =
        Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1 := by ring
    have harg2 : Polynomial.X ^ (m - F₁.natDegree) + (0 : (ZMod 2)[X]) =
        Polynomial.X ^ (m - F₁.natDegree) := by ring
    simp only [harg1, harg2]
    set a := finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1)
    set b := finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + U.1)
    set c := finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree) + W'.1)
    set d := finTrace F₁ R V (Polynomial.X ^ (m - F₁.natDegree))
    set a' := finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1)
    set b' := finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + U.1)
    set c' := finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree) + W'.1)
    set d' := finTrace F₁ (R + h₀) Vh (Polynomial.X ^ (m - F₁.natDegree))
    have e : (a + a') + (b + b') + (c + c') + (d + d') =
        (a + b + c + d) + (a' + b' + c' + d') := by ring
    rw [e, h1, h2, ← Part11.resInf_add]
    unfold polarRaw
    congr 1
    ring

end Char2Chowla.Part15b
