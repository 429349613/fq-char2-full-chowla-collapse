/-
Released under the MIT license.
Depends on upstream `CappuChira/fq-char2-full-chowla-collapse` (MIT license).
-/
import Char2Chowla.Part27b1MultiFibreVdCFq
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 29a: Mixed `λ ∈ {1, T}` T-Dual Local Factors, Walsh Invariance & Multi-Fibre VdC over `K[X]`

Implements **Lemma 2.1** (R4 v2) for **every** finite characteristic-2 field `K`
(`{K : Type*} [Field K] [Fintype K] [CharP K 2]`, `q = qK K = 2^r`):
1. T-dual linear/affine pullback maps `tdualLinearK`, `tdualAffineK` (Type `♯` / Type `*`),
   exact Frobenius-norm scaling, `subgroupFNK` invariance, and non-degeneracy equivalence at
   every monic irreducible `P ≠ X`.
2. Pullback local character `chiMultiPK_tdual`, 3-step cubic annihilation (local + multi-bin `L¹`),
   mod-`P` affine bijections (`tdualAffineEquivAdjoinRootK`, `tdualAffineEquivDegreeLTK`),
   exact Walsh `L^∞` invariance (`abs_localWalshK_deltaList_chiMultiPK_tdual_le`), and injective
   CRT Fourier completion (`abs_subBoxK_delta_chiProdK_tdual_le`).
3. Pole-coordinate scaling `tdualPoleCoordK`, `X ∣ R` fixed-`a₀` / `T`-primary invariance,
   stabilizer congruence counting on `subgroupRK` and `subgroupFNK B_r`, and the main theorem
   **`prop_multifibre_vdc_tdual_Fq`**.

Every declaration depends only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Char2Chowla.Part29a

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. T-Dual Linear & Affine Pullbacks, Frobenius-Norm Scaling & Mod-`P` Divisibility -/

/-- T-dual linear pullback on `K[X] × K[X]`:
- `isTdiv = false` (Type `♯`): `(δ₁, δ₂) ↦ (C γ * X * δ₁, C γ * X * δ₂)`
- `isTdiv = true`  (Type `*`): `(δ₁, δ₂) ↦ (C γ * X * δ₂, C γ * δ₁)`. -/
noncomputable def tdualLinearK (γ : K) (isTdiv : Bool) (δ : K[X] × K[X]) : K[X] × K[X] :=
  if isTdiv then (Polynomial.C γ * Polynomial.X * δ.2, Polynomial.C γ * δ.1)
  else (Polynomial.C γ * Polynomial.X * δ.1, Polynomial.C γ * Polynomial.X * δ.2)

/-- T-dual affine pullback `x ↦ tdualLinearK γ isTdiv x + c_aff` on `K[X] × K[X]`. -/
noncomputable def tdualAffineK (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X]) (x : K[X] × K[X]) : K[X] × K[X] :=
  tdualLinearK γ isTdiv x + c_aff

/-- Frobenius-norm scaling factor of `tdualLinearK γ isTdiv`:
`C (γ²) * X` for `isTdiv = true`, and `C (γ²) * X²` for `isTdiv = false`. -/
noncomputable def tdualNormScaleK (γ : K) (isTdiv : Bool) : K[X] :=
  if isTdiv then Polynomial.C (γ ^ 2) * Polynomial.X
  else Polynomial.C (γ ^ 2) * Polynomial.X ^ 2

omit [Fintype K] [CharP K 2] in
@[simp] theorem tdualLinearK_false (γ : K) (δ : K[X] × K[X]) :
    tdualLinearK γ false δ = (Polynomial.C γ * Polynomial.X * δ.1, Polynomial.C γ * Polynomial.X * δ.2) :=
  rfl

omit [Fintype K] [CharP K 2] in
@[simp] theorem tdualLinearK_true (γ : K) (δ : K[X] × K[X]) :
    tdualLinearK γ true δ = (Polynomial.C γ * Polynomial.X * δ.2, Polynomial.C γ * δ.1) :=
  rfl

omit [Fintype K] [CharP K 2] in
@[simp] theorem tdualLinearK_zero (γ : K) (isTdiv : Bool) :
    tdualLinearK γ isTdiv 0 = 0 := by
  cases isTdiv <;> apply Prod.ext <;> simp [tdualLinearK]

omit [Fintype K] [CharP K 2] in
theorem tdualLinearK_add (γ : K) (isTdiv : Bool) (δ₁ δ₂ : K[X] × K[X]) :
    tdualLinearK γ isTdiv (δ₁ + δ₂) = tdualLinearK γ isTdiv δ₁ + tdualLinearK γ isTdiv δ₂ := by
  cases isTdiv <;> apply Prod.ext <;> simp only [tdualLinearK_false, tdualLinearK_true,
    Prod.fst_add, Prod.snd_add] <;> ring

omit [Fintype K] [CharP K 2] in
theorem tdualLinearK_smul (γ : K) (isTdiv : Bool) (R : K[X]) (δ : K[X] × K[X]) :
    tdualLinearK γ isTdiv (R * δ.1, R * δ.2) =
      (R * (tdualLinearK γ isTdiv δ).1, R * (tdualLinearK γ isTdiv δ).2) := by
  cases isTdiv <;> apply Prod.ext <;> simp only [tdualLinearK_false, tdualLinearK_true] <;> ring

omit [Fintype K] [CharP K 2] in
theorem tdualAffineK_add (γ : K) (isTdiv : Bool) (c_aff x δ : K[X] × K[X]) :
    tdualAffineK γ isTdiv c_aff (x + δ) = tdualAffineK γ isTdiv c_aff x + tdualLinearK γ isTdiv δ := by
  unfold tdualAffineK
  rw [tdualLinearK_add]
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

omit [Fintype K] [CharP K 2] in
theorem tdualAffineK_add_smul (γ : K) (isTdiv : Bool) (c_aff x : K[X] × K[X]) (R t₁ t₂ : K[X]) :
    tdualAffineK γ isTdiv c_aff (x.1 + R * t₁, x.2 + R * t₂) =
      ((tdualAffineK γ isTdiv c_aff x).1 + R * (tdualLinearK γ isTdiv (t₁, t₂)).1,
       (tdualAffineK γ isTdiv c_aff x).2 + R * (tdualLinearK γ isTdiv (t₁, t₂)).2) := by
  have h1 : (x.1 + R * t₁, x.2 + R * t₂) = x + (R * t₁, R * t₂) := rfl
  rw [h1, tdualAffineK_add, tdualLinearK_smul (δ := (t₁, t₂))]
  rfl

omit [Fintype K] [CharP K 2] in
/-- Exact Frobenius-norm scaling identity for Type `♯` (`isTdiv = false`). -/
theorem frobNormMapK_tdualLinearK_false (γ : K) (δ : K[X] × K[X]) :
    frobNormMapK (tdualLinearK γ false δ) =
      Polynomial.C (γ ^ 2) * Polynomial.X ^ 2 * frobNormMapK δ := by
  simp only [frobNormMapK, tdualLinearK_false, map_pow]
  ring

omit [Fintype K] [CharP K 2] in
/-- Exact Frobenius-norm scaling identity for Type `*` (`isTdiv = true`). -/
theorem frobNormMapK_tdualLinearK_true (γ : K) (δ : K[X] × K[X]) :
    frobNormMapK (tdualLinearK γ true δ) =
      Polynomial.C (γ ^ 2) * Polynomial.X * frobNormMapK δ := by
  simp only [frobNormMapK, tdualLinearK_true, map_pow]
  ring

omit [Fintype K] [CharP K 2] in
/-- Unified Frobenius-norm scaling identity for both Type `♯` and Type `*`. -/
theorem frobNormMapK_tdualLinearK (γ : K) (isTdiv : Bool) (δ : K[X] × K[X]) :
    frobNormMapK (tdualLinearK γ isTdiv δ) = tdualNormScaleK γ isTdiv * frobNormMapK δ := by
  cases isTdiv
  · simpa [tdualNormScaleK] using frobNormMapK_tdualLinearK_false γ δ
  · simpa [tdualNormScaleK] using frobNormMapK_tdualLinearK_true γ δ

omit [Fintype K] in
theorem frobNormMapK_tdualAffineK (γ : K) (isTdiv : Bool) (c_aff x : K[X] × K[X]) :
    frobNormMapK (tdualAffineK γ isTdiv c_aff x) =
      tdualNormScaleK γ isTdiv * frobNormMapK x + frobNormMapK c_aff := by
  unfold tdualAffineK
  rw [frobNormMapK_add, frobNormMapK_tdualLinearK]

omit [Fintype K] [CharP K 2] in
theorem not_dvd_X_of_monic_irred_ne_X {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) : ¬ (P ∣ Polynomial.X) := by
  intro hdvd
  have hPrP : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hPrX : Prime (Polynomial.X : K[X]) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
  exact hPX (monic_prime_dvd_prime_eq hPm Polynomial.monic_X hPrP hPrX hdvd)

omit [Fintype K] [CharP K 2] in
theorem isCoprime_X_of_monic_irred_ne_X {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) : IsCoprime (Polynomial.X : K[X]) P :=
  (hIrr.coprime_iff_not_dvd.mpr (not_dvd_X_of_monic_irred_ne_X hPm hIrr hPX)).symm

omit [Fintype K] [CharP K 2] in
theorem isCoprime_C_of_ne_zero {P : K[X]} {a : K} (ha : a ≠ 0) :
    IsCoprime (Polynomial.C a) P :=
  ⟨Polynomial.C a⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ ha, map_one, zero_mul, add_zero]⟩

omit [Fintype K] [CharP K 2] in
theorem isCoprime_tdualNormScaleK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) :
    IsCoprime (tdualNormScaleK γ isTdiv) P := by
  have hC : IsCoprime (Polynomial.C (γ ^ 2)) P := isCoprime_C_of_ne_zero (pow_ne_zero 2 hγ)
  have hX : IsCoprime (Polynomial.X : K[X]) P := isCoprime_X_of_monic_irred_ne_X hPm hIrr hPX
  cases isTdiv
  · exact hC.mul_left (hX.pow_left (m := 2))
  · exact hC.mul_left hX

omit [Fintype K] [CharP K 2] in
/-- Exact `subgroupFNK` invariance: for monic irreducible `P ≠ X` and `γ ≠ 0`,
`P ∣ frobNormMapK (tdualLinearK γ isTdiv δ) ↔ P ∣ frobNormMapK δ`. -/
theorem dvd_frobNormMapK_tdualLinearK_iff {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (δ : K[X] × K[X]) :
    P ∣ frobNormMapK (tdualLinearK γ isTdiv δ) ↔ P ∣ frobNormMapK δ := by
  rw [frobNormMapK_tdualLinearK]
  have hcop := isCoprime_tdualNormScaleK hPm hIrr hPX hγ isTdiv
  exact ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

omit [Fintype K] [CharP K 2] in
/-- On `P ∣ frobNormMapK δ` with monic irreducible `P ≠ X`, `P ∣ δ.1 ↔ P ∣ δ.2`. -/
theorem dvd_fst_iff_dvd_snd_of_dvd_frobNormMapK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {δ : K[X] × K[X]} (hFN : P ∣ frobNormMapK δ) :
    P ∣ δ.1 ↔ P ∣ δ.2 := by
  have hPr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hnPX : ¬ (P ∣ Polynomial.X) := not_dvd_X_of_monic_irred_ne_X hPm hIrr hPX
  constructor
  · intro h1
    have h1sq : P ∣ δ.1 ^ 2 := dvd_pow h1 (by decide)
    have hX2 : P ∣ Polynomial.X * δ.2 ^ 2 := by
      have heq : Polynomial.X * δ.2 ^ 2 = frobNormMapK δ - δ.1 ^ 2 := by unfold frobNormMapK; ring
      rw [heq]; exact dvd_sub hFN h1sq
    exact hPr.dvd_of_dvd_pow ((hPr.dvd_or_dvd hX2).resolve_left hnPX)
  · intro h2
    have hX2 : P ∣ Polynomial.X * δ.2 ^ 2 := dvd_mul_of_dvd_right (dvd_pow h2 (by decide)) _
    have h1sq : P ∣ δ.1 ^ 2 := by
      have heq : δ.1 ^ 2 = frobNormMapK δ - Polynomial.X * δ.2 ^ 2 := by unfold frobNormMapK; ring
      rw [heq]; exact dvd_sub hFN hX2
    exact hPr.dvd_of_dvd_pow h1sq

omit [Fintype K] [CharP K 2] in
/-- Non-degeneracy equivalence on `P ∣ frobNormMapK δ`: for both Type `♯` and Type `*`,
`P ∣ (tdualLinearK γ isTdiv δ).2 ↔ P ∣ δ.2`. -/
theorem dvd_snd_tdualLinearK_iff {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) {δ : K[X] × K[X]}
    (hFN : P ∣ frobNormMapK δ) :
    P ∣ (tdualLinearK γ isTdiv δ).2 ↔ P ∣ δ.2 := by
  have hC : IsCoprime (Polynomial.C γ) P := isCoprime_C_of_ne_zero hγ
  have hX : IsCoprime (Polynomial.X : K[X]) P := isCoprime_X_of_monic_irred_ne_X hPm hIrr hPX
  cases isTdiv
  · simp only [tdualLinearK_false]
    have hCX : IsCoprime (Polynomial.C γ * Polynomial.X) P := hC.mul_left hX
    exact ⟨fun h => hCX.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  · simp only [tdualLinearK_true]
    rw [← dvd_fst_iff_dvd_snd_of_dvd_frobNormMapK hPm hIrr hPX hFN]
    exact ⟨fun h => hC.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

omit [Fintype K] [CharP K 2] in
/-- If `X ∣ R` and `IsCoprime R Q` (`Q` monic), then every `P ∈ irredSuppK Q` satisfies `P ≠ X`. -/
theorem ne_X_of_mem_irredSuppK_of_X_dvd_coprime {R Q P : K[X]}
    (hXR : Polynomial.X ∣ R) (hcop : IsCoprime R Q) (hQm : Q.Monic)
    (hP : P ∈ irredSuppK Q) : P ≠ Polynomial.X := by
  intro hPX
  have hPQ : P ∣ Q := ((mem_irredSuppK_iff hQm.ne_zero).mp hP).2.2
  rw [hPX] at hPQ
  exact Polynomial.irreducible_X.not_isUnit (hcop.isUnit_of_dvd' hXR hPQ)

/-! ## §2. `chiMultiPK_tdual`, 3-Step Cubic Annihilation & Multi-Bin `L¹` Vaporization -/

omit [Fintype K] [CharP K 2] in
/-- Pullback of iterated finite differences along `tdualAffineK`. -/
theorem deltaList_comp_tdualAffineK (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (ds : List (K[X] × K[X])) (f : (K[X] × K[X]) → ℤ) (x : K[X] × K[X]) :
    deltaList ds (fun y => f (tdualAffineK γ isTdiv c_aff y)) x =
      deltaList (ds.map (tdualLinearK γ isTdiv)) f (tdualAffineK γ isTdiv c_aff x) := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, deltaList_cons]
    have hstep : deltaOne d (fun y => f (tdualAffineK γ isTdiv c_aff y)) =
        fun y => deltaOne (tdualLinearK γ isTdiv d) f (tdualAffineK γ isTdiv c_aff y) := by
      ext y; unfold deltaOne; dsimp only; rw [tdualAffineK_add]
    rw [hstep]
    exact ih (deltaOne (tdualLinearK γ isTdiv d) f)

/-- T-dual affine pullback of `chiMultiPK M U P`. -/
noncomputable def chiMultiPK_tdual (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) : ℤ :=
  chiMultiPK M U P (tdualAffineK γ isTdiv c_aff x)

/-- Product of T-dual pullback local factors across `P ∈ irredSuppK B`. -/
noncomputable def chiProdK_tdual (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : K[X]) (x : K[X] × K[X]) : ℤ :=
  ∏ P ∈ irredSuppK B,
    chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P x

theorem abs_chiMultiPK_tdual_le_one (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) (P : K[X]) (x : K[X] × K[X]) :
    |chiMultiPK_tdual γ isTdiv c_aff M U P x| ≤ 1 :=
  abs_chiMultiPK_le_one M U P (tdualAffineK γ isTdiv c_aff x)

theorem abs_chiProdK_tdual_le_one (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : K[X]) (x : K[X] × K[X]) :
    |chiProdK_tdual compγ compIsTdiv compCaff compM compU B x| ≤ 1 := by
  unfold chiProdK_tdual
  rw [Finset.abs_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun P _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _)).trans_eq Finset.prod_const_one

omit [Fintype K] [CharP K 2] in
private theorem modByMonic_eq_of_dvd_sub_K {P a b : K[X]} (hPm : P.Monic) (h : P ∣ a - b) :
    a %ₘ P = b %ₘ P := by
  rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hPm]
  exact h

omit [Fintype K] [CharP K 2] in
theorem tdualAffineK_modByMonic {P : K[X]} (hPm : P.Monic) (γ : K) (isTdiv : Bool)
    (c_aff x : K[X] × K[X]) :
    ((tdualAffineK γ isTdiv c_aff x).1 %ₘ P, (tdualAffineK γ isTdiv c_aff x).2 %ₘ P) =
      ((tdualAffineK γ isTdiv c_aff (x.1 %ₘ P, x.2 %ₘ P)).1 %ₘ P,
       (tdualAffineK γ isTdiv c_aff (x.1 %ₘ P, x.2 %ₘ P)).2 %ₘ P) := by
  have hx1 : P ∣ x.1 - x.1 %ₘ P := ⟨x.1 /ₘ P, by linear_combination (Polynomial.modByMonic_add_div x.1 P).symm⟩
  have hx2 : P ∣ x.2 - x.2 %ₘ P := ⟨x.2 /ₘ P, by linear_combination (Polynomial.modByMonic_add_div x.2 P).symm⟩
  cases isTdiv
  · refine Prod.ext (modByMonic_eq_of_dvd_sub_K hPm ?_) (modByMonic_eq_of_dvd_sub_K hPm ?_)
    · simp only [tdualAffineK, tdualLinearK_false, Prod.fst_add]
      rw [show Polynomial.C γ * Polynomial.X * x.1 + c_aff.1 -
          (Polynomial.C γ * Polynomial.X * (x.1 %ₘ P) + c_aff.1) =
          Polynomial.C γ * Polynomial.X * (x.1 - x.1 %ₘ P) by ring]
      exact dvd_mul_of_dvd_right hx1 _
    · simp only [tdualAffineK, tdualLinearK_false, Prod.snd_add]
      rw [show Polynomial.C γ * Polynomial.X * x.2 + c_aff.2 -
          (Polynomial.C γ * Polynomial.X * (x.2 %ₘ P) + c_aff.2) =
          Polynomial.C γ * Polynomial.X * (x.2 - x.2 %ₘ P) by ring]
      exact dvd_mul_of_dvd_right hx2 _
  · refine Prod.ext (modByMonic_eq_of_dvd_sub_K hPm ?_) (modByMonic_eq_of_dvd_sub_K hPm ?_)
    · simp only [tdualAffineK, tdualLinearK_true, Prod.fst_add]
      rw [show Polynomial.C γ * Polynomial.X * x.2 + c_aff.1 -
          (Polynomial.C γ * Polynomial.X * (x.2 %ₘ P) + c_aff.1) =
          Polynomial.C γ * Polynomial.X * (x.2 - x.2 %ₘ P) by ring]
      exact dvd_mul_of_dvd_right hx2 _
    · simp only [tdualAffineK, tdualLinearK_true, Prod.snd_add]
      rw [show Polynomial.C γ * x.1 + c_aff.2 - (Polynomial.C γ * (x.1 %ₘ P) + c_aff.2) =
          Polynomial.C γ * (x.1 - x.1 %ₘ P) by ring]
      exact dvd_mul_of_dvd_right hx1 _

theorem chiMultiPK_tdual_modByMonic (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (M : K[X]) (U : Finset K[X]) {P : K[X]} (hPm : P.Monic) (x : K[X] × K[X]) :
    chiMultiPK_tdual γ isTdiv c_aff M U P x =
      chiMultiPK_tdual γ isTdiv c_aff M U P (x.1 %ₘ P, x.2 %ₘ P) := by
  unfold chiMultiPK_tdual
  rw [chiMultiPK_modByMonic M U hPm, tdualAffineK_modByMonic hPm,
    ← chiMultiPK_modByMonic M U hPm]

/-- **Local 3-step cubic annihilation for `chiMultiPK_tdual`** (reduces directly to
`Part27a3A.lem_3step_cubic_annihilation_local_plain_Fq`). -/
theorem lem_3step_cubic_annihilation_tdual_local_Fq {P M : K[X]} {U : Finset K[X]}
    (hPm : P.Monic) (hIrr : Irreducible P) (hPX : P ≠ Polynomial.X)
    {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : P ∣ frobNormMapK δ₁) (h2 : P ∣ frobNormMapK δ₂) (h3 : P ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    deltaList [δ₁, δ₂, δ₃] (chiMultiPK_tdual γ isTdiv c_aff M U P) x =
      if ∀ u ∈ U, ¬ (P ∣ frobNormMapK (tdualAffineK γ isTdiv c_aff x) + u) then 1 else 0 := by
  unfold chiMultiPK_tdual
  rw [deltaList_comp_tdualAffineK]
  simp only [List.map_cons, List.map_nil]
  exact lem_3step_cubic_annihilation_local_plain_Fq hIrr
    ((dvd_frobNormMapK_tdualLinearK_iff hPm hIrr hPX hγ isTdiv δ₁).mpr h1)
    ((dvd_frobNormMapK_tdualLinearK_iff hPm hIrr hPX hγ isTdiv δ₂).mpr h2)
    ((dvd_frobNormMapK_tdualLinearK_iff hPm hIrr hPX hγ isTdiv δ₃).mpr h3)
    (tdualAffineK γ isTdiv c_aff x)

/-- Exact pole-avoidance count for `P ∣ frobNormMapK (tdualAffineK γ isTdiv c_aff x) + r`
on `subBoxK α β x₀`. -/
theorem card_subBoxK_filter_tdual_dvd {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X]) {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P) (hPX : P ≠ Polynomial.X)
    (hPd : P.natDegree ≤ α + β) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (r : K[X]) :
    ((subBoxK α β x₀).filter
        (fun x => P ∣ frobNormMapK (tdualAffineK γ isTdiv c_aff x) + r)).card =
      qK K ^ (α + β - P.natDegree) := by
  set S := tdualNormScaleK γ isTdiv
  have hcop : IsCoprime S P := isCoprime_tdualNormScaleK hPm hIrr hPX hγ isTdiv
  obtain ⟨s_inv, v, hbez⟩ := hcop
  have hSinv : P ∣ S * s_inv - 1 := ⟨-v, by linear_combination hbez⟩
  have hiff : ∀ x : K[X] × K[X],
      (P ∣ frobNormMapK (tdualAffineK γ isTdiv c_aff x) + r) ↔
        (P ∣ frobNormMapK x + s_inv * (frobNormMapK c_aff + r)) := by
    intro x
    rw [frobNormMapK_tdualAffineK, add_assoc]
    set w := frobNormMapK c_aff + r
    constructor
    · intro hd
      have heq : frobNormMapK x + s_inv * w =
          s_inv * (S * frobNormMapK x + w) - (S * s_inv - 1) * frobNormMapK x := by ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd s_inv) (dvd_mul_of_dvd_left hSinv _)
    · intro hd
      have heq : S * frobNormMapK x + w =
          S * (frobNormMapK x + s_inv * w) - (S * s_inv - 1) * w := by ring
      rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd S) (dvd_mul_of_dvd_left hSinv _)
  simp_rw [hiff]
  exact card_subBoxK_filter_dvd hbal x₀ hPm hPd (s_inv * (frobNormMapK c_aff + r))

private theorem lem_3step_pointwise_bound_tdual_Fq
    (compγ : K[X] → K) (compIsTdiv : K[X] → Bool) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic)
    (hB_ok : ∀ P ∈ irredSuppK B, P ≠ Polynomial.X ∧ compγ P ≠ 0)
    (ds_other : List (K[X] × K[X])) {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (hd1 : B ∣ frobNormMapK δ₁) (hd2 : B ∣ frobNormMapK δ₂) (hd3 : B ∣ frobNormMapK δ₃)
    (x : K[X] × K[X]) :
    |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiProdK_tdual compγ compIsTdiv compCaff compM compU B) x : ℝ)| ≤
      ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
        if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := by
  have hcomm_list : ∀ f : (K[X] × K[X]) → ℤ,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃]) f = deltaList ds_other (deltaList [δ₁, δ₂, δ₃] f) := by
    intro f; rw [deltaList_append]
    have hstep : ∀ (δ : K[X] × K[X]) (g : _ → ℤ),
        deltaOne δ (deltaList ds_other g) = deltaList ds_other (deltaOne δ g) := fun δ g => by
      have h1' := deltaList_comm_head δ ds_other g
      rw [deltaList_append, deltaList_cons] at h1'; simpa [deltaList] using h1'
    simp only [deltaList_cons, deltaList_nil]; rw [hstep δ₁, hstep δ₂, hstep δ₃]
  have hP_ind : ∀ P ∈ irredSuppK B, ∀ y,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃])
          (chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P) y =
        if ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
            ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
              (y + bitShiftSum ds_other ε)) + u) then 1 else 0 := by
    intro P hP y
    have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
    have hPm : P.Monic := monic_of_mem_irredSuppK hP
    have hPr : Prime P := prime_of_mem_irredSuppK hP
    have hPB : P ∣ B := (dvd_iff_multK_pos hPm hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
    obtain ⟨hPX, hγ⟩ := hB_ok P hP
    rw [hcomm_list, deltaList_eq_prod_bits]
    have h3s : ∀ z, deltaList [δ₁, δ₂, δ₃]
        (chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P) z =
        if ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P) z) + u)
        then 1 else 0 := fun z =>
      lem_3step_cubic_annihilation_tdual_local_Fq hPm hIrr hPX hγ (compIsTdiv P) (compCaff P)
        (dvd_trans hPB hd1) (dvd_trans hPB hd2) (dvd_trans hPB hd3) z
    simp_rw [h3s]
    by_cases hall : ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
        ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (y + bitShiftSum ds_other ε)) + u)
    · rw [ite_eq_left hall]; exact Finset.prod_eq_one (fun ε _ => ite_eq_left (hall ε))
    · rw [ite_eq_right hall]; push Not at hall
      obtain ⟨ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero (Finset.mem_univ ε) ?_
      rw [ite_eq_right]; push Not; exact ⟨u, hu, hd⟩
  unfold chiProdK_tdual; rw [deltaList_finset_prod]
  have hprod_eq : (∏ P ∈ irredSuppK B,
      deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P) x) =
      if ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool, ∀ u ∈ compU P,
          ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
            (x + bitShiftSum ds_other ε)) + u) then 1 else 0 := by
    by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
        ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + u)
    · rw [ite_eq_left hall]
      exact Finset.prod_eq_one (fun P hP => by rw [hP_ind P hP x, ite_eq_left (hall P hP)])
    · rw [ite_eq_right hall]; push Not at hall
      obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
      refine Finset.prod_eq_zero hP ?_
      rw [hP_ind P hP x, ite_eq_right]; push Not; exact ⟨ε, u, hu, hd⟩
  rw [hprod_eq]
  by_cases hall : ∀ P ∈ irredSuppK B, ∀ ε : Fin ds_other.length → Bool,
      ∀ u ∈ compU P, ¬ (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
        (x + bitShiftSum ds_other ε)) + u)
  · rw [ite_eq_left hall, Int.cast_one, sub_self, abs_zero]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))
  · rw [ite_eq_right hall, Int.cast_zero, sub_zero, abs_one]
    push Not at hall; obtain ⟨P, hP, ε, u, hu, hd⟩ := hall
    have hnonneg : ∀ Q ∈ irredSuppK B, (0 : ℝ) ≤ ∑ e : Fin ds_other.length → Bool,
        ∑ v ∈ compU Q, if Q ∣ frobNormMapK (tdualAffineK (compγ Q) (compIsTdiv Q) (compCaff Q)
          (x + bitShiftSum ds_other e)) + v then (1 : ℝ) else 0 :=
      fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
    have h1' : (1 : ℝ) ≤ ∑ v ∈ compU P,
        if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + v then (1 : ℝ) else 0 := by
      have hle := Finset.single_le_sum
        (f := fun v => if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (x + bitShiftSum ds_other ε)) + v then (1 : ℝ) else 0)
        (fun _ _ => by split_ifs <;> norm_num) hu
      simpa [hd] using hle
    have h2' : (1 : ℝ) ≤ ∑ e : Fin ds_other.length → Bool, ∑ v ∈ compU P,
        if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
          (x + bitShiftSum ds_other e)) + v then (1 : ℝ) else 0 :=
      h1'.trans (Finset.single_le_sum
        (f := fun e => ∑ v ∈ compU P,
          if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
            (x + bitShiftSum ds_other e)) + v then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ ε))
    exact h2'.trans (Finset.single_le_sum hnonneg hP)

/-- Single-bin `L¹` vaporization bound for `chiProdK_tdual` over `subBoxK α β x₀`. -/
theorem lem_3step_cubic_annihilation_tdual_l1_Fq {α β L : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X])
    (compγ : K[X] → K) (compIsTdiv : K[X] → Bool) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {B : K[X]} (hBm : B.Monic) (hBd : B.natDegree ≤ α + β)
    (hB_ok : ∀ P ∈ irredSuppK B, P ≠ Polynomial.X ∧ compγ P ≠ 0)
    (hU : ∀ P ∈ irredSuppK B, (compU P).card ≤ L)
    (ds_other : List (K[X] × K[X])) {δ₁ δ₂ δ₃ : K[X] × K[X]}
    (h1 : δ₁ ∈ frobNormSubspaceK α β B) (h2 : δ₂ ∈ frobNormSubspaceK α β B)
    (h3 : δ₃ ∈ frobNormSubspaceK α β B) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
          (chiProdK_tdual compγ compIsTdiv compCaff compM compU B) x : ℝ)| ≤
        (2 : ℝ) ^ ds_other.length * (L : ℝ) *
          ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have hd1 : B ∣ frobNormMapK δ₁ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h1).2
  have hd2 : B ∣ frobNormMapK δ₂ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h2).2
  have hd3 : B ∣ frobNormMapK δ₃ := ((mem_frobNormSubspaceK_iff hbal hBm hBd _).mp h3).2
  have hpt := fun x =>
    lem_3step_pointwise_bound_tdual_Fq compγ compIsTdiv compCaff compM compU hBm hB_ok
      ds_other hd1 hd2 hd3 x
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hsum_le : (∑ x ∈ subBoxK α β x₀,
      |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
        (chiProdK_tdual compγ compIsTdiv compCaff compM compU B) x : ℝ)|) ≤
      ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) := by
    calc _ ≤ ∑ x ∈ subBoxK α β x₀, ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool,
            ∑ u ∈ compU P, if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
              (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = ∑ P ∈ irredSuppK B, ∑ ε : Fin ds_other.length → Bool, ∑ u ∈ compU P,
            ∑ x ∈ subBoxK α β x₀, if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
              (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun P _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun ε _ => Finset.sum_comm)
      _ ≤ ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) := by
          refine Finset.sum_le_sum (fun P hP => ?_)
          have hPr : Prime P := prime_of_mem_irredSuppK hP
          have hPm : P.Monic := monic_of_mem_irredSuppK hP
          have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
          obtain ⟨hPX, hγ⟩ := hB_ok P hP
          have hPB : P ∣ B := (dvd_iff_multK_pos hPm hPr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
          have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBd
          have hinner : ∀ (ε : Fin ds_other.length → Bool) (u : K[X]),
              (∑ x ∈ subBoxK α β x₀,
                if P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
                  (x + bitShiftSum ds_other ε)) + u then (1 : ℝ) else 0) =
              (qK K : ℝ) ^ (α + β - P.natDegree) := fun ε u => by
            have hrew : ∀ x,
                (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P)
                  (x + bitShiftSum ds_other ε)) + u) ↔
                (P ∣ frobNormMapK (tdualAffineK (compγ P) (compIsTdiv P) (compCaff P) x) +
                  (frobNormMapK (tdualLinearK (compγ P) (compIsTdiv P) (bitShiftSum ds_other ε)) + u)) :=
              fun x => by rw [tdualAffineK_add, frobNormMapK_add, add_assoc]
            simp_rw [hrew, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul, mul_one]
            exact_mod_cast card_subBoxK_filter_tdual_dvd hbal x₀ hPm hIrr hPX hPd hγ
              (compIsTdiv P) (compCaff P) _
          simp_rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
            Fintype.card_fin, Fintype.card_bool]
          push_cast
          have hUL : ((compU P).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hU P hP
          calc (2 : ℝ) ^ ds_other.length * (((compU P).card : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree))
              ≤ (2 : ℝ) ^ ds_other.length * ((L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUL (by positivity)) (by positivity)
            _ = _ := by ring
  calc (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          |(1 : ℝ) - (deltaList (ds_other ++ [δ₁, δ₂, δ₃])
            (chiProdK_tdual compγ compIsTdiv compCaff compM compU B) x : ℝ)|
      ≤ (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ P ∈ irredSuppK B, (2 : ℝ) ^ ds_other.length * (L : ℝ) * (qK K : ℝ) ^ (α + β - P.natDegree) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 : ℝ) ^ ds_other.length * (L : ℝ) *
        ∑ P ∈ irredSuppK B, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun P hP => ?_)
        have hPr : Prime P := prime_of_mem_irredSuppK hP
        have hPB : P ∣ B := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hP) hPr hBm.ne_zero).mpr
          (multK_pos_of_mem_irredSuppK hP)
        have hPd : P.natDegree ≤ α + β := le_trans (Polynomial.natDegree_le_of_dvd hPB hBm.ne_zero) hBd
        have hpow : (qK K : ℝ) ^ (α + β - P.natDegree) / (qK K : ℝ) ^ (α + β) =
            (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
          rw [_root_.zpow_neg, zpow_natCast]
          have hadd : (qK K : ℝ) ^ (α + β) =
              (qK K : ℝ) ^ (α + β - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
            rw [← pow_add, Nat.sub_add_cancel hPd]
          rw [hadd]; field_simp [hqpos.ne']
        rw [← hpow]; ring

/-- **Multi-bin `L¹` vaporization bound for `chiProdK_tdual`** over `subBoxK α β x₀`. -/
theorem lem_3step_cubic_annihilation_tdual_l1_multi_Fq {α β L t : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : K[X] × K[X])
    (compγ : K[X] → K) (compIsTdiv : K[X] → Bool) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (B : Fin t → K[X]) (hBm : ∀ r, (B r).Monic) (hBd : ∀ r, (B r).natDegree ≤ α + β)
    (hB_ok : ∀ r, ∀ P ∈ irredSuppK (B r), P ≠ Polynomial.X ∧ compγ P ≠ 0)
    (hU : ∀ r, ∀ P ∈ irredSuppK (B r), (compU P).card ≤ L)
    (ds : List (K[X] × K[X]))
    (h3 : ∀ r : Fin t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
      ds.Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
      δ₁ ∈ frobNormSubspaceK α β (B r) ∧
      δ₂ ∈ frobNormSubspaceK α β (B r) ∧
      δ₃ ∈ frobNormSubspaceK α β (B r)) :
    (1 / (qK K : ℝ) ^ (α + β)) *
      ∑ x ∈ subBoxK α β x₀,
        |(1 : ℝ) - ∏ r : Fin t,
          (deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)| ≤
        (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ r : Fin t, ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
  have habs : ∀ r : Fin t, ∀ x,
      |(deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)| ≤ 1 := by
    intro r x
    exact_mod_cast deltaList_abs_le_one ds
      (abs_chiProdK_tdual_le_one compγ compIsTdiv compCaff compM compU (B r)) x
  calc (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          |(1 : ℝ) - ∏ r : Fin t,
            (deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)|
      ≤ (1 / (qK K : ℝ) ^ (α + β)) *
        ∑ x ∈ subBoxK α β x₀,
          ∑ r : Fin t,
            |(1 : ℝ) - (deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => ?_)) (by positivity)
        exact abs_one_sub_finset_prod_le Finset.univ _ (fun r _ => habs r x)
    _ = ∑ r : Fin t, (1 / (qK K : ℝ) ^ (α + β)) *
          ∑ x ∈ subBoxK α β x₀,
            |(1 : ℝ) - (deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x : ℝ)| := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ r : Fin t, (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        obtain ⟨ds_other, δ₁, δ₂, δ₃, hperm, h1, h2, h3'⟩ := h3 r
        have hlen : ds_other.length = ds.length - 3 := by
          have := hperm.length_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
        have hdl : ∀ x, deltaList ds (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x =
            deltaList (ds_other ++ [δ₁, δ₂, δ₃])
              (chiProdK_tdual compγ compIsTdiv compCaff compM compU (B r)) x := fun x =>
          congrFun (deltaList_perm hperm _) x
        simp_rw [hdl]; rw [← hlen]
        exact lem_3step_cubic_annihilation_tdual_l1_Fq hbal x₀ compγ compIsTdiv compCaff compM compU
          (hBm r) (hBd r) (hB_ok r) (hU r) ds_other h1 h2 h3'
    _ = (2 : ℝ) ^ (ds.length - 3) * (L : ℝ) *
          ∑ r : Fin t, ∑ P ∈ irredSuppK (B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
        rw [Finset.mul_sum]

/-! ## §3. Mod-`P` Affine Bijection, Exact Walsh `L^∞` Invariance & Injective CRT Completion -/

/-- Exact affine bijection on `AdjoinRoot P × AdjoinRoot P` induced by `tdualAffineK γ isTdiv c_aff`
when `P` is monic irreducible with `P ≠ X` and `γ ≠ 0`. -/
noncomputable def tdualAffineEquivAdjoinRootK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] :
    (AdjoinRoot P × AdjoinRoot P) ≃ (AdjoinRoot P × AdjoinRoot P) :=
  let g : AdjoinRoot P := AdjoinRoot.mk P (Polynomial.C γ)
  let t : AdjoinRoot P := AdjoinRoot.mk P Polynomial.X
  let c₁ : AdjoinRoot P := AdjoinRoot.mk P c_aff.1
  let c₂ : AdjoinRoot P := AdjoinRoot.mk P c_aff.2
  have hg : g ≠ 0 := fun h0 => by
    have hd : P ∣ Polynomial.C γ := AdjoinRoot.mk_eq_zero.mp h0
    exact hIrr.not_isUnit (isUnit_of_dvd_unit hd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hγ)))
  have ht : t ≠ 0 := fun h0 => not_dvd_X_of_monic_irred_ne_X hPm hIrr hPX (AdjoinRoot.mk_eq_zero.mp h0)
  if isTdiv then
    { toFun := fun p => (g * t * p.2 + c₁, g * p.1 + c₂)
      invFun := fun q => (g⁻¹ * (q.2 + c₂), (g * t)⁻¹ * (q.1 + c₁))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc, inv_mul_cancel₀ hg, one_mul])
        (by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc,
              inv_mul_cancel₀ (mul_ne_zero hg ht), one_mul])
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hg ht), one_mul,
              add_assoc, CharTwo.add_self_eq_zero, add_zero])
        (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hg, one_mul,
              add_assoc, CharTwo.add_self_eq_zero, add_zero]) }
  else
    { toFun := fun p => (g * t * p.1 + c₁, g * t * p.2 + c₂)
      invFun := fun q => ((g * t)⁻¹ * (q.1 + c₁), (g * t)⁻¹ * (q.2 + c₂))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc,
              inv_mul_cancel₀ (mul_ne_zero hg ht), one_mul])
        (by dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, ← mul_assoc,
              inv_mul_cancel₀ (mul_ne_zero hg ht), one_mul])
      right_inv := fun ⟨a, b⟩ => Prod.ext
        (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hg ht), one_mul,
              add_assoc, CharTwo.add_self_eq_zero, add_zero])
        (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hg ht), one_mul,
              add_assoc, CharTwo.add_self_eq_zero, add_zero]) }

/-- Mod-`P` linear inverse of `tdualLinearK γ isTdiv`, given `T_inv` with `P ∣ X * T_inv - 1`. -/
noncomputable def tdualLinearInvK (γ : K) (isTdiv : Bool) (T_inv : K[X]) (y : K[X] × K[X]) : K[X] × K[X] :=
  if isTdiv then (Polynomial.C γ⁻¹ * y.2, Polynomial.C γ⁻¹ * T_inv * y.1)
  else (Polynomial.C γ⁻¹ * T_inv * y.1, Polynomial.C γ⁻¹ * T_inv * y.2)

/-- Exact mod-`P` affine bijection on `degreeLT K P.natDegree × degreeLT K P.natDegree`. -/
noncomputable def tdualAffineEquivDegreeLTK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (_hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    {T_inv : K[X]} (hTinv : P ∣ Polynomial.X * T_inv - 1) :
    (Polynomial.degreeLT K P.natDegree × Polynomial.degreeLT K P.natDegree) ≃
      (Polynomial.degreeLT K P.natDegree × Polynomial.degreeLT K P.natDegree) :=
  have hP1 : P ≠ 1 := fun h1 => hIrr.not_isUnit (h1 ▸ isUnit_one)
  have hmem : ∀ p : K[X], p %ₘ P ∈ Polynomial.degreeLT K P.natDegree := fun p => by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : p %ₘ P = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (Polynomial.natDegree_modByMonic_lt p hPm hP1)
  have hmod_self : ∀ a : Polynomial.degreeLT K P.natDegree, a.1 %ₘ P = a.1 := fun a =>
    (Polynomial.modByMonic_eq_self_iff hPm).mpr (by
      rw [Polynomial.degree_eq_natDegree hPm.ne_zero]; exact Polynomial.mem_degreeLT.mp a.2)
  have hCg : Polynomial.C γ⁻¹ * Polynomial.C γ = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ hγ, map_one]
  have hCg' : Polynomial.C γ * Polynomial.C γ⁻¹ = (1 : K[X]) := by
    rw [← map_mul, mul_inv_cancel₀ hγ, map_one]
  { toFun := fun p =>
      (⟨(tdualAffineK γ isTdiv c_aff (p.1.1, p.2.1)).1 %ₘ P, hmem _⟩,
       ⟨(tdualAffineK γ isTdiv c_aff (p.1.1, p.2.1)).2 %ₘ P, hmem _⟩)
    invFun := fun q =>
      (⟨(tdualLinearInvK γ isTdiv T_inv ((q.1.1, q.2.1) + c_aff)).1 %ₘ P, hmem _⟩,
       ⟨(tdualLinearInvK γ isTdiv T_inv ((q.1.1, q.2.1) + c_aff)).2 %ₘ P, hmem _⟩)
    left_inv := fun ⟨a, b⟩ => by
      have hd1 : P ∣ (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P -
          (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 :=
        ⟨-((tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 /ₘ P), by
          linear_combination Polynomial.modByMonic_add_div (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 P⟩
      have hd2 : P ∣ (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P -
          (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 :=
        ⟨-((tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 /ₘ P), by
          linear_combination Polynomial.modByMonic_add_div (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 P⟩
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← hmod_self a]
        apply modByMonic_eq_of_dvd_sub_K hPm
        cases isTdiv
        · simp only [tdualLinearInvK, Bool.false_eq_true, ↓reduceIte, Prod.fst_add]
          have hsub : Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ false c_aff (a.1, b.1)).1 %ₘ P + c_aff.1) - a.1 =
              Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ false c_aff (a.1, b.1)).1 %ₘ P -
                (tdualAffineK γ false c_aff (a.1, b.1)).1) +
              (Polynomial.X * T_inv - 1) * a.1 := by
            simp only [tdualAffineK, tdualLinearK_false, Prod.fst_add]
            have hcc : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
            linear_combination (Polynomial.C γ⁻¹ * T_inv) * hcc + (T_inv * Polynomial.X * a.1) * hCg
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hTinv _)
        · simp only [tdualLinearInvK, ↓reduceIte, Prod.snd_add]
          have hsub : Polynomial.C γ⁻¹ * ((tdualAffineK γ true c_aff (a.1, b.1)).2 %ₘ P + c_aff.2) - a.1 =
              Polynomial.C γ⁻¹ * ((tdualAffineK γ true c_aff (a.1, b.1)).2 %ₘ P -
                (tdualAffineK γ true c_aff (a.1, b.1)).2) := by
            simp only [tdualAffineK, tdualLinearK_true, Prod.snd_add]
            have hcc : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
            linear_combination Polynomial.C γ⁻¹ * hcc + a.1 * hCg
          rw [hsub]; exact dvd_mul_of_dvd_right hd2 _
      · conv_rhs => rw [← hmod_self b]
        apply modByMonic_eq_of_dvd_sub_K hPm
        cases isTdiv
        · simp only [tdualLinearInvK, Bool.false_eq_true, ↓reduceIte, Prod.snd_add]
          have hsub : Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ false c_aff (a.1, b.1)).2 %ₘ P + c_aff.2) - b.1 =
              Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ false c_aff (a.1, b.1)).2 %ₘ P -
                (tdualAffineK γ false c_aff (a.1, b.1)).2) +
              (Polynomial.X * T_inv - 1) * b.1 := by
            simp only [tdualAffineK, tdualLinearK_false, Prod.snd_add]
            have hcc : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
            linear_combination (Polynomial.C γ⁻¹ * T_inv) * hcc + (T_inv * Polynomial.X * b.1) * hCg
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_left hTinv _)
        · simp only [tdualLinearInvK, ↓reduceIte, Prod.fst_add]
          have hsub : Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ true c_aff (a.1, b.1)).1 %ₘ P + c_aff.1) - b.1 =
              Polynomial.C γ⁻¹ * T_inv * ((tdualAffineK γ true c_aff (a.1, b.1)).1 %ₘ P -
                (tdualAffineK γ true c_aff (a.1, b.1)).1) +
              (Polynomial.X * T_inv - 1) * b.1 := by
            simp only [tdualAffineK, tdualLinearK_true, Prod.fst_add]
            have hcc : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
            linear_combination (Polynomial.C γ⁻¹ * T_inv) * hcc + (T_inv * Polynomial.X * b.1) * hCg
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hTinv _)
    right_inv := fun ⟨a, b⟩ => by
      set y := tdualLinearInvK γ isTdiv T_inv ((a.1, b.1) + c_aff)
      have hd1 : P ∣ y.1 %ₘ P - y.1 :=
        ⟨-(y.1 /ₘ P), by linear_combination Polynomial.modByMonic_add_div y.1 P⟩
      have hd2 : P ∣ y.2 %ₘ P - y.2 :=
        ⟨-(y.2 /ₘ P), by linear_combination Polynomial.modByMonic_add_div y.2 P⟩
      apply Prod.ext <;> apply Subtype.ext <;> dsimp only
      · conv_rhs => rw [← hmod_self a]
        apply modByMonic_eq_of_dvd_sub_K hPm
        cases isTdiv
        · simp only [tdualAffineK, tdualLinearK_false, Prod.fst_add]
          have hsub : Polynomial.C γ * Polynomial.X * (y.1 %ₘ P) + c_aff.1 - a.1 =
              Polynomial.C γ * Polynomial.X * (y.1 %ₘ P - y.1) +
              (Polynomial.X * T_inv - 1) * (a.1 + c_aff.1) := by
            dsimp only [y, tdualLinearInvK]; simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_add]
            have hcc : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
            linear_combination hcc + (Polynomial.X * T_inv * (a.1 + c_aff.1)) * hCg'
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_left hTinv _)
        · simp only [tdualAffineK, tdualLinearK_true, Prod.fst_add]
          have hsub : Polynomial.C γ * Polynomial.X * (y.2 %ₘ P) + c_aff.1 - a.1 =
              Polynomial.C γ * Polynomial.X * (y.2 %ₘ P - y.2) +
              (Polynomial.X * T_inv - 1) * (a.1 + c_aff.1) := by
            dsimp only [y, tdualLinearInvK]; simp only [↓reduceIte, Prod.fst_add]
            have hcc : c_aff.1 + c_aff.1 = 0 := add_self_polyK _
            linear_combination hcc + (Polynomial.X * T_inv * (a.1 + c_aff.1)) * hCg'
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_left hTinv _)
      · conv_rhs => rw [← hmod_self b]
        apply modByMonic_eq_of_dvd_sub_K hPm
        cases isTdiv
        · simp only [tdualAffineK, tdualLinearK_false, Prod.snd_add]
          have hsub : Polynomial.C γ * Polynomial.X * (y.2 %ₘ P) + c_aff.2 - b.1 =
              Polynomial.C γ * Polynomial.X * (y.2 %ₘ P - y.2) +
              (Polynomial.X * T_inv - 1) * (b.1 + c_aff.2) := by
            dsimp only [y, tdualLinearInvK]; simp only [Bool.false_eq_true, ↓reduceIte, Prod.snd_add]
            have hcc : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
            linear_combination hcc + (Polynomial.X * T_inv * (b.1 + c_aff.2)) * hCg'
          rw [hsub]; exact dvd_add (dvd_mul_of_dvd_right hd2 _) (dvd_mul_of_dvd_left hTinv _)
        · simp only [tdualAffineK, tdualLinearK_true, Prod.snd_add]
          have hsub : Polynomial.C γ * (y.1 %ₘ P) + c_aff.2 - b.1 =
              Polynomial.C γ * (y.1 %ₘ P - y.1) := by
            dsimp only [y, tdualLinearInvK]; simp only [↓reduceIte, Prod.snd_add]
            have hcc : c_aff.2 + c_aff.2 = 0 := add_self_polyK _
            linear_combination hcc + (b.1 + c_aff.2) * hCg'
          rw [hsub]; exact dvd_mul_of_dvd_right hd1 _ }

/-- **Exact Walsh transform invariance under T-dual affine pullback**:
for any `P`-periodic `g` (`P` monic irreducible, `P ≠ X`, `γ ≠ 0`),
`localWalshK P (g ∘ tdualAffineK γ isTdiv c_aff) u v = resCharK P c * localWalshK P g u' v'`. -/
theorem localWalshK_comp_tdualAffineK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (g : (K[X] × K[X]) → ℤ) (hg : ∀ x, g x = g (x.1 %ₘ P, x.2 %ₘ P)) (u v : K[X]) :
    ∃ c u' v' : K[X],
      localWalshK P (fun x => g (tdualAffineK γ isTdiv c_aff x)) u v =
        resCharK P c * localWalshK P g u' v' := by
  obtain ⟨T_inv, Q_inv, hbez⟩ := isCoprime_X_of_monic_irred_ne_X hPm hIrr hPX
  have hTinv : P ∣ Polynomial.X * T_inv - 1 := ⟨-Q_inv, by linear_combination hbez⟩
  have hCg : Polynomial.C γ⁻¹ * Polynomial.C γ = (1 : K[X]) := by
    rw [← map_mul, inv_mul_cancel₀ hγ, map_one]
  set u' : K[X] := if isTdiv then v * Polynomial.C γ⁻¹ * T_inv else u * Polynomial.C γ⁻¹ * T_inv
  set v' : K[X] := if isTdiv then u * Polynomial.C γ⁻¹ else v * Polynomial.C γ⁻¹ * T_inv
  set c_phase : K[X] := u' * c_aff.1 + v' * c_aff.2
  refine ⟨c_phase, u', v', ?_⟩
  let : Fintype (Polynomial.degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
  let e := tdualAffineEquivDegreeLTK hPm hIrr hPX hγ isTdiv c_aff hTinv
  unfold localWalshK
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ (fun ⟨a, b⟩ => ?_)
  dsimp only
  have he1 : (e (a, b)).1.1 = (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P := rfl
  have he2 : (e (a, b)).2.1 = (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P := rfl
  rw [he1, he2, hg (tdualAffineK γ isTdiv c_aff (a.1, b.1))]
  have hchar : resCharK P (u * a.1 + v * b.1) =
      resCharK P c_phase *
        resCharK P (u' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P) +
          v' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P)) := by
    rw [← resCharK_add]
    refine resCharK_eq_of_dvd_sub ?_
    have hd1 : P ∣ (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 -
        (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P :=
      ⟨(tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 /ₘ P, by
        linear_combination (Polynomial.modByMonic_add_div (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 P).symm⟩
    have hd2 : P ∣ (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 -
        (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P :=
      ⟨(tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 /ₘ P, by
        linear_combination (Polynomial.modByMonic_add_div (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 P).symm⟩
    have hmain : P ∣ (u * a.1 + v * b.1) -
        (c_phase + (u' * (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 +
          v' * (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2)) := by
      cases isTdiv
      · have hcc1 : u' * c_aff.1 + u' * c_aff.1 = 0 := add_self_polyK _
        have hcc2 : v' * c_aff.2 + v' * c_aff.2 = 0 := add_self_polyK _
        have heq : (u * a.1 + v * b.1) -
            (c_phase + (u' * (tdualAffineK γ false c_aff (a.1, b.1)).1 +
              v' * (tdualAffineK γ false c_aff (a.1, b.1)).2)) =
            -(Polynomial.X * T_inv - 1) * (u * a.1 + v * b.1) := by
          dsimp only [c_phase, u', v', tdualAffineK, tdualLinearK_false]
          simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add]
          have h1 : (u * Polynomial.C γ⁻¹ * T_inv) * c_aff.1 + (u * Polynomial.C γ⁻¹ * T_inv) * c_aff.1 = 0 :=
            add_self_polyK _
          have h2 : (v * Polynomial.C γ⁻¹ * T_inv) * c_aff.2 + (v * Polynomial.C γ⁻¹ * T_inv) * c_aff.2 = 0 :=
            add_self_polyK _
          linear_combination -h1 - h2 - (u * T_inv * Polynomial.X * a.1 + v * T_inv * Polynomial.X * b.1) * hCg
        rw [heq]; exact dvd_mul_of_dvd_left (dvd_neg.mpr hTinv) _
      · have heq : (u * a.1 + v * b.1) -
            (c_phase + (u' * (tdualAffineK γ true c_aff (a.1, b.1)).1 +
              v' * (tdualAffineK γ true c_aff (a.1, b.1)).2)) =
            -(Polynomial.X * T_inv - 1) * (v * b.1) := by
          dsimp only [c_phase, u', v', tdualAffineK, tdualLinearK_true]
          simp only [↓reduceIte, Prod.fst_add, Prod.snd_add]
          have h1 : (v * Polynomial.C γ⁻¹ * T_inv) * c_aff.1 + (v * Polynomial.C γ⁻¹ * T_inv) * c_aff.1 = 0 :=
            add_self_polyK _
          have h2 : (u * Polynomial.C γ⁻¹) * c_aff.2 + (u * Polynomial.C γ⁻¹) * c_aff.2 = 0 :=
            add_self_polyK _
          linear_combination -h1 - h2 - (v * T_inv * Polynomial.X * b.1 + u * a.1) * hCg
        rw [heq]; exact dvd_mul_of_dvd_left (dvd_neg.mpr hTinv) _
    have hsplit : (u * a.1 + v * b.1) -
        (c_phase + (u' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P) +
          v' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P))) =
        ((u * a.1 + v * b.1) -
          (c_phase + (u' * (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 +
            v' * (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2))) +
        u' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 -
          (tdualAffineK γ isTdiv c_aff (a.1, b.1)).1 %ₘ P) +
        v' * ((tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 -
          (tdualAffineK γ isTdiv c_aff (a.1, b.1)).2 %ₘ P) := by ring
    rw [hsplit]
    exact dvd_add (dvd_add hmain (dvd_mul_of_dvd_right hd1 _)) (dvd_mul_of_dvd_right hd2 _)
  rw [hchar]; ring

/-- Exact Walsh magnitude invariance under `tdualAffineK`. -/
theorem abs_localWalshK_comp_tdualAffineK {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hPX : P ≠ Polynomial.X) {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (g : (K[X] × K[X]) → ℤ) (hg : ∀ x, g x = g (x.1 %ₘ P, x.2 %ₘ P)) (u v : K[X]) :
    ∃ u' v' : K[X],
      |localWalshK P (fun x => g (tdualAffineK γ isTdiv c_aff x)) u v| =
        |localWalshK P g u' v'| := by
  obtain ⟨c, u', v', h⟩ := localWalshK_comp_tdualAffineK hPm hIrr hPX hγ isTdiv c_aff g hg u v
  exact ⟨u', v', by rw [h, abs_mul, abs_resCharK, one_mul]⟩

/-- Scaling multiplier `λ_P ∈ AdjoinRoot P` for the pole coordinate under `tdualLinearK`:
`C γ * X` for Type `♯` (`isTdiv = false`) and `C γ * σ_P²` for Type `*` (`isTdiv = true`). -/
noncomputable def tdualPoleScaleK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (γ : K) (isTdiv : Bool) : AdjoinRoot P :=
  if isTdiv then AdjoinRoot.mk P (Polynomial.C γ) * (sigmaRootK P) ^ 2
  else AdjoinRoot.mk P (Polynomial.C γ) * AdjoinRoot.mk P Polynomial.X

/-- T-dual pole coordinate `poleCoordK P (tdualLinearK γ isTdiv δ)` in `AdjoinRoot P`. -/
noncomputable def tdualPoleCoordK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (γ : K) (isTdiv : Bool)
    (δ : K[X] × K[X]) : AdjoinRoot P :=
  poleCoordK P (tdualLinearK γ isTdiv δ)

omit [Fintype K] [CharP K 2] in
/-- Exact pole-coordinate scaling: `poleCoordK P (tdualLinearK γ isTdiv δ) = λ_P * poleCoordK P δ`. -/
theorem poleCoordK_tdualLinearK (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (γ : K) (isTdiv : Bool)
    (δ : K[X] × K[X]) :
    poleCoordK P (tdualLinearK γ isTdiv δ) = tdualPoleScaleK P γ isTdiv * poleCoordK P δ := by
  cases isTdiv
  · unfold poleCoordK tdualPoleScaleK
    simp only [tdualLinearK_false, Bool.false_eq_true, ↓reduceIte, map_mul]
    ring
  · unfold poleCoordK tdualPoleScaleK
    simp only [tdualLinearK_true, ↓reduceIte, map_mul, AdjoinRoot.mk_X, ← sigmaRootK_pow_four P]
    ring

omit [Fintype K] [CharP K 2] in
theorem tdualPoleCoordK_eq_mul (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (γ : K) (isTdiv : Bool)
    (δ : K[X] × K[X]) :
    tdualPoleCoordK P γ isTdiv δ = tdualPoleScaleK P γ isTdiv * poleCoordK P δ :=
  poleCoordK_tdualLinearK P γ isTdiv δ

omit [Fintype K] [CharP K 2] in
theorem tdualPoleScaleK_ne_zero {P : K[X]} (hPm : P.Monic) (hPX : P ≠ Polynomial.X)
    {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    tdualPoleScaleK P γ isTdiv ≠ 0 := by
  have hIrr : Irreducible P := Fact.out
  have hC : AdjoinRoot.mk P (Polynomial.C γ) ≠ 0 := fun h0 => by
    have hd : P ∣ Polynomial.C γ := AdjoinRoot.mk_eq_zero.mp h0
    exact hIrr.not_isUnit (isUnit_of_dvd_unit hd (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hγ)))
  have hX : AdjoinRoot.mk P Polynomial.X ≠ 0 := fun h0 =>
    not_dvd_X_of_monic_irred_ne_X hPm hIrr hPX (AdjoinRoot.mk_eq_zero.mp h0)
  have hsig2 : (sigmaRootK P) ^ 2 ≠ 0 := fun h0 => by
    have h4 : (sigmaRootK P) ^ 4 = 0 := by rw [show (sigmaRootK P) ^ 4 = ((sigmaRootK P) ^ 2) ^ 2 by ring, h0]; simp
    rw [sigmaRootK_pow_four P, ← AdjoinRoot.mk_X] at h4
    exact hX h4
  cases isTdiv
  · simpa [tdualPoleScaleK] using mul_ne_zero hC hX
  · simpa [tdualPoleScaleK] using mul_ne_zero hC hsig2

/-- **T-dual `(k+1)`-step local Walsh `L^∞` bound**: reduces directly to
`Part27a3B.abs_localWalshK_deltaList_chiMultiPK_le` via exact mod-`P` Walsh invariance. -/
theorem abs_localWalshK_deltaList_chiMultiPK_tdual_le {P M : K[X]} {U : Finset K[X]}
    (hP : P.Monic) (hIrr : Irreducible P) (hPX : P ≠ Polynomial.X)
    {γ : K} (hγ : γ ≠ 0) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M)
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X])
    (hku : P ∣ frobNormMapK δk) (hks : ¬ P ∣ δk.2)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hne : (iterSymmDiff (ds.map (tdualPoleCoordK P γ isTdiv)) (poleSetK P U)).Nonempty)
    (u v : K[X]) :
    |localWalshK P (deltaList (ds ++ [δk]) (chiMultiPK_tdual γ isTdiv c_aff M U P)) u v| ≤
      2 ^ (ds.length + 1) * (U.card : ℤ) * (qK K : ℤ) ^ P.natDegree := by
  let g : (K[X] × K[X]) → ℤ :=
    deltaList (ds.map (tdualLinearK γ isTdiv) ++ [tdualLinearK γ isTdiv δk]) (chiMultiPK M U P)
  have hpull : deltaList (ds ++ [δk]) (chiMultiPK_tdual γ isTdiv c_aff M U P) =
      fun x => g (tdualAffineK γ isTdiv c_aff x) := by
    ext x; unfold chiMultiPK_tdual
    rw [deltaList_comp_tdualAffineK]; simp [g]
  have hg_per : ∀ x : K[X] × K[X], g x = g (x.1 %ₘ P, x.2 %ₘ P) := by
    intro x; dsimp only [g]
    rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    rw [chiMultiPK_modByMonic _ _ hP, chiMultiPK_modByMonic _ _ hP ((x.1 %ₘ P, x.2 %ₘ P) + _)]
    congr 1; apply Prod.ext
    · apply modByMonic_eq_of_dvd_sub_K hP
      have hsp := Polynomial.modByMonic_add_div x.1 P
      exact ⟨x.1 /ₘ P, by
        change (x.1 + (bitShiftSum _ ε).1) - (x.1 %ₘ P + (bitShiftSum _ ε).1) = _
        linear_combination hsp.symm⟩
    · apply modByMonic_eq_of_dvd_sub_K hP
      have hsp := Polynomial.modByMonic_add_div x.2 P
      exact ⟨x.2 /ₘ P, by
        change (x.2 + (bitShiftSum _ ε).2) - (x.2 %ₘ P + (bitShiftSum _ ε).2) = _
        linear_combination hsp.symm⟩
  rw [hpull]
  obtain ⟨u', v', hweq⟩ := abs_localWalshK_comp_tdualAffineK hP hIrr hPX hγ isTdiv c_aff g hg_per u v
  rw [hweq]
  have hku' : P ∣ frobNormMapK (tdualLinearK γ isTdiv δk) :=
    (dvd_frobNormMapK_tdualLinearK_iff hP hIrr hPX hγ isTdiv δk).mpr hku
  have hks' : ¬ P ∣ (tdualLinearK γ isTdiv δk).2 := fun h =>
    hks ((dvd_snd_tdualLinearK_iff hP hIrr hPX hγ isTdiv hku).mp h)
  have hne' : (iterSymmDiff ((ds.map (tdualLinearK γ isTdiv)).map (poleCoordK P)) (poleSetK P U)).Nonempty := by
    rwa [List.map_map]
  have hb := abs_localWalshK_deltaList_chiMultiPK_le hP hIrr hP1 hP2 hUinj
    (ds.map (tdualLinearK γ isTdiv)) (tdualLinearK γ isTdiv δk) hku' hks' hne' u' v'
  simpa [g] using hb

/-- **Injective Fourier completion on `subBoxK α β x₀` modulo `Q_*`** for `chiProdK_tdual`. -/
theorem abs_subBoxK_delta_chiProdK_tdual_le {α β L : ℕ} (x₀ : K[X] × K[X])
    (compγ : K[X] → K) (compIsTdiv : K[X] → Bool) (compCaff : K[X] → K[X] × K[X])
    (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {Qstar : K[X]} (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar)
    (hQA : α ≤ Qstar.natDegree) (hQB : β ≤ Qstar.natDegree)
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X]) (hku : Qstar ∣ frobNormMapK δk)
    (hgood : ∀ P ∈ irredSuppK Qstar,
      P ≠ Polynomial.X ∧ compγ P ≠ 0 ∧
      P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).card ≤ L ∧
      (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
      ¬ (P ∣ δk.2) ∧
      ∀ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
        let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
        (iterSymmDiff (ds.map (tdualPoleCoordK P (compγ P) (compIsTdiv P)))
          (poleSetK P (compU P))).Nonempty) :
    |(∑ x ∈ subBoxK α β x₀,
        (deltaList (ds ++ [δk]) (chiProdK_tdual compγ compIsTdiv compCaff compM compU Qstar) x : ℝ))| ≤
      ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ)) ^ (irredSuppK Qstar).card * (qK K : ℝ) ^ Qstar.natDegree := by
  set S := irredSuppK Qstar
  have hS_mon : ∀ P ∈ S, P.Monic := fun _ hP => monic_of_mem_irredSuppK hP
  have hS_cop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    (irreducible_of_mem_irredSuppK hP).coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq (monic_of_mem_irredSuppK hP) (monic_of_mem_irredSuppK hQ)
        (prime_of_mem_irredSuppK hP) (prime_of_mem_irredSuppK hQ) hd))
  have hQeq : Qstar = ∏ P ∈ S, P := eq_prod_irredSuppK_of_monic_sqf hQmon hQsqf
  have hQdeg_sum : Qstar.natDegree = ∑ P ∈ S, P.natDegree := by
    conv_lhs => rw [hQeq]; exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  let χ : K[X] → (K[X] × K[X]) → ℤ := fun P x =>
    deltaList (ds ++ [δk])
      (chiMultiPK_tdual (compγ P) (compIsTdiv P) (compCaff P) (compM P) (compU P) P) x
  have hχ_per : ∀ P ∈ S, ∀ x : K[X] × K[X], χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := by
    intro P hP x; dsimp only [χ]; rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]
    refine Finset.prod_congr rfl (fun ε _ => ?_)
    have hPm := hS_mon P hP
    rw [chiMultiPK_tdual_modByMonic _ _ _ _ _ hPm,
      chiMultiPK_tdual_modByMonic _ _ _ _ _ hPm ((x.1 %ₘ P, x.2 %ₘ P) + _)]
    congr 1; apply Prod.ext
    · apply modByMonic_eq_of_dvd_sub_K hPm
      have hsp := Polynomial.modByMonic_add_div x.1 P
      exact ⟨x.1 /ₘ P, by
        change (x.1 + (bitShiftSum (ds ++ [δk]) ε).1) - (x.1 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).1) = _
        linear_combination hsp.symm⟩
    · apply modByMonic_eq_of_dvd_sub_K hPm
      have hsp := Polynomial.modByMonic_add_div x.2 P
      exact ⟨x.2 /ₘ P, by
        change (x.2 + (bitShiftSum (ds ++ [δk]) ε).2) - (x.2 %ₘ P + (bitShiftSum (ds ++ [δk]) ε).2) = _
        linear_combination hsp.symm⟩
  have hprod_eq : deltaList (ds ++ [δk])
      (chiProdK_tdual compγ compIsTdiv compCaff compM compU Qstar) = fun x => ∏ P ∈ S, χ P x :=
    funext (fun x => deltaList_finset_prod (ds ++ [δk]) S _ x)
  have hprod_per : ∀ x : K[X] × K[X],
      deltaList (ds ++ [δk]) (chiProdK_tdual compγ compIsTdiv compCaff compM compU Qstar) x =
        deltaList (ds ++ [δk]) (chiProdK_tdual compγ compIsTdiv compCaff compM compU Qstar)
          (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := by
    intro x; rw [hprod_eq]; refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPm := hS_mon P hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    have hmod : ∀ p : K[X], (p %ₘ Qstar) %ₘ P = p %ₘ P := fun p =>
      modByMonic_eq_of_dvd_sub_K hPm (dvd_trans hPQ ⟨-(p /ₘ Qstar), by
        linear_combination Polynomial.modByMonic_add_div p Qstar⟩)
    calc χ P x = χ P (x.1 %ₘ P, x.2 %ₘ P) := hχ_per P hP x
      _ = χ P ((x.1 %ₘ Qstar) %ₘ P, (x.2 %ₘ Qstar) %ₘ P) := by rw [hmod, hmod]
      _ = χ P (x.1 %ₘ Qstar, x.2 %ₘ Qstar) := (hχ_per P hP (x.1 %ₘ Qstar, x.2 %ₘ Qstar)).symm
  refine subBox_fourier_completion_K hQmon hQA hQB x₀ _ hprod_per _ (fun u v => ?_)
  rw [hprod_eq]
  have hW_crt : |(localWalshK (∏ P ∈ S, P) (fun x => ∏ P ∈ S, χ P x) u v : ℝ)| ≤
      ∏ P ∈ S, ((2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree) := by
    refine abs_localWalshK_finset_prod_le S id χ
      (fun P => (2 : ℝ) ^ (ds.length + 1) * (L : ℝ) * (qK K : ℝ) ^ P.natDegree)
      hS_mon hS_cop hχ_per (fun P hP u' v' => ?_) u v
    obtain ⟨hPX, hγ, hP1, hP2, hUL, hUinj, hnd2, hne⟩ := hgood P hP
    have hIrr := irreducible_of_mem_irredSuppK hP
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem id hP
    let : Fact (Irreducible P) := ⟨hIrr⟩
    let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have hb := abs_localWalshK_deltaList_chiMultiPK_tdual_le (hS_mon P hP) hIrr hPX hγ
      (compIsTdiv P) (compCaff P) hP1 hP2 hUinj ds δk (dvd_trans hPQ hku) hnd2 (hne hIrr) u' v'
    have hbR : |(localWalshK P (χ P) u' v' : ℝ)| ≤
        (2 : ℝ) ^ (ds.length + 1) * ((compU P).card : ℝ) * (qK K : ℝ) ^ P.natDegree := by
      exact_mod_cast hb
    exact hbR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hUL) (by positivity)) (by positivity))
  rw [← hQeq] at hW_crt
  refine hW_crt.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hQdeg_sum]

/-! ## §4. `X ∣ R` Fixed-`a₀` / `T`-Primary Compatibility & T-Dual Multi-Fibre VdC -/

/-- Reconstructed polynomial `F₁(a₀, (b, a')) = (C a₀ + X * a')² + X * b²` on a fixed-`a₀` sub-box. -/
noncomputable def tdualF1PolyK (a₀ : K) (x : K[X] × K[X]) : K[X] :=
  (Polynomial.C a₀ + Polynomial.X * x.2) ^ 2 + Polynomial.X * x.1 ^ 2

omit [Fintype K] in
theorem tdualF1PolyK_eq (a₀ : K) (x : K[X] × K[X]) :
    tdualF1PolyK a₀ x = Polynomial.C (a₀ ^ 2) + Polynomial.X * frobNormMapK x := by
  unfold tdualF1PolyK frobNormMapK
  rw [CharTwo.add_sq, map_pow]
  ring

omit [Fintype K] [CharP K 2] in
/-- Shifting `x ↦ (x.1 + R * t₁, x.2 + R * t₂)` strictly preserves `A₁(0) = a₀` and `F₁(0) = a₀²`,
so Type `*` indicators `1[X ∤ (F₁ + w)]` are constant on the entire fixed-`a₀` sub-box. -/
theorem eval_zero_tdualF1_add_smul (a₀ : K) (x : K[X] × K[X]) (R t₁ t₂ : K[X]) :
    (Polynomial.C a₀ + Polynomial.X * (x.2 + R * t₂)).eval 0 = a₀ ∧
    (tdualF1PolyK a₀ (x.1 + R * t₁, x.2 + R * t₂)).eval 0 = a₀ ^ 2 ∧
    ∀ w : K[X], (Polynomial.X ∣ tdualF1PolyK a₀ (x.1 + R * t₁, x.2 + R * t₂) + w) ↔
      (Polynomial.X ∣ tdualF1PolyK a₀ x + w) := by
  have hA : (Polynomial.C a₀ + Polynomial.X * (x.2 + R * t₂)).eval 0 = a₀ := by simp
  have hF : (tdualF1PolyK a₀ (x.1 + R * t₁, x.2 + R * t₂)).eval 0 = a₀ ^ 2 := by
    simp [tdualF1PolyK]
  have hF0 : (tdualF1PolyK a₀ x).eval 0 = a₀ ^ 2 := by simp [tdualF1PolyK]
  refine ⟨hA, hF, fun w => ?_⟩
  rw [Polynomial.X_dvd_iff, Polynomial.X_dvd_iff,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_add, Polynomial.eval_add, hF, hF0]

omit [Fintype K] [CharP K 2] in
/-- For any monic `D ∣ R` (including `T`-primary powers `X^e ∣ R` and all `P^e ∣ R`), shifting
by `R * (t₁, t₂)` leaves `tdualAffineK γ isTdiv c_aff x` invariant modulo `D`. -/
theorem tdualAffineK_modByMonic_add_smul {R D : K[X]} (hDm : D.Monic) (hDR : D ∣ R)
    (γ : K) (isTdiv : Bool) (c_aff x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    ((tdualAffineK γ isTdiv c_aff (x.1 + R * t₁, x.2 + R * t₂)).1 %ₘ D,
     (tdualAffineK γ isTdiv c_aff (x.1 + R * t₁, x.2 + R * t₂)).2 %ₘ D) =
      ((tdualAffineK γ isTdiv c_aff x).1 %ₘ D, (tdualAffineK γ isTdiv c_aff x).2 %ₘ D) := by
  rw [tdualAffineK_add_smul]
  refine Prod.ext (modByMonic_eq_of_dvd_sub_K hDm ?_) (modByMonic_eq_of_dvd_sub_K hDm ?_)
  · simp only [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hDR _
  · simp only [add_sub_cancel_left]; exact dvd_mul_of_dvd_left hDR _

omit [Fintype K] [CharP K 2] in
/-- Any `D`-periodic local factor composed with `tdualAffineK` is strictly invariant under
`subgroupRK` shifts `(x.1 + R * t₁, x.2 + R * t₂)` whenever `D ∣ R` (`D` monic). -/
theorem comp_tdualAffineK_inv_of_periodic_of_dvd {R D : K[X]} (hDm : D.Monic) (hDR : D ∣ R)
    (γ : K) (isTdiv : Bool) (c_aff : K[X] × K[X])
    (f : (K[X] × K[X]) → ℤ) (hf : ∀ y, f y = f (y.1 %ₘ D, y.2 %ₘ D))
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    f (tdualAffineK γ isTdiv c_aff (x.1 + R * t₁, x.2 + R * t₂)) =
      f (tdualAffineK γ isTdiv c_aff x) := by
  rw [hf, tdualAffineK_modByMonic_add_smul hDm hDR, ← hf]

/-- T-dual multi-fibre van der Corput splitting data over `K[X]`.
Mirrors `Part27b1.FibreSplitDataK`, with per-prime T-dual pullback parameters
`(compγ P, compIsTdiv P, compCaff P)` and forced `X ∣ R` absorption (`hXR`, `hcopRB`, `hcopRQ`). -/
structure TDualFibreSplitDataK (K : Type*) [Field K] [Fintype K] [CharP K 2] where
  α : ℕ
  β : ℕ
  hbal : α = β ∨ α = β + 1
  x₀ : K[X] × K[X]
  L : ℕ
  t : ℕ
  j₀ : ℕ
  R : K[X]
  B : Fin t → K[X]
  Qstar : K[X]
  fR : (K[X] × K[X]) → ℤ
  compγ : K[X] → K
  compIsTdiv : K[X] → Bool
  compCaff : K[X] → K[X] × K[X]
  compM : K[X] → K[X]
  compU : K[X] → Finset K[X]
  hRm : R.Monic
  hXR : Polynomial.X ∣ R
  hRdegA : R.natDegree ≤ α
  hRdegB : R.natDegree ≤ β
  hfR_abs : ∀ x, |fR x| ≤ 1
  hfR_inv : ∀ x t₁ t₂, fR (x.1 + R * t₁, x.2 + R * t₂) = fR x
  hBm : ∀ r, (B r).Monic
  hBdeg : ∀ r, (B r).natDegree + j₀ ≤ α + β
  hcopRB : ∀ r, IsCoprime R (B r)
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQdegA : α ≤ Qstar.natDegree
  hQdegB : β ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < α + β
  hQdeg1 : 1 ≤ Qstar.natDegree
  hcopRQ : IsCoprime R Qstar
  hcopBQ : ∀ r, IsCoprime (B r) Qstar
  hQ_γ : ∀ P ∈ irredSuppK Qstar, compγ P ≠ 0
  hB_γ : ∀ r, ∀ P ∈ irredSuppK (B r), compγ P ≠ 0
  hQ_good : ∀ P ∈ irredSuppK Qstar,
    P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ j₀ < P.natDegree ∧
    (compU P).Nonempty ∧ (compU P).card ≤ L ∧
    (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
  hB_U : ∀ r, ∀ P ∈ irredSuppK (B r), (compU P).card ≤ L

namespace TDualFibreSplitDataK

def mBox (data : TDualFibreSplitDataK K) : ℕ := data.α + data.β
def kSteps (data : TDualFibreSplitDataK K) : ℕ := 3 * data.t + 1
noncomputable def omegaStar (data : TDualFibreSplitDataK K) : ℕ := (irredSuppK data.Qstar).card

noncomputable def E_ind (data : TDualFibreSplitDataK K) : ℝ :=
  (2 : ℝ) ^ (data.kSteps - 3) * (data.L : ℝ) *
    ∑ r : Fin data.t, ∑ P ∈ irredSuppK (data.B r), (qK K : ℝ) ^ (-(P.natDegree : ℤ))

noncomputable def diagTerm (data : TDualFibreSplitDataK K) : ℝ :=
  (qK K : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))

noncomputable def divTerm (data : TDualFibreSplitDataK K) : ℝ :=
  (data.omegaStar : ℝ) * (qK K : ℝ) ^ (-(data.j₀ : ℤ))

noncomputable def maxBinInv (data : TDualFibreSplitDataK K) : ℝ :=
  (Finset.univ : Finset (Fin data.t)).fold max (0 : ℝ)
    (fun r => (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)))

noncomputable def stabTerm (data : TDualFibreSplitDataK K) : ℝ :=
  (data.omegaStar : ℝ) * (2 : ℝ) ^ data.kSteps * (data.L : ℝ) *
    ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
      (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) +
      data.maxBinInv)

noncomputable def walshTerm (data : TDualFibreSplitDataK K) : ℝ :=
  ((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ data.omegaStar *
    (qK K : ℝ) ^ (-(data.mBox - data.Qstar.natDegree : ℤ))

theorem le_maxBinInv (data : TDualFibreSplitDataK K) (r : Fin data.t) :
    (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) ≤ data.maxBinInv := by
  unfold maxBinInv
  have h1 : ∀ s : Finset (Fin data.t), r ∈ s →
      (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) ≤
        s.fold max (0 : ℝ) (fun i => (qK K : ℝ) ^ (-(data.mBox - (data.B i).natDegree : ℤ))) := by
    intro s hs; induction s using Finset.induction_on with
    | empty => exact absurd hs (Finset.notMem_empty r)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | hsr
      · exact le_max_left _ _
      · exact (ih hsr).trans (le_max_right _ _)
  exact h1 Finset.univ (Finset.mem_univ r)

theorem maxBinInv_nonneg (data : TDualFibreSplitDataK K) : 0 ≤ data.maxBinInv := by
  unfold maxBinInv
  have h1 : ∀ s : Finset (Fin data.t),
      (0 : ℝ) ≤ s.fold max (0 : ℝ) (fun i => (qK K : ℝ) ^ (-(data.mBox - (data.B i).natDegree : ℤ))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
  exact h1 Finset.univ

theorem ne_X_of_mem_Qstar (data : TDualFibreSplitDataK K) {P : K[X]}
    (hP : P ∈ irredSuppK data.Qstar) : P ≠ Polynomial.X :=
  ne_X_of_mem_irredSuppK_of_X_dvd_coprime data.hXR data.hcopRQ data.hQmon hP

theorem ne_X_of_mem_B (data : TDualFibreSplitDataK K) (r : Fin data.t) {P : K[X]}
    (hP : P ∈ irredSuppK (data.B r)) : P ≠ Polynomial.X :=
  ne_X_of_mem_irredSuppK_of_X_dvd_coprime data.hXR (data.hcopRB r) (data.hBm r) hP

end TDualFibreSplitDataK

/-- The T-dual sub-box sum `S_sub` over `subBoxK data.α data.β data.x₀`. -/
noncomputable def subBoxSumK_tdual (data : TDualFibreSplitDataK K) : ℤ :=
  ∑ x ∈ subBoxK data.α data.β data.x₀,
    data.fR x *
      (∏ r : Fin data.t,
        chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r) x) *
      chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar x

/-- List of `3 * t` bin subgroups `Y_FN(B_0)^3 ++ ... ++ Y_FN(B_{t-1})^3`. -/
noncomputable def binSubgroupListK_tdual (data : TDualFibreSplitDataK K) :
    List (AddSubgroup (GBoxK K data.α data.β)) :=
  (List.finRange data.t).flatMap (fun r =>
    [subgroupFNK data.α data.β (data.B r),
     subgroupFNK data.α data.β (data.B r),
     subgroupFNK data.α data.β (data.B r)])

private theorem binSubgroupListK_tdual_length (data : TDualFibreSplitDataK K) :
    (binSubgroupListK_tdual data).length = 3 * data.t := by
  unfold binSubgroupListK_tdual; rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]; ring

private theorem binSubgroupListK_tdual_getElem (data : TDualFibreSplitDataK K)
    (r : Fin data.t) (q : Fin 3) :
    (binSubgroupListK_tdual data)[3 * r.1 + q.1]'(by rw [binSubgroupListK_tdual_length]; omega) =
      subgroupFNK data.α data.β (data.B r) := by
  unfold binSubgroupListK_tdual
  have hgen : ∀ (l : List (Fin data.t)) (f : Fin data.t → AddSubgroup (GBoxK K data.α data.β))
      (i : ℕ) (hi : i < l.length) (q : ℕ) (hq : q < 3),
      (l.flatMap (fun a => [f a, f a, f a]))[3 * i + q]'(by
        rw [List.length_flatMap]; simp only [List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul]; omega) = f l[i] := by
    intro l f; induction l with
    | nil => intro i hi; simp at hi
    | cons a l ih =>
      intro i hi q hq; cases i with
      | zero =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, mul_zero, zero_add]
        interval_cases q <;> rfl
      | succ i' =>
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        have hidx : 3 * (i' + 1) + q = (3 * i' + q) + 3 := by omega
        simpa [hidx] using ih i' (by simp at hi; omega) q hq
  simpa using hgen (List.finRange data.t) (fun r => subgroupFNK data.α data.β (data.B r)) r.1
    (by simp [r.2]) q.1 q.2

private theorem listProd_weight_mul_card_tdual_K {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (Ys : List (AddSubgroup G)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * ((listProd Ys).card : ℝ) = 1 := by
  rw [card_listProd]
  induction Ys with
  | nil => simp
  | cons Z Zs ih =>
    simp only [List.map_cons, List.prod_cons]
    have hZ : (0 : ℝ) < (subgroupCard Z : ℝ) := by exact_mod_cast subgroupCard_pos Z
    calc (1 / (subgroupCard Z : ℝ) * (Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod) *
          ((subgroupCard Z : ℝ) * (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod)
        = (1 / (subgroupCard Z : ℝ) * (subgroupCard Z : ℝ)) *
          ((Zs.map (fun Y => 1 / (subgroupCard Y : ℝ))).prod *
            (Zs.map (fun Y => (subgroupCard Y : ℝ))).prod) := by ring
      _ = 1 := by rw [one_div_mul_cancel hZ.ne', ih, mul_one]

private theorem vdc_bin_vaporization_pt_tdual_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)]
    {ds : List (GBoxK K data.α data.β)}
    (hds : ds ∈ listProd (subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data)) :
    let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
      (((∏ r : Fin data.t,
          chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)
            (data.x₀ + gboxValK g)) *
        chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar
          (data.x₀ + gboxValK g) : ℤ) : ℝ)
    |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) / (qK K : ℝ) ^ data.mBox| ≤
      data.E_ind +
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| := by
  intro fBQ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
  let fB : (K[X] × K[X]) → ℤ := fun x =>
    ∏ r : Fin data.t, chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r) x
  let fQ : (K[X] × K[X]) → ℤ :=
    chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar
  have hdl_shift : ∀ (l : List (GBoxK K data.α data.β)) (h : (K[X] × K[X]) → ℤ) (g : GBoxK K data.α data.β),
      deltaListR l (fun u => (h (data.x₀ + gboxValK u) : ℝ)) g =
        (deltaList (l.map gboxValK) h (data.x₀ + gboxValK g) : ℝ) := by
    intro l; induction l with
    | nil => intro _ _; rfl
    | cons d l ih =>
      intro h g; simp only [List.map_cons, deltaListR, deltaList_cons]
      have h1 : deltaOneR d (fun u => (h (data.x₀ + gboxValK u) : ℝ)) =
          fun u => (deltaOne (gboxValK d) h (data.x₀ + gboxValK u) : ℝ) := by
        ext u; dsimp only [deltaOneR, deltaOne]; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
      rw [h1]; exact ih (deltaOne (gboxValK d) h) g
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; unfold subBoxK
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hfBQ_eq : (∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) =
      ∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ) := by
    have h1 : ∀ g, deltaListR ds fBQ g =
        (deltaList (ds.map gboxValK) fB (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK) fQ (data.x₀ + gboxValK g) : ℝ) := fun g => by
      change deltaListR ds (fun u => ((fB (data.x₀ + gboxValK u) * fQ (data.x₀ + gboxValK u) : ℤ) : ℝ)) g = _
      rw [hdl_shift ds (fun x => fB x * fQ x) g, deltaList_mul]; push_cast; rfl
    simp_rw [h1]
    exact hsum_box (fun x => (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ))
  rw [hfBQ_eq]
  have hdiff_le : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
      (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| ≤
      (qK K : ℝ) ^ data.mBox * data.E_ind := by
    rw [← Finset.sum_sub_distrib]
    have hQ1 : ∀ x, |(deltaList (ds.map gboxValK) fQ x : ℝ)| ≤ 1 := fun x => by
      exact_mod_cast deltaList_abs_le_one (ds.map gboxValK)
        (abs_chiProdK_tdual_le_one data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x
    have htri : |∑ x ∈ subBoxK data.α data.β data.x₀,
        ((deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ) -
          (deltaList (ds.map gboxValK) fQ x : ℝ))| ≤
        ∑ x ∈ subBoxK data.α data.β data.x₀,
          |(1 : ℝ) - ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
      have hfB_prod : (deltaList (ds.map gboxValK) fB x : ℝ) =
          ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ) := by
        unfold fB; rw [deltaList_finset_prod]; push_cast; rfl
      rw [hfB_prod, show (∏ r : Fin data.t,
          (deltaList (ds.map gboxValK)
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
          (deltaList (ds.map gboxValK) fQ x : ℝ) - (deltaList (ds.map gboxValK) fQ x : ℝ) =
          -((1 : ℝ) - ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
            (deltaList (ds.map gboxValK) fQ x : ℝ) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hQ1 x) (abs_nonneg _)).trans_eq (mul_one _)
    have hlen_ds : ds.length = data.kSteps := by
      rw [mem_listProd_length hds]; simp [Ys, binSubgroupListK_tdual_length, TDualFibreSplitDataK.kSteps]
    have h3 : ∀ r : Fin data.t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
        (ds.map gboxValK).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
        δ₁ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₂ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₃ ∈ frobNormSubspaceK data.α data.β (data.B r) := by
      intro r
      have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupListK_tdual_length]
      have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
      have hmem_fn : ∀ q : Fin 3, gboxValK (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
          frobNormSubspaceK data.α data.β (data.B r) := fun q => by
        have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
        have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFNK data.α data.β (data.B r) := by
          simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using
            binSubgroupListK_tdual_getElem data r q
        rw [hYg] at hg
        exact (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) (by have := data.hBdeg r; omega) _).mpr
          ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hg⟩
      set L := ds.map gboxValK
      have hLlen : L.length = 3 * data.t + 1 := by simp [L, hlen_ds, TDualFibreSplitDataK.kSteps]
      set i0 := 1 + 3 * r.1; set pre := L.take i0; set suf := L.drop (i0 + 3)
      have hsplit : L = pre ++ [L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega)] ++ suf := by
        have h0 := (List.take_append_drop i0 L).symm
        have h1 := List.drop_eq_getElem_cons (i := i0) (l := L) (by omega)
        have h2 := List.drop_eq_getElem_cons (i := i0 + 1) (l := L) (by omega)
        have h3' := List.drop_eq_getElem_cons (i := i0 + 2) (l := L) (by omega)
        rw [h3'] at h2; rw [h2] at h1; rw [h1] at h0
        simp only [pre, suf, List.append_assoc] at h0 ⊢; exact h0
      refine ⟨pre ++ suf, L[i0]'(by omega), L[i0 + 1]'(by omega), L[i0 + 2]'(by omega), ?_,
        by simpa [L, i0] using hmem_fn ⟨0, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨1, by omega⟩,
        by simpa [L, i0, add_assoc] using hmem_fn ⟨2, by omega⟩⟩
      conv_lhs => rw [hsplit, List.append_assoc]
      rw [List.append_assoc]; exact List.Perm.append_left pre List.perm_append_comm
    have hl1 := lem_3step_cubic_annihilation_tdual_l1_multi_Fq data.hbal data.x₀
      data.compγ data.compIsTdiv data.compCaff data.compM data.compU
      data.B data.hBm (fun r => by have := data.hBdeg r; omega)
      (fun r P hP => ⟨data.ne_X_of_mem_B r hP, data.hB_γ r P hP⟩)
      data.hB_U (ds.map gboxValK) h3
    rw [List.length_map, hlen_ds] at hl1
    have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    have hmul_l1 : (∑ x ∈ subBoxK data.α data.β data.x₀,
        |(1 : ℝ) - ∏ r : Fin data.t,
          (deltaList (ds.map gboxValK)
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)|) ≤
        (qK K : ℝ) ^ data.mBox * data.E_ind := by
      have := mul_le_mul_of_nonneg_left hl1 hqm_pos.le
      change _ ≤ (qK K : ℝ) ^ data.mBox * _ at this
      have hcancel : (qK K : ℝ) ^ data.mBox * (1 / (qK K : ℝ) ^ (data.α + data.β)) = 1 := by
        unfold TDualFibreSplitDataK.mBox; field_simp [hqpos.ne']
      rw [← mul_assoc, hcancel, one_mul] at this; exact this
    exact htri.trans hmul_l1
  have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
  calc |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox|
      ≤ |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
          (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| / (qK K : ℝ) ^ data.mBox +
        |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
        rw [abs_div, abs_div, abs_of_pos hqm_pos, ← add_div]
        have htri_top :
            |∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)| ≤
              |(∑ x ∈ subBoxK data.α data.β data.x₀,
                  (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
                (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))| +
              |∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)| := by
          simpa using abs_add_le
            ((∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQ x : ℝ)) -
              ∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))
            (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ))
        exact div_le_div_of_nonneg_right htri_top hqm_pos.le
    _ ≤ data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQ x : ℝ)) / (qK K : ℝ) ^ data.mBox| :=
        add_le_add (by rw [div_le_iff₀ hqm_pos, mul_comm]; exact hdiff_le) (le_refl _)

private theorem vdc_phase_vaporization_step_tdual_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    (|(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK TDualFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hk_eq : (binSubgroupListK_tdual data).length + 1 = data.kSteps := by
    rw [binSubgroupListK_tdual_length]; rfl
  let gR : GBoxK K data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxValK g) : ℝ)
  let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
    (((∏ r : Fin data.t,
        chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)
          (data.x₀ + gboxValK g)) *
      chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar
        (data.x₀ + gboxValK g) : ℤ) : ℝ)
  have hsum_eq : (subBoxSumK_tdual data : ℝ) = ∑ g : GBoxK K data.α data.β, gR g * fBQ g := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxSumK_tdual subBoxK; rw [Finset.sum_image]
    · push_cast; refine Finset.sum_congr rfl (fun g _ => ?_)
      have hadd : (data.x₀.1 + g.1.1, data.x₀.2 + g.2.1) = data.x₀ + gboxValK g := rfl
      rw [hadd]; dsimp only [gR, fBQ]; push_cast; ring
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hgR_inv : ∀ g y, y ∈ subgroupRK data.α data.β data.R → gR (g + y) = gR g := by
    intro g y ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩; dsimp only [gR]; congr 1
    have hxy : data.x₀ + gboxValK (g + y) =
        ((data.x₀ + gboxValK g).1 + data.R * t₁, (data.x₀ + gboxValK g).2 + data.R * t₂) := by
      ext <;> simp [gboxValK, ht₁, ht₂, add_assoc]
    rw [hxy, data.hfR_inv]
  have hCS := weightedIteratedSubgroupCS (subgroupRK data.α data.β data.R) (binSubgroupListK_tdual data)
    gR fBQ (fun g => by dsimp only [gR]; exact_mod_cast data.hfR_abs _) hgR_inv
  rw [← hsum_eq, hGcard, hk_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.mBox)] at hCS
  have hprod_one := listProd_weight_mul_card_tdual_K Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  calc (|(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind +
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox|) :=
        hCS.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun ds hds => vdc_bin_vaporization_pt_tdual_K data hds)) hprod_nn)
    _ = data.E_ind + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1; rw [← mul_assoc, hprod_one, one_mul]

private theorem vdc_div_prob_bound_tdual_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let YQ := subgroupFNK data.α data.β data.Qstar
    (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ),
        if δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2 then (1 : ℝ) else 0) ≤
      data.divTerm := by
  intro YQ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hYQ_card : (subgroupCard YQ : ℝ) = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    exact_mod_cast card_subgroupFNK data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hsum_le : (∑ δk ∈ Finset.univ.filter (· ∈ YQ),
      if δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2 then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar,
        (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) := by
    calc _ ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ), ∑ P ∈ irredSuppK data.Qstar,
              if δk ≠ 0 ∧ P ∣ (gboxValK δk).2 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum (fun δk _ => ?_)
          by_cases h : δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
          · rw [ite_eq_left h]; obtain ⟨h0, P, hP, hPd⟩ := h
            simpa [h0, hPd] using Finset.single_le_sum
              (f := fun Q => if δk ≠ 0 ∧ Q ∣ (gboxValK δk).2 then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hP
          · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      _ = ∑ P ∈ irredSuppK data.Qstar,
            (((Finset.univ.filter (· ∈ YQ)).filter (fun δk => δk ≠ 0 ∧ P ∣ (gboxValK δk).2)).card : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun _ _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ _ := by
          refine Finset.sum_le_sum (fun P _ => ?_)
          exact_mod_cast Finset.card_le_card_of_injOn gboxValK (fun δk hδk => by
            have hm := Finset.mem_filter.mp hδk
            have hQmem : gboxValK δk ∈ frobNormSubspaceK data.α data.β data.Qstar :=
              (mem_frobNormSubspaceK_iff data.hbal data.hQmon (le_of_lt data.hQdeg_lt) _).mpr
                ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, (Finset.mem_filter.mp hm.1).2⟩
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨hQmem, fun h0 => hm.2.1 (gboxValK_injective h0), hm.2.2⟩))
            (fun _ _ _ _ h => gboxValK_injective h)
  calc _ ≤ (1 / (subgroupCard YQ : ℝ)) * ∑ P ∈ irredSuppK data.Qstar,
            (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ ∑ P ∈ irredSuppK data.Qstar, (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun P hP => ?_)
        have hcard := card_frobNormK_dvd_snd_le (α := data.α) (β := data.β) data.hQmon data.hQsqf hP
        have hcardR : (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) *
            (qK K : ℝ) ^ P.natDegree ≤ (subgroupCard YQ : ℝ) := by rw [hYQ_card]; exact_mod_cast hcard
        have hpow_le : (qK K : ℝ) ^ data.j₀ ≤ (qK K : ℝ) ^ P.natDegree :=
          pow_le_pow_right₀ hqge1 (le_of_lt (data.hQ_good P hP).2.2.1)
        rw [_root_.zpow_neg, zpow_natCast, one_div, inv_mul_le_iff₀ hYQpos, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.j₀)]
        exact (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)).trans hcardR
    _ = data.divTerm := by rw [Finset.sum_const, nsmul_eq_mul]; rfl

private def isStabDegAtK_tdual (data : TDualFibreSplitDataK K)
    (ds : List (GBoxK K data.α data.β)) : Prop :=
  ∃ P ∈ irredSuppK data.Qstar, ∃ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    iterSymmDiff ((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
      (poleSetK P (data.compU P)) = ∅

private def isBadStabStepK_tdual (data : TDualFibreSplitDataK K) (P : K[X])
    (pre : List (GBoxK K data.α data.β)) (y : GBoxK K data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    let Sprev := iterSymmDiff
      ((pre.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
      (poleSetK P (data.compU P))
    Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev

/-- Exact stabilizer fiber count for `tdualPoleCoordK` on `Y_0(R)` and `Y_FN(B_r)`:
divides by `λ_P = tdualPoleScaleK P γ isTdiv ≠ 0` and applies `card_rSubspaceK_congr_le` /
`card_frobNormK_congr_le`. -/
theorem vdc_stab_fiber_bound_tdual_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)]
    {P : K[X]} (hP : P ∈ irredSuppK data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : Fin (subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data).length)
    (t : AdjoinRoot P) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter
        (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card : ℝ) ≤
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hPr := prime_of_mem_irredSuppK hP
  have hPm := monic_of_mem_irredSuppK hP
  have hPX : P ≠ Polynomial.X := data.ne_X_of_mem_Qstar hP
  have hγ : data.compγ P ≠ 0 := data.hQ_γ P hP
  have hPQ : P ∣ data.Qstar := (dvd_iff_multK_pos hPm hPr data.hQmon.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  set lam : AdjoinRoot P := tdualPoleScaleK P (data.compγ P) (data.compIsTdiv P)
  have hlam : lam ≠ 0 := tdualPoleScaleK_ne_zero hPm hPX hγ (data.compIsTdiv P)
  obtain ⟨tpoly, htpoly⟩ := AdjoinRoot.mk_surjective (lam⁻¹ * t)
  have hdvd_of_eq : ∀ y : GBoxK K data.α data.β,
      tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t →
      P ∣ frobNormMapK (gboxValK y) - tpoly ^ 2 := fun y heq => by
    have hpc : poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly := by
      rw [htpoly, ← heq, tdualPoleCoordK_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlam, one_mul]
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoordK_sq P (gboxValK y), hpc, sub_self]
  have hqP_le : (qK K : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (qK K : ℝ) ^ (-(data.j₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hPj0)
  rcases j with ⟨jval, hjlt⟩
  cases jval with
  | zero =>
    have hcprRP : IsCoprime data.R P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopRQ; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hcardY : (subgroupCard (Ys[0]) : ℝ) = (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      exact_mod_cast card_subgroupRK data.hRm data.hRdegA data.hRdegB
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card ≤
        qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card ≤
          ((rSubspaceK data.α data.β data.R).filter (fun δ => P ∣ frobNormMapK δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxValK (fun y hy => ?_) (fun _ _ _ _ h => gboxValK_injective h)
        have hm := Finset.mem_filter.mp hy; obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp hm.1).2
        have ham : a ∈ Polynomial.degreeLT K (data.α - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases ha0 : a = 0
          · rw [ha0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.1.2
            rw [ha, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero ha0),
              Polynomial.natDegree_mul data.hRm.ne_zero ha0] at hlt
            have hnat : data.R.natDegree + a.natDegree < data.α := WithBot.coe_lt_coe.mp hlt
            rw [Polynomial.degree_eq_natDegree ha0]; exact_mod_cast (show a.natDegree < data.α - data.R.natDegree by omega)
        have hbm : b ∈ Polynomial.degreeLT K (data.β - data.R.natDegree) := by
          rw [Polynomial.mem_degreeLT]; by_cases hb0 : b = 0
          · rw [hb0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp y.2.2
            rw [hb, Polynomial.degree_eq_natDegree (mul_ne_zero data.hRm.ne_zero hb0),
              Polynomial.natDegree_mul data.hRm.ne_zero hb0] at hlt
            have hnat : data.R.natDegree + b.natDegree < data.β := WithBot.coe_lt_coe.mp hlt
            rw [Polynomial.degree_eq_natDegree hb0]; exact_mod_cast (show b.natDegree < data.β - data.R.natDegree by omega)
        let : Fintype (Polynomial.degreeLT K (data.α - data.R.natDegree)) := fintypeDegreeLTK K _
        let : Fintype (Polynomial.degreeLT K (data.β - data.R.natDegree)) := fintypeDegreeLTK K _
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨(⟨a, ham⟩, ⟨b, hbm⟩), Finset.mem_univ _, Prod.ext ha.symm hb.symm⟩,
            hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_rSubspaceK_congr_le data.hbal data.hRm hPm hcprRP data.hRdegA data.hRdegB tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - 2 * data.R.natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card : ℝ) ≤
          ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by
        exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) = 1 := by
      have hsub : (-(↑data.mBox - 2 * ↑data.R.natDegree : ℤ)) = -((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ) := by
        have := data.hRdegA; have := data.hRdegB; unfold TDualFibreSplitDataK.mBox; omega
      rw [hsub, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      rw [_root_.zpow_neg, zpow_natCast]; ring
    have hmb_nn := data.maxBinInv_nonneg
    nlinarith [hqP_le, h1eq, hdiv_eq,
      show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) by positivity]
  | succ j' =>
    have hj'lt : j' < 3 * data.t := by
      have hlen : (subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data).length = 3 * data.t + 1 := by
        simp [binSubgroupListK_tdual_length]
      omega
    set r : Fin data.t := ⟨j' / 3, by omega⟩; set q : Fin 3 := ⟨j' % 3, Nat.mod_lt _ (by decide)⟩
    have hYeq : Ys[j' + 1] = subgroupFNK data.α data.β (data.B r) := by
      have hidx : 3 * r.1 + q.1 = j' := Nat.div_add_mod j' 3
      simpa [Ys, hidx] using binSubgroupListK_tdual_getElem data r q
    have hBd : (data.B r).natDegree ≤ data.mBox := by have := data.hBdeg r; unfold TDualFibreSplitDataK.mBox; omega
    have hcardY : (subgroupCard (Ys[j' + 1]) : ℝ) = (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      rw [hYeq]; exact_mod_cast card_subgroupFNK data.hbal (data.hBm r) hBd
    have hcprBP : IsCoprime (data.B r) P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopBQ r; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card ≤
        qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card ≤
          ((frobNormSubspaceK data.α data.β (data.B r)).filter (fun δ => P ∣ frobNormMapK δ - tpoly ^ 2)).card := by
        refine Finset.card_le_card_of_injOn gboxValK (fun y hy => ?_) (fun _ _ _ _ h => gboxValK_injective h)
        have hm := Finset.mem_filter.mp hy
        have hBmem : y ∈ subgroupFNK data.α data.β (data.B r) := by rw [← hYeq]; exact (Finset.mem_filter.mp hm.1).2
        have hfmem : gboxValK y ∈ frobNormSubspaceK data.α data.β (data.B r) :=
          (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) hBd _).mpr
            ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hBmem⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hfmem, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_frobNormK_congr_le data.hbal (data.hBm r) hPm hcprBP hBd tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - (data.B r).natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card : ℝ) ≤
          ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by
        exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - (data.B r).natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) = 1 := by
      have hsub : (-(↑data.mBox - ↑(data.B r).natDegree : ℤ)) = -((data.mBox - (data.B r).natDegree : ℕ) : ℤ) := by omega
      rw [hsub, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      rw [_root_.zpow_neg, zpow_natCast]; ring
    have hle_max := data.le_maxBinInv r
    have hRnn : (0 : ℝ) ≤ (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) := zpow_nonneg hqpos.le _
    nlinarith [hqP_le, h1eq, hdiv_eq, hle_max, hRnn,
      show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) by positivity]

private theorem vdc_stab_single_step_bound_tdual_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)]
    {P : K[X]} (hP : P ∈ irredSuppK data.Qstar)
    (j : Fin (subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data).length)
    (pre : List (GBoxK K data.α data.β)) (hpre : pre.length = j.1) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => isBadStabStepK_tdual data P pre y)).card : ℝ) ≤
      (2 : ℝ) ^ j.1 * (data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
          (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
        (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
  let : Fact (Irreducible P) := ⟨hIrr⟩
  let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  set Yj : Finset (GBoxK K data.α data.β) := Finset.univ.filter (· ∈ Ys[j.1])
  set Sprev := iterSymmDiff
    ((pre.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
    (poleSetK P (data.compU P))
  refine (Nat.cast_le.mpr (Finset.card_le_card (fun y hy => by
    have hm := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hm.1, hm.2 hIrr⟩))).trans ?_
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  by_cases hne : Sprev.Nonempty
  · have hstab_card : (poleStab Sprev).card ≤ 2 ^ j.1 * data.L := by
      calc (poleStab Sprev).card ≤ Sprev.card := card_poleStab_le hne
        _ ≤ 2 ^ ((pre.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P))).length *
              (poleSetK P (data.compU P)).card := card_iterSymmDiff_le _ _
        _ ≤ 2 ^ j.1 * data.L := by
            rw [List.length_map, List.length_map, hpre]
            exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
    have hunion : (Yj.filter (fun y =>
        Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev)).card ≤
        ∑ t ∈ poleStab Sprev,
          (Yj.filter (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card := by
      refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
      have hm := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr
        ⟨tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y), hm.2.2,
          Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
    have hsumR : ((Yj.filter (fun y =>
        Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev)).card : ℝ) ≤
        ∑ t ∈ poleStab Sprev,
          ((Yj.filter (fun y => tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) = t)).card : ℝ) :=
      (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
    set B := ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
      (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ)
    have hBnn : 0 ≤ B := mul_nonneg
      (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
      (Nat.cast_nonneg _)
    calc _ ≤ ∑ _t ∈ poleStab Sprev, B :=
          hsumR.trans (Finset.sum_le_sum (fun t _ => vdc_stab_fiber_bound_tdual_K data hP j t))
      _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ j.1 * (data.L : ℝ)) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hstab_card) hBnn
      _ = _ := by dsimp only [B]; ring
  · have hemp : Yj.filter (fun y =>
        Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (Finset.mem_filter.mp hy).2.1
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg))
      (Nat.cast_nonneg _)

private theorem listProd_union_prob_le_tdual_K {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {α : Type*} [DecidableEq α] (Ys : List (AddSubgroup G)) (S : Finset α)
    (FullBad : List G → Prop) (StepBad : α → List G → G → Prop) (bound : α → Fin Ys.length → ℝ)
    (hpt : ∀ ds ∈ listProd Ys, (if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0)
    (hstep : ∀ P ∈ S, ∀ j : Fin Ys.length, ∀ pre : List G, pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => StepBad P pre y)).card : ℝ) ≤
        bound P j * (subgroupCard (Ys[j.1]) : ℝ)) :
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j := by
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  have hunion : (∑ ds ∈ listProd Ys, if FullBad ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ S, ∑ j : Fin Ys.length,
        (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
    calc _ ≤ ∑ ds ∈ listProd Ys, ∑ P ∈ S, ∑ j : Fin Ys.length,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := Finset.sum_le_sum hpt
      _ = ∑ P ∈ S, ∑ j : Fin Ys.length, ∑ ds ∈ listProd Ys,
            if ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]))
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ P ∈ S, ∑ j : Fin Ys.length,
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) :=
        mul_le_mul_of_nonneg_left hunion hprod_nn
    _ = ∑ P ∈ S, ∑ j : Fin Ys.length, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
            (((listProd Ys).filter (fun ds => ∃ h : j.1 < ds.length, StepBad P (ds.take j.1) ds[j.1])).card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ P ∈ S, ∑ j : Fin Ys.length, bound P j :=
        Finset.sum_le_sum (fun P hP => Finset.sum_le_sum (fun j _ =>
          listProd_prefix_prob_le Ys j.1 j.2 (StepBad P) (bound P j) (hstep P hP j)))

private theorem vdc_stab_prob_bound_tdual_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStabDegAtK_tdual data ds then (1 : ℝ) else 0) ≤ data.stabTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hpt : ∀ ds ∈ listProd Ys, (if isStabDegAtK_tdual data ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, isBadStabStepK_tdual data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
    intro ds hds; by_cases hst : isStabDegAtK_tdual data ds
    · rw [ite_eq_left hst]; obtain ⟨P, hP, hIrr, hemp⟩ := hst
      let : Fact (Irreducible P) := ⟨hIrr⟩
      let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      have hUne : (poleSetK P (data.compU P)).Nonempty := Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
      obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty _ hUne hemp
      have hlen_ds : ds.length = Ys.length := mem_listProd_length hds
      have hjlt : j.1 < Ys.length := by have := j.2; simp [hlen_ds] at this; exact this
      have hj_ok : ∃ h : j.1 < ds.length, isBadStabStepK_tdual data P (ds.take j.1) ds[j.1] := by
        refine ⟨by omega, fun _ => ?_⟩
        have h1 : (((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P))).take j.1) =
            ((ds.take j.1).map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)) := by
          rw [List.map_take, List.map_take]
        have h2 : ((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))[j.1] =
            tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK ds[j.1]) := by simp
        rw [h1] at hjne hjmem; rw [h2] at hjmem; exact ⟨hjne, hjmem⟩
      have hle1 : (1 : ℝ) ≤ ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0 := by
        have hterm := Finset.single_le_sum (f := fun i : Fin Ys.length =>
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨j.1, hjlt⟩ : Fin Ys.length))
        rwa [ite_eq_left hj_ok] at hterm
      exact hle1.trans (Finset.single_le_sum (f := fun Q => ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual data Q (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hP)
    · rw [ite_eq_right hst]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hmain := listProd_union_prob_le_tdual_K Ys (irredSuppK data.Qstar)
    (isStabDegAtK_tdual data) (isBadStabStepK_tdual data)
    (fun _ j => (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))
    hpt (fun P hP j pre hpre => vdc_stab_single_step_bound_tdual_K data hP j pre hpre)
  have hgeom : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) ≤ (2 : ℝ) ^ data.kSteps := by
    have hlen : Ys.length = data.kSteps := by simp [Ys, binSubgroupListK_tdual_length, TDualFibreSplitDataK.kSteps]
    have hsum : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) = (2 : ℝ) ^ Ys.length - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun n => (2 : ℝ) ^ n)]
      have hg := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) Ys.length; linarith
    rw [hsum, hlen]; linarith
  have hnn : 0 ≤ (data.L : ℝ) * ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
      (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) :=
    mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
  have hsum_j : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) =
      (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  refine hmain.trans ?_; simp_rw [hsum_j, Finset.sum_const, nsmul_eq_mul]
  unfold TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.omegaStar
  calc _ ≤ ((irredSuppK data.Qstar).card : ℝ) * ((2 : ℝ) ^ data.kSteps * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hnn) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem vdc_final_strata_pt_tdual_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)]
    {ds : List (GBoxK K data.α data.β)}
    (hds : ds ∈ listProd (subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data))
    {δk : GBoxK K data.α data.β}
    (hδk : δk ∈ Finset.univ.filter (· ∈ subgroupFNK data.α data.β data.Qstar)) :
    let isDivDeg : GBoxK K data.α data.β → Prop := fun d =>
      d ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK d).2
    |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
      (qK K : ℝ) ^ data.mBox| ≤
      (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
        (if isStabDegAtK_tdual data ds then (1 : ℝ) else 0) + data.walshTerm := by
  intro isDivDeg
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
  have htriv : |(∑ x ∈ subBoxK data.α data.β data.x₀,
      (deltaList (ds.map gboxValK ++ [gboxValK δk])
        (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
      (qK K : ℝ) ^ data.mBox| ≤ 1 := by
    have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    rw [abs_div, abs_of_pos hqm, div_le_one hqm]
    calc _ ≤ ∑ _x ∈ subBoxK data.α data.β data.x₀, (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by
            exact_mod_cast deltaList_abs_le_one _
              (abs_chiProdK_tdual_le_one data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x))
      _ = (qK K : ℝ) ^ data.mBox := by simp [card_subBoxK, TDualFibreSplitDataK.mBox]
  have hw_nn : 0 ≤ data.walshTerm := by
    unfold TDualFibreSplitDataK.walshTerm; exact mul_nonneg (pow_nonneg (by positivity) _) (zpow_nonneg hqpos.le _)
  by_cases h0 : δk = 0
  · rw [ite_eq_left h0]
    have h1 : 0 ≤ if isDivDeg δk then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    have h2 : 0 ≤ if isStabDegAtK_tdual data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    linarith
  · by_cases hdiv : isDivDeg δk
    · rw [ite_eq_left hdiv, ite_eq_right h0]
      have h2 : 0 ≤ if isStabDegAtK_tdual data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hst : isStabDegAtK_tdual data ds
      · rw [ite_eq_left hst, ite_eq_right h0, ite_eq_right hdiv]; linarith
      · have hku : data.Qstar ∣ frobNormMapK (gboxValK δk) := (Finset.mem_filter.mp hδk).2
        have hgood : ∀ P ∈ irredSuppK data.Qstar,
            P ≠ Polynomial.X ∧ data.compγ P ≠ 0 ∧
            P ∣ data.compM P ∧ ¬ (P ^ 2 ∣ data.compM P) ∧ (data.compU P).card ≤ data.L ∧
            (∀ u₁ ∈ data.compU P, ∀ u₂ ∈ data.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
            ¬ (P ∣ (gboxValK δk).2) ∧
            ∀ (hIrr : Irreducible P),
              let _ : Fact (Irreducible P) := ⟨hIrr⟩
              let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
              let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
              (iterSymmDiff ((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
                (poleSetK P (data.compU P))).Nonempty := by
          intro P hP; obtain ⟨hP1, hP2, _, _, hUL, hUinj⟩ := data.hQ_good P hP
          exact ⟨data.ne_X_of_mem_Qstar hP, data.hQ_γ P hP, hP1, hP2, hUL, hUinj,
            fun hPd => hdiv ⟨h0, P, hP, hPd⟩,
            fun hIrr => Finset.nonempty_iff_ne_empty.mpr (fun hemp => hst ⟨P, hP, hIrr, hemp⟩)⟩
        have hlen_ds : (ds.map gboxValK).length = data.kSteps := by
          rw [List.length_map, mem_listProd_length hds]
          simp [Ys, binSubgroupListK_tdual_length, TDualFibreSplitDataK.kSteps]
        have hb := abs_subBoxK_delta_chiProdK_tdual_le data.x₀
          data.compγ data.compIsTdiv data.compCaff data.compM data.compU
          data.hQmon data.hQsqf data.hQdegA data.hQdegB (ds.map gboxValK) (gboxValK δk) hku hgood
        rw [hlen_ds] at hb
        have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
        have hbr : |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK ++ [gboxValK δk])
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| ≤ data.walshTerm := by
          rw [abs_div, abs_of_pos hqm, div_le_iff₀ hqm]
          refine hb.trans_eq ?_
          unfold TDualFibreSplitDataK.walshTerm TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.mBox
          have hle : data.Qstar.natDegree ≤ data.α + data.β := le_of_lt data.hQdeg_lt
          have hsub_int : (-(↑(data.α + data.β) - ↑data.Qstar.natDegree : ℤ)) =
              -((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ) := by omega
          have hpow : (qK K : ℝ) ^ (-((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ)) *
              (qK K : ℝ) ^ (data.α + data.β) = (qK K : ℝ) ^ data.Qstar.natDegree := by
            rw [_root_.zpow_neg, zpow_natCast, show (qK K : ℝ) ^ (data.α + data.β) =
              (qK K : ℝ) ^ (data.α + data.β - data.Qstar.natDegree) * (qK K : ℝ) ^ data.Qstar.natDegree by
                rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp [hqpos.ne']
          rw [hsub_int]
          linear_combination
            (((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ (irredSuppK data.Qstar).card) * hpow.symm
        rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]; linarith

private theorem vdc_final_Qstar_and_strata_tdual_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set YQ := subgroupFNK data.α data.β data.Qstar
  have hYQ_card : (subgroupCard YQ : ℝ) = (qK K : ℝ) ^ (data.mBox - data.Qstar.natDegree) := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    exact_mod_cast card_subgroupFNK data.hbal data.hQmon (le_of_lt data.hQdeg_lt)
  have hYQ_card_filt : ((Finset.univ.filter (· ∈ YQ)).card : ℝ) = (subgroupCard YQ : ℝ) := rfl
  have hYQpos : (0 : ℝ) < (subgroupCard YQ : ℝ) := by rw [hYQ_card]; positivity
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK TDualFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hprod_one := listProd_weight_mul_card_tdual_K Ys
  have hLP_ne : (listProd Ys).Nonempty := Finset.card_pos.mp (by
    by_contra hle; push Not at hle
    have h0 : ((listProd Ys).card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hle
    rw [h0, mul_zero] at hprod_one; norm_num at hprod_one)
  have hLP_pos : (0 : ℝ) < ((listProd Ys).card : ℝ) := by exact_mod_cast hLP_ne.card_pos
  have hprod_eq_inv : (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod =
      1 / ((listProd Ys).card : ℝ) := by rw [eq_div_iff hLP_pos.ne']; exact hprod_one
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod := by rw [hprod_eq_inv]; positivity
  have hsum_box : ∀ h : (K[X] × K[X]) → ℝ,
      (∑ g : GBoxK K data.α data.β, h (data.x₀ + gboxValK g)) = ∑ x ∈ subBoxK data.α data.β data.x₀, h x := by
    intro h; cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxK; rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun _ _ => rfl)
    · intro _ _ _ _ hpq
      exact Prod.ext (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
        (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq)))
  have hsq_le : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK ++ [gboxValK δk])
                  (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
    have hjen := avg_pow_two_pow_le (listProd Ys) hLP_ne (fun ds =>
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK)
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds _ => ?_)) (by positivity)
    let fds : GBoxK K data.α data.β → ℝ := fun g =>
      (deltaList (ds.map gboxValK)
        (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar)
        (data.x₀ + gboxValK g) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    rw [hsum_box (fun x => (deltaList (ds.map gboxValK)
      (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ))] at hcs1
    refine hcs1.trans_eq ?_; congr 1
    refine Finset.sum_congr rfl (fun δk _ => ?_); congr 2
    have heq_in : ∀ g, deltaOneR δk fds g =
        (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar)
          (data.x₀ + gboxValK g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]; rw [deltaList_append, deltaList_cons, deltaList_nil]
      unfold deltaOne; rw [gboxValK_add, ← add_assoc]; push_cast; rfl
    simp_rw [heq_in]
    exact hsum_box (fun x =>
      (deltaList (ds.map gboxValK ++ [gboxValK δk])
        (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ))
  let isDivDeg : GBoxK K data.α data.β → Prop := fun δk =>
    δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
  have hdiag : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤ data.diagTerm := by
    have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]; unfold TDualFibreSplitDataK.diagTerm
    have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold TDualFibreSplitDataK.mBox at *; omega
    rw [hsub, _root_.zpow_neg, zpow_natCast, one_div]
  have hdiv_b := vdc_div_prob_bound_tdual_K data
  have hstab_b := vdc_stab_prob_bound_tdual_K data
  have havg_const : ∀ c : ℝ,
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hYQ_card_filt]; field_simp [hYQpos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
            ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
              ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
                (if isStabDegAtK_tdual data ds then (1 : ℝ) else 0) + data.walshTerm) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun δk hδk => vdc_final_strata_pt_tdual_K data hds hδk))
            (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (∑ ds ∈ listProd Ys, if isStabDegAtK_tdual data ds then (1 : ℝ) else 0) + data.walshTerm := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
        simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by linarith

/-- **Mixed `λ ∈ {1, T}` T-Dual Multi-Fibre van der Corput Inequality (`prop_multifibre_vdc_tdual_Fq`)**:
Lemma 2.1 of R4 v2, valid unconditionally for every finite characteristic-2 field `K`. -/
theorem prop_multifibre_vdc_tdual_Fq (data : TDualFibreSplitDataK K) :
    (|(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  let : Fintype (GBoxK K data.α data.β) := fintypeGBoxK K data.α data.β
  have h1 := vdc_phase_vaporization_step_tdual_K data
  have h2 := vdc_final_Qstar_and_strata_tdual_K data
  exact h1.trans (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le h2))

/-- Squared (`2^(3*t+2)`) corollary of `prop_multifibre_vdc_tdual_Fq`. -/
theorem prop_multifibre_vdc_tdual_pow_succ_Fq (data : TDualFibreSplitDataK K) :
    (|(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ (3 * data.t + 2)) ≤
      2 * data.E_ind ^ 2 + 2 * (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hbase := prop_multifibre_vdc_tdual_Fq data
  have hSnn : 0 ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
    unfold TDualFibreSplitDataK.diagTerm TDualFibreSplitDataK.divTerm
      TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
    exact add_nonneg (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _)
      (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg hqpos.le _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (Nat.cast_nonneg _))
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)))
      (mul_nonneg (pow_nonneg (by positivity) _) (zpow_nonneg hqpos.le _))
  have hpow : (2 : ℕ) ^ (3 * data.t + 2) = 2 ^ data.kSteps * 2 := by
    unfold TDualFibreSplitDataK.kSteps; rw [pow_succ]
  rw [hpow, pow_mul]
  calc ((|(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)) ^ 2
      ≤ (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hbase 2
    _ ≤ 2 * data.E_ind ^ 2 + 2 * (Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^ 2 := by
        nlinarith [sq_nonneg (data.E_ind - Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm))]
    _ = 2 * data.E_ind ^ 2 + 2 * (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
        rw [Real.sq_sqrt hSnn]

/-- Root-extracted `splitVdCRhsK`-shaped bound on `|subBoxSumK_tdual data| / q^{mBox}`. -/
theorem subBoxSumK_tdual_avg_le (data : TDualFibreSplitDataK K) :
    |(subBoxSumK_tdual data : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
  have hvdc := prop_multifibre_vdc_tdual_Fq data
  have hle := Real.rpow_le_rpow (by positivity) hvdc
    (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
  exact hle

end Char2Chowla.Part29a
