/-
Released under the MIT license.
Depends on upstream `CappuChira/fq-char2-full-chowla-collapse` (MIT license).
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.ExponentialBounds
import Char2Chowla.Part29dQuadrantExp2AssemblyFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 30a: Global Walsh `L^∞`, Gowers `U²` Exponent Doubling & Quadratic ANF Sarnak Disjointness over Every `𝔽_{2^r}[X]`

Establishes three unconditional **exponent-2** (and Gowers `U²` exponent-doubling) theorems for
**every** finite characteristic-2 field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = 2^r`),
**every** `L ≥ 1`, and **every** injective tuple `h : Fin L → K[X]`:

1. **Global Quadratic ANF (`d_ANF ≤ 2`) Sarnak Disjointness**
   (`thm_exp2_quad_anf_fibreL1_Fq`, `thm_exp2_quad_anf_sarnak_Fq`):
   uniformly over all `Φ : K[X] → ZMod 2` satisfying `HasANFDegLeTwoK Φ`,
   `fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log n)^2 / n^2` and
   `|fullSpacePhaseCorrK K h n Φ| ≤ C * (Real.log n)^2 / n^2` for all `n ≥ 2`.
2. **Global Additive / Walsh `L^∞` Exponent-2 Theorem**
   (`thm_exp2_walsh_fibreL1_Fq`, `thm_exp2_walsh_linfty_Fq`):
   uniformly over all additive characters `γ : K[X] →+ ZMod 2`,
   `fullSpaceWalshFibreL1K K h n γ ≤ C * (Real.log n)^2 / n^2` and
   `|fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log n)^2 / n^2` for all `n ≥ 2`.
3. **Gowers `U²` Norm Exponent Doubling**
   (`thm_exp2_gowers_u2_pow4_Fq`, `thm_exp2_gowers_u2_Fq`):
   via exact discrete Walsh–Fourier Parseval on `degreeLT K n`,
   `gowersU2Pow4K K h n ≤ C * (Real.log n)^4 / n^4` and
   `(gowersU2Pow4K K h n) ^ (1 / 4 : ℝ) ≤ C * Real.log n / n` for all `n ≥ 2`
   (doubling the exponent from `n^{-1/2}` to `(log n) / n`).
4. Explicit corollaries for `GaloisField 2 r` (`r ≥ 1`) and `ZMod 2`.

Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Char2Chowla.Part30a

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS
open Char2Chowla.Part27b2D
open Char2Chowla.Part29a
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open Char2Chowla.Part29d
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Boolean ANF Degree (`ANFDegreeLeK`, `HasANFDegLeTwoK`) & `deltaList` Annihilation -/

/-- Discrete `(D + 1)`-fold Boolean derivative vanishes identically (`deg_{𝔽₂}(Φ) ≤ D`). -/
def ANFDegreeLeK {V : Type*} [AddCommGroup V] (D : ℕ) (Φ : V → ZMod 2) : Prop :=
  ∀ (ds : Fin (D + 1) → V) (x : V),
    (∑ ε : Fin (D + 1) → Bool, Φ (x + ∑ i, if ε i then ds i else 0)) = 0

/-- Standard explicit 3rd-difference vanishing predicate for quadratic ANF (`d_ANF ≤ 2`)
Boolean functions on `K[X]`. -/
def HasANFDegLeTwoK (Φ : K[X] → ZMod 2) : Prop :=
  ∀ x a b c : K[X],
    Φ x + Φ (x + a) + Φ (x + b) + Φ (x + c) +
    Φ (x + a + b) + Φ (x + a + c) + Φ (x + b + c) + Φ (x + a + b + c) = 0

private def finBoolSuccEquiv30 (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) × Bool where
  toFun ε := (fun i => ε i.castSucc, ε (Fin.last n))
  invFun p := Fin.snoc (α := fun _ => Bool) p.1 p.2
  left_inv ε := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv p := by
    ext i
    · simp
    · simp

private theorem sum_fin_snoc_bool30 {V : Type*} [AddCommGroup V] {n : ℕ}
    (ds : Fin n → V) (δ : V) (ε : Fin n → Bool) (b : Bool) :
    (∑ i : Fin (n + 1), if Fin.snoc (α := fun _ => Bool) ε b i then Fin.snoc (α := fun _ => V) ds δ i else 0) =
      (∑ i : Fin n, if ε i then ds i else 0) + (if b then δ else 0) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun i _ => ?_); simp
  · simp

private theorem zmod2_sub_eq_add30 (a b : ZMod 2) : a - b = a + b := by
  fin_cases a <;> fin_cases b <;> rfl

private theorem zmod2_add_eq_zero_iff30 (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + (b + b) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = (a + b) + b := by ring
      _ = b := by rw [h, zero_add]
  · rintro rfl; exact CharTwo.add_self_eq_zero a

omit [Fintype K] [CharP K 2] in
/-- Equivalence between `HasANFDegLeTwoK Φ` and `ANFDegreeLeK 2 Φ`. -/
theorem hasANFDegLeTwoK_iff_anfDegreeLeK (Φ : K[X] → ZMod 2) :
    HasANFDegLeTwoK Φ ↔ ANFDegreeLeK 2 Φ := by
  let e3 : (Fin 3 → Bool) ≃ Bool × (Bool × Bool) :=
    { toFun := fun f => (f 0, (f 1, f 2)),
      invFun := fun p i => match i with
        | ⟨0, _⟩ => p.1
        | ⟨1, _⟩ => p.2.1
        | ⟨2, _⟩ => p.2.2,
      left_inv := fun f => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let vec3 : K[X] → K[X] → K[X] → (Fin 3 → K[X]) := fun a b c i =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => b
    | ⟨2, _⟩ => c
  have hsum_eq : ∀ (a b c x : K[X]),
      (∑ ε : Fin 3 → Bool, Φ (x + ∑ i : Fin 3, if ε i then vec3 a b c i else 0)) =
        Φ x + Φ (x + a) + Φ (x + b) + Φ (x + c) +
        Φ (x + a + b) + Φ (x + a + c) + Φ (x + b + c) + Φ (x + a + b + c) := fun a b c x => by
    rw [← Equiv.sum_comp e3.symm, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e3, Equiv.coe_fn_symm_mk,
      Fin.sum_univ_three, vec3, ↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
    have h1 : x + (a + b) = x + a + b := by abel
    have h2 : x + (a + c) = x + a + c := by abel
    have h3 : x + (b + c) = x + b + c := by abel
    have h4 : x + (a + b + c) = x + a + b + c := by abel
    rw [h1, h2, h3, h4]
    abel
  constructor
  · intro hΦ ds x
    have hds : ds = vec3 (ds 0) (ds 1) (ds 2) := by funext i; fin_cases i <;> rfl
    rw [hds, hsum_eq]
    exact hΦ x (ds 0) (ds 1) (ds 2)
  · intro hΦ x a b c
    rw [← hsum_eq a b c x]
    exact hΦ (vec3 a b c) x

/-- One difference step `x ↦ Φ (x + δ) - Φ x` decreases ANF degree by `1`. -/
theorem anf_diff_step_decreases_deg {V : Type*} [AddCommGroup V] {D : ℕ} {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLeK (D + 1) Φ) (δ : V) :
    ANFDegreeLeK D (fun x => Φ (x + δ) - Φ x) := by
  intro ds x
  have h := hΦ (Fin.snoc (α := fun _ => V) ds δ) x
  rw [← Equiv.sum_comp (finBoolSuccEquiv30 (D + 1)).symm] at h
  have h1 : (∑ p : (Fin (D + 1) → Bool) × Bool,
      Φ (x + ∑ i, if (finBoolSuccEquiv30 (D + 1)).symm p i then Fin.snoc (α := fun _ => V) ds δ i else 0)) =
      ∑ ε : Fin (D + 1) → Bool, ∑ b : Bool,
        Φ (x + ((∑ i : Fin (D + 1), if ε i then ds i else 0) + if b then δ else 0)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun ε _ => Finset.sum_congr rfl (fun b _ => ?_))
    congr 2; exact sum_fin_snoc_bool30 ds δ ε b
  rw [h1] at h
  have hpair : ∀ ε : Fin (D + 1) → Bool,
      (∑ b : Bool, Φ (x + ((∑ i : Fin (D + 1), if ε i then ds i else 0) + if b then δ else 0))) =
        Φ (x + (∑ i : Fin (D + 1), if ε i then ds i else 0) + δ) -
          Φ (x + ∑ i : Fin (D + 1), if ε i then ds i else 0) := fun ε => by
    rw [Fintype.sum_bool, zmod2_sub_eq_add30]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, add_assoc]
  simpa only [hpair] using h

/-- Monotonicity of `ANFDegreeLeK`. -/
theorem anf_mono {V : Type*} [AddCommGroup V] {D₁ D₂ : ℕ} {Φ : V → ZMod 2}
    (hle : D₁ ≤ D₂) (hΦ : ANFDegreeLeK D₁ Φ) : ANFDegreeLeK D₂ Φ := by
  induction hle with
  | refl => exact hΦ
  | @step m _ ih =>
    intro ds x
    rw [← Equiv.sum_comp (finBoolSuccEquiv30 (m + 1)).symm, Fintype.sum_prod_type]
    have hsplit : ∀ b : Bool,
        (∑ ε : Fin (m + 1) → Bool,
          Φ (x + ∑ i : Fin (m + 2), if (finBoolSuccEquiv30 (m + 1)).symm (ε, b) i then ds i else 0)) = 0 := fun b => by
      have hrew : ∀ ε : Fin (m + 1) → Bool,
          x + (∑ i : Fin (m + 2), if (finBoolSuccEquiv30 (m + 1)).symm (ε, b) i then ds i else 0) =
            (x + if b then ds (Fin.last (m + 1)) else 0) +
              ∑ i : Fin (m + 1), if ε i then ds i.castSucc else 0 := fun ε => by
        change x + (∑ i : Fin (m + 2), if Fin.snoc (α := fun _ => Bool) ε b i then ds i else 0) = _
        rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; abel
      simp_rw [hrew]; exact ih (fun i => ds i.castSucc) _
    rw [Finset.sum_comm, Fintype.sum_bool, hsplit true, hsplit false, add_zero]

/-- Degree-`0` Boolean functions are identically constant. -/
theorem anf_deg_zero_eq_const {V : Type*} [AddCommGroup V] {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLeK 0 Φ) : ∀ x : V, Φ x = Φ 0 := by
  intro x
  have h := hΦ (fun _ => x) 0
  let hfin : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp hfin.symm, Fintype.sum_bool] at h
  simp only [hfin, Equiv.coe_fn_symm_mk] at h
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
  simp only [↓reduceIte, Bool.false_eq_true, zero_add, add_zero] at h
  exact (zmod2_add_eq_zero_iff30 (Φ x) (Φ 0)).mp h

/-- Composition with any `AddMonoidHom` preserves `ANFDegreeLeK D`. -/
theorem anf_comp_addHom {V W : Type*} [AddCommGroup V] [AddCommGroup W] {D : ℕ}
    (T : V →+ W) {Φ : W → ZMod 2} (hΦ : ANFDegreeLeK D Φ) : ANFDegreeLeK D (Φ ∘ T) := by
  intro ds x
  have h := hΦ (fun i => T (ds i)) (T x)
  have hrew : ∀ ε : Fin (D + 1) → Bool,
      T (x + ∑ i, if ε i then ds i else 0) = T x + ∑ i, if ε i then T (ds i) else 0 := fun ε => by
    rw [map_add, map_sum]
    congr 1; refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> simp
  simpa only [Function.comp_apply, hrew] using h

/-- Translation invariance of `ANFDegreeLeK D`. -/
theorem anf_comp_add_const {V : Type*} [AddCommGroup V] {D : ℕ} {Φ : V → ZMod 2}
    (hΦ : ANFDegreeLeK D Φ) (c : V) : ANFDegreeLeK D (fun x => Φ (x + c)) := by
  intro ds x
  have hrew : ∀ ε : Fin (D + 1) → Bool,
      x + (∑ i, if ε i then ds i else 0) + c = (x + c) + ∑ i, if ε i then ds i else 0 := fun _ => by abel
  simp_rw [hrew]; exact hΦ ds (x + c)

/-- Constants have ANF degree `0`. -/
theorem anf_const {V : Type*} [AddCommGroup V] (c : ZMod 2) : ANFDegreeLeK 0 (fun _ : V => c) := by
  intro _ _
  let hfin : (Fin 1 → Bool) ≃ Bool :=
    { toFun := fun f => f 0, invFun := fun b _ => b,
      left_inv := fun f => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp hfin.symm, Fintype.sum_bool]
  fin_cases c <;> rfl

/-- Any `AddMonoidHom V (ZMod 2)` has ANF degree `≤ 1`. -/
theorem anf_addHom {V : Type*} [AddCommGroup V] (γ : V →+ ZMod 2) : ANFDegreeLeK 1 γ := by
  intro ds x
  have hstep : ∀ ε : Fin 2 → Bool,
      γ (x + ∑ i, if ε i then ds i else 0) =
        γ x + (if ε 0 then γ (ds 0) else 0) + (if ε 1 then γ (ds 1) else 0) := fun ε => by
    rw [map_add, Fin.sum_univ_two, map_add]
    have h0 : γ (if ε 0 then ds 0 else 0) = if ε 0 then γ (ds 0) else 0 := by split_ifs <;> simp
    have h1 : γ (if ε 1 then ds 1 else 0) = if ε 1 then γ (ds 1) else 0 := by split_ifs <;> simp
    rw [h0, h1, add_assoc]
  simp_rw [hstep]
  let heq : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun f => (f 0, f 1),
      invFun := fun p i => if i = 0 then p.1 else p.2,
      left_inv := fun f => by funext i; fin_cases i <;> rfl,
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp heq.symm, Fintype.sum_prod_type]
  simp only [heq, Equiv.coe_fn_symm_mk, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true,
    Fin.isValue, one_ne_zero, add_zero]
  generalize γ x = ha; generalize γ (ds 0) = hb; generalize γ (ds 1) = hc
  fin_cases ha <;> fin_cases hb <;> fin_cases hc <;> rfl

omit [Fintype K] [CharP K 2] in
/-- Every additive character `γ : K[X] →+ ZMod 2` satisfies `HasANFDegLeTwoK γ`. -/
theorem hasANFDegLeTwoK_of_addMonoidHom (γ : K[X] →+ ZMod 2) : HasANFDegLeTwoK γ :=
  (hasANFDegLeTwoK_iff_anfDegreeLeK γ).mpr (anf_mono (by decide : 1 ≤ 2) (anf_addHom γ))

theorem abs_signZ2 (a : ZMod 2) : |signZ2 a| = 1 := by
  fin_cases a <;> decide

private theorem signZ2_sub_val (a b : ZMod 2) :
    signZ2 a * signZ2 b = signZ2 (b - a) := by
  fin_cases a <;> fin_cases b <;> decide

/-- After `D` steps of `deltaList`, `x ↦ signZ2 (Φ x)` for any `ANFDegreeLeK D Φ` becomes
a constant `c ∈ {±1}` independent of `x`. -/
theorem deltaList_signZ2_const {V : Type*} [AddCommGroup V] {D : ℕ}
    {ds : List V} (hlen : D ≤ ds.length) {Φ : V → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
    ∃ c : ℤ, |c| = 1 ∧ ∀ x : V, deltaList ds (fun y => signZ2 (Φ y)) x = c := by
  induction ds generalizing D Φ with
  | nil =>
    have hD0 : D = 0 := by simp at hlen; omega
    subst hD0
    refine ⟨signZ2 (Φ 0), abs_signZ2 (Φ 0), fun x => ?_⟩
    simp only [deltaList_nil, anf_deg_zero_eq_const hΦ x]
  | cons δ rest ih =>
    cases D with
    | zero =>
      have hconst := anf_deg_zero_eq_const hΦ
      have h1 : deltaOne δ (fun y => signZ2 (Φ y)) = fun _ => signZ2 0 := by
        ext x; unfold deltaOne; rw [signZ2_sub_val, hconst (x + δ), hconst x, sub_self]
      rw [deltaList_cons, h1]
      exact ih (Nat.zero_le _) (anf_const 0)
    | succ d =>
      have h1 : deltaOne δ (fun y => signZ2 (Φ y)) = fun y => signZ2 (Φ (y + δ) - Φ y) := by
        ext x; unfold deltaOne; exact signZ2_sub_val (Φ x) (Φ (x + δ))
      rw [deltaList_cons, h1]
      exact ih (by simp at hlen; omega) (anf_diff_step_decreases_deg hΦ δ)

/-- Additive map `x ↦ (C c * frobNormMapK x) ^ 2` from `K[X] × K[X]` into `K[X]`. -/
noncomputable def frobNormSqScaledHom (c : K) : (K[X] × K[X]) →+ K[X] where
  toFun x := (Polynomial.C c * frobNormMapK x) ^ 2
  map_zero' := by simp [frobNormMapK_zero]
  map_add' x y := by rw [frobNormMapK_add, mul_add, CharTwo.add_sq]

/-- Additive map `x ↦ X * (X * frobNormMapK x) ^ 2` from `K[X] × K[X]` into `K[X]`. -/
noncomputable def tdualFrobSqHom : (K[X] × K[X]) →+ K[X] where
  toFun x := Polynomial.X * (Polynomial.X * frobNormMapK x) ^ 2
  map_zero' := by simp [frobNormMapK_zero]
  map_add' x y := by rw [frobNormMapK_add, mul_add, CharTwo.add_sq, mul_add]

omit [Fintype K] in
/-- Step-1 pullback of any `HasANFDegLeTwoK Φ` to a scaled sub-box preserves `ANFDegreeLeK 2`. -/
theorem quad_step1_pullback_anf2 {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) (c : K) (F₁ : K[X]) :
    ANFDegreeLeK 2 (fun x : K[X] × K[X] =>
      Φ ((Polynomial.C c * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)) :=
  anf_comp_addHom (frobNormSqScaledHom c)
    (anf_comp_add_const ((hasANFDegLeTwoK_iff_anfDegreeLeK Φ).mp hΦ) (Polynomial.X * F₁ ^ 2))

omit [Fintype K] in
/-- Step-2 Gram-pair difference pullback of any `HasANFDegLeTwoK Φ` to a T-dual sub-box
actually drops to `ANFDegreeLeK 1` (hence `ANFDegreeLeK 2`). -/
theorem quad_step2_pair_pullback_anf2 {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ)
    (F₀ F₀' F₁_base : K[X]) :
    ANFDegreeLeK 2 (fun x : K[X] × K[X] =>
      Φ (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2) +
      Φ (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2)) := by
  have hΦ2 : ANFDegreeLeK 2 Φ := (hasANFDegLeTwoK_iff_anfDegreeLeK Φ).mp hΦ
  have hdiff1 : ANFDegreeLeK 1 (fun y : K[X] => Φ (y + (F₀ ^ 2 + F₀' ^ 2)) - Φ y) :=
    anf_diff_step_decreases_deg hΦ2 (F₀ ^ 2 + F₀' ^ 2)
  have hshift : ANFDegreeLeK 1 (fun y : K[X] =>
      Φ (y + (F₀' ^ 2 + Polynomial.X * F₁_base ^ 2) + (F₀ ^ 2 + F₀' ^ 2)) -
      Φ (y + (F₀' ^ 2 + Polynomial.X * F₁_base ^ 2))) :=
    anf_comp_add_const hdiff1 (F₀' ^ 2 + Polynomial.X * F₁_base ^ 2)
  have hpb1 : ANFDegreeLeK 1 (fun x : K[X] × K[X] =>
      Φ (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2) +
      Φ (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2)) := by
    have hcomp := anf_comp_addHom (tdualFrobSqHom (K := K)) hshift
    have heq : (fun x : K[X] × K[X] =>
        Φ (tdualFrobSqHom x + (F₀' ^ 2 + Polynomial.X * F₁_base ^ 2) + (F₀ ^ 2 + F₀' ^ 2)) -
        Φ (tdualFrobSqHom x + (F₀' ^ 2 + Polynomial.X * F₁_base ^ 2))) =
        (fun x : K[X] × K[X] =>
          Φ (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2) +
          Φ (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2)) := by
      funext x
      rw [zmod2_sub_eq_add30]
      have harg1 : tdualFrobSqHom x + (F₀' ^ 2 + Polynomial.X * F₁_base ^ 2) + (F₀ ^ 2 + F₀' ^ 2) =
          F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 := by
        dsimp only [tdualFrobSqHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [CharTwo.add_sq, mul_add]
        calc Polynomial.X * (Polynomial.X * frobNormMapK x) ^ 2 + (F₀' ^ 2 + Polynomial.X * F₁_base ^ 2) + (F₀ ^ 2 + F₀' ^ 2)
            = F₀ ^ 2 + (Polynomial.X * F₁_base ^ 2 + Polynomial.X * (Polynomial.X * frobNormMapK x) ^ 2) + (F₀' ^ 2 + F₀' ^ 2) := by ring
          _ = F₀ ^ 2 + (Polynomial.X * F₁_base ^ 2 + Polynomial.X * (Polynomial.X * frobNormMapK x) ^ 2) := by
              rw [add_self_polyK, add_zero]
      have harg2 : tdualFrobSqHom x + (F₀' ^ 2 + Polynomial.X * F₁_base ^ 2) =
          F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 := by
        dsimp only [tdualFrobSqHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [CharTwo.add_sq, mul_add]; ring
      rw [harg1, harg2]
    rwa [← heq]
  exact anf_mono (by decide : 1 ≤ 2) hpb1

/-! ## §2. Phase-Twisted Multi-Fibre VdC (Step 1: Direct, `d_ANF ≤ 2`, Zero Extra Steps) -/

/-- Phase-twisted direct sub-box sum over `subBoxK data.α data.β data.x₀`. -/
noncomputable def subBoxTwistedSumK (data : FibreSplitDataK K)
    (Ψ : (K[X] × K[X]) → ZMod 2) : ℤ :=
  ∑ x ∈ subBoxK data.α data.β data.x₀,
    data.fR x * (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x) *
      chiProdK data.compM data.compU data.Qstar x * signZ2 (Ψ x)

private theorem listProd_weight_mul_card_30 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (Ys : List (AddSubgroup G)) :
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

private theorem listProd_union_prob_le_30 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {α : Type*} [DecidableEq α] (Ys : List (AddSubgroup G)) (S : Finset α)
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

private theorem vdc_bin_vaporization_pt_twisted_K (data : FibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] (Ψ : (K[X] × K[X]) → ZMod 2)
    {ds : List (GBoxK K data.α data.β)}
    (hds : ds ∈ listProd (subgroupRK data.α data.β data.R :: binSubgroupListK data)) :
    let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
      (((∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) (data.x₀ + gboxValK g)) *
        (chiProdK data.compM data.compU data.Qstar (data.x₀ + gboxValK g) *
          signZ2 (Ψ (data.x₀ + gboxValK g))) : ℤ) : ℝ)
    |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) / (qK K : ℝ) ^ data.mBox| ≤
      data.E_ind +
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| := by
  intro fBQ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
  let fB : (K[X] × K[X]) → ℤ := fun x => ∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x
  let fQΨ : (K[X] × K[X]) → ℤ := fun x => chiProdK data.compM data.compU data.Qstar x * signZ2 (Ψ x)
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
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) := by
    have h1 : ∀ g, deltaListR ds fBQ g =
        (deltaList (ds.map gboxValK) fB (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK) fQΨ (data.x₀ + gboxValK g) : ℝ) := fun g => by
      change deltaListR ds (fun u => ((fB (data.x₀ + gboxValK u) * fQΨ (data.x₀ + gboxValK u) : ℤ) : ℝ)) g = _
      rw [hdl_shift ds (fun x => fB x * fQΨ x) g, deltaList_mul]; push_cast; rfl
    simp_rw [h1]
    exact hsum_box (fun x => (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ))
  rw [hfBQ_eq]
  have hdiff_le : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
      (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| ≤
      (qK K : ℝ) ^ data.mBox * data.E_ind := by
    rw [← Finset.sum_sub_distrib]
    have hQ1 : ∀ x, |(deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤ 1 := fun x => by
      have h1 : ∀ y, |fQΨ y| ≤ 1 := fun y => by
        dsimp only [fQΨ]; rw [abs_mul, abs_signZ2, mul_one]
        unfold chiProdK; rw [Finset.abs_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)).trans_eq Finset.prod_const_one
      exact_mod_cast deltaList_abs_le_one (ds.map gboxValK) h1 x
    have htri : |∑ x ∈ subBoxK data.α data.β data.x₀,
        ((deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) -
          (deltaList (ds.map gboxValK) fQΨ x : ℝ))| ≤
        ∑ x ∈ subBoxK data.α data.β data.x₀,
          |(1 : ℝ) - ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
      have hfB_prod : (deltaList (ds.map gboxValK) fB x : ℝ) =
          ∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ) := by
        unfold fB; rw [deltaList_finset_prod]; push_cast; rfl
      rw [hfB_prod, show (∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)) *
          (deltaList (ds.map gboxValK) fQΨ x : ℝ) - (deltaList (ds.map gboxValK) fQΨ x : ℝ) =
          -((1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)) *
            (deltaList (ds.map gboxValK) fQΨ x : ℝ) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hQ1 x) (abs_nonneg _)).trans_eq (mul_one _)
    have hlen_ds : ds.length = data.kSteps := by
      rw [mem_listProd_length hds]; simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
    have h3 : ∀ r : Fin data.t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
        (ds.map gboxValK).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
        δ₁ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₂ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₃ ∈ frobNormSubspaceK data.α data.β (data.B r) := by
      intro r
      have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupListK_length]
      have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
      have hmem_fn : ∀ q : Fin 3, gboxValK (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
          frobNormSubspaceK data.α data.β (data.B r) := fun q => by
        have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
        have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFNK data.α data.β (data.B r) := by
          simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using binSubgroupListK_getElem data r q
        rw [hYg] at hg
        exact (mem_frobNormSubspaceK_iff data.hbal (data.hBm r) (by have := data.hBdeg r; omega) _).mpr
          ⟨mem_subBoxK_iff.mpr ⟨by simp [gboxValK], by simp [gboxValK]⟩, hg⟩
      set L := ds.map gboxValK
      have hLlen : L.length = 3 * data.t + 1 := by simp [L, hlen_ds, FibreSplitDataK.kSteps]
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
    have hl1 := lem_3step_cubic_annihilation_l1_multi_Fq data.hbal data.x₀ data.compM data.compU
      data.B data.hBm (fun r => by have := data.hBdeg r; omega) data.hB_U (ds.map gboxValK) h3
    rw [List.length_map, hlen_ds] at hl1
    have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
    have hmul_l1 : (∑ x ∈ subBoxK data.α data.β data.x₀,
        |(1 : ℝ) - ∏ r : Fin data.t, (deltaList (ds.map gboxValK) (chiProdK data.compM data.compU (data.B r)) x : ℝ)|) ≤
        (qK K : ℝ) ^ data.mBox * data.E_ind := by
      have := mul_le_mul_of_nonneg_left hl1 hqm_pos.le
      change _ ≤ (qK K : ℝ) ^ data.mBox * _ at this
      have hcancel : (qK K : ℝ) ^ data.mBox * (1 / (qK K : ℝ) ^ (data.α + data.β)) = 1 := by
        unfold FibreSplitDataK.mBox; field_simp [hqpos.ne']
      rw [← mul_assoc, hcancel, one_mul] at this; exact this
    exact htri.trans hmul_l1
  have hqm_pos : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
  calc |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox|
      ≤ |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
          (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| / (qK K : ℝ) ^ data.mBox +
        |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
        rw [abs_div, abs_div, abs_of_pos hqm_pos, ← add_div]
        have htri_top :
            |∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤
              |(∑ x ∈ subBoxK data.α data.β data.x₀,
                  (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
                (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| +
              |∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)| := by
          simpa using abs_add_le
            ((∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
              ∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))
            (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))
        exact div_le_div_of_nonneg_right htri_top hqm_pos.le
    _ ≤ data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox| :=
        add_le_add (by rw [div_le_iff₀ hqm_pos, mul_comm]; exact hdiff_le) (le_refl _)

private theorem vdc_phase_vaporization_step_twisted_K (data : FibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] (Ψ : (K[X] × K[X]) → ZMod 2) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (|(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK FibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hk_eq : (binSubgroupListK data).length + 1 = data.kSteps := by rw [binSubgroupListK_length]; rfl
  let gR : GBoxK K data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxValK g) : ℝ)
  let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
    (((∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) (data.x₀ + gboxValK g)) *
      (chiProdK data.compM data.compU data.Qstar (data.x₀ + gboxValK g) *
        signZ2 (Ψ (data.x₀ + gboxValK g))) : ℤ) : ℝ)
  have hsum_eq : (subBoxTwistedSumK data Ψ : ℝ) = ∑ g : GBoxK K data.α data.β, gR g * fBQ g := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxTwistedSumK subBoxK; rw [Finset.sum_image]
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
  have hCS := weightedIteratedSubgroupCS (subgroupRK data.α data.β data.R) (binSubgroupListK data)
    gR fBQ (fun g => by dsimp only [gR]; exact_mod_cast data.hfR_abs _) hgR_inv
  rw [← hsum_eq, hGcard, hk_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (qK K : ℝ) ^ data.mBox)] at hCS
  have hprod_one := listProd_weight_mul_card_30 Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  calc (|(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind +
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox|) :=
        hCS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds => vdc_bin_vaporization_pt_twisted_K data Ψ hds)) hprod_nn)
    _ = data.E_ind + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1; rw [← mul_assoc, hprod_one, one_mul]

private theorem vdc_div_prob_bound_30 (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)] :
    let YQ := subgroupFNK data.α data.β data.Qstar
    (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ),
        if δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2 then (1 : ℝ) else 0) ≤ data.divTerm := by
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
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hQmem, fun h0 => hm.2.1 (gboxValK_injective h0), hm.2.2⟩))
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

private def isStabDegAtK_30 (data : FibreSplitDataK K) (ds : List (GBoxK K data.α data.β)) : Prop :=
  ∃ P ∈ irredSuppK data.Qstar, ∃ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    iterSymmDiff ((ds.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P)) = ∅

private def isBadStabStepK_30 (data : FibreSplitDataK K) (P : K[X])
    (pre : List (GBoxK K data.α data.β)) (y : GBoxK K data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    let Sprev := iterSymmDiff ((pre.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))
    Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev

private theorem vdc_stab_fiber_bound_30 (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)]
    {P : K[X]} (hP : P ∈ irredSuppK data.Qstar)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (j : Fin (subgroupRK data.α data.β data.R :: binSubgroupListK data).length)
    (t : AdjoinRoot P) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => poleCoordK P (gboxValK y) = t)).card : ℝ) ≤
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
        (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
      (subgroupCard (Ys[j.1]) : ℝ) := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hPr := prime_of_mem_irredSuppK hP
  have hPm := monic_of_mem_irredSuppK hP
  have hPQ : P ∣ data.Qstar := (dvd_iff_multK_pos hPm hPr data.hQmon.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
  have hPj0 : data.j₀ ≤ P.natDegree := le_of_lt (data.hQ_good P hP).2.2.1
  obtain ⟨tpoly, rfl⟩ := AdjoinRoot.mk_surjective t
  have hdvd_of_eq : ∀ y : GBoxK K data.α data.β, poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly →
      P ∣ frobNormMapK (gboxValK y) - tpoly ^ 2 := fun y heq => by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, ← poleCoordK_sq P (gboxValK y), heq, sub_self]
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
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
        qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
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
          ⟨Finset.mem_image.mpr ⟨(⟨a, ham⟩, ⟨b, hbm⟩), Finset.mem_univ _, Prod.ext ha.symm hb.symm⟩, hdvd_of_eq y hm.2⟩)
      exact hinj.trans (card_rSubspaceK_congr_le data.hbal data.hRm hPm hcprRP data.hRdegA data.hRdegB tpoly)
    have hleR : (((Finset.univ.filter (· ∈ Ys[0])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - 2 * data.R.natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[0])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
          ((qK K ^ (data.mBox - 2 * data.R.natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
      linarith
    rw [hcardY]
    have h1eq : (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) *
        (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) = 1 := by
      have hsub : (-(↑data.mBox - 2 * ↑data.R.natDegree : ℤ)) = -((data.mBox - 2 * data.R.natDegree : ℕ) : ℤ) := by
        have := data.hRdegA; have := data.hRdegB; unfold FibreSplitDataK.mBox; omega
      rw [hsub, _root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hdiv_eq : (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) / (qK K : ℝ) ^ P.natDegree =
        (qK K : ℝ) ^ (-(P.natDegree : ℤ)) * (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) := by
      rw [_root_.zpow_neg, zpow_natCast]; ring
    have hmb_nn := data.maxBinInv_nonneg
    nlinarith [hqP_le, h1eq, hdiv_eq, show (0 : ℝ) ≤ (qK K : ℝ) ^ (data.mBox - 2 * data.R.natDegree) by positivity]
  | succ j' =>
    have hj'lt : j' < 3 * data.t := by
      have hlen : (subgroupRK data.α data.β data.R :: binSubgroupListK data).length = 3 * data.t + 1 := by
        simp [binSubgroupListK_length]
      omega
    set r : Fin data.t := ⟨j' / 3, by omega⟩; set q : Fin 3 := ⟨j' % 3, Nat.mod_lt _ (by decide)⟩
    have hYeq : Ys[j' + 1] = subgroupFNK data.α data.β (data.B r) := by
      have hidx : 3 * r.1 + q.1 = j' := Nat.div_add_mod j' 3
      simpa [Ys, hidx] using binSubgroupListK_getElem data r q
    have hBd : (data.B r).natDegree ≤ data.mBox := by have := data.hBdeg r; unfold FibreSplitDataK.mBox; omega
    have hcardY : (subgroupCard (Ys[j' + 1]) : ℝ) = (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) := by
      cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
      rw [hYeq]; exact_mod_cast card_subgroupFNK data.hbal (data.hBm r) hBd
    have hcprBP : IsCoprime (data.B r) P := by
      obtain ⟨q', hq'⟩ := hPQ; have hcop := data.hcopBQ r; rw [hq'] at hcop; exact IsCoprime.of_mul_right_left hcop
    have hle_nat : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
        qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree + 1 := by
      have hinj : ((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card ≤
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
        (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
        (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree + 1 := by
      have h1R : ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) ≤
          (qK K : ℝ) ^ (data.mBox - (data.B r).natDegree) / (qK K : ℝ) ^ P.natDegree := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree)]
        exact_mod_cast Nat.div_mul_le_self (qK K ^ (data.mBox - (data.B r).natDegree)) (qK K ^ P.natDegree)
      have h2R : (((Finset.univ.filter (· ∈ Ys[j' + 1])).filter
          (fun y => poleCoordK P (gboxValK y) = AdjoinRoot.mk P tpoly)).card : ℝ) ≤
          ((qK K ^ (data.mBox - (data.B r).natDegree) / qK K ^ P.natDegree : ℕ) : ℝ) + 1 := by exact_mod_cast hle_nat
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

private theorem vdc_stab_prob_bound_30 (data : FibreSplitDataK K) [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStabDegAtK_30 data ds then (1 : ℝ) else 0) ≤ data.stabTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hstep : ∀ P ∈ irredSuppK data.Qstar, ∀ j : Fin Ys.length, ∀ pre : List (GBoxK K data.α data.β),
      pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => isBadStabStepK_30 data P pre y)).card : ℝ) ≤
        ((2 : ℝ) ^ j.1 * (data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
            (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) *
        (subgroupCard (Ys[j.1]) : ℝ) := by
    intro P hP j pre hpre
    have hIrr : Irreducible P := irreducible_of_mem_irredSuppK hP
    let : Fact (Irreducible P) := ⟨hIrr⟩
    let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    set Yj : Finset (GBoxK K data.α data.β) := Finset.univ.filter (· ∈ Ys[j.1])
    set Sprev := iterSymmDiff ((pre.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))
    refine (Nat.cast_le.mpr (Finset.card_le_card (fun y hy => by
      have hm := Finset.mem_filter.mp hy; exact Finset.mem_filter.mpr ⟨hm.1, hm.2 hIrr⟩))).trans ?_
    by_cases hne : Sprev.Nonempty
    · have hstab_card : (poleStab Sprev).card ≤ 2 ^ j.1 * data.L := by
        calc (poleStab Sprev).card ≤ Sprev.card := card_poleStab_le hne
          _ ≤ 2 ^ ((pre.map gboxValK).map (poleCoordK P)).length * (poleSetK P (data.compU P)).card := card_iterSymmDiff_le _ _
          _ ≤ 2 ^ j.1 * data.L := by
              rw [List.length_map, List.length_map, hpre]
              exact Nat.mul_le_mul_left _ (Finset.card_image_le.trans (data.hQ_good P hP).2.2.2.2.1)
      have hunion : (Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev)).card ≤
          ∑ t ∈ poleStab Sprev, (Yj.filter (fun y => poleCoordK P (gboxValK y) = t)).card := by
        refine (Finset.card_le_card (fun y hy => ?_)).trans Finset.card_biUnion_le
        have hm := Finset.mem_filter.mp hy
        exact Finset.mem_biUnion.mpr ⟨poleCoordK P (gboxValK y), hm.2.2, Finset.mem_filter.mpr ⟨hm.1, rfl⟩⟩
      have hsumR : ((Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev)).card : ℝ) ≤
          ∑ t ∈ poleStab Sprev, ((Yj.filter (fun y => poleCoordK P (gboxValK y) = t)).card : ℝ) :=
        (Nat.cast_le.mpr hunion).trans_eq (Nat.cast_sum _ _)
      set B := ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv) *
        (subgroupCard (Ys[j.1]) : ℝ)
      have hBnn : 0 ≤ B := mul_nonneg
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg)
        (Nat.cast_nonneg _)
      calc _ ≤ ∑ _t ∈ poleStab Sprev, B := hsumR.trans (Finset.sum_le_sum (fun t _ => vdc_stab_fiber_bound_30 data hP j t))
        _ = ((poleStab Sprev).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 : ℝ) ^ j.1 * (data.L : ℝ)) * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hstab_card) hBnn
        _ = _ := by dsimp only [B]; ring
    · have hemp : Yj.filter (fun y => Sprev.Nonempty ∧ poleCoordK P (gboxValK y) ∈ poleStab Sprev) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro y hy; exact hne (Finset.mem_filter.mp hy).2.1
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
        (add_nonneg (add_nonneg (zpow_nonneg hqpos.le _) (zpow_nonneg hqpos.le _)) data.maxBinInv_nonneg))
        (Nat.cast_nonneg _)
  have hpt : ∀ ds ∈ listProd Ys, (if isStabDegAtK_30 data ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, isBadStabStepK_30 data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
    intro ds hds; by_cases hst : isStabDegAtK_30 data ds
    · rw [ite_eq_left hst]; obtain ⟨P, hP, hIrr, hemp⟩ := hst
      let : Fact (Irreducible P) := ⟨hIrr⟩
      let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      have hUne : (poleSetK P (data.compU P)).Nonempty := Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
      obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty _ hUne hemp
      have hlen_ds : ds.length = Ys.length := mem_listProd_length hds
      have hjlt : j.1 < Ys.length := by have := j.2; simp [hlen_ds] at this; exact this
      have hj_ok : ∃ h : j.1 < ds.length, isBadStabStepK_30 data P (ds.take j.1) ds[j.1] := by
        refine ⟨by omega, fun _ => ?_⟩
        have h1 : (((ds.map gboxValK).map (poleCoordK P)).take j.1) = ((ds.take j.1).map gboxValK).map (poleCoordK P) := by
          rw [List.map_take, List.map_take]
        have h2 : ((ds.map gboxValK).map (poleCoordK P))[j.1] = poleCoordK P (gboxValK ds[j.1]) := by simp
        rw [h1] at hjne hjmem; rw [h2] at hjmem; exact ⟨hjne, hjmem⟩
      have hle1 : (1 : ℝ) ≤ ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepK_30 data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0 := by
        have hterm := Finset.single_le_sum (f := fun i : Fin Ys.length =>
          if ∃ h : i.1 < ds.length, isBadStabStepK_30 data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨j.1, hjlt⟩ : Fin Ys.length))
        rwa [ite_eq_left hj_ok] at hterm
      exact hle1.trans (Finset.single_le_sum (f := fun Q => ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepK_30 data Q (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hP)
    · rw [ite_eq_right hst]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hmain := listProd_union_prob_le_30 Ys (irredSuppK data.Qstar) (isStabDegAtK_30 data) (isBadStabStepK_30 data)
    (fun _ j => (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))
    hpt hstep
  have hgeom : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) ≤ (2 : ℝ) ^ data.kSteps := by
    have hlen : Ys.length = data.kSteps := by simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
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
  unfold FibreSplitDataK.stabTerm FibreSplitDataK.omegaStar
  calc _ ≤ ((irredSuppK data.Qstar).card : ℝ) * ((2 : ℝ) ^ data.kSteps * ((data.L : ℝ) *
        ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hnn) (Nat.cast_nonneg _)
    _ = _ := by ring

private theorem vdc_final_Qstar_and_strata_twisted_K (data : FibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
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
    unfold fintypeGBoxK FibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hprod_one := listProd_weight_mul_card_30 Ys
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
  -- Key step: after δk, `ds ++ [δk]` has length 3*t + 2 ≥ 2, so `deltaList` kills `signZ2 ∘ Ψ` to a constant ±1!
  have hsq_le : ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
        ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
          ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
    have hjen := avg_pow_two_pow_le (listProd Ys) hLP_ne (fun ds =>
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds => ?_)) (by positivity)
    let fds : GBoxK K data.α data.β → ℝ := fun g =>
      (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y))
        (data.x₀ + gboxValK g) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    rw [hsum_box (fun x => (deltaList (ds.map gboxValK)
      (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)) x : ℝ))] at hcs1
    refine hcs1.trans_eq ?_; congr 1
    refine Finset.sum_congr rfl (fun δk _ => ?_)
    have hlen2 : 2 ≤ (ds.map gboxValK ++ [gboxValK δk]).length := by
      have hlen := mem_listProd_length hds
      simp only [Ys, List.length_append, List.length_map,
        List.length_cons, binSubgroupListK_length] at hlen ⊢
      omega
    obtain ⟨c, hc1, hc_eq⟩ := deltaList_signZ2_const hlen2 hΨ
    have heq_in : ∀ g, deltaOneR δk fds g =
        (c : ℝ) * (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK data.compM data.compU data.Qstar) (data.x₀ + gboxValK g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]
      have hstep : deltaOne (gboxValK δk)
          (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)))
          (data.x₀ + gboxValK g) =
          deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) (data.x₀ + gboxValK g) * c := by
        rw [← deltaList_nil (deltaOne _ _), ← deltaList_cons, ← deltaList_append, deltaList_mul, hc_eq]
      have hadd : (data.x₀ + gboxValK g) + gboxValK δk = data.x₀ + gboxValK (g + δk) := by
        rw [gboxValK_add, add_assoc]
      have hcast : ((deltaOne (gboxValK δk)
          (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y)))
          (data.x₀ + gboxValK g) : ℤ) : ℝ) =
          (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y))
            (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK) (fun y => chiProdK data.compM data.compU data.Qstar y * signZ2 (Ψ y))
            (data.x₀ + gboxValK (g + δk)) : ℝ) := by
        unfold deltaOne; rw [hadd]; push_cast; rfl
      rw [← hcast, hstep]; push_cast; ring
    simp_rw [heq_in]
    rw [hsum_box (fun x => (c : ℝ) * (deltaList (ds.map gboxValK ++ [gboxValK δk])
      (chiProdK data.compM data.compU data.Qstar) x : ℝ)), ← Finset.mul_sum, mul_div_assoc, abs_mul,
      show |(c : ℝ)| = 1 by exact_mod_cast hc1, one_mul]
  -- Now the untwisted strata bound applies verbatim
  let isDivDeg : GBoxK K data.α data.β → Prop := fun δk =>
    δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
  have hpt_strata : ∀ ds ∈ listProd Ys, ∀ δk ∈ Finset.univ.filter (· ∈ YQ),
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤
        (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
          (if isStabDegAtK_30 data ds then (1 : ℝ) else 0) + data.walshTerm := by
    intro ds hds δk hδk
    have htriv : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤ 1 := by
      have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
      rw [abs_div, abs_of_pos hqm, div_le_one hqm]
      calc _ ≤ ∑ _x ∈ subBoxK data.α data.β data.x₀, (1 : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun x _ => by
              have h1 : ∀ y, |chiProdK data.compM data.compU data.Qstar y| ≤ 1 := fun y => by
                unfold chiProdK; rw [Finset.abs_prod]
                exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)).trans_eq Finset.prod_const_one
              exact_mod_cast deltaList_abs_le_one _ h1 x))
        _ = (qK K : ℝ) ^ data.mBox := by simp [card_subBoxK, FibreSplitDataK.mBox]
    have hw_nn : 0 ≤ data.walshTerm := by
      unfold FibreSplitDataK.walshTerm; exact mul_nonneg (pow_nonneg (by positivity) _) (zpow_nonneg hqpos.le _)
    by_cases h0 : δk = 0
    · rw [ite_eq_left h0]
      have h1 : 0 ≤ if isDivDeg δk then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      have h2 : 0 ≤ if isStabDegAtK_30 data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hdiv : isDivDeg δk
      · rw [ite_eq_left hdiv, ite_eq_right h0]
        have h2 : 0 ≤ if isStabDegAtK_30 data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases hst : isStabDegAtK_30 data ds
        · rw [ite_eq_left hst, ite_eq_right h0, ite_eq_right hdiv]; linarith
        · have hku : data.Qstar ∣ frobNormMapK (gboxValK δk) := (Finset.mem_filter.mp hδk).2
          have hgood : ∀ P ∈ irredSuppK data.Qstar,
              P ∣ data.compM P ∧ ¬ (P ^ 2 ∣ data.compM P) ∧ (data.compU P).card ≤ data.L ∧
              (∀ u₁ ∈ data.compU P, ∀ u₂ ∈ data.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
              ¬ (P ∣ (gboxValK δk).2) ∧
              ∀ (hIrr : Irreducible P),
                let _ : Fact (Irreducible P) := ⟨hIrr⟩
                let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
                let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
                (iterSymmDiff ((ds.map gboxValK).map (poleCoordK P)) (poleSetK P (data.compU P))).Nonempty := by
            intro P hP; obtain ⟨hP1, hP2, _, _, hUL, hUinj⟩ := data.hQ_good P hP
            exact ⟨hP1, hP2, hUL, hUinj, fun hPd => hdiv ⟨h0, P, hP, hPd⟩,
              fun hIrr => Finset.nonempty_iff_ne_empty.mpr (fun hemp => hst ⟨P, hP, hIrr, hemp⟩)⟩
          have hlen_ds : (ds.map gboxValK).length = data.kSteps := by
            rw [List.length_map, mem_listProd_length hds]; simp [Ys, binSubgroupListK_length, FibreSplitDataK.kSteps]
          have hb := abs_subBoxK_delta_chiProdK_le data.x₀ data.compM data.compU
            data.hQmon data.hQsqf data.hQdegA data.hQdegB (ds.map gboxValK) (gboxValK δk) hku hgood
          rw [hlen_ds] at hb
          have hqm : (0 : ℝ) < (qK K : ℝ) ^ data.mBox := by positivity
          have hbr : |(∑ x ∈ subBoxK data.α data.β data.x₀,
              (deltaList (ds.map gboxValK ++ [gboxValK δk]) (chiProdK data.compM data.compU data.Qstar) x : ℝ)) /
            (qK K : ℝ) ^ data.mBox| ≤ data.walshTerm := by
            rw [abs_div, abs_of_pos hqm, div_le_iff₀ hqm]
            refine hb.trans_eq ?_; unfold FibreSplitDataK.walshTerm FibreSplitDataK.omegaStar FibreSplitDataK.mBox
            have hle : data.Qstar.natDegree ≤ data.α + data.β := le_of_lt data.hQdeg_lt
            have hsub_int : (-(↑(data.α + data.β) - ↑data.Qstar.natDegree : ℤ)) =
                -((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ) := by omega
            have hpow : (qK K : ℝ) ^ (-((data.α + data.β - data.Qstar.natDegree : ℕ) : ℤ)) *
                (qK K : ℝ) ^ (data.α + data.β) = (qK K : ℝ) ^ data.Qstar.natDegree := by
              rw [_root_.zpow_neg, zpow_natCast, show (qK K : ℝ) ^ (data.α + data.β) =
                (qK K : ℝ) ^ (data.α + data.β - data.Qstar.natDegree) * (qK K : ℝ) ^ data.Qstar.natDegree by
                  rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp [hqpos.ne']
            rw [hsub_int]
            linear_combination (((2 : ℝ) ^ (data.kSteps + 1) * (data.L : ℝ)) ^ (irredSuppK data.Qstar).card) * hpow.symm
          rw [ite_eq_right h0, ite_eq_right hdiv, ite_eq_right hst]; linarith
  have hdiag : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) ≤ data.diagTerm := by
    have hsum1 : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, YQ.zero_mem⟩) hnot
    rw [hsum1, mul_one, hYQ_card]; unfold FibreSplitDataK.diagTerm
    have hsub : (-(↑data.mBox - ↑data.Qstar.natDegree : ℤ)) = -((data.mBox - data.Qstar.natDegree : ℕ) : ℤ) := by
      have := data.hQdeg_lt; unfold FibreSplitDataK.mBox at *; omega
    rw [hsub, _root_.zpow_neg, zpow_natCast, one_div]
  have hdiv_b := vdc_div_prob_bound_30 data
  have hstab_b := vdc_stab_prob_bound_30 data
  have havg_const : ∀ c : ℝ, (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hYQ_card_filt]; field_simp [hYQpos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
            ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
              ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
                (if isStabDegAtK_30 data ds then (1 : ℝ) else 0) + data.walshTerm) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk => hpt_strata ds hds δk hδk)) (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (∑ ds ∈ listProd Ys, if isStabDegAtK_30 data ds then (1 : ℝ) else 0) + data.walshTerm := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
        simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by linarith

/-- **Zero-extra-step Phase-Twisted Multi-Fibre VdC Inequality (`prop_multifibre_vdc_twisted_Fq`)**:
identical RHS to untwisted `Part27b1.prop_multifibre_vdc_Fq`, valid for every `ANFDegreeLeK 2 Ψ`! -/
theorem prop_multifibre_vdc_twisted_Fq (data : FibreSplitDataK K)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    (|(subBoxTwistedSumK data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  let : Fintype (GBoxK K data.α data.β) := fintypeGBoxK K data.α data.β
  have h1 := vdc_phase_vaporization_step_twisted_K data Ψ
  have h2 := vdc_final_Qstar_and_strata_twisted_K data hΨ
  exact h1.trans (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le h2))

/-! ## §3. Phase-Twisted T-Dual Multi-Fibre VdC (Step 2, `d_ANF ≤ 2`, Zero Extra Steps) -/

/-- Phase-twisted T-dual sub-box sum over `subBoxK data.α data.β data.x₀`. -/
noncomputable def subBoxTwistedSumK_tdual (data : TDualFibreSplitDataK K)
    (Ψ : (K[X] × K[X]) → ZMod 2) : ℤ :=
  ∑ x ∈ subBoxK data.α data.β data.x₀,
    data.fR x *
      (∏ r : Fin data.t,
        chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r) x) *
      chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar x *
      signZ2 (Ψ x)

private theorem binSubgroupListK_tdual_length_30 (data : TDualFibreSplitDataK K) :
    (binSubgroupListK_tdual data).length = 3 * data.t := by
  unfold binSubgroupListK_tdual; rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil, List.map_const', List.length_finRange,
    List.sum_replicate, smul_eq_mul]; ring

private theorem binSubgroupListK_tdual_getElem_30 (data : TDualFibreSplitDataK K)
    (r : Fin data.t) (q : Fin 3) :
    (binSubgroupListK_tdual data)[3 * r.1 + q.1]'(by rw [binSubgroupListK_tdual_length_30]; omega) =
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

private theorem vdc_bin_vaporization_pt_tdual_twisted_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] (Ψ : (K[X] × K[X]) → ZMod 2)
    {ds : List (GBoxK K data.α data.β)}
    (hds : ds ∈ listProd (subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data)) :
    let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
      (((∏ r : Fin data.t,
          chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)
            (data.x₀ + gboxValK g)) *
        (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar
          (data.x₀ + gboxValK g) * signZ2 (Ψ (data.x₀ + gboxValK g))) : ℤ) : ℝ)
    |(∑ g : GBoxK K data.α data.β, deltaListR ds fBQ g) / (qK K : ℝ) ^ data.mBox| ≤
      data.E_ind +
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox| := by
  intro fBQ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
  let fB : (K[X] × K[X]) → ℤ := fun x =>
    ∏ r : Fin data.t, chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r) x
  let fQΨ : (K[X] × K[X]) → ℤ := fun x =>
    chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar x * signZ2 (Ψ x)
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
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) := by
    have h1 : ∀ g, deltaListR ds fBQ g =
        (deltaList (ds.map gboxValK) fB (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK) fQΨ (data.x₀ + gboxValK g) : ℝ) := fun g => by
      change deltaListR ds (fun u => ((fB (data.x₀ + gboxValK u) * fQΨ (data.x₀ + gboxValK u) : ℤ) : ℝ)) g = _
      rw [hdl_shift ds (fun x => fB x * fQΨ x) g, deltaList_mul]; push_cast; rfl
    simp_rw [h1]
    exact hsum_box (fun x => (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ))
  rw [hfBQ_eq]
  have hdiff_le : |(∑ x ∈ subBoxK data.α data.β data.x₀,
        (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
      (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| ≤
      (qK K : ℝ) ^ data.mBox * data.E_ind := by
    rw [← Finset.sum_sub_distrib]
    have hQ1 : ∀ x, |(deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤ 1 := fun x => by
      have h1 : ∀ y, |fQΨ y| ≤ 1 := fun y => by
        dsimp only [fQΨ]; rw [abs_mul, abs_signZ2, mul_one]
        exact abs_chiProdK_tdual_le_one _ _ _ _ _ _ _
      exact_mod_cast deltaList_abs_le_one (ds.map gboxValK) h1 x
    have htri : |∑ x ∈ subBoxK data.α data.β data.x₀,
        ((deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ) -
          (deltaList (ds.map gboxValK) fQΨ x : ℝ))| ≤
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
          (deltaList (ds.map gboxValK) fQΨ x : ℝ) - (deltaList (ds.map gboxValK) fQΨ x : ℝ) =
          -((1 : ℝ) - ∏ r : Fin data.t,
            (deltaList (ds.map gboxValK)
              (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)) x : ℝ)) *
            (deltaList (ds.map gboxValK) fQΨ x : ℝ) by ring, abs_mul, abs_neg]
      exact (mul_le_mul_of_nonneg_left (hQ1 x) (abs_nonneg _)).trans_eq (mul_one _)
    have hlen_ds : ds.length = data.kSteps := by
      rw [mem_listProd_length hds]; simp [Ys, binSubgroupListK_tdual_length_30, TDualFibreSplitDataK.kSteps]
    have h3 : ∀ r : Fin data.t, ∃ (ds_other : List (K[X] × K[X])) (δ₁ δ₂ δ₃ : K[X] × K[X]),
        (ds.map gboxValK).Perm (ds_other ++ [δ₁, δ₂, δ₃]) ∧
        δ₁ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₂ ∈ frobNormSubspaceK data.α data.β (data.B r) ∧
        δ₃ ∈ frobNormSubspaceK data.α data.β (data.B r) := by
      intro r
      have hlen_Ys : Ys.length = 3 * data.t + 1 := by simp [Ys, binSubgroupListK_tdual_length_30]
      have hlen_ds' : ds.length = 3 * data.t + 1 := hlen_ds
      have hmem_fn : ∀ q : Fin 3, gboxValK (ds[1 + (3 * r.1 + q.1)]'(by omega)) ∈
          frobNormSubspaceK data.α data.β (data.B r) := fun q => by
        have hg := mem_listProd_getElem hds (1 + (3 * r.1 + q.1)) (by omega)
        have hYg : Ys[1 + (3 * r.1 + q.1)]'(by omega) = subgroupFNK data.α data.β (data.B r) := by
          simpa [Ys, show 1 + (3 * r.1 + q.1) = (3 * r.1 + q.1) + 1 by omega] using
            binSubgroupListK_tdual_getElem_30 data r q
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
          (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox|
      ≤ |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
          (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| / (qK K : ℝ) ^ data.mBox +
        |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox| := by
        rw [abs_div, abs_div, abs_of_pos hqm_pos, ← add_div]
        have htri_top :
            |∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)| ≤
              |(∑ x ∈ subBoxK data.α data.β data.x₀,
                  (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
                (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))| +
              |∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)| := by
          simpa using abs_add_le
            ((∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK) fB x : ℝ) * (deltaList (ds.map gboxValK) fQΨ x : ℝ)) -
              ∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))
            (∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ))
        exact div_le_div_of_nonneg_right htri_top hqm_pos.le
    _ ≤ data.E_ind + |(∑ x ∈ subBoxK data.α data.β data.x₀, (deltaList (ds.map gboxValK) fQΨ x : ℝ)) / (qK K : ℝ) ^ data.mBox| :=
        add_le_add (by rw [div_le_iff₀ hqm_pos, mul_comm]; exact hdiff_le) (le_refl _)

private theorem vdc_phase_vaporization_step_tdual_twisted_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] (Ψ : (K[X] × K[X]) → ZMod 2) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    (|(subBoxTwistedSumK_tdual data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                    signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hGcard : (Fintype.card (GBoxK K data.α data.β) : ℝ) = (qK K : ℝ) ^ data.mBox := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold fintypeGBoxK TDualFibreSplitDataK.mBox
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, ← pow_add]; exact_mod_cast rfl
  have hk_eq : (binSubgroupListK_tdual data).length + 1 = data.kSteps := by
    rw [binSubgroupListK_tdual_length_30]; rfl
  let gR : GBoxK K data.α data.β → ℝ := fun g => (data.fR (data.x₀ + gboxValK g) : ℝ)
  let fBQ : GBoxK K data.α data.β → ℝ := fun g =>
    (((∏ r : Fin data.t,
        chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU (data.B r)
          (data.x₀ + gboxValK g)) *
      (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar
        (data.x₀ + gboxValK g) * signZ2 (Ψ (data.x₀ + gboxValK g))) : ℤ) : ℝ)
  have hsum_eq : (subBoxTwistedSumK_tdual data Ψ : ℝ) = ∑ g : GBoxK K data.α data.β, gR g * fBQ g := by
    cases Subsingleton.elim (fintypeGBoxK K data.α data.β) ‹Fintype (GBoxK K data.α data.β)›
    unfold subBoxTwistedSumK_tdual subBoxK; rw [Finset.sum_image]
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
  have hprod_one := listProd_weight_mul_card_30 Ys
  have hprod_nn : 0 ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod :=
    List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity)
  calc (|(subBoxTwistedSumK_tdual data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps)
      ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (data.E_ind +
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                    signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox|) :=
        hCS.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun ds hds => vdc_bin_vaporization_pt_tdual_twisted_K data Ψ hds)) hprod_nn)
    _ = data.E_ind + (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys,
            |(∑ x ∈ subBoxK data.α data.β data.x₀,
                (deltaList (ds.map gboxValK)
                  (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                    signZ2 (Ψ y)) x : ℝ)) /
              (qK K : ℝ) ^ data.mBox| := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        congr 1; rw [← mul_assoc, hprod_one, one_mul]

private def isStabDegAtK_tdual_30 (data : TDualFibreSplitDataK K)
    (ds : List (GBoxK K data.α data.β)) : Prop :=
  ∃ P ∈ irredSuppK data.Qstar, ∃ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    iterSymmDiff ((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
      (poleSetK P (data.compU P)) = ∅

private def isBadStabStepK_tdual_30 (data : TDualFibreSplitDataK K) (P : K[X])
    (pre : List (GBoxK K data.α data.β)) (y : GBoxK K data.α data.β) : Prop :=
  ∀ (hIrr : Irreducible P),
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    let Sprev := iterSymmDiff
      ((pre.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))
      (poleSetK P (data.compU P))
    Sprev.Nonempty ∧ tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK y) ∈ poleStab Sprev

private theorem vdc_stab_prob_bound_tdual_30 (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      (∑ ds ∈ listProd Ys, if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) ≤ data.stabTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hstep : ∀ P ∈ irredSuppK data.Qstar, ∀ j : Fin Ys.length, ∀ pre : List (GBoxK K data.α data.β),
      pre.length = j.1 →
      (((Finset.univ.filter (· ∈ Ys[j.1])).filter (fun y => isBadStabStepK_tdual_30 data P pre y)).card : ℝ) ≤
        ((2 : ℝ) ^ j.1 * (data.L : ℝ) *
          ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) +
            (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv)) *
        (subgroupCard (Ys[j.1]) : ℝ) := by
    intro P hP j pre hpre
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
  have hpt : ∀ ds ∈ listProd Ys, (if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) ≤
      ∑ P ∈ irredSuppK data.Qstar, ∑ j : Fin Ys.length,
        if ∃ h : j.1 < ds.length, isBadStabStepK_tdual_30 data P (ds.take j.1) ds[j.1] then (1 : ℝ) else 0 := by
    intro ds hds; by_cases hst : isStabDegAtK_tdual_30 data ds
    · rw [ite_eq_left hst]; obtain ⟨P, hP, hIrr, hemp⟩ := hst
      let : Fact (Irreducible P) := ⟨hIrr⟩
      let : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      have hUne : (poleSetK P (data.compU P)).Nonempty := Finset.Nonempty.image (data.hQ_good P hP).2.2.2.1 _
      obtain ⟨j, hjne, hjmem⟩ := exists_mem_poleStab_of_iterSymmDiff_empty _ hUne hemp
      have hlen_ds : ds.length = Ys.length := mem_listProd_length hds
      have hjlt : j.1 < Ys.length := by have := j.2; simp [hlen_ds] at this; exact this
      have hj_ok : ∃ h : j.1 < ds.length, isBadStabStepK_tdual_30 data P (ds.take j.1) ds[j.1] := by
        refine ⟨by omega, fun _ => ?_⟩
        have h1 : (((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P))).take j.1) =
            ((ds.take j.1).map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)) := by
          rw [List.map_take, List.map_take]
        have h2 : ((ds.map gboxValK).map (tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P)))[j.1] =
            tdualPoleCoordK P (data.compγ P) (data.compIsTdiv P) (gboxValK ds[j.1]) := by simp
        rw [h1] at hjne hjmem; rw [h2] at hjmem; exact ⟨hjne, hjmem⟩
      have hle1 : (1 : ℝ) ≤ ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual_30 data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0 := by
        have hterm := Finset.single_le_sum (f := fun i : Fin Ys.length =>
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual_30 data P (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ (⟨j.1, hjlt⟩ : Fin Ys.length))
        rwa [ite_eq_left hj_ok] at hterm
      exact hle1.trans (Finset.single_le_sum (f := fun Q => ∑ i : Fin Ys.length,
          if ∃ h : i.1 < ds.length, isBadStabStepK_tdual_30 data Q (ds.take i.1) ds[i.1] then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) hP)
    · rw [ite_eq_right hst]
      exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hmain := listProd_union_prob_le_30 Ys (irredSuppK data.Qstar)
    (isStabDegAtK_tdual_30 data) (isBadStabStepK_tdual_30 data)
    (fun _ j => (2 : ℝ) ^ j.1 * (data.L : ℝ) *
      ((qK K : ℝ) ^ (-(data.j₀ : ℤ)) + (qK K : ℝ) ^ (-(data.mBox - 2 * data.R.natDegree : ℤ)) + data.maxBinInv))
    hpt hstep
  have hgeom : (∑ j : Fin Ys.length, (2 : ℝ) ^ j.1) ≤ (2 : ℝ) ^ data.kSteps := by
    have hlen : Ys.length = data.kSteps := by simp [Ys, binSubgroupListK_tdual_length_30, TDualFibreSplitDataK.kSteps]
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

private theorem vdc_final_Qstar_and_strata_tdual_twisted_K (data : TDualFibreSplitDataK K)
    [Fintype (GBoxK K data.α data.β)] {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    let Ys := subgroupRK data.α data.β data.R :: binSubgroupListK_tdual data
    ((Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
      ∑ ds ∈ listProd Ys,
        |(∑ x ∈ subBoxK data.α data.β data.x₀,
            (deltaList (ds.map gboxValK)
              (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                signZ2 (Ψ y)) x : ℝ)) /
          (qK K : ℝ) ^ data.mBox|) ^ 2 ≤
      data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by
  intro Ys
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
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
  have hprod_one := listProd_weight_mul_card_30 Ys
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
              (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
                signZ2 (Ψ y)) x : ℝ)) /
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
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y)) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox|) (fun _ _ => abs_nonneg _) 1
    simp only [pow_one] at hjen
    rw [hprod_eq_inv, one_div_mul_eq_div]; refine hjen.trans ?_
    rw [div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds => ?_)) (by positivity)
    let fds : GBoxK K data.α data.β → ℝ := fun g =>
      (deltaList (ds.map gboxValK)
        (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
          signZ2 (Ψ y))
        (data.x₀ + gboxValK g) : ℝ)
    have hcs1 := weightedSubgroupCS_step YQ (fun _ => 1) fds (fun _ => by simp) (fun _ _ _ => rfl)
    simp only [one_mul, hGcard] at hcs1
    rw [hsum_box (fun x => (deltaList (ds.map gboxValK)
      (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
        signZ2 (Ψ y)) x : ℝ))] at hcs1
    refine hcs1.trans_eq ?_; congr 1
    refine Finset.sum_congr rfl (fun δk _ => ?_)
    have hlen2 : 2 ≤ (ds.map gboxValK ++ [gboxValK δk]).length := by
      have hlen := mem_listProd_length hds
      simp only [Ys, List.length_append, List.length_map,
        List.length_cons, binSubgroupListK_tdual_length_30] at hlen ⊢
      omega
    obtain ⟨c, hc1, hc_eq⟩ := deltaList_signZ2_const hlen2 hΨ
    have heq_in : ∀ g, deltaOneR δk fds g =
        (c : ℝ) * (deltaList (ds.map gboxValK ++ [gboxValK δk])
          (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar)
          (data.x₀ + gboxValK g) : ℝ) := fun g => by
      dsimp only [deltaOneR, fds]
      have hstep : deltaOne (gboxValK δk)
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y)))
          (data.x₀ + gboxValK g) =
          deltaList (ds.map gboxValK ++ [gboxValK δk])
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar)
            (data.x₀ + gboxValK g) * c := by
        rw [← deltaList_nil (deltaOne _ _), ← deltaList_cons, ← deltaList_append, deltaList_mul, hc_eq]
      have hadd : (data.x₀ + gboxValK g) + gboxValK δk = data.x₀ + gboxValK (g + δk) := by
        rw [gboxValK_add, add_assoc]
      have hcast : ((deltaOne (gboxValK δk)
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y)))
          (data.x₀ + gboxValK g) : ℤ) : ℝ) =
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y))
            (data.x₀ + gboxValK g) : ℝ) *
          (deltaList (ds.map gboxValK)
            (fun y => chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar y *
              signZ2 (Ψ y))
            (data.x₀ + gboxValK (g + δk)) : ℝ) := by
        unfold deltaOne; rw [hadd]; push_cast; rfl
      rw [← hcast, hstep]; push_cast; ring
    simp_rw [heq_in]
    rw [hsum_box (fun x => (c : ℝ) * (deltaList (ds.map gboxValK ++ [gboxValK δk])
      (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)),
      ← Finset.mul_sum, mul_div_assoc, abs_mul, show |(c : ℝ)| = 1 by exact_mod_cast hc1, one_mul]
  let isDivDeg : GBoxK K data.α data.β → Prop := fun δk =>
    δk ≠ 0 ∧ ∃ P ∈ irredSuppK data.Qstar, P ∣ (gboxValK δk).2
  have hpt_strata : ∀ ds ∈ listProd Ys, ∀ δk ∈ Finset.univ.filter (· ∈ YQ),
      |(∑ x ∈ subBoxK data.α data.β data.x₀,
          (deltaList (ds.map gboxValK ++ [gboxValK δk])
            (chiProdK_tdual data.compγ data.compIsTdiv data.compCaff data.compM data.compU data.Qstar) x : ℝ)) /
        (qK K : ℝ) ^ data.mBox| ≤
        (if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
          (if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) + data.walshTerm := by
    intro ds hds δk hδk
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
      have h2 : 0 ≤ if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      linarith
    · by_cases hdiv : isDivDeg δk
      · rw [ite_eq_left hdiv, ite_eq_right h0]
        have h2 : 0 ≤ if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0 := by split_ifs <;> norm_num
        linarith
      · by_cases hst : isStabDegAtK_tdual_30 data ds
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
            simp [Ys, binSubgroupListK_tdual_length_30, TDualFibreSplitDataK.kSteps]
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
  have hdiv_b : (1 / (subgroupCard YQ : ℝ)) *
      (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤ data.divTerm := by
    have hsum_le : (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) ≤
        ∑ P ∈ irredSuppK data.Qstar,
          (((frobNormSubspaceK data.α data.β data.Qstar).filter (fun δ => δ ≠ 0 ∧ P ∣ δ.2)).card : ℝ) := by
      calc _ ≤ ∑ δk ∈ Finset.univ.filter (· ∈ YQ), ∑ P ∈ irredSuppK data.Qstar,
                if δk ≠ 0 ∧ P ∣ (gboxValK δk).2 then (1 : ℝ) else 0 := by
            refine Finset.sum_le_sum (fun δk _ => ?_)
            by_cases h : isDivDeg δk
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
  have hstab_b := vdc_stab_prob_bound_tdual_30 data
  have havg_const : ∀ c : ℝ,
      (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod * (∑ _ds ∈ listProd Ys, c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hprod_one, one_mul]
  have havg_Q : ∀ c : ℝ, (1 / (subgroupCard YQ : ℝ)) * (∑ _δk ∈ Finset.univ.filter (· ∈ YQ), c) = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hYQ_card_filt]; field_simp [hYQpos.ne']
  calc _ ≤ (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          ∑ ds ∈ listProd Ys, (1 / (subgroupCard YQ : ℝ)) *
            ∑ δk ∈ Finset.univ.filter (· ∈ YQ),
              ((if δk = 0 then (1 : ℝ) else 0) + (if isDivDeg δk then (1 : ℝ) else 0) +
                (if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) + data.walshTerm) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun ds hds =>
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun δk hδk => hpt_strata ds hds δk hδk)) (by positivity))) hprod_nn)
    _ = (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if δk = 0 then (1 : ℝ) else 0) +
        (1 / (subgroupCard YQ : ℝ)) * (∑ δk ∈ Finset.univ.filter (· ∈ YQ), if isDivDeg δk then (1 : ℝ) else 0) +
        (Ys.map (fun Y => (1 : ℝ) / (subgroupCard Y : ℝ))).prod *
          (∑ ds ∈ listProd Ys, if isStabDegAtK_tdual_30 data ds then (1 : ℝ) else 0) + data.walshTerm := by
        simp_rw [Finset.sum_add_distrib, mul_add, havg_Q]
        simp_rw [Finset.sum_add_distrib, mul_add, havg_const]
    _ ≤ data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm := by linarith

/-- **Zero-extra-step Phase-Twisted T-Dual Multi-Fibre VdC Inequality (`prop_multifibre_vdc_tdual_twisted_Fq`)**:
identical RHS to untwisted `Part29a.prop_multifibre_vdc_tdual_Fq`, valid for every `ANFDegreeLeK 2 Ψ`! -/
theorem prop_multifibre_vdc_tdual_twisted_Fq (data : TDualFibreSplitDataK K)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    (|(subBoxTwistedSumK_tdual data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  let : Fintype (GBoxK K data.α data.β) := fintypeGBoxK K data.α data.β
  have h1 := vdc_phase_vaporization_step_tdual_twisted_K data Ψ
  have h2 := vdc_final_Qstar_and_strata_tdual_twisted_K data hΨ
  exact h1.trans (add_le_add (le_refl _) (Real.le_sqrt_of_sq_le h2))

/-- Root-extracted `tdualSplitVdCRhsK`-shaped bound on `|subBoxTwistedSumK_tdual data Ψ| / q^{mBox}`. -/
theorem subBoxTwistedSumK_tdual_avg_le (data : TDualFibreSplitDataK K)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    |(subBoxTwistedSumK_tdual data Ψ : ℝ)| / (qK K : ℝ) ^ data.mBox ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
  have hvdc := prop_multifibre_vdc_tdual_twisted_Fq data hΨ
  have hle := Real.rpow_le_rpow (by positivity) hvdc
    (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
  exact hle

/-! ## §4. Phase-Twisted Fibre Sums, Full-Space Averages & Step-1 Good-Row `O(m^{-3})` Bounds -/

/-- Phase-twisted even-degree fibre sum on `F₀ ∈ MonicDegK K m` for fixed `F₁ ∈ K[X]`. -/
noncomputable def evenPhaseFibreSumK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₁ : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ F₀ : MonicDegK K m,
    (∏ i : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2))

/-- Phase-twisted odd-degree fibre sum on `F₀ ∈ degreeLT K (m + 1)` for fixed `F₁ ∈ K[X]`. -/
noncomputable def oddPhaseFibreSumK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₁ : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  ∑ F₀ : Polynomial.degreeLT K (m + 1),
    (∏ i : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2))

/-- Phase-twisted full even-degree `L¹` fibre average (`deg F = 2m`) over `K[X]`. -/
noncomputable def evenFullSpacePhaseFibreL1K {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) : ℝ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  (1 / (qK K : ℝ) ^ m) *
    ∑ F₁ : Polynomial.degreeLT K m, (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m

/-- Phase-twisted full odd-degree `L¹` fibre average (`deg F = 2m + 1`) over `K[X]`. -/
noncomputable def oddFullSpacePhaseFibreL1K {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) : ℝ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  (1 / (qK K : ℝ) ^ m) *
    ∑ F₁ : MonicDegK K m, (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1)

/-- Unified phase-twisted full-space `L¹` fibre average for any degree `n` over `K[X]`. -/
noncomputable def fullSpacePhaseFibreL1K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (Φ : K[X] → ZMod 2) : ℝ :=
  if Even n then evenFullSpacePhaseFibreL1K h (n / 2) Φ else oddFullSpacePhaseFibreL1K h (n / 2) Φ

/-- Phase-twisted full-space Chowla correlation `(1 / q^n) ∑_{F ∈ MonicDegK K n} (∏ μ(F + h_j)) (-1)^{Φ(F)}`. -/
noncomputable def fullSpacePhaseCorrK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (Φ : K[X] → ZMod 2) : ℝ :=
  letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  (1 / (qK K : ℝ) ^ n) *
    ((∑ F : MonicDegK K n, (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1) : ℤ) : ℝ)

/-- Walsh-twisted full-space `L¹` fibre average for any additive character `γ : K[X] →+ ZMod 2`. -/
noncomputable def fullSpaceWalshFibreL1K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (γ : K[X] →+ ZMod 2) : ℝ :=
  fullSpacePhaseFibreL1K K h n γ

/-- Full-space Walsh coefficient `(1 / q^n) ∑_{F ∈ MonicDegK K n} (∏ μ(F + h_j)) (-1)^{γ(F)}`. -/
noncomputable def fullSpaceWalshCorrK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (γ : K[X] →+ ZMod 2) : ℝ :=
  fullSpacePhaseCorrK K h n γ

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_le_one_30 {L : ℕ} (f : Fin L → K[X]) :
    |∏ i : Fin L, muK (f i)| ≤ 1 := by
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (f a)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f a)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact hgen Finset.univ

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_mul_signZ2_le_one_30 {L : ℕ} (f : Fin L → K[X]) (a : ZMod 2) :
    |(∏ i : Fin L, muK (f i)) * signZ2 a| ≤ 1 := by
  rw [abs_mul, abs_signZ2, mul_one]; exact abs_prod_muK_le_one_30 f

theorem evenFullSpacePhaseFibreL1K_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) : evenFullSpacePhaseFibreL1K h m Φ ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold evenFullSpacePhaseFibreL1K
  have hpt : ∀ F₁ : Polynomial.degreeLT K m,
      (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤ 1 := fun F₁ => by
    rw [div_le_one (by positivity)]
    have h1 : |evenPhaseFibreSumK h m Φ F₁.1| ≤ (qK K : ℤ) ^ m := by
      unfold evenPhaseFibreSumK
      calc _ ≤ ∑ _F₀ : MonicDegK K m, (1 : ℤ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun _ _ => abs_prod_muK_mul_signZ2_le_one_30 _ _))
        _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
    exact_mod_cast h1
  calc _ ≤ (1 / (qK K : ℝ) ^ m) * ∑ _F₁ : Polynomial.degreeLT K m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hpt F₁)) (by positivity)
    _ = 1 := by simp [card_degreeLTK, hqpos.ne']

theorem oddFullSpacePhaseFibreL1K_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) : oddFullSpacePhaseFibreL1K h m Φ ≤ 1 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold oddFullSpacePhaseFibreL1K
  have hpt : ∀ F₁ : MonicDegK K m,
      (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤ 1 := fun F₁ => by
    rw [div_le_one (by positivity)]
    have h1 : |oddPhaseFibreSumK h m Φ F₁.1| ≤ (qK K : ℤ) ^ (m + 1) := by
      unfold oddPhaseFibreSumK
      calc _ ≤ ∑ _F₀ : Polynomial.degreeLT K (m + 1), (1 : ℤ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum (fun _ _ => abs_prod_muK_mul_signZ2_le_one_30 _ _))
        _ = (qK K : ℤ) ^ (m + 1) := by simp [card_degreeLTK]
    exact_mod_cast h1
  calc _ ≤ (1 / (qK K : ℝ) ^ m) * ∑ _F₁ : MonicDegK K m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hpt F₁)) (by positivity)
    _ = 1 := by simp [card_monicDegK, hqpos.ne']

/-- Triangle inequality: `|fullSpacePhaseCorrK K h n Φ| ≤ fullSpacePhaseFibreL1K K h n Φ`. -/
theorem abs_fullSpacePhaseCorrK_le_fullSpacePhaseFibreL1K {L : ℕ} (h : Fin L → K[X])
    (n : ℕ) (Φ : K[X] → ZMod 2) :
    |fullSpacePhaseCorrK K h n Φ| ≤ fullSpacePhaseFibreL1K K h n Φ := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold fullSpacePhaseCorrK fullSpacePhaseFibreL1K
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hnm_ex : ∃ m, n = 2 * m := by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩
    obtain ⟨m, rfl⟩ := hnm_ex
    let _ : Fintype (MonicDegK K (2 * m)) := fintypeMonicDegK K (2 * m)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : MonicDegK K (2 * m), (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1)) =
        ∑ F₁ : Polynomial.degreeLT K m, evenPhaseFibreSumK h m Φ F₁.1 := by
      have heq := Fintype.sum_equiv (frobSplitEquivEvenK (K := K) m)
        (fun F => (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1))
        (fun p => (∏ i : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        (fun F => by
          have hsp := (frobenius_split_exists_K F.1).symm
          simp only [frobSplitEquivEvenK, Equiv.coe_fn_mk]
          congr 1
          · exact Finset.prod_congr rfl (fun i _ => by conv_lhs => rw [← hsp])
          · congr 1; conv_lhs => rw [← hsp])
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m))]
    unfold evenFullSpacePhaseFibreL1K
    have hpow : (qK K : ℝ) ^ (2 * m) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ m := by rw [two_mul, pow_add]
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (qK K : ℝ) ^ m) * ((∑ i : Polynomial.degreeLT K m, (|evenPhaseFibreSumK h m Φ i.1| : ℝ)) / (qK K : ℝ) ^ m) =
        (∑ i : Polynomial.degreeLT K m, (|evenPhaseFibreSumK h m Φ i.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ m) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _
  · rw [ite_eq_right hev]
    rw [Nat.not_even_iff_odd] at hev
    obtain ⟨m, rfl⟩ := hev
    let _ : Fintype (MonicDegK K (2 * m + 1)) := fintypeMonicDegK K (2 * m + 1)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : MonicDegK K (2 * m + 1), (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1)) =
        ∑ F₁ : MonicDegK K m, oddPhaseFibreSumK h m Φ F₁.1 := by
      have heq := Fintype.sum_equiv (frobSplitEquivOddK (K := K) m)
        (fun F => (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1))
        (fun p => (∏ i : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        (fun F => by
          have hsp := (frobenius_split_exists_K F.1).symm
          simp only [frobSplitEquivOddK, Equiv.coe_fn_mk]
          congr 1
          · exact Finset.prod_congr rfl (fun i _ => by conv_lhs => rw [← hsp])
          · congr 1; conv_lhs => rw [← hsp])
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m + 1))]
    unfold oddFullSpacePhaseFibreL1K
    have hpow : (qK K : ℝ) ^ (2 * m + 1) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (qK K : ℝ) ^ m) * ((∑ i : MonicDegK K m, (|oddPhaseFibreSumK h m Φ i.1| : ℝ)) / (qK K : ℝ) ^ (m + 1)) =
        (∑ i : MonicDegK K m, (|oddPhaseFibreSumK h m Φ i.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1)) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _

/-- Phase-twisted direct sub-box VdC bridge for any `ANFDegreeLeK 2 Ψ` and `AdmissibleSplitK`. -/
theorem subBox_twisted_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {F₁ : K[X]} (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : K[X] × K[X])
    (εof : K[X] → K[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) x₀, ∀ v ∈ fibreShiftsK h, ∀ u ∈ uShiftsAtK h v,
      muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcanK (F₁ + v) u x *
          ∏ P ∈ irredSuppK (sqfreePartK (F₁ + v)), chiMultiPK (F₁ + v) {u} P x)
    (S : AdmissibleSplitK h F₁ m_box j₀)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    (|∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) x₀,
        (((∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) * signZ2 (Ψ x) : ℤ) : ℝ)|) ≤
      splitVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  obtain ⟨ε, fR, hε1, hfR1, hfR_per, hloc, hfac⟩ :=
    multi_fibre_crt_split_K hinj hM_pos εof hε_abs hsingle S.hbadR S.hsqfR
      S.hBs_mon S.hQmon S.hBs_pw S.hBsR S.hQR S.hBsQ S.hcover S.hsub
  let vOf : K[X] → K[X] := fun P =>
    if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))
    then Classical.choose hex else 0
  let Mof : K[X] → K[X] := fun P => F₁ + vOf P
  let Uof : K[X] → Finset K[X] := fun P => uShiftsAtK h (vOf P)
  have hBpm : S.Bs.prod.Monic := by
    have aux : ∀ l : List K[X], (∀ B ∈ l, B.Monic) → l.prod.Monic := fun l => by
      induction l with
      | nil => intro _; exact Polynomial.monic_one
      | cons B rest ih => intro hm; exact (hm B List.mem_cons_self).mul (ih (fun Q hQ => hm Q (List.mem_cons_of_mem B hQ)))
    exact aux S.Bs S.hBs_mon
  let data : FibreSplitDataK K := {
    α := α, β := β, hbal := hbal, x₀ := x₀, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar, fR := fR, compM := Mof, compU := Uof,
    hRm := S.hRm, hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := hfR1,
    hfR_inv := fun x t₁ t₂ => hfR_per x (S.R * t₁, S.R * t₂) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩,
    hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
    hQmon := S.hQmon, hQsqf := S.hQsqf,
    hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
    hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
    hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
    hQ_good := fun P hP => by
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
      exact ⟨h1, h2, S.hQ_large P hP, Finset.card_pos.mp h3, h4, h5⟩,
    hB_U := fun r P hP => by
      have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩
      exact (hloc P hPmem).2.2.2.1 }
  have hsum_abs : |∑ x ∈ subBoxK α β x₀,
      (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) * signZ2 (Ψ x)| =
      |subBoxTwistedSumK data Ψ| := by
    have hprod_fin : ∀ x, (S.Bs.map (fun B => chiProdK Mof Uof B x)).prod =
        ∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x := fun x => by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp) (fun i _ _ => by simp)
    have hsum_eq : (∑ x ∈ subBoxK α β x₀,
        (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) * signZ2 (Ψ x)) =
        ε * subBoxTwistedSumK data Ψ := by
      unfold subBoxTwistedSumK; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hfac x hx, hprod_fin x]; dsimp only [data]; ring
    rw [hsum_eq, abs_mul, hε1, one_mul]
  have hvdc := prop_multifibre_vdc_twisted_Fq data hΨ
  have hmBox : data.mBox = m_box := hαβ
  have hpow_le : ((|subBoxTwistedSumK data Ψ| : ℝ) / (qK K : ℝ) ^ m_box) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
    simpa [hmBox] using hvdc
  have hroot : (|subBoxTwistedSumK data Ψ| : ℝ) / (qK K : ℝ) ^ m_box ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
    have hle := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
    exact hle
  have hsum_absR : |∑ x ∈ subBoxK α β x₀,
      (((∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) * signZ2 (Ψ x) : ℤ) : ℝ)| =
      (|subBoxTwistedSumK data Ψ| : ℝ) := by
    rw [← Int.cast_sum, ← Int.cast_abs, hsum_abs, Int.cast_abs]
  rw [hsum_absR, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
  refine hroot.trans_eq ?_
  unfold splitVdCRhsK FibreSplitDataK.E_ind FibreSplitDataK.diagTerm FibreSplitDataK.divTerm
    FibreSplitDataK.stabTerm FibreSplitDataK.walshTerm FibreSplitDataK.maxBinInv
    FibreSplitDataK.omegaStar FibreSplitDataK.kSteps
  simp only [hmBox]; rfl

/-- Phase-twisted even-degree top-slice fibre bound via `AdmissibleSplitK`. -/
theorem even_twisted_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    (c : Kˣ) {m Kcod j₀ : ℕ} (hK1 : 1 ≤ Kcod) (hKm : 2 * Kcod + 2 + shiftMaxDegK h ≤ m)
    {M : MonicDegK K (m - Kcod)} (hHK : shiftMaxDegK h + 1 ≤ m - Kcod)
    (S : AdmissibleSplitK (fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i) M.1 (m - (2 * Kcod - 1)) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ (Polynomial.C (c : K) * M.1)| : ℝ) / (qK K : ℝ) ^ m ≤ splitVdCRhsK S := by
  let hc_fn : Fin L → K[X] := fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i
  have hcinv : (c : K)⁻¹ ≠ 0 := inv_ne_zero c.ne_zero
  have hcinv2 : (c : K)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hcinv
  have hinj_c : Function.Injective hc_fn := fun i j hij =>
    hinj (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcinv2) hij)
  have hsp_c : ∀ i : Fin L, split0K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split0K (h i) ∧
      split1K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split1K (h i) := fun i => by
    apply frobenius_split_unique_K
    rw [← frobenius_split_exists_K (hc_fn i), mul_pow, mul_pow, ← Polynomial.C_pow]
    dsimp only [hc_fn]
    conv_lhs => rw [frobenius_split_exists_K (h i)]
    ring
  have hmax_c : shiftMaxDegK hc_fn ≤ shiftMaxDegK h := by
    unfold shiftMaxDegK; refine Finset.sup_le (fun i _ => ?_)
    have h0 := (splitK_deg_le_shiftMaxDegK h i).1
    have h1 := (splitK_deg_le_shiftMaxDegK h i).2
    have hd0 : (split0K (hc_fn i)).natDegree ≤ (split0K (h i)).natDegree := by
      rw [(hsp_c i).1]; exact Polynomial.natDegree_C_mul_le _ _
    have hd1 : (split1K (hc_fn i)).natDegree ≤ (split1K (h i)).natDegree := by
      rw [(hsp_c i).2]; exact Polynomial.natDegree_C_mul_le _ _
    exact max_le (hd0.trans h0) (hd1.trans h1)
  have hM_pos : ∀ v ∈ fibreShiftsK hc_fn, (M.1 + v).Monic ∧ 1 ≤ (M.1 + v).natDegree ∧ (M.1 + v).natDegree = m - Kcod := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (hc_fn i)).natDegree < m - Kcod := by
      have := (splitK_deg_le_shiftMaxDegK hc_fn i).2; omega
    have hlt : (split1K (hc_fn i)).degree < M.1.degree := by
      rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hdeg : (M.1 + split1K (hc_fn i)).natDegree = m - Kcod := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hvd), M.2.2]
    exact ⟨M.2.1.add_of_left hlt, by omega, hdeg⟩
  have hsum_sc : evenPhaseFibreSumK h m Φ (Polynomial.C (c : K) * M.1) =
      letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
      ∑ F₀ : MonicDegK K m,
        (∏ i : Fin L, muK ((Polynomial.C (c : K)⁻¹ * F₀.1) ^ 2 + Polynomial.X * M.1 ^ 2 + hc_fn i)) *
          signZ2 (Φ ((Polynomial.C (c : K) * (Polynomial.C (c : K)⁻¹ * F₀.1)) ^ 2 +
            Polynomial.X * (Polynomial.C (c : K) * M.1) ^ 2)) := by
    unfold evenPhaseFibreSumK
    refine Finset.sum_congr rfl (fun F₀ _ => ?_)
    congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← muK_C_mul hcinv2 (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C (c : K) * M.1) ^ 2 + h i)]
      congr 1; dsimp only [hc_fn]
      have hcc : Polynomial.C ((c : K)⁻¹ ^ 2) * (Polynomial.C (c : K)) ^ 2 = 1 := by
        rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ c.ne_zero, one_pow, map_one]
      rw [Polynomial.C_pow] at hcc
      rw [mul_pow, mul_pow, Polynomial.C_pow]
      linear_combination (Polynomial.X * M.1 ^ 2) * hcc
    · congr 2; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  rw [hsum_sc, Int.cast_sum]
  refine abs_sum_monicDegK_le_subBox_avg_scaled (m := m) (Kcod := Kcod) hK1 (by omega) c.ne_zero
    (fun G => (∏ i : Fin L, muK (G ^ 2 + Polynomial.X * M.1 ^ 2 + hc_fn i)) *
      signZ2 (Φ ((Polynomial.C (c : K) * G) ^ 2 + Polynomial.X * (Polynomial.C (c : K) * M.1) ^ 2)))
    (splitVdCRhsK S) (fun F₀_base => ?_)
  set α := (m - (2 * Kcod - 1) + 1) / 2; set β := (m - (2 * Kcod - 1)) / 2
  have hαβ : α + β = m - (2 * Kcod - 1) := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  refine subBox_twisted_avg_le_splitVdCRhs_K hinj_c (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    (splitPairK (Polynomial.C (c : K)⁻¹ * F₀_base.1))
    (fun v _ => evenInfSignK F₀_base.1 (Polynomial.C (c : K) * (M.1 + v)))
    (fun v _ => abs_evenInfSignK _ _) (fun x hx v hv u hu => ?_) S
    (quad_step1_pullback_anf2 hΦ (c : K) (Polynomial.C (c : K) * M.1))
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  have hud : (split0K (hc_fn i)).natDegree ≤ shiftMaxDegK h := le_trans (splitK_deg_le_shiftMaxDegK hc_fn i).1 hmax_c
  rw [mem_subBoxK_iff] at hx
  set x₀ := splitPairK (Polynomial.C (c : K)⁻¹ * F₀_base.1)
  set δp : K[X] × K[X] := (x.1 + x₀.1, x.2 + x₀.2)
  have hδ0 : δp ∈ subBoxK α β 0 := by rw [mem_subBoxK_iff]; simpa [δp] using hx
  have hδmem : frobNormMapK δp ∈ Polynomial.degreeLT K (m - (2 * Kcod - 1)) := by
    have := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase δp).mp hδ0; rwa [hαβ] at this
  set δ' := Polynomial.C (c : K) * frobNormMapK δp + Polynomial.C (c : K) * split0K (hc_fn i)
  have hF0_eq : Polynomial.C (c : K)⁻¹ * (F₀_base.1 + δ') = frobNormMapK x + split0K (hc_fn i) := by
    have hx_eq : x = x₀ + δp := Prod.ext
      (by dsimp only [δp]; calc x.1 = x.1 + (x₀.1 + x₀.1) := by rw [add_self_polyK, add_zero]
        _ = x₀.1 + (x.1 + x₀.1) := by ring)
      (by dsimp only [δp]; calc x.2 = x.2 + (x₀.2 + x₀.2) := by rw [add_self_polyK, add_zero]
        _ = x₀.2 + (x.2 + x₀.2) := by ring)
    have hfx : frobNormMapK x = Polynomial.C (c : K)⁻¹ * F₀_base.1 + frobNormMapK δp := by
      conv_lhs => rw [hx_eq, frobNormMapK_add, frobNormMapK_splitPairK]
    rw [hfx]; dsimp only [δ']
    have hcc : Polynomial.C (c : K)⁻¹ * Polynomial.C (c : K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ c.ne_zero, map_one]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hcc, one_mul, one_mul, add_assoc]
  have hδ'_deg : δ'.natDegree ≤ m - 2 * Kcod := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    by_cases h0 : frobNormMapK δp = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have h1 := natDegree_lt_of_mem_degreeLTK hδmem h0; omega
  exact single_crt_split_of_sign_K (hM_pos v hv).1 _ _ (fun W hcop hW => by
    have hcop' : IsCoprime (F₀_base.1 + δ') (M.1 + v) := by
      have hsc : F₀_base.1 + δ' = Polynomial.C (c : K) * (frobNormMapK x + split0K (hc_fn i)) := by
        rw [← hF0_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
      rw [hsc]
      have hcopC : IsCoprime (Polynomial.C (c : K)) (M.1 + v) :=
        ⟨Polynomial.C (c : K)⁻¹, 0, by rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ c.ne_zero, map_one]⟩
      exact hcopC.mul_left hcop
    have hmu_eq : muK ((frobNormMapK x + split0K (hc_fn i)) ^ 2 + Polynomial.X * (M.1 + v) ^ 2) =
        muK ((F₀_base.1 + δ') ^ 2 + Polynomial.X * (Polynomial.C (c : K) * (M.1 + v)) ^ 2) := by
      rw [← muK_C_mul hcinv2 ((F₀_base.1 + δ') ^ 2 + Polynomial.X * (Polynomial.C (c : K) * (M.1 + v)) ^ 2)]
      congr 1; rw [← hF0_eq]
      have hcc : Polynomial.C ((c : K)⁻¹ ^ 2) * (Polynomial.C (c : K)) ^ 2 = 1 := by
        rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ c.ne_zero, one_pow, map_one]
      rw [mul_pow, mul_pow, ← Polynomial.C_pow]; linear_combination -(Polynomial.X * (M.1 + v) ^ 2) * hcc
    rw [hmu_eq]; rw [← hF0_eq] at hW ⊢
    exact muK_frob_single_even F₀_base.2.1 F₀_base.2.2 c.ne_zero (hM_pos v hv).1 (hM_pos v hv).2.2 rfl
      (by have := (hM_pos v hv).2.2; omega) (by have := (hM_pos v hv).2.2; omega) hcop' hW)

/-- Phase-twisted odd-degree fibre bound via `AdmissibleSplitK`. -/
theorem odd_twisted_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hmH : shiftMaxDegK h + 1 ≤ m) {F₁ : MonicDegK K m}
    (S : AdmissibleSplitK h F₁.1 (m + 1) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤ splitVdCRhsK S := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hM_pos : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := by have := (splitK_deg_le_shiftMaxDegK h i).2; omega
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hdeg : (F₁.1 + split1K (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]
    exact ⟨F₁.2.1.add_of_left hlt, by omega, hdeg⟩
  set α := (m + 1 + 1) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hsum_eq : oddPhaseFibreSumK h m Φ F₁.1 =
      ∑ x ∈ subBoxK α β 0,
        (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
          signZ2 (Φ (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
    unfold oddPhaseFibreSumK
    refine Finset.sum_bij (fun F₀ _ => splitPairK F₀.1) ?_ ?_ ?_ (fun F₀ _ => by rw [frobNormMapK_splitPairK])
    · intro F₀ _
      exact (mem_subBoxK_zero_iff_frobNormMapK_mem hcase _).mpr (by rw [hαβ, frobNormMapK_splitPairK]; exact F₀.2)
    · intro a _ b _ heq
      exact Subtype.ext (by rw [← frobNormMapK_splitPairK a.1, ← frobNormMapK_splitPairK b.1, heq])
    · intro x hx
      have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase x).mp hx; rw [hαβ] at hm'
      exact ⟨⟨frobNormMapK x, hm'⟩, Finset.mem_univ _, splitPairK_frobNormMapK x⟩
  rw [hsum_eq, div_le_iff₀ (by positivity), Int.cast_sum]
  dsimp only [α, β]
  have hΨ : ANFDegreeLeK 2 (fun x : K[X] × K[X] => Φ (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
    have h1 := quad_step1_pullback_anf2 hΦ (1 : K) F₁.1
    simpa only [map_one, one_mul] using h1
  refine subBox_twisted_avg_le_splitVdCRhs_K hinj (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    0 (fun _ _ => oddInfSignK K m) (fun _ _ => abs_oddInfSignK m) (fun x hx v hv u hu => ?_) S hΨ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  have hud : (split0K (h i)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h i).1
  have hfx_mem : frobNormMapK x ∈ Polynomial.degreeLT K (m + 1) := by
    have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase x).mp hx; rwa [hαβ] at hm'
  have hle_m : (frobNormMapK x + split0K (h i)).natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have := natDegree_lt_of_mem_degreeLTK hfx_mem h0; omega
  exact single_crt_split_of_sign_K (hM_pos v hv).1 _ _ (fun W hcop hW =>
    muK_frob_single_odd (by omega) hle_m (hM_pos v hv).1 (hM_pos v hv).2.2 hcop hW)

private theorem largePrimesK_sum_le_30 {L d j₀ : ℕ} (h : Fin L → K[X]) {M : K[X]}
    (hM_mon : ∀ v ∈ fibreShiftsK h, (M + v).Monic ∧ (M + v).natDegree = d) :
    (∑ P ∈ largePrimesK h M j₀, P.natDegree) ≤ L * d := by
  have hsum_biUnion : ∀ (s : Finset K[X]) (t : K[X] → Finset K[X]),
      (∑ x ∈ s.biUnion t, x.natDegree) ≤ ∑ i ∈ s, ∑ x ∈ t i, x.natDegree := fun s t => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := Polynomial.natDegree); omega
  calc (∑ P ∈ largePrimesK h M j₀, P.natDegree)
      ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (M + v))).filter
          (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h)), P.natDegree := hsum_biUnion _ _
    _ ≤ ∑ _v ∈ fibreShiftsK h, d := Finset.sum_le_sum (fun v hv => by
        set Ssf := irredSuppK (sqfreePartK (M + v))
        calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (sqfreePartK (M + v)).natDegree := by
              rw [sqfreePartK_eq_prod_irredSuppK,
                Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
          _ ≤ d := by
              rw [← (hM_mon v hv).2]
              exact Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK (M + v), monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v hv).1⟩
                (hM_mon v hv).1.ne_zero)
    _ = (fibreShiftsK h).card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L * d := Nat.mul_le_mul_right d (fibreShiftsK_card_le h)

private theorem largePrimesK_sum_ge_of_one_fibre_30 {L d mBox j₀ hstar D₀ : ℕ} (hL : 1 ≤ L)
    (h : Fin L → K[X]) {M : K[X]}
    (hM_mon : ∀ v ∈ fibreShiftsK h, (M + v).Monic ∧ (M + v).natDegree = d)
    (hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (M + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₀ (M + v)).natDegree ≤ D₀)
    (hR_le : (badShiftPolyK h).natDegree + hstar + D₀ + (mBox + 1) / 2 ≤ d) :
    (mBox + 1) / 2 ≤ ∑ P ∈ largePrimesK h M j₀, P.natDegree := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
  set Ssf := irredSuppK (sqfreePartK (M + v₀))
  set S₁ := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h))
  have htot : d = (sqfullPartK (M + v₀)).natDegree + ∑ P ∈ Ssf, P.natDegree := by
    have h1 := monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v₀ hv₀).1
    have h2 : (M + v₀).natDegree = (sqfreePartK (M + v₀)).natDegree + (sqfullPartK (M + v₀)).natDegree := by
      conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
    have h3 : (sqfreePartK (M + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      rw [sqfreePartK_eq_prod_irredSuppK]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
    rw [(hM_mon v₀ hv₀).2] at h2; omega
  have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPolyK h), P.natDegree) ≤ (badShiftPolyK h).natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
      (S := Ssf.filter (fun P => P ∣ badShiftPolyK h))
      (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1) (badShiftPolyK h)).mpr
      (fun _ hP => (Finset.mem_filter.mp hP).2)) (badShiftPolyK_ne_zero h)
    rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
  have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) ≤ D₀ := by
    have hdeg : (j0SmoothSqfK j₀ (M + v₀)).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
      unfold j0SmoothSqfK
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    rw [← hdeg]; exact hsm v₀ hv₀
  have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪ Ssf.filter (fun P => P ∣ badShiftPolyK h) :=
    fun P hP => by
      by_cases h1 : P.natDegree ≤ j₀
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
      · by_cases h2 : P ∣ badShiftPolyK h
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
  have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPolyK h), P.natDegree) := by
    have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
    have h2 := Finset.sum_union_inter (s₁ := S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀))
      (s₂ := Ssf.filter (fun P => P ∣ badShiftPolyK h)) (f := Polynomial.natDegree)
    have h3 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₀)) (f := Polynomial.natDegree)
    omega
  have hS1_sub : S₁ ⊆ largePrimesK h M j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  have hS1_le := Finset.sum_le_sum_of_subset hS1_sub (f := Polynomial.natDegree)
  have := hsqf v₀ hv₀; omega

/-- **Step 1 Odd Good-Row Phase-Twisted `O_{q,h}(1 / m^A)` Bound** (uniform in `HasANFDegLeTwoK Φ`). -/
theorem good_row_odd_twisted_avg_le_pow {L A E_A m j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm48 : 48 ≤ m) (hmH : shiftMaxDegK h + 1 ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : K_gap ≤ m + 1)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ (m + 1) / 6)
    (hpack_fit : (2 * L + 1) * j₁ ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : MonicDegK K m}
    (hgood : ¬ isBadRowOddK h m j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hM_mon : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := by have := (splitK_deg_le_shiftMaxDegK h i).2; omega
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  unfold isBadRowOddK isBadPolyBandsK at hgood; push Not at hgood
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar := fun v hv => (hgood v hv).1
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (F₁.1 + v)).natDegree ≤ D₀ := fun v hv => (hgood v hv).2.1
  set S_lp := largePrimesK h F₁.1 j₁
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [← (hM_mon v hv).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hM_mon v hv).1.ne_zero).mp hPsf).2.2
      (hM_mon v hv).1.ne_zero
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m + 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood v hv).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m + 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m + 2) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood v hv).2.2.2 P hPsf h1; omega
  have hS_sum_ge : (m + 1 + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    largePrimesK_sum_ge_of_one_fibre_30 hL h hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m + 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ m + 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildSplitOfTargetK h (fun v hv => (hM_mon v hv).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := largePrimesK_sum_le_30 h hM_mon
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have : m - (m + 1) = 0 := by omega
      rw [this, zero_add]; exact hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRgap : (m + 1) / 16 ≤ (m + 1) - 2 * S.R.natDegree := by
    have hRp := (smallBadModK_props h (fun v hv => (hM_mon v hv).1) hsqf hsm).2.1
    change (m + 1) / 16 ≤ (m + 1) - 2 * (smallBadModK h F₁.1 j₁).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-(((m + 1) - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ (m + 1) - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ m + 1 ∧ (m + 1) / 6 - 1 ≤ (m + 1) - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega, by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16⟩
  exact (odd_twisted_avg_le_splitVdCRhs_K hinj hmH S hΦ).trans
    (splitVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)

/-- **Step 1 Even Good-Row Phase-Twisted `O_{q,h}(1 / m^A)` Bound** (uniform in `HasANFDegLeTwoK Φ`). -/
theorem good_row_even_twisted_avg_le_pow {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : 2 * κ₀ + 2 + shiftMaxDegK h ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : badShiftDegMaxK h + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadRowEvenK h m κ₀ j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadRowEvenK isBadPolyBandsK at hgood; push Not at hgood
  obtain ⟨⟨hne0, hdeg_ge⟩, hgood_v⟩ := hgood
  have hdeg_lt : F₁.1.natDegree < m := natDegree_lt_of_mem_degreeLTK F₁.2 hne0
  set c : Kˣ := Units.mk0 F₁.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hne0)
  set Kcod := m - F₁.1.natDegree
  have hKcod1 : 1 ≤ Kcod := by omega
  have hKcod_le : Kcod ≤ κ₀ := by omega
  set M_poly : K[X] := Polynomial.C (c : K)⁻¹ * F₁.1
  have hMm : M_poly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne0)
  have hMd : M_poly.natDegree = m - Kcod := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; omega
  set M : MonicDegK K (m - Kcod) := ⟨M_poly, hMm, hMd⟩
  have hF1_eq : F₁.1 = Polynomial.C (c : K) * M.1 := by
    dsimp only [M, M_poly]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  set hc_fn : Fin L → K[X] := fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i
  set mBox := m - (2 * Kcod - 1)
  have hmBox_ge : m - 2 * κ₀ ≤ mBox := by dsimp only [mBox]; omega
  have hsp_c : ∀ i : Fin L, split1K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split1K (h i) := fun i => by
    have := frobenius_split_unique_K (F₀ := split0K (hc_fn i)) (F₁ := split1K (hc_fn i))
      (G₀ := Polynomial.C (c : K)⁻¹ * split0K (h i)) (G₁ := Polynomial.C (c : K)⁻¹ * split1K (h i)) (by
        rw [← frobenius_split_exists_K (hc_fn i), mul_pow, mul_pow, ← Polynomial.C_pow]
        dsimp only [hc_fn]
        conv_lhs => rw [frobenius_split_exists_K (h i)]
        ring)
    exact this.2
  have hM_mon : ∀ w ∈ fibreShiftsK hc_fn, (M.1 + w).Monic ∧ (M.1 + w).natDegree = m - Kcod := by
    intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    have hwd : (split1K (hc_fn i)).natDegree < m - Kcod := by
      rw [hsp_c i]
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (by have := (splitK_deg_le_shiftMaxDegK h i).2; omega)
    have hlt : (split1K (hc_fn i)).degree < M.1.degree := by
      rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hwd)
    exact ⟨M.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hwd), M.2.2]⟩
  have hlift : ∀ w ∈ fibreShiftsK hc_fn, ∃ v ∈ fibreShiftsK h,
      F₁.1 + v = Polynomial.C (c : K) * (M.1 + w) := fun w hw => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨split1K (h i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
    rw [hF1_eq, hsp_c i, mul_add]
    congr 1; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  have hsqf : ∀ w ∈ fibreShiftsK hc_fn, (sqfullPartK (M.1 + w)).natDegree ≤ hstar := fun w hw => by
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have := (hgood_v v hv).1; rwa [heq, sqfullPartK_C_mul c.ne_zero] at this
  have hsm : ∀ w ∈ fibreShiftsK hc_fn, (j0SmoothSqfK j₁ (M.1 + w)).natDegree ≤ D₀ := fun w hw => by
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have := (hgood_v v hv).2.1; rwa [heq, j0SmoothSqfK_C_mul c.ne_zero] at this
  set S_lp := largePrimesK hc_fn M.1 j₁
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have hle := Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hM_mon w hw).1.ne_zero).mp hPsf).2.2
      (hM_mon w hw).1.ne_zero
    rw [(hM_mon w hw).2] at hle; omega
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
      rw [heq, irredSuppK_C_mul c.ne_zero]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood_v v hv).2.2.1 P hPsf (by omega); omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨v, hv, heq⟩ := hlift w hw
      have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
        rw [heq, irredSuppK_C_mul c.ne_zero]
        exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood_v v hv).2.2.2 P hPsf (by omega); omega
  have hbad_c : (badShiftPolyK hc_fn).natDegree ≤ badShiftDegMaxK h :=
    badShiftPolyK_scaled_natDegree_le_max h c
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    largePrimesK_sum_ge_of_one_fibre_30 hL hc_fn hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by omega) hS_deg_le hS_no_top
  let S := buildSplitOfTargetK hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m :=
    (largePrimesK_sum_le_30 hc_fn hM_mon).trans (Nat.mul_le_mul_left L (Nat.sub_le m Kcod))
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have hsub : m - mBox + j₁ ≤ 2 * κ₀ + j₁ := by dsimp only [mBox]; omega
      exact le_trans (Nat.mul_le_mul_left _ hsub) hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRgap : (m - 2 * κ₀) / 16 ≤ mBox - 2 * S.R.natDegree := by
    have hRp := (smallBadModK_props hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm).2.1
    change (m - 2 * κ₀) / 16 ≤ mBox - 2 * (smallBadModK hc_fn M.1 j₁).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hqmBox16 : (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right hmBox_ge))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmBox16⟩
  rw [hF1_eq]
  exact (even_twisted_avg_le_splitVdCRhs_K hinj c hKcod1 (by omega) (by omega) S hΦ).trans
    (splitVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)

/-! ## §5. Phase-Twisted Step-2 T-Dual Sub-Box & Gram `L²` Bounds (`O(1 / m^4)`) -/

/-- Phase-twisted even-degree Gram inner `F₁`-sum over `Polynomial.degreeLT K m`. -/
noncomputable def gramInnerTwistedEvenK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₀ F₀' : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  ∑ F₁ : Polynomial.degreeLT K m,
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2))

/-- Phase-twisted odd-degree Gram inner `F₁`-sum over `MonicDegK K m`. -/
noncomputable def gramInnerTwistedOddK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₀ F₀' : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ F₁ : MonicDegK K m,
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2))

omit [Fintype K] [CharP K 2] in
private theorem list_prod_monic_30 {Bs : List K[X]} (hBs : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih => exact (hBs B List.mem_cons_self).mul (ih (fun Q hQ => hBs Q (List.mem_cons_of_mem B hQ)))

omit [Fintype K] [CharP K 2] in
private theorem list_prod_isCoprime_30 {Bs : List K[X]} {Q : K[X]}
    (h : ∀ B ∈ Bs, IsCoprime B Q) : IsCoprime Bs.prod Q := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih =>
    rw [List.prod_cons]
    exact (h B List.mem_cons_self).mul_left (ih (fun R hR => h R (List.mem_cons_of_mem B hR)))

private theorem chiProdK_tdual_mul_30 (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK_tdual compγ compIsTdiv compCaff compM compU (A * B) x =
      chiProdK_tdual compγ compIsTdiv compCaff compM compU A x *
      chiProdK_tdual compγ compIsTdiv compCaff compM compU B x := by
  unfold chiProdK_tdual
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSuppK hPA; have hPm := monic_of_mem_irredSuppK hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPr hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos hPm hPr hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (mul_ne_zero hA hB),
      mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨hPm, hPirr, h1⟩
      · exact Or.inr ⟨hPm, hPirr, h2⟩
    · rintro (⟨hPm, hPirr, h1⟩ | ⟨hPm, hPirr, h2⟩)
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

private theorem chiProdK_tdual_list_prod_30 (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK_tdual compγ compIsTdiv compCaff compM compU Bs.prod x =
      (Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK_tdual]
    have h1 : irredSuppK (1 : K[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_30 (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_30 (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_tdual_mul_30 _ _ _ _ _ hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

private noncomputable def tdualMultiFibreRK_30 {L : ℕ} (h : Fin L → K[X]) (c : K)
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) : ℤ :=
  let γ := sqrtK c⁻¹
  ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
    let G := condPolyK F₀ F₀' su.1 su.2
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let c_aff := tdualCaffK c F₁_base isTdiv
    (∏ v ∈ vShiftsAtK h su.2,
      chiSingleHcanK M (tdualShiftK c isTdiv v) (tdualAffineK γ isTdiv c_aff x)) *
    (∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R),
      chiMultiPK_tdual γ isTdiv c_aff M (tdualUShiftsK c isTdiv h su.2) P x)

private theorem abs_finset_prod_le_one_int_30 {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

private theorem abs_tdualMultiFibreRK_le_one_30 {L : ℕ} (h : Fin L → K[X]) (c : K)
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) :
    |tdualMultiFibreRK_30 h c F₀ F₀' F₁_base R x| ≤ 1 := by
  unfold tdualMultiFibreRK_30; dsimp only
  refine abs_finset_prod_le_one_int_30 _ _ (fun su _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30 _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30 _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem tdualMultiFibreRK_inv_30 {L : ℕ} {h : Fin L → K[X]} {c : K} (hc : c ≠ 0)
    {F₀ F₀' F₁_base R : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hsqfR0 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u)) ∣ R)
    (hsqfR1 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀' + u)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    tdualMultiFibreRK_30 h c F₀ F₀' F₁_base R (x.1 + R * t₁, x.2 + R * t₂) =
      tdualMultiFibreRK_30 h c F₀ F₀' F₁_base R x := by
  unfold tdualMultiFibreRK_30; dsimp only
  refine Finset.prod_congr rfl (fun su hsu => ?_)
  have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
  have hsqf : sqfullPartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)) ∣ R := by
    refine dvd_trans (sqfullPartK_tdualModK_dvd hc (hG0 su.1 su.2 hu)) ?_
    cases su.1
    · exact hsqfR0 su.2 hu
    · exact hsqfR1 su.2 hu
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun v _ => ?_))
    (Finset.prod_congr rfl (fun P hP => ?_))
  · rw [tdualAffineK_add_smul]
    exact chiSingleHcanK_periodic hsqf _ (_, _) (dvd_mul_right R _) (dvd_mul_right R _)
  · have hPR : P ∣ R := (Finset.mem_filter.mp hP).2
    have hPmon : P.Monic := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    unfold chiMultiPK_tdual
    exact comp_tdualAffineK_inv_of_periodic_of_dvd hPmon hPR _ _ _ _
      (fun y => chiMultiPK_modByMonic _ _ hPmon y) x t₁ t₂

private theorem condPolyK_unique_of_not_dvd_R_30 {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' R P : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hbadR : tdualBadShiftPolyK h ∣ R) (hcrossR : crossGcdPolyK h F₀ F₀' ∣ R)
    (hPnr : ¬ (P ∣ R))
    {s₁ s₂ : Bool} {u₁ u₂ : K[X]} (hu₁ : u₁ ∈ uShiftsK h) (hu₂ : u₂ ∈ uShiftsK h)
    (hd1 : P ∣ condPolyK F₀ F₀' s₁ u₁) (hd2 : P ∣ condPolyK F₀ F₀' s₂ u₂) :
    s₁ = s₂ ∧ u₁ = u₂ := by
  by_cases hs : s₁ = s₂
  · subst hs; refine ⟨rfl, ?_⟩
    by_contra hne
    have hsum : u₁ + u₂ = condPolyK F₀ F₀' s₁ u₁ + condPolyK F₀ F₀' s₁ u₂ := by
      unfold condPolyK
      calc u₁ + u₂ = ((if s₁ then F₀' else F₀) + (if s₁ then F₀' else F₀)) + (u₁ + u₂) := by
            rw [add_self_polyK, zero_add]
        _ = _ := by ring
    exact hPnr (dvd_trans (dvd_trans (hsum ▸ dvd_add hd1 hd2)
      (dvd_tdualBadShiftPolyK_of_ne_uShift hu₁ hu₂ hne)) hbadR)
  · exfalso
    cases s₁ <;> cases s₂
    · exact hs rfl
    · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₁ hu₂ (Or.inl (hG0 false u₁ hu₁)) hd1 hd2) hcrossR)
    · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₂ hu₁ (Or.inl (hG0 false u₂ hu₂)) hd2 hd1) hcrossR)
    · exact hs rfl

private theorem muK_tdual_pullback_eq_30 {c : K} (hc : c ≠ 0) (G F₁_base v : K[X]) (x : K[X] × K[X])
    (hnoX : Polynomial.X ∣ G → ¬ (Polynomial.X ∣ F₁_base + v)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK (G ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) =
      - muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  by_cases hXG : Polynomial.X ∣ G
  · have hisT : decide (Polynomial.X ∣ G) = true := decide_eq_true hXG
    have hnoX' : ¬ (Polynomial.X ∣ (F₁_base + Polynomial.X * frobNormMapK x) + v) := by
      rw [show (F₁_base + Polynomial.X * frobNormMapK x) + v =
        (F₁_base + v) + Polynomial.X * frobNormMapK x by ring, dvd_X_add_X_mul_iff]
      exact hnoX hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v true x
    simp only [hisT]
    rw [muK_tdual_star_dvd_K hXG hcinv, ite_eq_right hnoX']
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * (G /ₘ Polynomial.X) := by
      unfold tdualModK; exact ite_eq_left hXG
    have harg : (Polynomial.C c⁻¹ * (F₁_base + Polynomial.X * frobNormMapK x) + Polynomial.C c⁻¹ * v) ^ 2 +
        Polynomial.X * (Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₁_base true) x) +
          tdualShiftK c true v) ^ 2 + Polynomial.X * (tdualModK c G) ^ 2 := by
      rw [hpb, ite_eq_left rfl, hM_eq]; ring
    rw [harg]
  · have hisF : decide (Polynomial.X ∣ G) = false := decide_eq_false hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v false x
    simp only [hisF]
    rw [muK_tdual_sharp_K hXG hcinv]
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * G := by
      unfold tdualModK; exact ite_eq_right hXG
    have harg : (Polynomial.C c⁻¹ * Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) +
          Polynomial.C c⁻¹ * Polynomial.X * v) ^ 2 + Polynomial.X * (Polynomial.C c⁻¹ * G) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c F₁_base false) x) +
          tdualShiftK c false v) ^ 2 + Polynomial.X * (tdualModK c G) ^ 2 := by
      rw [hpb, ite_eq_right Bool.false_ne_true, hM_eq]; ring
    rw [harg]

private theorem tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv {L : ℕ} {h : Fin L → K[X]}
    {F₀ F₀' F₁_base : K[X]} {α β : ℕ} (Ψ : (K[X] × K[X]) → ZMod 2)
    (hnoX : ¬ NoXDivAtBaseK h F₀ F₀' F₁_base) :
    (∑ x ∈ subBoxK α β 0,
      (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
      signZ2 (Ψ x)) = 0 := by
  unfold NoXDivAtBaseK at hnoX; push Not at hnoX
  obtain ⟨side, u, _, hXG, v, hv, hXv⟩ := hnoX
  obtain ⟨j, hjf, hjv⟩ := Finset.mem_image.mp hv
  have hju : split0K (h j) = u := (Finset.mem_filter.mp hjf).2
  have hsplit_j : h j = u ^ 2 + Polynomial.X * v ^ 2 := by
    rw [← hju, ← hjv]; exact frobenius_split_exists_K (h j)
  have hmu_zero_of : ∀ (G₀ F₁ : K[X]), Polynomial.X ∣ G₀ + u → Polynomial.X ∣ F₁ + v →
      muK (G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j) = 0 := fun G₀ F₁ hG hF => by
    have hrew : G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j = (G₀ + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2 := by
      rw [hsplit_j, CharTwo.add_sq, CharTwo.add_sq]; ring
    rw [hrew, muK_tdual_star_dvd_K hG one_ne_zero, ite_eq_left hF]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hX_f1v : Polynomial.X ∣ (F₁_base + Polynomial.X * frobNormMapK x) + v := by
    have heq : (F₁_base + Polynomial.X * frobNormMapK x) + v =
        (F₁_base + v) + Polynomial.X * frobNormMapK x := by ring
    rw [heq, dvd_X_add_X_mul_iff]; exact hXv
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hXG
    have hz : (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀ _ hXG hX_f1v)
    rw [hz, zero_mul, zero_mul]
  · simp only [↓reduceIte] at hXG
    have hz : (∏ i : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀' _ hXG hX_f1v)
    rw [hz, mul_zero, zero_mul]

/-- **Phase-twisted T-dual sub-box VdC average bound** for any `ANFDegreeLeK 2 Ψ` and `TDualAdmissibleSplitK`. -/
theorem tdual_subBox_twisted_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {c : K} (hc : c ≠ 0) {F₀ F₀' F₁_base : K[X]}
    (hG_lc : ∀ side : Bool, ∀ u ∈ uShiftsK h, (condPolyK F₀ F₀' side u).leadingCoeff = c)
    {m_box j₀ : ℕ}
    (S : TDualAdmissibleSplitK h c F₀ F₀' m_box j₀)
    (εof : Bool → K[X] → K[X] → ℤ) (hε_abs : ∀ side u v, |εof side u v| = 1)
    (hsingle : NoXDivAtBaseK h F₀ F₀' F₁_base →
      ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ v ∈ vShiftsAtK h u,
          let G := condPolyK F₀ F₀' side u
          let isTdiv := decide (Polynomial.X ∣ G)
          let M := tdualModK c G
          let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
          let w := tdualShiftK c isTdiv v
          muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
            εof side u v * chiSingleHcanK M w y *
              ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    (|((∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x) : ℤ) : ℝ)|) ≤
      tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0 := fun side u hu h0 =>
    hc (by rw [← hG_lc side u hu, h0, Polynomial.leadingCoeff_zero])
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hγ : sqrtK c⁻¹ ≠ 0 := fun h0 => hcinv ((sqrtK_eq_zero_iff c⁻¹).mp h0)
  by_cases hnoX : NoXDivAtBaseK h F₀ F₀' F₁_base
  · have hBpm : S.Bs.prod.Monic := list_prod_monic_30 S.hBs_mon
    have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R :=
      (list_prod_isCoprime_30 S.hBsR).mul_left S.hQR
    have hPneX_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), P ≠ Polynomial.X := fun P hP =>
      ne_X_of_mem_irredSuppK_of_X_dvd_coprime S.hXR hcop_all.symm (hBpm.mul S.hQmon) hP
    have hPnr_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ S.R) := fun P hP hPR =>
      (prime_of_mem_irredSuppK hP).not_isUnit
        (hcop_all.isUnit_of_dvd' ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2 hPR)
    have hsub_su : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))) := by
      intro P hP
      have hPX := hPneX_all P hP
      obtain ⟨u, hu, h0 | h1⟩ := S.hsub P hP
      · refine ⟨(false, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
        exact (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 false u hu) hPX).mpr h0
      · refine ⟨(true, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
        exact (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 true u hu) hPX).mpr h1
    let suOf : K[X] → Bool × K[X] := fun P =>
      if hex : ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))
      then Classical.choose hex else (false, 0)
    let compγ : K[X] → K := fun _ => sqrtK c⁻¹
    let compIsTdiv : K[X] → Bool := fun P => decide (Polynomial.X ∣ condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compCaff : K[X] → K[X] × K[X] := fun P => tdualCaffK c F₁_base (compIsTdiv P)
    let compM : K[X] → K[X] := fun P => tdualModK c (condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compU : K[X] → Finset K[X] := fun P => tdualUShiftsK c (compIsTdiv P) h (suOf P).2
    have hPdvd_cond : ∀ (side : Bool) (u : K[X]), u ∈ uShiftsK h → ∀ P,
        P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' side u))) →
        P ∣ condPolyK F₀ F₀' side u := by
      intro side u hu P hP
      have hMm := tdualModK_monic hc (hG_lc side u hu)
      have hP1 : P ∣ tdualModK c (condPolyK F₀ F₀' side u) :=
        ((mem_irredSuppK_iff hMm.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
      have hP2 : P ∣ Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u := by
        rw [C_inv_mul_eq_tdualModK c]; exact dvd_mul_of_dvd_right hP1 _
      exact (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hP2
    have hdisj : ∀ su₁ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ su₂ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, su₁ ≠ su₂ →
        Disjoint ((irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su₁.1 su₁.2)))).filter (fun P => ¬ (P ∣ S.R)))
                 ((irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su₂.1 su₂.2)))).filter (fun P => ¬ (P ∣ S.R))) := by
      intro su₁ hsu₁ su₂ hsu₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
      have hu₁ := (Finset.mem_product.mp hsu₁).2; have hu₂ := (Finset.mem_product.mp hsu₂).2
      have ⟨hs, hu⟩ := condPolyK_unique_of_not_dvd_R_30 hG0 S.hbadR S.hcrossR
        (Finset.mem_filter.mp h1).2 hu₁ hu₂
        (hPdvd_cond su₁.1 su₁.2 hu₁ P (Finset.mem_filter.mp h1).1)
        (hPdvd_cond su₂.1 su₂.2 hu₂ P (Finset.mem_filter.mp h2).1)
      exact hne (Prod.ext hs hu)
    have hunion : ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).biUnion (fun su =>
        (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R))) =
        irredSuppK (S.Bs.prod * S.Qstar) := by
      ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨⟨side, u⟩, hsu, hPmem, hPnr⟩
        have hu : u ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
        have hPX : P ≠ Polynomial.X := fun h => hPnr (h ▸ S.hXR)
        have hPcg := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 side u hu) hPX).mp hPmem
        have hcov : P ∣ S.R ∨ P ∣ S.Bs.prod ∨ P ∣ S.Qstar := by
          cases side
          · exact S.hcover0 u hu P hPcg
          · exact S.hcover1 u hu P hPcg
        have hdvd : P ∣ S.Bs.prod * S.Qstar := by
          rcases hcov with hR' | hB' | hQ'
          · exact absurd hR' hPnr
          · exact dvd_mul_of_dvd_left hB' _
          · exact dvd_mul_of_dvd_right hQ' _
        exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
      · intro hP; obtain ⟨su, hsu, hPmem⟩ := hsub_su P hP; exact ⟨su, hsu, hPmem, hPnr_all P hP⟩
    have hsu_eq : ∀ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
        suOf P = su := by
      intro su hsu P hP
      have hm := Finset.mem_filter.mp hP
      have hex : ∃ w ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' w.1 w.2))) := ⟨su, hsu, hm.1⟩
      have hspec := Classical.choose_spec hex
      have hch : suOf P = Classical.choose hex := by dsimp only [suOf]; rw [dite_eq_left hex]
      rw [hch]
      have ⟨hs, hu⟩ := condPolyK_unique_of_not_dvd_R_30 hG0 S.hbadR S.hcrossR hm.2
        (Finset.mem_product.mp hspec.1).2 (Finset.mem_product.mp hsu).2
        (hPdvd_cond _ _ (Finset.mem_product.mp hspec.1).2 P hspec.2)
        (hPdvd_cond _ _ (Finset.mem_product.mp hsu).2 P hm.1)
      exact Prod.ext hs hu
    have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
        (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁ + w₂)) := by
      intro P hP
      have hex := hsub_su P hP
      have hspec : suOf P ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h ∧
          P ∈ irredSuppK (sqfreePartK (compM P)) := by
        dsimp only [suOf, compM]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have hu := (Finset.mem_product.mp hspec.1).2
      have hMm := tdualModK_monic hc (hG_lc (suOf P).1 (suOf P).2 hu)
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hPX := hPneX_all P hP; have hPnr := hPnr_all P hP
      have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
      refine ⟨(dvd_iff_multK_pos hPmon hPpr hMm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1),
        fun hsq => by
          have hm1 : multK (compM P) P = 1 := hmem.2
          have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPmon hPpr hMm.ne_zero 2).mp hsq
          omega,
        Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _,
        Finset.card_image_le.trans (vShiftsAtK_card_le h _),
        fun w₁ hw₁ w₂ hw₂ hne hd => ?_⟩
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hvne : v₁ ≠ v₂ := fun heq => hne (by rw [heq])
      have hd_v : P ∣ v₁ + v₂ := by
        cases htd : compIsTdiv P
        · simp only [htd, tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hd
          rw [show Polynomial.C c⁻¹ * Polynomial.X * v₁ + Polynomial.C c⁻¹ * Polynomial.X * v₂ =
              (Polynomial.C c⁻¹ * Polynomial.X) * (v₁ + v₂) by ring] at hd
          have hcopCX : IsCoprime (Polynomial.C c⁻¹ * Polynomial.X) P :=
            (isCoprime_C_of_ne_zero hcinv).mul_left (isCoprime_X_of_monic_irred_ne_X hPmon hPpr.irreducible hPX)
          exact hcopCX.symm.dvd_of_dvd_mul_left hd
        · simp only [htd, tdualShiftK, ↓reduceIte] at hd
          rw [← mul_add] at hd
          exact (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hd
      exact hPnr (dvd_trans (dvd_trans hd_v (dvd_tdualBadShiftPolyK_of_ne_vShift hu hv₁ hv₂ hvne)) S.hbadR)
    have htdualShift_inj : ∀ isTdiv, Function.Injective (tdualShiftK c isTdiv) := fun isTdiv a b hab => by
      cases isTdiv
      · simp only [tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hab
        exact mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr hcinv) Polynomial.X_ne_zero) hab
      · simp only [tdualShiftK, ↓reduceIte] at hab
        exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcinv) hab
    let ε : ℤ := ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
      ∏ v ∈ vShiftsAtK h su.2, (- εof su.1 su.2 v)
    have hε1 : |ε| = 1 := by
      unfold ε; rw [Finset.abs_prod]
      refine Finset.prod_eq_one (fun su _ => ?_)
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun v _ => by rw [abs_neg, hε_abs])
    have hpt : ∀ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x) =
        ε * (tdualMultiFibreRK_30 h c F₀ F₀' F₁_base S.R x *
          (∏ r : Fin S.Bs.length,
            chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x * signZ2 (Ψ x)) := by
      intro x hx
      have hcore :
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) =
          ε * (tdualMultiFibreRK_30 h c F₀ F₀' F₁_base S.R x *
            (∏ r : Fin S.Bs.length,
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) := by
        rw [prod_muK_eq_prod_uShifts hinj, prod_muK_eq_prod_uShifts hinj]
        have hpair_prod :
            (∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u,
              muK ((F₀ + u) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) *
            (∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u,
              muK ((F₀' + u) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) =
            ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, ∏ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 +
                Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) := by
          rw [Finset.prod_product, Fintype.prod_bool, mul_comm]; rfl
        rw [hpair_prod]
        have hfib_eq : ∀ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
            (∏ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 +
                Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) =
            (∏ v ∈ vShiftsAtK h su.2, (- εof su.1 su.2 v)) *
            ((∏ v ∈ vShiftsAtK h su.2,
                chiSingleHcanK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) *
             (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => P ∣ S.R),
                chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x)) *
            (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) := by
          intro su hsu; have hu := (Finset.mem_product.mp hsu).2
          have hv_eq : ∀ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) =
              (- εof su.1 su.2 v) *
                chiSingleHcanK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) *
                ∏ P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))),
                  chiMultiPK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                    {tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                    (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                      (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) := fun v hv => by
            rw [muK_tdual_pullback_eq_30 hc (condPolyK F₀ F₀' su.1 su.2) F₁_base v x
              (fun hXG => hnoX su.1 su.2 hu hXG v hv),
              hsingle hnoX x hx su.1 su.2 hu v hv]; simp only [neg_mul]
          have hmerge : ∀ P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))),
              (∏ v ∈ vShiftsAtK h su.2,
                chiMultiPK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  {tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                  (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) =
              chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x := fun P _ => by
            unfold chiMultiPK_tdual tdualUShiftsK
            rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _),
              Finset.prod_image (fun a _ b _ hab => htdualShift_inj _ hab)]
          rw [Finset.prod_congr rfl hv_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_comm, Finset.prod_congr rfl hmerge,
            ← Finset.prod_filter_mul_prod_filter_not
                (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))) (fun P => P ∣ S.R)]
          simp only [mul_assoc]
        have hnonR_eq :
            (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
            (∏ r : Fin S.Bs.length,
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x := by
          have h1 : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs.prod * S.Qstar) x := by
            unfold chiProdK_tdual
            rw [← hunion, Finset.prod_biUnion hdisj]
            exact Finset.prod_congr rfl (fun su hsu => Finset.prod_congr rfl (fun P hP => by
              dsimp only [compγ, compIsTdiv, compCaff, compM, compU]; rw [hsu_eq su hsu P hP]))
          rw [h1, chiProdK_tdual_mul_30 _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
            (list_prod_isCoprime_30 S.hBsQ),
            chiProdK_tdual_list_prod_30 _ _ _ _ _ x S.hBs_mon S.hBs_pw]
          congr 1; rw [← List.prod_ofFn]; congr 1
          apply List.ext_getElem (by simp) (fun i _ _ => by simp)
        rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR_eq]
        change ε * tdualMultiFibreRK_30 h c F₀ F₀' F₁_base S.R x *
          ((∏ r : Fin S.Bs.length,
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) = _
        simp only [mul_assoc]
      rw [hcore]; ring
    let data : TDualFibreSplitDataK K := {
      α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
      R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
      fR := tdualMultiFibreRK_30 h c F₀ F₀' F₁_base S.R,
      compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff,
      compM := compM, compU := compU,
      hRm := S.hRm, hXR := S.hXR,
      hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
      hfR_abs := abs_tdualMultiFibreRK_le_one_30 h c F₀ F₀' F₁_base S.R,
      hfR_inv := tdualMultiFibreRK_inv_30 hc hG0 S.hsqfR0 S.hsqfR1,
      hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
      hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
      hcopRB := fun r => (S.hBsR _ (List.getElem_mem r.2)).symm,
      hQmon := S.hQmon, hQsqf := S.hQsqf,
      hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
      hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
      hcopRQ := S.hQR.symm,
      hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
      hQ_γ := fun _ _ => hγ, hB_γ := fun _ _ _ => hγ,
      hQ_good := fun P hP => by
        have hPQ : P ∣ S.Bs.prod * S.Qstar :=
          dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
        have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
          (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
            ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
        exact ⟨h1, h2, S.hQ_large P hP, h3, h4, h5⟩,
      hB_U := fun r P hP => by
        have hBr := List.getElem_mem r.2
        have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
          (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
        have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
          (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
            ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩
        exact (hloc P hPmem).2.2.2.1 }
    have hsum_abs : |∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x)| = |subBoxTwistedSumK_tdual data Ψ| := by
      have hsum_eq : (∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          signZ2 (Ψ x)) = ε * subBoxTwistedSumK_tdual data Ψ := by
        unfold subBoxTwistedSumK_tdual; rw [Finset.mul_sum]; exact Finset.sum_congr rfl hpt
      rw [hsum_eq, abs_mul, hε1, one_mul]
    have havg := subBoxTwistedSumK_tdual_avg_le data hΨ
    have hmBox : data.mBox = m_box := hαβ
    rw [← Int.cast_abs, hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
    rw [← Int.cast_abs] at havg
    have havg' : ((|subBoxTwistedSumK_tdual data Ψ| : ℤ) : ℝ) / (qK K : ℝ) ^ m_box ≤
        (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
          (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by simpa [hmBox] using havg
    refine havg'.trans_eq ?_
    unfold tdualSplitVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
      TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
      TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
    simp only [hmBox]; rfl
  · rw [tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv Ψ hnoX, Int.cast_zero, abs_zero]
    exact mul_nonneg (tdualSplitVdCRhsK_nonneg S) (by positivity)

private theorem even_single_crt_tdual_30 {m : ℕ} (hm : 2 ≤ m) (a₀ : K)
    {G v : K[X]} (hGm : G.Monic) (hGd : G.natDegree = m) (hvd : v.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK 1 G
    let y := tdualAffineK (sqrtK (1 : K)⁻¹) isTdiv (tdualCaffK 1 (Polynomial.C a₀) isTdiv) x
    let w := tdualShiftK 1 isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      oddInfSignK K M.natDegree * chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK 1 G
  set y := tdualAffineK (sqrtK (1 : K)⁻¹) isTdiv (tdualCaffK 1 (Polynomial.C a₀) isTdiv) x
  set w := tdualShiftK 1 isTdiv v
  have hMm : M.Monic := tdualModK_monic one_ne_zero hGm.leadingCoeff
  have hMd : M.natDegree = if Polynomial.X ∣ G then m - 1 else m := by
    rw [tdualModK_natDegree one_ne_zero hGm.leadingCoeff, hGd]
  have hMpos : 1 ≤ M.natDegree := by rw [hMd]; split_ifs <;> omega
  have hF1v_deg : (Polynomial.C a₀ + Polynomial.X * frobNormMapK x + v).natDegree ≤ m - 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hdeg_le : (frobNormMapK y + w).natDegree ≤ M.natDegree := by
    rw [frobNormMapK_tdualAffineK_add_shift, inv_one, map_one, one_mul, one_mul, hMd]
    by_cases hXG : Polynomial.X ∣ G
    · have hisT : isTdiv = true := decide_eq_true hXG
      rw [hisT, ite_eq_left rfl, ite_eq_left hXG]; exact hF1v_deg
    · have hisF : isTdiv = false := decide_eq_false hXG
      rw [hisF, ite_eq_right Bool.false_ne_true, ite_eq_right hXG]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X]; omega
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW =>
    muK_frob_single_odd hMpos hdeg_le hMm rfl hcop hW)

private theorem odd_single_crt_tdual_30 {m κmax : ℕ} {c : K} (hc : c ≠ 0)
    (hκ1 : 1 ≤ κmax) (h2κ : 2 * κmax < m)
    {F₁_base G v : K[X]} (hF1m : F₁_base.Monic) (hF1d : F₁_base.natDegree = m)
    (hGlc : G.leadingCoeff = c) (hGge : m + 1 - κmax ≤ G.natDegree) (hGle : G.natDegree ≤ m)
    (hvd : v.natDegree ≤ m - 2 * κmax)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κmax)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      (if Polynomial.X ∣ G then evenInfSignK F₁_base (Polynomial.C c * M)
       else evenInfSignK (Polynomial.X * F₁_base) (Polynomial.C c * M)) *
        chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set m_box := m - 2 * κmax
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK c G
  set y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
  set w := tdualShiftK c isTdiv v
  have hMm : M.Monic := tdualModK_monic hc hGlc
  have hMd : M.natDegree = if Polynomial.X ∣ G then G.natDegree - 1 else G.natDegree :=
    tdualModK_natDegree hc hGlc
  have hXfx_deg : (Polynomial.X * frobNormMapK x).natDegree ≤ m_box := by
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hδ_star_deg : (Polynomial.X * frobNormMapK x + v).natDegree ≤ m_box :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hXfx_deg hvd)
  have hcinv2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc)
  have hcc2 : Polynomial.C (c⁻¹ ^ 2) * (Polynomial.C c) ^ 2 = 1 := by
    rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one]
  have hcc1 : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v isTdiv x
    by_cases hXG : Polynomial.X ∣ G
    · have hisT : isTdiv = true := decide_eq_true hXG
      have hMd' : M.natDegree = G.natDegree - 1 := by rw [hMd, ite_eq_left hXG]
      set δ := Polynomial.X * frobNormMapK x + v
      have hF0_eq : Polynomial.C c⁻¹ * (F₁_base + δ) = frobNormMapK y + w := by
        rw [hpb, hisT, ite_eq_left rfl]; dsimp only [δ]; ring
      have hcop' : IsCoprime (F₁_base + δ) M := by
        have hsc : F₁_base + δ = Polynomial.C c * (frobNormMapK y + w) := by
          rw [← hF0_eq, ← mul_assoc, hcc1, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
      have hmu_eq : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK ((F₁_base + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [← muK_C_mul hcinv2 ((F₁_base + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2)]
        congr 1; rw [← hF0_eq, mul_pow, mul_pow, Polynomial.C_pow]
        rw [Polynomial.C_pow] at hcc2; linear_combination -(Polynomial.X * M ^ 2) * hcc2
      rw [hmu_eq, ite_eq_left hXG]; rw [← hF0_eq] at hW ⊢
      exact muK_frob_single_even hF1m hF1d hc hMm hMd' rfl
        (by omega) (by dsimp only [m_box] at hδ_star_deg; omega) hcop' hW
    · have hisF : isTdiv = false := decide_eq_false hXG
      have hMd' : M.natDegree = G.natDegree := by rw [hMd, ite_eq_right hXG]
      set F_base_sh := Polynomial.X * F₁_base
      set δ := Polynomial.X * (Polynomial.X * frobNormMapK x + v)
      have hFb_sh_mon : F_base_sh.Monic := Polynomial.monic_X.mul hF1m
      have hFb_sh_deg : F_base_sh.natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hF1m.ne_zero,
          Polynomial.natDegree_X, hF1d]; omega
      have hδ_sh_deg : δ.natDegree ≤ m_box + 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_X]; omega
      have hF0_eq : Polynomial.C c⁻¹ * (F_base_sh + δ) = frobNormMapK y + w := by
        rw [hpb, hisF, ite_eq_right Bool.false_ne_true]; dsimp only [F_base_sh, δ]; ring
      have hcop' : IsCoprime (F_base_sh + δ) M := by
        have hsc : F_base_sh + δ = Polynomial.C c * (frobNormMapK y + w) := by
          rw [← hF0_eq, ← mul_assoc, hcc1, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
      have hmu_eq : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK ((F_base_sh + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [← muK_C_mul hcinv2 ((F_base_sh + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2)]
        congr 1; rw [← hF0_eq, mul_pow, mul_pow, Polynomial.C_pow]
        rw [Polynomial.C_pow] at hcc2; linear_combination -(Polynomial.X * M ^ 2) * hcc2
      rw [hmu_eq, ite_eq_right hXG]; rw [← hF0_eq] at hW ⊢
      exact muK_frob_single_even hFb_sh_mon hFb_sh_deg hc hMm hMd' rfl
        (by omega) (by dsimp only [m_box] at hδ_sh_deg; omega) hcop' hW)

/-- **Phase-twisted even-degree T-dual Gram inner-sum bound**. -/
theorem gramInnerTwistedEvenK_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hm : 2 ≤ m) (hmH : shiftMaxDegK h < m)
    {F₀ F₀' : MonicDegK K m}
    (S : TDualAdmissibleSplitK h 1 F₀.1 F₀'.1 (m - 1) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|(gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ)|) / (qK K : ℝ) ^ m ≤ tdualSplitVdCRhsK S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m - 1 + 1) / 2; set β := (m - 1) / 2
  have hαβ : α + β = m - 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).Monic ∧ (condPolyK F₀.1 F₀'.1 side u).natDegree = m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree < m := lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).1 hmH
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by rw [F₀.2.2]; exact hud)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀.2.1.leadingCoeff],
        by change (F₀.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀.2.2]⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by rw [F₀'.2.2]; exact hud)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀'.2.1.leadingCoeff],
        by change (F₀'.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀'.2.2]⟩
  have hpart := sum_degreeLT_eq_sum_const_subBoxK (by omega : 1 ≤ m)
    (fun F₁ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
  have hgramR : (gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ) =
      ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2) +
                Φ (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
    unfold gramInnerTwistedEvenK; rw [hpart, Int.cast_sum]
  rw [hgramR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc _ ≤ ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2) +
                  Φ (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a₀ : K, tdualSplitVdCRhsK S * (qK K : ℝ) ^ (m - 1) := by
        refine Finset.sum_le_sum (fun a₀ _ => ?_)
        refine tdual_subBox_twisted_avg_le_splitVdCRhs_K hinj one_ne_zero
          (fun side u hu => (hG_props side u hu).1.leadingCoeff) S
          (fun side u _ => oddInfSignK K (tdualModK 1 (condPolyK F₀.1 F₀'.1 side u)).natDegree)
          (fun side u _ => abs_oddInfSignK _) (fun _ x hx side u hu v hv => ?_)
          (quad_step2_pair_pullback_anf2 hΦ F₀.1 F₀'.1 (Polynomial.C a₀))
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1) := by
          have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
        exact even_single_crt_tdual_30 hm a₀ (hG_props side u hu).1 (hG_props side u hu).2
          (lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).2 hmH) hfx
    _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ (m - 1)) = _
        have hpow : (qK K : ℝ) * (qK K : ℝ) ^ (m - 1) = (qK K : ℝ) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [← hpow]; ring

/-- **Phase-twisted odd-degree T-dual Gram inner-sum bound**. -/
theorem gramInnerTwistedOddK_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m κmax j₀ : ℕ} {c : K} (hc : c ≠ 0)
    (hκ1 : 1 ≤ κmax) (h2κ : 2 * κmax < m)
    (hHbox : shiftMaxDegK h + 2 * κmax ≤ m)
    {F₀ F₀' : Polynomial.degreeLT K (m + 1)}
    (hF0_lc : F₀.1.leadingCoeff = c) (hF0'_lc : F₀'.1.leadingCoeff = c)
    (hF0_deg : m + 1 - κmax ≤ F₀.1.natDegree) (hF0'_deg : m + 1 - κmax ≤ F₀'.1.natDegree)
    (S : TDualAdmissibleSplitK h c F₀.1 F₀'.1 (m - 2 * κmax) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|(gramInnerTwistedOddK h m Φ F₀.1 F₀'.1 : ℝ)|) / (qK K : ℝ) ^ m ≤ tdualSplitVdCRhsK S := by
  let _ : Fintype (MonicDegK K (2 * κmax - 1)) := fintypeMonicDegK K (2 * κmax - 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  let m_box := m - 2 * κmax
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hF0_ne : F₀.1 ≠ 0 := fun h0 => hc (by rw [← hF0_lc, h0, Polynomial.leadingCoeff_zero])
  have hF0'_ne : F₀'.1 ≠ 0 := fun h0 => hc (by rw [← hF0'_lc, h0, Polynomial.leadingCoeff_zero])
  have hF0_lt : F₀.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀.2 hF0_ne; omega
  have hF0'_lt : F₀'.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀'.2 hF0'_ne; omega
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).leadingCoeff = c ∧
      m + 1 - κmax ≤ (condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h j).1
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = c; rw [hp.1, hF0_lc],
        by change m + 1 - κmax ≤ (F₀.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = c; rw [hp.1, hF0'_lc],
        by change m + 1 - κmax ≤ (F₀'.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀'.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
  have hpart := sum_monicDegK_eq_sum_top_const_subBoxK hκ1 h2κ
    (fun F₁ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
  have hgramR : (gramInnerTwistedOddK h m Φ F₀.1 F₀'.1 : ℝ) =
      ∑ top : MonicDegK K (2 * κmax - 1), ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                Φ (F₀'.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
    unfold gramInnerTwistedOddK; rw [hpart, Int.cast_sum]
    exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
  rw [hgramR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc _ ≤ ∑ top : MonicDegK K (2 * κmax - 1), ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                  Φ (F₀'.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _top : MonicDegK K (2 * κmax - 1), ∑ _a₀ : K, tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box := by
        refine Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => ?_))
        set F₁_base := top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀
        have hm_pos : 0 < m := by omega
        have hF1b_mon : F₁_base.Monic ∧ F₁_base.natDegree = m := by
          have hmT : (top.1 * Polynomial.X ^ (m_box + 1)).Monic := top.2.1.mul (Polynomial.monic_X_pow _)
          have hdT : (top.1 * Polynomial.X ^ (m_box + 1)).natDegree = m := by
            rw [Polynomial.natDegree_mul top.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
              Polynomial.natDegree_X_pow, top.2.2]; dsimp only [m_box]; omega
          have hlt : (Polynomial.C a₀).degree < (top.1 * Polynomial.X ^ (m_box + 1)).degree := by
            rw [Polynomial.degree_eq_natDegree hmT.ne_zero, hdT]
            exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hm_pos)
          exact ⟨hmT.add_of_left hlt,
            by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
                (by rw [Polynomial.natDegree_C, hdT]; exact hm_pos), hdT]⟩
        refine tdual_subBox_twisted_avg_le_splitVdCRhs_K hinj hc
          (fun side u hu => (hG_props side u hu).1) S
          (fun side u _ =>
            let G := condPolyK F₀.1 F₀'.1 side u
            let M := tdualModK c G
            if Polynomial.X ∣ G then evenInfSignK F₁_base (Polynomial.C c * M)
            else evenInfSignK (Polynomial.X * F₁_base) (Polynomial.C c * M))
          (fun side u _ => by dsimp only; split_ifs <;> exact abs_evenInfSignK _ _)
          (fun _ x hx side u hu v hv => ?_)
          (quad_step2_pair_pullback_anf2 hΦ F₀.1 F₀'.1 F₁_base)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κmax) := by
          have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
        have hvd : (split1K (h j)).natDegree ≤ m - 2 * κmax := by
          have := (splitK_deg_le_shiftMaxDegK h j).2; omega
        exact odd_single_crt_tdual_30 hc hκ1 h2κ hF1b_mon.1 hF1b_mon.2
          (hG_props side u hu).1 (hG_props side u hu).2.1 (hG_props side u hu).2.2 hvd hfx
    _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_monicDegK]
        change ((qK K ^ (2 * κmax - 1) : ℕ) : ℝ) * ((qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box)) = _
        push_cast
        have hpow : (qK K : ℝ) ^ (2 * κmax - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box = (qK K : ℝ) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * κmax), ← pow_add,
            show 2 * κmax + m_box = m by dsimp only [m_box]; omega]
        calc (qK K : ℝ) ^ (2 * κmax - 1) * ((qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box))
            = tdualSplitVdCRhsK S * ((qK K : ℝ) ^ (2 * κmax - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box) := by ring
          _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by rw [hpow]

private theorem sum_biUnion_nat_le_30 {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

private theorem tdualLargePrimesK_sum_le_30 {L d_max j₀ : ℕ} (h : Fin L → K[X]) {c : K}
    {F₀ F₀' : K[X]}
    (hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u).Monic ∧
      (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u).natDegree ≤ d_max) :
    (∑ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.natDegree) ≤ 2 * L * d_max := by
  have hSU_card : ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).card ≤ 2 * L := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (uShiftsK_card_le h)
  unfold tdualLargePrimesK
  refine (sum_biUnion_nat_le_30 _ _ (Polynomial.natDegree (R := K))).trans ?_
  calc _ ≤ ∑ _su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, d_max :=
        Finset.sum_le_sum (fun su hsu => by
          have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
          set G := Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2
          set Ssf := irredSuppK (sqfreePartK G)
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK G).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK,
                  Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ G.natDegree := Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK G, monic_eq_sqfreePartK_mul_sqfullPartK (hG_mon su.1 su.2 hu).1⟩
                (hG_mon su.1 su.2 hu).1.ne_zero
            _ ≤ d_max := (hG_mon su.1 su.2 hu).2)
    _ = ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).card * d_max := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * L * d_max := Nat.mul_le_mul_right d_max hSU_card

private theorem tdualLargePrimesK_sum_ge_of_one_fibre_30 {L d_min mBox j₀ hstar D₀ : ℕ}
    (hL : 1 ≤ L) (h : Fin L → K[X]) {c : K} {F₀ F₀' : K[X]}
    (hG_mon : ∀ u ∈ uShiftsK h,
      (Polynomial.C c⁻¹ * (F₀ + u)).Monic ∧ d_min ≤ (Polynomial.C c⁻¹ * (F₀ + u)).natDegree)
    (hsqf : ∀ u ∈ uShiftsK h, (sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u))).natDegree ≤ hstar)
    (hsm : ∀ u ∈ uShiftsK h, (j0SmoothSqfK j₀ (Polynomial.C c⁻¹ * (F₀ + u))).natDegree ≤ D₀)
    (hR_le : (tdualBaseBadModK h F₀ F₀').natDegree + hstar + D₀ + (mBox + 1) / 2 ≤ d_min) :
    (mBox + 1) / 2 ≤ ∑ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.natDegree := by
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (uShiftsK_card_pos hL h)
  set G := Polynomial.C c⁻¹ * (F₀ + u₀)
  set Ssf := irredSuppK (sqfreePartK G)
  set S₁ := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ tdualBaseBadModK h F₀ F₀'))
  have htot : G.natDegree = (sqfullPartK G).natDegree + ∑ P ∈ Ssf, P.natDegree := by
    have h1 : G = sqfreePartK G * sqfullPartK G := monic_eq_sqfreePartK_mul_sqfullPartK (hG_mon u₀ hu₀).1
    have h2 : G.natDegree = (sqfreePartK G).natDegree + (sqfullPartK G).natDegree := by
      conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
    have h3 : (sqfreePartK G).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      rw [sqfreePartK_eq_prod_irredSuppK]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
    omega
  have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'), P.natDegree) ≤
      (tdualBaseBadModK h F₀ F₀').natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
      (S := Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'))
      (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (tdualBaseBadModK h F₀ F₀')).mpr (fun _ hP => (Finset.mem_filter.mp hP).2))
      (tdualBaseBadModK_monic h F₀ F₀').ne_zero
    rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
  have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) ≤ D₀ := by
    have hdeg : (j0SmoothSqfK j₀ G).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
      unfold j0SmoothSqfK
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    rw [← hdeg]; exact hsm u₀ hu₀
  have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪
      Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀') := fun P hP => by
    by_cases h1 : P.natDegree ≤ j₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
    · by_cases h2 : P ∣ tdualBaseBadModK h F₀ F₀'
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
  have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'), P.natDegree) := by
    have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
    have h2 := Finset.sum_union_inter (s₁ := S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀))
      (s₂ := Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀')) (f := Polynomial.natDegree)
    have h3 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₀))
      (f := Polynomial.natDegree)
    omega
  have hS1_sub : S₁ ⊆ tdualLargePrimesK h c F₀ F₀' j₀ := fun P hP =>
    Finset.mem_biUnion.mpr ⟨(false, u₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu₀⟩, hP⟩
  have hS1_le := Finset.sum_le_sum_of_subset hS1_sub (f := Polynomial.natDegree)
  have hsqG : (sqfullPartK G).natDegree ≤ hstar := hsqf u₀ hu₀
  have hGd : d_min ≤ G.natDegree := (hG_mon u₀ hu₀).2; omega

/-- **Phase-twisted even-degree good-pair Gram inner-sum bound (`O(1 / m^4)`)**. -/
theorem good_pair_gramInnerTwistedEvenK_le_pow {L E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hmH : shiftMaxDegK h < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {F₀ F₀' : MonicDegK K m}
    (hgood0 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    |(gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).Monic ∧ (condPolyK F₀.1 F₀'.1 side u).natDegree = m := by
    intro side u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree < m := lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).1 hmH
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by rw [F₀.2.2]; exact hud)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀.2.1.leadingCoeff],
        by change (F₀.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀.2.2]⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by rw [F₀'.2.2]; exact hud)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀'.2.1.leadingCoeff],
        by change (F₀'.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀'.2.2]⟩
  have hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀.1 F₀'.1 side u ≠ 0 :=
    fun side u hu => (hG_mon side u hu).1.ne_zero
  have hcross_deg : (crossGcdPolyK h F₀.1 F₀'.1).natDegree ≤ L ^ 2 * D_cr :=
    crossGcdPolyK_natDegree_le_of_not_bad (fun u hu => ⟨hG_ne false u hu, hG_ne true u hu⟩) hcross
  have hbase_deg : (tdualBaseBadModK h F₀.1 F₀'.1).natDegree ≤
      1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr :=
    (tdualBaseBadModK_natDegree_le h F₀.1 F₀'.1).trans (by omega)
  unfold isBadColEvenK isBadPolyBandsK at hgood0 hgood1; push Not at hgood0 hgood1
  have hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C (1 : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ hstar := by
    intro side u hu; rw [inv_one, map_one, one_mul]
    cases side
    · exact (hgood0 u hu).1
    · exact (hgood1 u hu).1
  have hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₂ (Polynomial.C (1 : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ D₀ := by
    intro side u hu; rw [inv_one, map_one, one_mul]
    cases side
    · exact (hgood0 u hu).2.1
    · exact (hgood1 u hu).2.1
  set S_lp := tdualLargePrimesK h (1 : K) F₀.1 F₀'.1 j₂
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [inv_one, map_one, one_mul] at hPsf
    rw [← (hG_mon su.1 su.2 hu).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hG_ne su.1 su.2 hu)).mp hPsf).2.2 (hG_ne su.1 su.2 hu)
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m - 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [inv_one, map_one, one_mul] at hPsf
    cases hs : su.1
    · rw [hs] at hPsf; have := (hgood0 su.2 hu).2.2.1 P hPsf h1; omega
    · rw [hs] at hPsf; have := (hgood1 su.2 hu).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m - 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ ((m - 1) + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [inv_one, map_one, one_mul] at hPsf
      have h2' : P.natDegree ≤ m / 2 := by omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0 su.2 hu).2.2.2 P hPsf h1; omega
      · rw [hs] at hPsf; have := (hgood1 su.2 hu).2.2.2 P hPsf h1; omega
  have hS_sum_ge : ((m - 1) + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    tdualLargePrimesK_sum_ge_of_one_fibre_30 (d_min := m) hL h
      (fun u hu => by rw [inv_one, map_one, one_mul]; exact ⟨(hG_mon false u hu).1, le_of_eq (hG_mon false u hu).2.symm⟩)
      (fun u hu => hsqf false u hu) (fun u hu => hsm false u hu) (by
        have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
        have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega); omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m - 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ m - 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildTDualSplitOfTargetK h one_ne_zero hG_ne hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le_30 (d_max := m) h (fun side u hu => by
      rw [inv_one, map_one, one_mul]; exact ⟨(hG_mon side u hu).1, le_of_eq (hG_mon side u hu).2⟩)
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := m - 1) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by omega) hS_mon hS_sum_le hTge (by
        have hsub : m - (m - 1) + j₂ = 1 + j₂ := by omega
        rw [hsub]; exact by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (m - 1 - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ 2 * L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ 2 * L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRgap : (m - 1) / 16 ≤ (m - 1) - 2 * S.R.natDegree := by
    have hRp := (tdualSmallBadModK_props h one_ne_zero hG_ne hsqf hsm).2.1
    change (m - 1) / 16 ≤ (m - 1) - 2 * (tdualSmallBadModK h 1 F₀.1 F₀'.1 j₂).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-(((m - 1) - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ (m - 1) - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ m - 1 ∧ (m - 1) / 6 - 1 ≤ (m - 1) - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16, hqmb16⟩
  exact (gramInnerTwistedEvenK_avg_le_splitVdCRhs_K hinj (by omega) hmH S hΦ).trans
    (tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) S ht_le
      (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
      hsumB hωm hqj2 hRterm hbr)

/-- **Phase-twisted odd-degree good-pair Gram inner-sum bound (`O(1 / m^4)`)**. -/
theorem good_pair_gramInnerTwistedOddK_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : shiftMaxDegK h + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤
      (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (c : Kˣ) {F₀ F₀' : Polynomial.degreeLT K (m + 1)}
    (hF0_lc : F₀.1.leadingCoeff = (c : K)) (hF0'_lc : F₀'.1.leadingCoeff = (c : K))
    (hgood0 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    |(gramInnerTwistedOddK h m Φ F₀.1 F₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadColOddK isBadPolyBandsK at hgood0 hgood1; push Not at hgood0 hgood1
  obtain ⟨⟨hF0_ne, hF0_deg⟩, hgood0_u⟩ := hgood0
  obtain ⟨⟨hF0'_ne, hF0'_deg⟩, hgood1_u⟩ := hgood1
  have hF0_le : F₀.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀.2 hF0_ne; omega
  have hF0'_le : F₀'.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀'.2 hF0'_ne; omega
  set mBox := m - 2 * κ₀
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).leadingCoeff = (c : K) ∧
      m + 1 - κ₀ ≤ (condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := by
    intro side u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h j).1
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = _; rw [hp.1, hF0_lc],
        by change m + 1 - κ₀ ≤ (F₀.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = _; rw [hp.1, hF0'_lc],
        by change m + 1 - κ₀ ≤ (F₀'.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀'.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
  have hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀.1 F₀'.1 side u ≠ 0 :=
    fun side u hu h0 => c.ne_zero (by rw [← (hG_props side u hu).1, h0, Polynomial.leadingCoeff_zero])
  have hCG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).Monic ∧
      m + 1 - κ₀ ≤ (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := fun side u hu =>
    ⟨monic_C_inv_mul_of_leadingCoeff c.ne_zero (hG_props side u hu).1,
     by rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; exact (hG_props side u hu).2.1,
     by rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; exact (hG_props side u hu).2.2⟩
  have hcross_deg : (crossGcdPolyK h F₀.1 F₀'.1).natDegree ≤ L ^ 2 * D_cr :=
    crossGcdPolyK_natDegree_le_of_not_bad (fun u hu => ⟨hG_ne false u hu, hG_ne true u hu⟩) hcross
  have hbase_deg : (tdualBaseBadModK h F₀.1 F₀'.1).natDegree ≤
      1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr :=
    (tdualBaseBadModK_natDegree_le h F₀.1 F₀'.1).trans (by omega)
  have hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ hstar := by
    intro side u hu; rw [sqfullPartK_C_mul (inv_ne_zero c.ne_zero)]
    cases side
    · exact (hgood0_u u hu).1
    · exact (hgood1_u u hu).1
  have hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₂ (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ D₀ := by
    intro side u hu; rw [j0SmoothSqfK_C_mul (inv_ne_zero c.ne_zero)]
    cases side
    · exact (hgood0_u u hu).2.1
    · exact (hgood1_u u hu).2.1
  set S_lp := tdualLargePrimesK h (c : K) F₀.1 F₀'.1 j₂
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact (Polynomial.natDegree_le_of_dvd
      ((mem_irredSuppK_iff (hCG_mon su.1 su.2 hu).1.ne_zero).mp hPsf).2.2
      (hCG_mon su.1 su.2 hu).1.ne_zero).trans (hCG_mon su.1 su.2 hu).2.2
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [irredSuppK_C_mul (inv_ne_zero c.ne_zero)] at hPsf
      have h1' : m - (2 * κ₀ + K_gap) ≤ P.natDegree := by dsimp only [mBox] at h1; omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0_u su.2 hu).2.2.1 P hPsf h1'; omega
      · rw [hs] at hPsf; have := (hgood1_u su.2 hu).2.2.1 P hPsf h1'; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [irredSuppK_C_mul (inv_ne_zero c.ne_zero)] at hPsf
      have h1' : (m - (2 * κ₀ + K_gap)) / 2 ≤ P.natDegree := by dsimp only [mBox] at h1; omega
      have h2' : P.natDegree ≤ (m + 1) / 2 := by dsimp only [mBox] at h2; omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0_u su.2 hu).2.2.2 P hPsf h1'; omega
      · rw [hs] at hPsf; have := (hgood1_u su.2 hu).2.2.2 P hPsf h1'; omega
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    tdualLargePrimesK_sum_ge_of_one_fibre_30 (d_min := m + 1 - κ₀) hL h
      (fun u hu => ⟨(hCG_mon false u hu).1, (hCG_mon false u hu).2.1⟩)
      (fun u hu => hsqf false u hu) (fun u hu => hsm false u hu) (by
        have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
        have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega); dsimp only [mBox]; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by dsimp only [mBox]; omega) hS_deg_le hS_no_top
  let S := buildTDualSplitOfTargetK h c.ne_zero hG_ne hsqf hsm (by dsimp only [mBox]; omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le_30 (d_max := m) h (fun side u hu =>
      ⟨(hCG_mon side u hu).1, (hCG_mon side u hu).2.2⟩)
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := mBox) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by dsimp only [mBox]; omega) hS_mon hS_sum_le hTge (by
        have hsub : m - mBox + j₂ = 2 * κ₀ + j₂ := by dsimp only [mBox]; omega
        rw [hsub]; exact by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (mBox - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ 2 * L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ 2 * L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRgap : mBox / 16 ≤ mBox - 2 * S.R.natDegree := by
    have hRp := (tdualSmallBadModK_props h c.ne_zero hG_ne hsqf hsm).2.1
    change mBox / 16 ≤ mBox - 2 * (tdualSmallBadModK h (c : K) F₀.1 F₀'.1 j₂).natDegree
    dsimp only [mBox] at *; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by dsimp only [mBox]; omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16, hqmb16⟩
  exact (gramInnerTwistedOddK_avg_le_splitVdCRhs_K hinj c.ne_zero hκ1 (by omega) hmH
      hF0_lc hF0'_lc hF0_deg hF0'_deg S hΦ).trans
    (tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) S ht_le
      (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
      hsumB hωm hqj2 hRterm hbr)

/-- **Phase-twisted even-degree Gram `L²` bound (`B_L2(Φ) ≤ C_even / m^4`)**. -/
theorem gram_l2_twisted_even_le_pow {L E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hmH : shiftMaxDegK h < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
    let S₀ : Finset (MonicDegK K m) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)
    let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set G₀ := S₀ \ E₀
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  rw [gram_l2_expand_eq S₁ G₀ M, hS₁card, hS₀card]
  have hinner_eq : ∀ F₀ F₀' : MonicDegK K m,
      (∑ F₁ ∈ S₁, (M F₁ F₀ : ℝ) * (M F₁ F₀' : ℝ)) = (gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ) := fun F₀ F₀' => by
    unfold gramInnerTwistedEvenK M; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    rw [signZ2_add]; push_cast; ring
  simp_rw [hinner_eq]; rw [← Finset.sum_product']
  set Pbad := (G₀ ×ˢ G₀).filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  set Pgood := (G₀ ×ˢ G₀).filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  have hsplit_sum : (∑ p ∈ G₀ ×ˢ G₀, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) =
      (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) +
      (∑ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (G₀ ×ˢ G₀) _ _).symm
  rw [hsplit_sum, add_div]
  have hbad_le : (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) ≤
        (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ p ∈ Pbad, |(gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)| :=
            Finset.sum_le_sum (fun p _ => le_abs_self _)
        _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have h1 : |gramInnerTwistedEvenK h m Φ p.1.1 p.2.1| ≤ (qK K : ℤ) ^ m := by
              unfold gramInnerTwistedEvenK
              calc _ ≤ ∑ _F₁ : Polynomial.degreeLT K m, (1 : ℤ) :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
                      rw [abs_mul, abs_mul, abs_signZ2, mul_one]
                      have ha := abs_prod_muK_le_one_30 (fun j => p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                      have hb := abs_prod_muK_le_one_30 (fun j => p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                      nlinarith [abs_nonneg (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)),
                        abs_nonneg (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j))]))
                _ = (qK K : ℤ) ^ m := by simp [card_degreeLTK]
            rw [← Int.cast_abs]; exact_mod_cast h1)
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤
        2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
      calc (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2
          ≤ ((((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
              (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ)) /
              ((qK K : ℝ) ^ m) ^ 2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
        _ ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) :=
            card_badCrossGcd_even_le (fun j => lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).1 hmH)
    have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ hqDcr
        rw [_root_.zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
      calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1)
          = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
        _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
  have hgood_le : (∑ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      have hg1 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have havg := good_pair_gramInnerTwistedEvenK_le_pow hinj hL hm49 hmH hK1 hjK hKm hE hR_sum hpack_fit
        hqj2 hqK hW16 hqmb16 hg1 hg2 hncr hΦ
      rw [div_le_iff₀ (by positivity)] at havg
      exact (le_abs_self _).trans havg
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ m) ^ 2 := by
      have h1 : Pgood.card ≤ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).card :=
        Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_monicDegK, ← sq] at h1; exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
      unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2) * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 :=
        add_le_add hbad_le hgood_le
    _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by ring

private noncomputable def oddLeadingUnitK_30 (m : ℕ) (F₀ : Polynomial.degreeLT K (m + 1)) : Kˣ :=
  if h0 : F₀.1 = 0 then 1 else Units.mk0 F₀.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr h0)

/-- **Phase-twisted odd-degree Gram `L²` bound (`B_L2(Φ) ≤ (q - 1)^2 * C_odd / m^4`)**. -/
theorem gram_l2_twisted_odd_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : shiftMaxDegK h + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤
      (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let S₁ : Finset (MonicDegK K m) := Finset.univ
    let S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hcs := leading_coeff_units_l2_cs_le (K := K) S₁ S₀ (S₀ \ E₀) (oddLeadingUnitK_30 m) M
  have hslice : ∀ c : Kˣ,
      (∑ F₁ ∈ S₁, (∑ F₀ ∈ (S₀ \ E₀).filter (fun y => oddLeadingUnitK_30 m y = c), (M F₁ F₀ : ℝ)) ^ 2) /
        ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := fun c => by
    set Gc := (S₀ \ E₀).filter (fun y => oddLeadingUnitK_30 m y = c)
    have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
      dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
    have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
      dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
    rw [gram_l2_expand_eq S₁ Gc M, hS₁card, hS₀card]
    have hinner_eq : ∀ F₀ F₀' : Polynomial.degreeLT K (m + 1),
        (∑ F₁ ∈ S₁, (M F₁ F₀ : ℝ) * (M F₁ F₀' : ℝ)) = (gramInnerTwistedOddK h m Φ F₀.1 F₀'.1 : ℝ) := fun F₀ F₀' => by
      unfold gramInnerTwistedOddK M; rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun F₁ _ => ?_)
      rw [signZ2_add]; push_cast; ring
    simp_rw [hinner_eq]; rw [← Finset.sum_product']
    set Pbad := (Gc ×ˢ Gc).filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
    set Pgood := (Gc ×ˢ Gc).filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
    have hsplit_sum : (∑ p ∈ Gc ×ˢ Gc, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) =
        (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) +
        (∑ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not (Gc ×ˢ Gc) _ _).symm
    rw [hsplit_sum, add_div]
    have hgood_ne_shift : ∀ F₀ : Polynomial.degreeLT K (m + 1),
        ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1 → ∀ a : Fin L, F₀.1 + split0K (h a) ≠ 0 :=
      fun F₀ hg a => by
        unfold isBadColOddK at hg; push Not at hg
        have hdeg := hg.1.2; have hu := (splitK_deg_le_shiftMaxDegK h a).1
        have hnd := (add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h a)) (by omega)).2
        intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; omega
    have hbad_le : (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) /
        ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hsum_le : (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) ≤
          (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
        calc _ ≤ ∑ p ∈ Pbad, |(gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)| :=
              Finset.sum_le_sum (fun p _ => le_abs_self _)
          _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
              have h1 : |gramInnerTwistedOddK h m Φ p.1.1 p.2.1| ≤ (qK K : ℤ) ^ m := by
                unfold gramInnerTwistedOddK
                calc _ ≤ ∑ _F₁ : MonicDegK K m, (1 : ℤ) :=
                      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
                        rw [abs_mul, abs_mul, abs_signZ2, mul_one]
                        have ha := abs_prod_muK_le_one_30 (fun j => p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        have hb := abs_prod_muK_le_one_30 (fun j => p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        nlinarith [abs_nonneg (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)),
                          abs_nonneg (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j))]))
                  _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
              rw [← Int.cast_abs]; exact_mod_cast h1)
          _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      have hPsub : Pbad ⊆ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
          (fun p => (∀ a : Fin L, p.1.1 + split0K (h a) ≠ 0 ∧ p.2.1 + split0K (h a) ≠ 0) ∧
            HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := by
        intro p hp; obtain ⟨hpm, hcr⟩ := Finset.mem_filter.mp hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpm
        have hg1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hg2 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a =>
          ⟨hgood_ne_shift p.1 hg1 a, hgood_ne_shift p.2 hg2 a⟩, hcr⟩
      have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
          2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
        calc (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2
            ≤ ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
                (fun p => (∀ a : Fin L, p.1.1 + split0K (h a) ≠ 0 ∧ p.2.1 + split0K (h a) ≠ 0) ∧
                  HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ)) /
                ((qK K : ℝ) ^ (m + 1)) ^ 2 :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
          _ ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) :=
              card_badCrossGcd_odd_le (fun j => by have := (splitK_deg_le_shiftMaxDegK h j).1; omega)
      have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
        have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
          refine le_trans ?_ hqDcr
          rw [_root_.zpow_neg, zpow_natCast, one_div]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
        calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1)
            = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
          _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
          _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
      calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
            div_le_div_of_nonneg_right hsum_le (by positivity)
        _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 := by field_simp [hqpos.ne']
        _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
    have hgood_le : (∑ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) /
        ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
      have hterm : ∀ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ) ≤
          (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
        obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
        obtain ⟨hp1G, hlc1⟩ := Finset.mem_filter.mp hp1; obtain ⟨hp2G, hlc2⟩ := Finset.mem_filter.mp hp2
        have hg1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
          (Finset.mem_sdiff.mp hp1G).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hg2 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
          (Finset.mem_sdiff.mp hp2G).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hne1 : p.1.1 ≠ 0 := by unfold isBadColOddK at hg1; push Not at hg1; exact hg1.1.1
        have hne2 : p.2.1 ≠ 0 := by unfold isBadColOddK at hg2; push Not at hg2; exact hg2.1.1
        have hlc1' : p.1.1.leadingCoeff = (c : K) := by
          have := congrArg Units.val hlc1
          simp only [oddLeadingUnitK_30, dite_eq_right hne1, Units.val_mk0] at this; exact this
        have hlc2' : p.2.1.leadingCoeff = (c : K) := by
          have := congrArg Units.val hlc2
          simp only [oddLeadingUnitK_30, dite_eq_right hne2, Units.val_mk0] at this; exact this
        have havg := good_pair_gramInnerTwistedOddK_le_pow hinj hL hκ1 hm_box48 hmH hK1 hjK hKm hE hR_sum
          hpack_fit hqj2 hqK hW16 hqmb16 c hlc1' hlc2' hg1 hg2 hncr hΦ
        rw [div_le_iff₀ (by positivity)] at havg; exact (le_abs_self _).trans havg
      have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ (m + 1)) ^ 2 := by
        have h1 : Pgood.card ≤
            (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).card :=
          Finset.card_le_univ Pgood
        rw [Finset.card_univ, Fintype.card_prod, card_degreeLTK, ← sq] at h1; exact_mod_cast h1
      have hCnn : 0 ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
        unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
      calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
              ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
        _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2) * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
        _ ≤ 1 * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
        _ = vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
    calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 :=
          add_le_add hbad_le hgood_le
      _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by ring
  calc _ ≤ ((qK K - 1 : ℕ) : ℝ) * ∑ c : Kˣ,
          (∑ F₁ ∈ S₁, (∑ F₀ ∈ (S₀ \ E₀).filter (fun y => oddLeadingUnitK_30 m y = c), (M F₁ F₀ : ℝ)) ^ 2) /
            ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) := hcs
    _ ≤ ((qK K - 1 : ℕ) : ℝ) * ∑ _c : Kˣ,
          (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => hslice c)) (Nat.cast_nonneg _)
    _ = ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul]
        change ((qK K - 1 : ℕ) : ℝ) * (((qK K - 1 : ℕ) : ℝ) * _) = _; ring

/-! ## §6. Exponent-2 Quadratic ANF Sarnak & Global Walsh `L^∞` Assembly -/

private theorem one_le_log_of_three_le_30 {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hexp : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at this

private noncomputable def badDensityConstK_30 (K : Type*) [Field K] [Fintype K] [CharP K 2] (L : ℕ) : ℝ :=
  let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  let Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  1 + (L : ℝ) * (Csqf + 1 + 10 * Cband)

private theorem badDensityConstK_30_pos (L : ℕ) : 0 < badDensityConstK_30 K L := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  unfold badDensityConstK_30; dsimp only; positivity

private theorem exp2_bad_densities_le_30 {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : Exp2LargeMParams K h m) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let Cδ := badDensityConstK_30 K L
    ((((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ (m + 1) ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30 (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (by nlinarith)).trans h1m_le
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))).trans h1m_le
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) :=
      add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log; dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49; have hmH := P.hmH
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2)
        ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd := density_isBadRowEvenK (K := K) (h := h) (m := m) (κ₀ := P.κ₀) (j₁ := P.j₁)
      (K_gap := P.j₁) (hstar := P.hstar) (D₀ := P.D₀1) (by omega) (by omega) hE1 hα1_pos
    have htop := hband_div (2 * P.κ₀ + P.j₁ + 1) (m - (2 * P.κ₀ + P.j₁)) (by push_cast; linarith) (by omega) (by omega)
    have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2) ((m - (2 * P.κ₀ + P.j₁)) / 2)
      (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
          have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
          linarith) (by omega) (by omega)
    have hκt := P.hqκ.trans h1m4_le; have hrkt := P.hrk1.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ Real.log (m : ℝ) / (m : ℝ) + (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)); linarith
      _ = Cδ * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [Cδ, badDensityConstK_30, Csqf, Cband]; ring
  · have hd := density_isBadColEvenK (K := K) (h := h) (m := m) (j₂ := P.j₂) (K_gap := P.j₂)
      (hstar := P.hstar) (D₀ := P.D₀2) (by omega) (by omega) hα2_pos
    have htop := hband_div (P.j₂ + 2) (m - 1 - P.j₂) (by push_cast; linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
    have hmid := hband_div (m / 2 + 1 - (m - 1 - P.j₂) / 2) ((m - 1 - P.j₂) / 2)
      (by have : (m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
          have hR : ((m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
          linarith) (by omega) (by omega)
    have hrkt := P.hrk2.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _); linarith
      _ = ((L : ℝ) * (Csqf + 1 + 10 * Cband)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [Cδ, badDensityConstK_30, Csqf, Cband]; linarith) (by positivity)) hm_pos.le
  · have hd := density_isBadRowOddK (K := K) (h := h) (m := m) (j₁ := P.j₁) (K_gap := P.j₁)
      (hstar := P.hstar) (D₀ := P.D₀1) (by omega) (by omega) hα1_pos
    have htop := hband_div P.j₁ (m + 1 - P.j₁) (by linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
    have hmid := hband_div ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2) (((m + 1) - P.j₁) / 2)
      (by have : ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
          have hR : (((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
          linarith) (by omega) (by omega)
    have hrkt := P.hrk1.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) + Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _); linarith
      _ = ((L : ℝ) * (Csqf + 1 + 10 * Cband)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [Cδ, badDensityConstK_30, Csqf, Cband]; linarith) (by positivity)) hm_pos.le
  · have hd := density_isBadColOddK (K := K) (h := h) (m := m) (κ₀ := P.κ₀) (j₂ := P.j₂)
      (K_gap := P.j₂) (hstar := P.hstar) (D₀ := P.D₀2) (by omega) (by omega) hE2 hα2_pos
    have htop := hband_div (2 * P.κ₀ + P.j₂ + 2) (m - (2 * P.κ₀ + P.j₂)) (by push_cast; linarith) (by omega) (by omega)
    have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2) ((m - (2 * P.κ₀ + P.j₂)) / 2)
      (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
          have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
          linarith) (by omega) (by omega)
    have hκt := P.hqκ.trans h1m4_le; have hrkt := P.hrk2.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ Real.log (m : ℝ) / (m : ℝ) + (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)); linarith
      _ = Cδ * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [Cδ, badDensityConstK_30, Csqf, Cband]; ring

/-- Uniform even-degree exponent-2 phase-twisted `L¹` fibre bound for all large `m`
and all quadratic ANF (`d_ANF ≤ 2`) phases `Φ`. -/
theorem thm_exp2_quad_anf_even_large_m_Fq {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X])
    (hh : Function.Injective h) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m → ∀ Φ : K[X] → ZMod 2, HasANFDegLeTwoK Φ →
      evenFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params (K := K) hL h
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := badDensityConstK_30 K L
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := badDensityConstK_30_pos L
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30 (by omega)
  set S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
  set S₀ : Finset (MonicDegK K m) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hlhs_eq : evenFullSpacePhaseFibreL1K h m Φ =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold evenFullSpacePhaseFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_mul_signZ2_le_one_30 _ _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m ≤ C₁ / (m : ℝ) ^ 3 := fun F₁ hF₁ => by
      have hg : ¬ isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
        (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
        unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
      rw [heq]
      exact good_row_even_twisted_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL P.hκ1
        P.hm_box48 P.hmH P.hj1_1 le_rfl (by have := P.hK1_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
        P.hR1 P.hpack1 P.hqj1 P.hqj1 P.hW16_1 P.hqmb16_1 hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0, _, _⟩ := exp2_bad_densities_le_30 hL P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 := by
    have hmb_le : (m - 2 * P.κ₀) / 16 ≤ (m - 1) / 16 := Nat.div_le_div_right (by have := P.hκ1; omega)
    have hqmb16' : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) := by
      refine le_trans ?_ P.hqmb16_2
      rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hmb_le)
    exact gram_l2_twisted_even_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hm49 (by have := P.hmH; omega)
      P.hj2_1 le_rfl (by have := P.hK2_le; have := P.hκ1; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      (P.hR2.trans (Nat.div_le_div_right (by have := P.hκ1; omega)))
      ((Nat.mul_le_mul_left (4 * L + 1) (by have := P.hκ1; omega)).trans P.hpack2)
      P.hqj2 P.hqj2 P.hqκ P.hW16_2 hqmb16' hΦ
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-- Uniform odd-degree exponent-2 phase-twisted `L¹` fibre bound for all large `m`
and all quadratic ANF (`d_ANF ≤ 2`) phases `Φ`. -/
theorem thm_exp2_quad_anf_odd_large_m_Fq {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X])
    (hh : Function.Injective h) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m → ∀ Φ : K[X] → ZMod 2, HasANFDegLeTwoK Φ →
      oddFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params (K := K) hL h
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := badDensityConstK_30 K L
  set CL2 : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L))
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := badDensityConstK_30_pos L
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30 (by omega)
  set S₁ : Finset (MonicDegK K m) := Finset.univ
  set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
    dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
  have hlhs_eq : oddFullSpacePhaseFibreL1K h m Φ =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold oddFullSpacePhaseFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1))]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_mul_signZ2_le_one_30 _ _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1) ≤ C₁ / (m : ℝ) ^ 3 :=
      fun F₁ hF₁ => by
        have hg : ¬ isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
          (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
          unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
        rw [heq]
        have hqmb16' : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤
            (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) := by
          refine le_trans ?_ P.hqmb16_1
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by omega)))
        exact good_row_odd_twisted_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
          (by have := P.hm49; omega) (by have := P.hmH; omega) P.hj1_1 le_rfl
          (by have := P.hK1_le; omega)
          (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
          ((Nat.add_le_add_right (Nat.add_le_add_right (badShiftPolyK_natDegree_le_max h) _) _).trans
            (P.hR1.trans (Nat.div_le_div_right (by omega))))
          ((Nat.mul_le_mul_left (2 * L + 1) (Nat.le_add_left P.j₁ (2 * P.κ₀))).trans P.hpack1)
          P.hqj1 P.hqj1 P.hW16_1 hqmb16' hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1)) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨_, _, hδ1, hδ0⟩ := exp2_bad_densities_le_30 hL P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_twisted_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hm_box48
      (by have := P.hmH; omega) P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2 hΦ
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-- **HEADLINE THEOREM 3A (Global Quadratic ANF `d_ANF ≤ 2` Fibrewise `L¹` Exponent-2 Disjointness)**:
Uniformly over all `Φ : K[X] → ZMod 2` with `HasANFDegLeTwoK Φ`, for all `n ≥ 2`,
`fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_quad_anf_fibreL1_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ Φ : K[X] → ZMod 2, HasANFDegLeTwoK Φ →
      fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨Me, hMe, Ce, hCe_pos, hCe⟩ := thm_exp2_quad_anf_even_large_m_Fq (K := K) hL h hh
  obtain ⟨Mo, hMo, Co, hCo_pos, hCo⟩ := thm_exp2_quad_anf_odd_large_m_Fq (K := K) hL h hh
  set M₀ := max Me Mo
  set N₀ := 2 * M₀ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := 9 * (Ce + Co) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun n hn Φ hΦ => ?_⟩
  by_cases hn_small : n < N₀
  · have hle1 : fullSpacePhaseFibreL1K K h n Φ ≤ 1 := by
      unfold fullSpacePhaseFibreL1K; split_ifs
      · exact evenFullSpacePhaseFibreL1K_le_one h (n / 2) Φ
      · exact oddFullSpacePhaseFibreL1K_le_one h (n / 2) Φ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hn_small
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h1_le : 1 ≤ C_fin * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      have hsq_n : (n : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le 2
      have hsq_l : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
      dsimp only [C_fin]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
      exact mul_le_mul hsq_n hsq_l (sq_nonneg _) (sq_nonneg _)
    have hCf_le : C_fin ≤ C := by dsimp only [C]; linarith
    exact hle1.trans (h1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCf_le (sq_nonneg _)) (sq_nonneg _)))
  · push Not at hn_small
    set m := n / 2
    have hm_ge_Me : Me ≤ m := by omega
    have hm_ge_Mo : Mo ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ n))
    have hratio : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hn_pos 2)]
      have h1 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlogm_nn hlog_le 2
      have h2 : (n : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
        have hn3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
        nlinarith
      calc (Real.log (m : ℝ)) ^ 2 * (n : ℝ) ^ 2
          ≤ (Real.log (n : ℝ)) ^ 2 * (9 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = 9 * (Real.log (n : ℝ)) ^ 2 * (m : ℝ) ^ 2 := by ring
    have hstep : fullSpacePhaseFibreL1K K h n Φ ≤ (Ce + Co) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
      unfold fullSpacePhaseFibreL1K; split_ifs
      · exact (hCe m hm_ge_Me Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · exact (hCo m hm_ge_Mo Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc fullSpacePhaseFibreL1K K h n Φ
        ≤ (Ce + Co) * (9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = 9 * (Ce + Co) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity])
            (sq_nonneg _)) (sq_nonneg _)

/-- **HEADLINE THEOREM 3 (Global Quadratic ANF `d_ANF ≤ 2` Sarnak Disjointness at Exponent 2)**:
For every finite field `K` of char `2`, `L ≥ 1`, injective `h : Fin L → K[X]`, there exists `C > 0`
such that for all `n ≥ 2` and all `Φ : K[X] → ZMod 2` with `HasANFDegLeTwoK Φ`,
`|fullSpacePhaseCorrK K h n Φ| ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_quad_anf_sarnak_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ Φ : K[X] → ZMod 2, HasANFDegLeTwoK Φ →
      |fullSpacePhaseCorrK K h n Φ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_quad_anf_fibreL1_Fq (K := K) hL h hh
  exact ⟨C, hCpos, fun n hn Φ hΦ =>
    (abs_fullSpacePhaseCorrK_le_fullSpacePhaseFibreL1K h n Φ).trans (hC n hn Φ hΦ)⟩

/-- **HEADLINE THEOREM 1A (Global Additive / Walsh Fibrewise `L¹` Exponent-2 Theorem)**:
Uniformly over all additive characters `γ : K[X] →+ ZMod 2`, for all `n ≥ 2`,
`fullSpaceWalshFibreL1K K h n γ ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_walsh_fibreL1_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ γ : K[X] →+ ZMod 2,
      fullSpaceWalshFibreL1K K h n γ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_quad_anf_fibreL1_Fq (K := K) hL h hh
  exact ⟨C, hCpos, fun n hn γ => hC n hn γ (hasANFDegLeTwoK_of_addMonoidHom γ)⟩

/-- **HEADLINE THEOREM 1 (Global Additive / Walsh `L^∞` Exponent-2 Theorem)**:
Uniformly over all additive characters `γ : K[X] →+ ZMod 2`, for all `n ≥ 2`,
`|fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_walsh_linfty_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ γ : K[X] →+ ZMod 2,
      |fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_quad_anf_sarnak_Fq (K := K) hL h hh
  exact ⟨C, hCpos, fun n hn γ => hC n hn γ (hasANFDegLeTwoK_of_addMonoidHom γ)⟩

/-! ## §7. Discrete Walsh–Fourier Parseval on `degreeLT K n` & Gowers `U²` Exponent Doubling -/

/-- Canonical `ZMod 2`-module structure on an additive abelian group of exponent `2`. -/
@[instance_reducible] private def zmod2ModuleOfTwo30 {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) : Module (ZMod 2) G :=
  have hcases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  { smul := fun a x => if a = 0 then 0 else x,
    one_smul := fun x => show (if (1 : ZMod 2) = 0 then (0 : G) else x) = x by simp,
    mul_smul := fun a b x => show (if a * b = 0 then (0 : G) else x) =
      (if a = 0 then 0 else if b = 0 then 0 else x) by
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp,
    smul_zero := fun a => show (if a = 0 then (0 : G) else 0) = 0 by simp,
    smul_add := fun a x y => show (if a = 0 then (0 : G) else x + y) =
      (if a = 0 then 0 else x) + (if a = 0 then 0 else y) by
      rcases hcases a with rfl | rfl <;> simp,
    add_smul := fun a b x => show (if a + b = 0 then (0 : G) else x) =
      (if a = 0 then 0 else x) + (if b = 0 then 0 else x) by
      rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
      · simp
      · simp
      · simp
      · rw [CharTwo.add_self_eq_zero]; simp [h2 x],
    zero_smul := fun x => show (if (0 : ZMod 2) = 0 then (0 : G) else x) = 0 by simp }

private theorem exists_char_ne_zero_30 {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {x : G} (hx : x ≠ 0) :
    ∃ γ : G →+ ZMod 2, γ x = 1 := by
  let _ : Module (ZMod 2) G := zmod2ModuleOfTwo30 h2
  let B := Module.Basis.ofVectorSpace (ZMod 2) G
  have hex : ∃ i, B.repr x i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hx; apply B.repr.injective; ext i; simpa using hall i
  obtain ⟨i, hi⟩ := hex
  refine ⟨(B.coord i).toAddMonoidHom, ?_⟩
  have hv : B.coord i x = B.repr x i := rfl
  change B.coord i x = 1; rw [hv]
  generalize h : B.repr x i = c at hi ⊢
  fin_cases c
  · exact absurd rfl hi
  · rfl

/-- `Fintype` instance on the Pontryagin dual `G →+ ZMod 2` for finite `G`. -/
@[instance_reducible] noncomputable def fintypeDualZMod2 {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype (G →+ ZMod 2) :=
  Fintype.ofInjective (fun γ : G →+ ZMod 2 => (γ : G → ZMod 2)) (fun _ _ h => DFunLike.coe_injective h)

private theorem sum_dual_signZ2_30 {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (x : G) :
    letI : Fintype (G →+ ZMod 2) := fintypeDualZMod2
    (∑ γ : G →+ ZMod 2, (signZ2 (γ x) : ℝ)) = if x = 0 then (Fintype.card (G →+ ZMod 2) : ℝ) else 0 := by
  let _ : Fintype (G →+ ZMod 2) := fintypeDualZMod2
  by_cases hx : x = 0
  · subst hx; simp [signZ2_zero]
  · rw [ite_eq_right hx]
    obtain ⟨γ₀, hγ₀⟩ := exists_char_ne_zero_30 h2 hx
    have hshift : (∑ γ : G →+ ZMod 2, (signZ2 (γ x) : ℝ)) =
        ∑ γ : G →+ ZMod 2, (signZ2 ((γ + γ₀) x) : ℝ) :=
      (Equiv.sum_comp (Equiv.addRight γ₀) (fun γ : G →+ ZMod 2 => (signZ2 (γ x) : ℝ))).symm
    have hneg : (∑ γ : G →+ ZMod 2, (signZ2 ((γ + γ₀) x) : ℝ)) =
        -(∑ γ : G →+ ZMod 2, (signZ2 (γ x) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      simp only [AddMonoidHom.add_apply, signZ2_add, hγ₀, signZ2_one, Int.cast_mul, Int.cast_neg,
        Int.cast_one]
      ring
    linarith

private theorem sum_primal_signZ2_30 {G : Type*} [AddCommGroup G] [Fintype G] (γ : G →+ ZMod 2) :
    (∑ x : G, (signZ2 (γ x) : ℝ)) = if γ = 0 then (Fintype.card G : ℝ) else 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [signZ2_zero]
  · rw [ite_eq_right hγ]
    have hex : ∃ x₀ : G, γ x₀ = 1 := by
      by_contra hall; push Not at hall
      apply hγ; ext x; have hx := hall x; generalize h : γ x = c at hx ⊢
      fin_cases c
      · rfl
      · exact absurd rfl hx
    obtain ⟨x₀, hx₀⟩ := hex
    have hshift : (∑ x : G, (signZ2 (γ x) : ℝ)) = ∑ x : G, (signZ2 (γ (x + x₀)) : ℝ) :=
      (Equiv.sum_comp (Equiv.addRight x₀) (fun x : G => (signZ2 (γ x) : ℝ))).symm
    have hneg : (∑ x : G, (signZ2 (γ (x + x₀)) : ℝ)) = -(∑ x : G, (signZ2 (γ x) : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_add, signZ2_add, hx₀, signZ2_one]; push_cast; ring
    linarith

private theorem card_dual_eq_card_30 {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) :
    letI : Fintype (G →+ ZMod 2) := fintypeDualZMod2
    (Fintype.card (G →+ ZMod 2) : ℝ) = (Fintype.card G : ℝ) := by
  let _ : Fintype (G →+ ZMod 2) := fintypeDualZMod2
  have h1 : (∑ x : G, ∑ γ : G →+ ZMod 2, (signZ2 (γ x) : ℝ)) = (Fintype.card (G →+ ZMod 2) : ℝ) := by
    simp_rw [sum_dual_signZ2_30 h2]; simp
  have h2' : (∑ γ : G →+ ZMod 2, ∑ x : G, (signZ2 (γ x) : ℝ)) = (Fintype.card G : ℝ) := by
    simp_rw [sum_primal_signZ2_30]; simp
  rw [← h1, Finset.sum_comm, h2']

/-- Additive projection `K[X] →+ degreeLT K n` given by `p ↦ p %ₘ X^n`. -/
noncomputable def truncDegLTHom (K : Type*) [Field K] (n : ℕ) :
    K[X] →+ Polynomial.degreeLT K n where
  toFun p := ⟨p %ₘ Polynomial.X ^ n, by
    rw [Polynomial.mem_degreeLT]
    have h := Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow n)
    rwa [Polynomial.degree_X_pow] at h⟩
  map_zero' := Subtype.ext (Polynomial.zero_modByMonic _)
  map_add' p q := Subtype.ext (Polynomial.add_modByMonic p q)

omit [Fintype K] [CharP K 2] in
theorem truncDegLTHom_X_pow_add (n : ℕ) (x : Polynomial.degreeLT K n) :
    truncDegLTHom K n (Polynomial.X ^ n + x.1) = x := by
  apply Subtype.ext
  change (Polynomial.X ^ n + x.1) %ₘ Polynomial.X ^ n = x.1
  rw [Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow n)).mpr dvd_rfl,
    zero_add, (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow n)).mpr
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp x.2)]

/-- Bijection `MonicDegK K n ≃ degreeLT K n` via `F ↦ F + X^n` (inverse `x ↦ X^n + x`). -/
noncomputable def monicDegEquivDegreeLTK (K : Type*) [Field K] [CharP K 2] (n : ℕ) :
    MonicDegK K n ≃ Polynomial.degreeLT K n where
  toFun F := truncDegLTHom K n F.1
  invFun x := ⟨Polynomial.X ^ n + x.1, by
    have hlt : x.1.degree < (Polynomial.X ^ n : K[X]).degree := by
      rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp x.2
    exact ⟨(Polynomial.monic_X_pow n).add_of_left hlt, by
      rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
        Polynomial.natDegree_X_pow]⟩⟩
  left_inv F := Subtype.ext (by
    change Polynomial.X ^ n + F.1 %ₘ Polynomial.X ^ n = F.1
    have hdiv := Polynomial.modByMonic_add_div F.1 (Polynomial.X ^ n)
    set q := F.1 /ₘ Polynomial.X ^ n
    have hq1 : q = 1 := by
      have hq0 : q ≠ 0 := fun h0 => by
        rw [h0, mul_zero, add_zero] at hdiv
        have hlt := Polynomial.degree_modByMonic_lt F.1 (Polynomial.monic_X_pow n)
        rw [hdiv, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2] at hlt
        exact lt_irrefl _ hlt
      have hrem_lt : (F.1 %ₘ Polynomial.X ^ n).degree < (Polynomial.X ^ n * q).degree := by
        have h1 := Polynomial.degree_modByMonic_lt F.1 (Polynomial.monic_X_pow n)
        rw [Polynomial.degree_X_pow] at h1
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero) hq0),
          Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) hq0, Polynomial.natDegree_X_pow]
        exact lt_of_lt_of_le h1 (WithBot.coe_le_coe.mpr (Nat.le_add_right n q.natDegree))
      have hdegq : q.natDegree = 0 := by
        have hd : F.1.natDegree = (Polynomial.X ^ n * q).natDegree := by
          rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hrem_lt)]
        rw [F.2.2, Polynomial.natDegree_mul (pow_ne_zero n Polynomial.X_ne_zero) hq0, Polynomial.natDegree_X_pow] at hd
        omega
      have hlcq : q.leadingCoeff = 1 := by
        have hlc : (Polynomial.X ^ n * q).leadingCoeff = F.1.leadingCoeff := by
          rw [← hdiv, Polynomial.leadingCoeff_add_of_degree_lt hrem_lt]
        rwa [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_pow n).leadingCoeff, one_mul,
          F.2.1.leadingCoeff] at hlc
      have hcq0 : q.coeff 0 = 1 := by
        rw [← hdegq, ← Polynomial.leadingCoeff, hlcq]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdegq, hcq0, map_one]
    rw [hq1, mul_one, add_comm] at hdiv; exact hdiv)
  right_inv x := truncDegLTHom_X_pow_add n x

/-- Shifted Chowla function `g(x) = ∏_j μ(X^n + x + h_j)` on the `𝔽₂`-vector space `degreeLT K n`. -/
noncomputable def chowlaShiftFnK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) (x : Polynomial.degreeLT K n) : ℝ :=
  ((∏ j : Fin L, muK (Polynomial.X ^ n + x.1 + h j) : ℤ) : ℝ)

/-- Standard Gowers `U²` fourth power on `V_n = degreeLT K n`:
`‖g‖_{U²}^4 = q^{-3n} ∑_{x, a, b ∈ V_n} g(x) g(x+a) g(x+b) g(x+a+b)`. -/
noncomputable def gowersU2Pow4K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) : ℝ :=
  letI : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  let g := chowlaShiftFnK K h n
  (1 / (qK K : ℝ) ^ (3 * n)) *
    ∑ x : Polynomial.degreeLT K n, ∑ a : Polynomial.degreeLT K n, ∑ b : Polynomial.degreeLT K n,
      g x * g (x + a) * g (x + b) * g (x + a + b)

/-- Every Walsh coefficient on `degreeLT K n` equals `fullSpaceWalshCorrK` of its `truncDegLTHom` extension. -/
theorem walshHat_chowlaShiftFnK_eq {L : ℕ} (h : Fin L → K[X]) (n : ℕ)
    (γ : Polynomial.degreeLT K n →+ ZMod 2) :
    letI : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
    (1 / (qK K : ℝ) ^ n) * ∑ x : Polynomial.degreeLT K n, (signZ2 (γ x) : ℝ) * chowlaShiftFnK K h n x =
      fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n)) := by
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  let _ : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  unfold fullSpaceWalshCorrK fullSpacePhaseCorrK chowlaShiftFnK
  congr 1; rw [Int.cast_sum]
  symm
  refine Fintype.sum_equiv (monicDegEquivDegreeLTK K n) _ _ (fun F => ?_)
  have hF : Polynomial.X ^ n + (monicDegEquivDegreeLTK K n F).1 = F.1 :=
    congrArg Subtype.val ((monicDegEquivDegreeLTK K n).left_inv F)
  simp only [AddMonoidHom.comp_apply, Int.cast_mul]
  rw [hF]; change _ = (signZ2 (γ (truncDegLTHom K n F.1)) : ℝ) * _; ring

/-- **Exact `L²`-Parseval bound on `degreeLT K n`**:
`∑_{γ ∈ dual(V_n)} (fullSpaceWalshCorrK K h n (γ ∘ trunc))^2 ≤ 1`. -/
theorem parseval_walshCorr_le_one {L : ℕ} (h : Fin L → K[X]) (n : ℕ) :
    letI : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
    letI : Fintype (Polynomial.degreeLT K n →+ ZMod 2) := fintypeDualZMod2
    (∑ γ : Polynomial.degreeLT K n →+ ZMod 2,
      (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 2) ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  let _ : Fintype (Polynomial.degreeLT K n →+ ZMod 2) := fintypeDualZMod2
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2 : ∀ x : Polynomial.degreeLT K n, x + x = 0 := fun x => Subtype.ext (add_self_polyK x.1)
  have hcardG : (Fintype.card (Polynomial.degreeLT K n) : ℝ) = (qK K : ℝ) ^ n := by
    rw [card_degreeLTK]; push_cast; rfl
  set g := chowlaShiftFnK K h n
  have hexp : ∀ γ : Polynomial.degreeLT K n →+ ZMod 2,
      (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 2 =
      (1 / (qK K : ℝ) ^ (2 * n)) *
        ∑ x : Polynomial.degreeLT K n, ∑ y : Polynomial.degreeLT K n,
          (signZ2 (γ (x + y)) : ℝ) * (g x * g y) := fun γ => by
    rw [← walshHat_chowlaShiftFnK_eq h n γ, mul_pow, _root_.one_div_pow, ← pow_mul, mul_comm n 2]
    congr 1; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [map_add, signZ2_add, Int.cast_mul]; ring
  simp_rw [hexp]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : (∑ x : Polynomial.degreeLT K n, ∑ γ : Polynomial.degreeLT K n →+ ZMod 2,
        ∑ y : Polynomial.degreeLT K n, (signZ2 (γ (x + y)) : ℝ) * (g x * g y)) =
      ∑ x : Polynomial.degreeLT K n, ∑ y : Polynomial.degreeLT K n,
        (g x * g y) * ∑ γ : Polynomial.degreeLT K n →+ ZMod 2, (signZ2 (γ (x + y)) : ℝ) :=
    Finset.sum_congr rfl (fun x _ => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hswap]
  have hdiag : ∀ x : Polynomial.degreeLT K n,
      (∑ y : Polynomial.degreeLT K n, (g x * g y) *
        ∑ γ : Polynomial.degreeLT K n →+ ZMod 2, (signZ2 (γ (x + y)) : ℝ)) =
      (qK K : ℝ) ^ n * g x ^ 2 := fun x => by
    simp_rw [sum_dual_signZ2_30 h2, card_dual_eq_card_30 h2, hcardG]
    rw [Finset.sum_eq_single x]
    · rw [h2 x, ite_eq_left rfl]; ring
    · intro y _ hyx
      have hne : x + y ≠ 0 := fun h0 => hyx (by
        calc y = (x + x) + y := by rw [h2 x, zero_add]
          _ = x + (x + y) := by abel
          _ = x := by rw [h0, add_zero])
      rw [ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  simp_rw [hdiag, ← Finset.mul_sum]
  have hg2 : ∀ x : Polynomial.degreeLT K n, g x ^ 2 ≤ 1 := fun x => by
    have h1 : |g x| ≤ 1 := by dsimp only [g, chowlaShiftFnK]; exact_mod_cast abs_prod_muK_le_one_30 _
    rw [← sq_abs (g x)]; nlinarith [abs_nonneg (g x)]
  have hsum_le : (∑ x : Polynomial.degreeLT K n, g x ^ 2) ≤ (qK K : ℝ) ^ n := by
    calc _ ≤ ∑ _x : Polynomial.degreeLT K n, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hg2 x)
      _ = (qK K : ℝ) ^ n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcardG]
  have hpow2 : (qK K : ℝ) ^ (2 * n) = (qK K : ℝ) ^ n * (qK K : ℝ) ^ n := by rw [two_mul, pow_add]
  calc (1 / (qK K : ℝ) ^ (2 * n)) * ((qK K : ℝ) ^ n * ∑ x : Polynomial.degreeLT K n, g x ^ 2)
      ≤ (1 / (qK K : ℝ) ^ (2 * n)) * ((qK K : ℝ) ^ n * (qK K : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
    _ = 1 := by rw [hpow2]; field_simp [hqpos.ne']

/-- **Exact `U²`-Parseval identity on `degreeLT K n`**:
`gowersU2Pow4K K h n = ∑_{γ ∈ dual(V_n)} (fullSpaceWalshCorrK K h n (γ ∘ trunc))^4`. -/
theorem gowersU2Pow4K_eq_sum_walshCorr_pow_four {L : ℕ} (h : Fin L → K[X]) (n : ℕ) :
    letI : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
    letI : Fintype (Polynomial.degreeLT K n →+ ZMod 2) := fintypeDualZMod2
    gowersU2Pow4K K h n =
      ∑ γ : Polynomial.degreeLT K n →+ ZMod 2,
        (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  let _ : Fintype (Polynomial.degreeLT K n →+ ZMod 2) := fintypeDualZMod2
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2 : ∀ x : Polynomial.degreeLT K n, x + x = 0 := fun x => Subtype.ext (add_self_polyK x.1)
  have hcardG : (Fintype.card (Polynomial.degreeLT K n) : ℝ) = (qK K : ℝ) ^ n := by
    rw [card_degreeLTK]; push_cast; rfl
  set g := chowlaShiftFnK K h n
  symm
  have h4 : ∀ γ : Polynomial.degreeLT K n →+ ZMod 2,
      (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 4 =
      (1 / (qK K : ℝ) ^ (4 * n)) *
        ∑ x₁ : Polynomial.degreeLT K n, ∑ x₂ : Polynomial.degreeLT K n,
          ∑ x₃ : Polynomial.degreeLT K n, ∑ x₄ : Polynomial.degreeLT K n,
            (signZ2 (γ (x₁ + x₂ + x₃ + x₄)) : ℝ) * (g x₁ * g x₂ * g x₃ * g x₄) := fun γ => by
    rw [← walshHat_chowlaShiftFnK_eq h n γ, mul_pow, _root_.one_div_pow, ← pow_mul, mul_comm n 4]
    congr 1
    set a : Polynomial.degreeLT K n → ℝ := fun x => (signZ2 (γ x) : ℝ) * g x
    have hpow4 : (∑ x : Polynomial.degreeLT K n, a x) ^ 4 =
        ∑ x₁, ∑ x₂, ∑ x₃, ∑ x₄, a x₁ * a x₂ * a x₃ * a x₄ := by
      have hmul : ∀ u v : Polynomial.degreeLT K n → ℝ,
          (∑ x, u x) * (∑ y, v y) = ∑ x, ∑ y, u x * v y := fun u v => by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => Finset.mul_sum _ _ _)
      rw [show (∑ x, a x) ^ 4 = ((∑ x, a x) * (∑ x, a x)) * ((∑ x, a x) * (∑ x, a x)) by ring,
        hmul a a, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x₃ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x₄ _ => by ring)
    rw [hpow4]
    refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ =>
      Finset.sum_congr rfl (fun x₃ _ => Finset.sum_congr rfl (fun x₄ _ => ?_))))
    dsimp only [a]; simp only [map_add, signZ2_add, Int.cast_mul]; ring
  simp_rw [h4]; rw [← Finset.mul_sum]
  have hcomm : (∑ γ : Polynomial.degreeLT K n →+ ZMod 2,
        ∑ x₁ : Polynomial.degreeLT K n, ∑ x₂ : Polynomial.degreeLT K n,
          ∑ x₃ : Polynomial.degreeLT K n, ∑ x₄ : Polynomial.degreeLT K n,
            (signZ2 (γ (x₁ + x₂ + x₃ + x₄)) : ℝ) * (g x₁ * g x₂ * g x₃ * g x₄)) =
      ∑ x₁ : Polynomial.degreeLT K n, ∑ x₂ : Polynomial.degreeLT K n,
        ∑ x₃ : Polynomial.degreeLT K n, ∑ x₄ : Polynomial.degreeLT K n,
          (g x₁ * g x₂ * g x₃ * g x₄) *
            ∑ γ : Polynomial.degreeLT K n →+ ZMod 2, (signZ2 (γ (x₁ + x₂ + x₃ + x₄)) : ℝ) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₃ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₄ _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hcomm]
  have hcol : ∀ x₁ x₂ x₃ : Polynomial.degreeLT K n,
      (∑ x₄ : Polynomial.degreeLT K n, (g x₁ * g x₂ * g x₃ * g x₄) *
        ∑ γ : Polynomial.degreeLT K n →+ ZMod 2, (signZ2 (γ (x₁ + x₂ + x₃ + x₄)) : ℝ)) =
      (qK K : ℝ) ^ n * (g x₁ * g x₂ * g x₃ * g (x₁ + x₂ + x₃)) := fun x₁ x₂ x₃ => by
    simp_rw [sum_dual_signZ2_30 h2, card_dual_eq_card_30 h2, hcardG]
    rw [Finset.sum_eq_single (x₁ + x₂ + x₃)]
    · rw [h2 (x₁ + x₂ + x₃), ite_eq_left rfl]; ring
    · intro x₄ _ hne
      have hnz : x₁ + x₂ + x₃ + x₄ ≠ 0 := fun h0 => hne (by
        calc x₄ = ((x₁ + x₂ + x₃) + (x₁ + x₂ + x₃)) + x₄ := by rw [h2 _, zero_add]
          _ = (x₁ + x₂ + x₃) + (x₁ + x₂ + x₃ + x₄) := by abel
          _ = x₁ + x₂ + x₃ := by rw [h0, add_zero])
      rw [ite_eq_right hnz, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simp_rw [hcol, ← Finset.mul_sum]
  have hreidx : (∑ x₁ : Polynomial.degreeLT K n, ∑ x₂ : Polynomial.degreeLT K n,
        ∑ x₃ : Polynomial.degreeLT K n, g x₁ * g x₂ * g x₃ * g (x₁ + x₂ + x₃)) =
      ∑ x : Polynomial.degreeLT K n, ∑ a : Polynomial.degreeLT K n, ∑ b : Polynomial.degreeLT K n,
        g x * g (x + a) * g (x + b) * g (x + a + b) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hbij : (∑ x₂ : Polynomial.degreeLT K n, ∑ x₃ : Polynomial.degreeLT K n,
          g x * g x₂ * g x₃ * g (x + x₂ + x₃)) =
        ∑ a : Polynomial.degreeLT K n, ∑ b : Polynomial.degreeLT K n,
          g x * g (x + a) * g (x + b) * g (x + (x + a) + (x + b)) := by
      rw [← Equiv.sum_comp (Equiv.addLeft x)]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      exact (Equiv.sum_comp (Equiv.addLeft x)
        (fun x₃ => g x * g (x + a) * g x₃ * g (x + (x + a) + x₃))).symm
    rw [hbij]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hx3 : x + (x + a) + (x + b) = x + a + b := by
      calc x + (x + a) + (x + b) = (x + x) + x + a + b := by abel
        _ = x + a + b := by rw [h2 x, zero_add]
    rw [hx3]
  rw [hreidx]; unfold gowersU2Pow4K
  have hpow4 : (qK K : ℝ) ^ (4 * n) = (qK K : ℝ) ^ n * (qK K : ℝ) ^ (3 * n) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow4]; field_simp [hqpos.ne']; rfl

theorem gowersU2Pow4K_nonneg {L : ℕ} (h : Fin L → K[X]) (n : ℕ) :
    0 ≤ gowersU2Pow4K K h n := by
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  let _ : Fintype (Polynomial.degreeLT K n →+ ZMod 2) := fintypeDualZMod2
  rw [gowersU2Pow4K_eq_sum_walshCorr_pow_four]
  exact Finset.sum_nonneg (fun _ _ => by positivity)

/-- **HEADLINE THEOREM 2A (Gowers `U²` Fourth-Power Exponent-4 Bound)**:
For every finite field `K` of char `2`, `L ≥ 1`, injective `h : Fin L → K[X]`, there exists `C > 0`
such that for all `n ≥ 2`, `gowersU2Pow4K K h n ≤ C * (Real.log n)^4 / n^4`. -/
theorem thm_exp2_gowers_u2_pow4_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      gowersU2Pow4K K h n ≤ C * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4 := by
  obtain ⟨Cw, hCw_pos, hCw⟩ := thm_exp2_walsh_linfty_Fq (K := K) hL h hh
  refine ⟨Cw ^ 2, sq_pos_of_pos hCw_pos, fun n hn => ?_⟩
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  let _ : Fintype (Polynomial.degreeLT K n →+ ZMod 2) := fintypeDualZMod2
  rw [gowersU2Pow4K_eq_sum_walshCorr_pow_four]
  set B : ℝ := Cw * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hle_sum : (∑ γ : Polynomial.degreeLT K n →+ ZMod 2,
      (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 4) ≤
      B ^ 2 * ∑ γ : Polynomial.degreeLT K n →+ ZMod 2,
        (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun γ _ => ?_)
    have hγ := hCw n hn (γ.comp (truncDegLTHom K n))
    have hsq : (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hγ 2
    calc (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 4
        = (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 2 *
          (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 2 := by ring
      _ ≤ B ^ 2 * (fullSpaceWalshCorrK K h n (γ.comp (truncDegLTHom K n))) ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  calc _ ≤ B ^ 2 * 1 := hle_sum.trans (mul_le_mul_of_nonneg_left (parseval_walshCorr_le_one h n) (sq_nonneg _))
    _ = Cw ^ 2 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4 := by dsimp only [B]; ring

/-- **HEADLINE THEOREM 2 (Gowers `U²` Norm Exponent Doubling: `n^{-1/2} → (log n) / n`)**:
For every finite field `K` of char `2`, `L ≥ 1`, injective `h : Fin L → K[X]`, there exists `C > 0`
such that for all `n ≥ 2`, `(gowersU2Pow4K K h n) ^ (1 / 4 : ℝ) ≤ C * Real.log n / n`. -/
theorem thm_exp2_gowers_u2_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (gowersU2Pow4K K h n) ^ (1 / 4 : ℝ) ≤ C * Real.log (n : ℝ) / (n : ℝ) := by
  obtain ⟨C4, hC4_pos, hC4⟩ := thm_exp2_gowers_u2_pow4_Fq (K := K) hL h hh
  refine ⟨C4 ^ (1 / 4 : ℝ), Real.rpow_pos_of_pos hC4_pos _, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hr : (gowersU2Pow4K K h n) ^ (1 / 4 : ℝ) ≤
      (C4 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (gowersU2Pow4K_nonneg h n) (hC4 n hn) (by norm_num)
  refine hr.trans_eq ?_
  rw [show C4 * (Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4 = C4 * (Real.log (n : ℝ) / (n : ℝ)) ^ 4 by ring,
    Real.mul_rpow hC4_pos.le (by positivity), ← Real.rpow_natCast (Real.log (n : ℝ) / (n : ℝ)) 4,
    ← Real.rpow_mul (div_nonneg hlog_nn hn_pos.le),
    show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one, mul_div_assoc]

end GeneralChar2Field

/-! ## §8. Explicit `GaloisField 2 r` (`𝔽_{2^r}`, `r ≥ 1`) & `ZMod 2` (`𝔽₂`) Corollaries -/

section ConcreteFields

theorem cor_exp2_walsh_linfty_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ γ : (GaloisField 2 r)[X] →+ ZMod 2,
      |fullSpaceWalshCorrK (GaloisField 2 r) h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_walsh_linfty_Fq (K := GaloisField 2 r) hL h hh

theorem cor_exp2_walsh_linfty_ZMod2
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ γ : (ZMod 2)[X] →+ ZMod 2,
      |fullSpaceWalshCorrK (ZMod 2) h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_walsh_linfty_Fq (K := ZMod 2) hL h hh

theorem cor_exp2_gowers_u2_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (gowersU2Pow4K (GaloisField 2 r) h n) ^ (1 / 4 : ℝ) ≤ C * Real.log (n : ℝ) / (n : ℝ) := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_gowers_u2_Fq (K := GaloisField 2 r) hL h hh

theorem cor_exp2_gowers_u2_ZMod2
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (gowersU2Pow4K (ZMod 2) h n) ^ (1 / 4 : ℝ) ≤ C * Real.log (n : ℝ) / (n : ℝ) :=
  thm_exp2_gowers_u2_Fq (K := ZMod 2) hL h hh

theorem cor_exp2_quad_anf_sarnak_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ Φ : (GaloisField 2 r)[X] → ZMod 2, HasANFDegLeTwoK Φ →
      |fullSpacePhaseCorrK (GaloisField 2 r) h n Φ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_quad_anf_sarnak_Fq (K := GaloisField 2 r) hL h hh

theorem cor_exp2_quad_anf_sarnak_ZMod2
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ Φ : (ZMod 2)[X] → ZMod 2, HasANFDegLeTwoK Φ →
      |fullSpacePhaseCorrK (ZMod 2) h n Φ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_quad_anf_sarnak_Fq (K := ZMod 2) hL h hh

end ConcreteFields

end Char2Chowla.Part30a
