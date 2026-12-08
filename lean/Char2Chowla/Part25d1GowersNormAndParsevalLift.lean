/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24a1CubicAnnihilation
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25d1: Gowers `U^s` Norm, Inductive `U^2` Identity, Parseval Lift & Dependent-Tuple Density

Formalizes Crown Jewel D foundation polymorphically over finite additive abelian groups
(and finite `𝔽₂`-vector spaces):
1. `gowersNormPow` and `iterDelta`: exact `2^s`-th power of the Gowers `U^s` norm.
2. `gowers_inductive_u2_identity`: `‖f‖_{U^s}^{2^s} = 𝔼_{H' ∈ G^{s-2}} ‖Δ_{H'} f‖_{U^2}^4` (`s ≥ 2`).
3. Self-contained discrete Walsh–Fourier orthogonality, Parseval, and `u2_parseval_linfty_bound`:
   `‖g‖_{U^2}^4 ≤ ‖ĝ‖_{ℓ^∞}^2 · 𝔼[g^2]` on any finite elementary abelian `2`-group `G`.
4. `linearly_dependent_tuple_density_le`: `𝔽₂`-linearly dependent `r`-tuple density `≤ (2^r - 1)/|V|`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part25d1

open Finset
open scoped Classical

/-! ## §1. Gowers `U^s` Norm & Exact Inductive `U^2` Identity -/

/-- Iterated multiplicative finite difference `(Δ_{H'} f)(x) = ∏_{ω : Fin r → Bool} f(x + ∑ ω_i H'_i)`. -/
def iterDelta {G : Type*} [AddCommGroup G] {r : ℕ} (H' : Fin r → G) (f : G → ℝ) (x : G) : ℝ :=
  ∏ ω : Fin r → Bool, f (x + ∑ i : Fin r, if ω i then H' i else 0)

/-- Gowers `U^s` norm raised to the `2^s`-th power on a finite additive abelian group `G`. -/
noncomputable def gowersNormPow {G : Type*} [AddCommGroup G] [Fintype G]
    (s : ℕ) (f : G → ℝ) : ℝ :=
  (1 / (Fintype.card G : ℝ) ^ (s + 1)) *
    ∑ x : G, ∑ H : Fin s → G,
      ∏ ω : Fin s → Bool, f (x + ∑ i : Fin s, if ω i then H i else 0)

private def finSplitEquiv {s : ℕ} (hs : 2 ≤ s) : Fin s ≃ Fin (s - 2) ⊕ Fin 2 :=
  (finCongr (by omega : s = (s - 2) + 2)).trans finSumFinEquiv.symm

/-- **Exact inductive `U^2` identity**: `‖f‖_{U^s}^{2^s} = 𝔼_{H' ∈ G^{s-2}} ‖Δ_{H'} f‖_{U^2}^4` (`s ≥ 2`). -/
theorem gowers_inductive_u2_identity {G : Type*} [AddCommGroup G] [Fintype G]
    (s : ℕ) (hs : 2 ≤ s) (f : G → ℝ) :
    gowersNormPow s f =
      (1 / (Fintype.card G : ℝ) ^ (s - 2)) *
        ∑ H' : Fin (s - 2) → G, gowersNormPow 2 (iterDelta H' f) := by
  let e := finSplitEquiv hs
  let eH : (Fin s → G) ≃ (Fin (s - 2) → G) × (Fin 2 → G) :=
    (Equiv.arrowCongr e (Equiv.refl G)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  let eW : (Fin s → Bool) ≃ (Fin (s - 2) → Bool) × (Fin 2 → Bool) :=
    (Equiv.arrowCongr e (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  unfold gowersNormPow iterDelta
  have hpow : (1 / (Fintype.card G : ℝ) ^ (s + 1)) =
      (1 / (Fintype.card G : ℝ) ^ (s - 2)) * (1 / (Fintype.card G : ℝ) ^ (2 + 1)) := by
    rw [one_div_mul_one_div, ← pow_add, show s - 2 + (2 + 1) = s + 1 by omega]
  rw [hpow, mul_assoc]; congr 1
  rw [← Finset.mul_sum]; congr 1
  have hinner : ∀ x : G,
      (∑ H : Fin s → G, ∏ ω : Fin s → Bool, f (x + ∑ i : Fin s, if ω i then H i else 0)) =
      ∑ H' : Fin (s - 2) → G, ∑ H₂ : Fin 2 → G,
        ∏ ω₂ : Fin 2 → Bool, ∏ ω' : Fin (s - 2) → Bool,
          f (x + (∑ j : Fin 2, if ω₂ j then H₂ j else 0) + ∑ i : Fin (s - 2), if ω' i then H' i else 0) := fun x => by
    rw [← Equiv.sum_comp eH.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun H' _ => Finset.sum_congr rfl (fun H₂ _ => ?_))
    rw [← Equiv.prod_comp eW.symm, Fintype.prod_prod_type, Finset.prod_comm]
    refine Finset.prod_congr rfl (fun ω₂ _ => Finset.prod_congr rfl (fun ω' _ => ?_))
    congr 1
    have hsum : (∑ i : Fin s, if eW.symm (ω', ω₂) i then eH.symm (H', H₂) i else 0) =
        (∑ i : Fin (s - 2), if ω' i then H' i else 0) + ∑ j : Fin 2, if ω₂ j then H₂ j else 0 := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type]
      congr 1 <;> refine Finset.sum_congr rfl (fun _ _ => ?_) <;> simp [eW, eH]
    rw [hsum]; abel
  simp_rw [hinner]
  rw [Finset.sum_comm]

/-! ## §2. Self-Contained Discrete Walsh–Fourier Parseval on Elementary Abelian `2`-Groups -/

/-- Boolean sign character `(-1)^a ∈ {±1}` in `ℝ`. -/
def walshSign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem walshSign_zero : walshSign 0 = 1 := rfl

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

theorem walshSign_add (a b : ZMod 2) : walshSign (a + b) = walshSign a * walshSign b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [walshSign, zmod2_one_add_one]

theorem walshSign_sq (a : ZMod 2) : walshSign a ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp [walshSign]

/-- Canonical `ZMod 2`-module structure on an additive abelian group of exponent `2`. -/
@[instance_reducible] private def zmod2ModuleOfTwo {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) : Module (ZMod 2) G :=
  { smul := fun a x => if a = 0 then 0 else x,
    one_smul := fun x => show (if (1 : ZMod 2) = 0 then (0 : G) else x) = x by simp,
    mul_smul := fun a b x => show (if a * b = 0 then (0 : G) else x) =
      (if a = 0 then 0 else if b = 0 then 0 else x) by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp,
    smul_zero := fun a => show (if a = 0 then (0 : G) else 0) = 0 by simp,
    smul_add := fun a x y => show (if a = 0 then (0 : G) else x + y) =
      (if a = 0 then 0 else x) + (if a = 0 then 0 else y) by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp,
    add_smul := fun a b x => show (if a + b = 0 then (0 : G) else x) =
      (if a = 0 then 0 else x) + (if b = 0 then 0 else x) by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        simp [zmod2_one_add_one, h2 x],
    zero_smul := fun x => show (if (0 : ZMod 2) = 0 then (0 : G) else x) = 0 by simp }

/-- Every nonzero element of an exponent-`2` abelian group is separated from `0` by an `AddMonoidHom G (ZMod 2)`. -/
private theorem exists_char_ne_zero {G : Type*} [AddCommGroup G]
    (h2 : ∀ x : G, x + x = 0) {x : G} (hx : x ≠ 0) :
    ∃ γ : G →+ ZMod 2, γ x = 1 := by
  let _ : Module (ZMod 2) G := zmod2ModuleOfTwo h2
  let B := Module.Basis.ofVectorSpace (ZMod 2) G
  have hex : ∃ i, B.repr x i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hx; apply B.repr.injective; ext i; simpa using hall i
  obtain ⟨i, hi⟩ := hex
  refine ⟨(B.coord i).toAddMonoidHom, ?_⟩
  have hv : B.coord i x = B.repr x i := rfl
  change B.coord i x = 1
  rw [hv]; generalize h : B.repr x i = c at hi ⊢
  fin_cases c
  · exact absurd rfl hi
  · rfl

/-- `Fintype` instance on `G →+ ZMod 2` for finite `G`. -/
noncomputable instance instFintypeDualZMod2 {G : Type*} [AddCommGroup G] [Fintype G] :
    Fintype (G →+ ZMod 2) :=
  Fintype.ofInjective (fun γ : G →+ ZMod 2 => (γ : G → ZMod 2)) (fun _ _ h => DFunLike.coe_injective h)

/-- Character orthogonality over the dual group `G →+ ZMod 2`. -/
private theorem sum_dual_walshSign {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (x : G) :
    (∑ γ : G →+ ZMod 2, walshSign (γ x)) = if x = 0 then (Fintype.card (G →+ ZMod 2) : ℝ) else 0 := by
  by_cases hx : x = 0
  · subst hx; simp [walshSign_zero]
  · rw [ite_eq_right hx]
    obtain ⟨γ₀, hγ₀⟩ := exists_char_ne_zero h2 hx
    have hshift : (∑ γ : G →+ ZMod 2, walshSign (γ x)) =
        ∑ γ : G →+ ZMod 2, walshSign ((γ + γ₀) x) :=
      (Equiv.sum_comp (Equiv.addRight γ₀) (fun γ : G →+ ZMod 2 => walshSign (γ x))).symm
    have hneg : (∑ γ : G →+ ZMod 2, walshSign ((γ + γ₀) x)) =
        -(∑ γ : G →+ ZMod 2, walshSign (γ x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      simp only [AddMonoidHom.add_apply, walshSign_add, hγ₀]
      have h1 : walshSign (1 : ZMod 2) = -1 := by simp [walshSign]
      rw [h1]; ring
    linarith

/-- Character orthogonality over the primal group `G`. -/
theorem sum_primal_walshSign {G : Type*} [AddCommGroup G] [Fintype G] (γ : G →+ ZMod 2) :
    (∑ x : G, walshSign (γ x)) = if γ = 0 then (Fintype.card G : ℝ) else 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [walshSign_zero]
  · rw [ite_eq_right hγ]
    have hex : ∃ x₀ : G, γ x₀ = 1 := by
      by_contra hall; push Not at hall
      apply hγ; ext x
      have hx := hall x; generalize h : γ x = c at hx ⊢
      fin_cases c
      · rfl
      · exact absurd rfl hx
    obtain ⟨x₀, hx₀⟩ := hex
    have hshift : (∑ x : G, walshSign (γ x)) = ∑ x : G, walshSign (γ (x + x₀)) :=
      (Equiv.sum_comp (Equiv.addRight x₀) (fun x : G => walshSign (γ x))).symm
    have hneg : (∑ x : G, walshSign (γ (x + x₀))) = -(∑ x : G, walshSign (γ x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [map_add, walshSign_add, hx₀]
      have h1 : walshSign (1 : ZMod 2) = -1 := by simp [walshSign]
      rw [h1]; ring
    linarith

/-- Exact Pontryagin duality cardinality `|G →+ ZMod 2| = |G|`. -/
theorem card_dual_eq_card {G : Type*} [AddCommGroup G] [Fintype G] (h2 : ∀ x : G, x + x = 0) :
    (Fintype.card (G →+ ZMod 2) : ℝ) = (Fintype.card G : ℝ) := by
  have h1 : (∑ x : G, ∑ γ : G →+ ZMod 2, walshSign (γ x)) = (Fintype.card (G →+ ZMod 2) : ℝ) := by
    simp_rw [sum_dual_walshSign h2]; simp
  have h2' : (∑ γ : G →+ ZMod 2, ∑ x : G, walshSign (γ x)) = (Fintype.card G : ℝ) := by
    simp_rw [sum_primal_walshSign]; simp
  rw [← h1, Finset.sum_comm, h2']

/-- Normalized Walsh–Fourier coefficient `ĝ(γ) = 𝔼_{x ∈ G} (-1)^{γ(x)} g(x)`. -/
noncomputable def walshHat {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G → ℝ) (γ : G →+ ZMod 2) : ℝ :=
  (1 / (Fintype.card G : ℝ)) * ∑ x : G, walshSign (γ x) * g x

/-- Maximum Walsh–Fourier coefficient `‖ĝ‖_{ℓ^∞} = max_{γ : G →+ ZMod 2} |ĝ(γ)|`. -/
noncomputable def walshLinfty {G : Type*} [AddCommGroup G] [Fintype G] (g : G → ℝ) : ℝ :=
  (Finset.univ : Finset (G →+ ZMod 2)).sup' ⟨0, Finset.mem_univ 0⟩ (fun γ => |walshHat g γ|)

theorem abs_walshHat_le_walshLinfty {G : Type*} [AddCommGroup G] [Fintype G]
    (g : G → ℝ) (γ : G →+ ZMod 2) : |walshHat g γ| ≤ walshLinfty g :=
  Finset.le_sup' (fun γ => |walshHat g γ|) (Finset.mem_univ γ)

theorem walshLinfty_nonneg {G : Type*} [AddCommGroup G] [Fintype G] (g : G → ℝ) :
    0 ≤ walshLinfty g :=
  le_trans (abs_nonneg _) (abs_walshHat_le_walshLinfty g 0)

/-- Exact discrete `L²`-Parseval identity `∑_γ ĝ(γ)² = 𝔼_x g(x)²`. -/
theorem parseval_l2 {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (g : G → ℝ) :
    (∑ γ : G →+ ZMod 2, walshHat g γ ^ 2) = (1 / (Fintype.card G : ℝ)) * ∑ x : G, g x ^ 2 := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hexp : ∀ γ : G →+ ZMod 2, walshHat g γ ^ 2 =
      (1 / (Fintype.card G : ℝ) ^ 2) * ∑ x : G, ∑ y : G, walshSign (γ (x + y)) * (g x * g y) := fun γ => by
    unfold walshHat; rw [mul_pow, _root_.one_div_pow]; congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_); rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_); rw [map_add, walshSign_add]; ring
  simp_rw [hexp]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : (∑ x : G, ∑ γ : G →+ ZMod 2, ∑ y : G, walshSign (γ (x + y)) * (g x * g y)) =
      ∑ x : G, ∑ y : G, (g x * g y) * ∑ γ : G →+ ZMod 2, walshSign (γ (x + y)) :=
    Finset.sum_congr rfl (fun x _ => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hswap]
  have hdiag : ∀ x : G, (∑ y : G, (g x * g y) * ∑ γ : G →+ ZMod 2, walshSign (γ (x + y))) =
      (Fintype.card G : ℝ) * g x ^ 2 := fun x => by
    simp_rw [sum_dual_walshSign h2, card_dual_eq_card h2]
    rw [Finset.sum_eq_single x]
    · rw [h2 x, ite_eq_left rfl]; ring
    · intro y _ hyx
      have hne : x + y ≠ 0 := fun h0 => hyx (by
        calc y = (x + x) + y := by rw [h2 x, zero_add]
          _ = x + (x + y) := by abel
          _ = x := by rw [h0, add_zero])
      rw [ite_eq_right hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ x) hnot
  simp_rw [hdiag, ← Finset.mul_sum]; field_simp [hGpos.ne']

/-- Exact `U²`-Parseval identity `‖g‖_{U²}^4 = ∑_γ ĝ(γ)^4`. -/
theorem gowers_u2_eq_sum_walshHat_pow_four {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (g : G → ℝ) :
    gowersNormPow 2 g = ∑ γ : G →+ ZMod 2, walshHat g γ ^ 4 := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have h4 : ∀ γ : G →+ ZMod 2, walshHat g γ ^ 4 =
      (1 / (Fintype.card G : ℝ) ^ 4) *
        ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, ∑ x₄ : G,
          walshSign (γ (x₁ + x₂ + x₃ + x₄)) * (g x₁ * g x₂ * g x₃ * g x₄) := fun γ => by
    unfold walshHat; rw [mul_pow, _root_.one_div_pow]; congr 1
    set a : G → ℝ := fun x => walshSign (γ x) * g x
    have hpow4 : (∑ x : G, a x) ^ 4 =
        ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, ∑ x₄ : G, a x₁ * a x₂ * a x₃ * a x₄ := by
      have hmul : ∀ u v : G → ℝ, (∑ x : G, u x) * (∑ y : G, v y) = ∑ x : G, ∑ y : G, u x * v y :=
        fun u v => by rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => Finset.mul_sum _ _ _)
      rw [show (∑ x : G, a x) ^ 4 = ((∑ x : G, a x) * (∑ x : G, a x)) * ((∑ x : G, a x) * (∑ x : G, a x)) by ring]
      rw [hmul a a, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x₁ _ => ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x₂ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x₃ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x₄ _ => by ring)
    rw [hpow4]
    refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ =>
      Finset.sum_congr rfl (fun x₃ _ => Finset.sum_congr rfl (fun x₄ _ => ?_))))
    dsimp only [a]; simp only [map_add, walshSign_add]; ring
  simp_rw [h4]; rw [← Finset.mul_sum]
  have hcomm : (∑ γ : G →+ ZMod 2, ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, ∑ x₄ : G,
      walshSign (γ (x₁ + x₂ + x₃ + x₄)) * (g x₁ * g x₂ * g x₃ * g x₄)) =
      ∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, ∑ x₄ : G,
        (g x₁ * g x₂ * g x₃ * g x₄) * ∑ γ : G →+ ZMod 2, walshSign (γ (x₁ + x₂ + x₃ + x₄)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₃ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun x₄ _ => ?_)
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hcomm]
  have hcol : ∀ x₁ x₂ x₃ : G,
      (∑ x₄ : G, (g x₁ * g x₂ * g x₃ * g x₄) * ∑ γ : G →+ ZMod 2, walshSign (γ (x₁ + x₂ + x₃ + x₄))) =
      (Fintype.card G : ℝ) * (g x₁ * g x₂ * g x₃ * g (x₁ + x₂ + x₃)) := fun x₁ x₂ x₃ => by
    simp_rw [sum_dual_walshSign h2, card_dual_eq_card h2]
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
  have hreidx : (∑ x₁ : G, ∑ x₂ : G, ∑ x₃ : G, g x₁ * g x₂ * g x₃ * g (x₁ + x₂ + x₃)) =
      ∑ x : G, ∑ H : Fin 2 → G, ∏ ω : Fin 2 → Bool, g (x + ∑ i : Fin 2, if ω i then H i else 0) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    let e2 : (G × G) ≃ (Fin 2 → G) :=
      { toFun := fun p i => if i = 0 then x + p.1 else x + p.2,
        invFun := fun H => (x + H 0, x + H 1),
        left_inv := fun ⟨a, b⟩ => Prod.ext (by simp [← add_assoc, h2 x]) (by simp [← add_assoc, h2 x]),
        right_inv := fun H => by funext i; fin_cases i <;> simp [← add_assoc, h2 x] }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e2]
    refine Finset.sum_congr rfl (fun ⟨x₂, x₃⟩ _ => ?_)
    let eW2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun ω => (ω 0, ω 1), invFun := fun p i => if i = 0 then p.1 else p.2,
        left_inv := fun ω => by funext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.prod_comp eW2.symm, Fintype.prod_prod_type]
    simp only [eW2, e2, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fintype.prod_bool, Fin.sum_univ_two,
      ↓reduceIte, Bool.false_eq_true, Fin.isValue, one_ne_zero, add_zero, zero_add]
    have h1 : x + (x + x₂) = x₂ := by rw [← add_assoc, h2 x, zero_add]
    have h2' : x + (x + x₃) = x₃ := by rw [← add_assoc, h2 x, zero_add]
    have h3 : x + ((x + x₂) + (x + x₃)) = x + x₂ + x₃ := by
      calc x + ((x + x₂) + (x + x₃)) = (x + x) + x + x₂ + x₃ := by abel
        _ = x + x₂ + x₃ := by rw [h2 x, zero_add]
    rw [h1, h2', h3]; ring
  rw [hreidx]; unfold gowersNormPow; field_simp [hGpos.ne']; ring

/-- **Parseval `U²`-`L^∞` bound**: `‖g‖_{U²}^4 ≤ ‖ĝ‖_{ℓ^∞}^2 · 𝔼[g^2]` on any exponent-`2` finite abelian group. -/
theorem u2_parseval_linfty_bound {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (g : G → ℝ) :
    gowersNormPow 2 g ≤ (walshLinfty g) ^ 2 * ((1 / (Fintype.card G : ℝ)) * ∑ x : G, g x ^ 2) := by
  rw [gowers_u2_eq_sum_walshHat_pow_four h2, ← parseval_l2 h2, Finset.mul_sum]
  refine Finset.sum_le_sum (fun γ _ => ?_)
  have hle : walshHat g γ ^ 2 ≤ (walshLinfty g) ^ 2 := by
    rw [← sq_abs (walshHat g γ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_walshHat_le_walshLinfty g γ) 2
  calc walshHat g γ ^ 4 = walshHat g γ ^ 2 * walshHat g γ ^ 2 := by ring
    _ ≤ (walshLinfty g) ^ 2 * walshHat g γ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-! ## §3. Density of `𝔽₂`-Linearly Dependent `r`-Tuples -/

/-- The span of `r` vectors in a `ZMod 2`-vector space has at most `2^r` elements. -/
private theorem card_span_range_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    {r : ℕ} (H : Fin r → V) :
    (Finset.univ.filter (fun v : V => v ∈ Submodule.span (ZMod 2) (Set.range H))).card ≤ 2 ^ r := by
  let lin : (Fin r → ZMod 2) → V := fun c => ∑ i : Fin r, c i • H i
  have hsub : Finset.univ.filter (fun v : V => v ∈ Submodule.span (ZMod 2) (Set.range H)) ⊆
      Finset.univ.image lin := by
    intro v hv
    have hm := (Finset.mem_filter.mp hv).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, rfl⟩ := hm
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
  calc _ ≤ (Finset.univ.image lin).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r → ZMod 2)).card := Finset.card_image_le
    _ = 2 ^ r := by simp [ZMod.card]

/-- **Linearly dependent tuple density bound**: in any finite `𝔽₂`-vector space `V`,
the fraction of `r`-tuples `H : Fin r → V` that are `𝔽₂`-linearly dependent is `≤ (2^r - 1) / |V|`. -/
theorem linearly_dependent_tuple_density_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] (r : ℕ) :
    ((Finset.univ.filter (fun H : Fin r → V => ¬ LinearIndependent (ZMod 2) H)).card : ℝ) /
      (Fintype.card V : ℝ) ^ r ≤ ((2 ^ r - 1 : ℕ) : ℝ) / (Fintype.card V : ℝ) := by
  have hVpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨0⟩
  have hnat : ∀ m : ℕ,
      (Finset.univ.filter (fun H : Fin m → V => ¬ LinearIndependent (ZMod 2) H)).card * Fintype.card V ≤
        (2 ^ m - 1) * Fintype.card V ^ m := by
    intro m
    induction m with
    | zero =>
      simp
    | succ k ih =>
      let e : (Fin (k + 1) → V) ≃ (Fin k → V) × V :=
        { toFun := fun H => (fun i => H i.castSucc, H (Fin.last k)),
          invFun := fun p => Fin.snoc p.1 p.2,
          left_inv := fun H => by funext i; refine Fin.lastCases (by simp) (fun j => by simp) i,
          right_inv := fun ⟨H', v⟩ => by ext i <;> simp }
      set Dep := Finset.univ.filter (fun H : Fin (k + 1) → V => ¬ LinearIndependent (ZMod 2) H)
      set Dep1 := (Finset.univ : Finset ((Fin k → V) × V)).filter
        (fun p => ¬ LinearIndependent (ZMod 2) p.1)
      set Dep2 := (Finset.univ : Finset ((Fin k → V) × V)).filter
        (fun p => p.2 ∈ Submodule.span (ZMod 2) (Set.range p.1))
      have hcard_le : Dep.card ≤ Dep1.card + Dep2.card := by
        have hsub : Dep.image e ⊆ Dep1 ∪ Dep2 := by
          intro p hp
          obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hp
          have hnot := (Finset.mem_filter.mp hH).2
          by_cases hli : LinearIndependent (ZMod 2) (e H).1
          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
            by_contra hnotmem
            apply hnot
            rw [← e.symm_apply_apply H]
            refine Fintype.linearIndependent_iff.mpr (fun c hc => ?_)
            have hsum : (∑ j : Fin k, c j.castSucc • (e H).1 j) + c (Fin.last k) • (e H).2 = 0 := by
              simpa [e, Fin.sum_univ_castSucc] using hc
            have hlast : c (Fin.last k) = 0 := by
              by_contra hne
              have h1 : c (Fin.last k) = 1 := by
                generalize hcv : c (Fin.last k) = cv at hne ⊢
                fin_cases cv
                · exact absurd rfl hne
                · rfl
              rw [h1, one_smul] at hsum
              have hv_eq : (e H).2 = ∑ j : Fin k, c j.castSucc • (e H).1 j := by
                have h2v : ∀ w : V, w + w = 0 := fun w => by
                  calc w + w = (1 : ZMod 2) • w + (1 : ZMod 2) • w := by simp
                    _ = ((1 : ZMod 2) + 1) • w := (add_smul _ _ _).symm
                    _ = 0 := by rw [zmod2_one_add_one, zero_smul]
                calc (e H).2 = (∑ j : Fin k, c j.castSucc • (e H).1 j) +
                      ((∑ j : Fin k, c j.castSucc • (e H).1 j) + (e H).2) := by
                        rw [← add_assoc, h2v, zero_add]
                  _ = ∑ j : Fin k, c j.castSucc • (e H).1 j := by rw [hsum, add_zero]
              apply hnotmem; rw [hv_eq]
              exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
                (Submodule.subset_span (Set.mem_range_self j)))
            rw [hlast, zero_smul, add_zero] at hsum
            have hrest := Fintype.linearIndependent_iff.mp hli (fun j => c j.castSucc) hsum
            intro i; refine Fin.lastCases hlast hrest i
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩)
        rw [← Finset.card_image_of_injective Dep e.injective]
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hDep1 : Dep1.card =
          (Finset.univ.filter (fun H : Fin k → V => ¬ LinearIndependent (ZMod 2) H)).card * Fintype.card V := by
        have hprod : Dep1 = (Finset.univ.filter (fun H : Fin k → V => ¬ LinearIndependent (ZMod 2) H)) ×ˢ
            (Finset.univ : Finset V) := by ext ⟨H', v⟩; simp [Dep1]
        rw [hprod, Finset.card_product, Finset.card_univ]
      have hDep2 : Dep2.card ≤ Fintype.card V ^ k * 2 ^ k := by
        have hfib : Dep2.card = ∑ H' : Fin k → V,
            (Finset.univ.filter (fun v : V => v ∈ Submodule.span (ZMod 2) (Set.range H'))).card := by
          have heq : Dep2 = (Finset.univ.sigma (fun H' : Fin k → V =>
              Finset.univ.filter (fun v : V => v ∈ Submodule.span (ZMod 2) (Set.range H')))).map
              ⟨fun s => (s.1, s.2), fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩ := by
            ext ⟨H', v⟩; simp only [Dep2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Finset.mem_sigma]
            exact ⟨fun h => ⟨⟨H', v⟩, h, rfl⟩, fun ⟨⟨_, _⟩, h, he⟩ => by cases he; exact h⟩
          rw [heq, Finset.card_map, Finset.card_sigma]
        rw [hfib]
        calc _ ≤ ∑ _H' : Fin k → V, 2 ^ k := Finset.sum_le_sum (fun H' _ => card_span_range_le H')
          _ = Fintype.card V ^ k * 2 ^ k := by simp
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hmul : Dep.card * Fintype.card V ≤
          (Dep1.card + Dep2.card) * Fintype.card V := Nat.mul_le_mul_right _ hcard_le
      calc Dep.card * Fintype.card V
          ≤ Dep1.card * Fintype.card V + Dep2.card * Fintype.card V := by linarith
        _ ≤ ((2 ^ k - 1) * Fintype.card V ^ k) * Fintype.card V + (Fintype.card V ^ k * 2 ^ k) * Fintype.card V := by
            rw [hDep1]; exact add_le_add (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_right _ hDep2)
        _ = (2 ^ (k + 1) - 1) * Fintype.card V ^ (k + 1) := by
            rw [pow_succ, pow_succ]
            have h2k : (2 ^ k - 1) + 2 ^ k = 2 ^ k * 2 - 1 := by omega
            calc (2 ^ k - 1) * Fintype.card V ^ k * Fintype.card V + Fintype.card V ^ k * 2 ^ k * Fintype.card V
                = ((2 ^ k - 1) + 2 ^ k) * (Fintype.card V ^ k * Fintype.card V) := by ring
              _ = (2 ^ k * 2 - 1) * (Fintype.card V ^ k * Fintype.card V) := by rw [h2k]
  have hVR : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hVpos
  rw [div_le_div_iff₀ (pow_pos hVR r) hVR]
  exact_mod_cast hnat r

end Char2Chowla.Part25d1
