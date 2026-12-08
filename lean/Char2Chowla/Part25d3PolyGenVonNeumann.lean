/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25d2UniformGowersUs
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25d3: Polynomial-Coefficient Generalized von Neumann & Finite-Complexity `μ` Configs

Formalizes Crown Jewel D completion over `(ZMod 2)[X]`:
1. `PolyAffineSystem` and explicit Cauchy–Schwarz complexity `HasCSComplexityLe Ψ s`.
2. `gowers_char_invariant`: linear-phase invariance `‖(-1)^ξ · f‖_{U^{s+1}} = ‖f‖_{U^{s+1}}` (`s ≥ 1`).
3. `gowers_cauchy_schwarz`: abstract Gowers–Cauchy–Schwarz inequality for `2^k`-tuple inner products.
4. `thm_poly_generalized_von_neumann`: polynomial-coefficient Generalized von Neumann controlled by
   `‖f_0‖_{U^{s+1}}` (with zero boundary error via exact subgroup Fourier expansion).
5. `cor_mu_finite_complexity_configs`: unconditional `O_Ψ(n^{-2^{-s}})` cancellation for ALL
   finite-complexity polynomial-coefficient linear configurations of `μ` over `(ZMod 2)[X]`.

Every declaration is `≤ 135` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25d3

open Polynomial Finset
open Char2Chowla.Part25b2
open Char2Chowla.Part25d1
open Char2Chowla.Part25d2
open scoped Classical

/-! ## §1. Linear-Phase Invariance & Abstract Gowers–Cauchy–Schwarz -/

private theorem abs_finset_prod_le_one_r {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- **Linear-phase invariance of `U^{s+1}`** (`s ≥ 1`): multiplying by any linear character `(-1)^{ξ(x)}`
preserves `gowersNormPow (s + 1)` identically on any finite additive abelian group `G`. -/
theorem gowers_char_invariant {G : Type*} [AddCommGroup G] [Fintype G]
    (s : ℕ) (hs : 1 ≤ s) (f : G → ℝ) (ξ : G →+ ZMod 2) :
    gowersNormPow (s + 1) (fun x => boolPhase ξ x * f x) = gowersNormPow (s + 1) f := by
  unfold gowersNormPow
  congr 1; refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun H _ => ?_))
  rw [Finset.prod_mul_distrib]
  have hchar_one : (∏ ω : Fin (s + 1) → Bool, boolPhase ξ (x + ∑ i : Fin (s + 1), if ω i then H i else 0)) = 1 := by
    have hsum_zero : (∑ ω : Fin (s + 1) → Bool, ξ (x + ∑ i : Fin (s + 1), if ω i then H i else 0)) = 0 := by
      have h1 : ∀ ω : Fin (s + 1) → Bool,
          ξ (x + ∑ i : Fin (s + 1), if ω i then H i else 0) =
            ξ x + ∑ i : Fin (s + 1), if ω i then ξ (H i) else 0 := fun ω => by
        rw [map_add, map_sum]; congr 1
        refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> simp)
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
      have h2s : (2 ^ (s + 1) : ℕ) • ξ x = 0 := by
        rw [show 2 ^ (s + 1) = 2 * 2 ^ s by rw [pow_succ, mul_comm], mul_nsmul, two_nsmul]
        have hz : ∀ a : ZMod 2, a + a = 0 := by decide
        rw [hz, smul_zero]
      rw [h2s, zero_add, Finset.sum_comm]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hcard_true : ((Finset.univ : Finset (Fin (s + 1) → Bool)).filter (fun ω => ω i = true)).card = 2 ^ s := by
        have htot : ((Finset.univ : Finset (Fin (s + 1) → Bool)).filter (fun ω => ω i = true)).card +
            ((Finset.univ : Finset (Fin (s + 1) → Bool)).filter (fun ω => ω i = false)).card = 2 ^ (s + 1) := by
          have hdisj : Disjoint (Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω i = true))
              (Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω i = false)) :=
            Finset.disjoint_left.mpr (fun ω h1 h2 => by
              have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; rw [a] at b; cases b)
          have hun : Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω i = true) ∪
              Finset.univ.filter (fun ω : Fin (s + 1) → Bool => ω i = false) = Finset.univ := by
            ext ω; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            cases ω i <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        have heq_tf : ((Finset.univ : Finset (Fin (s + 1) → Bool)).filter (fun ω => ω i = true)).card =
            ((Finset.univ : Finset (Fin (s + 1) → Bool)).filter (fun ω => ω i = false)).card :=
          Finset.card_bij (fun ω _ => Function.update ω i false)
            (fun ω _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
            (fun ω₁ h1 ω₂ h2 heq => by
              funext j; by_cases hj : j = i
              · subst hj; rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
              · have := congrFun heq j; simpa [Function.update, hj] using this)
            (fun ω h0 => ⟨Function.update ω i true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by
              funext j; by_cases hj : j = i
              · subst hj; simp [(Finset.mem_filter.mp h0).2]
              · simp [Function.update, hj]⟩)
        rw [← heq_tf, pow_succ] at htot; omega
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard_true]
      rw [show 2 ^ s = 2 * 2 ^ (s - 1) by conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm],
        mul_nsmul, two_nsmul]
      have hz : ∀ a : ZMod 2, a + a = 0 := by decide
      rw [hz, smul_zero]
    have hprod_eq : ∀ (S : Finset (Fin (s + 1) → Bool)) (g : (Fin (s + 1) → Bool) → ZMod 2),
        (∏ ω ∈ S, boolPhase g ω) = walshSign (∑ ω ∈ S, g ω) := fun S g => by
      induction S using Finset.induction_on with
      | empty => simp [walshSign_zero]
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, walshSign_add, ih]; rfl
    rw [show (∏ ω : Fin (s + 1) → Bool, boolPhase ξ (x + ∑ i : Fin (s + 1), if ω i then H i else 0)) =
        ∏ ω : Fin (s + 1) → Bool, boolPhase (fun ω => ξ (x + ∑ i : Fin (s + 1), if ω i then H i else 0)) ω from rfl]
    rw [hprod_eq Finset.univ (fun ω => ξ (x + ∑ i : Fin (s + 1), if ω i then H i else 0)), hsum_zero, walshSign_zero]
  rw [hchar_one, one_mul]

/-- Gowers `2^k`-tuple inner product `⟨(f_ω)_{ω}⟩_{U^k}` on a finite additive abelian group `G`. -/
noncomputable def gowersInner {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (fs : (Fin k → Bool) → G → ℝ) : ℝ :=
  (1 / (Fintype.card G : ℝ) ^ (k + 1)) *
    ∑ x : G, ∑ H : Fin k → G,
      ∏ ω : Fin k → Bool, fs ω (x + ∑ i : Fin k, if ω i then H i else 0)

theorem gowersInner_const {G : Type*} [AddCommGroup G] [Fintype G] (k : ℕ) (f : G → ℝ) :
    gowersInner k (fun _ => f) = gowersNormPow k f := rfl

private def finSnocBoolEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool where
  toFun ω := (fun i => ω i.castSucc, ω (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv ω := by funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
  right_inv p := by ext i <;> simp

private def finSnocGEquiv {G : Type*} (k : ℕ) : (Fin (k + 1) → G) ≃ (Fin k → G) × G where
  toFun H := (fun i => H i.castSucc, H (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv H := by funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
  right_inv p := by ext i <;> simp

/-- Factor `gowersInner (k + 1)` across the last coordinate `b ∈ Bool`. -/
private theorem gowersInner_split_last {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (gs : (Fin (k + 1) → Bool) → G → ℝ) :
    gowersInner (k + 1) gs = (1 / (Fintype.card G : ℝ) ^ (k + 2)) *
      ∑ H' : Fin k → G,
        (∑ x : G, ∏ ω' : Fin k → Bool, gs (Fin.snoc ω' false) (x + ∑ i : Fin k, if ω' i then H' i else 0)) *
        (∑ y : G, ∏ ω' : Fin k → Bool, gs (Fin.snoc ω' true) (y + ∑ i : Fin k, if ω' i then H' i else 0)) := by
  unfold gowersInner; congr 1
  have h1 : (∑ x : G, ∑ H : Fin (k + 1) → G,
        ∏ ω : Fin (k + 1) → Bool, gs ω (x + ∑ i : Fin (k + 1), if ω i then H i else 0)) =
      ∑ H' : Fin k → G, ∑ x : G, ∑ h : G,
        (∏ ω' : Fin k → Bool, gs (Fin.snoc ω' false) (x + ∑ i : Fin k, if ω' i then H' i else 0)) *
        (∏ ω' : Fin k → Bool, gs (Fin.snoc ω' true) ((x + h) + ∑ i : Fin k, if ω' i then H' i else 0)) := by
    have hsplit : ∀ x : G, (∑ H : Fin (k + 1) → G,
          ∏ ω : Fin (k + 1) → Bool, gs ω (x + ∑ i : Fin (k + 1), if ω i then H i else 0)) =
        ∑ H' : Fin k → G, ∑ h : G,
          (∏ ω' : Fin k → Bool, gs (Fin.snoc ω' false) (x + ∑ i : Fin k, if ω' i then H' i else 0)) *
          (∏ ω' : Fin k → Bool, gs (Fin.snoc ω' true) ((x + h) + ∑ i : Fin k, if ω' i then H' i else 0)) := fun x => by
      rw [← Equiv.sum_comp (finSnocGEquiv k).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun H' _ => Finset.sum_congr rfl (fun h _ => ?_))
      rw [← Equiv.prod_comp (finSnocBoolEquiv k).symm, Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool]
      rw [mul_comm]; congr 1
      · refine Finset.prod_congr rfl (fun ω' _ => ?_)
        congr 1; simp only [finSnocBoolEquiv, finSnocGEquiv, Equiv.coe_fn_symm_mk]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte, add_zero]
      · refine Finset.prod_congr rfl (fun ω' _ => ?_)
        congr 1; simp only [finSnocBoolEquiv, finSnocGEquiv, Equiv.coe_fn_symm_mk]
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte]; abel
    simp_rw [hsplit]; rw [Finset.sum_comm]
  rw [h1]
  refine Finset.sum_congr rfl (fun H' _ => ?_)
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  exact Equiv.sum_comp (Equiv.addLeft x) (fun y =>
    (∏ ω' : Fin k → Bool, gs (Fin.snoc ω' false) (x + ∑ i : Fin k, if ω' i then H' i else 0)) *
    (∏ ω' : Fin k → Bool, gs (Fin.snoc ω' true) (y + ∑ i : Fin k, if ω' i then H' i else 0)))

/-- For every `k ≥ 1`, `gowersNormPow k f ≥ 0`. -/
theorem gowersNormPow_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (hk : 1 ≤ k) (f : G → ℝ) : 0 ≤ gowersNormPow k f := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [← gowersInner_const, gowersInner_split_last]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by rw [← sq]; exact sq_nonneg _))

/-- One-step doubling Cauchy–Schwarz for `gowersInner`. -/
private theorem gowersInner_step_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (fs : (Fin (k + 1) → Bool) → G → ℝ) :
    (gowersInner (k + 1) fs) ^ 2 ≤
      gowersInner (k + 1) (fun ω => fs (Fin.snoc (fun i => ω i.castSucc) false)) *
      gowersInner (k + 1) (fun ω => fs (Fin.snoc (fun i => ω i.castSucc) true)) := by
  let A : (Fin k → G) → ℝ := fun H' =>
    ∑ x : G, ∏ ω' : Fin k → Bool, fs (Fin.snoc ω' false) (x + ∑ i : Fin k, if ω' i then H' i else 0)
  let B : (Fin k → G) → ℝ := fun H' =>
    ∑ y : G, ∏ ω' : Fin k → Bool, fs (Fin.snoc ω' true) (y + ∑ i : Fin k, if ω' i then H' i else 0)
  rw [gowersInner_split_last k fs,
    gowersInner_split_last k (fun ω => fs (Fin.snoc (fun i => ω i.castSucc) false)),
    gowersInner_split_last k (fun ω => fs (Fin.snoc (fun i => ω i.castSucc) true))]
  have hSnoc : ∀ (b c : Bool) (ω' : Fin k → Bool),
      (Fin.snoc (fun i : Fin k => (Fin.snoc ω' b : Fin (k + 1) → Bool) i.castSucc) c : Fin (k + 1) → Bool) =
        Fin.snoc ω' c := fun _ _ _ => by
    funext i; refine Fin.lastCases (by simp) (fun j => by simp) i
  simp_rw [hSnoc]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → G)) A B
  simp only [sq] at hcs ⊢
  have hnn : 0 ≤ (1 / (Fintype.card G : ℝ) ^ (k + 2)) * (1 / (Fintype.card G : ℝ) ^ (k + 2)) := by positivity
  calc ((1 / (Fintype.card G : ℝ) ^ (k + 2)) * ∑ H', A H' * B H') *
        ((1 / (Fintype.card G : ℝ) ^ (k + 2)) * ∑ H', A H' * B H')
      = ((1 / (Fintype.card G : ℝ) ^ (k + 2)) * (1 / (Fintype.card G : ℝ) ^ (k + 2))) *
        ((∑ H', A H' * B H') * (∑ H', A H' * B H')) := by ring
    _ ≤ ((1 / (Fintype.card G : ℝ) ^ (k + 2)) * (1 / (Fintype.card G : ℝ) ^ (k + 2))) *
        ((∑ H', A H' * A H') * (∑ H', B H' * B H')) := mul_le_mul_of_nonneg_left hcs hnn
    _ = _ := by ring

private theorem gowersInner_perm {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (e : Fin k ≃ Fin k) (gs : (Fin k → Bool) → G → ℝ) :
    gowersInner k gs = gowersInner k (fun ω => gs (ω ∘ e)) := by
  unfold gowersInner; congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  let eH : (Fin k → G) ≃ (Fin k → G) := Equiv.arrowCongr e (Equiv.refl G)
  let eW : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.arrowCongr e (Equiv.refl Bool)
  rw [← Equiv.sum_comp eH.symm]
  refine Finset.sum_congr rfl (fun H _ => ?_)
  rw [← Equiv.prod_comp eW.symm]
  refine Finset.prod_congr rfl (fun ω _ => ?_)
  congr 1; congr 1
  refine (Equiv.sum_comp e.symm (fun i => if eW.symm ω i then eH.symm H i else 0)).symm.trans ?_
  exact Finset.sum_congr rfl (fun i _ => by simp [eW, eH])

/-- **Abstract Gowers–Cauchy–Schwarz inequality** (`k ≥ 1`):
`|⟨(f_ω)_ω⟩_{U^k}|^{2^k} ≤ ∏_{ω : Fin k → Bool} ‖f_ω‖_{U^k}^{2^k}`. -/
theorem gowers_cauchy_schwarz {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (hk : 1 ≤ k) (fs : (Fin k → Bool) → G → ℝ) :
    |gowersInner k fs| ^ (2 ^ k) ≤ ∏ ω : Fin k → Bool, gowersNormPow k (fs ω) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hgen : ∀ m : ℕ, m ≤ k' + 1 → ∀ gs : (Fin (k' + 1) → Bool) → G → ℝ,
      (∀ ω₁ ω₂, (∀ i : Fin (k' + 1), i.1 < m → ω₁ i = ω₂ i) → gs ω₁ = gs ω₂) →
      |gowersInner (k' + 1) gs| ^ (2 ^ m) ≤
        ∏ α : Fin m → Bool, gowersNormPow (k' + 1)
          (gs (fun i => if h : i.1 < m then α ⟨i.1, h⟩ else false)) := by
    intro m
    induction m with
    | zero =>
      intro _ gs hdep
      have hconst : gs = fun _ => gs (fun _ => false) := by
        funext ω; exact hdep ω _ (fun _ h => by omega)
      rw [hconst, pow_zero, pow_one, gowersInner_const,
        abs_of_nonneg (gowersNormPow_nonneg (k' + 1) (by omega) _)]
      simp
    | succ m' ih =>
      intro hle gs hdep
      let idx : Fin (k' + 1) := ⟨m', by omega⟩
      let sw : Fin (k' + 1) ≃ Fin (k' + 1) := Equiv.swap idx (Fin.last k')
      have hsw_sq : gowersInner (k' + 1) gs ^ 2 ≤
          gowersInner (k' + 1) (fun ω => gs (Function.update ω idx false)) *
          gowersInner (k' + 1) (fun ω => gs (Function.update ω idx true)) := by
        have hstep := gowersInner_step_sq k' (fun ω => gs (ω ∘ sw))
        rw [← gowersInner_perm sw gs] at hstep
        have hrew : ∀ b : Bool, gowersInner (k' + 1) (fun ω => gs ((Fin.snoc (fun i => ω i.castSucc) b) ∘ sw)) =
            gowersInner (k' + 1) (fun ω => gs (Function.update ω idx b)) := fun b => by
          rw [gowersInner_perm sw.symm]; congr 1; funext ω; congr 1; funext i
          by_cases hi : i = idx
          · subst hi; simp [sw, Function.update]
          · have hne : sw i ≠ Fin.last k' := fun h => hi (sw.injective (by simpa [sw] using h))
            have hlt : (sw i).1 < k' := by have := (sw i).2; have : (sw i).1 ≠ k' := fun h => hne (Fin.ext h); omega
            have hcast : (⟨(sw i).1, hlt⟩ : Fin k').castSucc = sw i := Fin.ext rfl
            simp only [Function.comp_apply, Function.update, hi, ↓reduceDIte]
            rw [← hcast, Fin.snoc_castSucc, hcast, sw.symm_apply_apply]
        rwa [hrew false, hrew true] at hstep
      have hdep_b : ∀ b : Bool, ∀ ω₁ ω₂ : Fin (k' + 1) → Bool,
          (∀ i : Fin (k' + 1), i.1 < m' → ω₁ i = ω₂ i) →
          gs (Function.update ω₁ idx b) = gs (Function.update ω₂ idx b) := fun b ω₁ ω₂ heq => by
        refine hdep _ _ (fun i hi => ?_)
        by_cases hmi : i = idx
        · subst hmi; simp
        · simp only [Function.update, hmi, ↓reduceDIte]
          exact heq i (by have : i.1 ≠ m' := fun h => hmi (Fin.ext h); omega)
      have habs_sq : |gowersInner (k' + 1) gs| ^ 2 ≤
          |gowersInner (k' + 1) (fun ω => gs (Function.update ω idx false))| *
          |gowersInner (k' + 1) (fun ω => gs (Function.update ω idx true))| := by
        rw [sq_abs]; exact hsw_sq.trans (by rw [← abs_mul]; exact le_abs_self _)
      calc |gowersInner (k' + 1) gs| ^ (2 ^ (m' + 1))
          = (|gowersInner (k' + 1) gs| ^ 2) ^ (2 ^ m') := by rw [pow_succ', pow_mul]
        _ ≤ (|gowersInner (k' + 1) (fun ω => gs (Function.update ω idx false))| *
              |gowersInner (k' + 1) (fun ω => gs (Function.update ω idx true))|) ^ (2 ^ m') :=
            pow_le_pow_left₀ (sq_nonneg _) habs_sq _
        _ = |gowersInner (k' + 1) (fun ω => gs (Function.update ω idx false))| ^ (2 ^ m') *
            |gowersInner (k' + 1) (fun ω => gs (Function.update ω idx true))| ^ (2 ^ m') := mul_pow _ _ _
        _ ≤ (∏ α : Fin m' → Bool, gowersNormPow (k' + 1)
              (gs (Function.update (fun i => if h : i.1 < m' then α ⟨i.1, h⟩ else false) idx false))) *
            (∏ α : Fin m' → Bool, gowersNormPow (k' + 1)
              (gs (Function.update (fun i => if h : i.1 < m' then α ⟨i.1, h⟩ else false) idx true))) :=
            mul_le_mul (ih (by omega) _ (hdep_b false)) (ih (by omega) _ (hdep_b true))
              (pow_nonneg (abs_nonneg _) _)
              (Finset.prod_nonneg (fun _ _ => gowersNormPow_nonneg (k' + 1) (by omega) _))
        _ = ∏ α : Fin (m' + 1) → Bool, gowersNormPow (k' + 1)
              (gs (fun i => if h : i.1 < m' + 1 then α ⟨i.1, h⟩ else false)) := by
            rw [← Equiv.prod_comp (finSnocBoolEquiv m').symm, Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_bool]
            rw [mul_comm]; congr 1 <;>
            · refine Finset.prod_congr rfl (fun α _ => congrArg (gowersNormPow (k' + 1)) (congrArg gs ?_))
              funext i; by_cases hi : i.1 < m'
              · have hne : i ≠ idx := fun h => by subst h; dsimp only [idx] at hi; omega
                have hlt : i.1 < m' + 1 := by omega
                have hcast : (⟨i.1, hlt⟩ : Fin (m' + 1)) = (⟨i.1, hi⟩ : Fin m').castSucc := Fin.ext rfl
                simp only [Function.update, hne, ↓reduceDIte, hi, hlt, finSnocBoolEquiv, Equiv.coe_fn_symm_mk]
                rw [hcast, Fin.snoc_castSucc]
              · by_cases hmi : i = idx
                · subst hmi
                  have hlt : idx.1 < m' + 1 := Nat.lt_succ_self m'
                  have hlast : (⟨idx.1, hlt⟩ : Fin (m' + 1)) = Fin.last m' := Fin.ext rfl
                  simp only [Function.update, ↓reduceDIte, hlt, finSnocBoolEquiv, Equiv.coe_fn_symm_mk]
                  rw [hlast, Fin.snoc_last]
                · have hge : ¬ (i.1 < m' + 1) := by have : i.1 ≠ m' := fun h => hmi (Fin.ext h); omega
                  simp only [Function.update, hmi, ↓reduceDIte, hi, hge]
  refine (hgen (k' + 1) le_rfl fs (fun ω₁ ω₂ h => congrArg fs (funext (fun i => h i i.2)))).trans_eq ?_
  refine Finset.prod_congr rfl (fun ω _ => ?_); congr 1; congr 1; funext i; simp [i.2]

/-! ## §2. Subgroup Fourier Expansion on Exponent-`2` Finite Abelian Groups -/

/-- Orthogonal complement `W^⊥ = {ξ : G →+ ZMod 2 | ∀ w ∈ W, ξ w = 0}`. -/
noncomputable def orthSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (W : AddSubgroup G) : Finset (G →+ ZMod 2) :=
  Finset.univ.filter (fun ξ : G →+ ZMod 2 => ∀ w ∈ W, ξ w = 0)

private theorem sum_orthSubgroup_walshSign {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (W : AddSubgroup G) (x : G) :
    (∑ ξ ∈ orthSubgroup W, walshSign (ξ x)) = if x ∈ W then ((orthSubgroup W).card : ℝ) else 0 := by
  by_cases hx : x ∈ W
  · rw [ite_eq_left hx]
    rw [Finset.sum_congr rfl (fun ξ hξ => by rw [(Finset.mem_filter.mp hξ).2 x hx, walshSign_zero]),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right hx]
    let qx : G ⧸ W := QuotientAddGroup.mk x
    have hqx_ne : qx ≠ 0 := fun h0 => hx ((QuotientAddGroup.eq_zero_iff x).mp h0)
    have h2q : ∀ q : G ⧸ W, q + q = 0 := fun q => by
      induction q using QuotientAddGroup.induction_on with
      | H a => change QuotientAddGroup.mk (a + a) = 0; rw [h2 a]; rfl
    have hZ2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hz2 : (1 : ZMod 2) + 1 = 0 := by decide
    let _ : Module (ZMod 2) (G ⧸ W) :=
      { smul := fun a q => if a = 0 then 0 else q,
        one_smul := fun q => show (if (1 : ZMod 2) = 0 then (0 : G ⧸ W) else q) = q by simp [h10],
        mul_smul := fun a b q => by
          change (if a * b = 0 then (0 : G ⧸ W) else q) = (if a = 0 then 0 else if b = 0 then 0 else q)
          rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl
          · simp
          · simp
          · simp
          · simp [h10],
        smul_zero := fun a => show (if a = 0 then (0 : G ⧸ W) else 0) = 0 by simp,
        smul_add := fun a q₁ q₂ => by
          change (if a = 0 then (0 : G ⧸ W) else q₁ + q₂) = (if a = 0 then 0 else q₁) + (if a = 0 then 0 else q₂)
          rcases hZ2 a with rfl | rfl
          · simp
          · simp [h10],
        add_smul := fun a b q => by
          change (if a + b = 0 then (0 : G ⧸ W) else q) = (if a = 0 then 0 else q) + (if b = 0 then 0 else q)
          rcases hZ2 a with rfl | rfl <;> rcases hZ2 b with rfl | rfl
          · simp
          · simp [h10]
          · simp [h10]
          · simp [h10, hz2, h2q q],
        zero_smul := fun q => show (if (0 : ZMod 2) = 0 then (0 : G ⧸ W) else q) = 0 by simp }
    let B := Module.Basis.ofVectorSpace (ZMod 2) (G ⧸ W)
    have hex : ∃ i, B.repr qx i ≠ 0 := by
      by_contra hall; push Not at hall; apply hqx_ne; apply B.repr.injective; ext i; simpa using hall i
    obtain ⟨i, hi⟩ := hex
    let ξ₀ : G →+ ZMod 2 := (B.coord i).toAddMonoidHom.comp (QuotientAddGroup.mk' W)
    have hξ₀_mem : ξ₀ ∈ orthSubgroup W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
      change B.coord i (QuotientAddGroup.mk w) = 0
      rw [(QuotientAddGroup.eq_zero_iff w).mpr hw, map_zero]⟩
    have hξ₀_x : ξ₀ x = 1 := by
      change B.coord i qx = 1; have hv : B.coord i qx = B.repr qx i := rfl; rw [hv]
      generalize h : B.repr qx i = c at hi ⊢; fin_cases c
      · exact absurd rfl hi
      · rfl
    have hshift : (∑ ξ ∈ orthSubgroup W, walshSign (ξ x)) = ∑ ξ ∈ orthSubgroup W, walshSign ((ξ + ξ₀) x) :=
      Finset.sum_bij (fun ξ _ => ξ + ξ₀)
        (fun ξ hξ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
          simp [(Finset.mem_filter.mp hξ).2 w hw, (Finset.mem_filter.mp hξ₀_mem).2 w hw]⟩)
        (fun _ _ _ _ h => add_right_cancel h)
        (fun ξ hξ => ⟨ξ + ξ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw => by
            simp [(Finset.mem_filter.mp hξ).2 w hw, (Finset.mem_filter.mp hξ₀_mem).2 w hw]⟩, by
          ext g; simp only [AddMonoidHom.add_apply]
          have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
          rw [add_assoc, h2z, add_zero]⟩)
        (fun ξ _ => by
          congr 1; simp only [AddMonoidHom.add_apply]
          have h2z : ∀ a : ZMod 2, a + a = 0 := by decide
          rw [add_assoc, h2z, add_zero])
    have hneg : (∑ ξ ∈ orthSubgroup W, walshSign ((ξ + ξ₀) x)) = -(∑ ξ ∈ orthSubgroup W, walshSign (ξ x)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl (fun ξ _ => ?_)
      simp only [AddMonoidHom.add_apply, walshSign_add, hξ₀_x]
      have h1 : walshSign (1 : ZMod 2) = -1 := by simp [walshSign]
      rw [h1]; ring
    linarith

theorem subgroup_avg_fourier {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (W : AddSubgroup G) (g : G → ℝ) :
    ((orthSubgroup W).card : ℝ) * ((Finset.univ.filter (· ∈ W)).card : ℝ) = (Fintype.card G : ℝ) ∧
    (1 / ((Finset.univ.filter (· ∈ W)).card : ℝ)) * (∑ w ∈ Finset.univ.filter (· ∈ W), g w) =
      (1 / (Fintype.card G : ℝ)) * ∑ ξ ∈ orthSubgroup W, ∑ x : G, walshSign (ξ x) * g x := by
  have hWpos : (0 : ℝ) < ((Finset.univ.filter (· ∈ W)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, W.zero_mem⟩⟩
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hcard : ((orthSubgroup W).card : ℝ) * ((Finset.univ.filter (· ∈ W)).card : ℝ) = (Fintype.card G : ℝ) := by
    have h1 : (∑ x : G, ∑ ξ ∈ orthSubgroup W, walshSign (ξ x)) =
        ((Finset.univ.filter (· ∈ W)).card : ℝ) * ((orthSubgroup W).card : ℝ) := by
      simp_rw [sum_orthSubgroup_walshSign h2 W]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have h2' : (∑ ξ ∈ orthSubgroup W, ∑ x : G, walshSign (ξ x)) = (Fintype.card G : ℝ) := by
      simp_rw [sum_primal_walshSign]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro ξ _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, fun _ _ => rfl⟩) hnot
    rw [mul_comm, ← h1, Finset.sum_comm, h2']
  refine ⟨hcard, ?_⟩
  have hswap : (∑ ξ ∈ orthSubgroup W, ∑ x : G, walshSign (ξ x) * g x) =
      ((orthSubgroup W).card : ℝ) * ∑ w ∈ Finset.univ.filter (· ∈ W), g w := by
    rw [Finset.sum_comm]
    have hpt : ∀ x : G, (∑ ξ ∈ orthSubgroup W, walshSign (ξ x) * g x) =
        if x ∈ W then ((orthSubgroup W).card : ℝ) * g x else 0 := fun x => by
      rw [← Finset.sum_mul, sum_orthSubgroup_walshSign h2 W x]; split_ifs <;> ring
    simp_rw [hpt, ← Finset.sum_filter, ← Finset.mul_sum]
  have hOpos : (0 : ℝ) < ((orthSubgroup W).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, fun _ _ => rfl⟩⟩
  rw [hswap, ← hcard]; field_simp [hWpos.ne', hGpos.ne', hOpos.ne']

private theorem piFinset_snoc_sum {α : Type*} {m' : ℕ}
    (S : Fin (m' + 1) → Finset α) (F : (Fin (m' + 1) → α) → ℝ) :
    (∑ f ∈ Fintype.piFinset S, F f) =
      ∑ f' ∈ Fintype.piFinset (fun i : Fin m' => S i.castSucc),
        ∑ a ∈ S (Fin.last m'), F (Fin.snoc f' a) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun f _ => (fun i => f i.castSucc, f (Fin.last m')))
    (fun f hf => Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mp hf i.castSucc),
      Fintype.mem_piFinset.mp hf (Fin.last m')⟩)
    (fun _ _ _ _ h => by funext i; refine Fin.lastCases (congrArg Prod.snd h) (fun j => congrFun (congrArg Prod.fst h) j) i)
    (fun ⟨f', a⟩ hp => ⟨Fin.snoc f' a, Fintype.mem_piFinset.mpr (fun i =>
      Fin.lastCases (by simpa using (Finset.mem_product.mp hp).2)
        (fun j => by simpa using Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1 j) i),
      Prod.ext (by funext j; simp) (by simp)⟩)
    (fun _ _ => by congr 1; funext i; refine Fin.lastCases (by simp) (fun j => by simp) i)

private theorem pi_subgroup_avg_fourier {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) (m : ℕ) (Ws : Fin m → AddSubgroup G) (Φ : (Fin m → G) → ℝ) :
    (∏ k : Fin m, (1 / ((Finset.univ.filter (· ∈ Ws k)).card : ℝ))) *
      ∑ H ∈ Fintype.piFinset (fun k : Fin m => Finset.univ.filter (· ∈ Ws k)), Φ H =
    (1 / (Fintype.card G : ℝ) ^ m) *
      ∑ ξs ∈ Fintype.piFinset (fun k : Fin m => orthSubgroup (Ws k)),
        ∑ H : Fin m → G, (∏ k : Fin m, walshSign (ξs k (H k))) * Φ H := by
  induction m with
  | zero => simp
  | succ m' ih =>
    let eH := finSnocGEquiv (G := G) m'
    rw [Fin.prod_univ_castSucc, piFinset_snoc_sum, mul_assoc, Finset.mul_sum]
    have hstep_last : ∀ H' ∈ Fintype.piFinset (fun i : Fin m' => Finset.univ.filter (· ∈ Ws i.castSucc)),
        (1 / ((Finset.univ.filter (· ∈ Ws (Fin.last m'))).card : ℝ)) *
          ∑ h ∈ Finset.univ.filter (· ∈ Ws (Fin.last m')), Φ (Fin.snoc H' h) =
        (1 / (Fintype.card G : ℝ)) * ∑ ξ ∈ orthSubgroup (Ws (Fin.last m')),
          ∑ h : G, walshSign (ξ h) * Φ (Fin.snoc H' h) := fun H' _ =>
      (subgroup_avg_fourier h2 (Ws (Fin.last m')) (fun h => Φ (Fin.snoc H' h))).2
    rw [Finset.sum_congr rfl hstep_last, ← Finset.mul_sum, ← mul_assoc, mul_comm _ (1 / (Fintype.card G : ℝ)), mul_assoc]
    rw [ih (fun i => Ws i.castSucc) (fun H' => ∑ ξ ∈ orthSubgroup (Ws (Fin.last m')), ∑ h : G, walshSign (ξ h) * Φ (Fin.snoc H' h))]
    rw [← mul_assoc, one_div_mul_one_div, ← pow_succ', piFinset_snoc_sum]; congr 1
    refine Finset.sum_congr rfl (fun ξ' _ => ?_)
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ξ_last _ => ?_)
    rw [← Equiv.sum_comp eH.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun H' _ => Finset.sum_congr rfl (fun h _ => ?_))
    simp only [eH, finSnocGEquiv, Equiv.coe_fn_symm_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]; ring

/-- Bounding a subgroup-restricted `(s + 1)`-cube average by `(index product) * ‖f0‖_{U^{s+1}}^{2^{s+1}}`. -/
private theorem subgroup_cube_avg_le_gowers {G : Type*} [AddCommGroup G] [Fintype G]
    (h2 : ∀ x : G, x + x = 0) {s : ℕ} (hs : 1 ≤ s)
    (Wbase : AddSubgroup G) (W : Fin (s + 1) → AddSubgroup G) (f0 : G → ℝ) :
    (1 / ((Finset.univ.filter (· ∈ Wbase)).card : ℝ)) *
      (∏ k : Fin (s + 1), (1 / ((Finset.univ.filter (· ∈ W k)).card : ℝ))) *
        ∑ x ∈ Finset.univ.filter (· ∈ Wbase),
          ∑ H ∈ Fintype.piFinset (fun k : Fin (s + 1) => Finset.univ.filter (· ∈ W k)),
            ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0) ≤
      ((orthSubgroup Wbase).card : ℝ) * (∏ k : Fin (s + 1), ((orthSubgroup (W k)).card : ℝ)) *
        gowersNormPow (s + 1) f0 := by
  have hfourier_cube : ∀ (x : G),
      (∏ k : Fin (s + 1), (1 / ((Finset.univ.filter (· ∈ W k)).card : ℝ))) *
        ∑ H ∈ Fintype.piFinset (fun k : Fin (s + 1) => Finset.univ.filter (· ∈ W k)),
          ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0) =
      (1 / (Fintype.card G : ℝ) ^ (s + 1)) *
        ∑ ξs ∈ Fintype.piFinset (fun k : Fin (s + 1) => orthSubgroup (W k)),
          ∑ H : Fin (s + 1) → G,
            (∏ k : Fin (s + 1), walshSign (ξs k (H k))) *
              ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0) := fun x =>
    pi_subgroup_avg_fourier h2 (s + 1) W (fun H => ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0))
  rw [mul_assoc, Finset.mul_sum, Finset.sum_congr rfl (fun x _ => hfourier_cube x), ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm _ (1 / (Fintype.card G : ℝ) ^ (s + 1)), mul_assoc]
  rw [(subgroup_avg_fourier h2 Wbase (fun x =>
    ∑ ξs ∈ Fintype.piFinset (fun k : Fin (s + 1) => orthSubgroup (W k)),
      ∑ H : Fin (s + 1) → G, (∏ k : Fin (s + 1), walshSign (ξs k (H k))) *
        ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0))).2]
  rw [← mul_assoc, one_div_mul_one_div, ← pow_succ]
  -- Swap outer character sums `(ξ₀, ξs)` to the outside and bound each term by `gowersNormPow (s + 1) f0`!
  have hswap : (∑ ξ₀ ∈ orthSubgroup Wbase, ∑ x : G, walshSign (ξ₀ x) *
        ∑ ξs ∈ Fintype.piFinset (fun k : Fin (s + 1) => orthSubgroup (W k)),
          ∑ H : Fin (s + 1) → G, (∏ k : Fin (s + 1), walshSign (ξs k (H k))) *
            ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0)) =
      ∑ ξ₀ ∈ orthSubgroup Wbase, ∑ ξs ∈ Fintype.piFinset (fun k : Fin (s + 1) => orthSubgroup (W k)),
        ∑ x : G, ∑ H : Fin (s + 1) → G,
          walshSign (ξ₀ x) * (∏ k : Fin (s + 1), walshSign (ξs k (H k))) *
            ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0) := by
    refine Finset.sum_congr rfl (fun ξ₀ _ => ?_)
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ξs _ => Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun H _ => by ring)))
  rw [hswap, Finset.mul_sum]
  have hterm : ∀ ξ₀ ∈ orthSubgroup Wbase,
      ∀ ξs ∈ Fintype.piFinset (fun k : Fin (s + 1) => orthSubgroup (W k)),
        (1 / (Fintype.card G : ℝ) ^ (s + 2)) *
          ∑ x : G, ∑ H : Fin (s + 1) → G,
            walshSign (ξ₀ x) * (∏ k : Fin (s + 1), walshSign (ξs k (H k))) *
              ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0) ≤
          gowersNormPow (s + 1) f0 := by
    intro ξ₀ _ ξs _
    -- Absorb `ξ₀(x)` into vertex `0` and `ξs k (H k) = ξs k (x) + ξs k (x + H k)` into vertices `0` and `e_k`!
    let η : (Fin (s + 1) → Bool) → (G →+ ZMod 2) := fun ω =>
      if ω = fun _ => false then ξ₀ + ∑ k : Fin (s + 1), ξs k
      else if hex : ∃ k : Fin (s + 1), ω = Function.update (fun _ => false) k true then ξs (Classical.choose hex)
      else 0
    have hprod_char : ∀ (x : G) (H : Fin (s + 1) → G),
        (∏ ω : Fin (s + 1) → Bool, boolPhase (η ω) (x + ∑ k : Fin (s + 1), if ω k then H k else 0)) =
          walshSign (ξ₀ x) * ∏ k : Fin (s + 1), walshSign (ξs k (H k)) := by
      intro x H
      have hek_ne : ∀ k : Fin (s + 1), Function.update (fun _ : Fin (s + 1) => false) k true ≠ fun _ => false := fun k h => by
        have := congrFun h k; simp at this
      have hek_inj : Function.Injective (fun k : Fin (s + 1) => Function.update (fun _ : Fin (s + 1) => false) k true) := by
        intro k₁ k₂ h; by_contra hne; have := congrFun h k₁; simp [Function.update, hne] at this
      let Sbase : Finset (Fin (s + 1) → Bool) :=
        insert (fun _ => false) (Finset.univ.image (fun k : Fin (s + 1) => Function.update (fun _ => false) k true))
      have houtside : ∀ ω : Fin (s + 1) → Bool, ω ∉ Sbase →
          boolPhase (η ω) (x + ∑ k : Fin (s + 1), if ω k then H k else 0) = 1 := fun ω hω => by
        have h1 : ω ≠ fun _ => false := fun h => hω (h ▸ Finset.mem_insert_self _ _)
        have h2 : ¬ ∃ k : Fin (s + 1), ω = Function.update (fun _ => false) k true := fun ⟨k, hk⟩ =>
          hω (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩))
        simp [η, h1, h2, boolPhase, Part25b2A.boolPhase]
      rw [← Finset.prod_subset (Finset.subset_univ Sbase) (fun ω _ hnot => houtside ω hnot)]
      have h0not : (fun _ : Fin (s + 1) => false) ∉
          Finset.univ.image (fun k : Fin (s + 1) => Function.update (fun _ => false) k true) := by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun k h => hek_ne k h
      rw [Finset.prod_insert h0not, Finset.prod_image (fun a _ b _ h => hek_inj h)]
      have h0val : boolPhase (η (fun _ => false)) (x + ∑ k : Fin (s + 1), if (fun _ => false) k then H k else 0) =
          walshSign (ξ₀ x) * ∏ k : Fin (s + 1), walshSign (ξs k x) := by
        simp only [η, ↓reduceIte, Bool.false_eq_true, Finset.sum_const_zero, add_zero]
        have hsum_app : ∀ (T : Finset (Fin (s + 1))), (∑ k ∈ T, ξs k) x = ∑ k ∈ T, ξs k x := fun T => by
          induction T using Finset.induction_on with
          | empty => rfl
          | insert a T ha ih => simp [Finset.sum_insert ha, ih]
        change walshSign ((ξ₀ + ∑ k : Fin (s + 1), ξs k) x) = _
        rw [AddMonoidHom.add_apply, hsum_app Finset.univ, walshSign_add]; congr 1
        have haux : ∀ (T : Finset (Fin (s + 1))), walshSign (∑ k ∈ T, ξs k x) = ∏ k ∈ T, walshSign (ξs k x) := fun T => by
          induction T using Finset.induction_on with
          | empty => simp [walshSign_zero]
          | insert a T ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, walshSign_add, ih]
        exact haux Finset.univ
      have hkval : ∀ k : Fin (s + 1),
          boolPhase (η (Function.update (fun _ => false) k true))
            (x + ∑ j : Fin (s + 1), if Function.update (fun _ => false) k true j then H j else 0) =
          walshSign (ξs k x) * walshSign (ξs k (H k)) := fun k => by
        have hex : ∃ k' : Fin (s + 1), Function.update (fun _ => false) k true = Function.update (fun _ => false) k' true := ⟨k, rfl⟩
        have hch : Classical.choose hex = k := hek_inj (Classical.choose_spec hex).symm
        have hsum_k : (∑ j : Fin (s + 1), if Function.update (fun _ => false) k true j then H j else 0) = H k := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [Function.update, hjk]
          · intro hnot; exact absurd (Finset.mem_univ k) hnot
        simp only [η, hek_ne k, ↓reduceIte, hex, hch, hsum_k]
        change walshSign (ξs k (x + H k)) = _
        rw [map_add, walshSign_add]
      rw [h0val, Finset.prod_congr rfl (fun k _ => hkval k), Finset.prod_mul_distrib, ← mul_assoc, mul_assoc (walshSign (ξ₀ x)),
        ← Finset.prod_mul_distrib]
      have hsq1 : (∏ k : Fin (s + 1), walshSign (ξs k x) * walshSign (ξs k x)) = 1 :=
        Finset.prod_eq_one (fun k _ => by rw [← sq, walshSign_sq])
      rw [hsq1, mul_one]
    have hinner_eq : (1 / (Fintype.card G : ℝ) ^ (s + 2)) *
          ∑ x : G, ∑ H : Fin (s + 1) → G,
            walshSign (ξ₀ x) * (∏ k : Fin (s + 1), walshSign (ξs k (H k))) *
              ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0) =
        gowersInner (s + 1) (fun ω z => boolPhase (η ω) z * f0 z) := by
      unfold gowersInner; congr 1
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun H _ => ?_))
      rw [Finset.prod_mul_distrib, hprod_char x H]
    rw [hinner_eq]
    have hcs := gowers_cauchy_schwarz (s + 1) (by omega) (fun ω z => boolPhase (η ω) z * f0 z)
    have hinv : (∏ ω : Fin (s + 1) → Bool, gowersNormPow (s + 1) (fun z => boolPhase (η ω) z * f0 z)) =
        (gowersNormPow (s + 1) f0) ^ (2 ^ (s + 1)) := by
      simp_rw [gowers_char_invariant s hs f0, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
    rw [hinv] at hcs
    have hgnn := gowersNormPow_nonneg (s + 1) (by omega) f0
    have habs : |gowersInner (s + 1) (fun ω z => boolPhase (η ω) z * f0 z)| ≤ gowersNormPow (s + 1) f0 := by
      by_contra hgt; push Not at hgt
      have hpow_lt : gowersNormPow (s + 1) f0 ^ (2 ^ (s + 1)) <
          |gowersInner (s + 1) (fun ω z => boolPhase (η ω) z * f0 z)| ^ (2 ^ (s + 1)) :=
        pow_lt_pow_left₀ hgt hgnn (by positivity)
      linarith
    exact (le_abs_self _).trans habs
  calc ∑ ξ₀ ∈ orthSubgroup Wbase, (1 / (Fintype.card G : ℝ) ^ (s + 2)) *
        ∑ ξs ∈ Fintype.piFinset (fun k : Fin (s + 1) => orthSubgroup (W k)),
          ∑ x : G, ∑ H : Fin (s + 1) → G,
            walshSign (ξ₀ x) * (∏ k : Fin (s + 1), walshSign (ξs k (H k))) *
              ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0)
      = ∑ ξ₀ ∈ orthSubgroup Wbase, ∑ ξs ∈ Fintype.piFinset (fun k : Fin (s + 1) => orthSubgroup (W k)),
          (1 / (Fintype.card G : ℝ) ^ (s + 2)) *
            ∑ x : G, ∑ H : Fin (s + 1) → G,
              walshSign (ξ₀ x) * (∏ k : Fin (s + 1), walshSign (ξs k (H k))) *
                ∏ ω : Fin (s + 1) → Bool, f0 (x + ∑ k : Fin (s + 1), if ω k then H k else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    _ ≤ ∑ _ξ₀ ∈ orthSubgroup Wbase, ∑ _ξs ∈ Fintype.piFinset (fun k : Fin (s + 1) => orthSubgroup (W k)),
          gowersNormPow (s + 1) f0 :=
        Finset.sum_le_sum (fun ξ₀ h0 => Finset.sum_le_sum (fun ξs hs' => hterm ξ₀ h0 ξs hs'))
    _ = ((orthSubgroup Wbase).card : ℝ) * (∏ k : Fin (s + 1), ((orthSubgroup (W k)).card : ℝ)) *
          gowersNormPow (s + 1) f0 := by
        simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod]; ring

/-! ## §3. Polynomial-Coefficient Affine Systems & Generalized von Neumann -/

/-- System `Ψ = (ψ_0, ..., ψ_{t-1})` of affine linear forms with polynomial coefficients in `(ZMod 2)[X]`. -/
structure PolyAffineSystem (t d : ℕ) where
  bias : Fin t → (ZMod 2)[X]
  coeff : Fin t → Fin d → (ZMod 2)[X]

/-- Explicit `𝔽₂(T)` Cauchy–Schwarz complexity `≤ s` for form `0` (`0 < t`). -/
def HasCSComplexityLe {t d : ℕ} (Ψ : PolyAffineSystem t d) (s : ℕ) : Prop :=
  ∃ (h0 : 0 < t) (v : Fin (s + 1) → Fin d → (ZMod 2)[X]),
    (∀ k : Fin (s + 1), (∑ j : Fin d, Ψ.coeff ⟨0, h0⟩ j * v k j) ≠ 0) ∧
    (∀ i : Fin t, i.1 ≠ 0 → ∃ k : Fin (s + 1), (∑ j : Fin d, Ψ.coeff i j * v k j) = 0)

/-- Degree-shift margin `D_Ψ` ensuring `Ψ_i(y) ∈ degreeLT (n + D_Ψ)` for all `y ∈ (degreeLT n)^d`. -/
noncomputable def sysDegShift {t d : ℕ} (Ψ : PolyAffineSystem t d) : ℕ :=
  (Finset.univ.sup (fun i : Fin t => (Ψ.bias i).natDegree)) +
    (Finset.univ.sup (fun p : Fin t × Fin d => (Ψ.coeff p.1 p.2).natDegree)) + 2

/-- Linear part of form `i` evaluated at `y : Fin d → degreeLT n`. -/
noncomputable def evalLinPart {t d : ℕ} (Ψ : PolyAffineSystem t d) (i : Fin t) {n : ℕ}
    (y : Fin d → Polynomial.degreeLT (ZMod 2) n) : (ZMod 2)[X] :=
  ∑ j : Fin d, Ψ.coeff i j * (y j).1

/-- Full monic degree-`(n + sysDegShift Ψ)` form value `X^{N} + bias_i + ∑_j coeff_{i,j} y_j`. -/
noncomputable def evalForm {t d : ℕ} (Ψ : PolyAffineSystem t d) (n : ℕ) (i : Fin t)
    (y : Fin d → Polynomial.degreeLT (ZMod 2) n) : (ZMod 2)[X] :=
  Polynomial.X ^ (n + sysDegShift Ψ) + Ψ.bias i + evalLinPart Ψ i y

/-- Average of `∏_i f_i(evalForm Ψ n i y)` over `y ∈ (degreeLT n)^d`. -/
noncomputable def linearConfigAvg {t d : ℕ} (Ψ : PolyAffineSystem t d) (n : ℕ)
    (f : Fin t → (ZMod 2)[X] → ℝ) : ℝ :=
  (1 / ((2 : ℝ) ^ n) ^ d) *
    ∑ y : Fin d → Polynomial.degreeLT (ZMod 2) n, ∏ i : Fin t, f i (evalForm Ψ n i y)

private theorem evalLinPart_mem_degreeLT {t d : ℕ} (Ψ : PolyAffineSystem t d) (n : ℕ)
    (i : Fin t) (y : Fin d → Polynomial.degreeLT (ZMod 2) n) :
    evalLinPart Ψ i y ∈ Polynomial.degreeLT (ZMod 2) (n + sysDegShift Ψ) := by
  refine Submodule.sum_mem _ (fun j _ => ?_)
  rw [Polynomial.mem_degreeLT]
  by_cases h0 : Ψ.coeff i j * (y j).1 = 0
  · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · have hc0 := left_ne_zero_of_mul h0; have hy0 := right_ne_zero_of_mul h0
    have hy_lt : (y j).1.natDegree < n := by
      have := Polynomial.mem_degreeLT.mp (y j).2; rw [Polynomial.degree_eq_natDegree hy0] at this
      exact WithBot.coe_lt_coe.mp this
    have hc_le : (Ψ.coeff i j).natDegree ≤ Finset.univ.sup (fun p : Fin t × Fin d => (Ψ.coeff p.1 p.2).natDegree) :=
      Finset.le_sup (f := fun p : Fin t × Fin d => (Ψ.coeff p.1 p.2).natDegree) (Finset.mem_univ (i, j))
    rw [Polynomial.degree_eq_natDegree h0, Polynomial.natDegree_mul hc0 hy0]
    exact_mod_cast (show (Ψ.coeff i j).natDegree + (y j).1.natDegree < n + sysDegShift Ψ by unfold sysDegShift; omega)

/-- One-step weighted subgroup Cauchy–Schwarz WITHOUT `abs` inside the `w`-average:
`((1/|Y|) ∑_y g_inv(y) * F(y))^2 ≤ (1/|W|) ∑_{w ∈ W} (1/|Y|) ∑_y F(y) * F(y + w)`. -/
private theorem weighted_subgroup_cs_noabs {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (W : AddSubgroup Y) (g_inv F : Y → ℝ)
    (hg1 : ∀ y, |g_inv y| ≤ 1) (hinv : ∀ y w, w ∈ W → g_inv (y + w) = g_inv y) :
    ((1 / (Fintype.card Y : ℝ)) * ∑ y : Y, g_inv y * F y) ^ 2 ≤
      (1 / ((Finset.univ.filter (· ∈ W)).card : ℝ)) * ∑ w ∈ Finset.univ.filter (· ∈ W),
        (1 / (Fintype.card Y : ℝ)) * ∑ y : Y, F y * F (y + w) := by
  have hYpos : (0 : ℝ) < (Fintype.card Y : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hWpos : (0 : ℝ) < ((Finset.univ.filter (· ∈ W)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, W.zero_mem⟩⟩
  -- Average over shifts `w ∈ W`: `∑_y g_inv y * F y = (1/|W|) ∑_y g_inv y * (∑_{w ∈ W} F (y + w))`
  have hshift : (∑ y : Y, g_inv y * F y) =
      (1 / ((Finset.univ.filter (· ∈ W)).card : ℝ)) *
        ∑ y : Y, g_inv y * ∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w) := by
    have h1 : (∑ y : Y, g_inv y * ∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w)) =
        ∑ w ∈ Finset.univ.filter (· ∈ W), ∑ y : Y, g_inv y * F (y + w) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have h2 : ∀ w ∈ Finset.univ.filter (· ∈ W),
        (∑ y : Y, g_inv y * F (y + w)) = ∑ y : Y, g_inv y * F y := fun w hw => by
      have hwW := (Finset.mem_filter.mp hw).2
      have hre : (∑ y : Y, g_inv y * F (y + w)) = ∑ y : Y, g_inv (y + w) * F (y + w) :=
        Finset.sum_congr rfl (fun y _ => by rw [hinv y w hwW])
      rw [hre]; exact Equiv.sum_comp (Equiv.addRight w) (fun z => g_inv z * F z)
    rw [h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; field_simp [hWpos.ne']
  have hcs : ((∑ y : Y, g_inv y * ∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w))) ^ 2 ≤
      (Fintype.card Y : ℝ) * ∑ y : Y, (∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w)) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) g_inv
      (fun y => ∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w))
    have hg_le : (∑ y : Y, g_inv y ^ 2) ≤ (Fintype.card Y : ℝ) := by
      calc _ ≤ ∑ _y : Y, (1 : ℝ) := Finset.sum_le_sum (fun y _ => by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hg1 y))
        _ = (Fintype.card Y : ℝ) := by simp
    exact h.trans (mul_le_mul_of_nonneg_right hg_le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  have hexp : (∑ y : Y, (∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w)) ^ 2) =
      ((Finset.univ.filter (· ∈ W)).card : ℝ) *
        ∑ w ∈ Finset.univ.filter (· ∈ W), ∑ y : Y, F y * F (y + w) := by
    have hsq : ∀ y : Y, (∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w)) ^ 2 =
        ∑ w₁ ∈ Finset.univ.filter (· ∈ W), ∑ w₂ ∈ Finset.univ.filter (· ∈ W), F (y + w₁) * F (y + w₂) := fun y => by
      rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
    simp_rw [hsq]; rw [Finset.sum_comm]
    have hstep : ∀ w₁ ∈ Finset.univ.filter (· ∈ W),
        (∑ y : Y, ∑ w₂ ∈ Finset.univ.filter (· ∈ W), F (y + w₁) * F (y + w₂)) =
        ∑ d ∈ Finset.univ.filter (· ∈ W), ∑ y : Y, F y * F (y + d) := fun w₁ hw₁ => by
      rw [Finset.sum_comm]
      have hw1W := (Finset.mem_filter.mp hw₁).2
      refine Finset.sum_bij (fun w₂ _ => w₂ - w₁)
        (fun w₂ hw₂ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.sub_mem (Finset.mem_filter.mp hw₂).2 hw1W⟩)
        (fun _ _ _ _ h => sub_left_inj.mp h)
        (fun d hd => ⟨d + w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, W.add_mem (Finset.mem_filter.mp hd).2 hw1W⟩,
          add_sub_cancel_right d w₁⟩)
        (fun w₂ _ => by
          have hrew : ∀ y : Y, F (y + w₁) * F (y + w₂) = F (y + w₁) * F ((y + w₁) + (w₂ - w₁)) := fun y => by
            congr 2; abel
          simp_rw [hrew]; exact Equiv.sum_comp (Equiv.addRight w₁) (fun z => F z * F (z + (w₂ - w₁))))
    rw [Finset.sum_congr rfl hstep, Finset.sum_const, nsmul_eq_mul]
  rw [hshift]
  have hrew_l : ((1 / (Fintype.card Y : ℝ)) *
      ((1 / ((Finset.univ.filter (· ∈ W)).card : ℝ)) *
        ∑ y : Y, g_inv y * ∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w))) ^ 2 =
      (1 / ((Fintype.card Y : ℝ) ^ 2 * ((Finset.univ.filter (· ∈ W)).card : ℝ) ^ 2)) *
        (∑ y : Y, g_inv y * ∑ w ∈ Finset.univ.filter (· ∈ W), F (y + w)) ^ 2 := by ring
  rw [hrew_l]
  calc _ ≤ (1 / ((Fintype.card Y : ℝ) ^ 2 * ((Finset.univ.filter (· ∈ W)).card : ℝ) ^ 2)) *
          ((Fintype.card Y : ℝ) * (((Finset.univ.filter (· ∈ W)).card : ℝ) *
            ∑ w ∈ Finset.univ.filter (· ∈ W), ∑ y : Y, F y * F (y + w))) := by
        rw [← hexp]; exact mul_le_mul_of_nonneg_left hcs (by positivity)
    _ = (1 / ((Finset.univ.filter (· ∈ W)).card : ℝ)) * ∑ w ∈ Finset.univ.filter (· ∈ W),
          (1 / (Fintype.card Y : ℝ)) * ∑ y : Y, F y * F (y + w) := by
        rw [← Finset.mul_sum]; field_simp [hYpos.ne', hWpos.ne']

private theorem finSnocBool_sum_eq {Y : Type*} [AddCommMonoid Y] {m : ℕ}
    (ω : Fin m → Bool) (b : Bool) (hs : Fin m → Y) (w : Y) :
    (∑ k : Fin (m + 1), if (finSnocBoolEquiv m).symm (ω, b) k then Fin.snoc (α := fun _ => Y) hs w k else 0) =
      (∑ k : Fin m, if ω k then hs k else 0) + (if b then w else 0) := by
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    have hb : (finSnocBoolEquiv m).symm (ω, b) j.castSucc = ω j := by simp [finSnocBoolEquiv]
    have hv : Fin.snoc (α := fun _ => Y) hs w j.castSucc = hs j := by simp
    rw [hb, hv]
  · have hb : (finSnocBoolEquiv m).symm (ω, b) (Fin.last m) = b := by simp [finSnocBoolEquiv]
    have hv : Fin.snoc (α := fun _ => Y) hs w (Fin.last m) = w := by simp
    rw [hb, hv]

/-- Iterative subgroup Cauchy–Schwarz elimination WITHOUT `abs` inside the `hs`-average (`r ≥ 1`). -/
private theorem iterative_elim_cs {Y : Type*} [AddCommGroup Y] [Fintype Y] {t : ℕ}
    (r : ℕ) (hr : 1 ≤ r) (SubY : Fin r → AddSubgroup Y)
    (kill : Fin t → Fin r → Prop)
    (F : Fin t → Y → ℝ) (hF1 : ∀ i y, |F i y| ≤ 1)
    (hinv : ∀ i k y w, kill i k → w ∈ SubY k → F i (y + w) = F i y) :
    |(1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∏ i : Fin t, F i y| ^ (2 ^ r) ≤
      (∏ k : Fin r, (1 / ((Finset.univ.filter (· ∈ SubY k)).card : ℝ))) *
        ∑ hs ∈ Fintype.piFinset (fun k : Fin r => Finset.univ.filter (· ∈ SubY k)),
          (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
            ∏ ω : Fin r → Bool,
              ∏ i ∈ Finset.univ.filter (fun i : Fin t => ∀ k : Fin r, ¬ kill i k),
                F i (y + ∑ k : Fin r, if ω k then hs k else 0) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  clear hr
  induction r' with
  | zero =>
      rw [pow_one, sq_abs]
      let I_kill := (Finset.univ : Finset (Fin t)).filter (fun i => kill i 0)
      let I_keep := (Finset.univ : Finset (Fin t)).filter (fun i => ¬ kill i 0)
      have hsp : ∀ y : Y, (∏ i : Fin t, F i y) = (∏ i ∈ I_kill, F i y) * (∏ i ∈ I_keep, F i y) := fun y =>
        (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
      simp_rw [hsp]
      have hstep := weighted_subgroup_cs_noabs (SubY 0)
        (fun y => ∏ i ∈ I_kill, F i y) (fun y => ∏ i ∈ I_keep, F i y)
        (fun y => abs_finset_prod_le_one_r I_kill _ (fun i _ => hF1 i y))
        (fun y w hw => Finset.prod_congr rfl (fun i hi => hinv i 0 y w (Finset.mem_filter.mp hi).2 hw))
      refine hstep.trans_eq ?_
      rw [Fin.prod_univ_one]; congr 1
      refine Finset.sum_bij (fun w _ => fun _ : Fin 1 => w)
        (fun w hw => Fintype.mem_piFinset.mpr (fun k => by fin_cases k; exact hw))
        (fun a _ b _ h => congrFun h 0)
        (fun hs hhs => ⟨hs 0, Fintype.mem_piFinset.mp hhs 0, by funext k; fin_cases k; rfl⟩)
        (fun w _ => by
          congr 1; refine Finset.sum_congr rfl (fun y _ => ?_)
          let e1 : (Fin 1 → Bool) ≃ Bool :=
            { toFun := fun ω => ω 0, invFun := fun b _ => b,
              left_inv := fun ω => by funext i; fin_cases i; rfl, right_inv := fun _ => rfl }
          rw [← Equiv.prod_comp e1.symm, Fintype.prod_bool, mul_comm]
          have hkeep_eq : I_keep = Finset.univ.filter (fun i : Fin t => ∀ k : Fin 1, ¬ kill i k) := by
            ext i; simp [I_keep]
          rw [← hkeep_eq]; simp [e1])
  | succ m' ih =>
      let m := m' + 1
      have hprev := ih (fun k => SubY k.castSucc) (fun i k => kill i k.castSucc)
        (fun i k y w hk hw => hinv i k.castSucc y w hk hw)
      set S_m := Fintype.piFinset (fun k : Fin m => Finset.univ.filter (· ∈ SubY k.castSucc))
      have hcard_Sm : (S_m.card : ℝ) = ∏ k : Fin m, ((Finset.univ.filter (· ∈ SubY k.castSucc)).card : ℝ) := by
        simp [S_m, Fintype.card_piFinset]
      have hprod_pos : ∀ k : Fin m, (0 : ℝ) < ((Finset.univ.filter (· ∈ SubY k.castSucc)).card : ℝ) := fun k => by
        exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (SubY k.castSucc).zero_mem⟩⟩
      have hSm_pos : (0 : ℝ) < (S_m.card : ℝ) := by rw [hcard_Sm]; exact Finset.prod_pos (fun k _ => hprod_pos k)
      have hprod_eq : (∏ k : Fin m, (1 / ((Finset.univ.filter (· ∈ SubY k.castSucc)).card : ℝ))) =
          1 / (S_m.card : ℝ) := by
        rw [hcard_Sm, one_div, ← Finset.prod_inv_distrib]; exact Finset.prod_congr rfl (fun _ _ => one_div _)
      rw [pow_succ, pow_mul]
      calc (|(1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∏ i : Fin t, F i y| ^ (2 ^ m)) ^ 2
          ≤ ((1 / (S_m.card : ℝ)) * ∑ hs ∈ S_m,
              (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
                ∏ ω : Fin m → Bool, ∏ i ∈ Finset.univ.filter (fun i : Fin t => ∀ k : Fin m, ¬ kill i k.castSucc),
                  F i (y + ∑ k : Fin m, if ω k then hs k else 0)) ^ 2 := by
            rw [← hprod_eq]; exact pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) hprev 2
        _ ≤ (1 / (S_m.card : ℝ)) * ∑ hs ∈ S_m,
              ((1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
                ∏ ω : Fin m → Bool, ∏ i ∈ Finset.univ.filter (fun i : Fin t => ∀ k : Fin m, ¬ kill i k.castSucc),
                  F i (y + ∑ k : Fin m, if ω k then hs k else 0)) ^ 2 := by
            have hcs2 := Finset.sum_mul_sq_le_sq_mul_sq S_m (fun _ => (1 : ℝ)) (fun hs =>
              (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
                ∏ ω : Fin m → Bool, ∏ i ∈ Finset.univ.filter (fun i : Fin t => ∀ k : Fin m, ¬ kill i k.castSucc),
                  F i (y + ∑ k : Fin m, if ω k then hs k else 0))
            simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs2
            rw [mul_pow, _root_.one_div_pow]
            calc (1 / (S_m.card : ℝ) ^ 2) * _ ≤ (1 / (S_m.card : ℝ) ^ 2) * ((S_m.card : ℝ) * _) :=
                  mul_le_mul_of_nonneg_left hcs2 (by positivity)
              _ = _ := by field_simp [hSm_pos.ne']
        _ ≤ (1 / (S_m.card : ℝ)) * ∑ hs ∈ S_m,
              (1 / ((Finset.univ.filter (· ∈ SubY (Fin.last m))).card : ℝ)) *
                ∑ w ∈ Finset.univ.filter (· ∈ SubY (Fin.last m)),
                  (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
                    ∏ ω : Fin (m + 1) → Bool, ∏ i ∈ Finset.univ.filter (fun i : Fin t => ∀ k : Fin (m + 1), ¬ kill i k),
                      F i (y + ∑ k : Fin (m + 1), if ω k then Fin.snoc hs w k else 0) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun hs _ => ?_)) (by positivity)
            let I_prev := Finset.univ.filter (fun i : Fin t => ∀ k : Fin m, ¬ kill i k.castSucc)
            let I_kill := I_prev.filter (fun i => kill i (Fin.last m))
            let I_keep := I_prev.filter (fun i => ¬ kill i (Fin.last m))
            let g_inv : Y → ℝ := fun y => ∏ ω : Fin m → Bool, ∏ i ∈ I_kill,
              F i (y + ∑ k : Fin m, if ω k then hs k else 0)
            let g_rem : Y → ℝ := fun y => ∏ ω : Fin m → Bool, ∏ i ∈ I_keep,
              F i (y + ∑ k : Fin m, if ω k then hs k else 0)
            have hsplit_prod : ∀ y : Y,
                (∏ ω : Fin m → Bool, ∏ i ∈ I_prev, F i (y + ∑ k : Fin m, if ω k then hs k else 0)) =
                  g_inv y * g_rem y := fun y => by
              dsimp only [g_inv, g_rem]; rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl (fun ω _ => (Finset.prod_filter_mul_prod_filter_not I_prev _ _).symm)
            have hg1 : ∀ y, |g_inv y| ≤ 1 := fun y => by
              dsimp only [g_inv]
              exact abs_finset_prod_le_one_r Finset.univ _ (fun ω _ =>
                abs_finset_prod_le_one_r I_kill _ (fun i _ => hF1 i _))
            have hginv : ∀ y w, w ∈ SubY (Fin.last m) → g_inv (y + w) = g_inv y := fun y w hw => by
              dsimp only [g_inv]; refine Finset.prod_congr rfl (fun ω _ => Finset.prod_congr rfl (fun i hi => ?_))
              rw [show y + w + ∑ k : Fin m, (if ω k then hs k else 0) =
                (y + ∑ k : Fin m, if ω k then hs k else 0) + w by abel]
              exact hinv i (Fin.last m) _ w (Finset.mem_filter.mp hi).2 hw
            dsimp only [I_prev] at hsplit_prod; simp_rw [hsplit_prod]
            refine (weighted_subgroup_cs_noabs (SubY (Fin.last m)) g_inv g_rem hg1 hginv).trans_eq ?_
            congr 1; refine Finset.sum_congr rfl (fun w _ => ?_); congr 1
            refine Finset.sum_congr rfl (fun y _ => ?_)
            have hkeep_eq : I_keep = Finset.univ.filter (fun i : Fin t => ∀ k : Fin (m + 1), ¬ kill i k) := by
              ext i; simp only [I_keep, I_prev, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨h1, h2⟩ k => Fin.lastCases h2 h1 k, fun h => ⟨fun j => h j.castSucc, h (Fin.last m)⟩⟩
            rw [← hkeep_eq, ← Equiv.prod_comp (finSnocBoolEquiv m).symm, Fintype.prod_prod_type, Finset.prod_comm,
              Fintype.prod_bool, mul_comm]
            dsimp only [g_rem]
            congr 1
            · refine Finset.prod_congr rfl (fun ω _ => Finset.prod_congr rfl (fun i _ => congrArg (F i) ?_))
              rw [finSnocBool_sum_eq ω true hs w]; simp only [↓reduceIte]; abel
            · refine Finset.prod_congr rfl (fun ω _ => Finset.prod_congr rfl (fun i _ => congrArg (F i) ?_))
              rw [finSnocBool_sum_eq ω false hs w]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        _ = (∏ k : Fin (m + 1), (1 / ((Finset.univ.filter (· ∈ SubY k)).card : ℝ))) *
              ∑ hs ∈ Fintype.piFinset (fun k : Fin (m + 1) => Finset.univ.filter (· ∈ SubY k)),
                (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
                  ∏ ω : Fin (m + 1) → Bool, ∏ i ∈ Finset.univ.filter (fun i : Fin t => ∀ k : Fin (m + 1), ¬ kill i k),
                    F i (y + ∑ k : Fin (m + 1), if ω k then hs k else 0) := by
            rw [Fin.prod_univ_castSucc, hprod_eq, ← Finset.mul_sum, ← mul_assoc]
            congr 1; rw [← Finset.sum_product']
            refine Finset.sum_bij (fun p _ => Fin.snoc p.1 p.2)
              (fun ⟨hs, w⟩ hp => Fintype.mem_piFinset.mpr (fun k =>
                Fin.lastCases (by simpa using (Finset.mem_product.mp hp).2)
                  (fun j => by simpa using Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).1 j) k))
              (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => Prod.ext (by funext j; simpa using congrFun h j.castSucc)
                (by simpa using congrFun h (Fin.last m)))
              (fun hs hhs => ⟨(fun j => hs j.castSucc, hs (Fin.last m)),
                Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mp hhs j.castSucc),
                  Fintype.mem_piFinset.mp hhs (Fin.last m)⟩,
                by funext k; refine Fin.lastCases (by simp) (fun j => by simp) k⟩)
              (fun _ _ => rfl)

/-- Subgroup average pushforward along an additive homomorphism `φ : A →+ B`. -/
private theorem pushforward_subgroup_avg {A B : Type*} [AddCommGroup A] [Fintype A]
    [AddCommGroup B] [Fintype B] (φ : A →+ B) (S : AddSubgroup A) (ψ : B → ℝ) :
    (1 / ((Finset.univ.filter (· ∈ S)).card : ℝ)) * ∑ a ∈ Finset.univ.filter (· ∈ S), ψ (φ a) =
      (1 / ((Finset.univ.filter (· ∈ S.map φ)).card : ℝ)) * ∑ b ∈ Finset.univ.filter (· ∈ S.map φ), ψ b := by
  have hmaps : ∀ a ∈ Finset.univ.filter (· ∈ S), φ a ∈ Finset.univ.filter (· ∈ S.map φ) := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, (Finset.mem_filter.mp ha).2, rfl⟩⟩
  have hfib_eq : ∀ b ∈ Finset.univ.filter (· ∈ S.map φ),
      ((Finset.univ.filter (· ∈ S)).filter (fun a => φ a = b)).card =
        ((Finset.univ.filter (· ∈ S)).filter (fun a => φ a = 0)).card := fun b hb => by
    obtain ⟨a₀, ha₀S, rfl⟩ := (Finset.mem_filter.mp hb).2
    refine Finset.card_bij (fun a _ => a - a₀)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        S.sub_mem (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 ha₀S⟩,
        by rw [map_sub, (Finset.mem_filter.mp ha).2, sub_self]⟩)
      (fun _ _ _ _ h => sub_left_inj.mp h)
      (fun a ha => ⟨a + a₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        S.add_mem (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2 ha₀S⟩,
        by rw [map_add, (Finset.mem_filter.mp ha).2, zero_add]⟩, add_sub_cancel_right a a₀⟩)
  have hsum_eq : ∀ ψ' : B → ℝ, (∑ a ∈ Finset.univ.filter (· ∈ S), ψ' (φ a)) =
      (((Finset.univ.filter (· ∈ S)).filter (fun a => φ a = 0)).card : ℝ) *
        ∑ b ∈ Finset.univ.filter (· ∈ S.map φ), ψ' b := fun ψ' => by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [Finset.sum_congr rfl (fun a ha => by rw [(Finset.mem_filter.mp ha).2]),
      Finset.sum_const, nsmul_eq_mul, hfib_eq b hb]
  have hcard_eq : ((Finset.univ.filter (· ∈ S)).card : ℝ) =
      (((Finset.univ.filter (· ∈ S)).filter (fun a => φ a = 0)).card : ℝ) *
        ((Finset.univ.filter (· ∈ S.map φ)).card : ℝ) := by
    have h1 : ((Finset.univ.filter (· ∈ S)).card : ℝ) = ∑ _a ∈ Finset.univ.filter (· ∈ S), (1 : ℝ) := by simp
    rw [h1, hsum_eq (fun _ => 1)]; simp
  have hKpos : (0 : ℝ) < (((Finset.univ.filter (· ∈ S)).filter (fun a => φ a = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ 0, S.zero_mem⟩, map_zero φ⟩⟩
  have hMpos : (0 : ℝ) < ((Finset.univ.filter (· ∈ S.map φ)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, (S.map φ).zero_mem⟩⟩
  rw [hsum_eq ψ, hcard_eq]; field_simp [hKpos.ne', hMpos.ne']

/-- Translation invariance of `gowersNormPow`. -/
theorem gowersNormPow_translate {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (f : G → ℝ) (b : G) :
    gowersNormPow k (fun x => f (b + x)) = gowersNormPow k f := by
  unfold gowersNormPow; congr 1
  have hrew : ∀ x : G, (∑ H : Fin k → G, ∏ ω : Fin k → Bool, f (b + (x + ∑ i, if ω i then H i else 0))) =
      ∑ H : Fin k → G, ∏ ω : Fin k → Bool, f ((b + x) + ∑ i, if ω i then H i else 0) := fun x =>
    Finset.sum_congr rfl (fun H _ => Finset.prod_congr rfl (fun ω _ => by rw [add_assoc]))
  simp_rw [hrew]
  exact Equiv.sum_comp (Equiv.addLeft b) (fun z => ∑ H : Fin k → G, ∏ ω : Fin k → Bool, f (z + ∑ i, if ω i then H i else 0))

private theorem pushforward_pi_subgroup_avg {Y G : Type*} [AddCommGroup Y] [Fintype Y]
    [AddCommGroup G] [Fintype G] (lin0 : Y →+ G) (m : ℕ) (Ss : Fin m → AddSubgroup Y) (ψ : (Fin m → G) → ℝ) :
    (∏ k : Fin m, (1 / ((Finset.univ.filter (· ∈ Ss k)).card : ℝ))) *
      ∑ hs ∈ Fintype.piFinset (fun k : Fin m => Finset.univ.filter (· ∈ Ss k)), ψ (fun k => lin0 (hs k)) =
    (∏ k : Fin m, (1 / ((Finset.univ.filter (· ∈ (Ss k).map lin0)).card : ℝ))) *
      ∑ H ∈ Fintype.piFinset (fun k : Fin m => Finset.univ.filter (· ∈ (Ss k).map lin0)), ψ H := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    refine Finset.sum_bij (fun _ _ => Fin.elim0)
      (fun _ _ => Fintype.mem_piFinset.mpr (fun k => Fin.elim0 k))
      (fun _ _ _ _ _ => funext (fun k => Fin.elim0 k))
      (fun H _ => ⟨Fin.elim0, Fintype.mem_piFinset.mpr (fun k => Fin.elim0 k), funext (fun k => Fin.elim0 k)⟩)
      (fun _ _ => congrArg ψ (funext (fun k => Fin.elim0 k)))
  | succ m' ih =>
    rw [Fin.prod_univ_castSucc, piFinset_snoc_sum, mul_assoc, Finset.mul_sum]
    have hlast : ∀ f' ∈ Fintype.piFinset (fun i : Fin m' => Finset.univ.filter (· ∈ Ss i.castSucc)),
        (1 / ((Finset.univ.filter (· ∈ Ss (Fin.last m'))).card : ℝ)) *
          ∑ a ∈ Finset.univ.filter (· ∈ Ss (Fin.last m')), ψ (fun k => lin0 (Fin.snoc (α := fun _ => Y) f' a k)) =
        (1 / ((Finset.univ.filter (· ∈ (Ss (Fin.last m')).map lin0)).card : ℝ)) *
          ∑ b ∈ Finset.univ.filter (· ∈ (Ss (Fin.last m')).map lin0), ψ (Fin.snoc (α := fun _ => G) (fun i => lin0 (f' i)) b) := fun f' _ => by
      have hrew : ∀ a : Y, (fun k : Fin (m' + 1) => lin0 (Fin.snoc (α := fun _ => Y) f' a k)) =
          Fin.snoc (α := fun _ => G) (fun i => lin0 (f' i)) (lin0 a) := fun a => by
        funext k; refine Fin.lastCases (by simp) (fun j => by simp) k
      simp_rw [hrew]; exact pushforward_subgroup_avg lin0 (Ss (Fin.last m')) (fun b => ψ (Fin.snoc (α := fun _ => G) (fun i => lin0 (f' i)) b))
    rw [Finset.sum_congr rfl hlast, ← Finset.mul_sum, ← mul_assoc,
      mul_comm _ (1 / ((Finset.univ.filter (· ∈ (Ss (Fin.last m')).map lin0)).card : ℝ)), mul_assoc]
    rw [ih (fun i => Ss i.castSucc) (fun H' => ∑ b ∈ Finset.univ.filter (· ∈ (Ss (Fin.last m')).map lin0), ψ (Fin.snoc H' b))]
    rw [Fin.prod_univ_castSucc, piFinset_snoc_sum]; ring

private theorem pushforward_cube_avg {Y G : Type*} [AddCommGroup Y] [Fintype Y]
    [AddCommGroup G] [Fintype G] (lin0 : Y →+ G) (m : ℕ) (SubY : Fin m → AddSubgroup Y) (Φ : G → ℝ) :
    (∏ k : Fin m, (1 / ((Finset.univ.filter (· ∈ SubY k)).card : ℝ))) *
      ∑ hs ∈ Fintype.piFinset (fun k : Fin m => Finset.univ.filter (· ∈ SubY k)),
        (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
          ∏ ω : Fin m → Bool, Φ (lin0 (y + ∑ k : Fin m, if ω k then hs k else 0)) =
    (1 / ((Finset.univ.filter (· ∈ (⊤ : AddSubgroup Y).map lin0)).card : ℝ)) *
      (∏ k : Fin m, (1 / ((Finset.univ.filter (· ∈ (SubY k).map lin0)).card : ℝ))) *
        ∑ x ∈ Finset.univ.filter (· ∈ (⊤ : AddSubgroup Y).map lin0),
          ∑ H ∈ Fintype.piFinset (fun k : Fin m => Finset.univ.filter (· ∈ (SubY k).map lin0)),
            ∏ ω : Fin m → Bool, Φ (x + ∑ k : Fin m, if ω k then H k else 0) := by
  have hinner : ∀ hs : Fin m → Y,
      (1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∏ ω : Fin m → Bool, Φ (lin0 (y + ∑ k : Fin m, if ω k then hs k else 0)) =
      (1 / ((Finset.univ.filter (· ∈ (⊤ : AddSubgroup Y).map lin0)).card : ℝ)) *
        ∑ x ∈ Finset.univ.filter (· ∈ (⊤ : AddSubgroup Y).map lin0),
          ∏ ω : Fin m → Bool, Φ (x + ∑ k : Fin m, if ω k then lin0 (hs k) else 0) := fun hs => by
    have htop : (Finset.univ.filter (· ∈ (⊤ : AddSubgroup Y))) = Finset.univ := by ext y; simp
    have h1 := pushforward_subgroup_avg lin0 (⊤ : AddSubgroup Y) (fun x =>
      ∏ ω : Fin m → Bool, Φ (x + ∑ k : Fin m, if ω k then lin0 (hs k) else 0))
    rw [htop, Finset.card_univ] at h1; rw [← h1]; congr 1
    refine Finset.sum_congr rfl (fun y _ => Finset.prod_congr rfl (fun ω _ => congrArg Φ ?_))
    rw [map_add, map_sum]; congr 1; exact Finset.sum_congr rfl (fun k _ => by split_ifs <;> simp)
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← mul_assoc, mul_comm _ (1 / ((Finset.univ.filter (· ∈ (⊤ : AddSubgroup Y).map lin0)).card : ℝ)), mul_assoc]
  rw [Finset.sum_comm, mul_assoc]
  refine congrArg (fun z => (1 / ((Finset.univ.filter (· ∈ (⊤ : AddSubgroup Y).map lin0)).card : ℝ)) * z) ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  exact pushforward_pi_subgroup_avg lin0 m SubY (fun H => ∏ ω : Fin m → Bool, Φ (x + ∑ k : Fin m, if ω k then H k else 0))

private theorem abstract_poly_gvn_bound {Y G : Type*} [AddCommGroup Y] [Fintype Y]
    [AddCommGroup G] [Fintype G] (h2G : ∀ x : G, x + x = 0) {t s : ℕ} (hs : 1 ≤ s) (i0 : Fin t)
    (lin0 : Y →+ G) (SubY : Fin (s + 1) → AddSubgroup Y)
    (kill : Fin t → Fin (s + 1) → Prop)
    (F : Fin t → Y → ℝ) (f0 : G → ℝ) (b0 : G)
    (hF1 : ∀ i y, |F i y| ≤ 1)
    (hinv : ∀ i k y w, kill i k → w ∈ SubY k → F i (y + w) = F i y)
    (hkeep : ∀ i : Fin t, (∀ k : Fin (s + 1), ¬ kill i k) ↔ i = i0)
    (hval : ∀ z : Y, F i0 z = f0 (b0 + lin0 z)) :
    |(1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∏ i : Fin t, F i y| ^ (2 ^ (s + 1)) ≤
      ((orthSubgroup ((⊤ : AddSubgroup Y).map lin0)).card : ℝ) *
        (∏ k : Fin (s + 1), ((orthSubgroup ((SubY k).map lin0)).card : ℝ)) *
          gowersNormPow (s + 1) f0 := by
  have hcs0 := iterative_elim_cs (s + 1) (by omega) SubY kill F hF1 hinv
  have hkeep_eq : ∀ {dec : DecidablePred (fun i : Fin t => ∀ k : Fin (s + 1), ¬ kill i k)},
      @Finset.filter (Fin t) _ dec Finset.univ = {i0} := fun {dec} => by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact hkeep i
  have hcs1 : |(1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∏ i : Fin t, F i y| ^ (2 ^ (s + 1)) ≤
      (∏ k : Fin (s + 1), (1 / ((Finset.univ.filter (· ∈ SubY k)).card : ℝ))) *
        ∑ hs' ∈ Fintype.piFinset (fun k : Fin (s + 1) => Finset.univ.filter (· ∈ SubY k)),
          (1 / (Fintype.card Y : ℝ)) * ∑ y : Y,
            ∏ ω : Fin (s + 1) → Bool, f0 (b0 + lin0 (y + ∑ k : Fin (s + 1), if ω k then hs' k else 0)) :=
    hcs0.trans_eq (congrArg _ (Finset.sum_congr rfl (fun _ _ => congrArg _ (Finset.sum_congr rfl (fun _ _ =>
      Finset.prod_congr rfl (fun _ _ => (Finset.prod_congr hkeep_eq (fun _ _ => rfl)).trans
        (by rw [Finset.prod_singleton, hval])))))))
  have hcs2 := hcs1.trans_eq (pushforward_cube_avg lin0 (s + 1) SubY (fun g => f0 (b0 + g)))
  have hcube := subgroup_cube_avg_le_gowers h2G hs ((⊤ : AddSubgroup Y).map lin0)
    (fun k => (SubY k).map lin0) (fun g => f0 (b0 + g))
  rw [gowersNormPow_translate (s + 1) f0 b0] at hcube
  exact hcs2.trans hcube

/-- **Theorem (Polynomial-Coefficient Generalized von Neumann)**:
for any `s ≥ 1` and polynomial affine system `Ψ` of Cauchy–Schwarz complexity `≤ s`,
`linearConfigAvg Ψ n f` is controlled by `‖f_0‖_{U^{s+1}(V_{n + sysDegShift Ψ})}`. -/
theorem thm_poly_generalized_von_neumann {t d s : ℕ} (hs : 1 ≤ s)
    (Ψ : PolyAffineSystem t d) (hcomp : HasCSComplexityLe Ψ s) :
    ∃ (N0 : ℕ) (K : ℝ), 0 < K ∧ ∀ n ≥ N0, ∀ f : Fin t → (ZMod 2)[X] → ℝ,
      (∀ i x, |f i x| ≤ 1) →
      |linearConfigAvg Ψ n f| ≤
        K * (gowersNormPow (s + 1)
          (fun g : Polynomial.degreeLT (ZMod 2) (n + sysDegShift Ψ) =>
            f ⟨0, hcomp.choose⟩ (Polynomial.X ^ (n + sysDegShift Ψ) + g.1))) ^
          ((1 : ℝ) / (2 ^ (s + 1) : ℝ)) := by
  have h0 : 0 < t := hcomp.choose
  obtain ⟨v, hv_nz, hv_kill⟩ := hcomp.choose_spec
  set Dmax : ℕ := Finset.univ.sup (fun p : Fin (s + 1) × Fin d => (v p.1 p.2).natDegree)
  set N0 : ℕ := Dmax + 1
  set idxBound : ℝ := ((2 : ℝ) ^ (sysDegShift Ψ + Dmax)) ^ (s + 2)
  have hidx_pos : 0 < idxBound := by positivity
  refine ⟨N0, idxBound ^ ((1 : ℝ) / (2 ^ (s + 1) : ℝ)), Real.rpow_pos_of_pos hidx_pos _,
    fun n hn f hf1 => ?_⟩
  set N := n + sysDegShift Ψ
  set G := Polynomial.degreeLT (ZMod 2) N
  set Y := Fin d → Polynomial.degreeLT (ZMod 2) n
  have hYcard : (Fintype.card Y : ℝ) = ((2 : ℝ) ^ n) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Char2Chowla.Part16.card_degreeLT_zmod2]; push_cast; rfl
  have hGcard : (Fintype.card G : ℝ) = (2 : ℝ) ^ N := by exact_mod_cast Char2Chowla.Part16.card_degreeLT_zmod2 N
  have hmul_mem : ∀ (k : Fin (s + 1)) (h : Polynomial.degreeLT (ZMod 2) (n - Dmax)) (j : Fin d),
      h.1 * v k j ∈ Polynomial.degreeLT (ZMod 2) n := fun k h j => by
    rw [Polynomial.mem_degreeLT]; by_cases h0' : h.1 * v k j = 0
    · rw [h0', Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hh0 := left_ne_zero_of_mul h0'; have hv0 := right_ne_zero_of_mul h0'
      have hh_lt : h.1.natDegree < n - Dmax := by
        have := Polynomial.mem_degreeLT.mp h.2; rw [Polynomial.degree_eq_natDegree hh0] at this
        exact WithBot.coe_lt_coe.mp this
      have hv_le : (v k j).natDegree ≤ Dmax :=
        Finset.le_sup (f := fun p : Fin (s + 1) × Fin d => (v p.1 p.2).natDegree) (Finset.mem_univ (k, j))
      rw [Polynomial.degree_eq_natDegree h0', Polynomial.natDegree_mul hh0 hv0]
      exact_mod_cast (show h.1.natDegree + (v k j).natDegree < n by dsimp only [Dmax, N0] at *; omega)
  let dirHom : Fin (s + 1) → Polynomial.degreeLT (ZMod 2) (n - Dmax) →+ Y := fun k =>
    { toFun := fun h j => ⟨h.1 * v k j, hmul_mem k h j⟩,
      map_zero' := by funext j; apply Subtype.ext; change (0 : (ZMod 2)[X]) * v k j = 0; simp,
      map_add' := fun a b => by funext j; apply Subtype.ext; change (a.1 + b.1) * v k j = a.1 * v k j + b.1 * v k j; ring }
  let SubY : Fin (s + 1) → AddSubgroup Y := fun k => (dirHom k).range
  let lin0 : Y →+ G :=
    { toFun := fun y => ⟨evalLinPart Ψ ⟨0, h0⟩ y, evalLinPart_mem_degreeLT Ψ n ⟨0, h0⟩ y⟩,
      map_zero' := by apply Subtype.ext; change ∑ j : Fin d, Ψ.coeff ⟨0, h0⟩ j * (0 : (ZMod 2)[X]) = 0; simp,
      map_add' := fun y₁ y₂ => by
        apply Subtype.ext
        change ∑ j : Fin d, Ψ.coeff ⟨0, h0⟩ j * ((y₁ j).1 + (y₂ j).1) =
          (∑ j : Fin d, Ψ.coeff ⟨0, h0⟩ j * (y₁ j).1) + (∑ j : Fin d, Ψ.coeff ⟨0, h0⟩ j * (y₂ j).1)
        simp only [mul_add, Finset.sum_add_distrib] }
  let f0 : G → ℝ := fun g => f ⟨0, h0⟩ (Polynomial.X ^ N + g.1)
  let b0 : G := ⟨Ψ.bias ⟨0, h0⟩, by
    rw [Polynomial.mem_degreeLT]; refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    exact_mod_cast (show (Ψ.bias ⟨0, h0⟩).natDegree < N by
      have : (Ψ.bias ⟨0, h0⟩).natDegree ≤ Finset.univ.sup (fun i' : Fin t => (Ψ.bias i').natDegree) :=
        Finset.le_sup (f := fun i' : Fin t => (Ψ.bias i').natDegree) (Finset.mem_univ (⟨0, h0⟩ : Fin t))
      dsimp only [N, sysDegShift]; omega)⟩
  have hcs_bound := abstract_poly_gvn_bound (degreeLT_add_self N) hs (⟨0, h0⟩ : Fin t) lin0 SubY
    (fun i k => (∑ j : Fin d, Ψ.coeff i j * v k j) = 0)
    (fun i y => f i (evalForm Ψ n i y)) f0 b0 (fun i y => hf1 i _)
    (fun i k y w hk hw => by
      obtain ⟨h, rfl⟩ := hw; congr 1; unfold evalForm evalLinPart
      have hsum : (∑ j : Fin d, Ψ.coeff i j * ((y + dirHom k h) j).1) =
          (∑ j : Fin d, Ψ.coeff i j * (y j).1) + h.1 * ∑ j : Fin d, Ψ.coeff i j * v k j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by
          change Ψ.coeff i j * ((y j).1 + h.1 * v k j) = Ψ.coeff i j * (y j).1 + h.1 * (Ψ.coeff i j * v k j); ring)
      rw [hsum, hk, mul_zero, add_zero])
    (fun i => ⟨fun hall => by by_contra hne; obtain ⟨k, hk⟩ := hv_kill i (fun h => hne (Fin.ext h)); exact hall k hk,
      by rintro rfl k; exact hv_nz k⟩)
    (fun z => by
      dsimp only [f0, evalForm]; congr 1
      change Polynomial.X ^ N + Ψ.bias ⟨0, h0⟩ + evalLinPart Ψ ⟨0, h0⟩ z =
        Polynomial.X ^ N + (Ψ.bias ⟨0, h0⟩ + evalLinPart Ψ ⟨0, h0⟩ z); ring)
  have havg_eq : (1 / (Fintype.card Y : ℝ)) * ∑ y : Y, ∏ i : Fin t, f i (evalForm Ψ n i y) =
      linearConfigAvg Ψ n f := by unfold linearConfigAvg; rw [hYcard]
  rw [havg_eq] at hcs_bound
  -- Bound the index product `|Wbase^⊥| * ∏_k |W_k^⊥| ≤ idxBound`!
  have hcard_W : ∀ k : Fin (s + 1), ((Finset.univ.filter (· ∈ (SubY k).map lin0)).card : ℝ) = (2 : ℝ) ^ (n - Dmax) := fun k => by
    have hlin_dir : ∀ h : Polynomial.degreeLT (ZMod 2) (n - Dmax),
        (lin0 (dirHom k h)).1 = h.1 * ∑ j : Fin d, Ψ.coeff ⟨0, h0⟩ j * v k j := fun h => by
      simp only [lin0, dirHom, evalLinPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have himg : Finset.univ.filter (· ∈ (SubY k).map lin0) =
        (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (n - Dmax))).image (fun h => lin0 (dirHom k h)) := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, SubY,
        AddSubgroup.mem_map, AddMonoidHom.mem_range]
      exact ⟨fun ⟨_, ⟨h, rfl⟩, hg⟩ => ⟨h, hg⟩, fun ⟨h, hg⟩ => ⟨dirHom k h, ⟨h, rfl⟩, hg⟩⟩
    rw [himg, Finset.card_image_of_injective]
    · rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]; push_cast; rfl
    · intro h₁ h₂ heq; have hv := congrArg Subtype.val heq; rw [hlin_dir h₁, hlin_dir h₂] at hv
      exact Subtype.ext (mul_right_cancel₀ (hv_nz k) hv)
  have h2N : (2 : ℝ) ^ N = (2 : ℝ) ^ (sysDegShift Ψ + Dmax) * (2 : ℝ) ^ (n - Dmax) := by
    rw [← pow_add]; congr 1; dsimp only [N, N0] at *; omega
  have horth_W : ∀ k : Fin (s + 1), ((orthSubgroup ((SubY k).map lin0)).card : ℝ) = (2 : ℝ) ^ (sysDegShift Ψ + Dmax) := fun k => by
    have h1 := (subgroup_avg_fourier (degreeLT_add_self N) ((SubY k).map lin0) (fun _ => 0)).1
    rw [hcard_W k, hGcard, h2N] at h1
    exact mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (n - Dmax) ≠ 0) h1
  have horth_base : ((orthSubgroup ((⊤ : AddSubgroup Y).map lin0)).card : ℝ) ≤ (2 : ℝ) ^ (sysDegShift Ψ + Dmax) := by
    have h1 := (subgroup_avg_fourier (degreeLT_add_self N) ((⊤ : AddSubgroup Y).map lin0) (fun _ => 0)).1
    have hle : (2 : ℝ) ^ (n - Dmax) ≤ ((Finset.univ.filter (· ∈ (⊤ : AddSubgroup Y).map lin0)).card : ℝ) := by
      rw [← hcard_W ⟨0, Nat.zero_lt_succ s⟩]
      exact_mod_cast Finset.card_le_card (fun g hg => by
        obtain ⟨y, _, rfl⟩ := (Finset.mem_filter.mp hg).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, trivial, rfl⟩⟩)
    rw [hGcard, h2N] at h1
    exact le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)).trans_eq h1) (by positivity)
  have hidx_le : ((orthSubgroup ((⊤ : AddSubgroup Y).map lin0)).card : ℝ) *
      (∏ k : Fin (s + 1), ((orthSubgroup ((SubY k).map lin0)).card : ℝ)) ≤ idxBound := by
    simp_rw [horth_W, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : idxBound = (2 : ℝ) ^ (sysDegShift Ψ + Dmax) * ((2 : ℝ) ^ (sysDegShift Ψ + Dmax)) ^ (s + 1) := by
      dsimp only [idxBound]; rw [show s + 2 = 1 + (s + 1) by ring, pow_add, pow_one]
    rw [hpow]; exact mul_le_mul_of_nonneg_right horth_base (pow_nonneg (by positivity) _)
  have hgnn := gowersNormPow_nonneg (s + 1) (by omega) f0
  have hroot := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) (hcs_bound.trans (mul_le_mul_of_nonneg_right hidx_le hgnn))
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ (s + 1) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_pow, Nat.cast_ofNat,
    mul_one_div_cancel (by positivity : (2 : ℝ) ^ (s + 1) ≠ 0), Real.rpow_one, Real.mul_rpow hidx_pos.le hgnn] at hroot
  exact hroot

/-- **Corollary**: Unconditional `O_Ψ(n^{-2^{-s}})` cancellation for ALL complexity-`s`
polynomial-coefficient linear configurations of Möbius `μ` over `(ZMod 2)[X]`. -/
theorem cor_mu_finite_complexity_configs {t d s : ℕ} (hs : 1 ≤ s)
    (Ψ : PolyAffineSystem t d) (hcomp : HasCSComplexityLe Ψ s) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤
        C * (n : ℝ) ^ (-((1 : ℝ) / (2 ^ s : ℝ))) := by
  obtain ⟨N0, K, hKpos, hGvN⟩ := thm_poly_generalized_von_neumann hs Ψ hcomp
  obtain ⟨Cμ, hCμ_pos, hCμ⟩ := thm_mu_gowers_us_uniformity (s + 1) (by omega)
  set C : ℝ := K * Cμ + ((max N0 1 : ℕ) : ℝ)
  refine ⟨C, by positivity, fun n hn1 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  by_cases hsmall : n < N0
  · have htriv : |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤ 1 := by
      unfold linearConfigAvg; rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ (1 / ((2 : ℝ) ^ n) ^ d) * ∑ _y : Fin d → Polynomial.degreeLT (ZMod 2) n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => by
              exact abs_finset_prod_le_one_r Finset.univ _
                (fun i _ => by dsimp only; exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one _)))) (by positivity)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Char2Chowla.Part16.card_degreeLT_zmod2, nsmul_eq_mul, mul_one]
            push_cast; field_simp
    refine htriv.trans ?_
    have hpow_ge : (n : ℝ) ^ (-((1 : ℝ) / (2 ^ s : ℝ))) ≥ (n : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by
        have h2s : (1 : ℝ) ≤ (2 : ℝ) ^ s := one_le_pow₀ (by norm_num)
        have hle1 : (1 : ℝ) / (2 : ℝ) ^ s ≤ 1 := div_le_one_of_le₀ h2s (by positivity)
        linarith)
    have h1 : (1 : ℝ) ≤ ((max N0 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hn_pos]
      exact_mod_cast le_trans (le_of_lt hsmall) (le_max_left N0 1)
    have h2 : ((max N0 1 : ℕ) : ℝ) * (n : ℝ) ^ (-1 : ℝ) ≤ C * (n : ℝ) ^ (-((1 : ℝ) / (2 ^ s : ℝ))) :=
      mul_le_mul (by dsimp only [C]; linarith [mul_pos hKpos hCμ_pos]) hpow_ge (by positivity) (by positivity)
    exact h1.trans h2
  · push Not at hsmall
    have h1 := hGvN n hsmall (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))
      (fun _ x => by exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one x)
    have h2 := hCμ (n + sysDegShift Ψ) (by omega)
    have hmu_eq : (fun g : Polynomial.degreeLT (ZMod 2) (n + sysDegShift Ψ) =>
        (Char2Chowla.Part5.muZMod2 (Polynomial.X ^ (n + sysDegShift Ψ) + g.1) : ℝ)) =
        muOnVn (n + sysDegShift Ψ) := rfl
    rw [hmu_eq] at h1
    have hmono : ((n + sysDegShift Ψ : ℕ) : ℝ) ^ (-((1 : ℝ) / (2 ^ s : ℝ))) ≤
        (n : ℝ) ^ (-((1 : ℝ) / (2 ^ s : ℝ))) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_add_right n (sysDegShift Ψ)) (by positivity))
    calc _ ≤ K * (Cμ * ((n + sysDegShift Ψ : ℕ) : ℝ) ^ (-((1 : ℝ) / (2 ^ ((s + 1) - 1) : ℝ)))) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hKpos.le)
      _ = (K * Cμ) * ((n + sysDegShift Ψ : ℕ) : ℝ) ^ (-((1 : ℝ) / (2 ^ s : ℝ))) := by simp [mul_assoc]
      _ ≤ (K * Cμ) * (n : ℝ) ^ (-((1 : ℝ) / (2 ^ s : ℝ))) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ C * (n : ℝ) ^ (-((1 : ℝ) / (2 ^ s : ℝ))) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [show (0 : ℝ) ≤ ((max N0 1 : ℕ) : ℝ) by positivity])
            (by positivity)

end Char2Chowla.Part25d3
