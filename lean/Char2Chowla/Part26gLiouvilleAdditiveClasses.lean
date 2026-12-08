/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26eLiouvilleANF
import Char2Chowla.Part25d1GowersNormAndParsevalLift
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Pointwise one-point cancellation on additive classes -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part25d1 (walshSign walshSign_add card_dual_eq_card)
open Char2Chowla.Part16 (MonicDeg)
open scoped Classical

local notation "A₂" => (ZMod 2)[X]

private theorem dual_sign_sum {G : Type} [AddCommGroup G] [Fintype G]
    [DecidableEq G] [Module (ZMod 2) G] (x : G) :
    (∑ γ : G →+ ZMod 2, walshSign (γ x)) =
      if x = 0 then (Fintype.card (G →+ ZMod 2) : ℝ) else 0 := by
  by_cases hx : x = 0
  · simp [hx, walshSign]
  · obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hx
    let γ₀ : G →+ ZMod 2 := f.toAddMonoidHom
    have hγ₀ : γ₀ x = 1 := hf
    have hsum : (∑ γ : G →+ ZMod 2, walshSign (γ x)) =
        ∑ γ : G →+ ZMod 2, walshSign ((γ + γ₀) x) :=
      (Equiv.sum_comp (Equiv.addRight γ₀) (fun γ : G →+ ZMod 2 => walshSign (γ x))).symm
    have hneg : (∑ γ : G →+ ZMod 2, walshSign ((γ + γ₀) x)) =
        -(∑ γ : G →+ ZMod 2, walshSign (γ x)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun γ _ => by
        rw [AddMonoidHom.add_apply, walshSign_add, hγ₀]
        simp [walshSign])
    rw [ite_eq_right hx]
    linarith

/-- A fixed additive constraint costs at most its index in the class-normalized
one-point Liouville estimate. The displayed sum uses the full-space normalization. -/
theorem thm_liouville_additive_class :
    ∃ C > 0, ∀ n : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
      [Module (ZMod 2) G],
      (∀ x : G, x + x = 0) → ∀ (q : A₂ →+ G) (a : G),
      |∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => q F.1 = a),
        (lambdaZMod2 F.1 : ℝ)| ≤ C * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
  classical
  obtain ⟨C, hC, hbound⟩ := cor_liouville_walsh_linfty
  refine ⟨C, hC, fun n G _ _ _ _ hG q a => ?_⟩
  let N : ℝ := Fintype.card G
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨(0 : G)⟩
  have hweight (x : A₂) :
      (if q x = a then (lambdaZMod2 x : ℝ) else 0) =
      (1 / N) * ∑ γ : G →+ ZMod 2, walshSign (γ (q x - a)) * (lambdaZMod2 x : ℝ) := by
    rw [← Finset.sum_mul, dual_sign_sum, card_dual_eq_card hG]
    simp only [sub_eq_zero]
    split_ifs
    · change _ = (1 / N) * (N * _)
      field_simp
    · simp
  have hfactor (γ : G →+ ZMod 2) (x : A₂) :
      walshSign (γ (q x - a)) * (lambdaZMod2 x : ℝ) =
        walshSign (γ (-a)) *
          (Char2Chowla.Part25b2.boolPhase (γ.comp q) x * (lambdaZMod2 x : ℝ)) := by
    rw [sub_eq_add_neg, map_add, walshSign_add]
    change walshSign (γ (q x)) * walshSign (γ (-a)) * (lambdaZMod2 x : ℝ) =
      walshSign (γ (-a)) * (walshSign (γ (q x)) * (lambdaZMod2 x : ℝ))
    ring
  rw [Finset.sum_filter]
  simp_rw [hweight, ← Finset.mul_sum, abs_mul, abs_of_pos (one_div_pos.mpr hN), hfactor]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ (1 / N) * ∑ γ : G →+ ZMod 2,
        |walshSign (γ (-a)) *
          ∑ F : MonicDeg n, Char2Chowla.Part25b2.boolPhase (γ.comp q) F.1 *
            (lambdaZMod2 F.1 : ℝ)| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / N) * ∑ _ : G →+ ZMod 2, C * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine Finset.sum_le_sum fun γ _ => ?_
      have hsign : |walshSign (γ (-a))| = 1 :=
        Char2Chowla.Part25b2A.abs_boolPhase γ (-a)
      rw [abs_mul, hsign, one_mul]
      exact hbound n (γ.comp q)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_dual_eq_card hG]
      change (1 / N) * (N * _) = _
      field_simp

/-- Pointwise Liouville cancellation in each fixed polynomial progression. -/
theorem thm_liouville_pointwise_ap :
    ∃ C > 0, ∀ n : ℕ, ∀ Q : A₂, Q.Monic → ∀ a : A₂,
      |∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ F.1 - a),
        (lambdaZMod2 F.1 : ℝ)| ≤ C * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
  classical
  obtain ⟨C, hC, hclass⟩ := thm_liouville_additive_class
  refine ⟨C, hC, fun n Q hQ a => ?_⟩
  let V := Polynomial.degreeLT (ZMod 2) Q.natDegree
  let q : A₂ →+ V :=
    { toFun := fun F => ⟨F %ₘ Q, by
        rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hQ.ne_zero]
        exact Polynomial.degree_modByMonic_lt F hQ⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun F G => Subtype.ext (Polynomial.add_modByMonic F G) }
  have hV (x : V) : x + x = 0 := Subtype.ext (CharTwo.add_self_eq_zero x.1)
  have hreindex : (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q ∣ F.1 - a) =
      (Finset.univ : Finset (MonicDeg n)).filter (fun F => q F.1 = q a) := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← sub_eq_zero, ← map_sub]
    change Q ∣ F.1 - a ↔ (⟨(F.1 - a) %ₘ Q, _⟩ : V) = 0
    rw [Subtype.ext_iff]
    exact (Polynomial.modByMonic_eq_zero_iff_dvd hQ).symm
  rw [hreindex]
  exact hclass n hV q (q a)

end Char2Chowla.Part26
