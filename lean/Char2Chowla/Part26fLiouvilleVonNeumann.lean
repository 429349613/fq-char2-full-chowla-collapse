/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26aLiouvilleSquareDivisors
import Char2Chowla.Part26eLiouvilleANF
import Char2Chowla.Part25d3PolyGenVonNeumann

/-! # Liouville configurations bounded by the Liouville Gowers norm -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part25d3 (HasCSComplexityLe linearConfigAvg sysDegShift)
open Char2Chowla.Part25d1 (gowersNormPow walshHat walshSign walshLinfty u2_parseval_linfty_bound)

local notation "A₂" => (ZMod 2)[X]
private noncomputable abbrev CoeffSpace (n : ℕ) := Polynomial.degreeLT (ZMod 2) n

/-- Translate the monic degree-`n` space to an additive coefficient space. -/
noncomputable def lambdaOnVn (n : ℕ) (g : Polynomial.degreeLT (ZMod 2) n) : ℝ :=
  (lambdaZMod2 (X ^ n + g.1) : ℝ)

private noncomputable def coeffProjection (n : ℕ) : A₂ →+ CoeffSpace n where
  toFun F := ⟨F %ₘ X ^ n, by
    rw [Polynomial.mem_degreeLT, ← Polynomial.degree_X_pow (R := ZMod 2)]
    exact Polynomial.degree_modByMonic_lt F (Polynomial.monic_X_pow (R := ZMod 2) n)⟩
  map_zero' := Subtype.ext (by simp)
  map_add' F G := Subtype.ext (Polynomial.add_modByMonic F G)

private theorem coeffProjection_monic_add {n : ℕ} (g : CoeffSpace n) :
    coeffProjection n (X ^ n + g.1) = g := by
  apply Subtype.ext
  change (X ^ n + g.1) %ₘ X ^ n = g.1
  have h0 : (X ^ n : A₂) %ₘ X ^ n = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow n)).mpr dvd_rfl
  have hg : g.1 %ₘ X ^ n = g.1 :=
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow n)).mpr
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp g.2)
  rw [Polynomial.add_modByMonic, h0, hg, zero_add]

private theorem lambda_walshHat_eq (n : ℕ) (γ : CoeffSpace n →+ ZMod 2) :
    walshHat (lambdaOnVn n) γ = (1 / (2 : ℝ) ^ n) *
      ∑ F : Char2Chowla.Part16.MonicDeg n,
        Char2Chowla.Part25b2.boolPhase (γ.comp (coeffProjection n)) F.1 *
          (lambdaZMod2 F.1 : ℝ) := by
  unfold walshHat
  rw [Char2Chowla.Part16.card_degreeLT_zmod2, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  refine Fintype.sum_equiv (Char2Chowla.Part5.monicEquiv n).symm _ _ ?_
  intro g
  change walshSign (γ g) * (lambdaZMod2 (X ^ n + g.1) : ℝ) =
    Char2Chowla.Part25b2.boolPhase (γ.comp (coeffProjection n)) (X ^ n + g.1) *
      (lambdaZMod2 (X ^ n + g.1) : ℝ)
  simp only [Char2Chowla.Part25b2.boolPhase, Char2Chowla.Part25b2A.boolPhase, walshSign,
    AddMonoidHom.comp_apply, coeffProjection_monic_add]

/-- The fourth power of the (U²) norm is (O((n+1)^{-2})). -/
theorem thm_liouville_gowers_u2 :
    ∃ C > 0, ∀ n : ℕ, gowersNormPow 2 (lambdaOnVn n) ≤ C / ((n : ℝ) + 1) ^ 2 := by
  obtain ⟨C, hC, hw⟩ := cor_liouville_walsh_linfty
  refine ⟨C ^ 2, by positivity, fun n => ?_⟩
  have hhat : walshLinfty (lambdaOnVn n) ≤ C / ((n : ℝ) + 1) := by
    unfold walshLinfty
    refine Finset.sup'_le _ _ (fun γ _ => ?_)
    rw [lambda_walshHat_eq, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 : ℝ) ^ n)]
    refine (mul_le_mul_of_nonneg_left (hw n (γ.comp (coeffProjection n))) (by positivity)).trans_eq ?_
    field_simp
  have hmean : (1 / (Fintype.card (CoeffSpace n) : ℝ)) *
      ∑ x : CoeffSpace n, lambdaOnVn n x ^ 2 ≤ 1 := by
    calc
      _ ≤ (1 / (Fintype.card (CoeffSpace n) : ℝ)) * ∑ _ : CoeffSpace n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun x _ => ?_
        have h : |lambdaOnVn n x| ≤ 1 := by
          unfold lambdaOnVn
          exact_mod_cast abs_lambda_le_one (X ^ n + x.1)
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        field_simp
  have hz (x : CoeffSpace n) : x + x = 0 :=
    Subtype.ext (CharTwo.add_self_eq_zero x.1)
  calc
    _ ≤ (walshLinfty (lambdaOnVn n)) ^ 2 *
        ((1 / (Fintype.card (CoeffSpace n) : ℝ)) * ∑ x : CoeffSpace n, lambdaOnVn n x ^ 2) :=
      u2_parseval_linfty_bound hz _
    _ ≤ (walshLinfty (lambdaOnVn n)) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hmean (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_one, ← div_pow]
      exact pow_le_pow_left₀ (Char2Chowla.Part25d1.walshLinfty_nonneg _) hhat 2

/-- The polynomial-coefficient generalized von Neumann inequality for
the Liouville configuration average, with a Liouville uniformity norm. -/
theorem thm_liouville_poly_generalized_von_neumann {t d s : ℕ} (hs : 1 ≤ s)
    (Ψ : Char2Chowla.Part25d3.PolyAffineSystem t d) (hcomp : HasCSComplexityLe Ψ s) :
    ∃ (N₀ : ℕ) (K : ℝ), 0 < K ∧ ∀ n ≥ N₀,
      |linearConfigAvg Ψ n (fun _ x => (lambdaZMod2 x : ℝ))| ≤
        K * (gowersNormPow (s + 1) (lambdaOnVn (n + sysDegShift Ψ))) ^
          ((1 : ℝ) / (2 ^ (s + 1) : ℝ)) := by
  obtain ⟨N₀, K, hK, h⟩ :=
    Char2Chowla.Part25d3.thm_poly_generalized_von_neumann hs Ψ hcomp
  refine ⟨N₀, K, hK, fun n hn => ?_⟩
  have hb : ∀ (i : Fin t) (x : A₂), |(lambdaZMod2 x : ℝ)| ≤ 1 := fun _ x => by
    rw [← Int.cast_abs]
    exact_mod_cast abs_lambda_le_one x
  exact h n hn (fun _ x => (lambdaZMod2 x : ℝ)) hb

end Char2Chowla.Part26
