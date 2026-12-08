/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26cLiouvilleWeightedIdentity
import Char2Chowla.Part25b3GeneralANFSarnak

/-! # One-point bounded-ANF and Walsh cancellation for Liouville -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part25b1 (ANFDegreeLe anf_comp_addHom anf_mono anf_const anf_addHom)
open Char2Chowla.Part25b2 (boolPhase abs_twistedAvg_le_fibreMaxPhaseL1)
open Char2Chowla.Part25b2A (abs_boolPhase)
open Char2Chowla.Part5 (muZMod2)
open Char2Chowla.Part16 (MonicDeg)

local notation "A₂" => (ZMod 2)[X]

/-- Multiplication by a fixed square is linear over `ZMod 2`. -/
private noncomputable def mulSquareHom (g : A₂) : A₂ →+ A₂ where
  toFun x := g ^ 2 * x
  map_zero' := by simp
  map_add' x y := by simp only [mul_add]

theorem anf_square_pullback {D : ℕ} {Φ : A₂ → ZMod 2}
    (hΦ : ANFDegreeLe D Φ) (g : A₂) : ANFDegreeLe D (fun x => Φ (g ^ 2 * x)) :=
  anf_comp_addHom (mulSquareHom g) hΦ

/-- The one-point Liouville average against a degree-`D` Boolean phase is
`O(2^D / (n+1))`, with a constant independent of the phase. -/
theorem thm_liouville_sarnak_bounded_anf :
    ∃ C > 0, ∀ n D : ℕ, 1 ≤ D → ∀ Φ : A₂ → ZMod 2, ANFDegreeLe D Φ →
      |∑ F : MonicDeg n, boolPhase Φ F.1 * (lambdaZMod2 F.1 : ℝ)| ≤
        C * (2 : ℝ) ^ D * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
  let h : Fin 1 → A₂ := fun _ => 0
  obtain ⟨C, hC, hmu⟩ := Char2Chowla.Part25b3.thm_sarnak_bounded_anf_disjointness
    1 le_rfl h (fun i j _ => Subsingleton.elim i j)
  refine ⟨6 * (2 * C + 1), by positivity, fun n D hD Φ hΦ => ?_⟩
  refine (weighted_lambda_reciprocal_transfer (C := (2 * C + 1) * (2 : ℝ) ^ D)
    (by positivity) (boolPhase Φ) ?_ n).trans_eq (by ring)
  intro k m E
  let Ψ : A₂ → ZMod 2 := fun x => Φ (E.1 ^ 2 * x)
  change |∑ Q : MonicDeg m, boolPhase Ψ Q.1 * (muZMod2 Q.1 : ℝ)| ≤ _
  by_cases hm : 1 ≤ m
  · have hb := (abs_twistedAvg_le_fibreMaxPhaseL1 h m D Ψ
      (anf_square_pullback hΦ E.1)).trans (hmu m D hm hD)
    simp only [h, Fin.prod_univ_one, add_zero, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 : ℝ) ^ m)] at hb
    have hb' : |∑ Q : MonicDeg m, boolPhase Ψ Q.1 * (muZMod2 Q.1 : ℝ)| ≤
        (C * (2 : ℝ) ^ D / (m : ℝ)) * (2 : ℝ) ^ m := by
      have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
      calc
        |∑ x : MonicDeg m, boolPhase Ψ x.1 * (muZMod2 x.1 : ℝ)| =
            1 / (2 : ℝ) ^ m * |∑ x : MonicDeg m, boolPhase Ψ x.1 * (muZMod2 x.1 : ℝ)| *
              (2 : ℝ) ^ m := by field_simp
        _ ≤ C * (2 : ℝ) ^ D / (m : ℝ) * (2 : ℝ) ^ m :=
            mul_le_mul_of_nonneg_right hb (by positivity)
        _ = (C * (2 : ℝ) ^ D / (m : ℝ)) * (2 : ℝ) ^ m := by ring
    have hm' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    refine hb'.trans ?_
    calc
      _ = (C * (2 : ℝ) ^ D * (2 : ℝ) ^ m) / (m : ℝ) := by ring
      _ ≤ (2 * C * (2 : ℝ) ^ D * (2 : ℝ) ^ m) / ((m : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hn : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hn (show 0 ≤ C * 2 ^ D * 2 ^ m by positivity)]
      _ ≤ _ := by
        gcongr
        linarith
  · have hm' : m = 0 := by omega
    subst m
    have hsum : |∑ Q : MonicDeg 0, boolPhase Ψ Q.1 * (muZMod2 Q.1 : ℝ)| ≤ 1 := by
      calc
        _ ≤ ∑ Q : MonicDeg 0, |boolPhase Ψ Q.1 * (muZMod2 Q.1 : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : MonicDeg 0, (1 : ℝ) := by
          refine Finset.sum_le_sum fun Q _ => ?_
          rw [abs_mul, abs_boolPhase, one_mul]
          exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one Q.1
        _ = 1 := by simp [Char2Chowla.Part5.card_monic_deg_zmod2]
    refine hsum.trans ?_
    simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, div_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))

/-- The one-point bound is uniform in the Walsh frequency. -/
theorem cor_liouville_walsh_linfty :
    ∃ C > 0, ∀ n : ℕ, ∀ γ : A₂ →+ ZMod 2,
      |∑ F : MonicDeg n, boolPhase γ F.1 * (lambdaZMod2 F.1 : ℝ)| ≤
        C * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
  obtain ⟨C, hC, hh⟩ := thm_liouville_sarnak_bounded_anf
  exact ⟨2 * C, by positivity, fun n γ => by
    simpa only [pow_one, mul_comm C 2] using hh n 1 le_rfl γ (anf_addHom γ)⟩

/-- One-point Liouville cancellation over the full monic space. -/
theorem thm_one_point_liouville_chowla_corr :
    ∃ C > 0, ∀ n : ℕ, |∑ F : MonicDeg n, (lambdaZMod2 F.1 : ℝ)| ≤
      C * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
  obtain ⟨C, hC, hh⟩ := thm_liouville_sarnak_bounded_anf
  exact ⟨2 * C, by positivity, fun n => by
    simpa [boolPhase, Char2Chowla.Part25b2A.boolPhase, mul_comm C 2] using
      hh n 1 le_rfl (fun _ => 0) (anf_mono (Nat.zero_le 1) (anf_const 0))⟩

end Char2Chowla.Part26
