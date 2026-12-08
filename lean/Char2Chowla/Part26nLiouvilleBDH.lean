/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part25c3UniformShiftAndBDH
import Char2Chowla.Part26fLiouvilleVonNeumann

/-! # Barban–Davenport–Halberstam variance of the Liouville function: exact expansion -/

namespace Char2Chowla.Part26

open Polynomial Finset
open Char2Chowla.Part16 (MonicDeg)
open Char2Chowla.Part5 (card_monic_deg_zmod2)
open Char2Chowla.Part25c3 (monicDivisorCount)
open Char2Chowla.Part25d1 (gowersNormPow)
open scoped Classical

local notation "A₂" => (ZMod 2)[X]

/-- Mean square `E_{F ∈ M_n}[λ(F)²]`. -/
noncomputable def lambdaMeanSq (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, ((lambdaZMod2 F.1 : ℝ)) ^ 2

/-- Shift autocorrelation `C_λ(H) = 2^{-n} ∑_{F ∈ M_n} λ(F) λ(F + H)`. -/
noncomputable def lambdaShiftCorr (n : ℕ) (H : A₂) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, (lambdaZMod2 F.1 : ℝ) * (lambdaZMod2 (F.1 + H) : ℝ)

/-- Barban–Davenport–Halberstam variance of the Liouville function at level `D`:
`V_BDH(n, D) = 2^{-2n} ∑_{Q ∈ M_D} ∑_{a ∈ V_D} (∑_{F ∈ M_n, Q ∣ F - a} λ(F))²`. -/
noncomputable def lambdaBdhVariance (n D : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (2 * n)) * ∑ Q : MonicDeg D, ∑ a : Polynomial.degreeLT (ZMod 2) D,
    (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
      (lambdaZMod2 F.1 : ℝ)) ^ 2

/-- **Exact BDH variance expansion for the Liouville function**:
`V_BDH(n, D) = 2^{D - n} E[λ²] + 2^{-n} ∑_{H ∈ V_n \ {0}} τ_D(H) C_λ(H)`. -/
theorem lambda_bdh_variance_exact_identity (n D : ℕ) (hD : D ≤ n) :
    lambdaBdhVariance n D =
      (2 : ℝ) ^ ((D : ℤ) - n) * lambdaMeanSq n +
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val |>.erase 0,
        (monicDivisorCount D H : ℝ) * lambdaShiftCorr n H := by
  let f : A₂ → ℝ := fun F => (lambdaZMod2 F : ℝ)
  have _ := hD
  have hQ_inner : ∀ Q : MonicDeg D,
      (∑ a : Polynomial.degreeLT (ZMod 2) D,
        (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), f F.1) ^ 2) =
      ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 + F₂.1) then f F₁.1 * f F₂.1 else 0 := fun Q => by
    have hsq : ∀ a : Polynomial.degreeLT (ZMod 2) D,
        (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), f F.1) ^ 2 =
        ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 - a.1) ∧ Q.1 ∣ (F₂.1 - a.1) then f F₁.1 * f F₂.1 else 0 := fun a => by
      rw [sq, Finset.sum_mul]
      calc _ = ∑ F₁ ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
              ∑ F₂ ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), f F₁.1 * f F₂.1 :=
            Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ = ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 - a.1) ∧ Q.1 ∣ (F₂.1 - a.1) then f F₁.1 * f F₂.1 else 0 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
            by_cases h1 : Q.1 ∣ (F₁.1 - a.1)
            · rw [ite_eq_left h1, Finset.sum_filter]; refine Finset.sum_congr rfl (fun F₂ _ => by simp [h1])
            · rw [ite_eq_right h1]; symm; exact Finset.sum_eq_zero (fun F₂ _ => by simp [h1])
    simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₂ _ => ?_)
    let a₁ : Polynomial.degreeLT (ZMod 2) D := ⟨F₁.1 %ₘ Q.1, by
      rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt F₁.1 Q.2.1
      rwa [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2] at this⟩
    have ha₁_iff : ∀ a : Polynomial.degreeLT (ZMod 2) D, Q.1 ∣ (F₁.1 - a.1) ↔ a = a₁ := fun a => by
      constructor
      · intro hd; apply Subtype.ext; dsimp only [a₁]
        have h1 : (F₁.1 - a.1) %ₘ Q.1 = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr hd
        have ha_mod : a.1 %ₘ Q.1 = a.1 := (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr (by
          rw [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2]; exact Polynomial.mem_degreeLT.mp a.2)
        rw [Polynomial.sub_modByMonic, ha_mod, sub_eq_zero] at h1; exact h1.symm
      · rintro rfl; dsimp only [a₁]
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1, Polynomial.sub_modByMonic,
          (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr (Polynomial.degree_modByMonic_lt F₁.1 Q.2.1),
          sub_self]
    by_cases h12 : Q.1 ∣ (F₁.1 + F₂.1)
    · rw [ite_eq_left h12, Finset.sum_eq_single a₁]
      · have h1 : Q.1 ∣ (F₁.1 - a₁.1) := (ha₁_iff a₁).mpr rfl
        have h2 : Q.1 ∣ (F₂.1 - a₁.1) := by
          have : F₂.1 - a₁.1 = (F₁.1 - a₁.1) + (F₁.1 + F₂.1) := by
            rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]
            linear_combination -F₁.1 * Char2Chowla.Part17d.two_eq_zero_poly
          rw [this]; exact dvd_add h1 h12
        rw [ite_eq_left ⟨h1, h2⟩]
      · intro a _ hne; rw [ite_eq_right (fun hm => hne ((ha₁_iff a).mp hm.1))]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · rw [ite_eq_right h12]; refine Finset.sum_eq_zero (fun a _ => ite_eq_right (fun hm => h12 ?_))
      have : F₁.1 + F₂.1 = (F₁.1 - a.1) + (F₂.1 - a.1) := by
        rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]
        linear_combination -a.1 * Char2Chowla.Part17d.two_eq_zero_poly
      rw [this]; exact dvd_add hm.1 hm.2
  have hdiag_off : ∀ F₁ : MonicDeg n,
      (∑ F₂ : MonicDeg n, (monicDivisorCount D (F₁.1 + F₂.1) : ℝ) * (f F₁.1 * f F₂.1)) =
      (2 : ℝ) ^ D * (f F₁.1) ^ 2 +
      ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
        (monicDivisorCount D H : ℝ) * (f F₁.1 * f (F₁.1 + H)) := fun F₁ => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F₁)]
    congr 1
    · rw [Char2Chowla.Part17d.add_self_eq_zero_poly, sq]
      have h0 : monicDivisorCount D 0 = 2 ^ D := by
        unfold monicDivisorCount; simp [card_monic_deg_zmod2]
      rw [h0]; push_cast; rfl
    · refine Finset.sum_bij (fun F₂ _ => F₁.1 + F₂.1) ?_ ?_ ?_ ?_
      · intro F₂ hF₂; have hne : F₂ ≠ F₁ := (Finset.mem_erase.mp hF₂).1
        have h0 : F₁.1 + F₂.1 ≠ 0 := fun hz => hne (Subtype.ext (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp hz).symm)
        have hlt : (F₁.1 + F₂.1).natDegree < n := by
          rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
          rw [Polynomial.coeff_add]
          by_cases hke : k = n
          · subst k; have c1 : F₁.1.coeff n = 1 := by simpa [F₁.2.2] using F₁.2.1.coeff_natDegree
            have c2 : F₂.1.coeff n = 1 := by simpa [F₂.2.2] using F₂.2.1.coeff_natDegree
            rw [c1, c2]; decide
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₁.2.2]; omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₂.2.2]; omega), add_zero]
        refine Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ⟨⟨F₁.1 + F₂.1, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0]; exact_mod_cast hlt⟩, Finset.mem_univ _, rfl⟩⟩
      · intro a _ b _ heq; exact Subtype.ext (add_left_cancel heq)
      · intro H hH; have hm := Finset.mem_erase.mp hH; obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp hm.2
        have hF2m : (F₁.1 + H'.1).Monic := F₁.2.1.add_of_left (by
          rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]; exact Polynomial.mem_degreeLT.mp H'.2)
        have hF2d : (F₁.1 + H'.1).natDegree = n := by
          rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (by
            rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]; exact Polynomial.mem_degreeLT.mp H'.2)), F₁.2.2]
        refine ⟨⟨F₁.1 + H'.1, hF2m, hF2d⟩, Finset.mem_erase.mpr ⟨fun heq => hm.1 (by
          have := congrArg Subtype.val heq; dsimp only at this
          have := add_left_cancel (this.trans (add_zero F₁.1).symm); exact this), Finset.mem_univ _⟩,
          by dsimp only; rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]⟩
      · intro F₂ _; congr 2; rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]

  have hmain : (1 / (2 : ℝ) ^ (2 * n)) * ∑ Q : MonicDeg D, ∑ a : Polynomial.degreeLT (ZMod 2) D,
      (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), f F.1) ^ 2 =
      (2 : ℝ) ^ ((D : ℤ) - n) * ((1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, (f F.1) ^ 2) +
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
        (monicDivisorCount D H : ℝ) * ((1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, f F.1 * f (F.1 + H)) := by
    simp_rw [hQ_inner]
    have hswap : (∑ Q : MonicDeg D, ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n,
        if Q.1 ∣ (F₁.1 + F₂.1) then f F₁.1 * f F₂.1 else 0) =
        ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, (monicDivisorCount D (F₁.1 + F₂.1) : ℝ) * (f F₁.1 * f F₂.1) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₂ _ => ?_)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [hswap]; simp_rw [hdiag_off]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have hfactor : (∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
        ∑ F₁ : MonicDeg n, (monicDivisorCount D H : ℝ) * (f F₁.1 * f (F₁.1 + H))) =
        ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
          (monicDivisorCount D H : ℝ) * ∑ F₁ : MonicDeg n, f F₁.1 * f (F₁.1 + H) :=
      Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
    rw [hfactor, mul_add]
    congr 1
    · have hpow : (1 / (2 : ℝ) ^ (2 * n)) * (2 : ℝ) ^ D = (2 : ℝ) ^ ((D : ℤ) - n) * (1 / (2 : ℝ) ^ n) := by
        rw [one_div, one_div, ← zpow_natCast (2 : ℝ) (2 * n), ← _root_.zpow_neg, ← zpow_natCast (2 : ℝ) D,
          ← zpow_natCast (2 : ℝ) n, ← _root_.zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
      rw [← mul_assoc, hpow, mul_assoc]
    · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun H _ => ?_)
      rw [_root_.zpow_neg, zpow_natCast, one_div, show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add]; congr 1; omega]
      ring
  unfold lambdaBdhVariance lambdaMeanSq lambdaShiftCorr
  exact hmain

private def fin2Equiv {α : Type*} : (Fin 2 → α) ≃ α × α where
  toFun H := (H 0, H 1)
  invFun p := fun i => if i = 0 then p.1 else p.2
  left_inv H := by
    funext i
    rcases i with ⟨_ | _ | k, hk⟩
    · rfl
    · rfl
    · omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    rfl

private theorem char2_cancel_left (a b : A₂) : a + (a + b) = b := by
  rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]

private theorem char2_cancel_right (a b : A₂) : a + (b + a) = b := by
  rw [← add_assoc, add_comm a b, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]

private theorem sum_monic_eq_sum_shift {n : ℕ} (F₁ : MonicDeg n) (g : A₂ → ℝ) :
    (∑ F₂ : MonicDeg n, g F₂.1) = ∑ H : Polynomial.degreeLT (ZMod 2) n, g (F₁.1 + H.1) := by
  have hdeg : ∀ H : Polynomial.degreeLT (ZMod 2) n, H.1.degree < F₁.1.degree := by
    intro H
    rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
    exact Polynomial.mem_degreeLT.mp H.2
  refine Finset.sum_bij (fun (F₂ : MonicDeg n) _ =>
      (⟨F₁.1 + F₂.1, ?_⟩ : Polynomial.degreeLT (ZMod 2) n)) ?_ ?_ ?_ ?_
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_add]
    by_cases hkn : k = n
    · subst k
      have c1 : F₁.1.coeff n = 1 := by simpa [F₁.2.2] using F₁.2.1.coeff_natDegree
      have c2 : F₂.1.coeff n = 1 := by simpa [F₂.2.2] using F₂.2.1.coeff_natDegree
      rw [c1, c2]; decide
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₁.2.2]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₂.2.2]; omega), add_zero]
  · intro F₂ _; exact Finset.mem_univ _
  · intro F₂ _ F₂' _ heq
    have hval : F₁.1 + F₂.1 = F₁.1 + F₂'.1 := congrArg Subtype.val heq
    exact Subtype.ext (add_left_cancel hval)
  · intro H _
    refine ⟨⟨F₁.1 + H.1, ⟨F₁.2.1.add_of_left (hdeg H),
      (Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (hdeg H))).trans F₁.2.2⟩⟩, Finset.mem_univ _, ?_⟩
    exact Subtype.ext (by dsimp only; exact char2_cancel_left F₁.1 H.1)
  · intro F₂ _
    exact congrArg g (char2_cancel_left F₁.1 F₂.1).symm

private theorem sum_monic_eq_sum_coeff {n : ℕ} (g : A₂ → ℝ) :
    (∑ F : MonicDeg n, g F.1) = ∑ x : Polynomial.degreeLT (ZMod 2) n, g (X ^ n + x.1) := by
  have hdeg : ∀ x : Polynomial.degreeLT (ZMod 2) n, x.1.degree < (X ^ n : A₂).degree := by
    intro x
    rw [Polynomial.degree_X_pow (R := ZMod 2)]
    exact Polynomial.mem_degreeLT.mp x.2
  refine Finset.sum_bij (fun (F : MonicDeg n) _ =>
      (⟨F.1 + X ^ n, ?_⟩ : Polynomial.degreeLT (ZMod 2) n)) ?_ ?_ ?_ ?_
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_add]
    by_cases hkn : k = n
    · subst k
      have c1 : F.1.coeff n = 1 := by simpa [F.2.2] using F.2.1.coeff_natDegree
      rw [c1, Polynomial.coeff_X_pow, ite_eq_left rfl]
      decide
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega),
        Polynomial.coeff_X_pow, ite_eq_right hkn, add_zero]
  · intro F _; exact Finset.mem_univ _
  · intro F₁ _ F₂ _ heq
    have hval : F₁.1 + X ^ n = F₂.1 + X ^ n := congrArg Subtype.val heq
    exact Subtype.ext (add_right_cancel hval)
  · intro x _
    refine ⟨⟨X ^ n + x.1, ⟨(Polynomial.monic_X_pow (R := ZMod 2) n).add_of_left (hdeg x),
      (Polynomial.natDegree_eq_of_degree_eq
        (Polynomial.degree_add_eq_left_of_degree_lt (hdeg x))).trans (Polynomial.natDegree_X_pow n)⟩⟩,
      Finset.mem_univ _, ?_⟩
    exact Subtype.ext (by dsimp only; rw [add_assoc]; exact char2_cancel_right (X ^ n) x.1)
  · intro F _
    exact congrArg g (char2_cancel_right (X ^ n) F.1).symm

/-- **Parseval identity for the Liouville shift correlations**:
`∑_{H ∈ V_n} C_λ(H)² = 2^n ‖λ‖_{U^2}^{2^2}`. -/
theorem sum_lambdaShiftCorr_sq (n : ℕ) :
    (∑ H : Polynomial.degreeLT (ZMod 2) n, (lambdaShiftCorr n H.1) ^ 2) =
      (2 : ℝ) ^ n * gowersNormPow 2 (lambdaOnVn n) := by
  let f : A₂ → ℝ := fun F => (lambdaZMod2 F : ℝ)
  have hC : ∀ H : A₂, lambdaShiftCorr n H =
      (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, f F.1 * f (F.1 + H) := fun _ => rfl
  have hsq : ∀ H : A₂, ((1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, f F.1 * f (F.1 + H)) ^ 2 =
      (1 / (2 : ℝ) ^ (2 * n)) * ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n,
        f F₁.1 * f (F₁.1 + H) * (f F₂.1 * f (F₂.1 + H)) := by
    intro H
    have h1 : (1 / (2 : ℝ) ^ n) ^ 2 = 1 / (2 : ℝ) ^ (2 * n) := by
      rw [one_div, inv_pow, ← pow_mul, mul_comm n 2, one_div]
    rw [mul_pow, h1]
    refine congrArg ((1 / (2 : ℝ) ^ (2 * n)) * ·) ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun F₁ _ => ?_
    rw [Finset.mul_sum]
  have hinner : ∀ (H : Polynomial.degreeLT (ZMod 2) n) (F₁ : MonicDeg n),
      (∑ F₂ : MonicDeg n, f F₁.1 * f (F₁.1 + H.1) * (f F₂.1 * f (F₂.1 + H.1))) =
      ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f F₁.1 * f (F₁.1 + H.1) * (f (F₁.1 + H'.1) * f (F₁.1 + H'.1 + H.1)) :=
    fun H F₁ => sum_monic_eq_sum_shift F₁ (fun F => f F₁.1 * f (F₁.1 + H.1) * (f F * f (F + H.1)))
  have hcongr : ∀ H : Polynomial.degreeLT (ZMod 2) n,
      (∑ F₁ : MonicDeg n, ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f F₁.1 * f (F₁.1 + H.1) * (f (F₁.1 + H'.1) * f (F₁.1 + H'.1 + H.1))) =
      ∑ x : Polynomial.degreeLT (ZMod 2) n, ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f (X ^ n + x.1) * f ((X ^ n + x.1) + H.1) *
          (f ((X ^ n + x.1) + H'.1) * f ((X ^ n + x.1) + H'.1 + H.1)) :=
    fun H => sum_monic_eq_sum_coeff (fun F => ∑ H' : Polynomial.degreeLT (ZMod 2) n,
      f F * f (F + H.1) * (f (F + H'.1) * f (F + H'.1 + H.1)))
  have hprod : ∀ (x : Polynomial.degreeLT (ZMod 2) n) (H' : Fin 2 → Polynomial.degreeLT (ZMod 2) n),
      (∏ ω : Fin 2 → Bool, f (X ^ n + (x.1 + ∑ i : Fin 2, if ω i then (H' i).1 else 0))) =
      f (X ^ n + x.1) * f ((X ^ n + x.1) + (H' 0).1) *
        (f ((X ^ n + x.1) + (H' 1).1) * f ((X ^ n + x.1) + (H' 1).1 + (H' 0).1)) := by
    intro x H'
    rw [Fintype.prod_equiv fin2Equiv
      (fun ω : Fin 2 → Bool => f (X ^ n + (x.1 + ∑ i : Fin 2, if ω i then (H' i).1 else 0)))
      (fun p : Bool × Bool => f (X ^ n + (x.1 + ((if p.1 then (H' 0).1 else 0) + (if p.2 then (H' 1).1 else 0)))))
      (fun ω => by congr 1; congr 1; rw [Fin.sum_univ_two]; rfl)]
    rw [Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero, zero_add]
    have e1 : X ^ n + (x.1 + ((H' 0).1 + (H' 1).1)) = (X ^ n + x.1) + (H' 1).1 + (H' 0).1 := by ring
    have e2 : X ^ n + (x.1 + (H' 0).1) = (X ^ n + x.1) + (H' 0).1 := by ring
    have e3 : X ^ n + (x.1 + (H' 1).1) = (X ^ n + x.1) + (H' 1).1 := by ring
    rw [e1, e2, e3]
    ring
  have hsum : ∀ x : Polynomial.degreeLT (ZMod 2) n,
      (∑ H : Polynomial.degreeLT (ZMod 2) n, ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f (X ^ n + x.1) * f ((X ^ n + x.1) + H.1) *
          (f ((X ^ n + x.1) + H'.1) * f ((X ^ n + x.1) + H'.1 + H.1))) =
      ∑ H' : Fin 2 → Polynomial.degreeLT (ZMod 2) n,
        ∏ ω : Fin 2 → Bool, f (X ^ n + (x.1 + ∑ i : Fin 2, if ω i then (H' i).1 else 0)) := by
    intro x
    simp_rw [hprod]
    rw [Fintype.sum_equiv fin2Equiv
      (fun H' : Fin 2 → Polynomial.degreeLT (ZMod 2) n =>
        f (X ^ n + x.1) * f ((X ^ n + x.1) + (H' 0).1) *
          (f ((X ^ n + x.1) + (H' 1).1) * f ((X ^ n + x.1) + (H' 1).1 + (H' 0).1)))
      (fun p : Polynomial.degreeLT (ZMod 2) n × Polynomial.degreeLT (ZMod 2) n =>
        f (X ^ n + x.1) * f ((X ^ n + x.1) + p.1.1) *
          (f ((X ^ n + x.1) + p.2.1) * f ((X ^ n + x.1) + p.2.1 + p.1.1)))
      (fun _ => rfl), Fintype.sum_prod_type]
  simp_rw [hC, hsq]
  rw [← Finset.mul_sum]
  simp_rw [hinner]
  rw [Finset.sum_congr rfl fun H _ => hcongr H, Finset.sum_comm]
  have h2 : (∑ x : Polynomial.degreeLT (ZMod 2) n, ∑ H : Polynomial.degreeLT (ZMod 2) n,
      ∑ H' : Polynomial.degreeLT (ZMod 2) n,
        f (X ^ n + x.1) * f ((X ^ n + x.1) + H.1) *
          (f ((X ^ n + x.1) + H'.1) * f ((X ^ n + x.1) + H'.1 + H.1))) =
      ∑ x : Polynomial.degreeLT (ZMod 2) n, ∑ H' : Fin 2 → Polynomial.degreeLT (ZMod 2) n,
        ∏ ω : Fin 2 → Bool, f (X ^ n + (x.1 + ∑ i : Fin 2, if ω i then (H' i).1 else 0)) :=
    Finset.sum_congr rfl fun x _ => hsum x
  rw [h2]
  unfold gowersNormPow
  rw [Char2Chowla.Part16.card_degreeLT_zmod2, Nat.cast_pow, Nat.cast_ofNat]
  have hcard : (2 : ℝ) ^ n * (1 / ((2 : ℝ) ^ n) ^ (2 + 1)) = 1 / (2 : ℝ) ^ (2 * n) := by
    rw [show 2 + 1 = 3 from rfl, pow_succ, pow_succ, two_mul, pow_add]
    field_simp
  rw [← mul_assoc, hcard]
  refine congrArg ((1 / (2 : ℝ) ^ (2 * n)) * ·)
    (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun H' _ =>
      Finset.prod_congr rfl fun ω _ => ?_)
  congr 1
  congr 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  have hcoe : ∀ a b : Polynomial.degreeLT (ZMod 2) n, (a + b).1 = a.1 + b.1 := fun _ _ => rfl
  rw [hcoe x _, hcoe _ _]
  by_cases h0 : ω 0 = true <;> by_cases h1 : ω 1 = true <;> simp [h0, h1]

end Char2Chowla.Part26