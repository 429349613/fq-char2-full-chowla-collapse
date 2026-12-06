/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part15aMod8HenselAndInfCancel
import Char2Chowla.Part15cEulerFactorBridge
import Char2Chowla.Part19b1FibreVdCProp3

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 20a1: Odd-Degree Frobenius Parametrization & Double-Frobenius CRT Localization

This module formalizes the **odd-degree (`n = 2m + 1`)** Frobenius parametrization and
unconditional Double-Frobenius CRT localization over `(ZMod 2)[X]`:

1. **Odd-degree Frobenius parametrization (`oddFrobSplitEquiv`, `oddBoxEquiv`)**:
   Every monic polynomial `F` of degree `2m + 1` splits uniquely as `F = F₀² + X F₁²` with
   `F₀ ∈ degreeLT (ZMod 2) (m + 1)` and `F₁ ∈ MonicDeg m`, and `F₀ ↦ (split0 F₀, split1 F₀)`
   is a linear bijection `degreeLT (m + 1) ≃ U' := degreeLT (m / 2 + 1) × degreeLT ((m + 1) / 2)`.
2. **Odd-degree Witt–Hensel collapse (`odd_henselB_eq`, `odd_signedDisc_prod_eq_finite_place_mod8`)**:
   In the odd-degree branch, the infinity-place Hensel factor is the constant odd unit
   `henselB F̃₀ F̃₁ = C (2 * m + 1)`, which cancels identically modulo `8` between `F̃` and `F̃_h`.
3. **Odd-degree finite-place Euler bridge & CRT factorization (`odd_finite_place_euler_factor_bridge`,
   `odd_muZMod2_prod_eq_phiDF`, `odd_box_factorization_canonical`)**:
   Shifting `F̃₀ ↦ F̃₀ + F̃₁^6` preserves `henselA`, `polyRes A F̃ mod 8`, and `phiDF`, reducing
   arbitrary non-monic `F̃₀` of degree `≤ m` directly to `Part15c.finite_place_euler_factor_bridge`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part20a1

open Polynomial Finset
open scoped Classical

/-! ## §1. Odd-degree Frobenius parametrization and linear box `U'` -/

section OddParametrization

private lemma odd_split0_mem_degreeLT {m : ℕ} {F : (ZMod 2)[X]} (hd : F.natDegree = 2 * m + 1) :
    Char2Chowla.Part5.split0 F ∈ Polynomial.degreeLT (ZMod 2) (m + 1) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [Char2Chowla.Part17d.coeff_split0_eq]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma odd_split1_monic_and_deg {m : ℕ} {F : (ZMod 2)[X]}
    (hF : F.Monic) (hd : F.natDegree = 2 * m + 1) :
    (Char2Chowla.Part5.split1 F).Monic ∧ (Char2Chowla.Part5.split1 F).natDegree = m := by
  have hcoeff : ∀ j, m < j → (Char2Chowla.Part5.split1 F).coeff j = 0 := fun j hj => by
    rw [Char2Chowla.Part17d.coeff_split1_eq]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have htop : (Char2Chowla.Part5.split1 F).coeff m = 1 := by
    rw [Char2Chowla.Part17d.coeff_split1_eq, ← hd, Polynomial.coeff_natDegree]
    exact hF.leadingCoeff
  have hle : (Char2Chowla.Part5.split1 F).natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff
  have hdeg : (Char2Chowla.Part5.split1 F).natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; decide)
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, htop], hdeg⟩

private lemma odd_frob_monic_and_deg {m : ℕ} {F₀ F₁ : (ZMod 2)[X]}
    (hF₀ : F₀ ∈ Polynomial.degreeLT (ZMod 2) (m + 1)) (hF₁ : F₁.Monic) (hd₁ : F₁.natDegree = m) :
    (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).Monic ∧
      (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).natDegree = 2 * m + 1 := by
  have hF₀le : F₀.natDegree ≤ m := by
    have := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT hF₀ (by omega)
    omega
  have hdeg := Char2Chowla.Part5.odd_degree_split_monic m F₀ F₁ hF₁ hd₁ hF₀le
  have hXm : (Polynomial.X * F₁ ^ 2).Monic := Polynomial.monic_X.mul (hF₁.pow 2)
  have hXdeg : (Polynomial.X * F₁ ^ 2).natDegree = 2 * m + 1 := by
    rw [Polynomial.Monic.natDegree_mul Polynomial.monic_X (hF₁.pow 2), Polynomial.natDegree_X,
      Polynomial.natDegree_pow, hd₁]; ring
  have hnat_lt : (F₀ ^ 2).natDegree < 2 * m + 1 := by
    rw [Polynomial.natDegree_pow]; omega
  have hlt : (F₀ ^ 2).degree < (Polynomial.X * F₁ ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hXm.ne_zero, hXdeg]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hnat_lt)
  exact ⟨hXm.add_of_right hlt, hdeg⟩

/-- **Odd-degree Frobenius parametrization**:
`M_{2m+1}(𝔽₂) ≃ degreeLT (m + 1) × M_m(𝔽₂)` via `F = F₀² + X F₁²`. -/
noncomputable def oddFrobSplitEquiv (m : ℕ) :
    Char2Chowla.Part16.MonicDeg (2 * m + 1) ≃
      Polynomial.degreeLT (ZMod 2) (m + 1) × Char2Chowla.Part16.MonicDeg m where
  toFun F := (⟨Char2Chowla.Part5.split0 F.1, odd_split0_mem_degreeLT F.2.2⟩,
              ⟨Char2Chowla.Part5.split1 F.1, odd_split1_monic_and_deg F.2.1 F.2.2⟩)
  invFun p := ⟨p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2,
    odd_frob_monic_and_deg p.1.2 p.2.2.1 p.2.2.2⟩
  left_inv F := Subtype.ext (Char2Chowla.Part5.frobenius_split_exists F.1).symm
  right_inv p := by
    have hG : (Char2Chowla.Part5.split0 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)) ^ 2 +
        Polynomial.X * (Char2Chowla.Part5.split1 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)) ^ 2 =
        p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 :=
      (Char2Chowla.Part5.frobenius_split_exists _).symm
    obtain ⟨hA, hB⟩ := Char2Chowla.Part5.frobenius_split_unique
      (F := p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) hG
    exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

/-- **Odd-degree linear box bijection**:
`degreeLT (m + 1) ≃ degreeLT (m / 2 + 1) × degreeLT ((m + 1) / 2)` via `F₀ = A² + X B²`. -/
noncomputable def oddBoxEquiv (m : ℕ) :
    Polynomial.degreeLT (ZMod 2) (m + 1) ≃
      Polynomial.degreeLT (ZMod 2) (m / 2 + 1) × Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) where
  toFun F₀ :=
    (⟨Char2Chowla.Part5.split0 F₀.1, by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
        intro j hj; rw [Char2Chowla.Part17d.coeff_split0_eq]
        exact Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT F₀.2 (by omega)⟩,
     ⟨Char2Chowla.Part5.split1 F₀.1, by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
        intro j hj; rw [Char2Chowla.Part17d.coeff_split1_eq]
        exact Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT F₀.2 (by omega)⟩)
  invFun ab :=
    ⟨ab.1.1 ^ 2 + Polynomial.X * ab.2.1 ^ 2, by
      refine add_mem ?_ ?_
      · rw [Polynomial.mem_degreeLT]
        by_cases h0 : ab.1.1 = 0
        · rw [h0, zero_pow (by decide : 2 ≠ 0), Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hd : ab.1.1.natDegree < m / 2 + 1 := by
            have h := Polynomial.mem_degreeLT.mp ab.1.2
            rw [Polynomial.degree_eq_natDegree h0] at h
            exact WithBot.coe_lt_coe.mp h
          have hlt : (ab.1.1 ^ 2).natDegree < m + 1 := by rw [Polynomial.natDegree_pow]; omega
          rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0)]
          exact WithBot.coe_lt_coe.mpr hlt
      · rw [Polynomial.mem_degreeLT]
        by_cases h0 : ab.2.1 = 0
        · rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, Polynomial.degree_zero]
          exact WithBot.bot_lt_coe _
        · have hd : ab.2.1.natDegree < (m + 1) / 2 := by
            have h := Polynomial.mem_degreeLT.mp ab.2.2
            rw [Polynomial.degree_eq_natDegree h0] at h
            exact WithBot.coe_lt_coe.mp h
          have hne : Polynomial.X * ab.2.1 ^ 2 ≠ 0 := mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h0)
          have hlt : (Polynomial.X * ab.2.1 ^ 2).natDegree < m + 1 := by
            rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h0),
              Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
          rw [Polynomial.degree_eq_natDegree hne]
          exact WithBot.coe_lt_coe.mpr hlt⟩
  left_inv F₀ := Subtype.ext (Char2Chowla.Part5.frobenius_split_exists F₀.1).symm
  right_inv ab := by
    have hG : (Char2Chowla.Part5.split0 (ab.1.1 ^ 2 + Polynomial.X * ab.2.1 ^ 2)) ^ 2 +
        Polynomial.X * (Char2Chowla.Part5.split1 (ab.1.1 ^ 2 + Polynomial.X * ab.2.1 ^ 2)) ^ 2 =
        ab.1.1 ^ 2 + Polynomial.X * ab.2.1 ^ 2 :=
      (Char2Chowla.Part5.frobenius_split_exists _).symm
    obtain ⟨hA, hB⟩ := Char2Chowla.Part5.frobenius_split_unique
      (F := ab.1.1 ^ 2 + Polynomial.X * ab.2.1 ^ 2) hG
    exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

/-- The odd-degree fibre sum `S_odd(F₁; m) = ∑_{F₀ ∈ V_{m+1}} μ(F₀² + X F₁²) μ((F₀ + h₀)² + X F₁²)`. -/
noncomputable def oddFibreSum (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
    Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2)

/-- **Frobenius fibre decomposition of `fullSpaceCorr (2 * m + 1) h₀`**. -/
theorem fullSpaceCorr_odd_frobenius (m : ℕ) (h₀ : (ZMod 2)[X]) :
    Char2Chowla.Part16.fullSpaceCorr (2 * m + 1) h₀ =
      (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, (oddFibreSum m h₀ F₁.1 : ℝ) := by
  unfold Char2Chowla.Part16.fullSpaceCorr oddFibreSum
  congr 1
  rw [Fintype.sum_equiv (oddFrobSplitEquiv m) _
    (fun p : Polynomial.degreeLT (ZMod 2) (m + 1) × Char2Chowla.Part16.MonicDeg m =>
      ((Char2Chowla.Part5.muZMod2 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) *
        Char2Chowla.Part5.muZMod2 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h₀ ^ 2) : ℤ) : ℝ))
    (fun F => congrArg (fun q => ((Char2Chowla.Part5.muZMod2 q * Char2Chowla.Part5.muZMod2 (q + h₀ ^ 2) : ℤ) : ℝ))
      (Char2Chowla.Part5.frobenius_split_exists F.1)),
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun _ _ => by push_cast; rfl)

theorem abs_oddFibreSum_le_pow (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) :
    |oddFibreSum m h₀ F₁| ≤ (2 : ℤ) ^ (m + 1) := by
  unfold oddFibreSum
  calc |∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
          Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
            Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2)|
      ≤ ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
          |Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
            Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F₀ : Polynomial.degreeLT (ZMod 2) (m + 1), (1 : ℤ) := by
        refine Finset.sum_le_sum (fun F₀ _ => ?_)
        rw [abs_mul]
        exact (mul_le_mul (Char2Chowla.Part17a.abs_muZMod2_le_one _)
          (Char2Chowla.Part17a.abs_muZMod2_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
    _ = (2 : ℤ) ^ (m + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]; simp

end OddParametrization

/-! ## §2. Odd-degree Witt–Hensel collapse & Double-Frobenius CRT factorization -/

section OddLocalization

private lemma odd_frobLift_monic_and_deg {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic)
    (hd : F₀.natDegree ≤ F₁.natDegree) :
    (Char2Chowla.Part15a.frobLift F₀ F₁).Monic ∧
      (Char2Chowla.Part15a.frobLift F₀ F₁).natDegree = 2 * F₁.natDegree + 1 := by
  unfold Char2Chowla.Part15a.frobLift
  have hXm : (Polynomial.X * F₁ ^ 2).Monic := Polynomial.monic_X.mul (hF₁.pow 2)
  have hXdeg : (Polynomial.X * F₁ ^ 2).natDegree = 2 * F₁.natDegree + 1 := by
    rw [Polynomial.Monic.natDegree_mul Polynomial.monic_X (hF₁.pow 2), Polynomial.natDegree_X,
      Polynomial.natDegree_pow]; ring
  have hlt_nat : (F₀ ^ 2).natDegree < (Polynomial.X * F₁ ^ 2).natDegree := by
    rw [Polynomial.natDegree_pow, hXdeg]; omega
  have hlt : (F₀ ^ 2).degree < (Polynomial.X * F₁ ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree hXm.ne_zero]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt_nat)
  exact ⟨hXm.add_of_right hlt, by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt_nat, hXdeg]⟩

private lemma odd_frobG_sub_deg_lt {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hd : F₀.natDegree ≤ F₁.natDegree) :
    (Char2Chowla.Part15a.frobG F₀ F₁ - F₁ ^ 2 * Polynomial.C (F₁.natDegree : ℤ)).degree <
      (F₁ ^ 2).degree := by
  set m := F₁.natDegree
  rw [Polynomial.degree_eq_natDegree (hF₁.pow 2).ne_zero, Polynomial.natDegree_pow,
    Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [Polynomial.coeff_sub, Char2Chowla.Part15a.frobG, Polynomial.coeff_add]
  have h0 : (F₀ * Polynomial.derivative F₀).coeff k = 0 := by
    by_cases hF0deg : F₀.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hF0deg, Polynomial.derivative_C, mul_zero,
        Polynomial.coeff_zero]
    · have hdl : (Polynomial.derivative F₀).natDegree < F₀.natDegree :=
        Polynomial.natDegree_derivative_lt (by omega)
      have hml : (F₀ * Polynomial.derivative F₀).natDegree < k :=
        lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hml
  rw [h0, zero_add]
  have hdl1 : (Polynomial.derivative F₁).natDegree ≤ m - 1 := by
    have := Polynomial.natDegree_derivative_lt (by omega : F₁.natDegree ≠ 0); omega
  have hF1d_le : (F₁ * Polynomial.derivative F₁).natDegree ≤ 2 * m - 1 :=
    le_trans Polynomial.natDegree_mul_le (by omega)
  have h1deg : (Polynomial.X * F₁ * Polynomial.derivative F₁).natDegree ≤ 2 * m := by
    rw [mul_assoc]
    exact le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_X]; omega)
  have h2deg : (F₁ ^ 2 * Polynomial.C (m : ℤ)).natDegree ≤ 2 * m :=
    le_trans Polynomial.natDegree_mul_le (by rw [Polynomial.natDegree_pow, Polynomial.natDegree_C]; omega)
  by_cases hgt : 2 * m < k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1deg hgt),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h2deg hgt), sub_self]
  · have hk_eq : k = 2 * m := by omega
    subst hk_eq
    have hc1 : (Polynomial.X * F₁ * Polynomial.derivative F₁).coeff (2 * m) = (m : ℤ) := by
      rw [mul_assoc, show 2 * m = (2 * m - 1) + 1 by omega, Polynomial.coeff_X_mul,
        show 2 * m - 1 = m + (m - 1) by omega,
        Char2Chowla.Part8.coeff_mul_of_natDegree_le (le_refl m) hdl1,
        Polynomial.coeff_derivative, show m - 1 + 1 = m by omega,
        show F₁.coeff m = 1 from hF₁.leadingCoeff, one_mul, one_mul]
      exact_mod_cast (show (m - 1 : ℕ) + 1 = m by omega)
    have hc2 : (F₁ ^ 2 * Polynomial.C (m : ℤ)).coeff (2 * m) = (m : ℤ) := by
      rw [Polynomial.coeff_mul_C, show 2 * m = (F₁ ^ 2).natDegree by rw [Polynomial.natDegree_pow],
        Polynomial.coeff_natDegree, (hF₁.pow 2).leadingCoeff, one_mul]
    rw [hc1, hc2, sub_self]

/-- **Odd-degree infinity-place Hensel factor**: `henselB F̃₀ F̃₁ = C (2 * deg F̃₁ + 1)`. -/
theorem odd_henselB_eq {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hd : F₀.natDegree ≤ F₁.natDegree) :
    Char2Chowla.Part15a.henselB F₀ F₁ = Polynomial.C (2 * (F₁.natDegree : ℤ) + 1) := by
  have hB1 : Char2Chowla.Part15a.henselB1 F₀ F₁ = Polynomial.C (F₁.natDegree : ℤ) := by
    set R := Char2Chowla.Part15a.frobG F₀ F₁ - F₁ ^ 2 * Polynomial.C (F₁.natDegree : ℤ)
    have hRlt : R.degree < (F₁ ^ 2).degree := odd_frobG_sub_deg_lt hF₁ hd₁ hd
    have hEq : Char2Chowla.Part15a.frobG F₀ F₁ = R + F₁ ^ 2 * Polynomial.C (F₁.natDegree : ℤ) := by
      dsimp only [R]; ring
    have h1 := Char2Chowla.Part15a.frobG_decomp F₀ F₁
    have hA1lt : (Char2Chowla.Part15a.henselA1 F₀ F₁).degree < (F₁ ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree (hF₁.pow 2).ne_zero]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree
        (WithBot.coe_lt_coe.mpr (Char2Chowla.Part15a.henselA1_natDegree_lt hF₁ hd₁))
    by_contra hne
    have hdiff : F₁ ^ 2 * (Char2Chowla.Part15a.henselB1 F₀ F₁ - Polynomial.C (F₁.natDegree : ℤ)) =
        R - Char2Chowla.Part15a.henselA1 F₀ F₁ := by
      have : Char2Chowla.Part15a.henselA1 F₀ F₁ + F₁ ^ 2 * Char2Chowla.Part15a.henselB1 F₀ F₁ =
          R + F₁ ^ 2 * Polynomial.C (F₁.natDegree : ℤ) := h1.trans hEq
      linear_combination this
    have hge : (F₁ ^ 2).degree ≤
        (F₁ ^ 2 * (Char2Chowla.Part15a.henselB1 F₀ F₁ - Polynomial.C (F₁.natDegree : ℤ))).degree := by
      rw [Polynomial.degree_mul]
      have hnz : Char2Chowla.Part15a.henselB1 F₀ F₁ - Polynomial.C (F₁.natDegree : ℤ) ≠ 0 :=
        sub_ne_zero.mpr hne
      have h0 : (0 : WithBot ℕ) ≤
          (Char2Chowla.Part15a.henselB1 F₀ F₁ - Polynomial.C (F₁.natDegree : ℤ)).degree :=
        Polynomial.zero_le_degree_iff.mpr hnz
      exact le_add_of_nonneg_right h0
    have hlt : (R - Char2Chowla.Part15a.henselA1 F₀ F₁).degree < (F₁ ^ 2).degree :=
      lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hRlt hA1lt)
    rw [hdiff] at hge; exact not_lt_of_ge hge hlt
  have hB2 : Char2Chowla.Part15a.henselB2 F₀ F₁ = 0 := by
    unfold Char2Chowla.Part15a.henselB2
    rw [hB1]
    have hlt : (-(Char2Chowla.Part15a.henselA1 F₀ F₁ * Polynomial.C (F₁.natDegree : ℤ))).degree <
        (F₁ ^ 2).degree := by
      rw [Polynomial.degree_neg]
      refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      have hC : (Polynomial.C (F₁.natDegree : ℤ)).degree ≤ 0 := Polynomial.degree_C_le
      have hA1 : (Char2Chowla.Part15a.henselA1 F₀ F₁).degree < (F₁ ^ 2).degree := by
        rw [Polynomial.degree_eq_natDegree (hF₁.pow 2).ne_zero]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree
          (WithBot.coe_lt_coe.mpr (Char2Chowla.Part15a.henselA1_natDegree_lt hF₁ hd₁))
      exact lt_of_le_of_lt (by simpa using add_le_add_right hC _) hA1
    exact (Polynomial.divByMonic_eq_zero_iff (hF₁.pow 2)).mpr hlt
  unfold Char2Chowla.Part15a.henselB
  rw [hB1, hB2, mul_zero, add_zero, show (1 : ℤ[X]) = Polynomial.C 1 by simp,
    show (2 : ℤ[X]) = Polynomial.C 2 by simp, ← map_mul, ← map_add]
  congr 1; ring

private lemma odd_sq_eq_one_zmod8 {x : ℤ} (hx : Odd x) : ((x : ℤ) : ZMod 8) ^ 2 = 1 := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨u, hu⟩ := Int.even_mul_succ_self t
  have h : (2 * t + 1) ^ 2 = 8 * u + 1 := by linear_combination 4 * hu
  have h' : ((2 * t + 1 : ℤ) : ZMod 8) ^ 2 = ((8 * u + 1 : ℤ) : ZMod 8) := by
    rw [← Int.cast_pow, h]
  rw [h']; push_cast
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8, zero_mul, zero_add]

/-- **Odd-degree finite-place mod-8 product formula**: because `henselB = C (2 * m + 1)` is a
constant odd unit independent of `F̃₀`, the infinity-place factors cancel identically mod `8`. -/
theorem odd_signedDisc_prod_eq_finite_place_mod8
    {F₀ F₁ h : ℤ[X]} {F₀q F₁q h₀ : (ZMod 2)[X]}
    (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hd₀ : F₀.natDegree ≤ F₁.natDegree) (hdh : h.natDegree ≤ F₁.natDegree)
    (hmap₀ : F₀.map (Int.castRingHom (ZMod 2)) = F₀q)
    (hmap₁ : F₁.map (Int.castRingHom (ZMod 2)) = F₁q)
    (hmaph : h.map (Int.castRingHom (ZMod 2)) = h₀)
    (hcop : IsCoprime F₀q F₁q) (hcoph : IsCoprime (F₀q + h₀) F₁q) :
    Char2Chowla.Part5.muZMod2 (F₀q ^ 2 + Polynomial.X * F₁q ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀q ^ 2 + Polynomial.X * F₁q ^ 2 + h₀ ^ 2) =
      if ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA F₀ F₁)
            (Char2Chowla.Part15a.frobLift F₀ F₁) : ℤ) : ZMod 8) *
          ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (F₀ + h) F₁)
            (Char2Chowla.Part15a.frobLift (F₀ + h) F₁) : ℤ) : ZMod 8) = 1
      then 1 else -1 := by
  set F := Char2Chowla.Part15a.frobLift F₀ F₁
  set Fh := Char2Chowla.Part15a.frobLift (F₀ + h) F₁
  have hdh' : (F₀ + h).natDegree ≤ F₁.natDegree :=
    le_trans (Polynomial.natDegree_add_le _ _) (max_le hd₀ hdh)
  obtain ⟨hFmon, hFdeg⟩ := odd_frobLift_monic_and_deg hF₁ hd₀
  obtain ⟨hFhmon, hFhdeg⟩ := odd_frobLift_monic_and_deg hF₁ hdh'
  have hFmap : F.map (Int.castRingHom (ZMod 2)) = F₀q ^ 2 + Polynomial.X * F₁q ^ 2 := by
    unfold F Char2Chowla.Part15a.frobLift
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, hmap₀, hmap₁]
  have hFhmap : Fh.map (Int.castRingHom (ZMod 2)) = F₀q ^ 2 + Polynomial.X * F₁q ^ 2 + h₀ ^ 2 := by
    unfold Fh Char2Chowla.Part15a.frobLift
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X, hmap₀, hmap₁, hmaph]
    rw [CharTwo.add_sq]; ring
  have hsqF : Squarefree (F.map (Int.castRingHom (ZMod 2))) := by
    rw [hFmap]; exact (Char2Chowla.Part17c.squarefree_frob_iff_isCoprime F₀q F₁q).mpr hcop
  have hsqFh : Squarefree (Fh.map (Int.castRingHom (ZMod 2))) := by
    rw [hFhmap, show F₀q ^ 2 + Polynomial.X * F₁q ^ 2 + h₀ ^ 2 = (F₀q + h₀) ^ 2 + Polynomial.X * F₁q ^ 2 by
      rw [CharTwo.add_sq]; ring]
    exact (Char2Chowla.Part17c.squarefree_frob_iff_isCoprime (F₀q + h₀) F₁q).mpr hcoph
  have hmu1 := Char2Chowla.Part13.stickelberger_moebius_from_signedDisc_mod8 F hFmon hsqF
  have hmu2 := Char2Chowla.Part13.stickelberger_moebius_from_signedDisc_mod8 Fh hFhmon hsqFh
  have hneg1 : (-1 : ℤ) ^ F.natDegree * (-1 : ℤ) ^ Fh.natDegree = 1 := by
    rw [hFdeg, hFhdeg, ← pow_add, show 2 * F₁.natDegree + 1 + (2 * F₁.natDegree + 1) =
      2 * (2 * F₁.natDegree + 1) by ring, pow_mul]; norm_num
  have hmu_prod : Char2Chowla.Part5.muZMod2 (F₀q ^ 2 + Polynomial.X * F₁q ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀q ^ 2 + Polynomial.X * F₁q ^ 2 + h₀ ^ 2) =
      (if (Char2Chowla.Part13.signedDisc F : ZMod 8) = 1 then (1 : ℤ) else -1) *
        (if (Char2Chowla.Part13.signedDisc Fh : ZMod 8) = 1 then (1 : ℤ) else -1) := by
    rw [← hFhmap, ← hFmap]
    change UniqueFactorizationMonoid.moebius _ * UniqueFactorizationMonoid.moebius _ = _
    rw [hmu1, hmu2]
    calc _ = UniqueFactorizationMonoid.moebius (F.map (Int.castRingHom (ZMod 2))) *
              UniqueFactorizationMonoid.moebius (Fh.map (Int.castRingHom (ZMod 2))) *
              ((-1 : ℤ) ^ F.natDegree * (-1 : ℤ) ^ Fh.natDegree) := by rw [hneg1, mul_one]
      _ = _ := by ring
  have hs1 : ((Char2Chowla.Part13.signedDisc F : ℤ) : ZMod 8) =
      (-1 : ZMod 8) ^ (F.natDegree * (F.natDegree - 1) / 2) *
        ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA F₀ F₁) F : ℤ) : ZMod 8) *
        ((2 * (F₁.natDegree : ℤ) + 1) ^ (2 * F₁.natDegree + 1) : ZMod 8) := by
    rw [Char2Chowla.Part15a.signedDisc13_eq_signedDisc10 hFmon (by omega)]
    unfold Char2Chowla.Part10.signedDisc
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Char2Chowla.Part15a.polyRes_derivative_frobLift_mod8, odd_henselB_eq hF₁ hd₁ hd₀,
      Char2Chowla.Part10.polyRes_C_right, hFdeg,
      (Char2Chowla.Part10.polyRes_swap_even_deg (Char2Chowla.Part15a.henselA_monic hF₁ hd₁) hFmon
        (by rw [Char2Chowla.Part15a.henselA_natDegree hF₁ hd₁]; exact ⟨F₁.natDegree, by ring⟩)).symm]
    push_cast; ring
  have hs2 : ((Char2Chowla.Part13.signedDisc Fh : ℤ) : ZMod 8) =
      (-1 : ZMod 8) ^ (F.natDegree * (F.natDegree - 1) / 2) *
        ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (F₀ + h) F₁) Fh : ℤ) : ZMod 8) *
        ((2 * (F₁.natDegree : ℤ) + 1) ^ (2 * F₁.natDegree + 1) : ZMod 8) := by
    rw [Char2Chowla.Part15a.signedDisc13_eq_signedDisc10 hFhmon (by omega)]
    unfold Char2Chowla.Part10.signedDisc
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Char2Chowla.Part15a.polyRes_derivative_frobLift_mod8, odd_henselB_eq hF₁ hd₁ hdh',
      Char2Chowla.Part10.polyRes_C_right, hFhdeg, ← hFdeg,
      (Char2Chowla.Part10.polyRes_swap_even_deg (Char2Chowla.Part15a.henselA_monic hF₁ hd₁) hFhmon
        (by rw [Char2Chowla.Part15a.henselA_natDegree hF₁ hd₁]; exact ⟨F₁.natDegree, by ring⟩)).symm]
    rw [hFdeg]; push_cast; ring
  have hprod : ((Char2Chowla.Part13.signedDisc F : ℤ) : ZMod 8) *
      ((Char2Chowla.Part13.signedDisc Fh : ℤ) : ZMod 8) =
      ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA F₀ F₁) F : ℤ) : ZMod 8) *
        ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (F₀ + h) F₁) Fh : ℤ) : ZMod 8) := by
    rw [hs1, hs2]
    have hodd : Odd ((2 * (F₁.natDegree : ℤ) + 1) ^ (2 * F₁.natDegree + 1)) :=
      Odd.pow ⟨(F₁.natDegree : ℤ), rfl⟩
    have hq2' : ((2 * (F₁.natDegree : ℤ) + 1) ^ (2 * F₁.natDegree + 1) : ZMod 8) ^ 2 = 1 := by
      simpa using odd_sq_eq_one_zmod8 hodd
    have hsign2 : (-1 : ZMod 8) ^ (F.natDegree * (F.natDegree - 1) / 2) *
        (-1 : ZMod 8) ^ (F.natDegree * (F.natDegree - 1) / 2) = 1 := by
      rw [← pow_add, show F.natDegree * (F.natDegree - 1) / 2 + F.natDegree * (F.natDegree - 1) / 2 =
        2 * (F.natDegree * (F.natDegree - 1) / 2) by ring, pow_mul]; norm_num
    linear_combination
      ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA F₀ F₁) F : ℤ) : ZMod 8) *
        ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (F₀ + h) F₁) Fh : ℤ) : ZMod 8) *
        (((2 * (F₁.natDegree : ℤ) + 1) ^ (2 * F₁.natDegree + 1) : ZMod 8) ^ 2 * hsign2 + hq2')
  have h15₁ : (Char2Chowla.Part13.signedDisc F : ZMod 8) = 1 ∨
      (Char2Chowla.Part13.signedDisc F : ZMod 8) = 5 := by
    rw [Char2Chowla.Part13.stickelberger_swan_mod8_unconditional F hFmon hsqF]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have h15₂ : (Char2Chowla.Part13.signedDisc Fh : ZMod 8) = 1 ∨
      (Char2Chowla.Part13.signedDisc Fh : ZMod 8) = 5 := by
    rw [Char2Chowla.Part13.stickelberger_swan_mod8_unconditional Fh hFhmon hsqFh]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  rw [hmu_prod, ← hprod]
  rcases h15₁ with e1 | e1 <;> rcases h15₂ with e2 | e2 <;> rw [e1, e2] <;> decide

private lemma henselA_shift_pow6_eq (F₀ F₁ : ℤ[X]) (hF₁ : F₁.Monic) :
    Char2Chowla.Part15b.henselA (F₀ + F₁ ^ 6) F₁ = Char2Chowla.Part15b.henselA F₀ F₁ := by
  set U : ℤ[X] := F₁ ^ 2 * Polynomial.derivative F₀ + 6 * F₀ * F₁ * Polynomial.derivative F₁ +
    6 * F₁ ^ 7 * Polynomial.derivative F₁
  have hGdiff : Char2Chowla.Part15b.frobG (F₀ + F₁ ^ 6) F₁ =
      Char2Chowla.Part15b.frobG F₀ F₁ + F₁ ^ 2 * (F₁ ^ 2 * U) := by
    unfold Char2Chowla.Part15b.frobG
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Nat.cast_ofNat]
    rw [show (Polynomial.C (6 : ℤ) : ℤ[X]) = 6 by simp]
    dsimp only [U]; ring
  have hA1 : Char2Chowla.Part15b.henselA1 (F₀ + F₁ ^ 6) F₁ = Char2Chowla.Part15b.henselA1 F₀ F₁ := by
    unfold Char2Chowla.Part15b.henselA1
    rw [hGdiff, Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd (hF₁.pow 2)).mpr (dvd_mul_right _ _), add_zero]
  have hB1 : Char2Chowla.Part15b.henselB1 (F₀ + F₁ ^ 6) F₁ =
      Char2Chowla.Part15b.henselB1 F₀ F₁ + F₁ ^ 2 * U := by
    have h1 := Char2Chowla.Part15b.frobG_decomp (F₀ + F₁ ^ 6) F₁
    have h2 := Char2Chowla.Part15b.frobG_decomp F₀ F₁
    rw [hA1, hGdiff, ← h2] at h1
    exact mul_left_cancel₀ (hF₁.pow 2).ne_zero (by linear_combination h1)
  have hA2 : Char2Chowla.Part15b.henselA2 (F₀ + F₁ ^ 6) F₁ = Char2Chowla.Part15b.henselA2 F₀ F₁ := by
    unfold Char2Chowla.Part15b.henselA2
    rw [hA1, hB1, show -(Char2Chowla.Part15b.henselA1 F₀ F₁ * (Char2Chowla.Part15b.henselB1 F₀ F₁ + F₁ ^ 2 * U)) =
      -(Char2Chowla.Part15b.henselA1 F₀ F₁ * Char2Chowla.Part15b.henselB1 F₀ F₁) +
        F₁ ^ 2 * (-(Char2Chowla.Part15b.henselA1 F₀ F₁ * U)) by ring,
      Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd (hF₁.pow 2)).mpr (dvd_mul_right _ _), add_zero]
  unfold Char2Chowla.Part15b.henselA
  rw [hA1, hA2]

private lemma polyRes_mod8_add_mul {A G K H : ℤ[X]} (hA : A.Monic)
    (hH : H.map (Int.castRingHom (ZMod 8)) = A.map (Int.castRingHom (ZMod 8)) * K.map (Int.castRingHom (ZMod 8)))
    (Q : ℤ[X]) :
    ((Char2Chowla.Part10.polyRes A (G + Q * H) : ℤ) : ZMod 8) =
      ((Char2Chowla.Part10.polyRes A G : ℤ) : ZMod 8) := by
  let φ8 : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  let M : Matrix (Fin A.natDegree) (Fin A.natDegree) (ZMod 8) := (Char2Chowla.Part10.companionMat A).map φ8
  have hMA : Polynomial.aeval M (A.map φ8) = 0 := by
    dsimp only [M]; rw [← Char2Chowla.Part10.map_aeval_matrix, Char2Chowla.Part10.aeval_companionMat_self hA]; simp
  have hMH : Polynomial.aeval M (H.map φ8) = 0 := by rw [hH, map_mul, hMA, zero_mul]
  have hres : ∀ P : ℤ[X],
      ((Char2Chowla.Part10.polyRes A P : ℤ) : ZMod 8) = Matrix.det (Polynomial.aeval M (P.map φ8)) := fun P => by
    change φ8 (Char2Chowla.Part10.polyRes A P) = _
    unfold Char2Chowla.Part10.polyRes
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Char2Chowla.Part10.map_aeval_matrix]
  rw [hres, hres]; congr 1
  rw [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul, hMH, mul_zero, add_zero]

private lemma polyRes_shift_pow6_mod8 {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15b.henselA F₀ F₁)
        (Char2Chowla.Part15b.frobLift F₀ F₁) : ℤ) : ZMod 8) =
      ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15b.henselA (F₀ + F₁ ^ 6) F₁)
        (Char2Chowla.Part15b.frobLift (F₀ + F₁ ^ 6) F₁) : ℤ) : ZMod 8) := by
  rw [henselA_shift_pow6_eq F₀ F₁ hF₁]
  set A := Char2Chowla.Part15b.henselA F₀ F₁
  set Z := Char2Chowla.Part15b.henselA1 F₀ F₁ + 2 * Char2Chowla.Part15b.henselA2 F₀ F₁
  have hA : A.Monic := Char2Chowla.Part15b.henselA_monic hF₁ hd₁
  have hF1sq : F₁ ^ 2 = A - 2 * Z := by dsimp only [A, Z, Char2Chowla.Part15b.henselA]; ring
  let φ8 : ℤ →+* ZMod 8 := Int.castRingHom (ZMod 8)
  have h8 : Polynomial.map φ8 (8 : ℤ[X]) = 0 := by
    rw [show (8 : ℤ[X]) = Polynomial.C 8 by simp, Polynomial.map_C]
    change Polynomial.C ((8 : ℤ) : ZMod 8) = 0
    rw [show ((8 : ℤ) : ZMod 8) = 0 by decide, map_zero]
  have hF1_6 : (F₁ ^ 6).map φ8 = A.map φ8 * (A ^ 2 - 6 * A * Z + 12 * Z ^ 2).map φ8 := by
    have hid : F₁ ^ 6 = A * (A ^ 2 - 6 * A * Z + 12 * Z ^ 2) - 8 * Z ^ 3 := by
      calc F₁ ^ 6 = (F₁ ^ 2) ^ 3 := by ring
        _ = (A - 2 * Z) ^ 3 := by rw [hF1sq]
        _ = _ := by ring
    have hm := congrArg (Polynomial.map φ8) hid
    simp only [Polynomial.map_sub, Polynomial.map_mul, h8, zero_mul, sub_zero] at hm
    exact hm
  have hdiff : Char2Chowla.Part15b.frobLift (F₀ + F₁ ^ 6) F₁ =
      Char2Chowla.Part15b.frobLift F₀ F₁ + (2 * F₀ + F₁ ^ 6) * F₁ ^ 6 := by
    unfold Char2Chowla.Part15b.frobLift; ring
  rw [hdiff]
  exact (polyRes_mod8_add_mul hA hF1_6 (2 * F₀ + F₁ ^ 6)).symm

/-- **Odd-degree finite-place Euler bridge**: reduces arbitrary non-monic `F̃₀` of degree `≤ m`
to `Part15c.finite_place_euler_factor_bridge` via the monic shift `F̃₀ ↦ F̃₀ + F̃₁^6`. -/
theorem odd_finite_place_euler_factor_bridge
    {F₀ F₁ : ℤ[X]} {F₁q R q V : (ZMod 2)[X]}
    (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) (hd₀ : F₀.natDegree ≤ F₁.natDegree)
    (hF₁q : F₁q.Monic) (hd₁q : 1 ≤ F₁q.natDegree)
    (hmap₁ : F₁.map (Int.castRingHom (ZMod 2)) = F₁q)
    (hmap₀ : F₀.map (Int.castRingHom (ZMod 2)) = R + F₁q * q)
    (hcop : IsCoprime R F₁q) (hV : F₁q ^ 2 ∣ R * V - 1) :
    ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15b.henselA F₀ F₁)
        (Char2Chowla.Part15b.frobLift F₀ F₁) : ℤ) : ZMod 8) =
      if Char2Chowla.Part15b.finTrace F₁q R V (q + F₁q ^ 5) = 0 then 1 else 5 := by
  rw [polyRes_shift_pow6_mod8 hF₁ hd₁]
  have hM0 : (F₀ + F₁ ^ 6).Monic := by
    refine (hF₁.pow 6).add_of_right ?_
    have hlt_nat : F₀.natDegree < (F₁ ^ 6).natDegree := by rw [Polynomial.natDegree_pow]; omega
    rw [Polynomial.degree_eq_natDegree (hF₁.pow 6).ne_zero]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt_nat)
  have hmap0' : (F₀ + F₁ ^ 6).map (Int.castRingHom (ZMod 2)) = R + F₁q * (q + F₁q ^ 5) := by
    rw [Polynomial.map_add, Polynomial.map_pow, hmap₀, hmap₁]; ring
  exact Char2Chowla.Part15c.finite_place_euler_factor_bridge (F₀ + F₁ ^ 6) F₁ F₁q R (q + F₁q ^ 5) V
    hM0 hF₁ hF₁q hd₁q hmap₁ hmap0' hcop hV

private lemma liftZMod2'_props (p : (ZMod 2)[X]) :
    (Char2Chowla.Part15b.liftZMod2' p).map (Int.castRingHom (ZMod 2)) = p ∧
    (Char2Chowla.Part15b.liftZMod2' p).natDegree ≤ p.natDegree := by
  have hcoeff : ∀ k : ℕ, (Char2Chowla.Part15b.liftZMod2' p).coeff k = ((p.coeff k).val : ℤ) := by
    intro k; unfold Char2Chowla.Part15b.liftZMod2'
    rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k ≤ p.natDegree
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; rw [ite_eq_right (by omega : ¬ (k = j)), mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp only [ZMod.val_zero, Nat.cast_zero]
      refine Finset.sum_eq_zero (fun j hj => by rw [Finset.mem_range] at hj; rw [ite_eq_right (by omega), mul_zero])
  refine ⟨?_, ?_⟩
  · ext k; rw [Polynomial.coeff_map, hcoeff]; exact ZMod.natCast_zmod_val (p.coeff k)
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp

private lemma liftZMod2'_monic_deg {p : (ZMod 2)[X]} (hp : p.Monic) :
    (Char2Chowla.Part15b.liftZMod2' p).Monic ∧
    (Char2Chowla.Part15b.liftZMod2' p).natDegree = p.natDegree := by
  have hle := (liftZMod2'_props p).2
  have hmap := (liftZMod2'_props p).1
  have hge : p.natDegree ≤ (Char2Chowla.Part15b.liftZMod2' p).natDegree := by
    have h := Polynomial.natDegree_map_le (f := Int.castRingHom (ZMod 2))
      (p := Char2Chowla.Part15b.liftZMod2' p)
    rwa [hmap] at h
  have hdeg : (Char2Chowla.Part15b.liftZMod2' p).natDegree = p.natDegree := le_antisymm hle hge
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
  have hval : (Char2Chowla.Part15b.liftZMod2' p).coeff p.natDegree = ((p.coeff p.natDegree).val : ℤ) := by
    unfold Char2Chowla.Part15b.liftZMod2'
    rw [Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single p.natDegree]
    · simp
    · intro j _ hjk; rw [ite_eq_right (by omega : ¬ (p.natDegree = j)), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [hval, Polynomial.coeff_natDegree, hp.leadingCoeff]; decide

private lemma phiDF_add_pow6 (F₁ F₀ W : (ZMod 2)[X]) :
    Char2Chowla.Part17c.phiDF F₁ (F₀ + F₁ ^ 6) W = Char2Chowla.Part17c.phiDF F₁ F₀ W := by
  have hs1 : Char2Chowla.Part5.split1 (F₁ ^ 6) = 0 := by
    have h1 : (Char2Chowla.Part5.split0 (F₁ ^ 6)) ^ 2 +
        Polynomial.X * (Char2Chowla.Part5.split1 (F₁ ^ 6)) ^ 2 =
        (F₁ ^ 3) ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 := by
      rw [← Char2Chowla.Part5.frobenius_split_exists (F₁ ^ 6)]; ring
    exact (Char2Chowla.Part5.frobenius_split_unique (F := F₁ ^ 6) h1).2
  have hadd : Char2Chowla.Part5.split1 (F₀ + F₁ ^ 6) = Char2Chowla.Part5.split1 F₀ := by
    rw [(Char2Chowla.Part17f.split_add F₀ (F₁ ^ 6)).2, hs1, add_zero]
  unfold Char2Chowla.Part17c.phiDF
  rw [hadd]

/-- **Odd-degree global Double-Frobenius phase identity** (coprime locus). -/
theorem odd_muZMod2_prod_eq_phiDF {m : ℕ} {F₁ h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (hF₁m : F₁.Monic) (hF₁d : F₁.natDegree = m)
    (F₀ : Polynomial.degreeLT (ZMod 2) (m + 1)) (hh₀ : h₀.natDegree ≤ m)
    (hcop : IsCoprime F₀.1 F₁) (hcoph : IsCoprime (F₀.1 + h₀) F₁)
    (W Wh : (ZMod 2)[X])
    (hW : F₁ ^ 2 ∣ F₀.1 * W - 1) (hWh : F₁ ^ 2 ∣ (F₀.1 + h₀) * Wh - 1) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.phiDF F₁ F₀.1 W +
          Char2Chowla.Part17c.phiDF F₁ (F₀.1 + h₀) Wh) := by
  have hd1 : 1 ≤ F₁.natDegree := by omega
  set R := F₀.1 %ₘ F₁; set q := F₀.1 /ₘ F₁
  have hF₀eq : F₀.1 = R + F₁ * q := (Polynomial.modByMonic_add_div F₀.1 F₁).symm
  have hcopR : IsCoprime R F₁ := by
    obtain ⟨u, v, huv⟩ := hcop; exact ⟨u, v + q * u, by rw [hF₀eq] at huv; linear_combination huv⟩
  have hcopRh : IsCoprime (R + h₀) F₁ := by
    obtain ⟨u, v, huv⟩ := hcoph; exact ⟨u, v + q * u, by rw [hF₀eq] at huv; linear_combination huv⟩
  obtain ⟨V, hV⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv F₁ R hcopR
  obtain ⟨Vh, hVh⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv F₁ (R + h₀) hcopRh
  have hF₀h : F₀.1 + h₀ = (R + h₀) + F₁ * q := by rw [hF₀eq]; ring
  set W' := V + F₁ * (q + F₁ ^ 5) * V ^ 2
  set Wh' := Vh + F₁ * (q + F₁ ^ 5) * Vh ^ 2
  have hW' : F₁ ^ 2 ∣ (F₀.1 + F₁ ^ 6) * W' - 1 := by
    rw [show F₀.1 + F₁ ^ 6 = R + F₁ * (q + F₁ ^ 5) by rw [hF₀eq]; ring]
    exact Char2Chowla.Part17f.sq_dvd_mul_W_sub_one hV
  have hWh' : F₁ ^ 2 ∣ ((F₀.1 + h₀) + F₁ ^ 6) * Wh' - 1 := by
    rw [show F₀.1 + h₀ + F₁ ^ 6 = (R + h₀) + F₁ * (q + F₁ ^ 5) by rw [hF₀h]; ring]
    exact Char2Chowla.Part17f.sq_dvd_mul_W_sub_one hVh
  have hWdiff : F₁ ^ 2 ∣ W - W' := by
    refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcop.pow_right (n := 2)) ?_
    have e : F₀.1 * (W - W') = (F₀.1 * W - 1) - ((F₀.1 + F₁ ^ 6) * W' - 1) + F₁ ^ 6 * W' := by ring
    rw [e]; exact dvd_add (dvd_sub hW hW') (dvd_mul_of_dvd_left ⟨F₁ ^ 4, by ring⟩ _)
  have hWhdiff : F₁ ^ 2 ∣ Wh - Wh' := by
    refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcoph.pow_right (n := 2)) ?_
    have e : (F₀.1 + h₀) * (Wh - Wh') =
        ((F₀.1 + h₀) * Wh - 1) - (((F₀.1 + h₀) + F₁ ^ 6) * Wh' - 1) + F₁ ^ 6 * Wh' := by ring
    rw [e]; exact dvd_add (dvd_sub hWh hWh') (dvd_mul_of_dvd_left ⟨F₁ ^ 4, by ring⟩ _)
  have hphiW : Char2Chowla.Part17c.phiDF F₁ F₀.1 W = Char2Chowla.Part15b.finTrace F₁ R V (q + F₁ ^ 5) := by
    rw [Char2Chowla.Part17f.phiDF_congr hF₁m hd1 hWdiff, ← phiDF_add_pow6,
      show F₀.1 + F₁ ^ 6 = R + F₁ * (q + F₁ ^ 5) by rw [hF₀eq]; ring,
      ← Char2Chowla.Part17f.finTrace_eq_phiDF hF₁m hd1 hV]
  have hphiWh : Char2Chowla.Part17c.phiDF F₁ (F₀.1 + h₀) Wh =
      Char2Chowla.Part15b.finTrace F₁ (R + h₀) Vh (q + F₁ ^ 5) := by
    rw [Char2Chowla.Part17f.phiDF_congr hF₁m hd1 hWhdiff, ← phiDF_add_pow6,
      show F₀.1 + h₀ + F₁ ^ 6 = (R + h₀) + F₁ * (q + F₁ ^ 5) by rw [hF₀h]; ring,
      ← Char2Chowla.Part17f.finTrace_eq_phiDF hF₁m hd1 hVh]
  set Ft0 := Char2Chowla.Part15b.liftZMod2' F₀.1
  set Ft1 := Char2Chowla.Part15b.liftZMod2' F₁
  set ht0 := Char2Chowla.Part15b.liftZMod2' h₀
  obtain ⟨hFt1m, hFt1d⟩ := liftZMod2'_monic_deg hF₁m
  have hF₀le : F₀.1.natDegree ≤ m := by
    have := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₀.2 (by omega); omega
  have hFt0le : Ft0.natDegree ≤ Ft1.natDegree := by
    rw [hFt1d, hF₁d]; exact le_trans (liftZMod2'_props F₀.1).2 hF₀le
  have hht0le : ht0.natDegree ≤ Ft1.natDegree := by
    rw [hFt1d, hF₁d]; exact le_trans (liftZMod2'_props h₀).2 hh₀
  have hsd := odd_signedDisc_prod_eq_finite_place_mod8 hFt1m (by rw [hFt1d]; exact hd1) hFt0le hht0le
    (liftZMod2'_props F₀.1).1 (liftZMod2'_props F₁).1 (liftZMod2'_props h₀).1 hcop hcoph
  have hphi1 := odd_finite_place_euler_factor_bridge hFt1m (by rw [hFt1d]; exact hd1) hFt0le
    hF₁m hd1 (liftZMod2'_props F₁).1 (by rw [(liftZMod2'_props F₀.1).1, hF₀eq]) hcopR hV
  have hphi2 := odd_finite_place_euler_factor_bridge hFt1m (by rw [hFt1d]; exact hd1)
    (le_trans (Polynomial.natDegree_add_le _ _) (max_le hFt0le hht0le))
    hF₁m hd1 (liftZMod2'_props F₁).1
    (by rw [Polynomial.map_add, (liftZMod2'_props F₀.1).1, (liftZMod2'_props h₀).1, hF₀h]) hcopRh hVh
  have hphi1' : ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA Ft0 Ft1)
      (Char2Chowla.Part15a.frobLift Ft0 Ft1) : ℤ) : ZMod 8) =
      if Char2Chowla.Part15b.finTrace F₁ R V (q + F₁ ^ 5) = 0 then 1 else 5 := hphi1
  have hphi2' : ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (Ft0 + ht0) Ft1)
      (Char2Chowla.Part15a.frobLift (Ft0 + ht0) Ft1) : ℤ) : ZMod 8) =
      if Char2Chowla.Part15b.finTrace F₁ (R + h₀) Vh (q + F₁ ^ 5) = 0 then 1 else 5 := hphi2
  rw [hsd, hphi1', hphi2', Char2Chowla.Part17b.phase_sign_of_euler_factors, hphiW, hphiWh]; rfl

private lemma odd_box_factorization_coprime {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (F₀ : Polynomial.degreeLT (ZMod 2) (m + 1))
    (hcop : IsCoprime F₀.1 F₁.1 ∧ IsCoprime (F₀.1 + h₀) F₁.1) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁.1 h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1),
          Char2Chowla.Part17c.chiP F₁.1 h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  have hF₁0 : F₁.1 ≠ 0 := F₁.2.1.ne_zero
  have hd1 : 1 ≤ F₁.1.natDegree := by rw [F₁.2.2]; exact hm
  set H := Char2Chowla.Part17a.sqfullPart F₁.1
  have hF₁split := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
  have hHsq : H ^ 2 ∣ F₁.1 ^ 2 := ⟨(Char2Chowla.Part17a.sqfreePart F₁.1) ^ 2, by
    conv_lhs => rw [hF₁split]
    ring⟩
  have hG₀ : Char2Chowla.Part5.split0 F₀.1 ^ 2 +
      Polynomial.X * Char2Chowla.Part5.split1 F₀.1 ^ 2 = F₀.1 :=
    (Char2Chowla.Part5.frobenius_split_exists F₀.1).symm
  have hsplit := Char2Chowla.Part17f.split_add F₀.1 h₀
  obtain ⟨W, hW⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv F₁.1 F₀.1 hcop.1
  obtain ⟨Wh, hWh⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv F₁.1 (F₀.1 + h₀) hcop.2
  have hmu := odd_muZMod2_prod_eq_phiDF hm F₁.2.1 F₁.2.2 F₀ hh₀ hcop.1 hcop.2 W Wh hW hWh
  have hcopH : IsCoprime F₀.1 H ∧ IsCoprime (F₀.1 + h₀) H :=
    ⟨by obtain ⟨u, v, huv⟩ := hcop.1; exact ⟨u, v * Char2Chowla.Part17a.sqfreePart F₁.1, by rw [hF₁split] at huv; linear_combination huv⟩,
     by obtain ⟨u, v, huv⟩ := hcop.2; exact ⟨u, v * Char2Chowla.Part17a.sqfreePart F₁.1, by rw [hF₁split] at huv; linear_combination huv⟩⟩
  have hchiH : Char2Chowla.Part17f.chiHcan F₁.1 h₀ (Char2Chowla.Part5.split0 F₀.1)
      (Char2Chowla.Part5.split1 F₀.1) =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.phiH F₁.1 F₀.1 W + Char2Chowla.Part17c.phiH F₁.1 (F₀.1 + h₀) Wh) := by
    unfold Char2Chowla.Part17f.chiHcan; dsimp only
    rw [hG₀, ite_eq_left_of_eq_true _ _ (eq_true hcopH)]
    have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H F₀.1 - W := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcopH.1.pow_right (n := 2)) ?_
      rw [show F₀.1 * (Char2Chowla.Part17f.invHsq H F₀.1 - W) =
        (F₀.1 * Char2Chowla.Part17f.invHsq H F₀.1 - 1) - (F₀.1 * W - 1) by ring]
      exact dvd_sub (Char2Chowla.Part17f.invHsq_spec hcopH.1) (dvd_trans hHsq hW)
    have hW2 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - Wh := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcopH.2.pow_right (n := 2)) ?_
      rw [show (F₀.1 + h₀) * (Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - Wh) =
        ((F₀.1 + h₀) * Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - 1) - ((F₀.1 + h₀) * Wh - 1) by ring]
      exact dvd_sub (Char2Chowla.Part17f.invHsq_spec hcopH.2) (dvd_trans hHsq hWh)
    rw [Char2Chowla.Part17c.phiH_congr (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) F₀.1) hW1,
      Char2Chowla.Part17c.phiH_congr (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) (F₀.1 + h₀)) hW2]
  have hchiP : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1),
      Char2Chowla.Part17c.chiP F₁.1 h₀ P (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.phiP F₁.1 F₀.1 W P + Char2Chowla.Part17c.phiP F₁.1 (F₀.1 + h₀) Wh P) := by
    intro P hPmem
    have hPrime := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
    have hIrrP := Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hPrime
    have hPmon := Char2Chowla.Part17a.monic_of_ne_zero hIrrP.ne_zero
    have hP1 : P ∣ F₁.1 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPrime hF₁0).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).1)
    have hnd1 : ¬ (P ∣ F₀.1) := by
      rintro ⟨s, hs⟩; obtain ⟨u, v, huv⟩ := hcop.1; obtain ⟨t, ht⟩ := hP1
      exact hPrime.not_dvd_one ⟨u * s + v * t, by rw [hs, ht] at huv; linear_combination -huv⟩
    have hnd2 : ¬ (P ∣ F₀.1 + h₀) := by
      rintro ⟨s, hs⟩; obtain ⟨u, v, huv⟩ := hcop.2; obtain ⟨t, ht⟩ := hP1
      exact hPrime.not_dvd_one ⟨u * s + v * t, by rw [hs, ht] at huv; linear_combination -huv⟩
    let _ : Fact (Irreducible P) := ⟨hIrrP⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrrP
    let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPmon
    rw [Char2Chowla.Part17f.chiP_eq_signZ2 hPmon hIrrP
      (Char2Chowla.Part17f.mk_split_ne_zero hnd1) (Char2Chowla.Part17f.mk_split_add_eta_ne_zero hnd2)]
    congr 1
    rw [Char2Chowla.Part17f.phiP_eq_localPhiSimple hF₁0 hd1 hPmem hPmon hIrrP hcop.1 hW,
      Char2Chowla.Part17f.phiP_eq_localPhiSimple hF₁0 hd1 hPmem hPmon hIrrP hcop.2 hWh,
      hsplit.1, hsplit.2]
  rw [hmu, hchiH, Finset.prod_congr rfl hchiP, Char2Chowla.Part17f.prod_signZ2,
    ← Char2Chowla.Part2.signZ2_add]
  refine congrArg Char2Chowla.Part2.signZ2 ?_
  rw [Char2Chowla.Part17c.phiDF_crt_split F₁.1 F₀.1 W hF₁0 hd1,
    Char2Chowla.Part17c.phiDF_crt_split F₁.1 (F₀.1 + h₀) Wh hF₁0 hd1, Finset.sum_add_distrib]; ring

private lemma odd_box_factorization_not_coprime {m : ℕ} {h₀ : (ZMod 2)[X]}
    (F₁ : Char2Chowla.Part16.MonicDeg m) (F₀ : Polynomial.degreeLT (ZMod 2) (m + 1))
    (hcop : ¬ (IsCoprime F₀.1 F₁.1 ∧ IsCoprime (F₀.1 + h₀) F₁.1)) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁.1 h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1),
          Char2Chowla.Part17c.chiP F₁.1 h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  have hF₁0 : F₁.1 ≠ 0 := F₁.2.1.ne_zero
  set H := Char2Chowla.Part17a.sqfullPart F₁.1
  have hG₀ : Char2Chowla.Part5.split0 F₀.1 ^ 2 +
      Polynomial.X * Char2Chowla.Part5.split1 F₀.1 ^ 2 = F₀.1 :=
    (Char2Chowla.Part5.frobenius_split_exists F₀.1).symm
  have hLHS : Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2) = 0 := by
    by_cases h1 : IsCoprime F₀.1 F₁.1
    · have h2 : ¬ IsCoprime (F₀.1 + h₀) F₁.1 := fun h => hcop ⟨h1, h⟩
      rw [show F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2 = (F₀.1 + h₀) ^ 2 + Polynomial.X * F₁.1 ^ 2 by
        rw [CharTwo.add_sq]; ring,
        Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime (F₀.1 + h₀) F₁.1 h2, mul_zero]
    · rw [Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime F₀.1 F₁.1 h1, zero_mul]
  rw [hLHS]; symm
  by_cases hH1 : IsCoprime F₀.1 H
  · by_cases hH2 : IsCoprime (F₀.1 + h₀) H
    · by_cases h1 : IsCoprime F₀.1 F₁.1
      · obtain ⟨P, hIrrP, hPmem, hdvd⟩ := Char2Chowla.Part17f.exists_mem_irredSupp_sqfreePart_dvd
          hF₁0 hH2 (fun h => hcop ⟨h1, h⟩)
        rw [Finset.prod_eq_zero hPmem (Char2Chowla.Part17f.chiP_eq_zero_of_dvd_add hIrrP hdvd), mul_zero]
      · obtain ⟨P, hIrrP, hPmem, hdvd⟩ := Char2Chowla.Part17f.exists_mem_irredSupp_sqfreePart_dvd
          hF₁0 hH1 h1
        rw [Finset.prod_eq_zero hPmem (Char2Chowla.Part17f.chiP_eq_zero_of_dvd hIrrP hdvd), mul_zero]
    · unfold Char2Chowla.Part17f.chiHcan; dsimp only
      rw [hG₀, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hH2 h.2)), zero_mul]
  · unfold Char2Chowla.Part17f.chiHcan; dsimp only
    rw [hG₀, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hH1 h.1)), zero_mul]

/-- **Canonical odd-degree Double-Frobenius CRT factorization** on `V_{m+1}` for every
`F₁ ∈ MonicDeg m` and `h₀` with `h₀.natDegree ≤ m`. -/
theorem odd_box_factorization_canonical {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (F₀ : Polynomial.degreeLT (ZMod 2) (m + 1)) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁.1 h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1),
          Char2Chowla.Part17c.chiP F₁.1 h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  by_cases hcop : IsCoprime F₀.1 F₁.1 ∧ IsCoprime (F₀.1 + h₀) F₁.1
  · exact odd_box_factorization_coprime hm F₁ hh₀ F₀ hcop
  · exact odd_box_factorization_not_coprime F₁ F₀ hcop

end OddLocalization

end Char2Chowla.Part20a1
