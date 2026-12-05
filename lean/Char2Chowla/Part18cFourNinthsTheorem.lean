/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part18aFullModulusParsevalOneThird
import Char2Chowla.Part18b3EvenDegFiveNinths

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 18c: Unconditional `-(4/9) + ε` Theorem 1.1 over `(ZMod 2)[X]`

This module formalizes **Open Problem `(O5)`**, upgrading the unconditional zero-extra-hypothesis
full-space even-degree binary Chowla theorem over `(ZMod 2)[X]` from `-(1/3) + ε` (`Part18a`)
to **`-(4/9) + ε`**.

It combines:
* `Char2Chowla.Part18b3.sum_abs_localWalsh_five_ninths`: the parity-free local `L¹ ≤ 5/9`
  Walsh bound at every monic irreducible `P ∥ F₁` with `P ∤ h₀` (both odd and even `deg P`);
* `Char2Chowla.Part18a`: the full-modulus Parseval bound `sum_abs_localWalsh_le_cube` on the
  squarefull part `H`, the shifted Region III/IV cutoff `L_k - h*`, the deterministic five-region
  partition `four_region_full_space_even_decomposition_full`, and the `36/100` Rankin tail;
* `Char2Chowla.Part17a.smooth_factor_average_zmod2` instantiated at `c = 5/9`, giving saving
  `1 - c = 4/9` on Region IV while Regions 0, I, II, III and the Region IV Rankin tail remain
  `O(m^{-1}) ≪ m^{-(4/9) + ε}`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

open Polynomial Finset

namespace Char2Chowla.Part18c

/-! ## §1. Canonical Double-Frobenius CRT factorization with `5/9` local Walsh bound -/

section CanonicalFactorization

open scoped Classical

private lemma chiHcan_modByMonic_and_abs (F₁ h₀ : (ZMod 2)[X]) :
    (∀ A B, Char2Chowla.Part17f.chiHcan F₁ h₀ A B =
      Char2Chowla.Part17f.chiHcan F₁ h₀
        (A %ₘ Char2Chowla.Part17a.sqfullPart F₁)
        (B %ₘ Char2Chowla.Part17a.sqfullPart F₁)) ∧
    (∀ A B, |Char2Chowla.Part17f.chiHcan F₁ h₀ A B| ≤ 1) := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  constructor
  · intro A B
    set G := A ^ 2 + Polynomial.X * B ^ 2
    set G' := (A %ₘ H) ^ 2 + Polynomial.X * (B %ₘ H) ^ 2
    have hA : H ^ 1 ∣ A - A %ₘ H := by
      rw [pow_one]; exact Char2Chowla.Part17c.dvd_sub_modByMonic_char2 A H
    have hB : H ^ 1 ∣ B - B %ₘ H := by
      rw [pow_one]; exact Char2Chowla.Part17c.dvd_sub_modByMonic_char2 B H
    have hGG' : H ^ 2 ∣ G - G' :=
      (Char2Chowla.Part2.double_frobenius_congruence_lift H A (A %ₘ H) B (B %ₘ H) 1 hA hB).1
    have hGG'' : H ^ 2 ∣ (G + h₀) - (G' + h₀) := by
      simpa [show (G + h₀) - (G' + h₀) = G - G' by ring] using hGG'
    have hc1 : IsCoprime G H ↔ IsCoprime G' H :=
      Char2Chowla.Part17f.isCoprime_of_dvd_sub
        (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG')
    have hc2 : IsCoprime (G + h₀) H ↔ IsCoprime (G' + h₀) H :=
      Char2Chowla.Part17f.isCoprime_of_dvd_sub
        (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG'')
    unfold Char2Chowla.Part17f.chiHcan; dsimp only
    by_cases h : IsCoprime G H ∧ IsCoprime (G + h₀) H
    · have h' : IsCoprime G' H ∧ IsCoprime (G' + h₀) H := ⟨hc1.mp h.1, hc2.mp h.2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
      refine congrArg Char2Chowla.Part2.signZ2 ?_
      have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H G - Char2Chowla.Part17f.invHsq H G' := by
        refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.1.pow_right (n := 2)) ?_
        have e : G * (Char2Chowla.Part17f.invHsq H G - Char2Chowla.Part17f.invHsq H G') =
            (G * Char2Chowla.Part17f.invHsq H G - 1) -
              (G' * Char2Chowla.Part17f.invHsq H G' - 1) -
              (G - G') * Char2Chowla.Part17f.invHsq H G' := by ring
        rw [e]
        exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.1)
          (Char2Chowla.Part17f.invHsq_spec h'.1)) (dvd_mul_of_dvd_left hGG' _)
      have hW2 : H ^ 2 ∣
          Char2Chowla.Part17f.invHsq H (G + h₀) - Char2Chowla.Part17f.invHsq H (G' + h₀) := by
        refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.2.pow_right (n := 2)) ?_
        have e : (G + h₀) * (Char2Chowla.Part17f.invHsq H (G + h₀) -
              Char2Chowla.Part17f.invHsq H (G' + h₀)) =
            ((G + h₀) * Char2Chowla.Part17f.invHsq H (G + h₀) - 1) -
              ((G' + h₀) * Char2Chowla.Part17f.invHsq H (G' + h₀) - 1) -
              ((G + h₀) - (G' + h₀)) * Char2Chowla.Part17f.invHsq H (G' + h₀) := by ring
        rw [e]
        exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.2)
          (Char2Chowla.Part17f.invHsq_spec h'.2)) (dvd_mul_of_dvd_left hGG'' _)
      rw [Char2Chowla.Part17c.phiH_congr hGG' hW1, Char2Chowla.Part17c.phiH_congr hGG'' hW2]
    · have h' : ¬ (IsCoprime G' H ∧ IsCoprime (G' + h₀) H) := fun ⟨h1, h2⟩ =>
        h ⟨hc1.mpr h1, hc2.mpr h2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  · intro A B; unfold Char2Chowla.Part17f.chiHcan; dsimp only
    split_ifs <;> simp [Char2Chowla.Part2.abs_signZ2]

private lemma box_factorization_coprime {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree)
    (F₀ : Char2Chowla.Part16.MonicDeg m)
    (hcop : IsCoprime F₀.1 F₁ ∧ IsCoprime (F₀.1 + h₀) F₁) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hF₁split := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁
  have hHsq : H ^ 2 ∣ F₁ ^ 2 := ⟨(Char2Chowla.Part17a.sqfreePart F₁) ^ 2, by
    conv_lhs => rw [hF₁split]
    ring⟩
  have hG₀ : Char2Chowla.Part5.split0 F₀.1 ^ 2 +
      Polynomial.X * Char2Chowla.Part5.split1 F₀.1 ^ 2 = F₀.1 :=
    (Char2Chowla.Part5.frobenius_split_exists F₀.1).symm
  have hsplit := Char2Chowla.Part17f.split_add F₀.1 h₀
  obtain ⟨W, hW⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv F₁ F₀.1 hcop.1
  obtain ⟨Wh, hWh⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv F₁ (F₀.1 + h₀) hcop.2
  have hmu := Char2Chowla.Part17f.muZMod2_prod_eq_phiDF F₀ hF₁ hd1 hdm hmh hcop.1 hcop.2 W Wh hW hWh
  have hcopH : IsCoprime F₀.1 H ∧ IsCoprime (F₀.1 + h₀) H := by
    constructor
    · obtain ⟨u, v, huv⟩ := hcop.1
      refine ⟨u, v * Char2Chowla.Part17a.sqfreePart F₁, ?_⟩
      rw [hF₁split] at huv; linear_combination huv
    · obtain ⟨u, v, huv⟩ := hcop.2
      refine ⟨u, v * Char2Chowla.Part17a.sqfreePart F₁, ?_⟩
      rw [hF₁split] at huv; linear_combination huv
  have hchiH : Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
      (Char2Chowla.Part5.split1 F₀.1) =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.phiH F₁ F₀.1 W + Char2Chowla.Part17c.phiH F₁ (F₀.1 + h₀) Wh) := by
    unfold Char2Chowla.Part17f.chiHcan; dsimp only
    rw [hG₀, ite_eq_left_of_eq_true _ _ (eq_true hcopH)]
    have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H F₀.1 - W := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcopH.1.pow_right (n := 2)) ?_
      have e : F₀.1 * (Char2Chowla.Part17f.invHsq H F₀.1 - W) =
          (F₀.1 * Char2Chowla.Part17f.invHsq H F₀.1 - 1) - (F₀.1 * W - 1) := by ring
      rw [e]; exact dvd_sub (Char2Chowla.Part17f.invHsq_spec hcopH.1) (dvd_trans hHsq hW)
    have hW2 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - Wh := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcopH.2.pow_right (n := 2)) ?_
      have e : (F₀.1 + h₀) * (Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - Wh) =
          ((F₀.1 + h₀) * Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - 1) -
            ((F₀.1 + h₀) * Wh - 1) := by ring
      rw [e]; exact dvd_sub (Char2Chowla.Part17f.invHsq_spec hcopH.2) (dvd_trans hHsq hWh)
    rw [Char2Chowla.Part17c.phiH_congr (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) F₀.1) hW1,
      Char2Chowla.Part17c.phiH_congr (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) (F₀.1 + h₀)) hW2]
  have hchiP : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
      Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.phiP F₁ F₀.1 W P + Char2Chowla.Part17c.phiP F₁ (F₀.1 + h₀) Wh P) := by
    intro P hPmem
    have hPrime : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
    have hIrrP : Irreducible P := Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hPrime
    have hPmon : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrrP.ne_zero
    have hP1 : P ∣ F₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos hPrime hF₁).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
        (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).1)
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
      (Char2Chowla.Part17f.mk_split_ne_zero hnd1)
      (Char2Chowla.Part17f.mk_split_add_eta_ne_zero hnd2)]
    congr 1
    rw [Char2Chowla.Part17f.phiP_eq_localPhiSimple hF₁ hd1 hPmem hPmon hIrrP hcop.1 hW,
      Char2Chowla.Part17f.phiP_eq_localPhiSimple hF₁ hd1 hPmem hPmon hIrrP hcop.2 hWh,
      hsplit.1, hsplit.2]
  rw [hmu, hchiH, Finset.prod_congr rfl hchiP, Char2Chowla.Part17f.prod_signZ2,
    ← Char2Chowla.Part2.signZ2_add]
  refine congrArg Char2Chowla.Part2.signZ2 ?_
  rw [Char2Chowla.Part17c.phiDF_crt_split F₁ F₀.1 W hF₁ hd1,
    Char2Chowla.Part17c.phiDF_crt_split F₁ (F₀.1 + h₀) Wh hF₁ hd1, Finset.sum_add_distrib]
  ring

private lemma box_factorization_not_coprime {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (F₀ : Char2Chowla.Part16.MonicDeg m)
    (hcop : ¬ (IsCoprime F₀.1 F₁ ∧ IsCoprime (F₀.1 + h₀) F₁)) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hG₀ : Char2Chowla.Part5.split0 F₀.1 ^ 2 +
      Polynomial.X * Char2Chowla.Part5.split1 F₀.1 ^ 2 = F₀.1 :=
    (Char2Chowla.Part5.frobenius_split_exists F₀.1).symm
  have hLHS : Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) = 0 := by
    by_cases h1 : IsCoprime F₀.1 F₁
    · have h2 : ¬ IsCoprime (F₀.1 + h₀) F₁ := fun h => hcop ⟨h1, h⟩
      have heq : F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2 =
          (F₀.1 + h₀) ^ 2 + Polynomial.X * F₁ ^ 2 := by rw [CharTwo.add_sq]; ring
      rw [heq, Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime (F₀.1 + h₀) F₁ h2, mul_zero]
    · rw [Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime F₀.1 F₁ h1, zero_mul]
  rw [hLHS]; symm
  by_cases hH1 : IsCoprime F₀.1 H
  · by_cases hH2 : IsCoprime (F₀.1 + h₀) H
    · by_cases h1 : IsCoprime F₀.1 F₁
      · obtain ⟨P, hIrrP, hPmem, hdvd⟩ := Char2Chowla.Part17f.exists_mem_irredSupp_sqfreePart_dvd
          hF₁ hH2 (fun h => hcop ⟨h1, h⟩)
        rw [Finset.prod_eq_zero hPmem (Char2Chowla.Part17f.chiP_eq_zero_of_dvd_add hIrrP hdvd),
          mul_zero]
      · obtain ⟨P, hIrrP, hPmem, hdvd⟩ := Char2Chowla.Part17f.exists_mem_irredSupp_sqfreePart_dvd
          hF₁ hH1 h1
        rw [Finset.prod_eq_zero hPmem (Char2Chowla.Part17f.chiP_eq_zero_of_dvd hIrrP hdvd),
          mul_zero]
    · have hch : Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
          (Char2Chowla.Part5.split1 F₀.1) = 0 := by
        unfold Char2Chowla.Part17f.chiHcan; dsimp only
        rw [hG₀, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hH2 h.2))]
      rw [hch, zero_mul]
  · have hch : Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) = 0 := by
      unfold Char2Chowla.Part17f.chiHcan; dsimp only
      rw [hG₀, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hH1 h.1))]
    rw [hch, zero_mul]

/-- **Canonical Double-Frobenius CRT factorization** of the monic degree-`m` box integrand into
`Part17f.chiHcan` and `Part17c.chiP`. -/
theorem box_factorization_canonical {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree)
    (F₀ : Char2Chowla.Part16.MonicDeg m) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  by_cases hcop : IsCoprime F₀.1 F₁ ∧ IsCoprime (F₀.1 + h₀) F₁
  · exact box_factorization_coprime hF₁ hd1 hdm hmh F₀ hcop
  · exact box_factorization_not_coprime hF₁ F₀ hcop

/-- **Local `L^∞` and parity-free `L¹ ≤ 5/9` Walsh bounds** for `Part17c.chiP` at any simple
irreducible divisor `P ∥ F₁` with `P ∤ h₀`. -/
theorem localWalsh_bounds_fiveNinths {F₁ h₀ P : (ZMod 2)[X]} (hF₁ : F₁ ≠ 0)
    (hPmem : P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁))
    (hh0 : ¬ (P ∣ h₀)) :
    (∀ u t : (ZMod 2)[X],
      |Char2Chowla.Part17e.localWalsh P (Char2Chowla.Part17c.chiP F₁ h₀) u t| ≤
        4 * (2 : ℤ) ^ P.natDegree) ∧
    ((∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
          (|Char2Chowla.Part17e.localWalsh P (Char2Chowla.Part17c.chiP F₁ h₀) u.1 t.1| : ℝ)) ≤
      (5 / 9 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree)) := by
  have hPrime : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
  have hIrr : Irreducible P := Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hPrime
  have hPmon : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero
  have hdeg : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  have hP1 : P ∣ F₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos hPrime hF₁).mpr
    (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
      (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).1)
  have hP2 : ¬ (P ^ 2 ∣ F₁) := fun h => by
    have h2 := (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPrime hF₁ 2).mp h
    have hm1 : Char2Chowla.Part17a.mult F₁ P = 1 :=
      (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).2
    omega
  refine ⟨fun u t => ?_, Char2Chowla.Part18b3.sum_abs_localWalsh_five_ninths hPmon hIrr hP1 hP2 hh0⟩
  have hb : Char2Chowla.Part17g.LocalWalshBounds P (Char2Chowla.Part17c.chiP F₁ h₀) := by
    intro hP' hIrr'
    let _ : Fact (Irreducible P) := ⟨hIrr'⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr'
    let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP'
    exact ⟨Char2Chowla.Part17c.walsh_chiP_abs_le_explicit F₁ h₀ P hP' hdeg hIrr' hh0 hP1 hP2,
      Char2Chowla.Part17c.walsh_chiP_l1_two_thirds F₁ h₀ P hP' hdeg hIrr' hh0 hP1 hP2⟩
  exact Char2Chowla.Part17g.abs_localWalsh_le_four hPmon hdeg hIrr
    (Char2Chowla.Part17c.chiP F₁ h₀) hb u t

end CanonicalFactorization

/-! ## §2. Full-modulus Region IV fibre Plancherel bound with `c = 5/9` -/

section FiberPlancherelFiveNinths

open scoped Classical

private lemma sqfree_irredSupp_props {F₁ : (ZMod 2)[X]} (hF₁0 : F₁ ≠ 0) :
    let H := Char2Chowla.Part17a.sqfullPart F₁
    let M := Char2Chowla.Part17a.sqfreePart F₁
    let S' := Char2Chowla.Part17a.irredSupp M
    M = ∏ P ∈ S', P ∧
    (∀ P ∈ S', Prime P) ∧
    (∀ P ∈ S', P.Monic) ∧
    (∀ P ∈ S', 1 ≤ P.natDegree) ∧
    (∀ P ∈ S', ∀ Q ∈ S', P ≠ Q → IsCoprime P Q) ∧
    H ∉ S' ∧
    (∀ P ∈ S', IsCoprime H P) := by
  intro H M S'
  have hM0 : M ≠ 0 := Char2Chowla.Part17a.sqfreePart_ne_zero F₁
  have hS'eq : S' = (Char2Chowla.Part17a.irredSupp F₁).filter
      (fun P => Char2Chowla.Part17a.mult F₁ P = 1) := by
    ext P
    simp only [Finset.mem_filter, S', Char2Chowla.Part17a.irredSupp, Multiset.mem_toFinset,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hM0,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hF₁0]
    exact ⟨fun ⟨hP, hd⟩ => ⟨⟨hP, (Char2Chowla.Part17a.dvd_iff_mult_pos hP hF₁0).mpr (by
        have := (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mp hd; omega)⟩,
        (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mp hd⟩,
      fun ⟨⟨hP, _⟩, hm1⟩ => ⟨hP, (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mpr hm1⟩⟩
  have hMprod : M = ∏ P ∈ S', P := by rw [hS'eq]; exact Char2Chowla.Part17a.sqfreePart_eq_prod_filter F₁
  have hS'prime : ∀ P ∈ S', Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS'monic : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hS'prime P hP).ne_zero
  have hS'deg : ∀ P ∈ S', 1 ≤ P.natDegree := fun P hP => Irreducible.natDegree_pos (hS'prime P hP).irreducible
  have hS'cop : ∀ P ∈ S', ∀ Q ∈ S', P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne => by
    refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (hS'prime P hP).ne_zero).mpr
      (fun D hD1 hD2 hDp => hne ((Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hS'prime P hP) hD1).symm.trans
        (Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hS'prime Q hQ) hD2))) |>.isCoprime
  have hHcop : ∀ P ∈ S', IsCoprime H P := fun P hP => by
    obtain ⟨c, hc⟩ : P ∣ M := by rw [hMprod]; exact Finset.dvd_prod_of_mem (fun Q => Q) hP
    obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁
    change a₀ * M + b₀ * H = 1 at hab
    exact ⟨b₀, a₀ * c, by rw [hc] at hab; linear_combination hab⟩
  have hHnotmem : H ∉ S' := fun hmem => by
    obtain ⟨c, hc⟩ : H ∣ M := by rw [hMprod]; exact Finset.dvd_prod_of_mem (fun Q => Q) hmem
    obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁
    change a₀ * M + b₀ * H = 1 at hab
    have hunit : IsUnit H := isUnit_of_dvd_one ⟨a₀ * c + b₀, by rw [← hab, hc]; ring⟩
    exact (hS'prime H hmem).not_isUnit hunit
  exact ⟨hMprod, hS'prime, hS'monic, hS'deg, hS'cop, hHnotmem, hHcop⟩

private lemma walsh2_crt_factor_bound {F₁ h₀ : (ZMod 2)[X]} (hF₁0 : F₁ ≠ 0) :
    let H := Char2Chowla.Part17a.sqfullPart F₁
    let S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)
    let chiH := Char2Chowla.Part17f.chiHcan F₁ h₀
    let chiP := Char2Chowla.Part17c.chiP F₁ h₀
    let φ : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => chiH A B * ∏ P ∈ S', chiP P A B
    ∃ e : (ZMod 2)[X] → (ZMod 2)[X],
      (∀ P ∈ S', ∃ Q, (e P * Q) %ₘ P = 1) ∧
      (1 ≤ H.natDegree → ∃ Q, (e H * Q) %ₘ H = 1) ∧
      ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F₁ φ v w| ≤
        |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) ((v * e H) %ₘ H) ((w * e H) %ₘ H)| *
          ∏ P ∈ S', |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := by
  intro H S' chiH chiP φ
  obtain ⟨hMprod, _, hS'monic, hS'deg, hS'cop, hHnotmem, hHcop⟩ := sqfree_irredSupp_props hF₁0
  have hHnotmem' : H ∉ S' := hHnotmem
  have hHmonic : H.Monic := Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero F₁)
  have hfacF : F₁ = Char2Chowla.Part17a.sqfreePart F₁ * H := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
  have hHper : ∀ A B, chiH A B = chiH (A %ₘ H) (B %ₘ H) := (chiHcan_modByMonic_and_abs F₁ h₀).1
  by_cases hH1' : 1 ≤ H.natDegree
  · let χ' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P => if P = H then chiH else chiP P
    have hmonic' : ∀ P ∈ insert H S', P.Monic := fun P hP => by
      rcases Finset.mem_insert.mp hP with rfl | hP'
      · exact hHmonic
      · exact hS'monic P hP'
    have hdeg' : ∀ P ∈ insert H S', 1 ≤ P.natDegree := fun P hP => by
      rcases Finset.mem_insert.mp hP with rfl | hP'
      · exact hH1'
      · exact hS'deg P hP'
    have hcop' : ∀ P ∈ insert H S', ∀ Q ∈ insert H S', P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne => by
      rcases Finset.mem_insert.mp hP with rfl | hP'
      · rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · exact absurd rfl hne
        · exact hHcop Q hQ'
      · rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · exact (hHcop P hP').symm
        · exact hS'cop P hP' Q hQ' hne
    have hper' : ∀ P ∈ insert H S', ∀ A B, χ' P A B = χ' P (A %ₘ P) (B %ₘ P) := fun P hP A B => by
      rcases Finset.mem_insert.mp hP with rfl | hP'
      · simp only [χ', ↓reduceIte]; exact hHper A B
      · have hne : P ≠ H := fun h => hHnotmem' (h ▸ hP')
        simp only [χ', hne, ↓reduceIte]; exact Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P A B
    have hprod' : ∏ P ∈ insert H S', P = F₁ := by
      calc ∏ P ∈ insert H S', P = H * ∏ P ∈ S', P := Finset.prod_insert hHnotmem'
        _ = H * Char2Chowla.Part17a.sqfreePart F₁ := by rw [← hMprod]
        _ = F₁ := (mul_comm _ _).trans hfacF.symm
    have hχ'prod : ∀ A B, ∏ P ∈ insert H S', χ' P A B = φ A B := fun A B => by
      rw [Finset.prod_insert hHnotmem']; dsimp only [χ', φ]; simp only [↓reduceIte]
      congr 1; refine Finset.prod_congr rfl (fun P hP => by
        have hne : P ≠ H := fun h => hHnotmem' (h ▸ hP); simp only [hne, ↓reduceIte])
    obtain ⟨e, he, hfac'⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization
      (insert H S') χ' hmonic' hdeg' hcop' hper'
    refine ⟨e, fun P hP => he P (Finset.mem_insert_of_mem hP),
      fun _ => he H (Finset.mem_insert_self H S'), fun v w => ?_⟩
    have hcw : Char2Chowla.Part17g.walsh2 F₁ φ v w = Char2Chowla.Part17e.crtWalsh (insert H S') χ' v w := by
      unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh
      rw [congrArg Polynomial.natDegree hprod'.symm, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [hχ'prod a.1 b.1]
      exact (congrArg (fun q : (ZMod 2)[X] => φ a.1 b.1 * Char2Chowla.Part17d.resChar q (v * a.1) *
        Char2Chowla.Part17d.resChar q (w * b.1)) hprod').symm
    rw [hcw, hfac' v w, Finset.prod_insert hHnotmem', abs_mul, Finset.abs_prod]
    have hHfac : Char2Chowla.Part17e.localWalsh H χ' ((v * e H) %ₘ H) ((w * e H) %ₘ H) =
        Char2Chowla.Part17e.localWalsh H (fun _ => chiH) ((v * e H) %ₘ H) ((w * e H) %ₘ H) := by
      unfold Char2Chowla.Part17e.localWalsh; simp [χ']
    have hPfac : ∀ P ∈ S', Char2Chowla.Part17e.localWalsh P χ' ((v * e P) %ₘ P) ((w * e P) %ₘ P) =
        Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P) := fun P hP => by
      have hne : P ≠ H := fun h => hHnotmem' (h ▸ hP)
      unfold Char2Chowla.Part17e.localWalsh; simp [χ', hne]
    rw [hHfac, Finset.prod_congr rfl (fun P hP => by rw [hPfac P hP])]
  · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
    have hφ1 : ∀ A B, φ A B = chiH 0 0 * ∏ P ∈ S', chiP P A B := fun A B => by
      dsimp only [φ]; rw [hHper A B, hH11, Polynomial.modByMonic_one, Polynomial.modByMonic_one]
    have hMeq : ∏ P ∈ S', P = F₁ := by
      calc ∏ P ∈ S', P = Char2Chowla.Part17a.sqfreePart F₁ := hMprod.symm
        _ = Char2Chowla.Part17a.sqfreePart F₁ * H := by rw [hH11, mul_one]
        _ = F₁ := hfacF.symm
    obtain ⟨e, he, hfac'⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S' chiP
      hS'monic hS'deg hS'cop (fun P _ => Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P)
    refine ⟨e, he, fun h => absurd h (by omega), fun v w => ?_⟩
    have hcw : Char2Chowla.Part17g.walsh2 F₁ φ v w = chiH 0 0 * Char2Chowla.Part17e.crtWalsh S' chiP v w := by
      unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh
      rw [congrArg Polynomial.natDegree hMeq.symm, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_); rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [hφ1 a.1 b.1]
      have hr := (congrArg (fun q : (ZMod 2)[X] =>
        (chiH 0 0 * ∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar q (v * a.1) *
          Char2Chowla.Part17d.resChar q (w * b.1)) hMeq).symm
      rw [hr]; ring
    rw [hcw, hfac' v w, abs_mul, Finset.abs_prod, hH11, Char2Chowla.Part18a.abs_localWalsh_one]

private lemma fiber_crt_sum_H_D1 {F₁ h₀ : (ZMod 2)[X]} (hF₁0 : F₁ ≠ 0)
    {y nA nB : ℕ}
    (e : (ZMod 2)[X] → (ZMod 2)[X])
    (he : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
      ∃ Q, (e P * Q) %ₘ P = 1)
    (heH : 1 ≤ (Char2Chowla.Part17a.sqfullPart F₁).natDegree →
      ∃ Q, (e (Char2Chowla.Part17a.sqfullPart F₁) * Q) %ₘ Char2Chowla.Part17a.sqfullPart F₁ = 1)
    (hD₁HdegA : (Char2Chowla.Part17a.sqfullPart F₁).natDegree +
      ∑ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
        (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y), P.natDegree ≤ nA)
    (hD₁HdegB : (Char2Chowla.Part17a.sqfullPart F₁).natDegree +
      ∑ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
        (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y), P.natDegree ≤ nB) :
    let H := Char2Chowla.Part17a.sqfullPart F₁
    let D₁ := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y)
    let sumD₁ := ∑ P ∈ D₁, P.natDegree
    let chiH := Char2Chowla.Part17f.chiHcan F₁ h₀
    let chiP := Char2Chowla.Part17c.chiP F₁ h₀
    (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
      |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) ((v.1 * e H) %ₘ H) ((w.1 * e H) %ₘ H)| *
        ∏ P ∈ D₁, |Char2Chowla.Part17e.localWalsh P chiP ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)|) ≤
      (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
        ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
  intro H D₁ sumD₁ chiH chiP
  obtain ⟨_, hS'prime, hS'monic, hS'deg, hS'cop, hHnotmem, hHcop⟩ := sqfree_irredSupp_props hF₁0
  have hH0 : H ≠ 0 := Char2Chowla.Part17a.sqfullPart_ne_zero F₁
  have hHmonic : H.Monic := Char2Chowla.Part17a.monic_of_ne_zero hH0
  have hHsup := (chiHcan_modByMonic_and_abs F₁ h₀).2
  have hδ₁ : (∏ P ∈ D₁, P).natDegree = sumD₁ :=
    Polynomial.natDegree_prod_of_monic D₁ (fun P => P) (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
  by_cases hH1' : 1 ≤ H.natDegree
  · have hHne : H ∉ D₁ := fun h => hHnotmem (Finset.mem_filter.mp h).1
    have hinsdeg : (∏ P ∈ insert H D₁, P).natDegree = H.natDegree + sumD₁ := by
      rw [Finset.prod_insert hHne, Polynomial.natDegree_mul hH0
        (Finset.prod_ne_zero_iff.mpr (fun P hP => (hS'prime P (Finset.mem_filter.mp hP).1).ne_zero)), hδ₁]
    let χ'' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P => if P = H then chiH else chiP P
    have hLw : ∀ u t : (ZMod 2)[X],
        Char2Chowla.Part17e.localWalsh H χ'' u t = Char2Chowla.Part17e.localWalsh H (fun _ => chiH) u t :=
      fun u t => by unfold Char2Chowla.Part17e.localWalsh; simp [χ'']
    have hLw' : ∀ P ∈ D₁, ∀ u t : (ZMod 2)[X],
        Char2Chowla.Part17e.localWalsh P χ'' u t = Char2Chowla.Part17e.localWalsh P chiP u t := fun P hP u t => by
      have hne : P ≠ H := fun h => hHne (h ▸ hP)
      unfold Char2Chowla.Part17e.localWalsh; simp [χ'', hne]
    have hnA' : (∏ P ∈ insert H D₁, P).natDegree ≤ nA := by rw [hinsdeg]; exact hD₁HdegA
    have hnB' : (∏ P ∈ insert H D₁, P).natDegree ≤ nB := by rw [hinsdeg]; exact hD₁HdegB
    have h := Char2Chowla.Part17g.sum_prod_unit_modByMonic_two (n₁ := nA) (n₂ := nB) (insert H D₁)
      (fun P hP => by rcases Finset.mem_insert.mp hP with rfl | hP'; exacts [hHmonic, hS'monic P (Finset.mem_filter.mp hP').1])
      (fun P hP => by rcases Finset.mem_insert.mp hP with rfl | hP'; exacts [hH1', hS'deg P (Finset.mem_filter.mp hP').1])
      (fun P hP Q hQ hne => by
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact absurd rfl hne
          · exact hHcop Q (Finset.mem_filter.mp hQ').1
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact (hHcop P (Finset.mem_filter.mp hP').1).symm
          · exact hS'cop P (Finset.mem_filter.mp hP').1 Q (Finset.mem_filter.mp hQ').1 hne)
      e (fun P hP => by rcases Finset.mem_insert.mp hP with rfl | hP'; exacts [heH hH1', he P (Finset.mem_filter.mp hP').1])
      hnA' hnB'
      (fun P u t => |Char2Chowla.Part17e.localWalsh P χ'' u t|)
    rw [hinsdeg] at h
    have hlhs : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
        ∏ P ∈ insert H D₁, |Char2Chowla.Part17e.localWalsh P χ'' ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)|) =
        ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) ((v.1 * e H) %ₘ H) ((w.1 * e H) %ₘ H)| *
            ∏ P ∈ D₁, |Char2Chowla.Part17e.localWalsh P chiP ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)| :=
      Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => by
        rw [Finset.prod_insert hHne, hLw, Finset.prod_congr rfl (fun P hP => by rw [hLw' P hP])]))
    have hrhs : (∏ P ∈ insert H D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree, |Char2Chowla.Part17e.localWalsh P χ'' u.1 t.1|) =
        (∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree, ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
          |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) u.1 t.1|) *
        ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree, |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
      rw [Finset.prod_insert hHne,
        Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t _ => by rw [hLw])),
        Finset.prod_congr rfl (fun P hP => Finset.sum_congr rfl (fun u _ =>
          Finset.sum_congr rfl (fun t _ => by rw [hLw' P hP])))]
    have hLH : (∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
        ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
          |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) u.1 t.1|) ≤ (2 : ℤ) ^ (3 * H.natDegree) := by
      exact_mod_cast Char2Chowla.Part18a.sum_abs_localWalsh_le_cube hHmonic hH1' (fun _ => chiH) hHsup
    rw [hlhs, hrhs] at h; rw [h, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLH
      (Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))))
      (by positivity)
  · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
    have hnA' : (∏ P ∈ D₁, P).natDegree ≤ nA := by rw [hδ₁]; change H.natDegree + sumD₁ ≤ nA at hD₁HdegA; omega
    have hnB' : (∏ P ∈ D₁, P).natDegree ≤ nB := by rw [hδ₁]; change H.natDegree + sumD₁ ≤ nB at hD₁HdegB; omega
    have h := Char2Chowla.Part17g.sum_prod_unit_modByMonic_two (n₁ := nA) (n₂ := nB) D₁
      (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
      (fun P hP => hS'deg P (Finset.mem_filter.mp hP).1)
      (fun P hP Q hQ hne => hS'cop P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 hne)
      e (fun P hP => he P (Finset.mem_filter.mp hP).1)
      hnA' hnB'
      (fun P u t => |Char2Chowla.Part17e.localWalsh P chiP u t|)
    rw [hδ₁] at h
    calc (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) ((v.1 * e H) %ₘ H) ((w.1 * e H) %ₘ H)| *
            ∏ P ∈ D₁, |Char2Chowla.Part17e.localWalsh P chiP ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)|)
        ≤ ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            ∏ P ∈ D₁, |Char2Chowla.Part17e.localWalsh P chiP ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)| :=
          Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => by
            have h1 : |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) ((v.1 * e H) %ₘ H) ((w.1 * e H) %ₘ H)| ≤ 1 := by
              rw [hH11, Char2Chowla.Part18a.abs_localWalsh_one]; exact hHsup 0 0
            simpa using mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg (fun _ _ => abs_nonneg _))))
      _ = (2 : ℤ) ^ (nA + nB - 2 * sumD₁) *
            ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree, |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := h
      _ = _ := by rw [hH11, Polynomial.natDegree_one]; simp

private lemma split_S'_estimates {F₁ h₀ : (ZMod 2)[X]} (hF₁0 : F₁ ≠ 0) (hh₀ : h₀ ≠ 0)
    {m y : ℕ} (hy : 1 ≤ y) (hF₁lt : F₁.natDegree < m) :
    let S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)
    let Bad := S'.filter (fun P => P ∣ h₀)
    let D₁ := S'.filter (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y)
    let D₂ := S'.filter (fun P => ¬ (P ∣ h₀) ∧ ¬ (P.natDegree ≤ y))
    (∑ P ∈ Bad, P.natDegree) + (∑ P ∈ D₁, P.natDegree) + (∑ P ∈ D₂, P.natDegree) =
      (Char2Chowla.Part17a.sqfreePart F₁).natDegree ∧
    (∑ P ∈ Bad, P.natDegree) ≤ h₀.natDegree ∧
    (∑ P ∈ D₁, P.natDegree) ≤ (Char2Chowla.Part17a.smoothAllPart y F₁).natDegree ∧
    D₂.card ≤ m / (y + 1) ∧
    D₁.card = Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁) := by
  intro S' Bad D₁ D₂
  obtain ⟨hMprod, hS'prime, hS'monic, _, _, _, _⟩ := sqfree_irredSupp_props hF₁0
  have hM0 : Char2Chowla.Part17a.sqfreePart F₁ ≠ 0 := Char2Chowla.Part17a.sqfreePart_ne_zero F₁
  have hS'split : S' = Bad ∪ (D₁ ∪ D₂) := by
    ext P; simp only [Bad, D₁, D₂, Finset.mem_union, Finset.mem_filter]; tauto
  have hd1 : Disjoint Bad (D₁ ∪ D₂) := Finset.disjoint_left.mpr (fun P h1 h2 => by
    simp only [Bad, D₁, D₂, Finset.mem_filter, Finset.mem_union] at h1 h2; tauto)
  have hd2 : Disjoint D₁ D₂ := Finset.disjoint_left.mpr (fun P h1 h2 => by
    simp only [D₁, D₂, Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2)
  have hsumM : (∑ P ∈ Bad, P.natDegree) + (∑ P ∈ D₁, P.natDegree) + (∑ P ∈ D₂, P.natDegree) =
      (Char2Chowla.Part17a.sqfreePart F₁).natDegree := by
    have h1 : (∑ P ∈ S', P.natDegree) = (Char2Chowla.Part17a.sqfreePart F₁).natDegree := by
      rw [congrArg Polynomial.natDegree hMprod, Polynomial.natDegree_prod_of_monic S' _ hS'monic]
    rw [← h1, hS'split, Finset.sum_union hd1, Finset.sum_union hd2]; ring
  have hBad : (∑ P ∈ Bad, P.natDegree) ≤ h₀.natDegree := by
    have hmon : (∏ P ∈ Bad, P).Monic :=
      monic_prod_of_monic Bad _ (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
    obtain ⟨Q, hQ⟩ : (∏ P ∈ Bad, P) ∣ h₀ :=
      (Char2Chowla.Part17a.prod_primes_dvd_iff Bad
        (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1) h₀).mpr (fun _ hP => (Finset.mem_filter.mp hP).2)
    have hQ0 : Q ≠ 0 := fun h0 => hh₀ (by rw [hQ, h0, mul_zero])
    rw [hQ, Polynomial.natDegree_mul hmon.ne_zero hQ0,
      Polynomial.natDegree_prod_of_monic Bad _ (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)]
    omega
  have hD₁sm : (∑ P ∈ D₁, P.natDegree) ≤ (Char2Chowla.Part17a.smoothAllPart y F₁).natDegree := by
    have hmon : (∏ P ∈ D₁, P).Monic :=
      monic_prod_of_monic D₁ _ (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
    have hsm0 : Char2Chowla.Part17a.smoothAllPart y F₁ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun P hP =>
        (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
    obtain ⟨Q, hQ⟩ : (∏ P ∈ D₁, P) ∣ Char2Chowla.Part17a.smoothAllPart y F₁ :=
      (Char2Chowla.Part17a.prod_primes_dvd_iff D₁
        (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1) _).mpr (fun P hP => by
          obtain ⟨hP', _, hdeg⟩ := Finset.mem_filter.mp hP
          exact Finset.dvd_prod_of_mem (fun R => R)
            (Finset.mem_filter.mpr ⟨(Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hP').1, hdeg⟩))
    have hQ0 : Q ≠ 0 := fun h0 => hsm0 (by rw [hQ, h0, mul_zero])
    rw [hQ, Polynomial.natDegree_mul hmon.ne_zero hQ0,
      Polynomial.natDegree_prod_of_monic D₁ _ (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)]
    omega
  have hD₂card : D₂.card ≤ m / (y + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < y + 1)]
    have hMle : (Char2Chowla.Part17a.sqfreePart F₁).natDegree ≤ F₁.natDegree := by
      have hfac := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
      have := congrArg Polynomial.natDegree hfac
      rw [Polynomial.natDegree_mul hM0 (Char2Chowla.Part17a.sqfullPart_ne_zero F₁)] at this; omega
    have h1 : D₂.card * (y + 1) ≤ ∑ P ∈ D₂, P.natDegree := by
      calc D₂.card * (y + 1) = ∑ _P ∈ D₂, (y + 1) := by simp
        _ ≤ ∑ P ∈ D₂, P.natDegree := Finset.sum_le_sum (fun P hP => by have := (Finset.mem_filter.mp hP).2.2; omega)
    omega
  have hD₁card : D₁.card = Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁) := by
    unfold Char2Chowla.Part17a.omegaSmoothGood; congr 1; ext P
    simp only [D₁, S', Finset.mem_filter, Char2Chowla.Part17a.irredSupp, Multiset.mem_toFinset,
      Char2Chowla.Part17a.mem_smoothPrimes, Char2Chowla.Part17a.badPrimes, Finset.mem_sdiff,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hM0]
    exact ⟨fun ⟨⟨hP, hd⟩, hnot, hdeg⟩ => ⟨⟨⟨hP.irreducible, hdeg⟩, fun h => hnot h.2⟩, hd⟩,
      fun ⟨⟨⟨hirr, hdeg⟩, hnot⟩, hd⟩ =>
        ⟨⟨Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mp hirr, hd⟩, fun h => hnot ⟨⟨hirr, hdeg⟩, h⟩, hdeg⟩⟩
  exact ⟨hsumM, hBad, hD₁sm, hD₂card, hD₁card⟩

private lemma prod_S'_localWalsh_bound {F₁ h₀ : (ZMod 2)[X]} (hF₁0 : F₁ ≠ 0) (y : ℕ)
    (e : (ZMod 2)[X] → (ZMod 2)[X]) (v w : (ZMod 2)[X]) :
    let S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)
    let Bad := S'.filter (fun P => P ∣ h₀)
    let D₁ := S'.filter (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y)
    let D₂ := S'.filter (fun P => ¬ (P ∣ h₀) ∧ ¬ (P.natDegree ≤ y))
    let chiP := Char2Chowla.Part17c.chiP F₁ h₀
    (∏ P ∈ S', |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)|) ≤
      ((2 : ℤ) ^ (2 * ∑ P ∈ Bad, P.natDegree) * (4 : ℤ) ^ D₂.card * (2 : ℤ) ^ (∑ P ∈ D₂, P.natDegree)) *
        ∏ P ∈ D₁, |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := by
  intro S' Bad D₁ D₂ chiP
  rw [Char2Chowla.Part17g.prod_split_three S' (fun P => P ∣ h₀) (fun P => P.natDegree ≤ y)]
  have hB1 : (∏ P ∈ Bad, |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)|) ≤
      (2 : ℤ) ^ (2 * ∑ P ∈ Bad, P.natDegree) := by
    calc _ ≤ ∏ P ∈ Bad, (2 : ℤ) ^ (2 * P.natDegree) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ =>
            Char2Chowla.Part17g.abs_localWalsh_le_card_sq chiP (Char2Chowla.Part17c.abs_chiP_le_one F₁ h₀ P) _ _)
      _ = (2 : ℤ) ^ (2 * ∑ P ∈ Bad, P.natDegree) := by rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
  have hD2b : (∏ P ∈ D₂, |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)|) ≤
      (4 : ℤ) ^ D₂.card * (2 : ℤ) ^ (∑ P ∈ D₂, P.natDegree) := by
    calc _ ≤ ∏ P ∈ D₂, (4 * (2 : ℤ) ^ P.natDegree) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P hP =>
            (localWalsh_bounds_fiveNinths hF₁0 (Finset.mem_filter.mp hP).1 (Finset.mem_filter.mp hP).2.1).1 _ _)
      _ = (4 : ℤ) ^ D₂.card * (2 : ℤ) ^ (∑ P ∈ D₂, P.natDegree) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  have hnn := Finset.prod_nonneg (s := D₁) (f := fun P =>
    |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)|) (fun _ _ => abs_nonneg _)
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hB1 hnn) hD2b
    (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) (mul_nonneg (by positivity) hnn)).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
/-- **Full-modulus Region IV fibre Plancherel bound with local `5/9` factor.** -/
theorem region_IV_fiber_plancherel_bound_fiveNinths
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {m y : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y)
    (F₁ : Polynomial.degreeLT (ZMod 2) m) (hF₁0 : F₁.1 ≠ 0)
    (hmA : (m + 1) / 2 ≤ F₁.1.natDegree)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.1.natDegree)
    (hD₁H : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree +
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤ F₁.1.natDegree - (m + 1) / 2) :
    |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
      (2 : ℝ) ^ (F₁.1.natDegree + h₀.natDegree) *
        (4 : ℝ) ^ (m / (y + 1)) *
        (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
  set d := F₁.1.natDegree; set H := Char2Chowla.Part17a.sqfullPart F₁.1
  set M := Char2Chowla.Part17a.sqfreePart F₁.1; set S' := Char2Chowla.Part17a.irredSupp M
  set mA := (m + 1) / 2; set mB := m / 2; set nA := d - mA; set nB := d - mB
  set Bad := S'.filter (fun P => P ∣ h₀)
  set D₁ := S'.filter (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y)
  set D₂ := S'.filter (fun P => ¬ (P ∣ h₀) ∧ ¬ (P.natDegree ≤ y))
  set sumBad := ∑ P ∈ Bad, P.natDegree; set sumD₁ := ∑ P ∈ D₁, P.natDegree; set sumD₂ := ∑ P ∈ D₂, P.natDegree
  have hdlt : d < m := Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
  have hd1 : 1 ≤ d := by omega
  have hF₁monic : F₁.1.Monic := Char2Chowla.Part17a.monic_of_ne_zero hF₁0
  have hHmonic : H.Monic := Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)
  have hdegF : d = M.natDegree + H.natDegree := by
    change F₁.1.natDegree = _; rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0,
      Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
        (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)]
  obtain ⟨hMprod, _, hS'monic, _, _, _, _⟩ := sqfree_irredSupp_props hF₁0
  obtain ⟨hsumM, hBad_le, hD₁sm, hD₂div, hD₁card⟩ := split_S'_estimates hF₁0 hh₀ hy hdlt
  change sumBad + sumD₁ + sumD₂ = M.natDegree at hsumM
  change sumBad ≤ h₀.natDegree at hBad_le
  change sumD₁ ≤ (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree at hD₁sm
  change D₂.card ≤ m / (y + 1) at hD₂div
  change D₁.card = Char2Chowla.Part17a.omegaSmoothGood y h₀ M at hD₁card
  change H.natDegree + (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤ d - mA at hD₁H
  set chiH := Char2Chowla.Part17f.chiHcan F₁.1 h₀; set chiP := Char2Chowla.Part17c.chiP F₁.1 h₀
  let φ : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => chiH A B * ∏ P ∈ S', chiP P A B
  set T : ℤ := ∑ a : Polynomial.degreeLT (ZMod 2) mA, ∑ b : Polynomial.degreeLT (ZMod 2) mB,
    φ (a.1 + Char2Chowla.Part17d.aShift m) (b.1 + Char2Chowla.Part17d.bShift m)
  have hT : (∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁) = (T : ℝ) := by
    rw [Char2Chowla.Part17d.sum_boxTerm_eq_sum_frobBox m hm h₀ F₁]; dsimp only [T]; push_cast
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    set F₀ := (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm).symm (a, b)
    have hF₀ := (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm).apply_symm_apply (a, b)
    have h1 : Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part17d.aShift m = a.1 :=
      congrArg (fun q : Polynomial.degreeLT (ZMod 2) mA × Polynomial.degreeLT (ZMod 2) mB => q.1.1) hF₀
    have h2 : Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part17d.bShift m = b.1 :=
      congrArg (fun q : Polynomial.degreeLT (ZMod 2) mA × Polynomial.degreeLT (ZMod 2) mB => q.2.1) hF₀
    have hA : a.1 + Char2Chowla.Part17d.aShift m = Char2Chowla.Part5.split0 F₀.1 := by
      rw [← h1, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    have hB : b.1 + Char2Chowla.Part17d.bShift m = Char2Chowla.Part5.split1 F₀.1 := by
      rw [← h2, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [hA, hB, ← Char2Chowla.Part17d.boxTerm_eq_boxTermAB m h₀ F₀ F₁]
    unfold Char2Chowla.Part16.boxTerm; dsimp only [φ]
    rw [box_factorization_canonical hF₁0 hd1 hdlt hmh F₀]
  have hφper : ∀ A B, φ A B = φ (A %ₘ F₁.1) (B %ₘ F₁.1) := fun A B => by
    dsimp only [φ, chiH, chiP]
    have hdvdH : H ∣ F₁.1 := ⟨M, (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0).trans (mul_comm M H)⟩
    have hH1 : Char2Chowla.Part17f.chiHcan F₁.1 h₀ A B =
        Char2Chowla.Part17f.chiHcan F₁.1 h₀ (A %ₘ F₁.1) (B %ₘ F₁.1) := by
      have h1 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd hHmonic hdvdH (a := A)
      have h2 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd hHmonic hdvdH (a := B)
      rw [(chiHcan_modByMonic_and_abs F₁.1 h₀).1 A B,
        (chiHcan_modByMonic_and_abs F₁.1 h₀).1 (A %ₘ F₁.1) (B %ₘ F₁.1), h1, h2]
    have hP1 : (∏ P ∈ S', Char2Chowla.Part17c.chiP F₁.1 h₀ P A B) =
        ∏ P ∈ S', Char2Chowla.Part17c.chiP F₁.1 h₀ P (A %ₘ F₁.1) (B %ₘ F₁.1) :=
      Finset.prod_congr rfl (fun P hP => by
        have hdvdP : P ∣ F₁.1 := dvd_trans (by rw [hMprod]; exact Finset.dvd_prod_of_mem _ hP)
          ⟨H, Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0⟩
        have h1 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS'monic P hP) hdvdP (a := A)
        have h2 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS'monic P hP) hdvdP (a := B)
        rw [Char2Chowla.Part17c.chiP_modByMonic F₁.1 h₀ P A B,
          Char2Chowla.Part17c.chiP_modByMonic F₁.1 h₀ P (A %ₘ F₁.1) (B %ₘ F₁.1), h1, h2])
    rw [hH1, hP1]
  obtain ⟨e, he, heH, hwalsh⟩ := walsh2_crt_factor_bound (h₀ := h₀) hF₁0
  set K : ℤ := ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
    ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree, |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|
  have hK : (K : ℝ) ≤ (5 / 9 : ℝ) ^ D₁.card * (2 : ℝ) ^ (3 * sumD₁) := by
    have h1 : (K : ℝ) ≤ ∏ P ∈ D₁, ((5 / 9 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree)) := by
      have hcast : (K : ℝ) = ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            (|Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| : ℝ) := by dsimp only [K]; push_cast; rfl
      rw [hcast]
      exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
        (fun P hP => (localWalsh_bounds_fiveNinths hF₁0 (Finset.mem_filter.mp hP).1
          (Finset.mem_filter.mp hP).2.1).2)
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum D₁ (fun P => 3 * P.natDegree) 2, ← Finset.mul_sum] at h1
    exact h1
  set W : ℤ := ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
    |Char2Chowla.Part17g.walsh2 F₁.1 φ v.1 w.1|
  set C0 : ℤ := (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ D₂.card * (2 : ℤ) ^ sumD₂
  set E : ℕ := 2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) + 3 * H.natDegree
  have hWle : (W : ℝ) ≤ (2 : ℝ) ^ E * (4 : ℝ) ^ D₂.card * (K : ℝ) := by
    have hfib := fiber_crt_sum_H_D1 (h₀ := h₀) (y := y) (nA := nA) (nB := nB) hF₁0 e he heH
      (by change H.natDegree + sumD₁ ≤ nA; omega) (by change H.natDegree + sumD₁ ≤ nB; omega)
    have hZ : W ≤ (2 : ℤ) ^ E * (4 : ℤ) ^ D₂.card * K := by
      calc W ≤ ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) ((v.1 * e H) %ₘ H) ((w.1 * e H) %ₘ H)| *
                ∏ P ∈ S', |Char2Chowla.Part17e.localWalsh P chiP ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)| :=
            Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => hwalsh v.1 w.1))
        _ ≤ C0 * ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              |Char2Chowla.Part17e.localWalsh H (fun _ => chiH) ((v.1 * e H) %ₘ H) ((w.1 * e H) %ₘ H)| *
                ∏ P ∈ D₁, |Char2Chowla.Part17e.localWalsh P chiP ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)| := by
            rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun v _ => ?_); rw [Finset.mul_sum]
            exact Finset.sum_le_sum (fun w _ =>
              (mul_le_mul_of_nonneg_left (prod_S'_localWalsh_bound (h₀ := h₀) hF₁0 y e v.1 w.1)
                (abs_nonneg _)).trans_eq (by dsimp only [C0]; ring))
        _ ≤ C0 * ((2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) * K) :=
            mul_le_mul_of_nonneg_left hfib (by dsimp only [C0]; positivity)
        _ = (2 : ℤ) ^ E * (4 : ℤ) ^ D₂.card * K := by
            dsimp only [C0, E]; rw [pow_add, pow_add, pow_add]; ring
    exact_mod_cast hZ
  have hinvZ := Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hF₁monic hd1 φ hφper hmA (by omega : mB ≤ d)
    (Char2Chowla.Part17d.aShift m) (Char2Chowla.Part17d.bShift m)
  have habsT : |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) / (2 : ℝ) ^ (2 * d) := by
    have hinvR : (2 : ℝ) ^ (2 * d) * |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) := by
      have h1 : (2 : ℝ) ^ (2 * d) * (T : ℝ) = (2 : ℝ) ^ (mA + mB) *
          ((∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            Char2Chowla.Part17g.walsh2 F₁.1 φ v.1 w.1 *
              Char2Chowla.Part17d.resChar F₁.1 (v.1 * Char2Chowla.Part17d.aShift m) *
              Char2Chowla.Part17d.resChar F₁.1 (w.1 * Char2Chowla.Part17d.bShift m) : ℤ) : ℝ) := by
        exact_mod_cast hinvZ
      have h2 := congrArg (abs : ℝ → ℝ) h1
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * d)),
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (mA + mB))] at h2
      rw [h2]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Int.cast_abs]; exact Int.cast_le.mpr (Char2Chowla.Part17g.abs_sum_walsh2_phase_le φ _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * d)), mul_comm]; exact hinvR
  have hE : mA + mB + E + 3 * sumD₁ = 2 * d + (d + sumBad) := by omega
  rw [hT]
  calc |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ D₂.card *
          ((5 / 9 : ℝ) ^ D₁.card * (2 : ℝ) ^ (3 * sumD₁))) / (2 : ℝ) ^ (2 * d) :=
        habsT.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hWle.trans (mul_le_mul_of_nonneg_left hK (by positivity))) (by positivity)) (by positivity))
    _ = (2 : ℝ) ^ (d + sumBad) * (4 : ℝ) ^ D₂.card * (5 / 9 : ℝ) ^ D₁.card := by
        have hpow : (2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) =
            (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (d + sumBad) := by rw [← pow_add, ← pow_add, hE, pow_add]
        have hne : (2 : ℝ) ^ (2 * d) ≠ 0 := by positivity
        calc _ = ((2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁)) / (2 : ℝ) ^ (2 * d) *
              (4 : ℝ) ^ D₂.card * (5 / 9 : ℝ) ^ D₁.card := by ring
          _ = _ := by rw [hpow, mul_div_cancel_left₀ _ hne]
    _ ≤ (2 : ℝ) ^ (d + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M) := by
        rw [hD₁card]
        exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (pow_le_pow_right₀ (by norm_num) hD₂div) (by positivity) (by positivity))
          le_rfl (by positivity) (by positivity)

end FiberPlancherelFiveNinths

/-! ## §3. Full-modulus Region IV stratum and real bounds with `c = 5/9` -/

section RegionIVFiveNinths

open scoped Classical

set_option maxHeartbeats 2000000 in
/-- **Full-modulus Region IV stratum bound with `c = 5/9`.** -/
theorem region_IV_stratum_bound_fiveNinths (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    {m k h hstar y : ℕ} (hm : 1 ≤ m) (hy : 2 ≤ y) (hkh : k + h ≤ m)
    (hmA : (m + 1) / 2 ≤ m - k) (hhs : h ≤ hstar) (hks : hstar + k ≤ m / 2)
    (hmh : m + h₀.natDegree ≤ 2 * (m - k))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ F₁ ∈ Char2Chowla.Part18a.regionIVStratumFull m k h hstar y,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
          ((2 : ℝ) ^ (m - k - h) *
            ((5 / 9 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (5 / 9 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (5 / 9 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) := by
  set S := Char2Chowla.Part18a.regionIVStratumFull m k h hstar y
  set d₁ := m - k - h
  set Sq : Finset (Char2Chowla.Part16.MonicDeg h) :=
    Finset.univ.filter (fun H => Char2Chowla.Part17a.IsSquarefull H.1)
  set Sq' : Finset (ZMod 2)[X] := Sq.map ⟨Subtype.val, Subtype.val_injective⟩
  have h1 : (∑ F₁ ∈ S, |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
      (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
        ∑ F₁ ∈ S, (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum (fun F₁ hF₁ => ?_)
    obtain ⟨hF₁0, hk, hh, hsm⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt := Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    have hd : F₁.1.natDegree = m - k := by omega
    have hb := region_IV_fiber_plancherel_bound_fiveNinths h₀ hh₀ hm (by omega : 1 ≤ y) F₁ hF₁0
      (by omega) (by omega) (by rw [hd, hh]; omega)
    rwa [hd] at hb
  let g : Polynomial.degreeLT (ZMod 2) m → (ZMod 2)[X] × (ZMod 2)[X] :=
    fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1, Char2Chowla.Part17a.sqfreePart F₁.1)
  have hmaps : ∀ F₁ ∈ S, g F₁ ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁ := fun F₁ hF₁ => by
    obtain ⟨hF₁0, hk, hh, _⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt := Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    have hmul := congrArg Polynomial.natDegree (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0)
    rw [Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
      (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)] at hmul
    exact Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨⟨Char2Chowla.Part17a.sqfullPart F₁.1,
          Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1), hh⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Char2Chowla.Part17a.sqfullPart_isSquarefull F₁.1⟩, rfl⟩,
        Char2Chowla.Part17a.mem_monicFinset.mpr
          ⟨Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1),
            by dsimp only [g, d₁]; omega⟩⟩
  have hinj : ∀ F₁ ∈ S, ∀ G ∈ S, g F₁ = g G → F₁ = G := fun F₁ hF₁ G hG h => by
    obtain ⟨h1', h2'⟩ := Prod.mk.inj h
    apply Subtype.ext
    rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart (Finset.mem_filter.mp hF₁).2.1, h1', h2',
      ← Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart (Finset.mem_filter.mp hG).2.1]
  have h2 : (∑ F₁ ∈ S, (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁.1))) ≤
      (Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
        (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) := by
    have himg : (∑ p ∈ S.image g, (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2)) =
        ∑ F₁ ∈ S, (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁.1)) :=
      Finset.sum_image (fun F₁ hF₁ G hG h => hinj F₁ hF₁ G hG h)
    calc _ = ∑ p ∈ S.image g, (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2) := himg.symm
      _ ≤ ∑ p ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁,
            (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
      _ = (Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) := by
          rw [Finset.sum_product]; dsimp only
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_map]
          congr 1; rw [Char2Chowla.Part17a.monicFinset, Finset.sum_map]; rfl
  have h4 : (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
        (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) ≤
      (2 : ℝ) ^ d₁ * ((5 / 9 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
        (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (5 / 9 : ℝ)))) *
        (y : ℝ) ^ (-(1 - (5 / 9 : ℝ)))
      + Real.exp (Real.exp 1) * (y : ℝ) *
        Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
    have havg := Char2Chowla.Part17a.smooth_factor_average_zmod2 hy h₀ hh₀ (c := (5 / 9 : ℝ))
      (by norm_num) (by norm_num) hα0 hα1 d₁
    have hne : (2 : ℝ) ^ d₁ ≠ 0 := by positivity
    calc _ = (2 : ℝ) ^ d₁ * ((1 / (2 : ℝ) ^ d₁) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (5 / 9 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) := by field_simp [hne]
      _ ≤ _ := mul_le_mul_of_nonneg_left havg (by positivity)
  have hpos1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have h6 := mul_le_mul (Char2Chowla.Part17a.sqfull_monic_card_bound h) h4
    (Finset.sum_nonneg (fun _ _ => by positivity)) (mul_nonneg (inv_nonneg.mpr hpos1.le) (by positivity))
  exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h6) (by positivity))).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
/-- **Full-modulus Region IV real bound with `c = 5/9` (`1 - c = 4/9`).** -/
theorem region_IV_real_bound_fiveNinths (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {m K hstar y : ℕ}
    (hm : 1 ≤ m) (hy : 2 ≤ y) (hkh : hstar + K ≤ m / 2)
    (hKdeg : 2 * K + h₀.natDegree ≤ m)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ Char2Chowla.Part18a.regionIVStratumFull m k h hstar y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹) *
          ((5 / 9 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (5 / 9 : ℝ)))) *
            (y : ℝ) ^ (-(1 - (5 / 9 : ℝ)))
          + Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
  set Main : ℝ := (5 / 9 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (5 / 9 : ℝ)))) * (y : ℝ) ^ (-(1 - (5 / 9 : ℝ)))
  set Tail₀ : ℝ := Real.exp (Real.exp 1) * (y : ℝ) *
    Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
  set A : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (4 : ℝ) ^ (m / (y + 1)) * (Main + Tail₀)
  have hpos1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have hAnn : 0 ≤ A := mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos1.le) (by positivity))
    (add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg hpos1.le _)) (Real.rpow_nonneg (by positivity) _)) (by dsimp only [Tail₀]; positivity))
  have hstrat : ∀ k ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (hstar + 1),
      (∑ F₁ ∈ Char2Chowla.Part18a.regionIVStratumFull m k h hstar y,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
        A * ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2)) := by
    intro k hk h hh
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hh1 : h ≤ hstar := by rw [Finset.mem_range] at hh; omega
    have hfib := region_IV_stratum_bound_fiveNinths h₀ hh₀ (m := m) (k := k) (h := h) (hstar := hstar) (y := y)
      hm hy (by omega) (by omega) hh1 (by omega) (by omega) hα0 hα1
    have htail : Real.exp (Real.exp 1) * (y : ℝ) *
        Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) ≤ Tail₀ := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsub : ((m - K - hstar : ℕ) : ℝ) ≤ ((m - k - h : ℕ) : ℝ) := by exact_mod_cast (by omega : m - K - hstar ≤ m - k - h)
      nlinarith
    have hwt : (2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ (m - k - h) =
        (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
      have hkh' : 2 * k + h ≤ 2 * m := by omega
      have h1 : (2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ (m - k - h) =
          (2 : ℝ) ^ (2 * m - (2 * k + h) + h₀.natDegree) := by rw [← pow_add]; congr 1; omega
      have h2 : ((2 * m - (2 * k + h) + h₀.natDegree : ℕ) : ℝ) + (h : ℝ) / 2 =
          ((2 * m : ℕ) : ℝ) + (h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
        rw [Nat.cast_add, Nat.cast_sub hkh']; push_cast; ring
      calc _ = (2 : ℝ) ^ (2 * m - (2 * k + h) + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) := by rw [← h1]; ring
        _ = (2 : ℝ) ^ (((2 * m - (2 * k + h) + h₀.natDegree : ℕ) : ℝ) + (h : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) + (h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) - (h : ℝ) / 2)) := by rw [h2]
        _ = _ := by
            simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    have hstep1 : (∑ F₁ ∈ Char2Chowla.Part18a.regionIVStratumFull m k h hstar y,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
        (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
          ((2 : ℝ) ^ (m - k - h) * (Main + Tail₀)) := by
      refine hfib.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add (le_rfl : Main ≤ Main) htail) (by positivity))
        (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (mul_nonneg (inv_nonneg.mpr hpos1.le) (by positivity))))
    have hstep2 : (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
        ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
        ((2 : ℝ) ^ (m - k - h) * (Main + Tail₀)) =
        A * ((2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ (m - k - h)) := by
      dsimp only [A]; ring
    exact hstep1.trans_eq (hstep2.trans (by rw [hwt]))
  have hsum : (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ Char2Chowla.Part18a.regionIVStratumFull m k h hstar y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
      (2 : ℝ) ^ (2 * m) * (A * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2)) := by
    have hfac : ∀ c : ℝ, c * (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2)) =
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          c * (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := fun c => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => Finset.mul_sum _ _ _)
    calc _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            (A * (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ)) *
              (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) :=
          Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun h hh => (hstrat k hk h hh).trans_eq (by ring)))
      _ = (A * (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ)) *
            ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) :=
          (hfac _).symm
      _ = _ := by ring
  have hne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  calc (1 / (2 : ℝ) ^ (2 * m)) * _
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ (2 * m) * (A * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = A * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
        rw [← mul_assoc, one_div_mul_cancel hne, one_mul]
    _ ≤ A * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹) :=
        mul_le_mul_of_nonneg_left (Char2Chowla.Part18a.weight_sum_fullModulus K hstar)
          (mul_nonneg hAnn (Real.rpow_nonneg (by norm_num) _))
    _ = _ := by dsimp only [A, Main, Tail₀]; ring

end RegionIVFiveNinths

/-! ## §4. Asymptotic parameter estimates and the unconditional `-(4/9) + ε` Theorem 1.1 -/

section FourNinthsTheorem

open scoped Classical

private lemma param_facts_fourNinths (h₀ : (ZMod 2)[X]) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : Char2Chowla.Part18a.paramThresholdOneThird h₀ ε ≤ m) :
    let ε₀ := Char2Chowla.Part17h.paramEps0 ε
    let R := ε₀ * Real.log (m : ℝ)
    let y := ⌊(m : ℝ) / R⌋₊
    let hstar := m / 8
    let K := ⌈2 * Real.log (m : ℝ) / Real.log 2⌉₊
    (1 ≤ m ∧ 3 ≤ m ∧ 2 ≤ y ∧ K ≤ m / 2 ∧ hstar < m ∧ hstar + K ≤ m / 2 ∧
      2 * K + h₀.natDegree ≤ m ∧ 49 * m ≤ 100 * (m - K - hstar) ∧
      36 * m ≤ 100 * (m / 2 - K - hstar) ∧ K ≤ hstar) ∧
    (1 < R ∧ Real.log R ≤ (y : ℝ) ∧ Real.exp 1 ≤ (m : ℝ) ∧
      Real.exp (Real.exp ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((36 / 100 : ℝ) * ε₀)) / ε₀) ≤ (m : ℝ) ∧
      Real.exp (Real.exp ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀) ≤ (m : ℝ) ∧
      ((m / (y + 1) : ℕ) : ℝ) ≤ R ∧ (m : ℝ) / (2 * R) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (m : ℝ) ∧ (1 : ℝ) ≤ (m : ℝ)) := by
  intro ε₀ R y hstar K
  have hm65536 : 65536 ≤ m := le_trans (Char2Chowla.Part18a.le_paramThresholdOneThird_65536 h₀ ε) hm
  have hmdeg : 4 * h₀.natDegree ≤ m := le_trans (Char2Chowla.Part18a.le_paramThresholdOneThird_deg h₀ ε) hm
  have hmexp : Real.exp (2 / ε₀) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Char2Chowla.Part18a.le_paramThresholdOneThird_exp h₀ ε) hm)
  have hmexp36 : Real.exp (Real.exp ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((36 / 100 : ℝ) * ε₀)) / ε₀) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Char2Chowla.Part18a.le_paramThresholdOneThird_exp36 h₀ ε) hm)
  have hmexp49 : Real.exp (Real.exp ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀) ≤ (m : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Char2Chowla.Part18a.le_paramThresholdOneThird_exp49 h₀ ε) hm)
  have hε₀0 : 0 < ε₀ := Char2Chowla.Part17h.paramEps0_pos hε
  have hε₀1 : ε₀ ≤ 1 := Char2Chowla.Part17h.paramEps0_le_one ε
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := Char2Chowla.Part17h.half_lt_log_two
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hR2 : 2 ≤ R := by
    have h1 : 2 / ε₀ ≤ Real.log (m : ℝ) := by have := Real.log_le_log (Real.exp_pos _) hmexp; rwa [Real.log_exp] at this
    have h2 := mul_le_mul_of_nonneg_right h1 hε₀0.le
    rw [div_mul_cancel₀ 2 hε₀0.ne'] at h2; dsimp only [R]; linarith
  have hR1 : 1 < R := by linarith
  have hRpos : 0 < R := by linarith
  have hRle : R ≤ Real.log (m : ℝ) := by
    have := mul_le_mul_of_nonneg_right hε₀1 (Real.log_nonneg hmR1); dsimp only [R]; linarith
  set q4 : ℝ := (m : ℝ) ^ (1 / 4 : ℝ)
  have hq4pos : 0 < q4 := Real.rpow_pos_of_pos hmpos _
  have hq4_16 : 16 ≤ q4 := by
    have h1 : (65536 : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hm65536) (by norm_num)
    have h2 : (65536 : ℝ) ^ (1 / 4 : ℝ) = 16 := by
      rw [show (65536 : ℝ) = (16 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    linarith
  have hq4_sq : q4 ^ 2 = (m : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [q4]; rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
  have hq34 : 4096 ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    have hcube : q4 ^ 3 = (m : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp only [q4]; rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le,
        show (1 / 4 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 4 by norm_num]
    rw [← hcube]; have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hq4_16 3; norm_num at this; linarith
  have hlogm_le : Real.log (m : ℝ) ≤ 4 * q4 := by
    have h1 := Real.log_le_sub_one_of_pos hq4pos
    rw [show Real.log q4 = (1 / 4 : ℝ) * Real.log (m : ℝ) from Real.log_rpow hmpos (1 / 4 : ℝ)] at h1; linarith
  have h100K : 100 * K + 100 ≤ m := by
    have hK_le : (K : ℝ) ≤ 16 * q4 + 1 := by
      have h1 : (K : ℝ) < 2 * Real.log (m : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 * Real.log (m : ℝ) / Real.log 2 ≤ 4 * Real.log (m : ℝ) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [Real.log_nonneg hmR1]
      linarith
    have hmsplit : (m : ℝ) = q4 * (m : ℝ) ^ (3 / 4 : ℝ) := by
      dsimp only [q4]; rw [← Real.rpow_add hmpos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
    have hreal : ((100 * K + 100 : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast; have := mul_le_mul_of_nonneg_left hq34 hq4pos.le; linarith
    exact_mod_cast hreal
  have h2R : 2 * R ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by rw [← hq4_sq]; nlinarith
  have hm_div : 2 * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) / R := by
    rw [le_div_iff₀ hRpos]
    have hhalf : (m : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hmpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have := mul_le_mul_of_nonneg_right h2R (Real.rpow_nonneg hmpos.le (1 / 2 : ℝ)); linarith
  have hylt : (m : ℝ) / R < (y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hy_ge : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (y : ℝ) := by
    have : 1 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hmR1 (by norm_num); linarith
  have hy2 : 2 ≤ y := by
    have h1 : (256 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← hq4_sq]; have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 16) hq4_16 2; norm_num at this; linarith
    exact_mod_cast (by linarith : (2 : ℝ) ≤ (y : ℝ))
  have hy_le_m : (y : ℝ) ≤ (m : ℝ) :=
    (Nat.floor_le (by positivity)).trans (div_le_self hmpos.le (by linarith))
  have hlogR_le : Real.log R ≤ (y : ℝ) := by linarith [Real.log_le_sub_one_of_pos hRpos]
  have hyR2 : (m : ℝ) / (2 * R) ≤ (y : ℝ) := by
    have h2Rm : 2 * R ≤ (m : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hmR1 (by norm_num : (1 / 2 : ℝ) ≤ 1); rw [Real.rpow_one] at this; linarith
    have h1 : 1 ≤ (m : ℝ) / (2 * R) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h2 : (m : ℝ) / (2 * R) + (m : ℝ) / (2 * R) = (m : ℝ) / R := by field_simp [hRpos.ne']; ring
    linarith
  have hdiv : ((m / (y + 1) : ℕ) : ℝ) ≤ R := by
    have h1 : (m : ℝ) / ((y : ℝ) + 1) ≤ R := by
      rw [div_le_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hRpos).mp hylt]
    have h2 : ((m / (y + 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((y + 1 : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_add, Nat.cast_one] at h2; linarith
  have hmexp1 : Real.exp 1 ≤ (m : ℝ) := by
    have : (65536 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm65536
    linarith [Real.exp_one_lt_d9]
  exact ⟨⟨by omega, by omega, hy2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
    ⟨hR1, hlogR_le, hmexp1, hmexp36, hmexp49, hdiv, hyR2, hy_le_m, hmR1⟩⟩

private lemma regions_0_I_II_III_fourNinths (h₀ : (ZMod 2)[X]) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : Char2Chowla.Part18a.paramThresholdOneThird h₀ ε ≤ m) :
    let ε₀ := Char2Chowla.Part17h.paramEps0 ε
    let R := ε₀ * Real.log (m : ℝ)
    let y := ⌊(m : ℝ) / R⌋₊
    let hstar := m / 8
    let K := ⌈2 * Real.log (m : ℝ) / Real.log 2⌉₊
    let C₁ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    let M := (m : ℝ) ^ (-(4 / 9 : ℝ) + ε)
    (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 = 0),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
                hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
                (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
                F₁.1.natDegree - (m + 1) / 2 - hstar <
                  (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (3 + C₁ ^ 2) * M := by
  intro ε₀ R y hstar K C₁ M
  obtain ⟨⟨hm1, hm3, hy2, hKhalf, hhsm, _, _, _, h36, hhsK⟩,
    ⟨hR1, hlogR_le, hmexp1, hmexp36, _, _, _, _, hmR1⟩⟩ := param_facts_fourNinths h₀ hε hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hKbd : (2 : ℝ) ^ (-(K : ℝ)) ≤ (m : ℝ) ^ (-(2 : ℝ)) :=
    Char2Chowla.Part16.region_I_weight_bound (q := 2) (m := (m : ℝ)) (by norm_num) hmpos
  have hm2M : (m : ℝ) ^ (-(2 : ℝ)) ≤ M := Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
  have hm1M : (m : ℝ) ^ (-(1 : ℝ)) ≤ M := Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
  have hT0 : (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
      ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 = 0),
        |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ M := by
    set S₀ : Finset (Polynomial.degreeLT (ZMod 2) m) := Finset.univ.filter (fun F₁ => F₁.1 = 0)
    have hcard : S₀.card ≤ 1 := Finset.card_le_one.mpr (fun a ha b hb =>
      Subtype.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    have hsum : (∑ F₀ : Char2Chowla.Part16.MonicDeg m, ∑ F₁ ∈ S₀, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
        (2 : ℝ) ^ m := by
      calc _ ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (S₀.card : ℝ) :=
            Finset.sum_le_sum (fun F₀ _ => (Finset.sum_le_sum (fun F₁ _ =>
              Char2Chowla.Part17a.abs_boxTerm_le_one m h₀ F₀ F₁)).trans_eq (by simp))
        _ = (2 : ℝ) ^ m * (S₀.card : ℝ) := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
        _ ≤ (2 : ℝ) ^ m * 1 := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
        _ = (2 : ℝ) ^ m := mul_one _
    have hKm : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans hKhalf (Nat.div_le_self m 2)
    calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 : ℝ) ^ (-(m : ℝ)) := Char2Chowla.Part17h.inv_two_pow_mul m
      _ ≤ (2 : ℝ) ^ (-(K : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ M := hKbd.trans hm2M
  have hTI : (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
      ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K),
        |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ M :=
    (Char2Chowla.Part17a.region_I_real_bound h₀ hm1 (by omega : K ≤ m)).trans (hKbd.trans hm2M)
  have hTII : (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
      ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
          1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
            hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree),
        |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ C₁ ^ 2 * M := by
    have h2 : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ M := by
      have ha : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) := by
        change K ≤ hstar at hhsK
        have hKh : (K : ℝ) ≤ (hstar : ℝ) := by exact_mod_cast hhsK
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hb : (2 : ℝ) ^ (-(K : ℝ) / 2) ≤ (m : ℝ) ^ (-(1 : ℝ)) := by
        rw [show (-(K : ℝ) / 2) = (-(K : ℝ)) * (1 / 2 : ℝ) by ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        exact (Real.rpow_le_rpow (by positivity) hKbd (by norm_num)).trans_eq
          (by rw [← Real.rpow_mul hmpos.le]; congr 1; ring)
      exact ha.trans (hb.trans hm1M)
    exact (Char2Chowla.Part17a.region_II_real_bound h₀ hhsm).trans
      (mul_le_mul_of_nonneg_left h2 (sq_nonneg C₁))
  have hTIII : (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
      ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
          F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
            (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
            F₁.1.natDegree - (m + 1) / 2 - hstar < (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
        |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ M := by
    have h1 := Char2Chowla.Part18a.region_III_real_bound_cutoff_R_full h₀ m K hstar (R := R) (y := y)
      hm3 hR1 rfl hy2 hlogR_le h36
    have h2 := Char2Chowla.Part18a.region_III_tail_bound_36 (Char2Chowla.Part17h.paramEps0_pos hε) hmexp1 hmexp36
    have h3 : (m : ℝ)⁻¹ ≤ M := by rw [← Real.rpow_neg_one (m : ℝ)]; exact hm1M
    exact h1.trans (h2.trans h3)
  linarith

private lemma fourNinths_region_IV_main_and_tail (h₀ : (ZMod 2)[X]) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : Char2Chowla.Part18a.paramThresholdOneThird h₀ ε ≤ m) :
    let ε₀ := Char2Chowla.Part17h.paramEps0 ε
    let R := ε₀ * Real.log (m : ℝ)
    let y := ⌊(m : ℝ) / R⌋₊
    let hstar := m / 8
    let K := ⌈2 * Real.log (m : ℝ) / Real.log 2⌉₊
    let α := Real.log R / (y : ℝ)
    let D := (2 : ℝ) ^ (4 / 9 : ℝ) * (9 * ε / 8 : ℝ) ^ (-(4 / 9 : ℝ))
    let M := (m : ℝ) ^ (-(4 / 9 : ℝ) + ε)
    ((4 : ℝ) ^ (m / (y + 1)) * (y : ℝ) ^ (-(1 - (5 / 9 : ℝ))) ≤ D * M) ∧
    ((4 : ℝ) ^ (m / (y + 1)) * (Real.exp (Real.exp 1) * (y : ℝ) *
      Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) ≤ M) := by
  intro ε₀ R y hstar K α D M
  obtain ⟨⟨_, _, hy2, _, _, _, _, h49b, _, _⟩,
    ⟨hR1, _, hmexp1, _, hmexp49, hdiv, hyR2, hy_le_m, hmR1⟩⟩ := param_facts_fourNinths h₀ hε hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hRpos : 0 < R := by linarith
  have hypos : (0 : ℝ) < (y : ℝ) := by change 2 ≤ y at hy2; exact_mod_cast (by omega : 1 ≤ y)
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmR1
  have hRle : R ≤ Real.log (m : ℝ) := by
    have := mul_le_mul_of_nonneg_right (Char2Chowla.Part17h.paramEps0_le_one ε) hlogm; dsimp only [R]; linarith
  have h4R : (4 : ℝ) ^ (m / (y + 1)) ≤ (4 : ℝ) ^ R := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
  have h4Rm : (4 : ℝ) ^ R ≤ (m : ℝ) ^ (ε / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hmpos]
    refine Real.exp_le_exp.mpr ?_
    have h6 : ε₀ * Real.log 4 ≤ ε / 2 := by linarith [Char2Chowla.Part17h.paramEps0_mul_log4_le_eps ε]
    have h3 := mul_le_mul_of_nonneg_right h6 hlogm
    dsimp only [R]; linarith
  constructor
  · have hyinv : (y : ℝ)⁻¹ ≤ 2 * R / (m : ℝ) := by
      have h2 : (m : ℝ) ≤ 2 * R * (y : ℝ) := by
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hyR2; linarith
      rw [le_div_iff₀ hmpos]
      calc (y : ℝ)⁻¹ * (m : ℝ) ≤ (y : ℝ)⁻¹ * (2 * R * (y : ℝ)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * R := by field_simp [hypos.ne']
    have hlogm_pow : Real.log (m : ℝ) ≤ (m : ℝ) ^ (9 * ε / 8) / (9 * ε / 8) := by
      have hδ : 0 < 9 * ε / 8 := by linarith
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmpos (9 * ε / 8))
      rw [Real.log_rpow hmpos] at h1; rw [le_div_iff₀ hδ]; linarith
    have hyn : (y : ℝ) ^ (-(1 - (5 / 9 : ℝ))) ≤ D * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(4 / 9 : ℝ))) := by
      rw [show -(1 - (5 / 9 : ℝ)) = -(4 / 9 : ℝ) by norm_num, Real.rpow_neg hypos.le, ← Real.inv_rpow hypos.le]
      calc ((y : ℝ)⁻¹) ^ (4 / 9 : ℝ) ≤ (2 * R / (m : ℝ)) ^ (4 / 9 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hyinv (by norm_num)
        _ = (2 : ℝ) ^ (4 / 9 : ℝ) * R ^ (4 / 9 : ℝ) * (m : ℝ) ^ (-(4 / 9 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) hRpos.le,
              Real.inv_rpow hmpos.le, ← Real.rpow_neg hmpos.le]
        _ ≤ (2 : ℝ) ^ (4 / 9 : ℝ) * ((m : ℝ) ^ (9 * ε / 8) / (9 * ε / 8)) ^ (4 / 9 : ℝ) * (m : ℝ) ^ (-(4 / 9 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            exact Real.rpow_le_rpow hRpos.le (hRle.trans hlogm_pow) (by norm_num)
        _ = D * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(4 / 9 : ℝ))) := by
            have hstep7 : ((m : ℝ) ^ (9 * ε / 8) / (9 * ε / 8)) ^ (4 / 9 : ℝ) =
                (m : ℝ) ^ (ε / 2) * (9 * ε / 8 : ℝ) ^ (-(4 / 9 : ℝ)) := by
              rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hmpos.le,
                show 9 * ε / 8 * (4 / 9 : ℝ) = ε / 2 by ring,
                Real.inv_rpow (by positivity : (0 : ℝ) ≤ 9 * ε / 8),
                ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 9 * ε / 8)]
            rw [hstep7]; dsimp only [D]; ring
    calc (4 : ℝ) ^ (m / (y + 1)) * (y : ℝ) ^ (-(1 - (5 / 9 : ℝ)))
        ≤ (m : ℝ) ^ (ε / 2) * (D * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(4 / 9 : ℝ)))) :=
          mul_le_mul (h4R.trans h4Rm) hyn (by positivity) (by positivity)
      _ = D * M := by
          dsimp only [M]; rw [show (m : ℝ) ^ (ε / 2) * (D * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(4 / 9 : ℝ)))) =
            D * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(4 / 9 : ℝ))) by ring,
            ← Real.rpow_add hmpos, ← Real.rpow_add hmpos]; congr 2; ring
  · have hαy : α * (y : ℝ) = Real.log R := div_mul_cancel₀ (Real.log R) hypos.ne'
    have hRy : R * (y : ℝ) ≤ (m : ℝ) := by
      have h1 : (y : ℝ) ≤ (m : ℝ) / R := Nat.floor_le (by positivity)
      have := (le_div_iff₀ hRpos).mp h1; linarith
    have hX : (49 / 100 : ℝ) * (m : ℝ) ≤ ((m - K - hstar : ℕ) : ℝ) := by
      have hcast : ((49 * m : ℕ) : ℝ) ≤ ((100 * (m - K - hstar) : ℕ) : ℝ) := by exact_mod_cast h49b
      push_cast at hcast; linarith
    have hαX : (49 / 100 : ℝ) * R * Real.log R ≤ α * ((m - K - hstar : ℕ) : ℝ) := by
      have hα_ge : R * Real.log R / (m : ℝ) ≤ α := by
        dsimp only [α]; rw [div_le_div_iff₀ hmpos hypos]
        have := mul_le_mul_of_nonneg_left hRy (Real.log_pos hR1).le; linarith
      have hstep : (49 / 100 : ℝ) * R * Real.log R ≤ (R * Real.log R / (m : ℝ)) * ((m - K - hstar : ℕ) : ℝ) := by
        have hlogR0 : 0 ≤ Real.log R := (Real.log_pos hR1).le
        calc (49 / 100 : ℝ) * R * Real.log R = (R * Real.log R / (m : ℝ)) * ((49 / 100 : ℝ) * (m : ℝ)) := by
              field_simp [hmpos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hX (div_nonneg (mul_nonneg hRpos.le hlogR0) hmpos.le)
      exact hstep.trans (mul_le_mul_of_nonneg_right hα_ge (by positivity))
    have hTail : Real.exp (Real.exp 1) * (y : ℝ) *
        Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) ≤ (m : ℝ)⁻¹ := by
      have hexp' : Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) ≤
          Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) := by
        rw [hαy, Real.exp_log hRpos]; exact Real.exp_le_exp.mpr (by linarith)
      have hfin := Char2Chowla.Part16.region_III_tail_bound (q := 2) (ε₀ := ε₀) (m := (m : ℝ))
        (by norm_num) (Char2Chowla.Part17h.paramEps0_pos hε) hmexp1 hmexp49
      calc _ ≤ Real.exp (Real.exp 1) * (m : ℝ) *
              Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hy_le_m (by positivity)) hexp' (by positivity) (by positivity)
        _ ≤ (m : ℝ)⁻¹ := hfin
    calc (4 : ℝ) ^ (m / (y + 1)) * _ ≤ (m : ℝ) ^ (ε / 2) * (m : ℝ)⁻¹ :=
          mul_le_mul (h4R.trans h4Rm) hTail (by positivity) (by positivity)
      _ = (m : ℝ) ^ (ε / 2 + (-1 : ℝ)) := by rw [← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hmpos]
      _ ≤ M := Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)

/-- **Theorem 1.1, unconditional, over `(ZMod 2)[X]`, at rate `-(4/9) + ε` (`m`-normalization).**

For every nonzero `h₀ ∈ (ZMod 2)[X]` and every `ε > 0`, there exist `C > 0` and `M₀ : ℕ` such
that `|fullSpaceCorr (2 * m) h₀| ≤ C * m ^ (-(4/9) + ε)` for all `m ≥ M₀`.  No `hcos`, no
`CRTFactorization`, and no `Sieve` hypothesis is assumed. -/
theorem theorem_1_1_full_space_even_zmod2_fourNinths
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤ C * (m : ℝ) ^ (-(4 / 9 : ℝ) + ε) := by
  set C₁ : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  set D : ℝ := (2 : ℝ) ^ (4 / 9 : ℝ) * (9 * ε / 8 : ℝ) ^ (-(4 / 9 : ℝ))
  set K_IV : ℝ := C₁ * (2 : ℝ) ^ (h₀.natDegree : ℝ) * (C₁ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹)
  set K_main : ℝ := (5 / 9 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (5 / 9 : ℝ))))
  set C : ℝ := 3 + C₁ ^ 2 + K_IV * (K_main * D + 1)
  have hbase : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have hbase2 : 0 < 1 - (2 : ℝ) ^ (-(2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(2 : ℝ)) < 1 := by rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num
    linarith
  have hCpos : 0 < C := by dsimp only [C, K_IV, K_main, D, C₁]; positivity
  refine ⟨C, Char2Chowla.Part18a.paramThresholdOneThird h₀ ε, hCpos, fun m hm => ?_⟩
  set ε₀ : ℝ := Char2Chowla.Part17h.paramEps0 ε
  set R : ℝ := ε₀ * Real.log (m : ℝ)
  set y : ℕ := ⌊(m : ℝ) / R⌋₊
  set hstar : ℕ := m / 8
  set K : ℕ := ⌈2 * Real.log (m : ℝ) / Real.log 2⌉₊
  set α : ℝ := Real.log R / (y : ℝ)
  set M : ℝ := (m : ℝ) ^ (-(4 / 9 : ℝ) + ε)
  obtain ⟨⟨hm1, _, hy2, hKhalf, _, hhsK2, hKdeg, _, _, _⟩, ⟨hR1, hlogR_le, _, _, _, _, _, _, _⟩⟩ :=
    param_facts_fourNinths h₀ hε hm
  have hypos : (0 : ℝ) < (y : ℝ) := by change 2 ≤ y at hy2; exact_mod_cast (by omega : 1 ≤ y)
  have hα0 : 0 < α := div_pos (Real.log_pos hR1) hypos
  have hα1 : α ≤ 1 := (div_le_one hypos).mpr hlogR_le
  have h0123 := regions_0_I_II_III_fourNinths h₀ hε hm
  obtain ⟨hIVmain, hIVtail⟩ := fourNinths_region_IV_main_and_tail h₀ hε hm
  have hTIV : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ Char2Chowla.Part18a.regionIVStratumFull m k h hstar y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
      K_IV * (K_main * D + 1) * M := by
    have h1 := region_IV_real_bound_fiveNinths h₀ hh₀ hm1 hy2 hhsK2 hKdeg hα0 hα1
    have hKIVnn : 0 ≤ K_IV := by dsimp only [K_IV, C₁]; positivity
    have hKmnn : 0 ≤ K_main := by dsimp only [K_main]; positivity
    calc _ ≤ K_IV * (K_main * ((4 : ℝ) ^ (m / (y + 1)) * (y : ℝ) ^ (-(1 - (5 / 9 : ℝ)))) +
            (4 : ℝ) ^ (m / (y + 1)) * (Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) :=
          h1.trans_eq (by dsimp only [K_IV, K_main, C₁]; ring)
      _ ≤ K_IV * (K_main * (D * M) + M) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hIVmain hKmnn) hIVtail) hKIVnn
      _ = K_IV * (K_main * D + 1) * M := by ring
  refine (Char2Chowla.Part18a.four_region_full_space_even_decomposition_full h₀ (m := m) (K := K)
    (hstar := hstar) (y := y) hm1 hKhalf).trans ?_
  calc _ ≤ (3 + C₁ ^ 2) * M + K_IV * (K_main * D + 1) * M := add_le_add h0123 hTIV
    _ = C * M := by dsimp only [C]; ring

/-- **Theorem 1.1 in the degree variable `n = 2m`, unconditional, at rate `-(4/9) + ε`.** -/
theorem theorem_1_1_full_space_even_deg_zmod2_fourNinths
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ m : ℕ, N₀ ≤ 2 * m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤
        C * ((2 * m : ℕ) : ℝ) ^ (-(4 / 9 : ℝ) + ε) := by
  obtain ⟨C, M₀, hC, hM⟩ := theorem_1_1_full_space_even_zmod2_fourNinths h₀ hh₀ hε
  refine ⟨C * (2 : ℝ) ^ (4 / 9 : ℝ), 2 * M₀, mul_pos hC (by positivity), fun m hm => ?_⟩
  have h1 := hM m (by omega)
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have h2 : (m : ℝ) ^ (-(4 / 9 : ℝ) + ε) ≤
      (2 : ℝ) ^ (4 / 9 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(4 / 9 : ℝ) + ε) := by
    by_cases hs : (-(4 / 9 : ℝ) + ε) ≤ 0
    · have h3 : (m : ℝ) ^ (-(4 / 9 : ℝ) + ε) =
          (2 : ℝ) ^ (-(-(4 / 9 : ℝ) + ε)) * ((2 * m : ℕ) : ℝ) ^ (-(4 / 9 : ℝ) + ε) := by
        rw [hcast, Real.mul_rpow (by norm_num) hmnn, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      rw [h3]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (Real.rpow_nonneg (by positivity) _)
    · calc (m : ℝ) ^ (-(4 / 9 : ℝ) + ε) ≤ 1 * ((2 * m : ℕ) : ℝ) ^ (-(4 / 9 : ℝ) + ε) := by
            rw [one_mul]; exact Real.rpow_le_rpow hmnn (by rw [hcast]; linarith) (by linarith)
        _ ≤ (2 : ℝ) ^ (4 / 9 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(4 / 9 : ℝ) + ε) :=
            mul_le_mul_of_nonneg_right (Real.one_le_rpow (by norm_num) (by norm_num))
              (Real.rpow_nonneg (by positivity) _)
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)).trans_eq (by ring)

/-- **Theorem 1.1 in the `2 * (m : ℝ)` normalization, unconditional, at rate `-(4/9) + ε`.** -/
theorem theorem_1_1_full_space_even_zmod2_fourNinths_two_m
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤
        C * (2 * (m : ℝ)) ^ (-(4 / 9 : ℝ) + ε) := by
  obtain ⟨C, N₀, hC, hM⟩ := theorem_1_1_full_space_even_deg_zmod2_fourNinths h₀ hh₀ hε
  refine ⟨C, N₀, hC, fun m hm => ?_⟩
  have h1 := hM m (by omega)
  rwa [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring] at h1

end FourNinthsTheorem

end Char2Chowla.Part18c

#print axioms Char2Chowla.Part18c.box_factorization_canonical
#print axioms Char2Chowla.Part18c.localWalsh_bounds_fiveNinths
#print axioms Char2Chowla.Part18c.region_IV_fiber_plancherel_bound_fiveNinths
#print axioms Char2Chowla.Part18c.region_IV_stratum_bound_fiveNinths
#print axioms Char2Chowla.Part18c.region_IV_real_bound_fiveNinths
#print axioms Char2Chowla.Part18c.theorem_1_1_full_space_even_zmod2_fourNinths
#print axioms Char2Chowla.Part18c.theorem_1_1_full_space_even_deg_zmod2_fourNinths
#print axioms Char2Chowla.Part18c.theorem_1_1_full_space_even_zmod2_fourNinths_two_m
