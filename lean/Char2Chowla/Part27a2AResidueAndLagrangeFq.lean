/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part27a1FrobSplitAndMobiusFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27a2A: General `K[X]` Residue Calculus, Pure Char-2 Lagrange–Newton Identity & Infinity-Place Invariance

Author: nap

For every characteristic-2 field `K`:
1. `resInfK`: fraction-additive residue at infinity built on `Part11.resInf`, with scaling,
   Bezout/CRT splitting, base-change (`Polynomial.map`), and linear-factor evaluation.
2. Pure characteristic-2 Lagrange–Newton residue identity: for any finite set `Γ` of square
   roots `γ` (`α = γ²`) of a monic squarefree `F = F₀² + X F₁²`,
   `∑_{g ∈ Γ} numPsiK F₀ F₁ (g²) / F₁(g²)⁴ = dalenZ Γ + c_{|Γ|}` identically in `L`,
   where `c_n = C(n,2) + C(n,3) + C(n,4) mod 2`.
3. `phiDFK`: global Double-Frobenius phase in `K` equal to `resInfK` at `F₁²`, plus exact
   sub-box invariance of the even-degree infinity residue (`evenInfResK_invariance`, handling
   arbitrary nonzero leading coefficients of `F₁`) and exact constancy of the odd-degree
   infinity residue (`oddInfResK_eq`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part27a2A

open Polynomial Finset
open Char2Chowla.Part27a1
open scoped Classical

/-! ## §1. Fraction-Additive Residue at Infinity `resInfK` -/

section ResInfK

variable {K : Type*} [Field K]

/-- Residue at infinity of `N / D` in `K`: coefficient of `X^{deg D - 1}` in `(N mod D) / lc(D)`. -/
noncomputable def resInfK (N D : K[X]) : K :=
  if D = 0 then 0
  else D.leadingCoeff⁻¹ * Char2Chowla.Part11.resInf N (Polynomial.C D.leadingCoeff⁻¹ * D)

private theorem monic_inv_lc_mul {D : K[X]} (hD : D ≠ 0) :
    (Polynomial.C D.leadingCoeff⁻¹ * D).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hD)]

private theorem natDegree_inv_lc_mul {D : K[X]} (hD : D ≠ 0) :
    (Polynomial.C D.leadingCoeff⁻¹ * D).natDegree = D.natDegree :=
  Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hD))

theorem resInfK_of_monic (N : K[X]) {D : K[X]} (hD : D.Monic) :
    resInfK N D = Char2Chowla.Part11.resInf N D := by
  unfold resInfK
  rw [ite_eq_right hD.ne_zero, hD.leadingCoeff, inv_one, map_one, one_mul, one_mul]

@[simp] theorem resInfK_zero_left (D : K[X]) : resInfK 0 D = 0 := by
  unfold resInfK; split_ifs
  · rfl
  · rw [Char2Chowla.Part11.resInf_zero, mul_zero]

@[simp] theorem resInfK_zero_right (N : K[X]) : resInfK N 0 = 0 := by
  simp [resInfK]

theorem resInfK_add_left (N₁ N₂ D : K[X]) :
    resInfK (N₁ + N₂) D = resInfK N₁ D + resInfK N₂ D := by
  unfold resInfK; split_ifs
  · simp
  · rw [Char2Chowla.Part11.resInf_add, mul_add]

theorem resInfK_C_mul_left (c : K) (N D : K[X]) :
    resInfK (Polynomial.C c * N) D = c * resInfK N D := by
  unfold resInfK; split_ifs
  · simp
  · rw [← Polynomial.smul_eq_C_mul, Char2Chowla.Part11.resInf_smul]; ring

theorem resInfK_C_mul_right {c : K} (hc : c ≠ 0) (N D : K[X]) :
    resInfK N (Polynomial.C c * D) = c⁻¹ * resInfK N D := by
  by_cases hD : D = 0
  · subst hD; simp
  · have hcD : Polynomial.C c * D ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hD
    unfold resInfK
    rw [ite_eq_right hcD, ite_eq_right hD]
    have hlc : (Polynomial.C c * D).leadingCoeff = c * D.leadingCoeff := by
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    have hpoly : Polynomial.C (Polynomial.C c * D).leadingCoeff⁻¹ * (Polynomial.C c * D) =
        Polynomial.C D.leadingCoeff⁻¹ * D := by
      rw [hlc, mul_inv, map_mul,
        show Polynomial.C c⁻¹ * Polynomial.C D.leadingCoeff⁻¹ * (Polynomial.C c * D) =
          Polynomial.C D.leadingCoeff⁻¹ * (Polynomial.C c⁻¹ * Polynomial.C c) * D by ring,
        ← map_mul, inv_mul_cancel₀ hc, map_one, mul_one]
    rw [hpoly, hlc, mul_inv]; ring

theorem resInfK_scale {c : K} (hc : c ≠ 0) (N D : K[X]) :
    resInfK (Polynomial.C c * N) (Polynomial.C c * D) = resInfK N D := by
  rw [resInfK_C_mul_left, resInfK_C_mul_right hc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

theorem resInfK_eq_zero_of_deg_zero (N : K[X]) {D : K[X]} (hD : D.natDegree = 0) :
    resInfK N D = 0 := by
  unfold resInfK; split_ifs with h0
  · rfl
  · have hdeg : (Polynomial.C D.leadingCoeff⁻¹ * D).natDegree = 0 := by
      rw [natDegree_inv_lc_mul h0, hD]
    unfold Char2Chowla.Part11.resInf
    rw [hdeg]; simp

theorem resInfK_eq_zero_of_dvd {N D : K[X]} (hdvd : D ∣ N) : resInfK N D = 0 := by
  unfold resInfK; split_ifs with h0
  · rfl
  · set M := Polynomial.C D.leadingCoeff⁻¹ * D
    have hMm : M.Monic := monic_inv_lc_mul h0
    have hMdvd : M ∣ N := by
      obtain ⟨k, rfl⟩ := hdvd
      refine ⟨Polynomial.C D.leadingCoeff * k, ?_⟩
      dsimp only [M]
      rw [← mul_assoc, mul_comm (Polynomial.C D.leadingCoeff⁻¹ * D), ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr h0), map_one, one_mul]
    have hmod : N %ₘ M = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hMm).mpr hMdvd
    unfold Char2Chowla.Part11.resInf
    split_ifs
    · simp
    · rw [hmod, Polynomial.coeff_zero, mul_zero]

theorem resInfK_eq_of_dvd_sub {N₁ N₂ D : K[X]} (hdvd : D ∣ N₁ - N₂) :
    resInfK N₁ D = resInfK N₂ D := by
  have h0 : resInfK (N₁ - N₂) D = 0 := resInfK_eq_zero_of_dvd hdvd
  have h1 : N₁ = (N₁ - N₂) + N₂ := by ring
  rw [h1, resInfK_add_left, h0, zero_add]

theorem resInfK_eq_zero_of_deg_le {N D : K[X]} (h : N.natDegree + 2 ≤ D.natDegree) :
    resInfK N D = 0 := by
  by_cases hD : D = 0
  · subst hD; simp
  · unfold resInfK; rw [ite_eq_right hD]
    have hMm := monic_inv_lc_mul hD
    have hMd := natDegree_inv_lc_mul hD
    rw [Char2Chowla.Part11.resInf_eq_zero_of_natDegree_add_two_le hMm (by omega), mul_zero]

private theorem resInf_mul_monic_right (N : K[X]) {D₁ D₂ : K[X]} (h1 : D₁.Monic) (h2 : D₂.Monic) :
    Char2Chowla.Part11.resInf (N * D₂) (D₁ * D₂) = Char2Chowla.Part11.resInf N D₁ := by
  by_cases hd1 : D₁.natDegree = 0
  · have hD1 : D₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero h1 hd1
    subst hD1; rw [one_mul, ← resInfK_of_monic _ h2, resInfK_eq_zero_of_dvd (dvd_mul_left D₂ N)]
    rw [← resInfK_of_monic _ Polynomial.monic_one, resInfK_eq_zero_of_deg_zero N Polynomial.natDegree_one]
  · set R := N %ₘ D₁
    have h12 : (D₁ * D₂).Monic := h1.mul h2
    have hd12 : (D₁ * D₂).natDegree = D₁.natDegree + D₂.natDegree :=
      Polynomial.natDegree_mul h1.ne_zero h2.ne_zero
    have hRd : R.natDegree < D₁.natDegree :=
      Polynomial.natDegree_modByMonic_lt N h1 (Char2Chowla.Part11.ne_one_of_one_le_natDegree (by omega))
    have hdvd : D₁ * D₂ ∣ N * D₂ - R * D₂ := by
      refine ⟨N /ₘ D₁, ?_⟩
      have hsp := Polynomial.modByMonic_add_div N D₁
      linear_combination -D₂ * hsp
    have hreq : Char2Chowla.Part11.resInf (N * D₂) (D₁ * D₂) =
        Char2Chowla.Part11.resInf (R * D₂) (D₁ * D₂) := by
      rw [← resInfK_of_monic _ h12, ← resInfK_of_monic _ h12]
      exact resInfK_eq_of_dvd_sub hdvd
    have hRDlt : (R * D₂).natDegree < (D₁ * D₂).natDegree := by
      rw [hd12]
      exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega)
    rw [hreq, Char2Chowla.Part11.resInf_eq_coeff (by omega),
      Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt h12 hRDlt,
      Char2Chowla.Part11.resInf_eq_coeff (by omega)]
    have hidx : (D₁ * D₂).natDegree - 1 = (D₁.natDegree - 1) + D₂.natDegree := by omega
    rw [hidx, Char2Chowla.Part11.coeff_mul_of_le R D₂ (by omega) le_rfl,
      h2.coeff_natDegree, mul_one]

theorem resInfK_mul_right (N : K[X]) {D₁ D₂ : K[X]} (h1 : D₁ ≠ 0) (h2 : D₂ ≠ 0) :
    resInfK (N * D₂) (D₁ * D₂) = resInfK N D₁ := by
  set c₁ := D₁.leadingCoeff; set c₂ := D₂.leadingCoeff
  have hc1 : c₁ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h1
  have hc2 : c₂ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h2
  set M₁ := Polynomial.C c₁⁻¹ * D₁; set M₂ := Polynomial.C c₂⁻¹ * D₂
  have hM1 : M₁.Monic := monic_inv_lc_mul h1
  have hM2 : M₂.Monic := monic_inv_lc_mul h2
  have hD1 : D₁ = Polynomial.C c₁ * M₁ := by
    dsimp only [M₁]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc1, map_one, one_mul]
  have hD2 : D₂ = Polynomial.C c₂ * M₂ := by
    dsimp only [M₂]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc2, map_one, one_mul]
  conv_lhs => rw [hD1, hD2]
  rw [show N * (Polynomial.C c₂ * M₂) = Polynomial.C c₂ * (N * M₂) by ring,
    show Polynomial.C c₁ * M₁ * (Polynomial.C c₂ * M₂) = Polynomial.C c₂ * (Polynomial.C c₁ * (M₁ * M₂)) by ring,
    resInfK_scale hc2, resInfK_C_mul_right hc1, resInfK_of_monic _ (hM1.mul hM2),
    resInf_mul_monic_right N hM1 hM2]
  conv_rhs => rw [hD1, resInfK_C_mul_right hc1, resInfK_of_monic _ hM1]

/-- **Fraction additivity of `resInfK`**: `resInfK N₁ D₁ + resInfK N₂ D₂ = resInfK (N₁ D₂ + N₂ D₁) (D₁ D₂)`. -/
theorem resInfK_add_frac {N₁ N₂ D₁ D₂ : K[X]} (h1 : D₁ ≠ 0) (h2 : D₂ ≠ 0) :
    resInfK N₁ D₁ + resInfK N₂ D₂ = resInfK (N₁ * D₂ + N₂ * D₁) (D₁ * D₂) := by
  rw [resInfK_add_left, resInfK_mul_right N₁ h1 h2, mul_comm D₁ D₂, resInfK_mul_right N₂ h2 h1]

/-- **Cauchy / partial-fraction split**: if `U * D₁ + V * D₂ = 1`, then
`resInfK N (D₁ * D₂) = resInfK (N * V) D₁ + resInfK (N * U) D₂`. -/
theorem resInfK_coprime_split {N D₁ D₂ U V : K[X]} (h1 : D₁ ≠ 0) (h2 : D₂ ≠ 0)
    (hbez : U * D₁ + V * D₂ = 1) :
    resInfK N (D₁ * D₂) = resInfK (N * V) D₁ + resInfK (N * U) D₂ := by
  rw [resInfK_add_frac h1 h2]
  congr 1
  calc N = N * (U * D₁ + V * D₂) := by rw [hbez, mul_one]
    _ = N * V * D₂ + N * U * D₁ := by ring

theorem resInfK_X_add_C (N : K[X]) (a : K) :
    resInfK N (Polynomial.X + Polynomial.C a) = N.eval (-a) := by
  have hm : (Polynomial.X + Polynomial.C a : K[X]).Monic := Polynomial.monic_X_add_C a
  have hd : (Polynomial.X + Polynomial.C a : K[X]).natDegree = 1 := Polynomial.natDegree_X_add_C a
  rw [resInfK_of_monic _ hm, Char2Chowla.Part11.resInf_eq_coeff (by omega), hd]
  simp only [Nat.sub_self]
  have hmod : N %ₘ (Polynomial.X + Polynomial.C a) = Polynomial.C (N.eval (-a)) := by
    have hsub : Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) := by
      simp [sub_eq_add_neg]
    rw [hsub, Polynomial.modByMonic_X_sub_C_eq_C_eval]
  rw [hmod, Polynomial.coeff_C_zero]

/-- Base change of `resInfK` under any field homomorphism `ι : K →+* L`. -/
theorem resInfK_map {L : Type*} [Field L] (ι : K →+* L) (N D : K[X]) :
    ι (resInfK N D) = resInfK (N.map ι) (D.map ι) := by
  by_cases hD : D = 0
  · subst hD; simp
  · have hDm : D.map ι ≠ 0 := Polynomial.map_ne_zero_iff ι.injective |>.mpr hD
    set c := D.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hD
    set M := Polynomial.C c⁻¹ * D
    have hM : M.Monic := monic_inv_lc_mul hD
    have hMm : (M.map ι).Monic := hM.map ι
    have hDmap : D.map ι = Polynomial.C (ι c) * M.map ι := by
      rw [← Polynomial.map_C, ← Polynomial.map_mul]; congr 1
      dsimp only [M]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
    have hMdeg : (M.map ι).natDegree = M.natDegree := hM.natDegree_map ι
    have hres_map : ι (Char2Chowla.Part11.resInf N M) =
        Char2Chowla.Part11.resInf (N.map ι) (M.map ι) := by
      unfold Char2Chowla.Part11.resInf
      rw [hMdeg]
      split_ifs
      · exact map_zero ι
      · rw [← Polynomial.coeff_map, Polynomial.map_modByMonic ι hM]
    rw [hDmap, resInfK_C_mul_right (map_ne_zero_iff ι ι.injective |>.mpr hc),
      resInfK_of_monic _ hMm]
    unfold resInfK
    rw [ite_eq_right hD, map_mul, map_inv₀, hres_map]

/-- **Partial-fraction evaluation of `resInfK` over distinct linear factors** in characteristic 2. -/
theorem resInfK_prod_linear_char2 {L : Type*} [Field L] [CharP L 2] (S : Finset L) (N : L[X]) :
    resInfK N (∏ r ∈ S, (Polynomial.X + Polynomial.C r)) =
      ∑ r ∈ S, N.eval r / ∏ r' ∈ S.erase r, (r + r') := by
  induction S using Finset.induction_on generalizing N with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact resInfK_eq_zero_of_deg_zero N Polynomial.natDegree_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    set P_s : L[X] := ∏ r ∈ s, (Polynomial.X + Polynomial.C r)
    have hPm : P_s.Monic := Polynomial.monic_prod_of_monic s _ (fun r _ => Polynomial.monic_X_add_C r)
    have hlin : (Polynomial.X + Polynomial.C a : L[X]).Monic := Polynomial.monic_X_add_C a
    have hPa : P_s.eval a = ∏ r' ∈ s, (a + r') := by
      dsimp only [P_s]; rw [Polynomial.eval_prod]
      exact Finset.prod_congr rfl (fun r' _ => by simp)
    have hPa0 : P_s.eval a ≠ 0 := by
      rw [hPa]; refine Finset.prod_ne_zero_iff.mpr (fun r' hr' => ?_)
      intro h0; exact ha (((add_eq_zero_iff_eq_K (K := L)).mp h0) ▸ hr')
    -- Explicit Bezout identity: U * (X + a) + C (P_s(a)⁻¹) * P_s = 1
    set Q : L[X] := (P_s - Polynomial.C (P_s.eval a)) /ₘ (Polynomial.X + Polynomial.C a)
    have hdiv : (Polynomial.X + Polynomial.C a) * Q = P_s - Polynomial.C (P_s.eval a) := by
      have hsp := Polynomial.modByMonic_add_div (P_s - Polynomial.C (P_s.eval a)) (Polynomial.X + Polynomial.C a)
      have hmod0 : (P_s - Polynomial.C (P_s.eval a)) %ₘ (Polynomial.X + Polynomial.C a) = 0 := by
        have hsub : Polynomial.X + Polynomial.C a = Polynomial.X - Polynomial.C (-a) := by simp [sub_eq_add_neg]
        rw [hsub, Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_sub, Polynomial.eval_C]
        have hneg : -a = a := by symm; exact eq_neg_of_add_eq_zero_left (add_self_K a)
        rw [hneg, sub_self, map_zero]
      rw [hmod0, zero_add] at hsp; exact hsp
    have hbez : (-Polynomial.C (P_s.eval a)⁻¹ * Q) * (Polynomial.X + Polynomial.C a) +
        Polynomial.C (P_s.eval a)⁻¹ * P_s = 1 := by
      have h1 : (-Polynomial.C (P_s.eval a)⁻¹ * Q) * (Polynomial.X + Polynomial.C a) =
          -Polynomial.C (P_s.eval a)⁻¹ * (P_s - Polynomial.C (P_s.eval a)) := by
        rw [← hdiv]; ring
      rw [h1]; calc -Polynomial.C (P_s.eval a)⁻¹ * (P_s - Polynomial.C (P_s.eval a)) +
            Polynomial.C (P_s.eval a)⁻¹ * P_s
          = Polynomial.C (P_s.eval a)⁻¹ * Polynomial.C (P_s.eval a) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hPa0, map_one]
    rw [resInfK_coprime_split hlin.ne_zero hPm.ne_zero hbez]
    have hneg_a : -a = a := by symm; exact eq_neg_of_add_eq_zero_left (add_self_K a)
    have hterm1 : resInfK (N * Polynomial.C (P_s.eval a)⁻¹) (Polynomial.X + Polynomial.C a) =
        N.eval a / ∏ r' ∈ (insert a s).erase a, (a + r') := by
      rw [resInfK_X_add_C, Polynomial.eval_mul, Polynomial.eval_C, hneg_a,
        Finset.erase_insert ha, ← hPa, div_eq_mul_inv]
    rw [hterm1]; congr 1
    rw [ih (N * (-Polynomial.C (P_s.eval a)⁻¹ * Q))]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    have hra : r ≠ a := fun h => ha (h ▸ hr)
    have hPr0 : P_s.eval r = 0 := by
      dsimp only [P_s]; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hr (by simp [add_self_K])
    have hQeval : (r + a) * Q.eval r = -P_s.eval a := by
      have h := congrArg (Polynomial.eval r) hdiv
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_sub, hPr0, zero_sub] at h
      exact h
    have hUeval : (-Polynomial.C (P_s.eval a)⁻¹ * Q).eval r = (r + a)⁻¹ := by
      simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_C]
      have hra0 : r + a ≠ 0 := fun h0 => hra ((add_eq_zero_iff_eq_K (K := L)).mp h0)
      apply mul_left_cancel₀ hra0
      calc (r + a) * (-(P_s.eval a)⁻¹ * Q.eval r)
          = -(P_s.eval a)⁻¹ * ((r + a) * Q.eval r) := by ring
        _ = -(P_s.eval a)⁻¹ * (-P_s.eval a) := by rw [hQeval]
        _ = (P_s.eval a)⁻¹ * P_s.eval a := by ring
        _ = 1 := inv_mul_cancel₀ hPa0
        _ = (r + a) * (r + a)⁻¹ := (mul_inv_cancel₀ hra0).symm
    rw [Polynomial.eval_mul, hUeval, Finset.erase_insert_of_ne hra.symm, Finset.prod_insert (by simp [ha])]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

end ResInfK

/-! ## §2. Pure Characteristic-2 Lagrange–Newton Residue Identity -/

section LagrangeNewton

variable {K : Type*} [Field K] [CharP K 2]

/-- The rational differential numerator `Num(F₀, F₁) = X S G + X F₀ F₀' F₁ F₁'`,
where `S = (F₀')² + X (F₁')²` and `G = F₀ F₀' + X F₁ F₁'`. -/
noncomputable def numPsiK (F₀ F₁ : K[X]) : K[X] :=
  let d0 := F₀.derivative
  let d1 := F₁.derivative
  let S := d0 ^ 2 + Polynomial.X * d1 ^ 2
  let G := F₀ * d0 + Polynomial.X * F₁ * d1
  Polynomial.X * S * G + Polynomial.X * F₀ * d0 * F₁ * d1

/-- Global Double-Frobenius phase `phiDFK M F₀ W ∈ K` for monic `M` (`M² ∣ F₀ W - 1`). -/
noncomputable def phiDFK (M F₀ W : K[X]) : K :=
  let d0 := F₀.derivative
  let d1 := M.derivative
  let S := d0 ^ 2 + Polynomial.X * d1 ^ 2
  let num1 := Polynomial.X * d0 * S * W
  let num2 := Polynomial.X ^ 2 * d1 * S * W ^ 2 + Polynomial.X * d1 * d0 * W
  resInfK num1 (M ^ 2) + resInfK num2 M

/-- Exact degree-dependent parity constant `c_n = C(n,2) + C(n,3) + C(n,4) ∈ ZMod 2`. -/
def cnConst (n : ℕ) : ZMod 2 :=
  ((Nat.choose n 2 + Nat.choose n 3 + Nat.choose n 4 : ℕ) : ZMod 2)

/-- Unordered-pair Berlekamp–Dalén sum `z(Γ) = ∑_{{x,y} ⊆ Γ} x y / (x + y)²` in `L`. -/
noncomputable def dalenZFinset {L : Type*} [Field L] (Γ : Finset L) : L :=
  ∑ p ∈ Γ.powersetCard 2, (∏ x ∈ p, x) / (∑ x ∈ p, x) ^ 2

private theorem char2_newton_cubic {L : Type*} [Field L] [CharP L 2] {ι : Type*}
    (s : Finset ι) (t : ι → L) :
    let e1 := ∑ i ∈ s, t i
    let e2 := ∑ p ∈ s.powersetCard 2, ∏ i ∈ p, t i
    let e3 := ∑ p ∈ s.powersetCard 3, ∏ i ∈ p, t i
    e1 ^ 3 + e1 * e2 = (∑ i ∈ s, t i ^ 3) + e3 := by
  induction s using Finset.induction_on with
  | empty =>
    have h3e : (∅ : Finset ι).powersetCard 3 = ∅ := by simp
    simp [h3e]
  | insert a s ha ih =>
    dsimp only at ih ⊢
    set e1 := ∑ i ∈ s, t i
    set e2 := ∑ p ∈ s.powersetCard 2, ∏ i ∈ p, t i
    set e3 := ∑ p ∈ s.powersetCard 3, ∏ i ∈ p, t i
    have h1 : (∑ i ∈ insert a s, t i) = t a + e1 := Finset.sum_insert ha
    have h2 : (∑ p ∈ (insert a s).powersetCard 2, ∏ i ∈ p, t i) = t a * e1 + e2 := by
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [add_comm]; congr 1
        rw [Finset.sum_image (by
          intro p₁ hp₁ p₂ hp₂ heq
          have ha1 : a ∉ p₁ := fun h => ha ((Finset.mem_powersetCard.mp hp₁).1 h)
          have ha2 : a ∉ p₂ := fun h => ha ((Finset.mem_powersetCard.mp hp₂).1 h)
          rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, heq])]
        rw [Finset.mul_sum, Finset.powersetCard_one, Finset.sum_map]
        refine Finset.sum_congr rfl (fun x hx => ?_)
        have hax : a ∉ ({x} : Finset ι) := Finset.notMem_singleton.mpr (fun h => ha (h ▸ hx))
        change ∏ i ∈ insert a {x}, t i = t a * t x
        rw [Finset.prod_insert hax, Finset.prod_singleton]
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp2
        exact ha ((Finset.mem_powersetCard.mp hp1).1 (Finset.mem_insert_self a q))
    have h3 : (∑ p ∈ (insert a s).powersetCard 3, ∏ i ∈ p, t i) = t a * e2 + e3 := by
      rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · rw [add_comm]; congr 1
        rw [Finset.sum_image (by
          intro p₁ hp₁ p₂ hp₂ heq
          have ha1 : a ∉ p₁ := fun h => ha ((Finset.mem_powersetCard.mp hp₁).1 h)
          have ha2 : a ∉ p₂ := fun h => ha ((Finset.mem_powersetCard.mp hp₂).1 h)
          rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, heq])]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p hp => ?_)
        have hap : a ∉ p := fun h => ha ((Finset.mem_powersetCard.mp hp).1 h)
        rw [Finset.prod_insert hap]
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp2
        exact ha ((Finset.mem_powersetCard.mp hp1).1 (Finset.mem_insert_self a q))
    rw [h1, h2, h3, Finset.sum_insert ha]
    have h2z : (2 : L) = 0 := two_eq_zero_K
    have hexp : (t a + e1) ^ 3 + (t a + e1) * (t a * e1 + e2) =
        t a ^ 3 + (e1 ^ 3 + e1 * e2) + t a * e2 + 2 * (2 * t a ^ 2 * e1 + 2 * t a * e1 ^ 2) := by ring
    rw [hexp, h2z, zero_mul, add_zero, ih]; ring

private theorem lagrange_pair_sum {L : Type*} [Field L] [CharP L 2] (a b : L) (hab : a ≠ b) :
    a ^ 3 / (a + b) ^ 3 + b ^ 3 / (a + b) ^ 3 = 1 + a * b / (a + b) ^ 2 := by
  have h0 : a + b ≠ 0 := fun h => hab ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have h2z : (2 : L) = 0 := two_eq_zero_K
  field_simp [h0]
  linear_combination -(2 * a ^ 2 * b + 2 * a * b ^ 2) * h2z

private theorem lagrange_triple_sum {L : Type*} [Field L] [CharP L 2] (a b c : L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    a ^ 4 / ((a + b) ^ 2 * (a + c) ^ 2) +
    b ^ 4 / ((b + a) ^ 2 * (b + c) ^ 2) +
    c ^ 4 / ((c + a) ^ 2 * (c + b) ^ 2) = 1 := by
  have h1 : a + b ≠ 0 := fun h => hab ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have h2 : a + c ≠ 0 := fun h => hac ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have h3 : b + c ≠ 0 := fun h => hbc ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have hbase : a ^ 2 / ((a + b) * (a + c)) + b ^ 2 / ((b + a) * (b + c)) +
      c ^ 2 / ((c + a) * (c + b)) = 1 := by
    have hba : b + a = a + b := add_comm b a
    have hca : c + a = a + c := add_comm c a
    have hcb : c + b = b + c := add_comm c b
    rw [hba, hca, hcb]
    field_simp [h1, h2, h3]
    have h2z : (2 : L) = 0 := two_eq_zero_K
    linear_combination -(a * b * c) * h2z
  have hsq := congrArg (fun x : L => x ^ 2) hbase
  rw [CharTwo.add_sq, CharTwo.add_sq, div_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow,
    one_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hsq
  exact hsq

private theorem lagrange_quad_sum {L : Type*} [Field L] [CharP L 2] (a b c d : L)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    a ^ 3 / ((a + b) * (a + c) * (a + d)) +
    b ^ 3 / ((b + a) * (b + c) * (b + d)) +
    c ^ 3 / ((c + a) * (c + b) * (c + d)) +
    d ^ 3 / ((d + a) * (d + b) * (d + c)) = 1 := by
  have h1 : a + b ≠ 0 := fun h => hab ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have h2 : a + c ≠ 0 := fun h => hac ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have h3 : a + d ≠ 0 := fun h => had ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have h4 : b + c ≠ 0 := fun h => hbc ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have h5 : b + d ≠ 0 := fun h => hbd ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have h6 : c + d ≠ 0 := fun h => hcd ((add_eq_zero_iff_eq_K (K := L)).mp h)
  have hba : b + a = a + b := add_comm b a
  have hca : c + a = a + c := add_comm c a
  have hda : d + a = a + d := add_comm d a
  have hcb : c + b = b + c := add_comm c b
  have hdb : d + b = b + d := add_comm d b
  have hdc : d + c = c + d := add_comm d c
  rw [hba, hca, hda, hcb, hdb, hdc]
  field_simp [h1, h2, h3, h4, h5, h6]
  have h2z : (2 : L) = 0 := two_eq_zero_K
  linear_combination -(b ^ 2 * c ^ 2 * d ^ 2 + 2 * a * b * c ^ 2 * d ^ 2 +
    2 * a * b ^ 2 * c * d ^ 2 + 2 * a * b ^ 2 * c ^ 2 * d + a ^ 2 * c ^ 2 * d ^ 2 +
    2 * a ^ 2 * b * c * d ^ 2 + 2 * a ^ 2 * b * c ^ 2 * d + a ^ 2 * b ^ 2 * d ^ 2 +
    2 * a ^ 2 * b ^ 2 * c * d + a ^ 2 * b ^ 2 * c ^ 2) * h2z

private theorem double_sum_powersetCard_succ {L : Type*} [Field L] (Γ : Finset L) (k : ℕ)
    (f : L → Finset L → L) :
    (∑ g ∈ Γ, ∑ q ∈ (Γ.erase g).powersetCard k, f g q) =
      ∑ p ∈ Γ.powersetCard (k + 1), ∑ g ∈ p, f g (p.erase g) := by
  rw [← Finset.sum_sigma (s := Γ) (t := fun g => (Γ.erase g).powersetCard k) (f := fun x => f x.1 x.2),
    ← Finset.sum_sigma (s := Γ.powersetCard (k + 1)) (t := fun p => p) (f := fun y => f y.2 (y.1.erase y.2))]
  refine Finset.sum_bij (fun x _ => ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨g, q⟩ hx
    have hg : g ∈ Γ := (Finset.mem_sigma.mp hx).1
    obtain ⟨hqsub, hqcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).2
    have hgn : g ∉ q := fun h => (Finset.mem_erase.mp (hqsub h)).1 rfl
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self g q⟩
    · exact Finset.insert_subset_iff.mpr ⟨hg, hqsub.trans (Finset.erase_subset g Γ)⟩
    · rw [Finset.card_insert_of_notMem hgn, hqcard]
  · rintro ⟨g₁, q₁⟩ hx₁ ⟨g₂, q₂⟩ hx₂ heq
    have hgEq : g₁ = g₂ := congrArg Sigma.snd heq
    have hpEq : insert g₁ q₁ = insert g₂ q₂ := congrArg Sigma.fst heq
    subst hgEq
    have hgn1 : g₁ ∉ q₁ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx₁).2).1 h)).1 rfl
    have hgn2 : g₁ ∉ q₂ := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx₂).2).1 h)).1 rfl
    have hqEq : q₁ = q₂ := by rw [← Finset.erase_insert hgn1, ← Finset.erase_insert hgn2, hpEq]
    subst hqEq; rfl
  · rintro ⟨p, g⟩ hy
    obtain ⟨hp_sub, hp_card⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hy).1
    have hgp : g ∈ p := (Finset.mem_sigma.mp hy).2
    refine ⟨⟨g, p.erase g⟩, Finset.mem_sigma.mpr ⟨hp_sub hgp, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩⟩, ?_⟩
    · exact Finset.erase_subset_erase g hp_sub
    · rw [Finset.card_erase_of_mem hgp, hp_card]; omega
    · simp [Finset.insert_erase hgp]
  · rintro ⟨g, q⟩ hx
    have hgn : g ∉ q := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).2).1 h)).1 rfl
    dsimp only; rw [Finset.erase_insert hgn]

private theorem sum_elem_u3_ub_b2 {L : Type*} [Field L] [CharP L 2] (Γ : Finset L) :
    (∑ g ∈ Γ,
      let u := ∑ h ∈ Γ.erase g, g / (g + h)
      let b := ∑ q ∈ (Γ.erase g).powersetCard 2, ∏ h ∈ q, g / (g + h)
      u ^ 3 + u * b + b ^ 2) =
    dalenZFinset Γ + ((Nat.choose Γ.card 2 + Nat.choose Γ.card 3 + Nat.choose Γ.card 4 : ℕ) : L) := by
  have hpt : ∀ g ∈ Γ,
      (let u := ∑ h ∈ Γ.erase g, g / (g + h)
       let b := ∑ q ∈ (Γ.erase g).powersetCard 2, ∏ h ∈ q, g / (g + h)
       u ^ 3 + u * b + b ^ 2) =
      (∑ h ∈ Γ.erase g, (g / (g + h)) ^ 3) +
      (∑ q ∈ (Γ.erase g).powersetCard 2, (∏ h ∈ q, g / (g + h)) ^ 2) +
      (∑ q ∈ (Γ.erase g).powersetCard 3, ∏ h ∈ q, g / (g + h)) := fun g _ => by
    dsimp only
    rw [char2_newton_cubic (Γ.erase g) (fun h => g / (g + h))]
    have hsq : (∑ q ∈ (Γ.erase g).powersetCard 2, ∏ h ∈ q, g / (g + h)) ^ 2 =
        ∑ q ∈ (Γ.erase g).powersetCard 2, (∏ h ∈ q, g / (g + h)) ^ 2 := by
      have hgen : ∀ (s : Finset (Finset L)) (f : Finset L → L),
          (∑ x ∈ s, f x) ^ 2 = ∑ x ∈ s, (f x) ^ 2 := fun s f => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, CharTwo.add_sq, ih, Finset.sum_insert ha]
      exact hgen _ _
    rw [hsq]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Term 1: pairs -> dalenZFinset Γ + C(|Γ|, 2)
  have hT1 : (∑ g ∈ Γ, ∑ h ∈ Γ.erase g, (g / (g + h)) ^ 3) =
      dalenZFinset Γ + ((Nat.choose Γ.card 2 : ℕ) : L) := by
    have h1 := double_sum_powersetCard_succ Γ 1 (fun g q => ∏ h ∈ q, (g / (g + h)) ^ 3)
    have hlhs : (∑ g ∈ Γ, ∑ h ∈ Γ.erase g, (g / (g + h)) ^ 3) =
        ∑ g ∈ Γ, ∑ q ∈ (Γ.erase g).powersetCard 1, ∏ h ∈ q, (g / (g + h)) ^ 3 := by
      refine Finset.sum_congr rfl (fun g _ => ?_)
      rw [Finset.powersetCard_one, Finset.sum_map]
      exact Finset.sum_congr rfl (fun h _ => by simp)
    rw [hlhs, h1]
    have hpair : ∀ p ∈ Γ.powersetCard 2,
        (∑ g ∈ p, ∏ h ∈ p.erase g, (g / (g + h)) ^ 3) =
          (∏ x ∈ p, x) / (∑ x ∈ p, x) ^ 2 + 1 := fun p hp => by
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
      have hne : a ∉ ({b} : Finset L) := by simp [hab]
      rw [Finset.sum_pair hab, Finset.prod_pair hab, Finset.sum_pair hab,
        Finset.erase_insert hne, Finset.prod_singleton,
        Finset.erase_insert_of_ne hab, Finset.erase_singleton]
      rw [show (insert a (∅ : Finset L)) = {a} from rfl, Finset.prod_singleton]
      rw [div_pow, div_pow, add_comm b a, lagrange_pair_sum a b hab, add_comm]
    rw [Finset.sum_congr rfl hpair, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_powersetCard]; rfl
  -- Term 2: triples -> C(|Γ|, 3)
  have hT2 : (∑ g ∈ Γ, ∑ q ∈ (Γ.erase g).powersetCard 2, (∏ h ∈ q, g / (g + h)) ^ 2) =
      ((Nat.choose Γ.card 3 : ℕ) : L) := by
    rw [double_sum_powersetCard_succ Γ 2 (fun g q => (∏ h ∈ q, g / (g + h)) ^ 2)]
    have htri : ∀ p ∈ Γ.powersetCard 3,
        (∑ g ∈ p, (∏ h ∈ p.erase g, g / (g + h)) ^ 2) = 1 := fun p hp => by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hp).2
      have ha_bc : a ∉ ({b, c} : Finset L) := by simp [hab, hac]
      have hb_c : b ∉ ({c} : Finset L) := by simp [hbc]
      rw [Finset.sum_insert ha_bc, Finset.sum_pair hbc]
      have ea : (insert a ({b, c} : Finset L)).erase a = {b, c} := Finset.erase_insert ha_bc
      have eb : (insert a ({b, c} : Finset L)).erase b = {a, c} := by
        rw [Finset.erase_insert_of_ne hab, Finset.erase_insert hb_c]
      have ec : (insert a ({b, c} : Finset L)).erase c = {a, b} := by
        rw [Finset.erase_insert_of_ne hac, Finset.erase_insert_of_ne hbc, Finset.erase_singleton]; rfl
      rw [ea, eb, ec, Finset.prod_pair hbc, Finset.prod_pair hac, Finset.prod_pair hab]
      have hrew : ∀ x y z : L, (x / (x + y) * (x / (x + z))) ^ 2 = x ^ 4 / ((x + y) ^ 2 * (x + z) ^ 2) :=
        fun x y z => by rw [mul_pow, div_pow, div_pow, div_mul_div_comm]; ring
      rw [hrew, hrew, hrew, ← add_assoc]
      exact lagrange_triple_sum a b c hab hac hbc
    rw [Finset.sum_congr rfl htri, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
  -- Term 3: quadruples -> C(|Γ|, 4)
  have hT3 : (∑ g ∈ Γ, ∑ q ∈ (Γ.erase g).powersetCard 3, ∏ h ∈ q, g / (g + h)) =
      ((Nat.choose Γ.card 4 : ℕ) : L) := by
    rw [double_sum_powersetCard_succ Γ 3 (fun g q => ∏ h ∈ q, g / (g + h))]
    have hquad : ∀ p ∈ Γ.powersetCard 4, (∑ g ∈ p, ∏ h ∈ p.erase g, g / (g + h)) = 1 := fun p hp => by
      have hcard4 : p.card = 4 := (Finset.mem_powersetCard.mp hp).2
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
      have h3 : (p.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hcard4]
      obtain ⟨b, c, d, hbc, hbd, hcd, heq3⟩ := Finset.card_eq_three.mp h3
      have hp_eq : p = {a, b, c, d} := by
        rw [← Finset.insert_erase ha, heq3]
      have hab : a ≠ b := fun h => by
        have hb : b ∈ p.erase a := heq3 ▸ Finset.mem_insert_self b {c, d}
        exact (Finset.mem_erase.mp hb).1 h.symm
      have hac : a ≠ c := fun h => by
        have hc : c ∈ p.erase a := heq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self c {d})
        exact (Finset.mem_erase.mp hc).1 h.symm
      have had : a ≠ d := fun h => by
        have hd : d ∈ p.erase a := heq3 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self d))
        exact (Finset.mem_erase.mp hd).1 h.symm
      subst hp_eq
      have ha_n : a ∉ ({b, c, d} : Finset L) := by simp [hab, hac, had]
      have hb_n : b ∉ ({c, d} : Finset L) := by simp [hbc, hbd]
      have hc_n : c ∉ ({d} : Finset L) := by simp [hcd]
      rw [Finset.sum_insert ha_n, Finset.sum_insert hb_n, Finset.sum_pair hcd]
      have ea : ({a, b, c, d} : Finset L).erase a = {b, c, d} := Finset.erase_insert ha_n
      have eb : ({a, b, c, d} : Finset L).erase b = {a, c, d} := by
        rw [Finset.erase_insert_of_ne hab, Finset.erase_insert hb_n]
      have ec : ({a, b, c, d} : Finset L).erase c = {a, b, d} := by
        rw [Finset.erase_insert_of_ne hac, Finset.erase_insert_of_ne hbc, Finset.erase_insert hc_n]
      have ed : ({a, b, c, d} : Finset L).erase d = {a, b, c} := by
        rw [Finset.erase_insert_of_ne had, Finset.erase_insert_of_ne hbd,
          Finset.erase_insert_of_ne hcd, Finset.erase_singleton]; rfl
      rw [ea, eb, ec, ed, Finset.prod_insert hb_n, Finset.prod_pair hcd,
        Finset.prod_insert (by simp [hac, had]), Finset.prod_pair hcd,
        Finset.prod_insert (by simp [hab, had]), Finset.prod_pair hbd,
        Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]
      have hrew : ∀ x y z w : L, x / (x + y) * (x / (x + z) * (x / (x + w))) =
          x ^ 3 / ((x + y) * (x + z) * (x + w)) := fun x y z w => by
        rw [div_mul_div_comm, div_mul_div_comm]; ring
      rw [hrew, hrew, hrew, hrew]
      have h := lagrange_quad_sum a b c d hab hac had hbc hbd hcd
      linear_combination h
    rw [Finset.sum_congr rfl hquad, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
  rw [hT1, hT2, hT3]; push_cast; ring

private theorem coeff_comp_X_sq_add_X_add_C {L : Type*} [Field L] [CharP L 2]
    (P : L[X]) (g : L) :
    (P.comp ((Polynomial.X + Polynomial.C g) ^ 2)).coeff 0 = P.eval (g ^ 2) ∧
    (P.comp ((Polynomial.X + Polynomial.C g) ^ 2)).coeff 1 = 0 ∧
    (P.comp ((Polynomial.X + Polynomial.C g) ^ 2)).coeff 2 = P.derivative.eval (g ^ 2) ∧
    (P.comp ((Polynomial.X + Polynomial.C g) ^ 2)).coeff 3 = 0 := by
  have hsq : (Polynomial.X + Polynomial.C g : L[X]) ^ 2 = Polynomial.X ^ 2 + Polynomial.C (g ^ 2) := by
    rw [CharTwo.add_sq, map_pow]
  rw [hsq]
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.eval_add,
      Polynomial.derivative_add]
    exact ⟨by rw [hp.1, hq.1], by rw [hp.2.1, hq.2.1, add_zero],
      by rw [hp.2.2.1, hq.2.2.1], by rw [hp.2.2.2, hq.2.2.2, add_zero]⟩
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    simp only [Polynomial.coeff_C_mul]
    rw [add_pow]
    have hcoeff_k : ∀ k : ℕ, ((∑ m ∈ Finset.range (n + 1),
        (Polynomial.X ^ 2) ^ m * Polynomial.C (g ^ 2) ^ (n - m) * (n.choose m : L[X]))).coeff k =
        ∑ m ∈ Finset.range (n + 1),
          (if k = 2 * m then (g ^ 2) ^ (n - m) * (n.choose m : L) else 0) := fun k => by
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← pow_mul, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
        Polynomial.coeff_X_pow_mul']
      split_ifs with h1 h2 h2
      · rw [Polynomial.coeff_C, ite_eq_left (by omega)]
      · rw [Polynomial.coeff_C, ite_eq_right (by omega)]
      · omega
      · rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcoeff_k 0, Finset.sum_eq_single 0]
      · simp
      · intro m _ hm; rw [ite_eq_right (by omega)]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
    · rw [hcoeff_k 1, Finset.sum_eq_zero (fun m _ => ite_eq_right (by omega)), mul_zero]
    · rw [hcoeff_k 2]
      cases n with
      | zero => simp
      | succ n' =>
        rw [Finset.sum_eq_single 1]
        · simp [Nat.choose_one_right, mul_comm]
        · intro m _ hm; rw [ite_eq_right (by omega)]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [hcoeff_k 3, Finset.sum_eq_zero (fun m _ => ite_eq_right (by omega)), mul_zero]

private theorem coeff_prod_X_add_C_012 {L : Type*} [Field L] (s : Finset L) (a : L → L)
    (ha : ∀ h ∈ s, a h ≠ 0) :
    let P := ∏ h ∈ s, (Polynomial.X + Polynomial.C (a h))
    let P0 := ∏ h ∈ s, a h
    P.coeff 0 = P0 ∧
    P.coeff 1 = P0 * ∑ h ∈ s, (a h)⁻¹ ∧
    P.coeff 2 = P0 * ∑ q ∈ s.powersetCard 2, ∏ h ∈ q, (a h)⁻¹ := by
  induction s using Finset.induction_on with
  | empty =>
    have h2e : (∅ : Finset L).powersetCard 2 = ∅ := by simp
    simp [h2e, Polynomial.coeff_one]
  | insert x s hx ih =>
    have hx0 : a x ≠ 0 := ha x (Finset.mem_insert_self x s)
    have hsub := ih (fun h hh => ha h (Finset.mem_insert_of_mem hh))
    dsimp only at hsub ⊢
    set Ps := ∏ h ∈ s, (Polynomial.X + Polynomial.C (a h))
    set P0s := ∏ h ∈ s, a h
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hc0 : ((Polynomial.X + Polynomial.C (a x)) * Ps).coeff 0 = a x * Ps.coeff 0 := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, zero_add, Polynomial.coeff_C_mul]
    have hc1 : ((Polynomial.X + Polynomial.C (a x)) * Ps).coeff 1 = Ps.coeff 0 + a x * Ps.coeff 1 := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hc2 : ((Polynomial.X + Polynomial.C (a x)) * Ps).coeff 2 = Ps.coeff 1 + a x * Ps.coeff 2 := by
      rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    refine ⟨by rw [hc0, hsub.1], ?_, ?_⟩
    · rw [hc1, hsub.1, hsub.2.1, Finset.sum_insert hx]; field_simp [hx0]; ring
    · rw [hc2, hsub.2.1, hsub.2.2, Finset.powersetCard_succ_insert hx, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro p₁ hp₁ p₂ hp₂ heq
          have hx1 : x ∉ p₁ := fun h => hx ((Finset.mem_powersetCard.mp hp₁).1 h)
          have hx2 : x ∉ p₂ := fun h => hx ((Finset.mem_powersetCard.mp hp₂).1 h)
          rw [← Finset.erase_insert hx1, ← Finset.erase_insert hx2, heq])]
        rw [Finset.powersetCard_one, Finset.sum_map]
        have himg : (∑ y ∈ s, ∏ h ∈ insert x ({y} : Finset L), (a h)⁻¹) = (a x)⁻¹ * ∑ y ∈ s, (a y)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y hy => ?_)
          have hxy : x ∉ ({y} : Finset L) := Finset.notMem_singleton.mpr (fun h => hx (h ▸ hy))
          rw [Finset.prod_insert hxy, Finset.prod_singleton]
        change P0s * ∑ h ∈ s, (a h)⁻¹ + a x * (P0s * ∑ q ∈ s.powersetCard 2, ∏ h ∈ q, (a h)⁻¹) =
          a x * P0s * ((∑ q ∈ s.powersetCard 2, ∏ h ∈ q, (a h)⁻¹) +
            ∑ y ∈ s, ∏ h ∈ insert x ({y} : Finset L), (a h)⁻¹)
        rw [himg]; field_simp [hx0]; ring
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp2
        exact hx ((Finset.mem_powersetCard.mp hp1).1 (Finset.mem_insert_self x q))

/-- **Pure characteristic-2 Lagrange–Newton Residue Identity**:
If `F = F₀² + X F₁² = ∏_{g ∈ Γ} (X + g²)` in `L[X]` (`CharP L 2`), then
`∑_{g ∈ Γ} numPsiK F₀ F₁ (g²) / F₁(g²)⁴ = dalenZFinset Γ + cnConst |Γ|` identically in `L`. -/
theorem lagrange_newton_residue_identity {L : Type*} [Field L] [CharP L 2]
    (F₀ F₁ : L[X]) (Γ : Finset L)
    (hF : F₀ ^ 2 + Polynomial.X * F₁ ^ 2 = ∏ g ∈ Γ, (Polynomial.X + Polynomial.C (g ^ 2))) :
    (∑ g ∈ Γ, (numPsiK F₀ F₁).eval (g ^ 2) / (F₁.eval (g ^ 2)) ^ 4) =
      dalenZFinset Γ + ((Nat.choose Γ.card 2 + Nat.choose Γ.card 3 + Nat.choose Γ.card 4 : ℕ) : L) := by
  set H : L[X] := ∏ g ∈ Γ, (Polynomial.X + Polynomial.C g)
  have hH_sq : H ^ 2 = (F₀.comp (Polynomial.X ^ 2) + Polynomial.X * F₁.comp (Polynomial.X ^ 2)) ^ 2 := by
    have h1 : H ^ 2 = (∏ g ∈ Γ, (Polynomial.X + Polynomial.C (g ^ 2))).comp (Polynomial.X ^ 2) := by
      dsimp only [H]; rw [← Finset.prod_pow, Polynomial.prod_comp]
      exact Finset.prod_congr rfl (fun g _ => by simp [CharTwo.add_sq, map_pow])
    have h2 : (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).comp (Polynomial.X ^ 2) =
        (F₀.comp (Polynomial.X ^ 2) + Polynomial.X * F₁.comp (Polynomial.X ^ 2)) ^ 2 := by
      rw [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.mul_comp, Polynomial.X_comp,
        Polynomial.pow_comp, CharTwo.add_sq, mul_pow]
    rw [h1, ← hF, h2]
  have hH_eq : H = F₀.comp (Polynomial.X ^ 2) + Polynomial.X * F₁.comp (Polynomial.X ^ 2) := by
    have h0 : (H + (F₀.comp (Polynomial.X ^ 2) + Polynomial.X * F₁.comp (Polynomial.X ^ 2))) ^ 2 = 0 := by
      rw [CharTwo.add_sq, hH_sq, add_self_polyK]
    exact (add_eq_zero_iff_eq_polyK (K := L)).mp (sq_eq_zero_iff.mp h0)
  rw [← sum_elem_u3_ub_b2 Γ]
  refine Finset.sum_congr rfl (fun g hg => ?_)
  -- Expand H(X + g) both from F₀, F₁ and from the linear factorization
  have hcomp_eq : H.comp (Polynomial.X + Polynomial.C g) =
      F₀.comp ((Polynomial.X + Polynomial.C g) ^ 2) +
        (Polynomial.X + Polynomial.C g) * F₁.comp ((Polynomial.X + Polynomial.C g) ^ 2) := by
    conv_lhs => rw [hH_eq]
    rw [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.comp_assoc, Polynomial.comp_assoc,
      Polynomial.pow_comp, Polynomial.X_comp]
  have hcomp_fac : H.comp (Polynomial.X + Polynomial.C g) =
      Polynomial.X * ∏ h ∈ Γ.erase g, (Polynomial.X + Polynomial.C (g + h)) := by
    dsimp only [H]
    rw [← Finset.mul_prod_erase Γ _ hg, Polynomial.mul_comp, Polynomial.prod_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← map_add,
      add_self_K, map_zero, add_zero]
    congr 1
    exact Finset.prod_congr rfl (fun h _ => by
      rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← map_add])
  have hcF0 := coeff_comp_X_sq_add_X_add_C F₀ g
  have hcF1 := coeff_comp_X_sq_add_X_add_C F₁ g
  have hne : ∀ h ∈ Γ.erase g, g + h ≠ 0 := fun h hh h0 =>
    (Finset.mem_erase.mp hh).1 ((add_eq_zero_iff_eq_K (K := L)).mp h0).symm
  have hcP := coeff_prod_X_add_C_012 (Γ.erase g) (fun h => g + h) hne
  set P0 : L := ∏ h ∈ Γ.erase g, (g + h)
  have hP0_ne : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr hne
  have hget : ∀ k : ℕ, (H.comp (Polynomial.X + Polynomial.C g)).coeff (k + 1) =
      (∏ h ∈ Γ.erase g, (Polynomial.X + Polynomial.C (g + h))).coeff k := fun k => by
    rw [hcomp_fac, Polynomial.coeff_X_mul]
  have hF0_ev : F₀.eval (g ^ 2) = g * F₁.eval (g ^ 2) := by
    have h0 := congrArg (fun p : L[X] => p.coeff 0) (hcomp_fac.symm.trans hcomp_eq)
    simp only [Polynomial.coeff_X_mul_zero, Polynomial.coeff_add, add_mul, zero_add,
      Polynomial.coeff_C_mul, hcF0.1, hcF1.1] at h0
    exact (add_eq_zero_iff_eq_K (K := L)).mp h0.symm
  have hF1_ev : F₁.eval (g ^ 2) = P0 := by
    have h1 := hget 0
    rw [hcomp_eq, Polynomial.coeff_add, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, hcF0.2.1, hcF1.1, hcF1.2.1, mul_zero, add_zero, zero_add] at h1
    exact h1.trans hcP.1
  have hu_eq : g * (F₀.derivative.eval (g ^ 2) + g * F₁.derivative.eval (g ^ 2)) / F₁.eval (g ^ 2) =
      ∑ h ∈ Γ.erase g, g / (g + h) := by
    have h2 := hget 1
    rw [hcomp_eq, Polynomial.coeff_add, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, hcF0.2.2.1, hcF1.2.1, hcF1.2.2.1, zero_add] at h2
    rw [h2, hcP.2.1, hF1_ev]
    have hcancel : g * (P0 * ∑ h ∈ Γ.erase g, (g + h)⁻¹) / P0 = g * ∑ h ∈ Γ.erase g, (g + h)⁻¹ := by
      field_simp [hP0_ne]
    rw [hcancel, Finset.mul_sum]; exact Finset.sum_congr rfl (fun h _ => by rw [div_eq_mul_inv])
  have hb_eq : g ^ 2 * F₁.derivative.eval (g ^ 2) / F₁.eval (g ^ 2) =
      ∑ q ∈ (Γ.erase g).powersetCard 2, ∏ h ∈ q, g / (g + h) := by
    have h3 := hget 2
    rw [hcomp_eq, Polynomial.coeff_add, add_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, hcF0.2.2.2, hcF1.2.2.1, hcF1.2.2.2, mul_zero, add_zero, zero_add] at h3
    rw [h3, hcP.2.2, hF1_ev]
    have hcancel : g ^ 2 * (P0 * ∑ q ∈ (Γ.erase g).powersetCard 2, ∏ h ∈ q, (g + h)⁻¹) / P0 =
        g ^ 2 * ∑ q ∈ (Γ.erase g).powersetCard 2, ∏ h ∈ q, (g + h)⁻¹ := by
      field_simp [hP0_ne]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q hq => ?_)
    have hqc : q.card = 2 := (Finset.mem_powersetCard.mp hq).2
    rw [Finset.prod_div_distrib, Finset.prod_const, hqc, div_eq_mul_inv, Finset.prod_inv_distrib]
  -- Algebraic identity: numPsiK(g²) / F₁(g²)⁴ = u³ + u * b + b²
  dsimp only
  rw [← hu_eq, ← hb_eq]
  have hF1_ne : F₁.eval (g ^ 2) ≠ 0 := hF1_ev ▸ hP0_ne
  unfold numPsiK
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hF0_ev]
  have h2z : (2 : L) = 0 := two_eq_zero_K
  rw [div_eq_iff (pow_ne_zero 4 hF1_ne)]
  set f := F₁.eval (g ^ 2)
  set d0 := F₀.derivative.eval (g ^ 2)
  set d1 := F₁.derivative.eval (g ^ 2)
  have hrhs : ((g * (d0 + g * d1) / f) ^ 3 + g * (d0 + g * d1) / f * (g ^ 2 * d1 / f) +
      (g ^ 2 * d1 / f) ^ 2) * f ^ 4 =
      (g * (d0 + g * d1)) ^ 3 * f + g * (d0 + g * d1) * (g ^ 2 * d1) * f ^ 2 + (g ^ 2 * d1) ^ 2 * f ^ 2 := by
    field_simp [hF1_ne]
  rw [hrhs]
  linear_combination -(g ^ 4 * d1 ^ 2 * f ^ 2 + g ^ 4 * d0 ^ 2 * d1 * f + g ^ 5 * d0 * d1 ^ 2 * f) * h2z

/-! ## §3. Local `F₁²`-Residue = `phiDFK`, Plus Even/Odd Infinity-Place Invariance -/

omit [CharP K 2] in
private theorem numPsiK_scale (c : K) (F₀s M : K[X]) :
    numPsiK (Polynomial.C c * F₀s) (Polynomial.C c * M) = Polynomial.C (c ^ 4) * numPsiK F₀s M := by
  unfold numPsiK
  simp only [Polynomial.derivative_C_mul, map_pow]
  ring

omit [CharP K 2] in
private theorem resInfK_numPsiK_mul_W_sq {F₀s M W : K[X]} (hMm : M.Monic)
    (hW : M ^ 2 ∣ F₀s * W - 1) :
    resInfK (numPsiK F₀s M * W ^ 2) (M ^ 2) = phiDFK M F₀s W := by
  have h1 : resInfK (numPsiK F₀s M * W ^ 2) (M ^ 2) =
      resInfK (Polynomial.X * F₀s.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) *
        (F₀s * W) * W) (M ^ 2) +
      resInfK ((Polynomial.X ^ 2 * M.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) * W ^ 2 +
        Polynomial.X * M.derivative * F₀s.derivative * (F₀s * W) * W) * M) (M ^ 2) := by
    rw [← resInfK_add_left]; congr 1; unfold numPsiK; ring
  have h2 : resInfK ((Polynomial.X ^ 2 * M.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) * W ^ 2 +
      Polynomial.X * M.derivative * F₀s.derivative * (F₀s * W) * W) * M) (M ^ 2) =
      resInfK (Polynomial.X ^ 2 * M.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) * W ^ 2 +
      Polynomial.X * M.derivative * F₀s.derivative * (F₀s * W) * W) M := by
    rw [sq M]; exact resInfK_mul_right _ hMm.ne_zero hMm.ne_zero
  rw [h1, h2]; unfold phiDFK; dsimp only; refine congrArg₂ (· + ·) ?_ ?_
  · exact resInfK_eq_of_dvd_sub (by
      have heq : Polynomial.X * F₀s.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) * (F₀s * W) * W -
          Polynomial.X * F₀s.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) * W =
          Polynomial.X * F₀s.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) * W * (F₀s * W - 1) := by ring
      rw [heq]; exact dvd_mul_of_dvd_right hW _)
  · exact resInfK_eq_of_dvd_sub (by
      have hWM : M ∣ F₀s * W - 1 := dvd_trans (by rw [sq]; exact dvd_mul_right M M) hW
      have heq : (Polynomial.X ^ 2 * M.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) * W ^ 2 +
          Polynomial.X * M.derivative * F₀s.derivative * (F₀s * W) * W) -
          (Polynomial.X ^ 2 * M.derivative * (F₀s.derivative ^ 2 + Polynomial.X * M.derivative ^ 2) * W ^ 2 +
          Polynomial.X * M.derivative * F₀s.derivative * W) =
          Polynomial.X * M.derivative * F₀s.derivative * W * (F₀s * W - 1) := by ring
      rw [heq]; exact dvd_mul_of_dvd_right hWM _)

omit [CharP K 2] in
/-- The `F₁²`-part of `resInfK (numPsiK F₀ F₁) (F * F₁²)` equals `phiDFK M F₀s W`. -/
theorem resInfK_numPsiK_at_F1_eq_phiDFK {F₀ F₁ M W U V : K[X]} {c : K}
    (hc : c ≠ 0) (hMm : M.Monic) (hF1 : F₁ = Polynomial.C c * M)
    (hW : M ^ 2 ∣ (Polynomial.C c⁻¹ * F₀) * W - 1)
    (hbez : U * (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) + V * F₁ ^ 2 = 1) :
    resInfK (numPsiK F₀ F₁ * U) (F₁ ^ 2) = phiDFK M (Polynomial.C c⁻¹ * F₀) W := by
  generalize hF0s_def : Polynomial.C c⁻¹ * F₀ = F₀s at hW ⊢
  have hF0 : F₀ = Polynomial.C c * F₀s := by
    rw [← hF0s_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  clear hF0s_def
  have hF1sq_scale : F₁ ^ 2 = Polynomial.C (c ^ 2) * M ^ 2 := by rw [hF1, mul_pow, map_pow]
  have hF0sq : F₀ ^ 2 = Polynomial.C (c ^ 2) * F₀s ^ 2 := by rw [hF0, mul_pow, map_pow]
  have hU_congr : M ^ 2 ∣ Polynomial.C (c ^ 2) * U - W ^ 2 := by
    have h1 : M ^ 2 ∣ U * (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) - 1 := by
      refine ⟨-Polynomial.C (c ^ 2) * V, ?_⟩
      calc U * (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) - 1
          = U * (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) -
              (U * (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) + V * F₁ ^ 2) := by rw [hbez]
        _ = -V * F₁ ^ 2 := by ring
        _ = M ^ 2 * (-Polynomial.C (c ^ 2) * V) := by rw [hF1sq_scale]; ring
    have h2 : M ^ 2 ∣ U * F₀ ^ 2 - 1 := by
      have hsub : U * F₀ ^ 2 - 1 = (U * (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) - 1) -
          M ^ 2 * (Polynomial.X * Polynomial.C (c ^ 2) * U) := by rw [hF1sq_scale]; ring
      rw [hsub]; exact dvd_sub h1 (dvd_mul_right _ _)
    have h3 : M ^ 2 ∣ F₀s ^ 2 * W ^ 2 - 1 := by
      obtain ⟨k, hk⟩ := hW
      refine ⟨k * (F₀s * W + 1), ?_⟩
      calc F₀s ^ 2 * W ^ 2 - 1 = (F₀s * W - 1) * (F₀s * W + 1) := by ring
        _ = M ^ 2 * (k * (F₀s * W + 1)) := by rw [hk]; ring
    have h4 : M ^ 2 ∣ F₀s ^ 2 * (Polynomial.C (c ^ 2) * U - W ^ 2) := by
      have heq : F₀s ^ 2 * (Polynomial.C (c ^ 2) * U - W ^ 2) =
          (U * F₀ ^ 2 - 1) - (F₀s ^ 2 * W ^ 2 - 1) := by rw [hF0sq]; ring
      rw [heq]; exact dvd_sub h2 h3
    have hcop : IsCoprime (F₀s ^ 2) (M ^ 2) := by
      obtain ⟨k, hk⟩ := h3
      refine ⟨W ^ 2, -k, ?_⟩
      calc W ^ 2 * F₀s ^ 2 + -k * M ^ 2 = (F₀s ^ 2 * W ^ 2 - 1) - M ^ 2 * k + 1 := by ring
        _ = 1 := by rw [hk, sub_self, zero_add]
    exact hcop.symm.dvd_of_dvd_mul_left h4
  have hc4 : Polynomial.C (c ^ 4) = Polynomial.C (c ^ 2) * Polynomial.C (c ^ 2) := by
    rw [← map_mul]; congr 1; ring
  have hstep1 : resInfK (numPsiK F₀ F₁ * U) (F₁ ^ 2) =
      resInfK (numPsiK F₀s M * W ^ 2) (M ^ 2) := by
    rw [hF0, hF1, numPsiK_scale, ← hF1, hF1sq_scale, hc4,
      show Polynomial.C (c ^ 2) * Polynomial.C (c ^ 2) * numPsiK F₀s M * U =
        Polynomial.C (c ^ 2) * (numPsiK F₀s M * (Polynomial.C (c ^ 2) * U)) by ring,
      resInfK_scale (pow_ne_zero 2 hc)]
    exact resInfK_eq_of_dvd_sub (by rw [← mul_sub]; exact dvd_mul_of_dvd_right hU_congr _)
  rw [hstep1]
  exact resInfK_numPsiK_mul_W_sq hMm hW

/-- **Exact Odd-Degree Infinity Residue**: for monic `F₁` of degree `m ≥ 1` and `deg F₀ ≤ m`,
`resInfK (numPsiK F₀ F₁) ((F₀² + X F₁²) * F₁²) = (m : K)` (constant!). -/
theorem oddInfResK_eq {m : ℕ} (hm : 1 ≤ m) {F₀ F₁ : K[X]}
    (hF0 : F₀.natDegree ≤ m) (hF1m : F₁.Monic) (hF1d : F₁.natDegree = m) :
    resInfK (numPsiK F₀ F₁) ((F₀ ^ 2 + Polynomial.X * F₁ ^ 2) * F₁ ^ 2) = (m : K) := by
  set F := F₀ ^ 2 + Polynomial.X * F₁ ^ 2
  have h1m : (Polynomial.X * F₁ ^ 2).Monic := Polynomial.monic_X.mul (hF1m.pow 2)
  have h1d : (Polynomial.X * F₁ ^ 2).natDegree = 2 * m + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (hF1m.pow 2).ne_zero,
      Polynomial.natDegree_X, hF1m.natDegree_pow, hF1d]; ring
  have h0lt : (F₀ ^ 2).degree < (Polynomial.X * F₁ ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree h1m.ne_zero, h1d]
    by_cases h0 : F₀ = 0
    · rw [h0, zero_pow (by decide), Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0), Polynomial.natDegree_pow]
      have hnat : 2 * F₀.natDegree < 2 * m + 1 := by omega
      exact WithBot.coe_lt_coe.mpr hnat
  have hFm : F.Monic := h1m.add_of_right h0lt
  have hFd : F.natDegree = 2 * m + 1 := by
    rw [Polynomial.natDegree_add_eq_right_of_degree_lt h0lt, h1d]
  have hDm : (F * F₁ ^ 2).Monic := hFm.mul (hF1m.pow 2)
  have hDd : (F * F₁ ^ 2).natDegree = 4 * m + 1 := by
    rw [Polynomial.natDegree_mul hFm.ne_zero (hF1m.pow 2).ne_zero, hFd, hF1m.natDegree_pow, hF1d]; ring
  have hd0 : F₀.derivative.natDegree ≤ m - 1 := by
    by_cases h : F₀.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.derivative_C, Polynomial.natDegree_zero]; omega
    · exact le_trans (Polynomial.natDegree_derivative_le F₀) (by omega)
  have hd1 : F₁.derivative.natDegree ≤ m - 1 :=
    le_trans (Polynomial.natDegree_derivative_le F₁) (by omega)
  have hnum_lt : (numPsiK F₀ F₁).natDegree < (F * F₁ ^ 2).natDegree := by
    rw [hDd]; unfold numPsiK
    set d0 := F₀.derivative; set d1 := F₁.derivative
    have hS : (d0 ^ 2 + Polynomial.X * d1 ^ 2).natDegree ≤ 2 * m - 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_pow_le).trans (by omega)
      · exact Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_X]; exact (Nat.add_le_add_left Polynomial.natDegree_pow_le _).trans (by omega))
    have hG : (F₀ * d0 + Polynomial.X * F₁ * d1).natDegree ≤ 2 * m := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact Polynomial.natDegree_mul_le.trans (by omega)
      · exact Polynomial.natDegree_mul_le.trans (by
          have h1 : (Polynomial.X * F₁).natDegree ≤ m + 1 :=
            Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X, hF1d]; omega)
          omega)
    refine lt_of_le_of_lt ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega : 4 * m < 4 * m + 1)
    · exact Polynomial.natDegree_mul_le.trans (by
        have h1 : (Polynomial.X * (d0 ^ 2 + Polynomial.X * d1 ^ 2)).natDegree ≤ 2 * m :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
        omega)
    · have ha : (Polynomial.X * F₀ * d0 * F₁).natDegree ≤ 3 * m := by
        have h1 : (Polynomial.X * F₀).natDegree ≤ m + 1 := Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
        have h2 : (Polynomial.X * F₀ * d0).natDegree ≤ 2 * m := Polynomial.natDegree_mul_le.trans (by omega)
        exact Polynomial.natDegree_mul_le.trans (by omega)
      exact Polynomial.natDegree_mul_le.trans (by omega)
  rw [resInfK_of_monic _ hDm, Char2Chowla.Part11.resInf_eq_coeff (by omega),
    Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hDm hnum_lt, hDd, Nat.add_sub_cancel]
  -- Extract coefficient of X^{4m} in numPsiK F₀ F₁
  unfold numPsiK
  set d0 := F₀.derivative; set d1 := F₁.derivative
  set S := d0 ^ 2 + Polynomial.X * d1 ^ 2; set G := F₀ * d0 + Polynomial.X * F₁ * d1
  have h2lt : (Polynomial.X * F₀ * d0 * F₁ * d1).natDegree < 4 * m := by
    have h1 : (Polynomial.X * F₀).natDegree ≤ m + 1 := Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
    have h2 : (Polynomial.X * F₀ * d0).natDegree ≤ 2 * m := Polynomial.natDegree_mul_le.trans (by omega)
    have h3 : (Polynomial.X * F₀ * d0 * F₁).natDegree ≤ 3 * m := Polynomial.natDegree_mul_le.trans (by omega)
    have h4 : (Polynomial.X * F₀ * d0 * F₁ * d1).natDegree ≤ 3 * m + (m - 1) :=
      Polynomial.natDegree_mul_le.trans (by omega)
    omega
  rw [Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt h2lt, add_zero]
  have hSdeg : S.natDegree ≤ 2 * m - 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_pow_le.trans (by omega)) ?_)
    exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; exact (Nat.add_le_add_left Polynomial.natDegree_pow_le _).trans (by omega))
  have hGdeg : G.natDegree ≤ 2 * m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_mul_le.trans (by omega)) ?_)
    exact Polynomial.natDegree_mul_le.trans (by
      have := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := F₁); rw [Polynomial.natDegree_X, hF1d] at this; omega)
  have hXSm : (Polynomial.X * S).natDegree ≤ 2 * m :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
  have hmul := Char2Chowla.Part11.coeff_mul_of_le (Polynomial.X * S) G hXSm hGdeg
  rw [show 2 * m + 2 * m = 4 * m by ring] at hmul
  rw [hmul]
  have hd1_top : d1.coeff (m - 1) = (m : K) := by
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hm, ← hF1d, Polynomial.coeff_natDegree,
      hF1m.leadingCoeff, one_mul, hF1d]
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hm]
  have hXS_top : (Polynomial.X * S).coeff (2 * m) = (m : K) ^ 2 := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega, Polynomial.coeff_X_mul, Polynomial.coeff_add]
    have hd0_zero : (d0 ^ 2).coeff (2 * m - 1) = 0 := by
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_pow_le.trans_lt (by omega))
    rw [hd0_zero, zero_add, show 2 * m - 1 = (2 * (m - 1)) + 1 by omega, Polynomial.coeff_X_mul]
    rw [show 2 * (m - 1) = (m - 1) + (m - 1) by ring, sq,
      Char2Chowla.Part11.coeff_mul_of_le d1 d1 hd1 hd1, hd1_top, sq]
  have hG_top : G.coeff (2 * m) = (m : K) := by
    rw [Polynomial.coeff_add]
    have h0z : (F₀ * d0).coeff (2 * m) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Polynomial.natDegree_mul_le.trans_lt (by omega))
    rw [h0z, zero_add, show Polynomial.X * F₁ * d1 = Polynomial.X * (F₁ * d1) by ring,
      show 2 * m = (2 * m - 1) + 1 by omega, Polynomial.coeff_X_mul,
      show 2 * m - 1 = m + (m - 1) by omega,
      Char2Chowla.Part11.coeff_mul_of_le F₁ d1 (le_of_eq hF1d) hd1,
      ← hF1d, Polynomial.coeff_natDegree, hF1m.leadingCoeff, one_mul, hF1d, hd1_top]
  rw [hXS_top, hG_top]
  -- In char 2, (m : K)^3 = (m : K) since (m : K) ∈ {0, 1}
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hm0 : ((t + t : ℕ) : K) = 0 := by
      rw [Nat.cast_add, add_self_K]
    rw [hm0]; ring
  · have hm1 : ((2 * t + 1 : ℕ) : K) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : K) = 0 from by simpa using two_eq_zero_K (K := K),
        zero_mul, zero_add, Nat.cast_one]
    rw [hm1]; ring

/-- **Exact Even-Degree Sub-Box Infinity Residue Invariance** (5-line degree arithmetic, valid
for arbitrary nonzero leading coefficient of `F₁`!):
If `deg F₀ = m`, `deg F₁ = d < m`, `F₁ ≠ 0`, and `m + deg δ ≤ 2 * d` (i.e. `deg δ ≤ m - 2K`),
then `resInfK (numPsiK (F₀ + δ) F₁) (((F₀ + δ)² + X F₁²) * F₁²)` equals
`resInfK (numPsiK F₀ F₁) ((F₀² + X F₁²) * F₁²)`. -/
theorem evenInfResK_invariance {m d : ℕ} {F₀ δ F₁ : K[X]}
    (hF0m : F₀.Monic) (hF0d : F₀.natDegree = m)
    (hF10 : F₁ ≠ 0) (hF1d : F₁.natDegree = d) (hdm : d < m)
    (hδdeg : m + δ.natDegree ≤ 2 * d) :
    resInfK (numPsiK (F₀ + δ) F₁) (((F₀ + δ) ^ 2 + Polynomial.X * F₁ ^ 2) * F₁ ^ 2) =
      resInfK (numPsiK F₀ F₁) ((F₀ ^ 2 + Polynomial.X * F₁ ^ 2) * F₁ ^ 2) := by
  have hδlt : δ.natDegree < m := by omega
  have hF0δm : (F₀ + δ).Monic := hF0m.add_of_left (by
    rw [Polynomial.degree_eq_natDegree hF0m.ne_zero, hF0d]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hδlt))
  have hF0δd : (F₀ + δ).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hF0d]
  set F := F₀ ^ 2 + Polynomial.X * F₁ ^ 2
  set F' := (F₀ + δ) ^ 2 + Polynomial.X * F₁ ^ 2
  have hF'_eq : F' = F + δ ^ 2 := by dsimp only [F', F]; rw [CharTwo.add_sq]; ring
  have hFm : F.Monic := (hF0m.pow 2).add_of_left (by
    rw [Polynomial.degree_eq_natDegree (hF0m.pow 2).ne_zero, hF0m.natDegree_pow, hF0d]
    have hnat : (Polynomial.X * F₁ ^ 2).natDegree < 2 * m := by
      have h1 : (F₁ ^ 2).natDegree ≤ 2 * d := Polynomial.natDegree_pow_le.trans (by omega)
      exact Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X]; omega)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hnat))
  have hFd : F.natDegree = 2 * m := by
    have h1 : (F₁ ^ 2).natDegree ≤ 2 * d := Polynomial.natDegree_pow_le.trans (by omega)
    have hlt : (Polynomial.X * F₁ ^ 2).natDegree < (F₀ ^ 2).natDegree := by
      rw [hF0m.natDegree_pow, hF0d]
      exact Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X]; omega)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hF0m.natDegree_pow, hF0d]
  have hF'm : F'.Monic := (hF0δm.pow 2).add_of_left (by
    rw [Polynomial.degree_eq_natDegree (hF0δm.pow 2).ne_zero, hF0δm.natDegree_pow, hF0δd]
    have hnat : (Polynomial.X * F₁ ^ 2).natDegree < 2 * m := by
      have h1 : (F₁ ^ 2).natDegree ≤ 2 * d := Polynomial.natDegree_pow_le.trans (by omega)
      exact Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X]; omega)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hnat))
  have hF'd : F'.natDegree = 2 * m := by
    have h1 : (F₁ ^ 2).natDegree ≤ 2 * d := Polynomial.natDegree_pow_le.trans (by omega)
    have hlt : (Polynomial.X * F₁ ^ 2).natDegree < ((F₀ + δ) ^ 2).natDegree := by
      rw [hF0δm.natDegree_pow, hF0δd]
      exact Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X]; omega)
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hF0δm.natDegree_pow, hF0δd]
  -- Apply fraction additivity in char 2: resInfK N' D' + resInfK N D = resInfK (N' D + N D') (D' D)
  apply (add_eq_zero_iff_eq_K (K := K)).mp
  rw [resInfK_add_frac (mul_ne_zero hF'm.ne_zero (pow_ne_zero 2 hF10))
    (mul_ne_zero hFm.ne_zero (pow_ne_zero 2 hF10))]
  have hcancel : numPsiK (F₀ + δ) F₁ * (F * F₁ ^ 2) + numPsiK F₀ F₁ * (F' * F₁ ^ 2) =
      ((numPsiK (F₀ + δ) F₁ + numPsiK F₀ F₁) * F + numPsiK F₀ F₁ * δ ^ 2) * F₁ ^ 2 := by
    rw [hF'_eq]; ring
  rw [hcancel, show F' * F₁ ^ 2 * (F * F₁ ^ 2) = (F' * F * F₁ ^ 2) * F₁ ^ 2 by ring,
    resInfK_mul_right _ (mul_ne_zero (mul_ne_zero hF'm.ne_zero hFm.ne_zero) (pow_ne_zero 2 hF10))
      (pow_ne_zero 2 hF10)]
  apply resInfK_eq_zero_of_deg_le
  have hDdeg : (F' * F * F₁ ^ 2).natDegree = 4 * m + 2 * d := by
    rw [Polynomial.natDegree_mul (mul_ne_zero hF'm.ne_zero hFm.ne_zero) (pow_ne_zero 2 hF10),
      Polynomial.natDegree_mul hF'm.ne_zero hFm.ne_zero, hF'd, hFd, Polynomial.natDegree_pow, hF1d]; ring
  rw [hDdeg]
  -- Degree bounds on numPsiK F₀ F₁ and ΔnumPsiK = numPsiK (F₀ + δ) F₁ + numPsiK F₀ F₁
  set d0 := F₀.derivative; set dδ := δ.derivative; set d1 := F₁.derivative
  have hd0 : d0.natDegree ≤ m - 1 := le_trans (Polynomial.natDegree_derivative_le F₀) (by omega)
  have hd1 : d1.natDegree ≤ d - 1 := le_trans (Polynomial.natDegree_derivative_le F₁) (by omega)
  have hdδ : dδ.natDegree ≤ δ.natDegree - 1 := Polynomial.natDegree_derivative_le δ
  have hS0 : (d0 ^ 2 + Polynomial.X * d1 ^ 2).natDegree ≤ 2 * m - 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_pow_le.trans (by omega)) ?_)
    exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; exact (Nat.add_le_add_left Polynomial.natDegree_pow_le _).trans (by omega))
  have hG0 : (F₀ * d0 + Polynomial.X * F₁ * d1).natDegree ≤ 2 * m - 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_mul_le.trans (by omega)) ?_)
    exact Polynomial.natDegree_mul_le.trans (by
      have := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := F₁); rw [Polynomial.natDegree_X, hF1d] at this; omega)
  have hN0 : (numPsiK F₀ F₁).natDegree ≤ 4 * m - 2 := by
    change (Polynomial.X * (d0 ^ 2 + Polynomial.X * d1 ^ 2) * (F₀ * d0 + Polynomial.X * F₁ * d1) +
        Polynomial.X * F₀ * d0 * F₁ * d1).natDegree ≤ 4 * m - 2
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by
        have := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := d0 ^ 2 + Polynomial.X * d1 ^ 2)
        rw [Polynomial.natDegree_X] at this; omega)
    · have h1 : (Polynomial.X * F₀ * d0).natDegree ≤ 2 * m := by
        have a := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := F₀); rw [Polynomial.natDegree_X, hF0d] at a
        exact Polynomial.natDegree_mul_le.trans (by omega)
      have h2 : (Polynomial.X * F₀ * d0 * F₁).natDegree ≤ 2 * m + d := Polynomial.natDegree_mul_le.trans (by omega)
      exact Polynomial.natDegree_mul_le.trans (by omega)
  have hΔN : (numPsiK (F₀ + δ) F₁ + numPsiK F₀ F₁).natDegree ≤ 2 * m + 2 * d - 2 := by
    set S0 := d0 ^ 2 + Polynomial.X * d1 ^ 2
    set G0 := F₀ * d0 + Polynomial.X * F₁ * d1
    set ΔG := F₀ * dδ + δ * d0 + δ * dδ
    have hΔeq : numPsiK (F₀ + δ) F₁ + numPsiK F₀ F₁ =
        Polynomial.X * S0 * ΔG + Polynomial.X * dδ ^ 2 * (G0 + ΔG) +
        Polynomial.X * ΔG * F₁ * d1 := by
      unfold numPsiK; dsimp only [S0, G0, ΔG, d0, dδ, d1]
      rw [Polynomial.derivative_add, CharTwo.add_sq]
      have h2p : (2 : K[X]) = 0 := two_eq_zero_polyK
      linear_combination (Polynomial.X * (F₀.derivative ^ 2 + Polynomial.X * F₁.derivative ^ 2) *
        (F₀ * F₀.derivative + Polynomial.X * F₁ * F₁.derivative) +
        Polynomial.X * F₀ * F₀.derivative * F₁ * F₁.derivative) * h2p
    rw [hΔeq]
    have hΔGd : ΔG.natDegree ≤ m + δ.natDegree - 1 := by
      dsimp only [ΔG]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · by_cases hδ0 : δ.natDegree = 0
        · have hdz : dδ = 0 := by dsimp only [dδ]; rw [Polynomial.eq_C_of_natDegree_eq_zero hδ0, Polynomial.derivative_C]
          rw [hdz, mul_zero, Polynomial.natDegree_zero]; omega
        · exact Polynomial.natDegree_mul_le.trans (by omega)
      · exact Polynomial.natDegree_mul_le.trans (by omega)
      · by_cases hδ0 : δ.natDegree = 0
        · have hdz : dδ = 0 := by dsimp only [dδ]; rw [Polynomial.eq_C_of_natDegree_eq_zero hδ0, Polynomial.derivative_C]
          rw [hdz, mul_zero, Polynomial.natDegree_zero]; omega
        · exact Polynomial.natDegree_mul_le.trans (by omega)
    have hT1 : (Polynomial.X * S0 * ΔG).natDegree ≤ 2 * m + 2 * d - 2 := by
      have ha : (Polynomial.X * S0).natDegree ≤ 2 * m - 1 := Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    have hT2 : (Polynomial.X * dδ ^ 2 * (G0 + ΔG)).natDegree ≤ 2 * m + 2 * d - 2 := by
      by_cases hδ0 : δ.natDegree = 0
      · have hdz : dδ = 0 := by dsimp only [dδ]; rw [Polynomial.eq_C_of_natDegree_eq_zero hδ0, Polynomial.derivative_C]
        rw [hdz, zero_pow (by decide), mul_zero, zero_mul, Polynomial.natDegree_zero]; omega
      · have ha : (Polynomial.X * dδ ^ 2).natDegree ≤ 2 * δ.natDegree - 1 :=
          Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; exact (Nat.add_le_add_left Polynomial.natDegree_pow_le _).trans (by omega))
        have hb : (G0 + ΔG).natDegree ≤ 2 * m - 1 := (Polynomial.natDegree_add_le _ _).trans (max_le hG0 (by omega))
        exact Polynomial.natDegree_mul_le.trans (by omega)
    have hT3 : (Polynomial.X * ΔG * F₁ * d1).natDegree ≤ 2 * m + 2 * d - 2 := by
      have ha : (Polynomial.X * ΔG).natDegree ≤ m + δ.natDegree := Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
      have hb : (Polynomial.X * ΔG * F₁).natDegree ≤ m + δ.natDegree + d := Polynomial.natDegree_mul_le.trans (by omega)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hT1 hT2)) hT3)
  have hfinal : ((numPsiK (F₀ + δ) F₁ + numPsiK F₀ F₁) * F + numPsiK F₀ F₁ * δ ^ 2).natDegree ≤
      4 * m + 2 * d - 2 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_mul_le.trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (by
        have := Polynomial.natDegree_pow_le (p := δ) (n := 2); omega)
  omega

end LagrangeNewton

end Char2Chowla.Part27a2A
