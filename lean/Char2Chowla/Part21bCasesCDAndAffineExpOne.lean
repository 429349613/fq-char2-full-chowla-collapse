/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part20bCaseBAndAllDegExpOne
import Char2Chowla.Part21a3RestrictedEvenL1
import Char2Chowla.Part21a4RestrictedOddL1

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 21b: Cases C & D (`h = X h₁²`), Affine Translates (`T ↦ T + c`), and Unified Theorem 1.1 (Exponent `1`)

This module completes the unconditional **exponent `1` (`O_h(n⁻¹)`, NO `ε`)** Lean 4.36 formalization
of binary Chowla correlations over `(ZMod 2)[X]` across **all four Cases A–D and all affine translates**
for **all positive degrees `n ≥ 1`**:

1. **General-shift correlation & `X`-multiplication Möbius identities**:
   `fullSpaceCorrShift`, `fullSpaceCorr_eq_fullSpaceCorrShift`, `muZMod2_X_mul`, `muZMod2_X_mul_prod`,
   and the Sub-branch 2a indicator redundancy lemma `muZMod2_X_mul_prod_of_X_dvd_G0`.
2. **Case C (`n = 2m + 1`, `h = X h₁²`)**: Branch 1 (`X ∤ F₀`, reduced to `S_{even, 0}` at `m + 1`),
   Sub-branch 2a (`X ∣ G₀`, reduced to `caseA_even_fibre_l1_expOne_all_pos`), and Sub-branch 2b
   (`X ∤ G₀`, reduced to `corollary_restricted_even_l1_expOne`), yielding `theorem_C_full_space_odd_X_sq_expOne`.
3. **Case D (`n = 2m`, `h = X h₁²`)**: Branch 1 (`X ∤ F₀`, reduced to `S_{odd, 0}` at `m`),
   Sub-branch 2a (`X ∣ G₀`, reduced to `caseB_odd_fibre_l1_expOne_all_pos` at `m - 1`), and Sub-branch 2b
   (`X ∤ G₀`, reduced to `corollary_restricted_odd_l1_expOne` at `m - 1`), yielding
   `theorem_D_full_space_even_X_sq_expOne` and `theorem_CD_all_degree_X_sq_expOne_all_pos`.
4. **Affine translates `T ↦ T + c` (`c : ZMod 2`) & Unified Theorem 1.1**:
   `affineTranslate`, `muZMod2_affineTranslate`, `fullSpaceCorrShift_affineTranslate`,
   `theorem_affine_X_sq_expOne_all_pos`, `theorem_full_binary_chowla_casesAD_expOne_all_pos`,
   `theorem_full_binary_chowla_paper_form_expOne_all_pos`, and `theorem_all_deg_le_one_shifts_expOne_all_pos`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part21b

open Polynomial Finset
open scoped Classical

/-! ## §1. General-Shift Correlation, `X`-Multiplication Möbius Identities, & `X`-Divisibility Bijections -/

section GeneralShiftAndMoebius

/-- Normalized two-point full-space correlation for an arbitrary shift `h : (ZMod 2)[X]`. -/
noncomputable def fullSpaceCorrShift (n : ℕ) (h : (ZMod 2)[X]) : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ F : Char2Chowla.Part16.MonicDeg n,
      ((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + h) : ℤ) : ℝ)

/-- Equivalence with `Part16.fullSpaceCorr` for square shifts `h = h₀²`. -/
theorem fullSpaceCorr_eq_fullSpaceCorrShift (n : ℕ) (h₀ : (ZMod 2)[X]) :
    Char2Chowla.Part16.fullSpaceCorr n h₀ = fullSpaceCorrShift n (h₀ ^ 2) := rfl

/-- Trivial bound `|fullSpaceCorrShift n h| ≤ 1`. -/
theorem abs_fullSpaceCorrShift_le_one (n : ℕ) (h : (ZMod 2)[X]) :
    |fullSpaceCorrShift n h| ≤ 1 := by
  unfold fullSpaceCorrShift
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)]
  have hsum : |∑ F : Char2Chowla.Part16.MonicDeg n,
      ((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + h) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ n := by
    calc _ ≤ ∑ F : Char2Chowla.Part16.MonicDeg n,
            |((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + h) : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _F : Char2Chowla.Part16.MonicDeg n, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun F _ => ?_)
          rw [← Int.cast_abs, abs_mul]
          have h1 : |Char2Chowla.Part5.muZMod2 F.1| * |Char2Chowla.Part5.muZMod2 (F.1 + h)| ≤ 1 :=
            (mul_le_mul (Char2Chowla.Part17a.abs_muZMod2_le_one _)
              (Char2Chowla.Part17a.abs_muZMod2_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
          exact_mod_cast h1
      _ = (2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]; simp
  calc (1 / (2 : ℝ) ^ n) * _ ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

/-- `X ∣ F ↔ F.coeff 0 = 0` in `(ZMod 2)[X]`. -/
theorem X_dvd_iff_coeff_zero (F : (ZMod 2)[X]) : Polynomial.X ∣ F ↔ F.coeff 0 = 0 :=
  Polynomial.X_dvd_iff

/-- Exact `X`-multiplication rule for `muZMod2`: `μ(X G) = 0` if `X ∣ G` and `-μ(G)` if `X ∤ G`. -/
theorem muZMod2_X_mul (G : (ZMod 2)[X]) :
    Char2Chowla.Part5.muZMod2 (Polynomial.X * G) =
      if Polynomial.X ∣ G then 0 else -Char2Chowla.Part5.muZMod2 G := by
  by_cases hX : Polynomial.X ∣ G
  · rw [ite_eq_left hX]
    refine Char2Chowla.Part5.mu_of_not_squarefree _ (fun hsq => ?_)
    obtain ⟨Q, rfl⟩ := hX
    exact Polynomial.irreducible_X.not_isUnit (hsq Polynomial.X ⟨Q, by ring⟩)
  · rw [ite_eq_right hX]
    have hcop : IsRelPrime Polynomial.X G :=
      (Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hX).isRelPrime
    rw [Char2Chowla.Part5.mu_mul_coprime Polynomial.X G hcop,
      Char2Chowla.Part5.mu_irreducible Polynomial.X Polynomial.irreducible_X]
    ring

/-- Product `X`-multiplication rule: `μ(X A) μ(X B) = 1[X ∤ A ∧ X ∤ B] · μ(A) μ(B)`. -/
theorem muZMod2_X_mul_prod (A B : (ZMod 2)[X]) :
    Char2Chowla.Part5.muZMod2 (Polynomial.X * A) * Char2Chowla.Part5.muZMod2 (Polynomial.X * B) =
      if (¬ (Polynomial.X ∣ A) ∧ ¬ (Polynomial.X ∣ B)) then
        Char2Chowla.Part5.muZMod2 A * Char2Chowla.Part5.muZMod2 B
      else 0 := by
  rw [muZMod2_X_mul A, muZMod2_X_mul B]
  by_cases hA : Polynomial.X ∣ A <;> by_cases hB : Polynomial.X ∣ B <;> simp [hA, hB]

private lemma coeff_zero_frob_sq (A B : (ZMod 2)[X]) :
    (A ^ 2 + Polynomial.X * B ^ 2).coeff 0 = A.coeff 0 := by
  rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero, sq, Polynomial.mul_coeff_zero,
    ← sq, Char2Chowla.Part5.zmod2_sq]

/-- **Sub-branch 2a indicator redundancy**: when `X ∣ G₀`, `μ(X F*) μ(X (F* + h₁²)) = μ(F*) μ(F* + h₁²)`
for `F* = F₁² + X G₀²`. -/
theorem muZMod2_X_mul_prod_of_X_dvd_G0 (F₁ G₀ h₁ : (ZMod 2)[X]) (hG₀ : Polynomial.X ∣ G₀) :
    let Fstar := F₁ ^ 2 + Polynomial.X * G₀ ^ 2
    Char2Chowla.Part5.muZMod2 (Polynomial.X * Fstar) *
        Char2Chowla.Part5.muZMod2 (Polynomial.X * (Fstar + h₁ ^ 2)) =
      Char2Chowla.Part5.muZMod2 Fstar * Char2Chowla.Part5.muZMod2 (Fstar + h₁ ^ 2) := by
  intro Fstar
  rw [muZMod2_X_mul_prod]
  obtain ⟨K, rfl⟩ := hG₀
  split_ifs with hcond
  · rfl
  · symm
    by_cases hA : Polynomial.X ∣ Fstar
    · have hF1_0 : Polynomial.X ∣ F₁ := by
        rw [X_dvd_iff_coeff_zero] at hA ⊢
        rwa [coeff_zero_frob_sq] at hA
      obtain ⟨Q, rfl⟩ := hF1_0
      have hnsq : ¬ Squarefree Fstar := fun hsq =>
        Polynomial.irreducible_X.not_isUnit (hsq Polynomial.X ⟨Q ^ 2 + Polynomial.X * K ^ 2, by dsimp only [Fstar]; ring⟩)
      rw [Char2Chowla.Part5.mu_of_not_squarefree Fstar hnsq, zero_mul]
    · have hB : Polynomial.X ∣ Fstar + h₁ ^ 2 := by tauto
      have hF1h_0 : Polynomial.X ∣ F₁ + h₁ := by
        rw [X_dvd_iff_coeff_zero] at hB ⊢
        have hc : (Fstar + h₁ ^ 2).coeff 0 = F₁.coeff 0 + h₁.coeff 0 := by
          dsimp only [Fstar]
          rw [Polynomial.coeff_add, coeff_zero_frob_sq, sq, Polynomial.mul_coeff_zero,
            ← sq, Char2Chowla.Part5.zmod2_sq]
        rw [Polynomial.coeff_add, ← hc, hB]
      obtain ⟨Q, hQ⟩ := hF1h_0
      have hsq_eq : F₁ ^ 2 + h₁ ^ 2 = Polynomial.X ^ 2 * Q ^ 2 := by
        rw [← CharTwo.add_sq F₁ h₁, hQ, mul_pow]
      have hnsq : ¬ Squarefree (Fstar + h₁ ^ 2) := fun hsq =>
        Polynomial.irreducible_X.not_isUnit (hsq Polynomial.X ⟨Q ^ 2 + Polynomial.X * K ^ 2, by
          calc Fstar + h₁ ^ 2 = (F₁ ^ 2 + h₁ ^ 2) + Polynomial.X * (Polynomial.X * K) ^ 2 := by
                dsimp only [Fstar]; ring
            _ = Polynomial.X ^ 2 * Q ^ 2 + Polynomial.X * (Polynomial.X * K) ^ 2 := by rw [hsq_eq]
            _ = Polynomial.X * Polynomial.X * (Q ^ 2 + Polynomial.X * K ^ 2) := by ring⟩)
      rw [Char2Chowla.Part5.mu_of_not_squarefree (Fstar + h₁ ^ 2) hnsq, mul_zero]

/-- Multiplication by `X` gives a bijection `MonicDeg m ≃ {F ∈ MonicDeg (m + 1) // F(0) = 0}`. -/
noncomputable def monicDegMulXEquiv (m : ℕ) :
    Char2Chowla.Part16.MonicDeg m ≃ {F : Char2Chowla.Part16.MonicDeg (m + 1) // F.1.coeff 0 = 0} where
  toFun G := ⟨⟨Polynomial.X * G.1, Polynomial.monic_X.mul G.2.1, by
    rw [Polynomial.Monic.natDegree_mul Polynomial.monic_X G.2.1, Polynomial.natDegree_X, G.2.2]; omega⟩,
    by simp⟩
  invFun F := ⟨Polynomial.divX F.1.1, by
    have hXF : Polynomial.X * Polynomial.divX F.1.1 = F.1.1 := by
      ext j; cases j with
      | zero => simp [F.2]
      | succ k => simp [Polynomial.coeff_divX]
    have hdiv_ne : Polynomial.divX F.1.1 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hXF; exact F.1.2.1.ne_zero hXF.symm
    have hdeg : (Polynomial.divX F.1.1).natDegree = m := by
      have h1 := congrArg Polynomial.natDegree hXF
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hdiv_ne, Polynomial.natDegree_X, F.1.2.2] at h1
      omega
    exact ⟨Char2Chowla.Part17a.monic_of_ne_zero hdiv_ne, hdeg⟩⟩
  left_inv G := by
    apply Subtype.ext; ext j; simp [Polynomial.coeff_divX]
  right_inv F := by
    apply Subtype.ext; apply Subtype.ext; ext j
    cases j with
    | zero => simp [F.2]
    | succ k => simp [Polynomial.coeff_divX]

end GeneralShiftAndMoebius

/-! ## §2. Case C (`n = 2m + 1`, `h = X h₁²`) Decomposition & Exponent-`1` Theorem -/

section CaseC

/-- **Case C exact decomposition**: for `n = 2m + 1`, the integer full-space correlation sum
for `h = X h₁²` splits into Branch 1 (`evenResFibreSum 0 (m + 1) (X * h₁)`), Sub-branch 2a
(`fibreSum m h₁`), and Sub-branch 2b (at most one `evenResFibreSum 1 m h₁` class). -/
theorem caseC_integer_decomposition (m : ℕ) (h₁ : (ZMod 2)[X]) :
    (∑ F : Char2Chowla.Part16.MonicDeg (2 * m + 1),
      Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + Polynomial.X * h₁ ^ 2)) =
    (∑ F₁s ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter
        (fun F₁s => ¬ (Polynomial.X ∣ F₁s.1)),
      Char2Chowla.Part21a1.evenResFibreSum 0 (m + 1) (Polynomial.X * h₁) F₁s.1) +
    (∑ G₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun G₀ => Polynomial.X ∣ G₀.1),
      Char2Chowla.Part19b1.fibreSum m h₁ G₀.1) +
    (if h₁.coeff 0 = 0 then
      ∑ G₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun G₀ => ¬ (Polynomial.X ∣ G₀.1)),
        Char2Chowla.Part21a1.evenResFibreSum 1 m h₁ G₀.1
     else 0) := by
  have hreidx : (∑ F : Char2Chowla.Part16.MonicDeg (2 * m + 1),
      Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + Polynomial.X * h₁ ^ 2)) =
      ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1), ∑ F₁ : Char2Chowla.Part16.MonicDeg m,
        Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2) := by
    have hprod := (Fintype.sum_prod_type (fun p : Polynomial.degreeLT (ZMod 2) (m + 1) × Char2Chowla.Part16.MonicDeg m =>
      Char2Chowla.Part5.muZMod2 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) *
        Char2Chowla.Part5.muZMod2 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + Polynomial.X * h₁ ^ 2))).symm
    rw [hprod]
    refine Fintype.sum_equiv (Char2Chowla.Part20a1.oddFrobSplitEquiv m) _ _ (fun F => ?_)
    have hsplit : (Char2Chowla.Part20a1.oddFrobSplitEquiv m F).1.1 ^ 2 +
        Polynomial.X * (Char2Chowla.Part20a1.oddFrobSplitEquiv m F).2.1 ^ 2 = F.1 :=
      (Char2Chowla.Part5.frobenius_split_exists F.1).symm
    rw [hsplit]
  rw [hreidx, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))) (fun F₀ => ¬ (Polynomial.X ∣ F₀.1))]
  have hBranch1 : (∑ F₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter
        (fun F₀ => ¬ (Polynomial.X ∣ F₀.1)),
      ∑ F₁ : Char2Chowla.Part16.MonicDeg m,
        Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2)) =
      ∑ F₁s ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter
        (fun F₁s => ¬ (Polynomial.X ∣ F₁s.1)),
        Char2Chowla.Part21a1.evenResFibreSum 0 (m + 1) (Polynomial.X * h₁) F₁s.1 := by
    refine Finset.sum_congr rfl (fun F₀ hF₀ => ?_)
    have hXnotF₀ : ¬ (Polynomial.X ∣ F₀.1) := (Finset.mem_filter.mp hF₀).2
    rw [Char2Chowla.Part21a1.evenResFibreSum_eq_subtype]
    refine Fintype.sum_equiv (monicDegMulXEquiv m) _ _ (fun F₁ => ?_)
    have h1 : ¬ (Polynomial.X ∣ F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) := by
      rw [X_dvd_iff_coeff_zero, coeff_zero_frob_sq]; rwa [← X_dvd_iff_coeff_zero]
    have h2 : ¬ (Polynomial.X ∣ F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2) := by
      rw [X_dvd_iff_coeff_zero, Polynomial.coeff_add, coeff_zero_frob_sq, Polynomial.coeff_X_mul_zero, add_zero]
      rwa [← X_dvd_iff_coeff_zero]
    have hmu := muZMod2_X_mul_prod (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)
      (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2)
    rw [ite_eq_left ⟨h1, h2⟩] at hmu; rw [← hmu]
    have he1 : Polynomial.X * (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) =
        (Polynomial.X * F₁.1) ^ 2 + Polynomial.X * F₀.1 ^ 2 := by ring
    have he2 : Polynomial.X * (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2) =
        (Polynomial.X * F₁.1) ^ 2 + Polynomial.X * F₀.1 ^ 2 + (Polynomial.X * h₁) ^ 2 := by ring
    rw [he1, he2]; rfl
  have hBranch2 : (∑ F₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter
        (fun F₀ => ¬ ¬ (Polynomial.X ∣ F₀.1)),
      ∑ F₁ : Char2Chowla.Part16.MonicDeg m,
        Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2)) =
      (∑ G₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun G₀ => Polynomial.X ∣ G₀.1),
        Char2Chowla.Part19b1.fibreSum m h₁ G₀.1) +
      (if h₁.coeff 0 = 0 then
        ∑ G₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun G₀ => ¬ (Polynomial.X ∣ G₀.1)),
          Char2Chowla.Part21a1.evenResFibreSum 1 m h₁ G₀.1
       else 0) := by
    have hflt : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter (fun F₀ => ¬ ¬ (Polynomial.X ∣ F₀.1)) =
        (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter (fun F₀ => F₀.1.coeff 0 = 0) := by
      ext F₀; simp [X_dvd_iff_coeff_zero]
    rw [hflt, Finset.sum_subtype (p := fun F₀ : Polynomial.degreeLT (ZMod 2) (m + 1) => F₀.1.coeff 0 = 0)
      _ (fun _ => by simp) _]
    have hreG : (∑ F₀ : {u : Polynomial.degreeLT (ZMod 2) (m + 1) // u.1.coeff 0 = 0},
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m,
          Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
            Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2)) =
        ∑ G₀ : Polynomial.degreeLT (ZMod 2) m, ∑ F₁ : Char2Chowla.Part16.MonicDeg m,
          Char2Chowla.Part5.muZMod2 (Polynomial.X * (F₁.1 ^ 2 + Polynomial.X * G₀.1 ^ 2)) *
            Char2Chowla.Part5.muZMod2 (Polynomial.X * (F₁.1 ^ 2 + Polynomial.X * G₀.1 ^ 2 + h₁ ^ 2)) := by
      refine Fintype.sum_equiv (Char2Chowla.Part21a1.degreeLTCoeff0Equiv 0 (by omega : 1 ≤ m + 1)) _ _ (fun F₀ => ?_)
      have hXF₀ : F₀.1.1 = Polynomial.X * (Char2Chowla.Part21a1.degreeLTCoeff0Equiv 0 (by omega) F₀).1 := by
        ext j; cases j with
        | zero => simp [F₀.2]
        | succ k => simp [Char2Chowla.Part21a1.degreeLTCoeff0Equiv, Polynomial.coeff_divX]
      refine Finset.sum_congr rfl (fun F₁ _ => ?_)
      rw [hXF₀]
      congr 1 <;> apply congrArg Char2Chowla.Part5.muZMod2 <;> ring
    rw [hreG, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m))
      (fun G₀ => Polynomial.X ∣ G₀.1)]
    congr 1
    · refine Finset.sum_congr rfl (fun G₀ hG₀ => ?_)
      unfold Char2Chowla.Part19b1.fibreSum
      exact Finset.sum_congr rfl (fun F₁ _ => muZMod2_X_mul_prod_of_X_dvd_G0 F₁.1 G₀.1 h₁ (Finset.mem_filter.mp hG₀).2)
    · by_cases hh1 : h₁.coeff 0 = 0
      · rw [ite_eq_left hh1]
        refine Finset.sum_congr rfl (fun G₀ _ => ?_)
        unfold Char2Chowla.Part21a1.evenResFibreSum
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun F₁ _ => ?_)
        rw [muZMod2_X_mul_prod]
        have hcond : (¬ (Polynomial.X ∣ F₁.1 ^ 2 + Polynomial.X * G₀.1 ^ 2) ∧
            ¬ (Polynomial.X ∣ F₁.1 ^ 2 + Polynomial.X * G₀.1 ^ 2 + h₁ ^ 2)) ↔ F₁.1.coeff 0 = 1 := by
          rw [X_dvd_iff_coeff_zero, X_dvd_iff_coeff_zero, coeff_zero_frob_sq, Polynomial.coeff_add,
            coeff_zero_frob_sq, sq, Polynomial.mul_coeff_zero, ← sq, Char2Chowla.Part5.zmod2_sq, hh1, add_zero,
            and_self]
          exact Char2Chowla.Part21a1.zmod2_ne_zero_iff_eq_one (F₁.1.coeff 0)
        simp [hcond]
      · rw [ite_eq_right hh1]
        refine Finset.sum_eq_zero (fun G₀ _ => Finset.sum_eq_zero (fun F₁ _ => ?_))
        rw [muZMod2_X_mul_prod, ite_eq_right]
        intro ⟨h1, h2⟩
        rw [X_dvd_iff_coeff_zero, coeff_zero_frob_sq] at h1
        rw [X_dvd_iff_coeff_zero, Polynomial.coeff_add, coeff_zero_frob_sq, sq, Polynomial.mul_coeff_zero,
          ← sq, Char2Chowla.Part5.zmod2_sq] at h2
        have hc1 : F₁.1.coeff 0 = 1 := (Char2Chowla.Part21a1.zmod2_ne_zero_iff_eq_one _).mp h1
        have hh1' : h₁.coeff 0 = 1 := (Char2Chowla.Part21a1.zmod2_ne_zero_iff_eq_one _).mp hh1
        rw [hc1, hh1'] at h2; exact h2 (by decide)
  rw [hBranch1, hBranch2, add_assoc]

/-- **Theorem C (Case C, odd degree `n = 2m + 1`, `h = X h₁²`, exponent `1`, all `m ≥ 1`, NO `ε`)**:
For every nonzero `h₁ ∈ (ZMod 2)[X]`, there exists `C > 0` such that for all `m ≥ 1`,
`|fullSpaceCorrShift (2 * m + 1) (X * h₁ ^ 2)| ≤ C / (2 * m + 1)`. -/
theorem theorem_C_full_space_odd_X_sq_expOne (h₁ : (ZMod 2)[X]) (hh₁ : h₁ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |fullSpaceCorrShift (2 * m + 1) (Polynomial.X * h₁ ^ 2)| ≤ C / ((2 * m + 1 : ℕ) : ℝ) := by
  have hXh₁ : Polynomial.X * h₁ ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hh₁
  obtain ⟨C1, hC1, hB1⟩ := Char2Chowla.Part21a3.corollary_restricted_even_l1_expOne 0 (Polynomial.X * h₁) hXh₁
  obtain ⟨C2a, hC2a, hB2a⟩ := Char2Chowla.Part21a3.caseA_even_fibre_l1_expOne_all_pos h₁ hh₁
  obtain ⟨C2b, hC2b, hB2b⟩ := Char2Chowla.Part21a3.corollary_restricted_even_l1_expOne 1 h₁ hh₁
  refine ⟨3 * (C1 + C2a + C2b), by positivity, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
  have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
  set S1 : ℤ := ∑ F₁s ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter
      (fun F₁s => ¬ (Polynomial.X ∣ F₁s.1)),
    Char2Chowla.Part21a1.evenResFibreSum 0 (m + 1) (Polynomial.X * h₁) F₁s.1
  set S2a : ℤ := ∑ G₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun G₀ => Polynomial.X ∣ G₀.1),
    Char2Chowla.Part19b1.fibreSum m h₁ G₀.1
  set S2b : ℤ := if h₁.coeff 0 = 0 then
    ∑ G₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun G₀ => ¬ (Polynomial.X ∣ G₀.1)),
      Char2Chowla.Part21a1.evenResFibreSum 1 m h₁ G₀.1 else 0
  have hcast_eq : (∑ F : Char2Chowla.Part16.MonicDeg (2 * m + 1),
      ((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + Polynomial.X * h₁ ^ 2) : ℤ) : ℝ)) =
      (S1 : ℝ) + (S2a : ℝ) + (S2b : ℝ) := by
    rw [← Int.cast_sum, caseC_integer_decomposition m h₁, Int.cast_add, Int.cast_add]
  unfold fullSpaceCorrShift
  rw [hcast_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m + 1))]
  have hsplit : |(S1 : ℝ) + (S2a : ℝ) + (S2b : ℝ)| ≤ |(S1 : ℝ)| + |(S2a : ℝ)| + |(S2b : ℝ)| := by
    linarith [abs_add_le (S1 : ℝ) (S2a : ℝ), abs_add_le ((S1 : ℝ) + (S2a : ℝ)) (S2b : ℝ)]
  have hT1 : (1 / (2 : ℝ) ^ (2 * m + 1)) * |(S1 : ℝ)| ≤ C1 / (m : ℝ) := by
    have h1 := hB1 (m + 1) (by omega)
    rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at h1
    have hS1 : |(S1 : ℝ)| ≤ ∑ F₁s ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m + 1))).filter
        (fun F₁s => ¬ (Polynomial.X ∣ F₁s.1)),
        |(Char2Chowla.Part21a1.evenResFibreSum 0 (m + 1) (Polynomial.X * h₁) F₁s.1 : ℝ)| := by
      dsimp only [S1]; rw [Int.cast_sum]; exact Finset.abs_sum_le_sum_abs _ _
    calc (1 / (2 : ℝ) ^ (2 * m + 1)) * |(S1 : ℝ)|
        ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * _ := mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ ≤ C1 / ((m + 1 : ℕ) : ℝ) := h1
      _ ≤ C1 / (m : ℝ) := div_le_div_of_nonneg_left hC1.le hm_pos (by exact_mod_cast (by omega : m ≤ m + 1))
  have hT2a : (1 / (2 : ℝ) ^ (2 * m + 1)) * |(S2a : ℝ)| ≤ C2a / (m : ℝ) := by
    have hpow : (1 / (2 : ℝ) ^ (2 * m + 1)) ≤ (1 / (2 : ℝ) ^ (2 * m)) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hS2a : |(S2a : ℝ)| ≤ ∑ G₀ : Polynomial.degreeLT (ZMod 2) m, |(Char2Chowla.Part19b1.fibreSum m h₁ G₀.1 : ℝ)| := by
      dsimp only [S2a]; rw [Int.cast_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _))
    calc (1 / (2 : ℝ) ^ (2 * m + 1)) * |(S2a : ℝ)|
        ≤ (1 / (2 : ℝ) ^ (2 * m)) * _ := mul_le_mul hpow hS2a (abs_nonneg _) (by positivity)
      _ ≤ C2a / (m : ℝ) := hB2a m hm
  have hT2b : (1 / (2 : ℝ) ^ (2 * m + 1)) * |(S2b : ℝ)| ≤ C2b / (m : ℝ) := by
    dsimp only [S2b]; split_ifs
    · have hpow : (1 / (2 : ℝ) ^ (2 * m + 1)) ≤ (1 / (2 : ℝ) ^ (2 * m - 1)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [Int.cast_sum]
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m - 1)) * ∑ G₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter
              (fun G₀ => ¬ (Polynomial.X ∣ G₀.1)),
              |(Char2Chowla.Part21a1.evenResFibreSum 1 m h₁ G₀.1 : ℝ)| :=
            mul_le_mul hpow (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
        _ ≤ C2b / (m : ℝ) := hB2b m hm
    · rw [Int.cast_zero, abs_zero, mul_zero]; positivity
  have hle3 : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ 3 * m)
  have hsum_m : (1 / (2 : ℝ) ^ (2 * m + 1)) * (|(S1 : ℝ)| + |(S2a : ℝ)| + |(S2b : ℝ)|) ≤ (C1 + C2a + C2b) / (m : ℝ) := by
    have : (C1 + C2a + C2b) / (m : ℝ) = C1 / (m : ℝ) + C2a / (m : ℝ) + C2b / (m : ℝ) := by ring
    linarith [show (1 / (2 : ℝ) ^ (2 * m + 1)) * (|(S1 : ℝ)| + |(S2a : ℝ)| + |(S2b : ℝ)|) =
      (1 / (2 : ℝ) ^ (2 * m + 1)) * |(S1 : ℝ)| + (1 / (2 : ℝ) ^ (2 * m + 1)) * |(S2a : ℝ)| +
        (1 / (2 : ℝ) ^ (2 * m + 1)) * |(S2b : ℝ)| by ring]
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * (|(S1 : ℝ)| + |(S2a : ℝ)| + |(S2b : ℝ)|) :=
        mul_le_mul_of_nonneg_left hsplit (by positivity)
    _ ≤ (C1 + C2a + C2b) / (m : ℝ) := hsum_m
    _ ≤ 3 * (C1 + C2a + C2b) / ((2 * m + 1 : ℕ) : ℝ) := by rw [div_le_div_iff₀ hm_pos h2m1_pos]; nlinarith

end CaseC

/-! ## §3. Case D (`n = 2m`, `h = X h₁²`) Decomposition & Combined Cases C–D All-Degree Theorem -/

section CaseD

/-- **Case D exact decomposition**: for `n = 2 * (m' + 1)`, the integer full-space correlation sum
for `h = X h₁²` splits into Branch 1 (`oddResFibreSum 0 (m' + 1) (X * h₁)`), Sub-branch 2a
(`oddFibreSum m' h₁`), and Sub-branch 2b (at most one `oddResFibreSum 1 m' h₁` class). -/
theorem caseD_integer_decomposition (m' : ℕ) (h₁ : (ZMod 2)[X]) :
    let m := m' + 1
    (∑ F : Char2Chowla.Part16.MonicDeg (2 * m),
      Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + Polynomial.X * h₁ ^ 2)) =
    (∑ F₁s ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁s => ¬ (Polynomial.X ∣ F₁s.1)),
      Char2Chowla.Part21a1.oddResFibreSum 0 m (Polynomial.X * h₁) F₁s.1) +
    (∑ G₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m')).filter (fun G₀ => Polynomial.X ∣ G₀.1),
      Char2Chowla.Part20a1.oddFibreSum m' h₁ G₀.1) +
    (if h₁.coeff 0 = 0 then
      ∑ G₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m')).filter (fun G₀ => ¬ (Polynomial.X ∣ G₀.1)),
        Char2Chowla.Part21a1.oddResFibreSum 1 m' h₁ G₀.1
     else 0) := by
  intro m
  have hreidx : (∑ F : Char2Chowla.Part16.MonicDeg (2 * m),
      Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + Polynomial.X * h₁ ^ 2)) =
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m, ∑ F₁ : Polynomial.degreeLT (ZMod 2) m,
        Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2) := by
    have hprod := (Fintype.sum_prod_type (fun p : Char2Chowla.Part16.MonicDeg m × Polynomial.degreeLT (ZMod 2) m =>
      Char2Chowla.Part5.muZMod2 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) *
        Char2Chowla.Part5.muZMod2 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + Polynomial.X * h₁ ^ 2))).symm
    rw [hprod]
    refine Fintype.sum_equiv (Char2Chowla.Part16.frobSplitEquiv m (by omega)) _ _ (fun F => ?_)
    have hsplit : (Char2Chowla.Part16.frobSplitEquiv m (by omega) F).1.1 ^ 2 +
        Polynomial.X * (Char2Chowla.Part16.frobSplitEquiv m (by omega) F).2.1 ^ 2 = F.1 :=
      (Char2Chowla.Part5.frobenius_split_exists F.1).symm
    rw [hsplit]
  rw [hreidx, ← Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)) (fun F₀ => ¬ (Polynomial.X ∣ F₀.1))]
  have hBranch1 : (∑ F₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter
        (fun F₀ => ¬ (Polynomial.X ∣ F₀.1)),
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) m,
        Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2)) =
      ∑ F₁s ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁s => ¬ (Polynomial.X ∣ F₁s.1)),
        Char2Chowla.Part21a1.oddResFibreSum 0 m (Polynomial.X * h₁) F₁s.1 := by
    refine Finset.sum_congr rfl (fun F₀ hF₀ => ?_)
    have hXnotF₀ : ¬ (Polynomial.X ∣ F₀.1) := (Finset.mem_filter.mp hF₀).2
    rw [Char2Chowla.Part21a1.oddResFibreSum_eq_subtype]
    refine Fintype.sum_equiv (Char2Chowla.Part21a1.degreeLTCoeff0Equiv 0 (by omega : 1 ≤ m + 1)).symm _ _ (fun F₁ => ?_)
    have h1 : ¬ (Polynomial.X ∣ F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) := by
      rw [X_dvd_iff_coeff_zero, coeff_zero_frob_sq]; rwa [← X_dvd_iff_coeff_zero]
    have h2 : ¬ (Polynomial.X ∣ F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2) := by
      rw [X_dvd_iff_coeff_zero, Polynomial.coeff_add, coeff_zero_frob_sq, Polynomial.coeff_X_mul_zero, add_zero]
      rwa [← X_dvd_iff_coeff_zero]
    have hmu := muZMod2_X_mul_prod (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)
      (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2)
    rw [ite_eq_left ⟨h1, h2⟩] at hmu; rw [← hmu]
    have he1 : Polynomial.X * (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) =
        (Polynomial.X * F₁.1 + Polynomial.C 0) ^ 2 + Polynomial.X * F₀.1 ^ 2 := by simp; ring
    have he2 : Polynomial.X * (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2) =
        (Polynomial.X * F₁.1 + Polynomial.C 0) ^ 2 + Polynomial.X * F₀.1 ^ 2 + (Polynomial.X * h₁) ^ 2 := by
      simp; ring
    rw [he1, he2]; rfl
  have hBranch2 : (∑ F₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter
        (fun F₀ => ¬ ¬ (Polynomial.X ∣ F₀.1)),
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) m,
        Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
          Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2)) =
      (∑ G₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m')).filter (fun G₀ => Polynomial.X ∣ G₀.1),
        Char2Chowla.Part20a1.oddFibreSum m' h₁ G₀.1) +
      (if h₁.coeff 0 = 0 then
        ∑ G₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m')).filter (fun G₀ => ¬ (Polynomial.X ∣ G₀.1)),
          Char2Chowla.Part21a1.oddResFibreSum 1 m' h₁ G₀.1
       else 0) := by
    have hflt : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₀ => ¬ ¬ (Polynomial.X ∣ F₀.1)) =
        (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₀ => F₀.1.coeff 0 = 0) := by
      ext F₀; simp [X_dvd_iff_coeff_zero]
    rw [hflt, Finset.sum_subtype (p := fun F₀ : Char2Chowla.Part16.MonicDeg m => F₀.1.coeff 0 = 0)
      _ (fun _ => by simp) _]
    have hreG : (∑ F₀ : {F : Char2Chowla.Part16.MonicDeg (m' + 1) // F.1.coeff 0 = 0},
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) (m' + 1),
          Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
            Char2Chowla.Part5.muZMod2 (F₀.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * h₁ ^ 2)) =
        ∑ G₀ : Char2Chowla.Part16.MonicDeg m', ∑ F₁ : Polynomial.degreeLT (ZMod 2) (m' + 1),
          Char2Chowla.Part5.muZMod2 (Polynomial.X * (F₁.1 ^ 2 + Polynomial.X * G₀.1 ^ 2)) *
            Char2Chowla.Part5.muZMod2 (Polynomial.X * (F₁.1 ^ 2 + Polynomial.X * G₀.1 ^ 2 + h₁ ^ 2)) := by
      refine Fintype.sum_equiv (monicDegMulXEquiv m').symm _ _ (fun F₀ => ?_)
      have hXF₀ : F₀.1.1 = Polynomial.X * ((monicDegMulXEquiv m').symm F₀).1 := by
        ext j; cases j with
        | zero => simp [F₀.2]
        | succ k => simp [monicDegMulXEquiv, Polynomial.coeff_divX]
      refine Finset.sum_congr rfl (fun F₁ _ => ?_)
      rw [hXF₀]
      congr 1 <;> apply congrArg Char2Chowla.Part5.muZMod2 <;> ring
    rw [hreG, ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m'))
      (fun G₀ => Polynomial.X ∣ G₀.1)]
    congr 1
    · refine Finset.sum_congr rfl (fun G₀ hG₀ => ?_)
      unfold Char2Chowla.Part20a1.oddFibreSum
      exact Finset.sum_congr rfl (fun F₁ _ => muZMod2_X_mul_prod_of_X_dvd_G0 F₁.1 G₀.1 h₁ (Finset.mem_filter.mp hG₀).2)
    · by_cases hh1 : h₁.coeff 0 = 0
      · rw [ite_eq_left hh1]
        refine Finset.sum_congr rfl (fun G₀ _ => ?_)
        unfold Char2Chowla.Part21a1.oddResFibreSum
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun F₁ _ => ?_)
        rw [muZMod2_X_mul_prod]
        have hcond : (¬ (Polynomial.X ∣ F₁.1 ^ 2 + Polynomial.X * G₀.1 ^ 2) ∧
            ¬ (Polynomial.X ∣ F₁.1 ^ 2 + Polynomial.X * G₀.1 ^ 2 + h₁ ^ 2)) ↔ F₁.1.coeff 0 = 1 := by
          rw [X_dvd_iff_coeff_zero, X_dvd_iff_coeff_zero, coeff_zero_frob_sq, Polynomial.coeff_add,
            coeff_zero_frob_sq, sq, Polynomial.mul_coeff_zero, ← sq, Char2Chowla.Part5.zmod2_sq, hh1, add_zero,
            and_self]
          exact Char2Chowla.Part21a1.zmod2_ne_zero_iff_eq_one (F₁.1.coeff 0)
        simp [hcond]
      · rw [ite_eq_right hh1]
        refine Finset.sum_eq_zero (fun G₀ _ => Finset.sum_eq_zero (fun F₁ _ => ?_))
        rw [muZMod2_X_mul_prod, ite_eq_right]
        intro ⟨h1, h2⟩
        rw [X_dvd_iff_coeff_zero, coeff_zero_frob_sq] at h1
        rw [X_dvd_iff_coeff_zero, Polynomial.coeff_add, coeff_zero_frob_sq, sq, Polynomial.mul_coeff_zero,
          ← sq, Char2Chowla.Part5.zmod2_sq] at h2
        have hc1 : F₁.1.coeff 0 = 1 := (Char2Chowla.Part21a1.zmod2_ne_zero_iff_eq_one _).mp h1
        have hh1' : h₁.coeff 0 = 1 := (Char2Chowla.Part21a1.zmod2_ne_zero_iff_eq_one _).mp hh1
        rw [hc1, hh1'] at h2; exact h2 (by decide)
  rw [hBranch1, hBranch2, add_assoc]

/-- **Theorem D (Case D, even degree `n = 2m`, `h = X h₁²`, exponent `1`, all `m ≥ 1`, NO `ε`)**:
For every nonzero `h₁ ∈ (ZMod 2)[X]`, there exists `C > 0` such that for all `m ≥ 1`,
`|fullSpaceCorrShift (2 * m) (X * h₁ ^ 2)| ≤ C / (2 * m)`. -/
theorem theorem_D_full_space_even_X_sq_expOne (h₁ : (ZMod 2)[X]) (hh₁ : h₁ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      |fullSpaceCorrShift (2 * m) (Polynomial.X * h₁ ^ 2)| ≤ C / ((2 * m : ℕ) : ℝ) := by
  have hXh₁ : Polynomial.X * h₁ ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hh₁
  obtain ⟨C1, hC1, hB1⟩ := Char2Chowla.Part21a4.corollary_restricted_odd_l1_expOne 0 (Polynomial.X * h₁) hXh₁
  obtain ⟨C2a, hC2a, hB2a⟩ := Char2Chowla.Part21a4.caseB_odd_fibre_l1_expOne_all_pos h₁ hh₁
  obtain ⟨C2b, hC2b, hB2b⟩ := Char2Chowla.Part21a4.corollary_restricted_odd_l1_expOne 1 h₁ hh₁
  set C : ℝ := max 2 (2 * (C1 + 2 * C2a + 2 * C2b))
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _), fun m hm => ?_⟩
  by_cases hm2 : 2 ≤ m
  · set m' := m - 1
    have hm_eq : m = m' + 1 := by omega
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (by omega : 0 < m')
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    set S1 : ℤ := ∑ F₁s ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg (m' + 1))).filter
        (fun F₁s => ¬ (Polynomial.X ∣ F₁s.1)),
      Char2Chowla.Part21a1.oddResFibreSum 0 (m' + 1) (Polynomial.X * h₁) F₁s.1
    set S2a : ℤ := ∑ G₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m')).filter (fun G₀ => Polynomial.X ∣ G₀.1),
      Char2Chowla.Part20a1.oddFibreSum m' h₁ G₀.1
    set S2b : ℤ := if h₁.coeff 0 = 0 then
      ∑ G₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m')).filter (fun G₀ => ¬ (Polynomial.X ∣ G₀.1)),
        Char2Chowla.Part21a1.oddResFibreSum 1 m' h₁ G₀.1 else 0
    have hcast_eq : (∑ F : Char2Chowla.Part16.MonicDeg (2 * m),
        ((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + Polynomial.X * h₁ ^ 2) : ℤ) : ℝ)) =
        (S1 : ℝ) + (S2a : ℝ) + (S2b : ℝ) := by
      rw [← Int.cast_sum, hm_eq, caseD_integer_decomposition m' h₁, Int.cast_add, Int.cast_add]
    unfold fullSpaceCorrShift
    rw [hcast_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m))]
    have hsplit : |(S1 : ℝ) + (S2a : ℝ) + (S2b : ℝ)| ≤ |(S1 : ℝ)| + |(S2a : ℝ)| + |(S2b : ℝ)| := by
      linarith [abs_add_le (S1 : ℝ) (S2a : ℝ), abs_add_le ((S1 : ℝ) + (S2a : ℝ)) (S2b : ℝ)]
    have hm_le2 : (m : ℝ) ≤ 2 * (m' : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * m')
    have hT1 : (1 / (2 : ℝ) ^ (2 * m)) * |(S1 : ℝ)| ≤ C1 / (m : ℝ) := by
      have h1 := hB1 (m' + 1) (by omega)
      rw [← hm_eq] at h1
      have hS1 : |(S1 : ℝ)| ≤ ∑ F₁s ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg (m' + 1))).filter
          (fun F₁s => ¬ (Polynomial.X ∣ F₁s.1)),
          |(Char2Chowla.Part21a1.oddResFibreSum 0 (m' + 1) (Polynomial.X * h₁) F₁s.1 : ℝ)| := by
        dsimp only [S1]; rw [Int.cast_sum]; exact Finset.abs_sum_le_sum_abs _ _
      rw [hm_eq]
      calc (1 / (2 : ℝ) ^ (2 * (m' + 1))) * |(S1 : ℝ)|
          ≤ (1 / (2 : ℝ) ^ (2 * (m' + 1))) * _ := mul_le_mul_of_nonneg_left hS1 (by positivity)
        _ ≤ C1 / ((m' + 1 : ℕ) : ℝ) := hB1 (m' + 1) (by omega)
    have hT2a : (1 / (2 : ℝ) ^ (2 * m)) * |(S2a : ℝ)| ≤ 2 * C2a / (m : ℝ) := by
      have hpow : (1 / (2 : ℝ) ^ (2 * m)) ≤ (1 / (2 : ℝ) ^ (2 * m' + 1)) := by
        rw [one_div_le_one_div (by positivity) (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hS2a : |(S2a : ℝ)| ≤ ∑ G₀ : Char2Chowla.Part16.MonicDeg m', |(Char2Chowla.Part20a1.oddFibreSum m' h₁ G₀.1 : ℝ)| := by
        dsimp only [S2a]; rw [Int.cast_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _))
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m' + 1)) * _ := mul_le_mul hpow hS2a (abs_nonneg _) (by positivity)
        _ ≤ C2a / (m' : ℝ) := hB2a m' (by omega)
        _ ≤ 2 * C2a / (m : ℝ) := by rw [div_le_div_iff₀ hm'_pos hm_pos]; nlinarith
    have hT2b : (1 / (2 : ℝ) ^ (2 * m)) * |(S2b : ℝ)| ≤ 2 * C2b / (m : ℝ) := by
      dsimp only [S2b]; split_ifs
      · have hpow : (1 / (2 : ℝ) ^ (2 * m)) ≤ (1 / (2 : ℝ) ^ (2 * m')) := by
          rw [one_div_le_one_div (by positivity) (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        rw [Int.cast_sum]
        calc _ ≤ (1 / (2 : ℝ) ^ (2 * m')) * ∑ G₀ ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m')).filter
                (fun G₀ => ¬ (Polynomial.X ∣ G₀.1)),
                |(Char2Chowla.Part21a1.oddResFibreSum 1 m' h₁ G₀.1 : ℝ)| :=
              mul_le_mul hpow (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
          _ ≤ C2b / (m' : ℝ) := hB2b m' (by omega)
          _ ≤ 2 * C2b / (m : ℝ) := by rw [div_le_div_iff₀ hm'_pos hm_pos]; nlinarith
      · rw [Int.cast_zero, abs_zero, mul_zero]; positivity
    have hsum_m : (1 / (2 : ℝ) ^ (2 * m)) * (|(S1 : ℝ)| + |(S2a : ℝ)| + |(S2b : ℝ)|) ≤ (C1 + 2 * C2a + 2 * C2b) / (m : ℝ) := by
      have : (C1 + 2 * C2a + 2 * C2b) / (m : ℝ) = C1 / (m : ℝ) + 2 * C2a / (m : ℝ) + 2 * C2b / (m : ℝ) := by ring
      linarith [show (1 / (2 : ℝ) ^ (2 * m)) * (|(S1 : ℝ)| + |(S2a : ℝ)| + |(S2b : ℝ)|) =
        (1 / (2 : ℝ) ^ (2 * m)) * |(S1 : ℝ)| + (1 / (2 : ℝ) ^ (2 * m)) * |(S2a : ℝ)| +
          (1 / (2 : ℝ) ^ (2 * m)) * |(S2b : ℝ)| by ring]
    calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * (|(S1 : ℝ)| + |(S2a : ℝ)| + |(S2b : ℝ)|) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ ≤ (C1 + 2 * C2a + 2 * C2b) / (m : ℝ) := hsum_m
      _ = 2 * (C1 + 2 * C2a + 2 * C2b) / ((2 * m : ℕ) : ℝ) := by push_cast; ring
      _ ≤ C / ((2 * m : ℕ) : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) h2m_pos.le
  · have hm1 : m = 1 := by omega
    subst hm1
    calc |fullSpaceCorrShift (2 * 1) (Polynomial.X * h₁ ^ 2)| ≤ 1 := abs_fullSpaceCorrShift_le_one _ _
      _ = 2 / ((2 * 1 : ℕ) : ℝ) := by norm_num
      _ ≤ C / ((2 * 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)

/-- **Combined Cases C–D All-Degree Theorem (`h = X h₁²`, all `n ≥ 1`, exponent `1`, NO `ε`)**:
For every nonzero `h₁ ∈ (ZMod 2)[X]`, there exists `C > 0` such that for **all** `n ≥ 1`,
`|fullSpaceCorrShift n (X * h₁ ^ 2)| ≤ C / n`. -/
theorem theorem_CD_all_degree_X_sq_expOne_all_pos (h₁ : (ZMod 2)[X]) (hh₁ : h₁ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |fullSpaceCorrShift n (Polynomial.X * h₁ ^ 2)| ≤ C / (n : ℝ) := by
  obtain ⟨CC, hCC, hC⟩ := theorem_C_full_space_odd_X_sq_expOne h₁ hh₁
  obtain ⟨CD, hCD, hD⟩ := theorem_D_full_space_even_X_sq_expOne h₁ hh₁
  set C : ℝ := max 1 (max CC CD)
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _), fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m] at hn ⊢
    exact (hD m (by omega)).trans (div_le_div_of_nonneg_right
      ((le_max_right CC CD).trans (le_max_right 1 _)) (Nat.cast_nonneg _))
  · by_cases hm0 : m = 0
    · subst hm0
      calc |fullSpaceCorrShift (2 * 0 + 1) (Polynomial.X * h₁ ^ 2)| ≤ 1 := abs_fullSpaceCorrShift_le_one _ _
        _ = 1 / ((2 * 0 + 1 : ℕ) : ℝ) := by norm_num
        _ ≤ C / ((2 * 0 + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)
    · exact (hC m (by omega)).trans (div_le_div_of_nonneg_right
        ((le_max_left CC CD).trans (le_max_right 1 _)) (Nat.cast_nonneg _))

end CaseD

/-! ## §4. Affine Translates `T ↦ T + c` & Unified Theorem 1.1 (Cases A–D + Affine Translates) -/

section AffineTranslatesAndHeadline

private lemma X_add_C_comp_self (c : ZMod 2) :
    (Polynomial.X + Polynomial.C c).comp (Polynomial.X + Polynomial.C c) = Polynomial.X := by
  rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc,
    Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]

/-- The involutive ring automorphism `T ↦ T + c` of `(ZMod 2)[X]` (`c : ZMod 2`). -/
noncomputable def affineTranslate (c : ZMod 2) : (ZMod 2)[X] ≃+* (ZMod 2)[X] where
  toFun f := f.comp (Polynomial.X + Polynomial.C c)
  invFun f := f.comp (Polynomial.X + Polynomial.C c)
  left_inv f := by dsimp only; rw [Polynomial.comp_assoc, X_add_C_comp_self, Polynomial.comp_X]
  right_inv f := by dsimp only; rw [Polynomial.comp_assoc, X_add_C_comp_self, Polynomial.comp_X]
  map_mul' f g := Polynomial.mul_comp f g _
  map_add' _ _ := Polynomial.add_comp

theorem affineTranslate_apply (c : ZMod 2) (f : (ZMod 2)[X]) :
    affineTranslate c f = f.comp (Polynomial.X + Polynomial.C c) := rfl

theorem affineTranslate_self (c : ZMod 2) (f : (ZMod 2)[X]) :
    affineTranslate c (affineTranslate c f) = f := (affineTranslate c).left_inv f

theorem affineTranslate_X (c : ZMod 2) :
    affineTranslate c Polynomial.X = Polynomial.X + Polynomial.C c := by
  simp [affineTranslate]

theorem affineTranslate_X_add_C (c : ZMod 2) :
    affineTranslate c (Polynomial.X + Polynomial.C c) = Polynomial.X :=
  X_add_C_comp_self c

theorem affineTranslate_monic_and_deg (c : ZMod 2) {f : (ZMod 2)[X]} (hf : f.Monic) :
    (affineTranslate c f).Monic ∧ (affineTranslate c f).natDegree = f.natDegree := by
  have hXc_mon : (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C c
  have hXc_deg : (Polynomial.X + Polynomial.C c).natDegree = 1 := Polynomial.natDegree_X_add_C c
  refine ⟨hf.comp hXc_mon (by rw [hXc_deg]; decide), ?_⟩
  rw [affineTranslate_apply, Polynomial.natDegree_comp, hXc_deg, mul_one]

/-- `affineTranslate c` restricts to a bijection on `MonicDeg n`. -/
noncomputable def affineTranslateMonicEquiv (c : ZMod 2) (n : ℕ) :
    Char2Chowla.Part16.MonicDeg n ≃ Char2Chowla.Part16.MonicDeg n where
  toFun F := ⟨affineTranslate c F.1, (affineTranslate_monic_and_deg c F.2.1).1,
    (affineTranslate_monic_and_deg c F.2.1).2.trans F.2.2⟩
  invFun F := ⟨affineTranslate c F.1, (affineTranslate_monic_and_deg c F.2.1).1,
    (affineTranslate_monic_and_deg c F.2.1).2.trans F.2.2⟩
  left_inv F := Subtype.ext ((affineTranslate c).left_inv F.1)
  right_inv F := Subtype.ext ((affineTranslate c).right_inv F.1)

/-- Any ring automorphism of `(ZMod 2)[X]` preserves `muZMod2`. -/
theorem muZMod2_ringEquiv (e : (ZMod 2)[X] ≃+* (ZMod 2)[X]) (F : (ZMod 2)[X]) :
    Char2Chowla.Part5.muZMod2 (e F) = Char2Chowla.Part5.muZMod2 F := by
  have hisUnit_e : ∀ x : (ZMod 2)[X], IsUnit x → IsUnit (e x) := fun x hx => by
    obtain ⟨u, rfl⟩ := hx
    exact isUnit_iff_exists_inv.mpr ⟨e u.inv, by rw [← map_mul, u.val_inv, map_one]⟩
  have hisUnit_symm : ∀ x : (ZMod 2)[X], IsUnit x → IsUnit (e.symm x) := fun x hx => by
    obtain ⟨u, rfl⟩ := hx
    exact isUnit_iff_exists_inv.mpr ⟨e.symm u.inv, by rw [← map_mul, u.val_inv, map_one]⟩
  have hsq_iff : Squarefree (e F) ↔ Squarefree F := by
    constructor
    · intro h d hd
      obtain ⟨k, hk⟩ := hd
      have h1 : e d * e d ∣ e F := ⟨e k, by rw [← map_mul, ← map_mul, hk]⟩
      have hu : IsUnit (e d) := h (e d) h1
      simpa using hisUnit_symm (e d) hu
    · intro h d hd
      obtain ⟨k, hk⟩ := hd
      have h1 : e.symm d * e.symm d ∣ F := ⟨e.symm k, by
        have := congrArg e.symm hk; simpa [map_mul] using this⟩
      have hu : IsUnit (e.symm d) := h (e.symm d) h1
      simpa using hisUnit_e (e.symm d) hu
  by_cases hsq : Squarefree F
  · have hF0 : F ≠ 0 := hsq.ne_zero
    have heF0 : e F ≠ 0 := fun h => hF0 (e.injective (by rw [h, map_zero]))
    rw [Char2Chowla.Part5.mu_eq_pow_factors (e F) (hsq_iff.mpr hsq),
      Char2Chowla.Part5.mu_eq_pow_factors F hsq]
    have hirr_map : ∀ y : (ZMod 2)[X], Irreducible y → Irreducible (e y) := fun y hy =>
      ⟨fun hu => hy.not_isUnit (by simpa using hisUnit_symm (e y) hu),
       fun a b hab => by
         have h1 : y = e.symm a * e.symm b := by
           have := congrArg e.symm hab; simpa [map_mul] using this
         rcases hy.isUnit_or_isUnit h1 with ha | hb
         · left; simpa using hisUnit_e (e.symm a) ha
         · right; simpa using hisUnit_e (e.symm b) hb⟩
    have hprod_assoc : Associated ((UniqueFactorizationMonoid.factors F).map e).prod (e F) := by
      rw [← map_multiset_prod e]
      obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hF0
      refine ⟨⟨e u.val, e u.inv, by rw [← map_mul, u.val_inv, map_one], by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
      change e (UniqueFactorizationMonoid.factors F).prod * e u.val = e F
      rw [← map_mul]; exact congrArg e hu
    have hcard : (UniqueFactorizationMonoid.factors (e F)).card = (UniqueFactorizationMonoid.factors F).card := by
      have hrel := UniqueFactorizationMonoid.factors_unique
        (f := UniqueFactorizationMonoid.factors (e F))
        (g := (UniqueFactorizationMonoid.factors F).map e)
        (fun x hx => UniqueFactorizationMonoid.irreducible_of_factor x hx)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
          exact hirr_map y (UniqueFactorizationMonoid.irreducible_of_factor y hy))
        ((UniqueFactorizationMonoid.factors_prod heF0).trans hprod_assoc.symm)
      rw [Multiset.card_eq_card_of_rel hrel, Multiset.card_map]
    rw [hcard]
  · rw [Char2Chowla.Part5.mu_of_not_squarefree (e F) (mt hsq_iff.mp hsq),
      Char2Chowla.Part5.mu_of_not_squarefree F hsq]

/-- `T ↦ T + c` preserves `muZMod2`. -/
theorem muZMod2_affineTranslate (c : ZMod 2) (F : (ZMod 2)[X]) :
    Char2Chowla.Part5.muZMod2 (affineTranslate c F) = Char2Chowla.Part5.muZMod2 F :=
  muZMod2_ringEquiv (affineTranslate c) F

/-- `fullSpaceCorrShift` is invariant under affine translation `T ↦ T + c`. -/
theorem fullSpaceCorrShift_affineTranslate (c : ZMod 2) (n : ℕ) (h : (ZMod 2)[X]) :
    fullSpaceCorrShift n (affineTranslate c h) = fullSpaceCorrShift n h := by
  unfold fullSpaceCorrShift
  congr 1
  refine Fintype.sum_equiv (affineTranslateMonicEquiv c n) _ _ (fun F => ?_)
  change ((Char2Chowla.Part5.muZMod2 F.1 *
      Char2Chowla.Part5.muZMod2 (F.1 + affineTranslate c h) : ℤ) : ℝ) =
    ((Char2Chowla.Part5.muZMod2 (affineTranslate c F.1) *
      Char2Chowla.Part5.muZMod2 (affineTranslate c F.1 + h) : ℤ) : ℝ)
  have h1 : Char2Chowla.Part5.muZMod2 (affineTranslate c F.1) = Char2Chowla.Part5.muZMod2 F.1 :=
    muZMod2_affineTranslate c F.1
  have h2 : Char2Chowla.Part5.muZMod2 (affineTranslate c F.1 + h) =
      Char2Chowla.Part5.muZMod2 (F.1 + affineTranslate c h) := by
    rw [← muZMod2_affineTranslate c (affineTranslate c F.1 + h), map_add, affineTranslate_self]
  rw [h1, h2]

/-- **Affine-translated odd-square shift theorem (`h = (X + C c) * h₁²`, all `n ≥ 1`, NO `ε`)**. -/
theorem theorem_affine_X_sq_expOne_all_pos (c : ZMod 2) (h₁ : (ZMod 2)[X]) (hh₁ : h₁ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |fullSpaceCorrShift n ((Polynomial.X + Polynomial.C c) * h₁ ^ 2)| ≤ C / (n : ℝ) := by
  have h1' : affineTranslate c h₁ ≠ 0 := fun h0 => hh₁ ((affineTranslate c).injective (by rw [h0, map_zero]))
  obtain ⟨C, hC, hbound⟩ := theorem_CD_all_degree_X_sq_expOne_all_pos (affineTranslate c h₁) h1'
  refine ⟨C, hC, fun n hn => ?_⟩
  have htr : affineTranslate c ((Polynomial.X + Polynomial.C c) * h₁ ^ 2) =
      Polynomial.X * (affineTranslate c h₁) ^ 2 := by
    rw [map_mul, map_pow, affineTranslate_X_add_C]
  rw [← fullSpaceCorrShift_affineTranslate c n, htr]
  exact hbound n hn

/-- **Unified Headline Theorem (Theorem 1.1 over `(ZMod 2)[X]`, Cases A–D & Affine Translates, Exponent `1`, NO `ε`)**:
For every shift `h : (ZMod 2)[X]` of the form `h₀²` (`h₀ ≠ 0`) or `(X + C c) · h₁²` (`c : ZMod 2`, `h₁ ≠ 0`),
there exists `C > 0` such that for **all** `n ≥ 1`, `|fullSpaceCorrShift n h| ≤ C / n`. -/
theorem theorem_full_binary_chowla_casesAD_expOne_all_pos (h : (ZMod 2)[X])
    (hh : (∃ h₀ : (ZMod 2)[X], h₀ ≠ 0 ∧ h = h₀ ^ 2) ∨
      (∃ (c : ZMod 2) (h₁ : (ZMod 2)[X]), h₁ ≠ 0 ∧ h = (Polynomial.X + Polynomial.C c) * h₁ ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |fullSpaceCorrShift n h| ≤ C / (n : ℝ) := by
  rcases hh with ⟨h₀, hh₀, rfl⟩ | ⟨c, h₁, hh₁, rfl⟩
  · obtain ⟨C, hC, hbound⟩ := Char2Chowla.Part20b.theorem_all_degree_square_shift_zmod2_expOne_all_pos h₀ hh₀
    exact ⟨C, hC, fun n hn => by rw [← fullSpaceCorr_eq_fullSpaceCorrShift]; exact hbound n hn⟩
  · exact theorem_affine_X_sq_expOne_all_pos c h₁ hh₁

/-- **Paper Theorem 1.1 exact form (`h(T) = h₀(T + c)²` or `h(T) = (T + c) h₁(T + c)²`, all `n ≥ 1`, NO `ε`)**. -/
theorem theorem_full_binary_chowla_paper_form_expOne_all_pos (h : (ZMod 2)[X])
    (hh : (∃ (c : ZMod 2) (h₀ : (ZMod 2)[X]), h₀ ≠ 0 ∧ h = (h₀.comp (Polynomial.X + Polynomial.C c)) ^ 2) ∨
      (∃ (c : ZMod 2) (h₁ : (ZMod 2)[X]), h₁ ≠ 0 ∧
        h = (Polynomial.X + Polynomial.C c) * (h₁.comp (Polynomial.X + Polynomial.C c)) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |fullSpaceCorrShift n h| ≤ C / (n : ℝ) := by
  refine theorem_full_binary_chowla_casesAD_expOne_all_pos h ?_
  rcases hh with ⟨c, h₀, hh₀, rfl⟩ | ⟨c, h₁, hh₁, rfl⟩
  · left
    exact ⟨affineTranslate c h₀, fun h0 => hh₀ ((affineTranslate c).injective (by rw [h0, map_zero])), rfl⟩
  · right
    exact ⟨c, affineTranslate c h₁, fun h0 => hh₁ ((affineTranslate c).injective (by rw [h0, map_zero])), rfl⟩

/-- **Corollary (all nonzero degree-`≤ 1` shifts `h ∈ {1, X, X + 1}` over `(ZMod 2)[X]`, all `n ≥ 1`, NO `ε`)**. -/
theorem theorem_all_deg_le_one_shifts_expOne_all_pos (h : (ZMod 2)[X]) (hh : h ≠ 0) (hdeg : h.natDegree ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |fullSpaceCorrShift n h| ≤ C / (n : ℝ) := by
  refine theorem_full_binary_chowla_casesAD_expOne_all_pos h ?_
  have hmon : h.Monic := Char2Chowla.Part17a.monic_of_ne_zero hh
  by_cases h0 : h.natDegree = 0
  · left
    have h1 : h = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon h0
    exact ⟨1, one_ne_zero, by rw [h1, one_pow]⟩
  · right
    have h1 : h.natDegree = 1 := by omega
    refine ⟨h.coeff 0, 1, one_ne_zero, ?_⟩
    rw [one_pow, mul_one]
    ext j
    rcases j with _ | _ | k
    · simp
    · have hlc : h.coeff 1 = 1 := by rw [← h1]; exact hmon.leadingCoeff
      simp [hlc]
    · have hzero : h.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hzero, Polynomial.coeff_X]

end AffineTranslatesAndHeadline

end Char2Chowla.Part21b
