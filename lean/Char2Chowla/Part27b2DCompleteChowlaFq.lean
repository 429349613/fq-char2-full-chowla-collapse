/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Char2Chowla.Part27b2CSplitAndRegimesFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27b2D: Complete Arbitrary-Shift Characteristic-2 Chowla Conjecture over Every `𝔽_{2^r}[X]`

Author: nap

Unconditionally proves the Complete Arbitrary-Shift Characteristic-2 Chowla Conjecture over
**every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = 2^r` for
every `r ≥ 1`), for **every** `L ≥ 1` and **every** injective shift tuple `h : Fin L → K[X]`
at explicit exponent `1` (`O_{L,h,q}(n⁻¹)`):
1. `thm_complete_char2_chowla_slice_Fq`: even-degree top-slice `L¹` fibre average `≤ C · K / m`
   for every leading unit `c : Kˣ`.
2. `thm_complete_char2_chowla_even_Fq`: full even-degree `L¹` fibre average `≤ C / m`.
3. `thm_complete_char2_chowla_odd_Fq`: full odd-degree `L¹` fibre average `≤ C / m`.
4. **`thm_complete_char2_chowla_full_Fq`**: full-space `L¹` fibre average `≤ C / n` for all `n ≥ 1`.
5. **`thm_complete_char2_chowla_corr_Fq`**: full-space ordinary-average Chowla correlation `≤ C / n`.
6. **`cor_complete_char2_chowla_full_GaloisField`** & **`cor_complete_char2_chowla_corr_GaloisField`**:
   explicit instantiations to `GaloisField 2 r` for every `r ≥ 1` (`|GaloisField 2 r| = 2^r`).

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part27b2D

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Fibre Sums, Full-Space Averages & Triangle Inequality over `K[X]` -/

/-- Even-degree fibre sum on `F₀ ∈ MonicDegK K m` for fixed `F₁ ∈ K[X]`. -/
noncomputable def evenFibreSumK {L : ℕ} (h : Fin L → K[X]) (m : ℕ) (F₁ : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ F₀ : MonicDegK K m, ∏ i : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i)

/-- Odd-degree fibre sum on `F₀ ∈ degreeLT K (m + 1)` for fixed `F₁ ∈ K[X]`. -/
noncomputable def oddFibreSumK {L : ℕ} (h : Fin L → K[X]) (m : ℕ) (F₁ : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  ∑ F₀ : Polynomial.degreeLT K (m + 1), ∏ i : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i)

/-- Even-degree top-slice `L¹` fibre average at codimension `Kcod` and leading unit `c : Kˣ`
(`F₁ = C c * M`, `M ∈ MonicDegK K (m - Kcod)`). -/
noncomputable def sliceL1AvgK {L : ℕ} (h : Fin L → K[X]) (c : Kˣ) (m Kcod : ℕ) : ℝ :=
  letI : Fintype (MonicDegK K (m - Kcod)) := fintypeMonicDegK K (m - Kcod)
  (1 / (qK K : ℝ) ^ (m - Kcod)) *
    ∑ M : MonicDegK K (m - Kcod), (|evenFibreSumK h m (Polynomial.C (c : K) * M.1)| : ℝ) / (qK K : ℝ) ^ m

/-- Full even-degree `L¹` fibre average (`deg F = 2m`) over `K[X]`. -/
noncomputable def evenFullSpaceFibreL1K {L : ℕ} (h : Fin L → K[X]) (m : ℕ) : ℝ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  (1 / (qK K : ℝ) ^ m) *
    ∑ F₁ : Polynomial.degreeLT K m, (|evenFibreSumK h m F₁.1| : ℝ) / (qK K : ℝ) ^ m

/-- Full odd-degree `L¹` fibre average (`deg F = 2m + 1`) over `K[X]`. -/
noncomputable def oddFullSpaceFibreL1K {L : ℕ} (h : Fin L → K[X]) (m : ℕ) : ℝ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  (1 / (qK K : ℝ) ^ m) *
    ∑ F₁ : MonicDegK K m, (|oddFibreSumK h m F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1)

/-- Unified full-space `L¹` fibre average for any degree `n` over `K[X]`. -/
noncomputable def fullSpaceFibreL1K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) : ℝ :=
  if Even n then evenFullSpaceFibreL1K h (n / 2) else oddFullSpaceFibreL1K h (n / 2)

/-- Full-space ordinary-average Chowla correlation over `MonicDegK K n`. -/
noncomputable def fullSpaceCorrK (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (n : ℕ) : ℝ :=
  letI : Fintype (MonicDegK K n) := fintypeMonicDegK K n
  (1 / (qK K : ℝ) ^ n) *
    ((∑ F : MonicDegK K n, ∏ i : Fin L, muK (F.1 + h i) : ℤ) : ℝ)

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_le_one {L : ℕ} (f : Fin L → K[X]) :
    |∏ i : Fin L, muK (f i)| ≤ 1 := by
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (f a)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f a)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact hgen Finset.univ

theorem abs_evenFibreSumK_div_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ) (F₁ : K[X]) :
    (|evenFibreSumK h m F₁| : ℝ) / (qK K : ℝ) ^ m ≤ 1 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [div_le_one (by positivity)]
  have h1 : |evenFibreSumK h m F₁| ≤ (qK K : ℤ) ^ m := by
    unfold evenFibreSumK
    calc _ ≤ ∑ _F₀ : MonicDegK K m, (1 : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => abs_prod_muK_le_one _))
      _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
  exact_mod_cast h1

theorem abs_oddFibreSumK_div_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ) (F₁ : K[X]) :
    (|oddFibreSumK h m F₁| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [div_le_one (by positivity)]
  have h1 : |oddFibreSumK h m F₁| ≤ (qK K : ℤ) ^ (m + 1) := by
    unfold oddFibreSumK
    calc _ ≤ ∑ _F₀ : Polynomial.degreeLT K (m + 1), (1 : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => abs_prod_muK_le_one _))
      _ = (qK K : ℤ) ^ (m + 1) := by simp [card_degreeLTK]
  exact_mod_cast h1

theorem sliceL1AvgK_le_one {L : ℕ} (h : Fin L → K[X]) (c : Kˣ) (m Kcod : ℕ) :
    sliceL1AvgK h c m Kcod ≤ 1 := by
  let _ : Fintype (MonicDegK K (m - Kcod)) := fintypeMonicDegK K (m - Kcod)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold sliceL1AvgK
  calc _ ≤ (1 / (qK K : ℝ) ^ (m - Kcod)) * ∑ _M : MonicDegK K (m - Kcod), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun M _ => abs_evenFibreSumK_div_le_one h m _)) (by positivity)
    _ = 1 := by simp [card_monicDegK, hqpos.ne']

theorem evenFullSpaceFibreL1K_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ) :
    evenFullSpaceFibreL1K h m ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold evenFullSpaceFibreL1K
  calc _ ≤ (1 / (qK K : ℝ) ^ m) * ∑ _F₁ : Polynomial.degreeLT K m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => abs_evenFibreSumK_div_le_one h m F₁.1)) (by positivity)
    _ = 1 := by simp [card_degreeLTK, hqpos.ne']

theorem oddFullSpaceFibreL1K_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ) :
    oddFullSpaceFibreL1K h m ≤ 1 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold oddFullSpaceFibreL1K
  calc _ ≤ (1 / (qK K : ℝ) ^ m) * ∑ _F₁ : MonicDegK K m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => abs_oddFibreSumK_div_le_one h m F₁.1)) (by positivity)
    _ = 1 := by simp [card_monicDegK, hqpos.ne']

/-- Triangle inequality: `|fullSpaceCorrK K h n| ≤ fullSpaceFibreL1K K h n` for all `n ≥ 1`. -/
theorem abs_fullSpaceCorrK_le_fullSpaceFibreL1K {L : ℕ} (h : Fin L → K[X])
    {n : ℕ} (_hn : 1 ≤ n) :
    |fullSpaceCorrK K h n| ≤ fullSpaceFibreL1K K h n := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold fullSpaceCorrK fullSpaceFibreL1K
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hnm_ex : ∃ m, n = 2 * m := by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩
    obtain ⟨m, rfl⟩ := hnm_ex
    let _ : Fintype (MonicDegK K (2 * m)) := fintypeMonicDegK K (2 * m)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : MonicDegK K (2 * m), ∏ i : Fin L, muK (F.1 + h i)) =
        ∑ F₁ : Polynomial.degreeLT K m, evenFibreSumK h m F₁.1 := by
      have heq := Fintype.sum_equiv (frobSplitEquivEvenK (K := K) m)
        (fun F => ∏ i : Fin L, muK (F.1 + h i))
        (fun p => ∏ i : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i))
        (fun F => by
          have hsp := (frobenius_split_exists_K F.1).symm
          exact Finset.prod_congr rfl (fun i _ => by
            simp only [frobSplitEquivEvenK, Equiv.coe_fn_mk]; conv_lhs => rw [← hsp]))
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m))]
    unfold evenFullSpaceFibreL1K
    have hpow : (qK K : ℝ) ^ (2 * m) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ m := by rw [two_mul, pow_add]
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (qK K : ℝ) ^ m) * ((∑ i : Polynomial.degreeLT K m, (|evenFibreSumK h m i.1| : ℝ)) / (qK K : ℝ) ^ m) =
        (∑ i : Polynomial.degreeLT K m, (|evenFibreSumK h m i.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ m) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _
  · rw [ite_eq_right hev]
    rw [Nat.not_even_iff_odd] at hev
    obtain ⟨m, rfl⟩ := hev
    let _ : Fintype (MonicDegK K (2 * m + 1)) := fintypeMonicDegK K (2 * m + 1)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : MonicDegK K (2 * m + 1), ∏ i : Fin L, muK (F.1 + h i)) =
        ∑ F₁ : MonicDegK K m, oddFibreSumK h m F₁.1 := by
      have heq := Fintype.sum_equiv (frobSplitEquivOddK (K := K) m)
        (fun F => ∏ i : Fin L, muK (F.1 + h i))
        (fun p => ∏ i : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i))
        (fun F => by
          have hsp := (frobenius_split_exists_K F.1).symm
          exact Finset.prod_congr rfl (fun i _ => by
            simp only [frobSplitEquivOddK, Equiv.coe_fn_mk]; conv_lhs => rw [← hsp]))
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m + 1))]
    unfold oddFullSpaceFibreL1K
    have hpow : (qK K : ℝ) ^ (2 * m + 1) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (qK K : ℝ) ^ m) * ((∑ i : MonicDegK K m, (|oddFibreSumK h m i.1| : ℝ)) / (qK K : ℝ) ^ (m + 1)) =
        (∑ i : MonicDegK K m, (|oddFibreSumK h m i.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1)) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _

/-- Exact decomposition of `evenFullSpaceFibreL1K h m` into `F₁ = 0` plus slices `(c : Kˣ, Kcod ∈ 1..m)`. -/
theorem evenFullSpaceFibreL1K_le_sum_slices {L : ℕ} (h : Fin L → K[X]) {m : ℕ} (_hm : 1 ≤ m) :
    evenFullSpaceFibreL1K h m ≤
      1 / (qK K : ℝ) ^ m + ∑ c : Kˣ, ∑ Kcod ∈ Finset.Icc 1 m, (1 / (qK K : ℝ)) ^ Kcod * sliceL1AvgK h c m Kcod := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold evenFullSpaceFibreL1K sliceL1AvgK
  set f : K[X] → ℝ := fun F₁ => (|evenFibreSumK h m F₁| : ℝ) / (qK K : ℝ) ^ m
  have hsplit : (∑ F₁ : Polynomial.degreeLT K m, f F₁.1) =
      f 0 + ∑ c : Kˣ, ∑ Kcod ∈ Finset.Icc 1 m,
        letI : Fintype (MonicDegK K (m - Kcod)) := fintypeMonicDegK K (m - Kcod)
        ∑ M : MonicDegK K (m - Kcod), f (Polynomial.C (c : K) * M.1) := by
    have h0 : (0 : Polynomial.degreeLT K m) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]; congr 1
    have hsig : (∑ c : Kˣ, ∑ Kcod ∈ Finset.Icc 1 m,
        letI : Fintype (MonicDegK K (m - Kcod)) := fintypeMonicDegK K (m - Kcod)
        ∑ M : MonicDegK K (m - Kcod), f (Polynomial.C (c : K) * M.1)) =
        ∑ p ∈ (Finset.univ ×ˢ Finset.Icc 1 m).sigma (fun ck : Kˣ × ℕ =>
          letI : Fintype (MonicDegK K (m - ck.2)) := fintypeMonicDegK K (m - ck.2)
          (Finset.univ : Finset (MonicDegK K (m - ck.2)))),
          f (Polynomial.C (p.1.1 : K) * p.2.1) := by
      rw [Finset.sum_sigma, Finset.sum_product]
    rw [hsig]; symm
    refine Finset.sum_bij (fun p hp => ⟨Polynomial.C (p.1.1 : K) * p.2.1, by
        have hK := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp).1).2
        exact mem_degreeLTK_of_natDegree_lt (by rw [Polynomial.natDegree_C_mul p.1.1.ne_zero, p.2.2.2]; omega)⟩)
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _
      exact Finset.mem_erase.mpr ⟨fun h0' =>
        mul_ne_zero (Polynomial.C_ne_zero.mpr p.1.1.ne_zero) p.2.2.1.ne_zero (congrArg Subtype.val h0'),
        Finset.mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hval : Polynomial.C (p₁.1.1 : K) * p₁.2.1 = Polynomial.C (p₂.1.1 : K) * p₂.2.1 := congrArg Subtype.val heq
      have hK1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).1).2
      have hK2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).1).2
      have hlc : (p₁.1.1 : K) = (p₂.1.1 : K) := by
        have h := congrArg Polynomial.leadingCoeff hval
        rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, p₁.2.2.1.leadingCoeff,
          p₂.2.2.1.leadingCoeff, mul_one, mul_one] at h
      have hceq : p₁.1.1 = p₂.1.1 := Units.ext hlc
      have hMeq : p₁.2.1 = p₂.2.1 := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr p₁.1.1.ne_zero) (hceq ▸ hval)
      have hKeq : p₁.1.2 = p₂.1.2 := by
        have hd : m - p₁.1.2 = m - p₂.1.2 := by rw [← p₁.2.2.2, ← p₂.2.2.2, hMeq]
        omega
      rcases p₁ with ⟨⟨c₁, k₁⟩, M₁⟩; rcases p₂ with ⟨⟨c₂, k₂⟩, M₂⟩
      dsimp only at hceq hKeq hMeq; subst hceq; subst hKeq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hMeq))
    · intro F₁ hF₁
      have hne0 : F₁.1 ≠ 0 := fun h0' => (Finset.mem_erase.mp hF₁).1 (Subtype.ext h0')
      have hlt : F₁.1.natDegree < m := natDegree_lt_of_mem_degreeLTK F₁.2 hne0
      set c : Kˣ := Units.mk0 F₁.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hne0)
      set Kcod := m - F₁.1.natDegree
      have hKmem : Kcod ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      set M : K[X] := Polynomial.C (c : K)⁻¹ * F₁.1
      have hMm : M.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne0)
      have hMd : M.natDegree = m - Kcod := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; dsimp only [Kcod]; omega
      let _ : Fintype (MonicDegK K (m - Kcod)) := fintypeMonicDegK K (m - Kcod)
      refine ⟨⟨(c, Kcod), ⟨M, hMm, hMd⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ c, hKmem⟩,
        Finset.mem_univ _⟩, Subtype.ext ?_⟩
      dsimp only [M]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  rw [hsplit, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl (fun c _ => ?_)))
  · exact (mul_le_mul_of_nonneg_left (abs_evenFibreSumK_div_le_one h m 0) (by positivity)).trans_eq (mul_one _)
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun Kcod hK => ?_)
    have hKm := Finset.mem_Icc.mp hK; dsimp only [f]
    rw [← mul_assoc]; congr 1
    rw [_root_.one_div_pow, _root_.one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hKm.2]

/-! ## §2. Even & Odd VdC Bridges via `AdmissibleSplitK` -/

/-- Even top-slice fibre bound for any leading unit `c : Kˣ` via `AdmissibleSplitK` on scaled shifts
`h_c i = C (c⁻¹ ^ 2) * h i` (`m_box = m - (2Kcod - 1)`). -/
theorem even_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    (c : Kˣ) {m Kcod j₀ : ℕ} (hK1 : 1 ≤ Kcod) (hKm : 2 * Kcod + 2 + shiftMaxDegK h ≤ m)
    {M : MonicDegK K (m - Kcod)} (hHK : shiftMaxDegK h + 1 ≤ m - Kcod)
    (S : AdmissibleSplitK (fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i) M.1 (m - (2 * Kcod - 1)) j₀) :
    (|evenFibreSumK h m (Polynomial.C (c : K) * M.1)| : ℝ) / (qK K : ℝ) ^ m ≤ splitVdCRhsK S := by
  let hc_fn : Fin L → K[X] := fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i
  have hcinv : (c : K)⁻¹ ≠ 0 := inv_ne_zero c.ne_zero
  have hcinv2 : (c : K)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hcinv
  have hinj_c : Function.Injective hc_fn := fun i j hij =>
    hinj (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcinv2) hij)
  have hsp_c : ∀ i : Fin L, split0K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split0K (h i) ∧
      split1K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split1K (h i) := fun i => by
    apply frobenius_split_unique_K
    rw [← frobenius_split_exists_K (hc_fn i), mul_pow, mul_pow, ← Polynomial.C_pow]
    dsimp only [hc_fn]
    conv_lhs => rw [frobenius_split_exists_K (h i)]
    ring
  have hmax_c : shiftMaxDegK hc_fn ≤ shiftMaxDegK h := by
    unfold shiftMaxDegK; refine Finset.sup_le (fun i _ => ?_)
    have h0 := (splitK_deg_le_shiftMaxDegK h i).1
    have h1 := (splitK_deg_le_shiftMaxDegK h i).2
    have hd0 : (split0K (hc_fn i)).natDegree ≤ (split0K (h i)).natDegree := by
      rw [(hsp_c i).1]; exact Polynomial.natDegree_C_mul_le _ _
    have hd1 : (split1K (hc_fn i)).natDegree ≤ (split1K (h i)).natDegree := by
      rw [(hsp_c i).2]; exact Polynomial.natDegree_C_mul_le _ _
    exact max_le (hd0.trans h0) (hd1.trans h1)
  have hM_pos : ∀ v ∈ fibreShiftsK hc_fn, (M.1 + v).Monic ∧ 1 ≤ (M.1 + v).natDegree ∧ (M.1 + v).natDegree = m - Kcod := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (hc_fn i)).natDegree < m - Kcod := by
      have := (splitK_deg_le_shiftMaxDegK hc_fn i).2; omega
    have hlt : (split1K (hc_fn i)).degree < M.1.degree := by
      rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hdeg : (M.1 + split1K (hc_fn i)).natDegree = m - Kcod := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hvd), M.2.2]
    exact ⟨M.2.1.add_of_left hlt, by omega, hdeg⟩
  have hsum_sc : evenFibreSumK h m (Polynomial.C (c : K) * M.1) =
      letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
      ∑ F₀ : MonicDegK K m, ∏ i : Fin L, muK ((Polynomial.C (c : K)⁻¹ * F₀.1) ^ 2 + Polynomial.X * M.1 ^ 2 + hc_fn i) := by
    unfold evenFibreSumK
    refine Finset.sum_congr rfl (fun F₀ _ => Finset.prod_congr rfl (fun i _ => ?_))
    rw [← muK_C_mul hcinv2 (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C (c : K) * M.1) ^ 2 + h i)]
    congr 1; dsimp only [hc_fn]
    have hcc : Polynomial.C ((c : K)⁻¹ ^ 2) * (Polynomial.C (c : K)) ^ 2 = 1 := by
      rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ c.ne_zero, one_pow, map_one]
    rw [Polynomial.C_pow] at hcc
    rw [mul_pow, mul_pow, Polynomial.C_pow]
    linear_combination (Polynomial.X * M.1 ^ 2) * hcc
  rw [hsum_sc, Int.cast_sum]
  refine abs_sum_monicDegK_le_subBox_avg_scaled (m := m) (Kcod := Kcod) hK1 (by omega) c.ne_zero
    (fun G => ∏ i : Fin L, muK (G ^ 2 + Polynomial.X * M.1 ^ 2 + hc_fn i))
    (splitVdCRhsK S) (fun F₀_base => ?_)
  set α := (m - (2 * Kcod - 1) + 1) / 2; set β := (m - (2 * Kcod - 1)) / 2
  have hαβ : α + β = m - (2 * Kcod - 1) := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  push_cast
  refine subBox_avg_le_splitVdCRhs_K hinj_c (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    (splitPairK (Polynomial.C (c : K)⁻¹ * F₀_base.1))
    (fun v _ => evenInfSignK F₀_base.1 (Polynomial.C (c : K) * (M.1 + v)))
    (fun v _ => abs_evenInfSignK _ _) (fun x hx v hv u hu => ?_) S
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  have hud : (split0K (hc_fn i)).natDegree ≤ shiftMaxDegK h := le_trans (splitK_deg_le_shiftMaxDegK hc_fn i).1 hmax_c
  rw [mem_subBoxK_iff] at hx
  set x₀ := splitPairK (Polynomial.C (c : K)⁻¹ * F₀_base.1)
  set δp : K[X] × K[X] := (x.1 + x₀.1, x.2 + x₀.2)
  have hδ0 : δp ∈ subBoxK α β 0 := by rw [mem_subBoxK_iff]; simpa [δp] using hx
  have hδmem : frobNormMapK δp ∈ Polynomial.degreeLT K (m - (2 * Kcod - 1)) := by
    have := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase δp).mp hδ0; rwa [hαβ] at this
  set δ' := Polynomial.C (c : K) * frobNormMapK δp + Polynomial.C (c : K) * split0K (hc_fn i)
  have hF0_eq : Polynomial.C (c : K)⁻¹ * (F₀_base.1 + δ') = frobNormMapK x + split0K (hc_fn i) := by
    have hx_eq : x = x₀ + δp := Prod.ext
      (by dsimp only [δp]; calc x.1 = x.1 + (x₀.1 + x₀.1) := by rw [add_self_polyK, add_zero]
        _ = x₀.1 + (x.1 + x₀.1) := by ring)
      (by dsimp only [δp]; calc x.2 = x.2 + (x₀.2 + x₀.2) := by rw [add_self_polyK, add_zero]
        _ = x₀.2 + (x.2 + x₀.2) := by ring)
    have hfx : frobNormMapK x = Polynomial.C (c : K)⁻¹ * F₀_base.1 + frobNormMapK δp := by
      conv_lhs => rw [hx_eq, frobNormMapK_add, frobNormMapK_splitPairK]
    rw [hfx]; dsimp only [δ']
    have hcc : Polynomial.C (c : K)⁻¹ * Polynomial.C (c : K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ c.ne_zero, map_one]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hcc, one_mul, one_mul, add_assoc]
  have hδ'_deg : δ'.natDegree ≤ m - 2 * Kcod := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    by_cases h0 : frobNormMapK δp = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have h1 := natDegree_lt_of_mem_degreeLTK hδmem h0; omega
  exact single_crt_split_of_sign_K (hM_pos v hv).1 _ _ (fun W hcop hW => by
    have hcop' : IsCoprime (F₀_base.1 + δ') (M.1 + v) := by
      have hsc : F₀_base.1 + δ' = Polynomial.C (c : K) * (frobNormMapK x + split0K (hc_fn i)) := by
        rw [← hF0_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
      rw [hsc]
      have hcopC : IsCoprime (Polynomial.C (c : K)) (M.1 + v) :=
        ⟨Polynomial.C (c : K)⁻¹, 0, by rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ c.ne_zero, map_one]⟩
      exact hcopC.mul_left hcop
    have hmu_eq : muK ((frobNormMapK x + split0K (hc_fn i)) ^ 2 + Polynomial.X * (M.1 + v) ^ 2) =
        muK ((F₀_base.1 + δ') ^ 2 + Polynomial.X * (Polynomial.C (c : K) * (M.1 + v)) ^ 2) := by
      rw [← muK_C_mul hcinv2 ((F₀_base.1 + δ') ^ 2 + Polynomial.X * (Polynomial.C (c : K) * (M.1 + v)) ^ 2)]
      congr 1; rw [← hF0_eq]
      have hcc : Polynomial.C ((c : K)⁻¹ ^ 2) * (Polynomial.C (c : K)) ^ 2 = 1 := by
        rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ c.ne_zero, one_pow, map_one]
      rw [mul_pow, mul_pow, ← Polynomial.C_pow]; linear_combination -(Polynomial.X * (M.1 + v) ^ 2) * hcc
    rw [hmu_eq]
    rw [← hF0_eq] at hW ⊢
    exact muK_frob_single_even F₀_base.2.1 F₀_base.2.2 c.ne_zero (hM_pos v hv).1 (hM_pos v hv).2.2 rfl
      (by have := (hM_pos v hv).2.2; omega) (by have := (hM_pos v hv).2.2; omega) hcop' hW)

/-- Odd full-space fibre bound via `AdmissibleSplitK` (`m_box = m + 1`). -/
theorem odd_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hmH : shiftMaxDegK h + 1 ≤ m) {F₁ : MonicDegK K m}
    (S : AdmissibleSplitK h F₁.1 (m + 1) j₀) :
    (|oddFibreSumK h m F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤ splitVdCRhsK S := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hM_pos : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := by have := (splitK_deg_le_shiftMaxDegK h i).2; omega
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hdeg : (F₁.1 + split1K (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]
    exact ⟨F₁.2.1.add_of_left hlt, by omega, hdeg⟩
  set α := (m + 1 + 1) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hsum_eq : oddFibreSumK h m F₁.1 =
      ∑ x ∈ subBoxK α β 0, ∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) := by
    unfold oddFibreSumK
    refine Finset.sum_bij (fun F₀ _ => splitPairK F₀.1) ?_ ?_ ?_ (fun F₀ _ => by rw [frobNormMapK_splitPairK])
    · intro F₀ _
      exact (mem_subBoxK_zero_iff_frobNormMapK_mem hcase _).mpr (by rw [hαβ, frobNormMapK_splitPairK]; exact F₀.2)
    · intro a _ b _ heq
      exact Subtype.ext (by rw [← frobNormMapK_splitPairK a.1, ← frobNormMapK_splitPairK b.1, heq])
    · intro x hx
      have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase x).mp hx; rw [hαβ] at hm'
      exact ⟨⟨frobNormMapK x, hm'⟩, Finset.mem_univ _, splitPairK_frobNormMapK x⟩
  rw [hsum_eq, div_le_iff₀ (by positivity)]
  dsimp only [α, β]; push_cast
  refine subBox_avg_le_splitVdCRhs_K hinj (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    0 (fun _ _ => oddInfSignK K m) (fun _ _ => abs_oddInfSignK m) (fun x hx v hv u hu => ?_) S
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  have hud : (split0K (h i)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h i).1
  have hfx_mem : frobNormMapK x ∈ Polynomial.degreeLT K (m + 1) := by
    have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase x).mp hx; rwa [hαβ] at hm'
  have hle_m : (frobNormMapK x + split0K (h i)).natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have := natDegree_lt_of_mem_degreeLTK hfx_mem h0; omega
  exact single_crt_split_of_sign_K (hM_pos v hv).1 _ _ (fun W hcop hW =>
    muK_frob_single_odd (by omega) hle_m (hM_pos v hv).1 (hM_pos v hv).2.2 hcop hW)

/-! ## §3. Unified Regime 0–4 `L¹` Bound over `K[X]` -/

private theorem regime3_L1_bound_K {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    {h : Fin L → K[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (hqj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hqmb14 : (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv_lt_d : ∀ v ∈ fibreShiftsK h, v.natDegree < d)
    (hM_mon : ∀ F₁ : MonicDegK K d, ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d)
    (avg : MonicDegK K d → ℝ)
    (hvdc : ∀ F₁ j, ∀ S : AdmissibleSplitK h F₁.1 m_box j, avg F₁ ≤ splitVdCRhsK S) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    let V := fibreShiftsK h
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
    let Ggeom : ℝ := (1 - (qK K : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let R3 := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
      (∀ v ∈ V, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
      (∀ v ∈ V, ∀ P ∈ irredSuppK (F₁.1 + v), P.natDegree < m_box) ∧
      (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ irredSuppK (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
      ∃ P ∈ largePrimesK h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree)
    (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ R3, avg F₁ ≤ Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  intro V Ctail C3fac Ggeom R3
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hC3_nn : 0 ≤ C3fac := by dsimp only [C3fac]; positivity
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt : (qK K : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg hqpos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hqgt1 (by positivity))
    linarith)
  have hpt3 : ∀ F₁ ∈ R3, avg F₁ ≤ Ctail / (m : ℝ) +
      ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
        if ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = m_box - r
        then C3fac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 := by
    intro F₁ hF₁
    obtain ⟨hn0, hn1, hn2, P₀, hP₀l, hP₀ge⟩ := (Finset.mem_filter.mp hF₁).2
    obtain ⟨Pstar, hPstar_mem, hPstar_max⟩ := Finset.exists_max_image (largePrimesK h F₁.1 j₀) Polynomial.natDegree ⟨P₀, hP₀l⟩
    have hPstar_ge : (m_box + 1) / 2 ≤ Pstar.natDegree := le_trans hP₀ge (hPstar_max P₀ hP₀l)
    obtain ⟨vstar, hvstar, hPstar_v⟩ := Finset.mem_biUnion.mp hPstar_mem
    have hPstar_sf : Pstar ∈ irredSuppK (F₁.1 + vstar) := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPstar_v).1).1
    have hPstar_lt : Pstar.natDegree < m_box := hn1 vstar hvstar Pstar hPstar_sf
    have hrest_cap : ∀ P ∈ largePrimesK h F₁.1 j₀ \ {Pstar}, P.natDegree + j₀ ≤ m_box := fun P hP => by
      by_contra hgt; push Not at hgt
      obtain ⟨hPl, hPne⟩ := Finset.mem_sdiff.mp hP
      have hPne' : P ≠ Pstar := fun hEq => hPne (Finset.mem_singleton.mpr hEq)
      obtain ⟨vP, hvP, hPm⟩ := Finset.mem_biUnion.mp hPl
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have hPstar_big : m_box - j₀ ≤ Pstar.natDegree := by have := hPstar_max P hPl; omega
      by_cases hveq : vP = vstar
      · subst hveq
        have hPr1 := prime_of_mem_irredSuppK hPsf; have hPm1 := monic_of_mem_irredSuppK hPsf
        have hPr2 := prime_of_mem_irredSuppK hPstar_sf; have hPm2 := monic_of_mem_irredSuppK hPstar_sf
        have hcpr : IsCoprime P Pstar := hPr1.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
          hPne' (monic_prime_dvd_prime_eq hPm1 hPm2 hPr1 hPr2 hd))
        have hM0 := (hM_mon F₁ vP hvP).1.ne_zero
        have hdvd : P * Pstar ∣ F₁.1 + vP := hcpr.mul_dvd ((mem_irredSuppK_iff hM0).mp hPsf).2.2
          ((mem_irredSuppK_iff hM0).mp hPstar_sf).2.2
        have hle := Polynomial.natDegree_le_of_dvd hdvd hM0
        rw [Polynomial.natDegree_mul hPr1.ne_zero hPr2.ne_zero, (hM_mon F₁ vP hvP).2] at hle
        have h2K : 20 * K_eff ≤ m := by nlinarith
        have h3j0 : 3 * j₀ ≤ m_box / 4 := by nlinarith
        omega
      · exact hn2 vP hvP vstar hvstar hveq ⟨⟨P, hPsf, by omega⟩, ⟨Pstar, hPstar_sf, hPstar_big⟩⟩
    let S := buildSplitOfTargetK h (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
      (by omega) (T := {Pstar}) (Finset.singleton_subset_iff.mpr hPstar_mem)
      (by simp [hPstar_ge]) (by simp [hPstar_lt]) (by simp; omega) hrest_cap
    have hpack := greedyBinPackK_largePrimes_bounds hL hKm hmb hdm hgap hj0_cap h F₁ (hM_mon F₁) {Pstar}
    have hQ1 : (irredSuppK S.Qstar).card = 1 := by
      change (irredSuppK (∏ P ∈ ({Pstar} : Finset _), P)).card = 1
      rw [irredSuppK_prod_monic_primes {Pstar} (fun P hP => by
        rw [Finset.mem_singleton.mp hP]; exact ⟨monic_of_mem_irredSuppK hPstar_sf, prime_of_mem_irredSuppK hPstar_sf⟩),
        Finset.card_singleton]
    have hQdeg : S.Qstar.natDegree = Pstar.natDegree := by change (∏ P ∈ ({Pstar} : Finset _), P).natDegree = _; simp
    have hRp := smallBadModK_props h (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
    have hv := (hvdc F₁ j₀ S).trans (splitVdCRhsK_le_of_params hL (by omega) S hpack.1 hpack.2
      (by omega) (by change m_box / 14 ≤ m_box - 2 * (smallBadModK h F₁.1 j₀).natDegree; omega) hqj0 hqmb14)
    set r := m_box - Pstar.natDegree
    have hC1 : 1 ≤ C3fac := by dsimp only [C3fac]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 2) * (L : ℝ) by positivity]
    have hBs_len : S.Bs.length ≤ 2 * L := hpack.1
    have hpow_le : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (irredSuppK S.Qstar).card) *
        (qK K : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤
        C3fac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
      rw [hQ1, pow_one, hQdeg, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_intCast, ← Real.rpow_mul hqpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hqgt1.le ?_
      push_cast; rw [neg_mul, neg_div, neg_le_neg_iff, mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show 3 * S.Bs.length + 2 ≤ 6 * L + 2 by omega))
    have h1 := Finset.single_le_sum (f := fun r' =>
        if ∃ P ∈ irredSuppK (F₁.1 + vstar), P.natDegree = m_box - r'
        then C3fac * (qK K : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity)
      (show r ∈ Finset.Icc 1 (m_box / 2) from Finset.mem_Icc.mpr ⟨by dsimp only [r]; omega, by dsimp only [r]; omega⟩)
    rw [ite_eq_left ⟨Pstar, hPstar_sf, by dsimp only [r]; omega⟩] at h1
    have h2 := h1.trans (Finset.single_le_sum (f := fun v =>
        ∑ r' ∈ Finset.Icc 1 (m_box / 2),
          if ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = m_box - r'
          then C3fac * (qK K : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) hvstar)
    linarith
  calc _ ≤ (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ R3, (Ctail / (m : ℝ) +
          ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
            if ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = m_box - r
            then C3fac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt3) (by positivity)
    _ ≤ Ctail / (m : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
          ((((Finset.univ : Finset (MonicDegK K d)).filter
            (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = m_box - r)).card : ℝ) / (qK K : ℝ) ^ d) *
          (C3fac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hle1 : (1 / (qK K : ℝ) ^ d) * (R3.card : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by positivity)]
            have := Finset.card_le_univ R3; rw [card_monicDegK] at this; exact_mod_cast this
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ R3, _
              ≤ (1 / (qK K : ℝ) ^ d) * ∑ F₁ : MonicDegK K d, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R3)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun v _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                  ← mul_assoc, one_div_mul_eq_div]
    _ ≤ Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
        refine add_le_add le_rfl ?_
        calc ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2), _
            ≤ ∑ _v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
                (5 / (m : ℝ)) * (C3fac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) :=
              Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun r hr => by
                have hrm := Finset.mem_Icc.mp hr
                have hmr_pos : (0 : ℝ) < ((m_box - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box - r)
                refine mul_le_mul_of_nonneg_right ((card_monicDegK_exists_prime_deg_le (hv_lt_d v hv) (by omega) (by omega)).trans ?_) (by positivity)
                rw [div_le_div_iff₀ hmr_pos hm_pos, one_mul]; exact_mod_cast (by omega : m ≤ 5 * (m_box - r))))
          _ ≤ (V.card : ℝ) * ((5 / (m : ℝ)) * C3fac * Ggeom) := (Finset.sum_le_sum (fun _ _ => by
              simp_rw [← mul_assoc, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (geom_sum_rpow_q_le K (6 * L + 2) (m_box / 2)) (by positivity))).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (L : ℝ) * ((5 / (m : ℝ)) * C3fac * Ggeom) := mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShiftsK_card_le h) (by positivity)
          _ = _ := by ring

private theorem regime4_S1_sum_ge_K {L m d m_box j₀ hstar D₀ : ℕ}
    {h : Fin L → K[X]} {v₀ : K[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    {F₁ : MonicDegK K d}
    (hM_mon : (F₁.1 + v₀).Monic ∧ (F₁.1 + v₀).natDegree = d)
    (hsqf : (sqfullPartK (F₁.1 + v₀)).natDegree ≤ hstar)
    (hsm : (j0SmoothSqfK j₀ (F₁.1 + v₀)).natDegree ≤ D₀) :
    (m_box + 1) / 2 ≤ ∑ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v₀))).filter
      (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h)), P.natDegree := by
  set Ssf := irredSuppK (sqfreePartK (F₁.1 + v₀))
  set S₁ := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h))
  have htot : d = (sqfullPartK (F₁.1 + v₀)).natDegree + ∑ P ∈ Ssf, P.natDegree := by
    have h1 := monic_eq_sqfreePartK_mul_sqfullPartK hM_mon.1
    have h2 : (F₁.1 + v₀).natDegree = (sqfreePartK (F₁.1 + v₀)).natDegree + (sqfullPartK (F₁.1 + v₀)).natDegree := by
      conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
    have h3 : (sqfreePartK (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      rw [sqfreePartK_eq_prod_irredSuppK]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
    rw [hM_mon.2] at h2; omega
  have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPolyK h), P.natDegree) ≤ (badShiftPolyK h).natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
      (S := Ssf.filter (fun P => P ∣ badShiftPolyK h))
      (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1) (badShiftPolyK h)).mpr
      (fun _ hP => (Finset.mem_filter.mp hP).2)) (badShiftPolyK_ne_zero h)
    rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
  have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) ≤ D₀ := by
    have hdeg : (j0SmoothSqfK j₀ (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
      unfold j0SmoothSqfK
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    rw [← hdeg]; exact hsm
  have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪ Ssf.filter (fun P => P ∣ badShiftPolyK h) := fun P hP => by
    by_cases h1 : P.natDegree ≤ j₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
    · by_cases h2 : P ∣ badShiftPolyK h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
  have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPolyK h), P.natDegree) := by
    have hun : ∀ A B : Finset K[X], (∑ P ∈ A ∪ B, P.natDegree) ≤ (∑ P ∈ A, P.natDegree) + ∑ P ∈ B, P.natDegree :=
      fun A B => by have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := Polynomial.natDegree); omega
    exact (Finset.sum_le_sum_of_subset hcov).trans ((hun _ _).trans (Nat.add_le_add_right (hun _ _) _))
  have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
  have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega)
  omega

private theorem regime4a_main_term_le_K {L m m_box j₀ tcard tdeg Bs_len : ℕ}
    (hL : 1 ≤ L) (hm1 : 1 ≤ m) (hBs_len : Bs_len ≤ 2 * L)
    (hj0_ge : 12 * (6 * L + 4 + L) ≤ j₀) (hω_le : tcard * j₀ ≤ m_box)
    (hTU : tdeg ≤ 5 * m_box / 6 + 1) (hm_box : 18 ≤ m_box)
    (hqmb14 : (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ))) :
    ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ tcard) *
        (qK K : ℝ) ^ (-((m_box - tdeg : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * Bs_len + 2) : ℕ) : ℝ)) ≤
      4 / (m : ℝ) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
  have hpow1 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ tcard ≤ (qK K : ℝ) ^ ((6 * L + 2 + L) * tcard) := by
    have h1 : (2 : ℝ) ^ (6 * L + 2) * (L : ℝ) ≤ (qK K : ℝ) ^ (6 * L + 2 + L) := by
      calc (2 : ℝ) ^ (6 * L + 2) * (L : ℝ) ≤ (2 : ℝ) ^ (6 * L + 2) * (2 : ℝ) ^ L :=
            mul_le_mul_of_nonneg_left h2L (by positivity)
        _ = (2 : ℝ) ^ (6 * L + 2 + L) := (pow_add _ _ _).symm
        _ ≤ (qK K : ℝ) ^ (6 * L + 2 + L) := pow_le_pow_left₀ (by norm_num) h2q _
    exact (pow_le_pow_left₀ (by positivity) h1 _).trans_eq (pow_mul _ _ _).symm
  have h12 : (6 * L + 2 + L) * tcard + m_box / 14 ≤ m_box - tdeg := by
    have : 12 * ((6 * L + 2 + L) * tcard) ≤ m_box := by nlinarith
    omega
  have hprod_le : (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ tcard) *
      (qK K : ℝ) ^ (-((m_box - tdeg : ℕ) : ℤ)) ≤ 2 * (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) := by
    have h1_le : (1 : ℝ) ≤ (qK K : ℝ) ^ ((6 * L + 2 + L) * tcard) := one_le_pow₀ hqge1
    have h12I : ((((6 * L + 2 + L) * tcard : ℕ) : ℤ) - ((m_box - tdeg : ℕ) : ℤ)) ≤ -((m_box / 14 : ℕ) : ℤ) := by omega
    calc _ ≤ (2 * (qK K : ℝ) ^ ((6 * L + 2 + L) * tcard)) * (qK K : ℝ) ^ (-((m_box - tdeg : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (qK K : ℝ) ^ ((((6 * L + 2 + L) * tcard : ℕ) : ℤ) - ((m_box - tdeg : ℕ) : ℤ)) := by
          rw [mul_assoc, ← zpow_natCast (qK K : ℝ), ← zpow_add₀ hqpos.ne', ← sub_eq_add_neg]
      _ ≤ 2 * (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left (by
          rw [← Real.rpow_intCast, ← Real.rpow_intCast]
          exact Real.rpow_le_rpow_of_exponent_le hqge1 (by exact_mod_cast h12I)) (by norm_num)
  have h2m : (2 : ℝ) * (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)) ≤
      2 * (m : ℝ) ^ (-((2 ^ (3 * Bs_len + 2) : ℕ) : ℤ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    have hEge : 2 ^ (3 * Bs_len + 2) ≤ 2 ^ (6 * L + 3) + 8 :=
      (Nat.pow_le_pow_right (by norm_num) (show 3 * Bs_len + 2 ≤ 6 * L + 3 by omega)).trans (by omega)
    have hEgeR : ((2 ^ (3 * Bs_len + 2) : ℕ) : ℝ) ≤ ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ) := by exact_mod_cast hEge
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by push_cast at hEgeR ⊢; linarith)
  calc _ ≤ (2 * (m : ℝ) ^ (-((2 ^ (3 * Bs_len + 2) : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * Bs_len + 2) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (hprod_le.trans ((mul_le_mul_of_nonneg_left hqmb14 (by norm_num)).trans h2m)) (by positivity)
    _ = (2 : ℝ) ^ (1 / ((2 ^ (3 * Bs_len + 2) : ℕ) : ℝ)) * (1 / (m : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
        congr 1; rw [Int.cast_neg, Int.cast_natCast,
          show -((2 ^ (3 * Bs_len + 2) : ℕ) : ℝ) * (1 / ((2 ^ (3 * Bs_len + 2) : ℕ) : ℝ)) = -1 by field_simp,
          Real.rpow_neg_one, one_div]
    _ ≤ 4 / (m : ℝ) := by
        have h21 : (2 : ℝ) ^ (1 / ((2 ^ (3 * Bs_len + 2) : ℕ) : ℝ)) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀
            (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)
        rw [show (4 : ℝ) / (m : ℝ) = 4 * (1 / (m : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private theorem regime4_pt_bound_K {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    {h : Fin L → K[X]} {v₀ : K[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_ge : 12 * (6 * L + 4 + L) ≤ j₀)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (hqj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hqmb14 : (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv₀ : v₀ ∈ fibreShiftsK h)
    {F₁ : MonicDegK K d}
    (hM_mon : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d)
    (hn0 : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree ≤ D₀)
    (hn4bi : ¬ (∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
      P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree))
    (hall_lt : ∀ P ∈ largePrimesK h F₁.1 j₀, P.natDegree < (m_box + 1) / 2)
    (avg : MonicDegK K d → ℝ)
    (hvdc : ∀ F₁ j, ∀ S : AdmissibleSplitK h F₁.1 m_box j, avg F₁ ≤ splitVdCRhsK S) :
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    avg F₁ ≤ (Ctail + 4) / (m : ℝ) +
      ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
        if ∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
        then C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 := by
  intro Ctail C4bfac
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith
  have hRp := smallBadModK_props h (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
  set S₁ := (irredSuppK (sqfreePartK (F₁.1 + v₀))).filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h))
  have hS1_sub : S₁ ⊆ largePrimesK h F₁.1 j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  have hS1_sum : (m_box + 1) / 2 ≤ ∑ P ∈ S₁, P.natDegree :=
    regime4_S1_sum_ge_K hL hm100 hmb hmd hR_sum (hM_mon v₀ hv₀) (hn0 v₀ hv₀).1 (hn0 v₀ hv₀).2
  have h3j0 : 3 * j₀ ≤ m_box / 4 := by nlinarith
  by_cases h4a : (S₁.filter (fun P => m_box / 3 < P.natDegree)).card ≤ 1
  · obtain ⟨T, hTS1, hTL, hTU⟩ := exists_divisor_in_window_K (by omega) hS1_sum
      (fun P hP => le_of_lt (hall_lt P (hS1_sub hP))) h4a
    let S := buildSplitOfTargetK h (m_box := m_box) (j₀ := j₀) (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1)
      (fun v hv => (hn0 v hv).2) (by omega) (T := T) (hTS1.trans hS1_sub) hTL (by omega) (by omega)
      (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; omega)
    have hpack := greedyBinPackK_largePrimes_bounds hL hKm hmb hdm hgap hj0_cap h F₁ hM_mon T
    have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree := Polynomial.natDegree_prod_of_monic T _ (fun P hP => by
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hS1_sub (hTS1 hP))
      exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1)
    have hQirred : irredSuppK S.Qstar = T :=
      irredSuppK_prod_monic_primes T (fun P hP => by
        obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hS1_sub (hTS1 hP))
        exact ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1,
          prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1⟩)
    have hω_le : T.card * j₀ ≤ m_box := by
      calc T.card * j₀ = ∑ _P ∈ T, j₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => by have := (Finset.mem_filter.mp (hTS1 hP)).2.1; omega)
        _ ≤ m_box := by omega
    have hv := (hvdc F₁ j₀ S).trans (splitVdCRhsK_le_of_params hL (by omega) S hpack.1 hpack.2
      (by rw [hQirred]; have : T.card * 2 ≤ T.card * j₀ := Nat.mul_le_mul_left T.card (by omega); omega)
      (by change m_box / 14 ≤ m_box - 2 * (smallBadModK h F₁.1 j₀).natDegree; omega) hqj0 hqmb14)
    have hmain_le : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (irredSuppK S.Qstar).card) *
        (qK K : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤ 4 / (m : ℝ) := by
      rw [hQirred, hQdeg]
      exact regime4a_main_term_le_K hL (by omega) hpack.1 hj0_ge hω_le hTU (by omega) hqmb14
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
        if ∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
        then C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    rw [add_div]; linarith
  · push Not at h4a
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp h4a
    have hP1m := Finset.mem_filter.mp hP₁; have hP2m := Finset.mem_filter.mp hP₂
    have hP1sf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hP1m.1).1).1
    have hP2sf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hP2m.1).1).1
    have hsum_lt : P₁.natDegree + P₂.natDegree < m_box := by
      by_contra hge; push Not at hge; exact hn4bi ⟨P₁, hP1sf, P₂, hP2sf, hne, by omega, by omega, hge⟩
    let S := buildSplitOfTargetK h (m_box := m_box) (j₀ := j₀) (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1)
      (fun v hv => (hn0 v hv).2) (by omega) (T := {P₁, P₂})
      (fun P hP => (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ hS1_sub hP1m.1) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hS1_sub hP2m.1))
      (by rw [Finset.sum_pair hne]; omega) (by rw [Finset.sum_pair hne]; exact hsum_lt)
      (by rw [Finset.sum_pair hne]; omega) (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; omega)
    have hpack := greedyBinPackK_largePrimes_bounds hL hKm hmb hdm hgap hj0_cap h F₁ hM_mon {P₁, P₂}
    have hP1p := prime_of_mem_irredSuppK hP1sf; have hP1mon := monic_of_mem_irredSuppK hP1sf
    have hP2p := prime_of_mem_irredSuppK hP2sf; have hP2mon := monic_of_mem_irredSuppK hP2sf
    have hQdeg : S.Qstar.natDegree = P₁.natDegree + P₂.natDegree := by
      change (∏ P ∈ ({P₁, P₂} : Finset _), P).natDegree = _
      rw [Finset.prod_pair hne, Polynomial.natDegree_mul hP1p.ne_zero hP2p.ne_zero]
    have hQ2 : (irredSuppK S.Qstar).card = 2 := by
      change (irredSuppK (∏ P ∈ ({P₁, P₂} : Finset _), P)).card = 2
      rw [irredSuppK_prod_monic_primes {P₁, P₂} (fun P hP =>
        (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ ⟨hP1mon, hP1p⟩)
          (fun h2 => (Finset.mem_singleton.mp h2) ▸ ⟨hP2mon, hP2p⟩)), Finset.card_pair hne]
    have hv := (hvdc F₁ j₀ S).trans (splitVdCRhsK_le_of_params hL (by omega) S hpack.1 hpack.2
      (by omega) (by change m_box / 14 ≤ m_box - 2 * (smallBadModK h F₁.1 j₀).natDegree; omega) hqj0 hqmb14)
    set r := m_box - (P₁.natDegree + P₂.natDegree)
    have hC1 : 1 ≤ C4bfac := by dsimp only [C4bfac]; linarith [sq_nonneg ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ))]
    have hBs_len : S.Bs.length ≤ 2 * L := hpack.1
    have hmain : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (irredSuppK S.Qstar).card) *
        (qK K : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤
        C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
      rw [hQ2, hQdeg, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_intCast, ← Real.rpow_mul hqpos.le]
      refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
      push_cast; rw [neg_mul, neg_div, neg_le_neg_iff, mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show 3 * S.Bs.length + 2 ≤ 6 * L + 2 by omega))
    have hterm1 := Finset.single_le_sum (f := fun p₁ =>
        if ∃ Q₁ ∈ irredSuppK (F₁.1 + v₀), ∃ Q₂ ∈ irredSuppK (F₁.1 + v₀),
            Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = m_box - r - p₁
        then C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity)
      (show P₁.natDegree ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3) from Finset.mem_Icc.mpr ⟨by omega, by dsimp only [r]; omega⟩)
    rw [ite_eq_left ⟨P₁, hP1sf, P₂, hP2sf, hne, rfl, by dsimp only [r]; omega⟩] at hterm1
    have hterm2 := hterm1.trans (Finset.single_le_sum (f := fun r' =>
        ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r' - m_box / 3),
          if ∃ Q₁ ∈ irredSuppK (F₁.1 + v₀), ∃ Q₂ ∈ irredSuppK (F₁.1 + v₀),
              Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = m_box - r' - p₁
          then C4bfac * (qK K : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      (show r ∈ Finset.Icc 1 (m_box / 2) from Finset.mem_Icc.mpr ⟨by dsimp only [r]; omega, by dsimp only [r]; omega⟩))
    rw [add_div]; linarith [show (0 : ℝ) ≤ 4 / (m : ℝ) by positivity]

private theorem regime4_L1_bound_K {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    {h : Fin L → K[X]} {v₀ : K[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_ge : 12 * (6 * L + 4 + L) ≤ j₀)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (hqj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hqmb14 : (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv₀ : v₀ ∈ fibreShiftsK h) (hv0_lt : v₀.natDegree < d)
    (hM_mon : ∀ F₁ : MonicDegK K d, ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d)
    (avg : MonicDegK K d → ℝ)
    (hvdc : ∀ F₁ j, ∀ S : AdmissibleSplitK h F₁.1 m_box j, avg F₁ ≤ splitVdCRhsK S) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    let V := fibreShiftsK h
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (qK K : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let R4 := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
      (∀ v ∈ V, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
      ¬ (∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
        P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
      ∀ P ∈ largePrimesK h F₁.1 j₀, P.natDegree < (m_box + 1) / 2)
    (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁ ≤ (Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  intro V Ctail C4bfac Ggeom R4
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hmb3_pos : (0 : ℝ) < ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box / 3)
  calc _ ≤ (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ R4, ((Ctail + 4) / (m : ℝ) +
          ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
            if ∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
                P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
            then C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ hF₁ => by
          obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hF₁).2
          exact regime4_pt_bound_K hL hm100 hKm hmb hmd hdm hgap hj0_ge hR_sum hj0_cap hqj0 hqmb14 hv₀
            (hM_mon F₁) h1 h2 h3 avg hvdc)) (by positivity)
    _ ≤ (Ctail + 4) / (m : ℝ) + ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
          ((((Finset.univ : Finset (MonicDegK K d)).filter
            (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
              P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁)).card : ℝ) / (qK K : ℝ) ^ d) *
          (C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hle1 : (1 / (qK K : ℝ) ^ d) * (R4.card : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by positivity)]
            have := Finset.card_le_univ R4; rw [card_monicDegK] at this; exact_mod_cast this
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ R4, _
              ≤ (1 / (qK K : ℝ) ^ d) * ∑ F₁ : MonicDegK K d, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R4)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun p₁ _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                  ← mul_assoc, one_div_mul_eq_div]
    _ ≤ (Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ) := by
        refine add_le_add le_rfl ?_
        have hinner : ∀ r ∈ Finset.Icc 1 (m_box / 2),
            (∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
              ((((Finset.univ : Finset (MonicDegK K d)).filter
                (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
                  P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁)).card : ℝ) / (qK K : ℝ) ^ d) *
              (C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))) ≤
            (26 / (m : ℝ)) * (C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := fun r hr => by
          have hrm := Finset.mem_Icc.mp hr; rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3), _
              ≤ ∑ _p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3), 1 / ((m_box / 3 : ℕ) : ℝ) ^ 2 :=
                Finset.sum_le_sum (fun p₁ hp₁ => by
                  have hm1 := Finset.mem_Icc.mp hp₁
                  refine (card_monicDegK_exists_two_primes_deg_le hv0_lt (by omega) (by omega) (by omega)).trans ?_
                  rw [sq]; exact one_div_le_one_div_of_le (mul_pos hmb3_pos hmb3_pos)
                    (mul_le_mul (by exact_mod_cast hm1.1) (by exact_mod_cast (by omega : m_box / 3 ≤ m_box - r - p₁)) (by positivity) (by positivity)))
            _ = (((Finset.Icc (m_box / 3) (m_box - r - m_box / 3)).card : ℕ) : ℝ) / ((m_box / 3 : ℕ) : ℝ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 26 / (m : ℝ) := by
                rw [div_le_div_iff₀ (pow_pos hmb3_pos 2) hm_pos]
                have hcard_le : ((Finset.Icc (m_box / 3) (m_box - r - m_box / 3)).card : ℝ) ≤ (m_box : ℝ) := by
                  rw [Nat.card_Icc]; exact_mod_cast (by omega : m_box - r - m_box / 3 + 1 - m_box / 3 ≤ m_box)
                have hmb3 : (m_box : ℝ) ≤ 4 * ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : m_box ≤ 4 * (m_box / 3))
                have hm7 : (m : ℝ) ≤ 25 * ((m_box / 3 : ℕ) : ℝ) / 4 := by
                  have : (4 : ℝ) * (m : ℝ) ≤ 25 * ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 * m ≤ 25 * (m_box / 3))
                  linarith
                nlinarith [show (0 : ℝ) ≤ ((m_box / 3 : ℕ) : ℝ) by positivity]
        calc _ ≤ ∑ r ∈ Finset.Icc 1 (m_box / 2), (26 / (m : ℝ)) * (C4bfac * (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) :=
              Finset.sum_le_sum hinner
          _ = (26 / (m : ℝ)) * C4bfac * ∑ r ∈ Finset.Icc 1 (m_box / 2), (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
              simp_rw [← mul_assoc, ← Finset.mul_sum]
          _ ≤ (26 / (m : ℝ)) * C4bfac * Ggeom := mul_le_mul_of_nonneg_left (geom_sum_rpow_q_le K (6 * L + 2) (m_box / 2)) (by positivity)
          _ = _ := by ring

private theorem sum_avg_le_six_regimes_K {d : ℕ}
    (U0 U1 U2 U4bi R3 R4 : Finset (MonicDegK K d)) (avg : MonicDegK K d → ℝ)
    (havg1 : ∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1)
    (hcov : ∀ F₁, F₁ ∈ U0 ∨ F₁ ∈ U1 ∨ F₁ ∈ U2 ∨ F₁ ∈ U4bi ∨ F₁ ∈ R3 ∨ F₁ ∈ R4) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (1 / (qK K : ℝ) ^ d) * ∑ F₁ : MonicDegK K d, avg F₁ ≤
      (U0.card : ℝ) / (qK K : ℝ) ^ d + (U1.card : ℝ) / (qK K : ℝ) ^ d + (U2.card : ℝ) / (qK K : ℝ) ^ d +
      (U4bi.card : ℝ) / (qK K : ℝ) ^ d + (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ R3, avg F₁ +
      (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁ := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hpt : ∀ F₁ : MonicDegK K d, avg F₁ ≤
      (if F₁ ∈ U0 then 1 else 0) + (if F₁ ∈ U1 then 1 else 0) + (if F₁ ∈ U2 then 1 else 0) +
      (if F₁ ∈ U4bi then 1 else 0) + (if F₁ ∈ R3 then avg F₁ else 0) + (if F₁ ∈ R4 then avg F₁ else 0) := fun F₁ => by
    have hnn := (havg1 F₁).1; have hle1 := (havg1 F₁).2
    have h0n : (0 : ℝ) ≤ if F₁ ∈ U0 then 1 else 0 := by split_ifs <;> norm_num
    have h1n : (0 : ℝ) ≤ if F₁ ∈ U1 then 1 else 0 := by split_ifs <;> norm_num
    have h2n : (0 : ℝ) ≤ if F₁ ∈ U2 then 1 else 0 := by split_ifs <;> norm_num
    have h4n : (0 : ℝ) ≤ if F₁ ∈ U4bi then 1 else 0 := by split_ifs <;> norm_num
    have hr3n : (0 : ℝ) ≤ if F₁ ∈ R3 then avg F₁ else 0 := by split_ifs <;> linarith
    have hr4n : (0 : ℝ) ≤ if F₁ ∈ R4 then avg F₁ else 0 := by split_ifs <;> linarith
    rcases hcov F₁ with h | h | h | h | h | h <;> (rw [ite_eq_left h]; linarith)
  have hsum_ite_one : ∀ U : Finset (MonicDegK K d),
      (1 / (qK K : ℝ) ^ d) * (∑ F₁ : MonicDegK K d, if F₁ ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) / (qK K : ℝ) ^ d := fun U => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, one_div_mul_eq_div]
  have hsum_ite_avg : ∀ U : Finset (MonicDegK K d),
      (1 / (qK K : ℝ) ^ d) * (∑ F₁ : MonicDegK K d, if F₁ ∈ U then avg F₁ else 0) =
      (1 / (qK K : ℝ) ^ d) * ∑ F₁ ∈ U, avg F₁ := fun U => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc (1 / (qK K : ℝ) ^ d) * ∑ F₁ : MonicDegK K d, avg F₁
      ≤ (1 / (qK K : ℝ) ^ d) * ∑ F₁ : MonicDegK K d,
          ((if F₁ ∈ U0 then 1 else 0) + (if F₁ ∈ U1 then 1 else 0) + (if F₁ ∈ U2 then 1 else 0) +
           (if F₁ ∈ U4bi then 1 else 0) + (if F₁ ∈ R3 then avg F₁ else 0) + (if F₁ ∈ R4 then avg F₁ else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hpt F₁)) (by positivity)
    _ = _ := by simp only [Finset.sum_add_distrib, mul_add, hsum_ite_one, hsum_ite_avg]

private theorem unified_regime_large_m_K {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    {h : Fin L → K[X]}
    (hL : 1 ≤ L) (hK1 : 1 ≤ K_eff) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_ge : 12 * (6 * L + 4 + L) ≤ j₀)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4) (hj0_sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ))
    (hqj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk0 : (qK K : ℝ) ^ (-(1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) * (D₀ : ℝ)) *
      Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    (hqmb14 : (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv_lt_d : ∀ v ∈ fibreShiftsK h, v.natDegree < d)
    (avg : MonicDegK K d → ℝ)
    (havg1 : ∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1)
    (hvdc : ∀ F₁ j, ∀ S : AdmissibleSplitK h F₁.1 m_box j, avg F₁ ≤ splitVdCRhsK S) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    let V := fibreShiftsK h
    let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      256 * Real.exp 3 * (qK K : ℝ) ^ ((p.1 + p.2).natDegree + 1) *
        (qK K : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSqK (p.1 + p.2)
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let Ggeom : ℝ := (1 - (qK K : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    (1 / (qK K : ℝ) ^ d) * ∑ F₁ : MonicDegK K d, avg F₁ ≤
      (L : ℝ) * (Csqf + 1) / (m : ℝ) + 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) +
      2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) + 72 * (K_eff : ℝ) / (m : ℝ) +
      (Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ)) +
      ((Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ)) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  intro V Csqf Creg2 Ctail Ggeom C3fac C4bfac
  have hM_mon : ∀ F₁ : MonicDegK K d, ∀ v ∈ V, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d := fun F₁ v hv => by
    have hvd := hv_lt_d v hv
    have hlt : v.degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
  obtain ⟨hD0, hD1, hD2, hD4bi⟩ := regime012_4bi_density_bounds_K hL hK1 hm100 hKm hmb hmd hdm hgap
    hj0_cap hj0_sq hqhst hrk0 hv_lt_d hv₀
  have hR3 := regime3_L1_bound_K hL hm100 hKm hmb hmd hdm hgap hR_sum hj0_cap hqj0 hqmb14 hv_lt_d hM_mon avg hvdc
  have hR4 := regime4_L1_bound_K hL hm100 hKm hmb hmd hdm hgap hj0_ge hR_sum hj0_cap hqj0 hqmb14 hv₀
    (hv_lt_d v₀ hv₀) hM_mon avg hvdc
  set U0 := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
    ∃ v ∈ V, hstar < (sqfullPartK (F₁.1 + v)).natDegree ∨ D₀ < (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree)
  set U1 := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
    ∃ v ∈ V, ∃ P ∈ irredSuppK (F₁.1 + v), m_box ≤ P.natDegree)
  set U2 := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
    ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
      (∃ P₁ ∈ irredSuppK (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))
  set U4bi := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
    ∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
      P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree)
  set R3 := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
    (∀ v ∈ V, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
    (∀ v ∈ V, ∀ P ∈ irredSuppK (F₁.1 + v), P.natDegree < m_box) ∧
    (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ irredSuppK (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
    ∃ P ∈ largePrimesK h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree)
  set R4 := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
    (∀ v ∈ V, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
    ¬ (∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
      P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
    ∀ P ∈ largePrimesK h F₁.1 j₀, P.natDegree < (m_box + 1) / 2)
  have hcov : ∀ F₁ : MonicDegK K d,
      F₁ ∈ U0 ∨ F₁ ∈ U1 ∨ F₁ ∈ U2 ∨ F₁ ∈ U4bi ∨ F₁ ∈ R3 ∨ F₁ ∈ R4 := fun F₁ => by
    by_cases h0 : F₁ ∈ U0; · exact Or.inl h0
    by_cases h1 : F₁ ∈ U1; · exact Or.inr (Or.inl h1)
    by_cases h2 : F₁ ∈ U2; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h4bi : F₁ ∈ U4bi; · exact Or.inr (Or.inr (Or.inr (Or.inl h4bi)))
    have hn0' : ∀ v ∈ V, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree ≤ D₀ := fun v hv =>
      ⟨by by_contra hgt; push Not at hgt; exact h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, Or.inl hgt⟩⟩),
       by by_contra hgt; push Not at hgt; exact h0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, Or.inr hgt⟩⟩)⟩
    have hn1' : ∀ v ∈ V, ∀ P ∈ irredSuppK (F₁.1 + v), P.natDegree < m_box := fun v hv P hP => by
      by_contra hge; push Not at hge; exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, P, hP, hge⟩⟩)
    have hn2' : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ irredSuppK (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree)) := fun v₁ hv₁ v₂ hv₂ hne ⟨hA, hB⟩ =>
      h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v₁, hv₁, v₂, hv₂, hne, hA, hB⟩⟩)
    by_cases h3 : ∃ P ∈ largePrimesK h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hn0', hn1', hn2', h3⟩⟩)))))
    · push Not at h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨hn0', fun hex => h4bi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩), h3⟩⟩)))))
  exact (sum_avg_le_six_regimes_K U0 U1 U2 U4bi R3 R4 avg havg1 hcov).trans (by linarith)

/-- Unified Regime 0–4 `L¹` average bound on `MonicDegK K d` over every char-2 finite field `K`. -/
theorem unified_regime_L1_bound_Fq {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) :
    ∃ C > 0, ∀ m d m_box K_eff : ℕ, 1 ≤ K_eff → 20 * L * K_eff ≤ m →
      m / 2 ≤ m_box → m_box ≤ d + 1 → d ≤ m → d + 1 - m_box ≤ 2 * K_eff →
      ∀ avg : MonicDegK K d → ℝ,
        (∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1) →
        (∀ F₁ j₀, ∀ S : AdmissibleSplitK h F₁.1 m_box j₀, avg F₁ ≤ splitVdCRhsK S) →
        letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
        (1 / (qK K : ℝ) ^ d) * ∑ F₁ : MonicDegK K d, avg F₁ ≤ C * (K_eff : ℝ) / (m : ℝ) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  set V := fibreShiftsK h; set H_max := shiftMaxDegK h; set D_bad := (badShiftPolyK h).natDegree
  obtain ⟨M₀, hM0_ge, hM0_spec⟩ := exists_large_m_params_K K L D_bad H_max hL
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
    256 * Real.exp 3 * (qK K : ℝ) ^ ((p.1 + p.2).natDegree + 1) *
      (qK K : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSqK (p.1 + p.2)
  set Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
  set Ggeom : ℝ := (1 - (qK K : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
  set C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
  set C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
  set C : ℝ := (M₀ : ℝ) + (L : ℝ) * (Csqf + 1) + 6 * (L : ℝ) + 2560 * Creg2 + 72 +
    2 * Ctail + 4 + 5 * (L : ℝ) * C3fac * Ggeom + 26 * C4bfac * Ggeom
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt : (qK K : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg hqpos.le]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hqgt1 (by positivity))
    linarith)
  have hR2nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have := eulerFacSqK_nonneg (p.1 + p.2); positivity)
  have hCsqf_nn : 0 ≤ Csqf := sq_nonneg _
  have hCtail_nn : 0 ≤ Ctail := by dsimp only [Ctail]; positivity
  have hC3_nn : 0 ≤ C3fac := by dsimp only [C3fac]; positivity
  have hC4_nn : 0 ≤ C4bfac := by dsimp only [C4bfac]; positivity
  have hCpos : 0 < C := by
    dsimp only [C]
    have h1 : (0 : ℝ) ≤ (M₀ : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (L : ℝ) * (Csqf + 1) := by positivity
    have h3 : (0 : ℝ) ≤ 6 * (L : ℝ) := by positivity
    have h4 : (0 : ℝ) ≤ 5 * (L : ℝ) * C3fac * Ggeom := by positivity
    have h5 : (0 : ℝ) ≤ 26 * C4bfac * Ggeom := by positivity
    linarith
  refine ⟨C, hCpos, fun m d m_box K_eff hK1 hKm hmb hmd hdm hgap avg havg1 hvdc => ?_⟩
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hK1R : (1 : ℝ) ≤ (K_eff : ℝ) := by exact_mod_cast hK1
  by_cases hmM : m < M₀
  · have h1 : (1 / (qK K : ℝ) ^ d) * ∑ F₁ : MonicDegK K d, avg F₁ ≤ 1 := by
      calc _ ≤ (1 / (qK K : ℝ) ^ d) * ∑ _F₁ : MonicDegK K d, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (havg1 F₁).2)) (by positivity)
        _ = 1 := by simp [card_monicDegK, hqpos.ne']
    refine h1.trans ?_; rw [le_div_iff₀ hm_pos, one_mul]
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hmM
    have hMC : (M₀ : ℝ) ≤ C := by
      dsimp only [C]
      have h2 : (0 : ℝ) ≤ (L : ℝ) * (Csqf + 1) := by positivity
      have h3 : (0 : ℝ) ≤ 6 * (L : ℝ) := by positivity
      have h4 : (0 : ℝ) ≤ 5 * (L : ℝ) * C3fac * Ggeom := by positivity
      have h5 : (0 : ℝ) ≤ 26 * C4bfac * Ggeom := by positivity
      linarith
    nlinarith
  push Not at hmM
  obtain ⟨hj0_ge, hR_sum, hj0_cap, hqj0, hqhst, hrk0, hqmb14, hj0_sq, _⟩ := hM0_spec m d m_box hmM hmb hmd hdm
  have hv_lt_d : ∀ v ∈ V, v.natDegree < d := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; have := (splitK_deg_le_shiftMaxDegK h i).2; omega
  have hbig := unified_regime_large_m_K hL hK1 (by omega) hKm hmb hmd hdm hgap hj0_ge hR_sum hj0_cap hj0_sq
    hqj0 hqhst hrk0 hqmb14 hv_lt_d avg havg1 hvdc
  refine hbig.trans ?_
  rw [show (L : ℝ) * (Csqf + 1) / (m : ℝ) + 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) +
      2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) + 72 * (K_eff : ℝ) / (m : ℝ) +
      (Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ)) +
      ((Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ)) =
      ((L : ℝ) * (Csqf + 1) + 2 * Ctail + 4 + 5 * (L : ℝ) * C3fac * Ggeom + 26 * C4bfac * Ggeom +
        (6 * (L : ℝ) + 2560 * Creg2 + 72) * (K_eff : ℝ)) / (m : ℝ) by ring]
  rw [div_le_div_iff_of_pos_right hm_pos]
  dsimp only [C]
  have hnn_rest : 0 ≤ (L : ℝ) * (Csqf + 1) + 2 * Ctail + 4 + 5 * (L : ℝ) * C3fac * Ggeom + 26 * C4bfac * Ggeom := by positivity
  have hMnn : 0 ≤ (M₀ : ℝ) * (K_eff : ℝ) := by positivity
  nlinarith [hK1R]

/-! ## §4. Headline Theorems over Every Characteristic-2 Finite Field `K` (`q = 2^r`) -/

/-- **Top-Slice Arbitrary-Shift Chowla Theorem over `K[X]`**:
For every `[Field K] [Fintype K] [CharP K 2]`, every `L ≥ 1`, every injective `h : Fin L → K[X]`,
and every leading unit `c : Kˣ`, there exists `C > 0` such that for all `1 ≤ Kcod` and `20 L Kcod ≤ m`,
`sliceL1AvgK h c m Kcod ≤ C · Kcod / m`. -/
theorem thm_complete_char2_chowla_slice_Fq (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hinj : Function.Injective h) (c : Kˣ) :
    ∃ C > 0, ∀ m Kcod : ℕ, 1 ≤ Kcod → 20 * L * Kcod ≤ m →
      sliceL1AvgK h c m Kcod ≤ C * (Kcod : ℝ) / (m : ℝ) := by
  let hc_fn : Fin L → K[X] := fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i
  obtain ⟨C₀, hC₀pos, hC₀⟩ := unified_regime_L1_bound_Fq hL hc_fn
  set M_H := 4 * shiftMaxDegK h + 20
  refine ⟨C₀ + (M_H : ℝ), by positivity, fun m Kcod hK1 hKm => ?_⟩
  by_cases hm_small : m < M_H
  · refine (sliceL1AvgK_le_one h c m Kcod).trans ?_
    rw [le_div_iff₀ (by exact_mod_cast (by nlinarith : 0 < m) : (0 : ℝ) < (m : ℝ)), one_mul]
    have hm_le : (m : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast le_of_lt hm_small
    have hK1R : (1 : ℝ) ≤ (Kcod : ℝ) := by exact_mod_cast hK1
    nlinarith
  · push Not at hm_small
    have h20K : 20 * Kcod ≤ m := by nlinarith
    have hb := hC₀ m (m - Kcod) (m - (2 * Kcod - 1)) Kcod hK1 hKm (by omega) (by omega) (by omega) (by omega)
      (fun M => (|evenFibreSumK h m (Polynomial.C (c : K) * M.1)| : ℝ) / (qK K : ℝ) ^ m)
      (fun M => ⟨by positivity, abs_evenFibreSumK_div_le_one h m _⟩)
      (fun M j₀ S => even_avg_le_splitVdCRhs_K hinj c hK1 (by dsimp only [M_H] at hm_small; omega)
        (by dsimp only [M_H] at hm_small; omega) S)
    refine hb.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- **Full Even-Degree `L¹` Fibre Theorem over `K[X]`**:
`∃ C > 0, ∀ m ≥ 1, evenFullSpaceFibreL1K h m ≤ C / m`. -/
theorem thm_complete_char2_chowla_even_Fq (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → evenFullSpaceFibreL1K h m ≤ C / (m : ℝ) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  have hCsl_ex : ∀ c : Kˣ, ∃ C > 0, ∀ m Kcod : ℕ, 1 ≤ Kcod → 20 * L * Kcod ≤ m →
      sliceL1AvgK h c m Kcod ≤ C * (Kcod : ℝ) / (m : ℝ) :=
    fun c => thm_complete_char2_chowla_slice_Fq L hL h hinj c
  let C_sl : Kˣ → ℝ := fun c => Classical.choose (hCsl_ex c)
  have hCsl_pos : ∀ c : Kˣ, 0 < C_sl c := fun c => (Classical.choose_spec (hCsl_ex c)).1
  have hCsl : ∀ c : Kˣ, ∀ m Kcod : ℕ, 1 ≤ Kcod → 20 * L * Kcod ≤ m →
      sliceL1AvgK h c m Kcod ≤ C_sl c * (Kcod : ℝ) / (m : ℝ) :=
    fun c => (Classical.choose_spec (hCsl_ex c)).2
  set C_sum : ℝ := ∑ c : Kˣ, C_sl c
  have hCsum_nn : 0 ≤ C_sum := Finset.sum_nonneg (fun c _ => (hCsl_pos c).le)
  obtain ⟨M₀, hM0_ge, hM0⟩ := exists_large_m_params_K K L 0 0 hL
  refine ⟨2 * C_sum + 4 + (M₀ : ℝ), by positivity, fun m hm1 => ?_⟩
  by_cases hmM : m < M₀
  · refine (evenFullSpaceFibreL1K_le_one h m).trans ?_
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), one_mul]
    have : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hmM
    linarith
  · push Not at hmM
    set K₀ := m / (20 * L)
    have hK0_le : K₀ ≤ m := Nat.div_le_self m (20 * L)
    have hK0_pos : 1 ≤ K₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h1 := evenFullSpaceFibreL1K_le_sum_slices h hm1
    have hsplit : ∀ c : Kˣ, (∑ Kcod ∈ Finset.Icc 1 m, (1 / (qK K : ℝ)) ^ Kcod * sliceL1AvgK h c m Kcod) =
        (∑ Kcod ∈ Finset.Icc 1 K₀, (1 / (qK K : ℝ)) ^ Kcod * sliceL1AvgK h c m Kcod) +
        (∑ Kcod ∈ Finset.Icc (K₀ + 1) m, (1 / (qK K : ℝ)) ^ Kcod * sliceL1AvgK h c m Kcod) := fun c => by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun Kcod h1' h2' => by
        have := Finset.mem_Icc.mp h1'; have := Finset.mem_Icc.mp h2'; omega))]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext Kcod; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hhead : ∀ c : Kˣ, (∑ Kcod ∈ Finset.Icc 1 K₀, (1 / (qK K : ℝ)) ^ Kcod * sliceL1AvgK h c m Kcod) ≤
        2 * C_sl c / (m : ℝ) := fun c => by
      calc _ ≤ ∑ Kcod ∈ Finset.Icc 1 K₀, (1 / (qK K : ℝ)) ^ Kcod * (C_sl c * (Kcod : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum (fun Kcod hK => by
              have hKm' := Finset.mem_Icc.mp hK
              refine mul_le_mul_of_nonneg_left (hCsl c m Kcod hKm'.1 ?_) (by positivity)
              exact (Nat.mul_le_mul_left (20 * L) hKm'.2).trans (Nat.mul_div_le m (20 * L)))
        _ = (C_sl c / (m : ℝ)) * ∑ Kcod ∈ Finset.Icc 1 K₀, (Kcod : ℝ) * (1 / (qK K : ℝ)) ^ Kcod := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (C_sl c / (m : ℝ)) * 2 := mul_le_mul_of_nonneg_left (sum_k_q_pow_neg_le K K₀) (by have := hCsl_pos c; positivity)
        _ = 2 * C_sl c / (m : ℝ) := by ring
    have hgeom_tail : (∑ Kcod ∈ Finset.Icc (K₀ + 1) m, (1 / (qK K : ℝ)) ^ Kcod) ≤
        (1 / (qK K : ℝ)) ^ K₀ / ((qK K : ℝ) - 1) := by
      have hshift : (∑ Kcod ∈ Finset.Icc (K₀ + 1) m, (1 / (qK K : ℝ)) ^ Kcod) =
          (1 / (qK K : ℝ)) ^ (K₀ + 1) * ∑ j ∈ Finset.range (m - K₀), (1 / (qK K : ℝ)) ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun Kcod _ => Kcod - (K₀ + 1))
          (fun Kcod hK => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hK; omega))
          (fun a ha b hb h' => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
          (fun j hj => ⟨K₀ + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun Kcod hK => by rw [← pow_add]; congr 1; have := Finset.mem_Icc.mp hK; omega)
      have hq1ne : (1 / (qK K : ℝ)) ≠ 1 := by
        intro heq; rw [one_div, inv_eq_one] at heq; linarith
      rw [hshift, geom_sum_eq hq1ne]
      have hqm1 : (0 : ℝ) < (qK K : ℝ) - 1 := by linarith
      have hrew : (1 / (qK K : ℝ)) ^ (K₀ + 1) * (((1 / (qK K : ℝ)) ^ (m - K₀) - 1) / (1 / (qK K : ℝ) - 1)) =
          ((1 / (qK K : ℝ)) ^ K₀ / ((qK K : ℝ) - 1)) * (1 - (1 / (qK K : ℝ)) ^ (m - K₀)) := by
        have h1mq : (1 : ℝ) - (qK K : ℝ) ≠ 0 := by linarith
        rw [pow_succ]; field_simp [hqpos.ne', hqm1.ne', h1mq]; ring
      rw [hrew]
      have hnn1 : (0 : ℝ) ≤ (1 / (qK K : ℝ)) ^ K₀ / ((qK K : ℝ) - 1) := by positivity
      have hnn2 : (0 : ℝ) ≤ (1 / (qK K : ℝ)) ^ (m - K₀) := by positivity
      nlinarith
    have hK0_inv : (1 / (qK K : ℝ)) ^ K₀ ≤ 1 / (m : ℝ) := by
      have h9 := (hM0 m m m hmM (by omega) (by omega) le_rfl).2.2.2.2.2.2.2.2
      rw [_root_.zpow_neg, _root_.zpow_natCast, ← _root_.one_div, ← _root_.one_div_pow] at h9
      exact h9
    have htail_sum : (∑ c : Kˣ, ∑ Kcod ∈ Finset.Icc (K₀ + 1) m, (1 / (qK K : ℝ)) ^ Kcod * sliceL1AvgK h c m Kcod) ≤
        1 / (m : ℝ) := by
      have hcard_units : (Fintype.card Kˣ : ℝ) = (qK K : ℝ) - 1 := by
        have h1' : Fintype.card Kˣ + 1 = qK K := by
          rw [Fintype.card_units]; unfold qK; exact Nat.sub_add_cancel (Fintype.card_pos)
        have h1R : (Fintype.card Kˣ : ℝ) + 1 = (qK K : ℝ) := by exact_mod_cast h1'
        linarith
      calc _ ≤ ∑ _c : Kˣ, ((1 / (qK K : ℝ)) ^ K₀ / ((qK K : ℝ) - 1)) :=
            Finset.sum_le_sum (fun c _ => (Finset.sum_le_sum (fun Kcod _ =>
              (mul_le_mul_of_nonneg_left (sliceL1AvgK_le_one h c m Kcod) (by positivity)).trans_eq (mul_one _))).trans hgeom_tail)
        _ = (Fintype.card Kˣ : ℝ) * ((1 / (qK K : ℝ)) ^ K₀ / ((qK K : ℝ) - 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (1 / (qK K : ℝ)) ^ K₀ := by rw [hcard_units]; field_simp [show (qK K : ℝ) - 1 ≠ 0 by linarith]
        _ ≤ 1 / (m : ℝ) := hK0_inv
    have hhead_sum : (∑ c : Kˣ, ∑ Kcod ∈ Finset.Icc 1 K₀, (1 / (qK K : ℝ)) ^ Kcod * sliceL1AvgK h c m Kcod) ≤
        2 * C_sum / (m : ℝ) := by
      calc _ ≤ ∑ c : Kˣ, 2 * C_sl c / (m : ℝ) := Finset.sum_le_sum (fun c _ => hhead c)
        _ = 2 * C_sum / (m : ℝ) := by rw [← Finset.sum_div, ← Finset.mul_sum]
    have h0term : 1 / (qK K : ℝ) ^ m ≤ 1 / (m : ℝ) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact (show (m : ℝ) ≤ (2 : ℝ) ^ m by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ (by norm_num) h2q m)
    have htot_sl : (∑ c : Kˣ, ∑ Kcod ∈ Finset.Icc 1 m, (1 / (qK K : ℝ)) ^ Kcod * sliceL1AvgK h c m Kcod) ≤
        2 * C_sum / (m : ℝ) + 1 / (m : ℝ) := by
      rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib]; linarith
    calc evenFullSpaceFibreL1K h m
        ≤ 1 / (qK K : ℝ) ^ m + (2 * C_sum / (m : ℝ) + 1 / (m : ℝ)) := by linarith
      _ ≤ (2 * C_sum + 4 + (M₀ : ℝ)) / (m : ℝ) := by
          rw [show (2 * C_sum + 4 + (M₀ : ℝ)) / (m : ℝ) =
              2 * C_sum / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) + (2 + (M₀ : ℝ)) / (m : ℝ) by ring]
          have hnn : (0 : ℝ) ≤ (2 + (M₀ : ℝ)) / (m : ℝ) := by positivity
          linarith

/-- **Full Odd-Degree `L¹` Fibre Theorem over `K[X]`**:
`∃ C > 0, ∀ m ≥ 1, oddFullSpaceFibreL1K h m ≤ C / m`. -/
theorem thm_complete_char2_chowla_odd_Fq (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → oddFullSpaceFibreL1K h m ≤ C / (m : ℝ) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := unified_regime_L1_bound_Fq hL h
  set M_H := max (20 * L) (4 * shiftMaxDegK h + 20)
  refine ⟨C₀ + (M_H : ℝ), by positivity, fun m hm1 => ?_⟩
  by_cases hm_small : m < M_H
  · refine (oddFullSpaceFibreL1K_le_one h m).trans ?_
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), one_mul]
    have : (m : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast le_of_lt hm_small
    linarith
  · push Not at hm_small
    have hb := hC₀ m m (m + 1) 1 le_rfl (by dsimp only [M_H] at hm_small; omega)
      (by omega) le_rfl le_rfl (by omega)
      (fun F₁ => (|oddFibreSumK h m F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1))
      (fun F₁ => ⟨by positivity, abs_oddFibreSumK_div_le_one h m F₁.1⟩)
      (fun F₁ j₀ S => odd_avg_le_splitVdCRhs_K hinj (by dsimp only [M_H] at hm_small; omega) S)
    simp only [Nat.cast_one, mul_one] at hb
    refine hb.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- **HEADLINE THEOREM (Complete Arbitrary-Shift Characteristic-2 Chowla Conjecture over Every
Finite Field `K` of Characteristic 2 — `L¹` Fibre Form)**:
For **every** finite field `K` of characteristic `2` (`|K| = 2^r`, `r ≥ 1`), **every** `L ≥ 1`,
and **every** injective tuple `h : Fin L → K[X]`, there exists `C > 0` such that for all `n ≥ 1`,
`fullSpaceFibreL1K K h n ≤ C / n` (explicit exponent `1`). -/
theorem thm_complete_char2_chowla_full_Fq (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (L : ℕ) (hL : 1 ≤ L) (h : Fin L → K[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → fullSpaceFibreL1K K h n ≤ C / (n : ℝ) := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := thm_complete_char2_chowla_even_Fq (K := K) L hL h hinj
  obtain ⟨Co, hCo_pos, hCo⟩ := thm_complete_char2_chowla_odd_Fq (K := K) L hL h hinj
  refine ⟨3 * (Ce + Co + 1), by positivity, fun n hn => ?_⟩
  unfold fullSpaceFibreL1K
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hnm : ∃ m, n = 2 * m := by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩
    obtain ⟨m, rfl⟩ := hnm
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    refine (hCe m (by omega)).trans ?_
    rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast (by omega : 0 < 2 * m))]
    push_cast; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  · rw [ite_eq_right hev]
    rw [Nat.not_even_iff_odd] at hev
    obtain ⟨m, rfl⟩ := hev
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    by_cases hm0 : m = 0
    · subst hm0; refine (oddFullSpaceFibreL1K_le_one h 0).trans ?_; norm_num; linarith
    · refine (hCo m (by omega)).trans ?_
      rw [div_le_div_iff₀ (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast (by omega : 0 < 2 * m + 1))]
      push_cast
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith

/-- **HEADLINE THEOREM (Complete Arbitrary-Shift Characteristic-2 Chowla Conjecture over Every
Finite Field `K` of Characteristic 2 — Ordinary-Average Correlation Form)**:
For **every** finite field `K` of characteristic `2` (`|K| = 2^r`, `r ≥ 1`), **every** `L ≥ 1`,
and **every** injective tuple `h : Fin L → K[X]`, there exists `C > 0` such that for all `n ≥ 1`,
`|fullSpaceCorrK K h n| ≤ C / n` (explicit exponent `1`). -/
theorem thm_complete_char2_chowla_corr_Fq (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (L : ℕ) (hL : 1 ≤ L) (h : Fin L → K[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |fullSpaceCorrK K h n| ≤ C / (n : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := thm_complete_char2_chowla_full_Fq K L hL h hinj
  exact ⟨C, hCpos, fun n hn => (abs_fullSpaceCorrK_le_fullSpaceFibreL1K h hn).trans (hC n hn)⟩

end GeneralChar2Field

/-! ## §5. Explicit `GaloisField 2 r` (`𝔽_{2^r}`, `r ≥ 1`) Corollaries -/

section GaloisFieldCorollaries

/-- Explicit `L¹` fibre Chowla corollary for `𝔽_{2^r} = GaloisField 2 r` (`r ≥ 1`). -/
theorem cor_complete_char2_chowla_full_GaloisField (r : ℕ) (hr : 1 ≤ r)
    (L : ℕ) (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hinj : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → fullSpaceFibreL1K (GaloisField 2 r) h n ≤ C / (n : ℝ) := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_complete_char2_chowla_full_Fq (GaloisField 2 r) L hL h hinj

/-- Explicit ordinary-average Chowla correlation corollary for `𝔽_{2^r} = GaloisField 2 r` (`r ≥ 1`). -/
theorem cor_complete_char2_chowla_corr_GaloisField (r : ℕ) (hr : 1 ≤ r)
    (L : ℕ) (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hinj : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |fullSpaceCorrK (GaloisField 2 r) h n| ≤ C / (n : ℝ) := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_complete_char2_chowla_corr_Fq (GaloisField 2 r) L hL h hinj

/-- Cardinality confirmation `qK (GaloisField 2 r) = 2 ^ r` for every `r ≥ 1`. -/
theorem qK_GaloisField_eq (r : ℕ) (hr : 1 ≤ r) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    qK (GaloisField 2 r) = 2 ^ r := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  unfold qK
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 r (by omega)

end GaloisFieldCorollaries

end Char2Chowla.Part27b2D
