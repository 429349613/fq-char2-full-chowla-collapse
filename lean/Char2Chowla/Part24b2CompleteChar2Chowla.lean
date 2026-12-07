/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24b2CSplitAndRegimes

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24b2: Complete Arbitrary-Shift Characteristic-2 Chowla Conjecture (Theorem 1.4)

Unconditionally proves Wave 130-B Theorem 1.4 for **every** L >= 1 and **every** injective
tuple h : Fin L -> (ZMod 2)[X] at elementary exponent 1:
1. `thm_complete_char2_chowla_slice`: even-degree top-slice L^1 fibre average <= C * K / m.
2. `thm_complete_char2_chowla_even`: full even-degree L^1 fibre average <= C / m.
3. `thm_complete_char2_chowla_odd`: full odd-degree L^1 fibre average <= C / m.
4. `thm_complete_char2_chowla_full`: full-space L^1 fibre average <= C / n for all `n >= 1`.
5. `thm_complete_char2_chowla_corr`: full-space ordinary-average Chowla correlation <= C / n.

Every declaration is <= 155 lines and depends only on propext, Classical.choice, Quot.sound.
-/

namespace Char2Chowla.Part24b2

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open scoped Classical


/-- Even-degree fibre sum on `F₀ ∈ MonicDeg m` for fixed `F₁`. -/
noncomputable def evenFibreSum {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) (F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
    ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i)

/-- Odd-degree fibre sum on `F₀ ∈ degreeLT (m + 1)` for fixed `F₁`. -/
noncomputable def oddFibreSum {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) (F₁ : (ZMod 2)[X]) : ℤ :=
  ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
    ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i)

/-- Even-degree top-slice `L¹` fibre average at codimension `K` (`F₁ ∈ MonicDeg (m - K)`). -/
noncomputable def sliceL1Avg {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m K : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (m - K)) *
    ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), (|evenFibreSum h m F₁.1| : ℝ) / (2 : ℝ) ^ m

/-- Full even-degree `L¹` fibre average (`deg F = 2m`). -/
noncomputable def evenFullSpaceFibreL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ m) *
    ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, (|evenFibreSum h m F₁.1| : ℝ) / (2 : ℝ) ^ m

/-- Full odd-degree `L¹` fibre average (`deg F = 2m + 1`). -/
noncomputable def oddFullSpaceFibreL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ m) *
    ∑ F₁ : Char2Chowla.Part16.MonicDeg m, (|oddFibreSum h m F₁.1| : ℝ) / (2 : ℝ) ^ (m + 1)

/-- Unified full-space `L¹` fibre average for any degree `n`. -/
noncomputable def fullSpaceFibreL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) : ℝ :=
  if Even n then evenFullSpaceFibreL1 h (n / 2) else oddFullSpaceFibreL1 h (n / 2)

/-- Full-space ordinary-average Chowla correlation over `MonicDeg n`. -/
noncomputable def fullSpaceCorr {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ((∑ F : Char2Chowla.Part16.MonicDeg n, ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)

private theorem abs_prod_muZMod2_le_one {L : ℕ} (f : Fin L → (ZMod 2)[X]) :
    |∏ i : Fin L, Char2Chowla.Part5.muZMod2 (f i)| ≤ 1 := by
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, Char2Chowla.Part5.muZMod2 (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 := Char2Chowla.Part17a.abs_muZMod2_le_one (f a)
      nlinarith [abs_nonneg (Char2Chowla.Part5.muZMod2 (f a)),
        abs_nonneg (∏ i ∈ s, Char2Chowla.Part5.muZMod2 (f i))]
  exact hgen Finset.univ

theorem abs_evenFibreSum_div_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) (F₁ : (ZMod 2)[X]) :
    (|evenFibreSum h m F₁| : ℝ) / (2 : ℝ) ^ m ≤ 1 := by
  rw [div_le_one (by positivity)]
  have h1 : |evenFibreSum h m F₁| ≤ (2 : ℤ) ^ m := by
    unfold evenFibreSum
    calc _ ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (1 : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => abs_prod_muZMod2_le_one _))
      _ = (2 : ℤ) ^ m := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
  exact_mod_cast h1

theorem abs_oddFibreSum_div_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) (F₁ : (ZMod 2)[X]) :
    (|oddFibreSum h m F₁| : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have h1 : |oddFibreSum h m F₁| ≤ (2 : ℤ) ^ (m + 1) := by
    unfold oddFibreSum
    calc _ ≤ ∑ _F₀ : Polynomial.degreeLT (ZMod 2) (m + 1), (1 : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => abs_prod_muZMod2_le_one _))
      _ = (2 : ℤ) ^ (m + 1) := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]
  exact_mod_cast h1

theorem sliceL1Avg_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m K : ℕ) :
    sliceL1Avg h m K ≤ 1 := by
  unfold sliceL1Avg
  calc _ ≤ (1 / (2 : ℝ) ^ (m - K)) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg (m - K), (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => abs_evenFibreSum_div_le_one h m F₁.1)) (by positivity)
    _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]

theorem evenFullSpaceFibreL1_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) :
    evenFullSpaceFibreL1 h m ≤ 1 := by
  unfold evenFullSpaceFibreL1
  calc _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _F₁ : Polynomial.degreeLT (ZMod 2) m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => abs_evenFibreSum_div_le_one h m F₁.1)) (by positivity)
    _ = 1 := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]

theorem oddFullSpaceFibreL1_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) :
    oddFullSpaceFibreL1 h m ≤ 1 := by
  unfold oddFullSpaceFibreL1
  calc _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg m, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => abs_oddFibreSum_div_le_one h m F₁.1)) (by positivity)
    _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]

/-- Triangle inequality: `|fullSpaceCorr h n| ≤ fullSpaceFibreL1 h n` for all `n ≥ 1`. -/
theorem abs_fullSpaceCorr_le_fullSpaceFibreL1 {L : ℕ} (h : Fin L → (ZMod 2)[X])
    {n : ℕ} (hn : 1 ≤ n) :
    |fullSpaceCorr h n| ≤ fullSpaceFibreL1 h n := by
  unfold fullSpaceCorr fullSpaceFibreL1
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hnm_ex : ∃ m, n = 2 * m := by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩
    obtain ⟨m, rfl⟩ := hnm_ex
    have hm1 : 1 ≤ m := by omega
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : Char2Chowla.Part16.MonicDeg (2 * m),
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i)) =
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, evenFibreSum h m F₁.1 := by
      have heq := Fintype.sum_equiv (Char2Chowla.Part16.frobSplitEquiv m hm1)
        (fun F => ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i))
        (fun p => ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i))
        (fun F => by
          have hsp := (Char2Chowla.Part5.frobenius_split_exists F.1).symm
          exact Finset.prod_congr rfl (fun i _ => by
            simp only [Char2Chowla.Part16.frobSplitEquiv, Equiv.coe_fn_mk]; rw [hsp]))
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m))]
    unfold evenFullSpaceFibreL1
    have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (2 : ℝ) ^ m) * ((∑ i : Polynomial.degreeLT (ZMod 2) m, (|evenFibreSum h m i.1| : ℝ)) / (2 : ℝ) ^ m) =
        (∑ i : Polynomial.degreeLT (ZMod 2) m, (|evenFibreSum h m i.1| : ℝ)) / ((2 : ℝ) ^ m * (2 : ℝ) ^ m) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _
  · rw [ite_eq_right hev]
    rw [Nat.not_even_iff_odd] at hev
    obtain ⟨m, rfl⟩ := hev
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : Char2Chowla.Part16.MonicDeg (2 * m + 1),
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i)) =
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, oddFibreSum h m F₁.1 := by
      have heq := Fintype.sum_equiv (Char2Chowla.Part20a1.oddFrobSplitEquiv m)
        (fun F => ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i))
        (fun p => ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i))
        (fun F => by
          have hsp := (Char2Chowla.Part5.frobenius_split_exists F.1).symm
          exact Finset.prod_congr rfl (fun i _ => by
            simp only [Char2Chowla.Part20a1.oddFrobSplitEquiv, Equiv.coe_fn_mk]; rw [hsp]))
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m + 1))]
    unfold oddFullSpaceFibreL1
    have hpow : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (2 : ℝ) ^ m) * ((∑ i : Char2Chowla.Part16.MonicDeg m, (|oddFibreSum h m i.1| : ℝ)) / (2 : ℝ) ^ (m + 1)) =
        (∑ i : Char2Chowla.Part16.MonicDeg m, (|oddFibreSum h m i.1| : ℝ)) / ((2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1)) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _

/-- Exact decomposition of `evenFullSpaceFibreL1 h m` into slices `K = 1..m` plus `F₁ = 0`. -/
theorem evenFullSpaceFibreL1_le_sum_slices {L : ℕ} (h : Fin L → (ZMod 2)[X]) {m : ℕ} (_hm : 1 ≤ m) :
    evenFullSpaceFibreL1 h m ≤
      1 / (2 : ℝ) ^ m + ∑ K ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ K * sliceL1Avg h m K := by
  unfold evenFullSpaceFibreL1 sliceL1Avg
  set f : (ZMod 2)[X] → ℝ := fun F₁ => (|evenFibreSum h m F₁| : ℝ) / (2 : ℝ) ^ m
  have hsplit : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f F₁.1) =
      f 0 + ∑ K ∈ Finset.Icc 1 m, ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f F₁.1 := by
    have h0 : (0 : Polynomial.degreeLT (ZMod 2) m) ∈ Finset.univ := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ h0]; congr 1
    rw [← Finset.sum_sigma (s := Finset.Icc 1 m)
      (t := fun K => (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg (m - K))))
      (f := fun p => f p.2.1)]
    symm; refine Finset.sum_bij (fun p hp => ⟨p.2.1, by
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree p.2.2.1.ne_zero, p.2.2.2]
        have hK := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
        exact_mod_cast (by omega : m - p.1 < m)⟩)
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      exact Finset.mem_erase.mpr ⟨fun h0' => p.2.2.1.ne_zero (congrArg Subtype.val h0'), Finset.mem_univ _⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hval : p₁.2.1 = p₂.2.1 := congrArg Subtype.val heq
      have hK1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1
      have hK2 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
      have hd : m - p₁.1 = m - p₂.1 := by rw [← p₁.2.2.2, ← p₂.2.2.2, hval]
      have hKeq : p₁.1 = p₂.1 := by omega
      cases p₁; cases p₂; dsimp only at hKeq hval; subst hKeq
      exact Sigma.ext rfl (heq_of_eq (Subtype.ext hval))
    · intro F₁ hF₁
      have hne0 : F₁.1 ≠ 0 := fun h0' => (Finset.mem_erase.mp hF₁).1 (Subtype.ext h0')
      have hlt : F₁.1.natDegree < m := by
        have hdeg := Polynomial.mem_degreeLT.mp F₁.2
        rw [Polynomial.degree_eq_natDegree hne0] at hdeg; exact WithBot.coe_lt_coe.mp hdeg
      set K := m - F₁.1.natDegree
      have hKmem : K ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨⟨K, ⟨F₁.1, Char2Chowla.Part17a.monic_of_ne_zero hne0, by dsimp only [K]; omega⟩⟩,
        Finset.mem_sigma.mpr ⟨hKmem, Finset.mem_univ _⟩, Subtype.ext rfl⟩
  rw [hsplit, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (le_of_eq (Finset.sum_congr rfl (fun K hK => ?_)))
  · exact (mul_le_mul_of_nonneg_left (abs_evenFibreSum_div_le_one h m 0) (by positivity)).trans_eq (mul_one _)
  · have hK := Finset.mem_Icc.mp hK
    dsimp only [f]
    rw [← mul_assoc]; congr 1
    rw [_root_.one_div_pow, _root_.one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hK.2]


/-- Even top-slice fibre bound via `AdmissibleSplit` (`m_box = m - (2K - 1)`). -/
theorem even_avg_le_splitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {m K j₀ : ℕ} (hK1 : 1 ≤ K) (hKm : 2 * K + 2 + shiftMaxDeg h ≤ m)
    {F₁ : Char2Chowla.Part16.MonicDeg (m - K)} (hHK : shiftMaxDeg h + 1 ≤ m - K)
    (S : AdmissibleSplit h F₁.1 (m - (2 * K - 1)) j₀) :
    (|evenFibreSum h m F₁.1| : ℝ) / (2 : ℝ) ^ m ≤ splitVdCRhs S := by
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m - K := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (Char2Chowla.Part5.split1 (h i)).natDegree < m - K := by
      have := (split_deg_le_shiftMaxDeg h i).2; omega
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hdeg : (F₁.1 + Char2Chowla.Part5.split1 (h i)).natDegree = m - K := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]
    exact ⟨F₁.2.1.add_of_left hlt, by omega, hdeg⟩
  unfold evenFibreSum; rw [Int.cast_sum]
  refine abs_sum_monicDeg_le_subBox_avg (m := m) (K := K) hK1 (by omega)
    (fun F₀ => ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i))
    (splitVdCRhs S) (fun F₀_base => ?_)
  set α := (m - (2 * K - 1) + 1) / 2; set β := (m - (2 * K - 1)) / 2
  have hαβ : α + β = m - (2 * K - 1) := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  push_cast
  refine subBox_avg_le_splitVdCRhs hinj (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    (splitPair F₀_base.1) (fun v _ => evenInfSign F₀_base.1 (F₁.1 + v))
    (fun v _ => by unfold evenInfSign; split_ifs <;> simp) (fun x hx v hv u hu => ?_) S
  obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
  have hiv := (Finset.mem_filter.mp hi_f).2
  have hud : (Char2Chowla.Part5.split0 (h i)).natDegree ≤ shiftMaxDeg h := (split_deg_le_shiftMaxDeg h i).1
  obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hx
  set δp : (ZMod 2)[X] × (ZMod 2)[X] := (δ.1.1, δ.2.1)
  have hδlt : (frobNormMap δp).degree < ((m - (2 * K - 1) : ℕ) : WithBot ℕ) := by
    have hmem := (mem_subBox_zero_iff_frobNormMap_mem hcase δp).mp (Finset.mem_image.mpr ⟨δ, hδ, by simp [δp]⟩)
    rwa [hαβ, Polynomial.mem_degreeLT] at hmem
  set δ' := frobNormMap δp + Char2Chowla.Part5.split0 (h i)
  have hF0_eq : frobNormMap ((splitPair F₀_base.1).1 + δ.1.1, (splitPair F₀_base.1).2 + δ.2.1) +
      Char2Chowla.Part5.split0 (h i) = F₀_base.1 + δ' := by
    change frobNormMap (splitPair F₀_base.1 + δp) + Char2Chowla.Part5.split0 (h i) = F₀_base.1 + δ'
    rw [frobNormMap_add, frobNormMap_splitPair, add_assoc]
  have hδ'_deg : δ'.natDegree ≤ m - 2 * K := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    by_cases h0 : frobNormMap δp = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0] at hδlt
      have h1 : (frobNormMap δp).natDegree < m - (2 * K - 1) := by exact_mod_cast hδlt
      omega
  exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2.1 _ _ (fun W hcop hW => by
    rw [hF0_eq] at hcop hW ⊢
    exact muZMod2_frob_single_even F₀_base.2.1 F₀_base.2.2 (hM_pos v hv).1 (hM_pos v hv).2.1
      (by have := (hM_pos v hv).2.2; omega) (by have := (hM_pos v hv).2.2; omega) hcop hW)

/-- Odd full-space fibre bound via `AdmissibleSplit` (`m_box = m + 1`). -/
theorem odd_avg_le_splitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hmH : shiftMaxDeg h + 1 ≤ m)
    {F₁ : Char2Chowla.Part16.MonicDeg m}
    (S : AdmissibleSplit h F₁.1 (m + 1) j₀) :
    (|oddFibreSum h m F₁.1| : ℝ) / (2 : ℝ) ^ (m + 1) ≤ splitVdCRhs S := by
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (Char2Chowla.Part5.split1 (h i)).natDegree < m := by
      have := (split_deg_le_shiftMaxDeg h i).2; omega
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hdeg : (F₁.1 + Char2Chowla.Part5.split1 (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]
    exact ⟨F₁.2.1.add_of_left hlt, by omega, hdeg⟩
  set α := (m + 1 + 1) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hsum_eq : oddFibreSum h m F₁.1 =
      ∑ x ∈ subBox α β 0, ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) := by
    unfold oddFibreSum
    refine Finset.sum_bij (fun F₀ _ => splitPair F₀.1) ?_ ?_ ?_ (fun F₀ _ => by rw [frobNormMap_splitPair])
    · intro F₀ _
      exact (mem_subBox_zero_iff_frobNormMap_mem hcase _).mpr (by rw [hαβ, frobNormMap_splitPair]; exact F₀.2)
    · intro a _ b _ heq
      exact Subtype.ext (by rw [← frobNormMap_splitPair a.1, ← frobNormMap_splitPair b.1, heq])
    · intro x hx
      have hm' := (mem_subBox_zero_iff_frobNormMap_mem hcase x).mp hx
      rw [hαβ] at hm'
      exact ⟨⟨frobNormMap x, hm'⟩, Finset.mem_univ _, splitPair_frobNormMap x⟩
  rw [hsum_eq, div_le_iff₀ (by positivity)]
  dsimp only [α, β]; push_cast
  refine subBox_avg_le_splitVdCRhs hinj (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    0 (fun _ _ => oddInfSign m) (fun _ _ => by unfold oddInfSign; split_ifs <;> simp)
    (fun x hx v hv u hu => ?_) S
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  have hud : (Char2Chowla.Part5.split0 (h i)).natDegree ≤ shiftMaxDeg h := (split_deg_le_shiftMaxDeg h i).1
  have hfx_lt : (frobNormMap x).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
    have hm' := (mem_subBox_zero_iff_frobNormMap_mem hcase x).mp hx
    rwa [hαβ, Polynomial.mem_degreeLT] at hm'
  have hle_m : (frobNormMap x + Char2Chowla.Part5.split0 (h i)).natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    by_cases h0 : frobNormMap x = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0] at hfx_lt
      have h1 : (frobNormMap x).natDegree < m + 1 := by exact_mod_cast hfx_lt
      omega
  exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2.1 _ _ (fun W hcop hW =>
    muZMod2_frob_single_odd (by omega) hle_m (hM_pos v hv).1 (hM_pos v hv).2.2 hcop hW)

/-! ## §3. Canonical Split Builder (`greedyBinPack`) & Unified Regime 0–4 Bound -/


private theorem regime3_L1_bound {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    {h : Fin L → (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2mb14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv_lt_d : ∀ v ∈ fibreShifts h, v.natDegree < d)
    (hM_mon : ∀ F₁ : Char2Chowla.Part16.MonicDeg d, ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d)
    (avg : Char2Chowla.Part16.MonicDeg d → ℝ)
    (hvdc : ∀ F₁ j, ∀ S : AdmissibleSplit h F₁.1 m_box j, avg F₁ ≤ splitVdCRhs S) :
    let V := fibreShifts h
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let R3 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
      (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
      (∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree < m_box) ∧
      (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
      ∃ P ∈ largePrimes h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree)
    (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, avg F₁ ≤ Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
  intro V Ctail C3fac Ggeom R3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hC3_nn : 0 ≤ C3fac := by dsimp only [C3fac]; positivity
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
    linarith)
  have hpt3 : ∀ F₁ ∈ R3, avg F₁ ≤ Ctail / (m : ℝ) +
      ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
        if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r
        then C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 := by
    intro F₁ hF₁
    have hF1m : (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
        (∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree < m_box) ∧
        (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
        ∃ P ∈ largePrimes h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree := by
      simpa only [R3, Finset.mem_filter, Finset.mem_univ, true_and] using hF₁
    obtain ⟨hn0, hn1, hn2, P₀, hP₀l, hP₀ge⟩ := hF1m
    obtain ⟨Pstar, hPstar_mem, hPstar_max⟩ := Finset.exists_max_image (largePrimes h F₁.1 j₀) Polynomial.natDegree ⟨P₀, hP₀l⟩
    have hPstar_ge : (m_box + 1) / 2 ≤ Pstar.natDegree := le_trans hP₀ge (hPstar_max P₀ hP₀l)
    obtain ⟨vstar, hvstar, hPstar_v⟩ := Finset.mem_biUnion.mp hPstar_mem
    have hPstar_sf : Pstar ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + vstar) :=
      (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hPstar_v).1).1
    have hPstar_lt : Pstar.natDegree < m_box := hn1 vstar hvstar Pstar hPstar_sf
    have hrest_cap : ∀ P ∈ largePrimes h F₁.1 j₀ \ {Pstar}, P.natDegree + j₀ ≤ m_box := fun P hP => by
      by_contra hgt; push Not at hgt
      obtain ⟨hPl, hPne⟩ := Finset.mem_sdiff.mp hP
      have hPne' : P ≠ Pstar := fun hEq => hPne (Finset.mem_singleton.mpr hEq)
      obtain ⟨vP, hvP, hPm⟩ := Finset.mem_biUnion.mp hPl
      have hPsf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hPm).1).1
      have hPstar_big : m_box - j₀ ≤ Pstar.natDegree := by have := hPstar_max P hPl; omega
      by_cases hveq : vP = vstar
      · subst hveq
        have hPr1 := Char2Chowla.Part17a.prime_of_mem_irredSupp hPsf
        have hPr2 := Char2Chowla.Part17a.prime_of_mem_irredSupp hPstar_sf
        have hcpr : IsCoprime P Pstar := hPr1.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
          hPne' (Char2Chowla.Part17a.prime_dvd_prime_eq hPr1 hPr2 hd))
        have hM0 := (hM_mon F₁ vP hvP).1.ne_zero
        have hdvd : P * Pstar ∣ F₁.1 + vP := hcpr.mul_dvd
          ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr1 hM0).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPsf))
          ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr2 hM0).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPstar_sf))
        have hle := Polynomial.natDegree_le_of_dvd hdvd hM0
        rw [Polynomial.natDegree_mul hPr1.ne_zero hPr2.ne_zero, (hM_mon F₁ vP hvP).2] at hle
        have h2K : 20 * K_eff ≤ m := by nlinarith
        have h3j0 : 3 * j₀ ≤ m_box / 4 := by nlinarith
        omega
      · exact hn2 vP hvP vstar hvstar hveq ⟨⟨P, hPsf, by omega⟩, ⟨Pstar, hPstar_sf, hPstar_big⟩⟩
    let S := buildSplitOfTarget h (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
      (by omega) (T := {Pstar}) (Finset.singleton_subset_iff.mpr hPstar_mem)
      (by simp [hPstar_ge]) (by simp [hPstar_lt]) (by simp; omega) hrest_cap
    have hpack := greedyBinPack_largePrimes_bounds hL hKm hmb hdm hgap hj0_cap h F₁ (hM_mon F₁) {Pstar}
    have hQ1 : (Char2Chowla.Part17a.irredSupp S.Qstar).card = 1 := by
      have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPstar_sf
      change (Char2Chowla.Part17a.irredSupp (∏ P ∈ ({Pstar} : Finset _), P)).card = 1
      rw [irredSupp_prod_primes_aux {Pstar} (fun P hP => by rw [Finset.mem_singleton.mp hP]; exact hPpr), Finset.card_singleton]
    have hQdeg : S.Qstar.natDegree = Pstar.natDegree := by change (∏ P ∈ ({Pstar} : Finset _), P).natDegree = _; simp
    have hRp := smallBadMod_props h (fun v hv => (hM_mon F₁ v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
    have hv := (hvdc F₁ j₀ S).trans (splitVdCRhs_le_of_params hL (by omega) S hpack.1 hpack.2
      (by omega) (by change m_box / 14 ≤ m_box - 2 * (smallBadMod h F₁.1 j₀).natDegree; omega) h2j0 h2mb14)
    set r := m_box - Pstar.natDegree
    have hC1 : 1 ≤ C3fac := by dsimp only [C3fac]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 2) * (L : ℝ) by positivity]
    have hBs_len : S.Bs.length ≤ 2 * L := hpack.1
    have hpow_le : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (Char2Chowla.Part17a.irredSupp S.Qstar).card) *
        (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤
        C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
      rw [hQ1, pow_one, hQdeg, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; rw [neg_mul, neg_div, neg_le_neg_iff, mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show 3 * S.Bs.length + 2 ≤ 6 * L + 2 by omega))
    have h1 := Finset.single_le_sum (f := fun r' =>
        if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + vstar), P.natDegree = m_box - r'
        then C3fac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity)
      (show r ∈ Finset.Icc 1 (m_box / 2) from Finset.mem_Icc.mpr ⟨by dsimp only [r]; omega, by dsimp only [r]; omega⟩)
    rw [ite_eq_left ⟨Pstar, hPstar_sf, by dsimp only [r]; omega⟩] at h1
    have h2 := h1.trans (Finset.single_le_sum (f := fun v =>
        ∑ r' ∈ Finset.Icc 1 (m_box / 2),
          if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r'
          then C3fac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) hvstar)
    linarith
  calc _ ≤ (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, (Ctail / (m : ℝ) +
          ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
            if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r
            then C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt3) (by positivity)
    _ ≤ Ctail / (m : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
          ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = m_box - r)).card : ℝ) / (2 : ℝ) ^ d) *
          (C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hle1 : (1 / (2 : ℝ) ^ d) * (R3.card : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by positivity)]
            have := Finset.card_le_univ R3; rw [Char2Chowla.Part16.card_monic_deg_zmod2] at this; exact_mod_cast this
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, _
              ≤ (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R3)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun v _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                  ← mul_assoc, one_div_mul_eq_div]
                congr 3; apply congrArg Finset.card; ext F₁; simp
    _ ≤ Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
        refine add_le_add le_rfl ?_
        calc ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2), _
            ≤ ∑ _v ∈ V, ∑ r ∈ Finset.Icc 1 (m_box / 2),
                (5 / (m : ℝ)) * (C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) :=
              Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun r hr => by
                have hrm := Finset.mem_Icc.mp hr
                have hmr_pos : (0 : ℝ) < ((m_box - r : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box - r)
                refine mul_le_mul_of_nonneg_right ((card_monicDeg_exists_prime_deg_le (hv_lt_d v hv) (by omega) (by omega)).trans ?_) (by positivity)
                rw [div_le_div_iff₀ hmr_pos hm_pos, one_mul]; exact_mod_cast (by omega : m ≤ 5 * (m_box - r))))
          _ ≤ (V.card : ℝ) * ((5 / (m : ℝ)) * C3fac * Ggeom) := (Finset.sum_le_sum (fun _ _ => by
              simp_rw [← mul_assoc, ← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (geom_sum_rpow_half_le (6 * L + 2) (m_box / 2)) (by positivity))).trans_eq
                (by rw [Finset.sum_const, nsmul_eq_mul])
          _ ≤ (L : ℝ) * ((5 / (m : ℝ)) * C3fac * Ggeom) := mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)
          _ = _ := by ring

private theorem regime4_S1_sum_ge {L m d m_box j₀ hstar D₀ : ℕ}
    {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    {F₁ : Char2Chowla.Part16.MonicDeg d}
    (hM_mon : (F₁.1 + v₀).Monic ∧ (F₁.1 + v₀).natDegree = d)
    (hsqf : (Char2Chowla.Part17a.sqfullPart (F₁.1 + v₀)).natDegree ≤ hstar)
    (hsm : (j0SmoothSqf j₀ (F₁.1 + v₀)).natDegree ≤ D₀) :
    (m_box + 1) / 2 ≤ ∑ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v₀))).filter
      (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h)), P.natDegree := by
  set Ssf := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v₀))
  set S₁ := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h))
  have htot : d = (Char2Chowla.Part17a.sqfullPart (F₁.1 + v₀)).natDegree + ∑ P ∈ Ssf, P.natDegree := by
    have h1 := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hM_mon.1.ne_zero
    have hsfm := Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfreePart_ne_zero (F₁.1 + v₀))
    have hsqm := Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero (F₁.1 + v₀))
    have h2 : (F₁.1 + v₀).natDegree = (Char2Chowla.Part17a.sqfreePart (F₁.1 + v₀)).natDegree +
        (Char2Chowla.Part17a.sqfullPart (F₁.1 + v₀)).natDegree := by
      conv_lhs => rw [h1]; exact Polynomial.natDegree_mul hsfm.ne_zero hsqm.ne_zero
    have h3 : (Char2Chowla.Part17a.sqfreePart (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      rw [sqfreePart_eq_prod_irredSupp_aux]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun P hP =>
        Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero)
    rw [hM_mon.2] at h2; omega
  have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), P.natDegree) ≤ (badShiftPoly h).natDegree := by
    have hpr : ∀ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), Prime P :=
      fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
    have hle := Polynomial.natDegree_le_of_dvd ((Char2Chowla.Part17a.prod_primes_dvd_iff _ hpr (badShiftPoly h)).mpr
      (fun P hP => (Finset.mem_filter.mp hP).2)) (badShiftPoly_ne_zero h)
    rwa [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hpr P hP).ne_zero)] at hle
  have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) ≤ D₀ := by
    have hdeg : (j0SmoothSqf j₀ (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
      unfold j0SmoothSqf
      exact Polynomial.natDegree_prod_of_monic _ _ (fun P hP =>
        Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
    rw [← hdeg]; exact hsm
  have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪ Ssf.filter (fun P => P ∣ badShiftPoly h) := fun P hP => by
    by_cases h1 : P.natDegree ≤ j₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
    · by_cases h2 : P ∣ badShiftPoly h
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
  have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), P.natDegree) := by
    have hun : ∀ A B : Finset (ZMod 2)[X], (∑ P ∈ A ∪ B, P.natDegree) ≤ (∑ P ∈ A, P.natDegree) + ∑ P ∈ B, P.natDegree :=
      fun A B => by have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := Polynomial.natDegree); omega
    exact (Finset.sum_le_sum_of_subset hcov).trans ((hun _ _).trans (Nat.add_le_add_right (hun _ _) _))
  have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
  have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega)
  omega

private theorem regime4_pt_bound {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_ge : 12 * (6 * L + 4 + L) ≤ j₀)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2mb14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv₀ : v₀ ∈ fibreShifts h)
    {F₁ : Char2Chowla.Part16.MonicDeg d}
    (hM_mon : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d)
    (hn0 : ∀ v ∈ fibreShifts h, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀)
    (hn4bi : ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
      P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree))
    (hall_lt : ∀ P ∈ largePrimes h F₁.1 j₀, P.natDegree < (m_box + 1) / 2)
    (avg : Char2Chowla.Part16.MonicDeg d → ℝ)
    (hvdc : ∀ F₁ j, ∀ S : AdmissibleSplit h F₁.1 m_box j, avg F₁ ≤ splitVdCRhs S) :
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    avg F₁ ≤ (Ctail + 4) / (m : ℝ) +
      ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
        if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 := by
  intro Ctail C4bfac
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hRp := smallBadMod_props h (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
  set S₁ := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v₀))).filter
    (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h))
  have hS1_sub : S₁ ⊆ largePrimes h F₁.1 j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  have hS1_sum : (m_box + 1) / 2 ≤ ∑ P ∈ S₁, P.natDegree :=
    regime4_S1_sum_ge hL hm100 hmb hmd hR_sum (hM_mon v₀ hv₀) (hn0 v₀ hv₀).1 (hn0 v₀ hv₀).2
  have h3j0 : 3 * j₀ ≤ m_box / 4 := by nlinarith
  by_cases h4a : (S₁.filter (fun P => m_box / 3 < P.natDegree)).card ≤ 1
  · obtain ⟨T, hTS1, hTL, hTU⟩ := exists_divisor_in_window (by omega) hS1_sum
      (fun P hP => le_of_lt (hall_lt P (hS1_sub hP))) h4a
    let S := buildSplitOfTarget h (m_box := m_box) (j₀ := j₀) (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
      (by omega) (T := T) (hTS1.trans hS1_sub) hTL (by omega) (by omega)
      (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; omega)
    have hpack := greedyBinPack_largePrimes_bounds hL hKm hmb hdm hgap hj0_cap h F₁ hM_mon T
    have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree := Polynomial.natDegree_prod_of_monic T _ (fun P hP => by
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hS1_sub (hTS1 hP))
      exact Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1).ne_zero)
    have hQirred : Char2Chowla.Part17a.irredSupp S.Qstar = T :=
      irredSupp_prod_primes_aux T (fun P hP => by
        obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hS1_sub (hTS1 hP))
        exact Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1)
    have hω_le : T.card * j₀ ≤ m_box := by
      calc T.card * j₀ = ∑ _P ∈ T, j₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => by have := (Finset.mem_filter.mp (hTS1 hP)).2.1; omega)
        _ ≤ m_box := by omega
    have hv := (hvdc F₁ j₀ S).trans (splitVdCRhs_le_of_params hL (by omega) S hpack.1 hpack.2
      (by rw [hQirred]; have : T.card * 2 ≤ T.card * j₀ := Nat.mul_le_mul_left T.card (by omega); omega)
      (by change m_box / 14 ≤ m_box - 2 * (smallBadMod h F₁.1 j₀).natDegree; omega) h2j0 h2mb14)
    have hmain_le : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (Char2Chowla.Part17a.irredSupp S.Qstar).card) *
        (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤ 4 / (m : ℝ) := by
      rw [hQirred, hQdeg]
      have h2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
      have hpow1 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ T.card ≤ (2 : ℝ) ^ ((6 * L + 2 + L) * T.card) :=
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2L (by positivity)) _).trans_eq (by rw [← pow_add, ← pow_mul])
      have h12 : (6 * L + 2 + L) * T.card + m_box / 14 ≤ m_box - ∑ P ∈ T, P.natDegree := by
        have : 12 * ((6 * L + 2 + L) * T.card) ≤ m_box := by nlinarith
        omega
      have hprod_le : (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ T.card) *
          (2 : ℝ) ^ (-((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) ≤ 2 * (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) := by
        have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((6 * L + 2 + L) * T.card) := by exact_mod_cast Nat.one_le_two_pow
        have h12I : ((((6 * L + 2 + L) * T.card : ℕ) : ℤ) - ((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) ≤ -((m_box / 14 : ℕ) : ℤ) := by omega
        calc _ ≤ (2 * (2 : ℝ) ^ ((6 * L + 2 + L) * T.card)) * (2 : ℝ) ^ (-((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * (2 : ℝ) ^ ((((6 * L + 2 + L) * T.card : ℕ) : ℤ) - ((m_box - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) := by
              rw [mul_assoc, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg]
          _ ≤ 2 * (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left (by
              rw [← Real.rpow_intCast, ← Real.rpow_intCast]
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast h12I)) (by norm_num)
      have h2m : (2 : ℝ) * (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)) ≤
          2 * (m : ℝ) ^ (-((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℤ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [← Real.rpow_intCast, ← Real.rpow_intCast]
        have hBs_len : S.Bs.length ≤ 2 * L := hpack.1
        have hEge : 2 ^ (3 * S.Bs.length + 2) ≤ 2 ^ (6 * L + 3) + 8 :=
          (Nat.pow_le_pow_right (by norm_num) (show 3 * S.Bs.length + 2 ≤ 6 * L + 3 by omega)).trans (by omega)
        have hEgeR : ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ) ≤ ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ) := by exact_mod_cast hEge
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by push_cast at hEgeR ⊢; linarith)
      calc _ ≤ (2 * (m : ℝ) ^ (-((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (by positivity) (hprod_le.trans ((mul_le_mul_of_nonneg_left h2mb14 (by norm_num)).trans h2m)) (by positivity)
        _ = (2 : ℝ) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) * (1 / (m : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
            congr 1; rw [Int.cast_neg, Int.cast_natCast,
              show -((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ) * (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) = -1 by field_simp,
              Real.rpow_neg_one, one_div]
        _ ≤ 4 / (m : ℝ) := by
            have h21 : (2 : ℝ) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤ 2 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (div_le_one_of_le₀
                (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)
            rw [show (4 : ℝ) / (m : ℝ) = 4 * (1 / (m : ℝ)) by ring]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
        if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    rw [add_div]; linarith
  · push Not at h4a
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp h4a
    have hP1m := Finset.mem_filter.mp hP₁; have hP2m := Finset.mem_filter.mp hP₂
    have hP1sf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP1m.1).1).1
    have hP2sf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP2m.1).1).1
    have hsum_lt : P₁.natDegree + P₂.natDegree < m_box := by
      by_contra hge; push Not at hge; exact hn4bi ⟨P₁, hP1sf, P₂, hP2sf, hne, by omega, by omega, hge⟩
    let S := buildSplitOfTarget h (m_box := m_box) (j₀ := j₀) (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)
      (by omega) (T := {P₁, P₂})
      (fun P hP => (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ hS1_sub hP1m.1) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hS1_sub hP2m.1))
      (by rw [Finset.sum_pair hne]; omega) (by rw [Finset.sum_pair hne]; exact hsum_lt)
      (by rw [Finset.sum_pair hne]; omega) (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; omega)
    have hpack := greedyBinPack_largePrimes_bounds hL hKm hmb hdm hgap hj0_cap h F₁ hM_mon {P₁, P₂}
    have hP1p := Char2Chowla.Part17a.prime_of_mem_irredSupp hP1sf
    have hP2p := Char2Chowla.Part17a.prime_of_mem_irredSupp hP2sf
    have hQdeg : S.Qstar.natDegree = P₁.natDegree + P₂.natDegree := by
      change (∏ P ∈ ({P₁, P₂} : Finset _), P).natDegree = _
      rw [Finset.prod_pair hne, Polynomial.natDegree_mul hP1p.ne_zero hP2p.ne_zero]
    have hQ2 : (Char2Chowla.Part17a.irredSupp S.Qstar).card = 2 := by
      change (Char2Chowla.Part17a.irredSupp (∏ P ∈ ({P₁, P₂} : Finset _), P)).card = 2
      rw [irredSupp_prod_primes_aux {P₁, P₂} (fun P hP => (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ hP1p) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hP2p)),
        Finset.card_pair hne]
    have hv := (hvdc F₁ j₀ S).trans (splitVdCRhs_le_of_params hL (by omega) S hpack.1 hpack.2
      (by omega) (by change m_box / 14 ≤ m_box - 2 * (smallBadMod h F₁.1 j₀).natDegree; omega) h2j0 h2mb14)
    set r := m_box - (P₁.natDegree + P₂.natDegree)
    have hC1 : 1 ≤ C4bfac := by dsimp only [C4bfac]; linarith [sq_nonneg ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ))]
    have hBs_len : S.Bs.length ≤ 2 * L := hpack.1
    have hmain : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (Char2Chowla.Part17a.irredSupp S.Qstar).card) *
        (2 : ℝ) ^ (-((m_box - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤
        C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
      rw [hQ2, hQdeg, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; rw [neg_mul, neg_div, neg_le_neg_iff, mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show 3 * S.Bs.length + 2 ≤ 6 * L + 2 by omega))
    have hterm1 := Finset.single_le_sum (f := fun p₁ =>
        if ∃ Q₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ Q₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
            Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = m_box - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity)
      (show P₁.natDegree ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3) from Finset.mem_Icc.mpr ⟨by omega, by dsimp only [r]; omega⟩)
    rw [ite_eq_left ⟨P₁, hP1sf, P₂, hP2sf, hne, rfl, by dsimp only [r]; omega⟩] at hterm1
    have hterm2 := hterm1.trans (Finset.single_le_sum (f := fun r' =>
        ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r' - m_box / 3),
          if ∃ Q₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ Q₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
              Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = m_box - r' - p₁
          then C4bfac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      (show r ∈ Finset.Icc 1 (m_box / 2) from Finset.mem_Icc.mpr ⟨by dsimp only [r]; omega, by dsimp only [r]; omega⟩))
    rw [add_div]; linarith [show (0 : ℝ) ≤ 4 / (m : ℝ) by positivity]

private theorem regime4_L1_bound {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    {h : Fin L → (ZMod 2)[X]} {v₀ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_ge : 12 * (6 * L + 4 + L) ≤ j₀)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2mb14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv₀ : v₀ ∈ fibreShifts h)
    (hv0_lt : v₀.natDegree < d)
    (hM_mon : ∀ F₁ : Char2Chowla.Part16.MonicDeg d, ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d)
    (avg : Char2Chowla.Part16.MonicDeg d → ℝ)
    (hvdc : ∀ F₁ j, ∀ S : AdmissibleSplit h F₁.1 m_box j, avg F₁ ≤ splitVdCRhs S) :
    let V := fibreShifts h
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let R4 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
      (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
      ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
        P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
      ∀ P ∈ largePrimes h F₁.1 j₀, P.natDegree < (m_box + 1) / 2)
    (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁ ≤ (Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ) := by
  intro V Ctail C4bfac Ggeom R4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hmb3_pos : (0 : ℝ) < ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box / 3)
  calc _ ≤ (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, ((Ctail + 4) / (m : ℝ) +
          ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
            if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
                P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁
            then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ hF₁ => by
          have hm : (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
              ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
                P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
              ∀ P ∈ largePrimes h F₁.1 j₀, P.natDegree < (m_box + 1) / 2 := by
            simpa only [R4, Finset.mem_filter, Finset.mem_univ, true_and] using hF₁
          exact regime4_pt_bound hL hm100 hKm hmb hmd hdm hgap hj0_ge hR_sum hj0_cap h2j0 h2mb14 hv₀
            (hM_mon F₁) hm.1 hm.2.1 hm.2.2 avg hvdc)) (by positivity)
    _ ≤ (Ctail + 4) / (m : ℝ) + ∑ r ∈ Finset.Icc 1 (m_box / 2), ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
          ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
              P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁)).card : ℝ) / (2 : ℝ) ^ d) *
          (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hle1 : (1 / (2 : ℝ) ^ d) * (R4.card : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by positivity)]
            have := Finset.card_le_univ R4; rw [Char2Chowla.Part16.card_monic_deg_zmod2] at this; exact_mod_cast this
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, _
              ≤ (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R4)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun p₁ _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
                  ← mul_assoc, one_div_mul_eq_div]
                congr 3; apply congrArg Finset.card; ext F₁; simp
    _ ≤ (Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ) := by
        refine add_le_add le_rfl ?_
        have hinner : ∀ r ∈ Finset.Icc 1 (m_box / 2),
            (∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3),
              ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
                (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
                  P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = m_box - r - p₁)).card : ℝ) / (2 : ℝ) ^ d) *
              (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))) ≤
            (26 / (m : ℝ)) * (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := fun r hr => by
          have hrm := Finset.mem_Icc.mp hr; rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ∑ p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3), _
              ≤ ∑ _p₁ ∈ Finset.Icc (m_box / 3) (m_box - r - m_box / 3), 1 / ((m_box / 3 : ℕ) : ℝ) ^ 2 :=
                Finset.sum_le_sum (fun p₁ hp₁ => by
                  have hm1 := Finset.mem_Icc.mp hp₁
                  refine (card_monicDeg_exists_two_primes_deg_le hv0_lt (by omega) (by omega) (by omega)).trans ?_
                  rw [sq]; exact one_div_le_one_div_of_le (mul_pos hmb3_pos hmb3_pos)
                    (mul_le_mul (by exact_mod_cast hm1.1) (by exact_mod_cast (by omega : m_box / 3 ≤ m_box - r - p₁)) (by positivity) (by positivity)))
            _ = (((Finset.Icc (m_box / 3) (m_box - r - m_box / 3)).card : ℕ) : ℝ) / ((m_box / 3 : ℕ) : ℝ) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 26 / (m : ℝ) := by
                rw [div_le_div_iff₀ (pow_pos hmb3_pos 2) hm_pos]
                have hcard_le : ((Finset.Icc (m_box / 3) (m_box - r - m_box / 3)).card : ℝ) ≤ (m_box : ℝ) := by
                  rw [Nat.card_Icc]; exact_mod_cast (by omega : m_box - r - m_box / 3 + 1 - m_box / 3 ≤ m_box)
                have hmb3 : (m_box : ℝ) ≤ 4 * ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : m_box ≤ 4 * (m_box / 3))
                have hm2b : (m : ℝ) ≤ 6 * ((m_box / 3 : ℕ) : ℝ) + 6 := by exact_mod_cast (by omega : m ≤ 6 * (m_box / 3) + 6)
                have hm7 : (m : ℝ) ≤ 25 * ((m_box / 3 : ℕ) : ℝ) / 4 := by
                  have : 4 * m ≤ 25 * (m_box / 3) := by omega
                  have : (4 : ℝ) * (m : ℝ) ≤ 25 * ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast this
                  linarith
                nlinarith [show (0 : ℝ) ≤ ((m_box / 3 : ℕ) : ℝ) by positivity]
        calc _ ≤ ∑ r ∈ Finset.Icc 1 (m_box / 2), (26 / (m : ℝ)) * (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) :=
              Finset.sum_le_sum hinner
          _ = (26 / (m : ℝ)) * C4bfac * ∑ r ∈ Finset.Icc 1 (m_box / 2), (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
              simp_rw [← mul_assoc, ← Finset.mul_sum]
          _ ≤ (26 / (m : ℝ)) * C4bfac * Ggeom := mul_le_mul_of_nonneg_left (geom_sum_rpow_half_le (6 * L + 2) (m_box / 2)) (by positivity)
          _ = _ := by ring

private theorem sum_avg_le_six_regimes_aux {d : ℕ}
    (U0 U1 U2 U4bi R3 R4 : Finset (Char2Chowla.Part16.MonicDeg d))
    (avg : Char2Chowla.Part16.MonicDeg d → ℝ)
    (havg1 : ∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1)
    (hcov : ∀ F₁, F₁ ∈ U0 ∨ F₁ ∈ U1 ∨ F₁ ∈ U2 ∨ F₁ ∈ U4bi ∨ F₁ ∈ R3 ∨ F₁ ∈ R4) :
    (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁ ≤
      (U0.card : ℝ) / (2 : ℝ) ^ d + (U1.card : ℝ) / (2 : ℝ) ^ d + (U2.card : ℝ) / (2 : ℝ) ^ d +
      (U4bi.card : ℝ) / (2 : ℝ) ^ d + (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, avg F₁ +
      (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁ := by
  have hpt : ∀ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁ ≤
      (if F₁ ∈ U0 then 1 else 0) + (if F₁ ∈ U1 then 1 else 0) + (if F₁ ∈ U2 then 1 else 0) +
      (if F₁ ∈ U4bi then 1 else 0) + (if F₁ ∈ R3 then avg F₁ else 0) + (if F₁ ∈ R4 then avg F₁ else 0) := fun F₁ => by
    have hnn := (havg1 F₁).1; have hle1 := (havg1 F₁).2
    have h0n : (0 : ℝ) ≤ if F₁ ∈ U0 then 1 else 0 := by split_ifs <;> norm_num
    have h1n : (0 : ℝ) ≤ if F₁ ∈ U1 then 1 else 0 := by split_ifs <;> norm_num
    have h2n : (0 : ℝ) ≤ if F₁ ∈ U2 then 1 else 0 := by split_ifs <;> norm_num
    have h4n : (0 : ℝ) ≤ if F₁ ∈ U4bi then 1 else 0 := by split_ifs <;> norm_num
    have hr3n : (0 : ℝ) ≤ if F₁ ∈ R3 then avg F₁ else 0 := by split_ifs <;> linarith
    have hr4n : (0 : ℝ) ≤ if F₁ ∈ R4 then avg F₁ else 0 := by split_ifs <;> linarith
    rcases hcov F₁ with h | h | h | h | h | h
    · rw [ite_eq_left h]; linarith
    · rw [ite_eq_left h]; linarith
    · rw [ite_eq_left h]; linarith
    · rw [ite_eq_left h]; linarith
    · rw [ite_eq_left h]; linarith
    · rw [ite_eq_left h]; linarith
  have hsum_ite_one : ∀ U : Finset (Char2Chowla.Part16.MonicDeg d),
      (1 / (2 : ℝ) ^ d) * (∑ F₁ : Char2Chowla.Part16.MonicDeg d, if F₁ ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) / (2 : ℝ) ^ d := fun U => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.univ_inter, one_div_mul_eq_div]
  have hsum_ite_avg : ∀ U : Finset (Char2Chowla.Part16.MonicDeg d),
      (1 / (2 : ℝ) ^ d) * (∑ F₁ : Char2Chowla.Part16.MonicDeg d, if F₁ ∈ U then avg F₁ else 0) =
      (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ U, avg F₁ := fun U => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁
      ≤ (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d,
          ((if F₁ ∈ U0 then 1 else 0) + (if F₁ ∈ U1 then 1 else 0) + (if F₁ ∈ U2 then 1 else 0) +
           (if F₁ ∈ U4bi then 1 else 0) + (if F₁ ∈ R3 then avg F₁ else 0) + (if F₁ ∈ R4 then avg F₁ else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hpt F₁)) (by positivity)
    _ = _ := by simp only [Finset.sum_add_distrib, mul_add, hsum_ite_one, hsum_ite_avg]

private theorem unified_regime_large_m_aux {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    {h : Fin L → (ZMod 2)[X]}
    (hL : 1 ≤ L) (hK1 : 1 ≤ K_eff) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_ge : 12 * (6 * L + 4 + L) ≤ j₀)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m_box / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4) (hj0_sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ))
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2hst : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk0 : (2 : ℝ) ^ (-(1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) * (D₀ : ℝ)) *
      Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ ((1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    (h2mb14 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv_lt_d : ∀ v ∈ fibreShifts h, v.natDegree < d)
    (avg : Char2Chowla.Part16.MonicDeg d → ℝ)
    (havg1 : ∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1)
    (hvdc : ∀ F₁ j, ∀ S : AdmissibleSplit h F₁.1 m_box j, avg F₁ ≤ splitVdCRhs S) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
        (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁ ≤
      (L : ℝ) * (Csqf + 1) / (m : ℝ) + 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) +
      2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) + 72 * (K_eff : ℝ) / (m : ℝ) +
      (Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ)) +
      ((Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ)) := by
  intro V Csqf Creg2 Ctail Ggeom C3fac C4bfac
  have hM_mon : ∀ F₁ : Char2Chowla.Part16.MonicDeg d, ∀ v ∈ V, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d := fun F₁ v hv => by
    have hvd := hv_lt_d v hv
    have hlt : v.degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShifts_card_pos hL h)
  obtain ⟨hD0, hD1, hD2, hD4bi⟩ := regime012_4bi_density_bounds hL hK1 hm100 hKm hmb hmd hdm hgap
    hj0_cap hj0_sq h2hst hrk0 hv_lt_d hv₀
  have hR3 := regime3_L1_bound hL hm100 hKm hmb hmd hdm hgap hR_sum hj0_cap h2j0 h2mb14 hv_lt_d hM_mon avg hvdc
  have hR4 := regime4_L1_bound hL hm100 hKm hmb hmd hdm hgap hj0_ge hR_sum hj0_cap h2j0 h2mb14 hv₀
    (hv_lt_d v₀ hv₀) hM_mon avg hvdc
  set U0 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
    ∃ v ∈ V, hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ∨ D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree)
  set U1 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
    ∃ v ∈ V, ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)
  set U2 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
    ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
      (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))
  set U4bi := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
    ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
      P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree)
  set R3 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
    (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
    (∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree < m_box) ∧
    (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
    ∃ P ∈ largePrimes h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree)
  set R4 := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
    (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
    ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
      P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
    ∀ P ∈ largePrimes h F₁.1 j₀, P.natDegree < (m_box + 1) / 2)
  have hcov : ∀ F₁ : Char2Chowla.Part16.MonicDeg d,
      F₁ ∈ U0 ∨ F₁ ∈ U1 ∨ F₁ ∈ U2 ∨ F₁ ∈ U4bi ∨ F₁ ∈ R3 ∨ F₁ ∈ R4 := fun F₁ => by
    by_cases h0 : F₁ ∈ U0; · exact Or.inl h0
    by_cases h1 : F₁ ∈ U1; · exact Or.inr (Or.inl h1)
    by_cases h2 : F₁ ∈ U2; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h4bi : F₁ ∈ U4bi; · exact Or.inr (Or.inr (Or.inr (Or.inl h4bi)))
    have hn0' : ∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀ := fun v hv =>
      ⟨by by_contra hgt; push Not at hgt; exact h0 (by simpa only [U0, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨v, hv, Or.inl hgt⟩),
       by by_contra hgt; push Not at hgt; exact h0 (by simpa only [U0, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨v, hv, Or.inr hgt⟩)⟩
    have hn1' : ∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree < m_box := fun v hv P hP => by
      by_contra hge; push Not at hge; exact h1 (by simpa only [U1, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨v, hv, P, hP, hge⟩)
    have hn2' : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree)) := fun v₁ hv₁ v₂ hv₂ hne ⟨hA, hB⟩ =>
      h2 (by simpa only [U2, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨v₁, hv₁, v₂, hv₂, hne, hA, hB⟩)
    by_cases h3 : ∃ P ∈ largePrimes h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa only [R3, Finset.mem_filter, Finset.mem_univ, true_and] using ⟨hn0', hn1', hn2', h3⟩)))))
    · push Not at h3
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        simpa only [R4, Finset.mem_filter, Finset.mem_univ, true_and] using
          ⟨hn0', fun hex => h4bi (by simpa only [U4bi, Finset.mem_filter, Finset.mem_univ, true_and] using hex), h3⟩)))))
  have hD0' : (U0.card : ℝ) / (2 : ℝ) ^ d ≤ (L : ℝ) * (Csqf + 1) / (m : ℝ) := hD0
  have hD1' : (U1.card : ℝ) / (2 : ℝ) ^ d ≤ 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) := hD1
  have hD2' : (U2.card : ℝ) / (2 : ℝ) ^ d ≤ 2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) := hD2
  have hD4bi' : (U4bi.card : ℝ) / (2 : ℝ) ^ d ≤ 72 * (K_eff : ℝ) / (m : ℝ) := hD4bi
  have hR3' : (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R3, avg F₁ ≤ Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
    have hR3eq : R3 = (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
        (∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree < m_box) ∧
        (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))) ∧
        ∃ P ∈ largePrimes h F₁.1 j₀, (m_box + 1) / 2 ≤ P.natDegree) := by
      ext F₁; simp only [R3, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hR3eq]; exact hR3
  have hR4' : (1 / (2 : ℝ) ^ d) * ∑ F₁ ∈ R4, avg F₁ ≤ (Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ) := by
    have hR4eq : R4 = (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁.1 + v)).natDegree ≤ D₀) ∧
        ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
          P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ∧
        ∀ P ∈ largePrimes h F₁.1 j₀, P.natDegree < (m_box + 1) / 2) := by
      ext F₁; simp only [R4, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hR4eq]; exact hR4
  exact (sum_avg_le_six_regimes_aux U0 U1 U2 U4bi R3 R4 avg havg1 hcov).trans (by linarith)

/-- Unified Regime 0–4 `L¹` average bound on `MonicDeg d` for ANY fibre average `avg : MonicDeg d → ℝ`
that is bounded by `1` everywhere and by `splitVdCRhs S` whenever an `AdmissibleSplit` exists! -/
theorem unified_regime_L1_bound {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) :
    ∃ C > 0, ∀ m d m_box K_eff : ℕ, 1 ≤ K_eff → 20 * L * K_eff ≤ m →
      m / 2 ≤ m_box → m_box ≤ d + 1 → d ≤ m → d + 1 - m_box ≤ 2 * K_eff →
      ∀ avg : Char2Chowla.Part16.MonicDeg d → ℝ,
        (∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1) →
        (∀ F₁ j₀, ∀ S : AdmissibleSplit h F₁.1 m_box j₀, avg F₁ ≤ splitVdCRhs S) →
        (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁ ≤
          C * (K_eff : ℝ) / (m : ℝ) := by
  set V := fibreShifts h; set H_max := shiftMaxDeg h; set D_bad := (badShiftPoly h).natDegree
  obtain ⟨M₀, hM0_ge, hM0_spec⟩ := exists_large_m_params L D_bad H_max hL
  set Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
    64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
      (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
  set Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
  set Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
  set C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
  set C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
  set C : ℝ := (M₀ : ℝ) + (L : ℝ) * (Csqf + 1) + 6 * (L : ℝ) + 2560 * Creg2 + 72 +
    2 * Ctail + 4 + 5 * (L : ℝ) * C3fac * Ggeom + 26 * C4bfac * Ggeom
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
    linarith)
  have hR2nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have := eulerFacSq_nonneg (p.1 + p.2); positivity)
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
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by nlinarith : 0 < m)
  have hK1R : (1 : ℝ) ≤ (K_eff : ℝ) := by exact_mod_cast hK1
  by_cases hmM : m < M₀
  · have h1 : (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁ ≤ 1 := by
      calc _ ≤ (1 / (2 : ℝ) ^ d) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg d, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (havg1 F₁).2)) (by positivity)
        _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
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
  obtain ⟨hj0_ge, hR_sum, hj0_cap, h2j0, h2hst, hrk0, h2mb14, hj0_sq, _⟩ := hM0_spec m d m_box hmM hmb hmd hdm
  have hv_lt_d : ∀ v ∈ V, v.natDegree < d := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; have := (split_deg_le_shiftMaxDeg h i).2; omega
  have hbig : (1 / (2 : ℝ) ^ d) * ∑ F₁ : Char2Chowla.Part16.MonicDeg d, avg F₁ ≤
      (L : ℝ) * (Csqf + 1) / (m : ℝ) + 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) +
      2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) + 72 * (K_eff : ℝ) / (m : ℝ) +
      (Ctail / (m : ℝ) + 5 * (L : ℝ) * C3fac * Ggeom / (m : ℝ)) +
      ((Ctail + 4) / (m : ℝ) + 26 * C4bfac * Ggeom / (m : ℝ)) :=
    unified_regime_large_m_aux hL hK1 (by omega) hKm hmb hmd hdm hgap hj0_ge hR_sum hj0_cap hj0_sq
      h2j0 h2hst hrk0 h2mb14 hv_lt_d avg havg1 hvdc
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

/-! ## §4. Headline Theorems (Wave 130-B Theorem 1.4) -/

/-- **Theorem 1.4 (Top-Slice Form)**: For any `L ≥ 1` and injective `h : Fin L → (ZMod 2)[X]`,
there exists `C > 0` such that for all `1 ≤ K` and `20 * L * K ≤ m`,
`sliceL1Avg h m K ≤ C * K / m`. -/
theorem thm_complete_char2_chowla_slice (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ m K : ℕ, 1 ≤ K → 20 * L * K ≤ m →
      sliceL1Avg h m K ≤ C * (K : ℝ) / (m : ℝ) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := unified_regime_L1_bound hL h
  set M_H := 4 * shiftMaxDeg h + 20
  refine ⟨C₀ + (M_H : ℝ), by positivity, fun m K hK1 hKm => ?_⟩
  by_cases hm_small : m < M_H
  · refine (sliceL1Avg_le_one h m K).trans ?_
    rw [le_div_iff₀ (by exact_mod_cast (by nlinarith : 0 < m) : (0 : ℝ) < (m : ℝ)), one_mul]
    have hm_le : (m : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast le_of_lt hm_small
    have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    nlinarith
  · push Not at hm_small
    have h20K : 20 * K ≤ m := by nlinarith
    have hb := hC₀ m (m - K) (m - (2 * K - 1)) K hK1 hKm (by omega) (by omega) (by omega) (by omega)
      (fun F₁ => (|evenFibreSum h m F₁.1| : ℝ) / (2 : ℝ) ^ m)
      (fun F₁ => ⟨by positivity, abs_evenFibreSum_div_le_one h m F₁.1⟩)
      (fun F₁ j₀ S => even_avg_le_splitVdCRhs hinj hK1 (by dsimp only [M_H] at hm_small; omega)
        (by dsimp only [M_H] at hm_small; omega) S)
    refine hb.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- **Theorem 1.4 (Full Even-Degree `L¹` Fibre Form)**:
`∃ C > 0, ∀ m ≥ 1, evenFullSpaceFibreL1 h m ≤ C / m`. -/
theorem thm_complete_char2_chowla_even (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → evenFullSpaceFibreL1 h m ≤ C / (m : ℝ) := by
  obtain ⟨C_sl, hCsl_pos, hCsl⟩ := thm_complete_char2_chowla_slice L hL h hinj
  obtain ⟨M₀, _, hM0⟩ := exists_large_m_params L 0 0 hL
  refine ⟨2 * C_sl + 4 + (M₀ : ℝ), by positivity, fun m hm1 => ?_⟩
  by_cases hmM : m < M₀
  · refine (evenFullSpaceFibreL1_le_one h m).trans ?_
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), one_mul]
    have : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hmM
    linarith
  · push Not at hmM
    set K₀ := m / (20 * L)
    have hK0_le : K₀ ≤ m := Nat.div_le_self m (20 * L)
    have hK0_pos : 1 ≤ K₀ := Nat.div_pos (by omega) (by omega)
    have h1 := evenFullSpaceFibreL1_le_sum_slices h hm1
    have hsplit : (∑ K ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ K * sliceL1Avg h m K) =
        (∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K * sliceL1Avg h m K) +
        (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K * sliceL1Avg h m K) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun K h1' h2' => by
        have := Finset.mem_Icc.mp h1'; have := Finset.mem_Icc.mp h2'; omega))]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext K; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hhead : (∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K * sliceL1Avg h m K) ≤ 2 * C_sl / (m : ℝ) := by
      calc _ ≤ ∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K * (C_sl * (K : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum (fun K hK => by
              have hKm' := Finset.mem_Icc.mp hK
              refine mul_le_mul_of_nonneg_left (hCsl m K hKm'.1 ?_) (by positivity)
              have := Nat.mul_div_le m (20 * L); exact (Nat.mul_le_mul_left (20 * L) hKm'.2).trans this)
        _ = (C_sl / (m : ℝ)) * ∑ K ∈ Finset.Icc 1 K₀, (K : ℝ) * (1 / 2 : ℝ) ^ K := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (C_sl / (m : ℝ)) * 2 := mul_le_mul_of_nonneg_left (sum_k_two_pow_neg_le K₀) (by positivity)
        _ = 2 * C_sl / (m : ℝ) := by ring
    have htail : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K * sliceL1Avg h m K) ≤ 1 / (m : ℝ) := by
      have hgeom_tail : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K) ≤ (1 / 2 : ℝ) ^ K₀ := by
        have hshift : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K) =
            (1 / 2 : ℝ) ^ (K₀ + 1) * ∑ j ∈ Finset.range (m - K₀), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun K _ => K - (K₀ + 1)) (fun K hK => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hK; omega))
            (fun a ha b hb h' => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
            (fun j hj => ⟨K₀ + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun K hK => by rw [← pow_add]; congr 1; have := Finset.mem_Icc.mp hK; omega)
        rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - K₀) := by positivity
        rw [show (1 / 2 : ℝ) ^ (K₀ + 1) * (((1 / 2 : ℝ) ^ (m - K₀) - 1) / (1 / 2 - 1)) =
            (1 / 2 : ℝ) ^ K₀ * (1 - (1 / 2 : ℝ) ^ (m - K₀)) by rw [pow_succ]; ring]
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K₀ by positivity]
      have hK0_inv : (1 / 2 : ℝ) ^ K₀ ≤ 1 / (m : ℝ) := by
        have h9 := (hM0 m m m hmM (by omega) (by omega) le_rfl).2.2.2.2.2.2.2.2
        rw [_root_.zpow_neg, _root_.zpow_natCast, ← _root_.one_div, ← _root_.one_div_pow] at h9
        exact h9
      calc _ ≤ ∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K :=
            Finset.sum_le_sum (fun K _ => (mul_le_mul_of_nonneg_left (sliceL1Avg_le_one h m K) (by positivity)).trans_eq (mul_one _))
        _ ≤ (1 / 2 : ℝ) ^ K₀ := hgeom_tail
        _ ≤ 1 / (m : ℝ) := hK0_inv
    have h0term : 1 / (2 : ℝ) ^ m ≤ 1 / (m : ℝ) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.lt_two_pow_self.le
    calc evenFullSpaceFibreL1 h m
        ≤ 1 / (2 : ℝ) ^ m + (2 * C_sl / (m : ℝ) + 1 / (m : ℝ)) := by linarith
      _ ≤ (2 * C_sl + 4 + (M₀ : ℝ)) / (m : ℝ) := by
          rw [show (2 * C_sl + 4 + (M₀ : ℝ)) / (m : ℝ) =
            2 * C_sl / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) + 2 / (m : ℝ) + (M₀ : ℝ) / (m : ℝ) by ring]
          have : (0 : ℝ) ≤ (M₀ : ℝ) / (m : ℝ) := by positivity
          have : (0 : ℝ) ≤ 2 / (m : ℝ) := by positivity
          linarith

/-- **Theorem 1.4 (Full Odd-Degree `L¹` Fibre Form)**:
`∃ C > 0, ∀ m ≥ 1, oddFullSpaceFibreL1 h m ≤ C / m`. -/
theorem thm_complete_char2_chowla_odd (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ m : ℕ, 1 ≤ m → oddFullSpaceFibreL1 h m ≤ C / (m : ℝ) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := unified_regime_L1_bound hL h
  set M_H := 20 * L + shiftMaxDeg h + 4
  refine ⟨C₀ + (M_H : ℝ), by positivity, fun m hm1 => ?_⟩
  by_cases hm_small : m < M_H
  · refine (oddFullSpaceFibreL1_le_one h m).trans ?_
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), one_mul]
    have : (m : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast le_of_lt hm_small
    linarith
  · push Not at hm_small
    have hb := hC₀ m m (m + 1) 1 le_rfl (by dsimp only [M_H] at hm_small; omega)
      (by omega) le_rfl le_rfl (by omega)
      (fun F₁ => (|oddFibreSum h m F₁.1| : ℝ) / (2 : ℝ) ^ (m + 1))
      (fun F₁ => ⟨by positivity, abs_oddFibreSum_div_le_one h m F₁.1⟩)
      (fun F₁ j₀ S => odd_avg_le_splitVdCRhs hinj (by dsimp only [M_H] at hm_small; omega) S)
    simp only [Nat.cast_one, mul_one] at hb
    refine hb.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- **Theorem 1.4 (Full-Space `L¹` Fibre Form, All Parities)**:
`∃ C > 0, ∀ n ≥ 1, fullSpaceFibreL1 h n ≤ C / n`. -/
theorem thm_complete_char2_chowla_full (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → fullSpaceFibreL1 h n ≤ C / (n : ℝ) := by
  obtain ⟨Ce, hCe_pos, hCe⟩ := thm_complete_char2_chowla_even L hL h hinj
  obtain ⟨Co, hCo_pos, hCo⟩ := thm_complete_char2_chowla_odd L hL h hinj
  refine ⟨3 * max Ce Co + 2, by positivity, fun n hn1 => ?_⟩
  unfold fullSpaceFibreL1
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hm1 : 1 ≤ n / 2 := by obtain ⟨k, hk⟩ := hev; omega
    have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
    refine (hCe (n / 2) hm1).trans ?_
    rw [div_le_div_iff₀ hhalf_pos (by positivity)]
    have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by obtain ⟨k, hk⟩ := hev; exact_mod_cast (by omega : n ≤ 3 * (n / 2))
    have hCe_le : Ce ≤ max Ce Co := le_max_left _ _
    nlinarith
  · rw [ite_eq_right hev]
    by_cases hn1' : n = 1
    · subst hn1'; refine (oddFullSpaceFibreL1_le_one h 0).trans ?_
      simp; have : 0 ≤ max Ce Co := le_trans hCe_pos.le (le_max_left _ _); linarith
    · have hm1 : 1 ≤ n / 2 := by omega
      have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
      refine (hCo (n / 2) hm1).trans ?_
      rw [div_le_div_iff₀ hhalf_pos (by positivity)]
      have h3 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
      have hCo_le : Co ≤ max Ce Co := le_max_right _ _
      nlinarith

/-- **Theorem 1.4 (Full-Space Ordinary-Average Characteristic-2 Chowla Conjecture, All `L ≥ 1`, All Shifts)**:
For every `L ≥ 1` and every injective `h : Fin L → (ZMod 2)[X]`, there exists `C > 0` such that
`|(1 / 2^n) ∑_{F ∈ MonicDeg n} ∏_{i : Fin L} μ(F + h i)| ≤ C / n` for all `n ≥ 1`. -/
theorem thm_complete_char2_chowla_corr (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → |fullSpaceCorr h n| ≤ C / (n : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := thm_complete_char2_chowla_full L hL h hinj
  exact ⟨C, hCpos, fun n hn => (abs_fullSpaceCorr_le_fullSpaceFibreL1 h hn).trans (hC n hn)⟩

end Char2Chowla.Part24b2
