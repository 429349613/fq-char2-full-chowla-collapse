/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25a2ADensities
import Char2Chowla.Part24b1MultiFibreVdC
import Char2Chowla.Part24b2CompleteChar2Chowla

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25a2: Isotropic Short-Interval Chowla (`θ_0 = 1`) & Frobenius-Kernel Wall

Formalizes Crown Jewel A2 over `(ZMod 2)[X]`:
1. `anisoFibreL1`: fibrewise `L¹` average of `∏ μ(F + h_j)` over `anisoBox Astar Bstar H0 H1`.
2. `obstruction_isotropic_wall_frob_kernel_trivial`: exact `[R]` wall — `α + β ≤ deg P`
   collapses `frobNormSubspace α β P = {(0, 0)}` identically.
3. `anisoFibre_le_splitVdCRhs`: odd-degree short-interval sub-box VdC bridge.
4. `shortInterval_greedy_4a_target`, `exists_short_interval_params`, and `shortInterval_regime_assembly`:
   reusable Regime 0–4 short-interval engine shared with `Part25a3AnisotropicThreeFourths`.
5. `thm_isotropic_short_interval_chowla`: unconditional isotropic short-interval Chowla (`θ_0 = 1`,
   `O_h((Δ + 1) / (2 * m + 1))` for all `6 * Δ ≤ 2 * m + 1`).

Every declaration is `≤ 145` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25a2

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B1
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25a1
open Char2Chowla.Part25a2A
open scoped Classical

/-! ## §1. Anisotropic Fibre `L¹` Average, Exact `[R]` Wall, & Sub-Box VdC Bridge -/

/-- Fibrewise `L¹` average of `∏_i μ(F + h_i)` over the anisotropic box `(A* + V_{H0}) × (B* + V_{H1})`. -/
noncomputable def anisoFibreL1 {L : ℕ} (h : Fin L → (ZMod 2)[X])
    (Astar Bstar : (ZMod 2)[X]) (H0 H1 : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ shortInterval Bstar H1,
    (|∑ F₀ ∈ shortInterval Astar H0,
      ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| : ℝ) / (2 : ℝ) ^ H0

/-- **Exact `[R]` Wall**: when `α + β ≤ deg P` (`P.Monic`), `Y_FN(P) = {(0, 0)}` identically. -/
theorem obstruction_isotropic_wall_frob_kernel_trivial {α β : ℕ} (_hbal : α = β ∨ α = β + 1)
    {P : (ZMod 2)[X]} (_hPm : P.Monic) (hbig : α + β ≤ P.natDegree) :
    frobNormSubspace α β P = {(0, 0)} := by
  have hsub0 : α + β - P.natDegree = 0 := by omega
  unfold frobNormSubspace
  rw [hsub0]
  ext δ
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    have hw0 : w.1 = 0 := by
      have hm := Polynomial.mem_degreeLT.mp w.2
      rw [Polynomial.degree_lt_iff_coeff_zero] at hm
      ext k; exact hm k (Nat.zero_le k)
    rw [hw0, mul_zero]; exact frobNormMap_injective (by rw [frobNormMap_splitPair]; unfold frobNormMap; simp)
  · rintro rfl
    refine ⟨0, ?_⟩
    change splitPair (P * 0) = (0, 0)
    rw [mul_zero]; exact frobNormMap_injective (by rw [frobNormMap_splitPair]; unfold frobNormMap; simp)

theorem anisoFibreL1_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (Astar Bstar : (ZMod 2)[X]) (H0 H1 : ℕ) :
    anisoFibreL1 h Astar Bstar H0 H1 ≤ 1 := by
  unfold anisoFibreL1
  have hpt : ∀ F₁ : (ZMod 2)[X],
      (|∑ F₀ ∈ shortInterval Astar H0,
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| : ℝ) / (2 : ℝ) ^ H0 ≤ 1 := by
    intro F₁; rw [div_le_one (by positivity)]
    have h1 : |∑ F₀ ∈ shortInterval Astar H0,
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| ≤ (2 : ℤ) ^ H0 := by
      calc _ ≤ ∑ _F₀ ∈ shortInterval Astar H0, (1 : ℤ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₀ _ => by
              have hgen : ∀ s : Finset (Fin L),
                  |∏ i ∈ s, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| ≤ 1 := fun s => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha, abs_mul]
                  have ha1 := Char2Chowla.Part17a.abs_muZMod2_le_one (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h a)
                  nlinarith [abs_nonneg (Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h a)),
                    abs_nonneg (∏ i ∈ s, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i))]
              exact hgen Finset.univ))
        _ = (2 : ℤ) ^ H0 := by simp [card_shortInterval]
    exact_mod_cast h1
  calc _ ≤ (1 / (2 : ℝ) ^ H1) * ∑ _F₁ ∈ shortInterval Bstar H1, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hpt F₁)) (by positivity)
    _ = 1 := by simp [card_shortInterval]

/-- Short-interval odd-degree fibre VdC bound: for `Astar.natDegree ≤ m`, `H0 ≤ m + 1`,
`F₁.Monic ∧ F₁.natDegree = m`, and any `AdmissibleSplit h F₁ H0 j₀`, the fibre average on
`shortInterval Astar H0` is bounded by `splitVdCRhs S`. -/
theorem anisoFibre_le_splitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {m H0 j₀ : ℕ} (hH0 : H0 ≤ m + 1) (hH : shiftMaxDeg h + 1 ≤ m)
    {Astar F₁ : (ZMod 2)[X]} (hAdeg : Astar.natDegree ≤ m) (hF1m : F₁.Monic) (hF1d : F₁.natDegree = m)
    (S : AdmissibleSplit h F₁ H0 j₀) :
    (|∑ F₀ ∈ shortInterval Astar H0,
      ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| : ℝ) / (2 : ℝ) ^ H0 ≤
      splitVdCRhs S := by
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvlt : (Char2Chowla.Part5.split1 (h i)).natDegree < m :=
      lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.degree := by
      rw [Polynomial.degree_eq_natDegree hF1m.ne_zero, hF1d]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvlt)
    exact ⟨hF1m.add_of_left hlt, by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hF1d]; exact hvlt), hF1d]; omega⟩
  set α := (H0 + 1) / 2; set β := H0 / 2
  have hαβ : α + β = H0 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hbij : (∑ F₀ ∈ shortInterval Astar H0,
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) =
      ∑ x ∈ subBox α β (splitPair Astar),
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) := by
    refine Finset.sum_bij (fun F₀ _ => splitPair F₀) (fun F₀ hF₀ => ?_)
      (fun _ _ _ _ hab => splitPair_injective hab) (fun x hx => ?_) (fun F₀ _ => by rw [frobNormMap_splitPair])
    · have h0 : splitPair (F₀ + Astar) ∈ subBox α β 0 :=
        (mem_subBox_zero_iff_frobNormMap_mem hbal _).mpr (by rw [frobNormMap_splitPair, hαβ]; exact mem_shortInterval_iff.mp hF₀)
      rw [mem_subBox_iff] at h0 ⊢
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, splitPair_add, Prod.fst_add, Prod.snd_add] at h0
      exact h0
    · refine ⟨frobNormMap x, mem_shortInterval_iff.mpr ?_, splitPair_frobNormMap x⟩
      have h0 : x + splitPair Astar ∈ subBox α β 0 := by
        rw [mem_subBox_iff] at hx ⊢
        simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.fst_add, Prod.snd_add]; exact hx
      have hm := (mem_subBox_zero_iff_frobNormMap_mem hbal _).mp h0
      rwa [frobNormMap_add, frobNormMap_splitPair, hαβ] at hm
  let εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun _ _ => oddInfSign m
  have hε_abs : ∀ v u, |εof v u| = 1 := fun _ _ => by unfold εof oddInfSign; split_ifs <;> norm_num
  have hsingle : ∀ x ∈ subBox α β (splitPair Astar), ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcan (F₁ + v) u x *
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)),
            chiMultiP (F₁ + v) {u} P x := by
    intro x hx v hv u hu
    obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
    have hvi : Char2Chowla.Part5.split1 (h i) = v := (Finset.mem_filter.mp hi_f).2
    have hdeg_u : (Char2Chowla.Part5.split0 (h i)).natDegree ≤ m := le_trans (split_deg_le_shiftMaxDeg h i).1 (by omega)
    have hdeg_v : v.natDegree < m := lt_of_le_of_lt (hvi ▸ (split_deg_le_shiftMaxDeg h i).2) (by omega)
    have hMb_deg : (F₁ + v).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hF1d]; exact hdeg_v), hF1d]
    have hx_deg : (frobNormMap x).natDegree ≤ m := by
      have h0 : x + splitPair Astar ∈ subBox α β 0 := by
        rw [mem_subBox_iff] at hx ⊢
        simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.fst_add, Prod.snd_add]; exact hx
      have hm := (mem_subBox_zero_iff_frobNormMap_mem hbal _).mp h0
      rw [frobNormMap_add, frobNormMap_splitPair, hαβ] at hm
      have hdiff_le : (frobNormMap x + Astar).natDegree ≤ m := by
        by_cases h0' : frobNormMap x + Astar = 0
        · rw [h0', Polynomial.natDegree_zero]; omega
        · have := Polynomial.mem_degreeLT.mp hm; rw [Polynomial.degree_eq_natDegree h0'] at this
          have : (frobNormMap x + Astar).natDegree < H0 := WithBot.coe_lt_coe.mp this
          omega
      have hrew : frobNormMap x = (frobNormMap x + Astar) + Astar := by
        calc _ = frobNormMap x + (Astar + Astar) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = _ := by ring
      rw [hrew]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hdiff_le hAdeg)
    have hF0_le : (frobNormMap x + Char2Chowla.Part5.split0 (h i)).natDegree ≤ m :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hx_deg hdeg_u)
    exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2 x (oddInfSign m)
      (fun W hcop hW => muZMod2_frob_single_odd (by omega) hF0_le (hM_pos v hv).1 hMb_deg hcop hW)
  have hbijR : (|∑ F₀ ∈ shortInterval Astar H0,
        ∏ i : Fin L, (Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℝ)|) =
      (|∑ x ∈ subBox α β (splitPair Astar),
        ∏ i : Fin L, (Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℝ)|) := by
    exact_mod_cast congrArg abs hbij
  rw [hbijR, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H0)]
  exact subBox_avg_le_splitVdCRhs hinj hM_pos (splitPair Astar) εof hε_abs hsingle S

/-! ## §2. Generalized Greedy Windowed Divisor Lemma & Short-Interval Thresholds -/

private theorem subset_in_window_small {S : Finset (ZMod 2)[X]} {lo hi M : ℕ}
    (hsmall : ∀ P ∈ S, P.natDegree ≤ M) (hLU : lo + M ≤ hi) (hsum : lo ≤ ∑ P ∈ S, P.natDegree) :
    ∃ T ⊆ S, lo ≤ (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ hi := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty] at hsum; exact ⟨∅, Subset.rfl, by simp [hsum], by simp⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at hsum
    by_cases hS : lo ≤ ∑ P ∈ S, P.natDegree
    · obtain ⟨T, hTS, hTL, hTU⟩ := ih (fun P hP => hsmall P (Finset.mem_insert_of_mem hP)) hS
      exact ⟨T, hTS.trans (Finset.subset_insert a S), hTL, hTU⟩
    · refine ⟨insert a S, Subset.rfl, by rw [Finset.sum_insert ha]; exact hsum, ?_⟩
      rw [Finset.sum_insert ha]; have haM := hsmall a (Finset.mem_insert_self a S); omega

/-- **Generalized Regime 4A windowed divisor lemma**: if `∑_{P ∈ S} deg P ≥ (m_box + 1)/2`,
all `P ∈ S` have `deg P < (m_box + 1)/2`, and at most one `P ∈ S` has `deg P > pmin`,
then there exists `T ⊆ S` with `(m_box + 1)/2 ≤ ∑_{P ∈ T} deg P ≤ (m_box + 1)/2 + pmin`. -/
theorem shortInterval_greedy_4a_target {S : Finset (ZMod 2)[X]} {m_box pmin : ℕ}
    (hsum : (m_box + 1) / 2 ≤ ∑ P ∈ S, P.natDegree)
    (hcap : ∀ P ∈ S, P.natDegree < (m_box + 1) / 2)
    (hatmost1 : (S.filter (fun P => pmin < P.natDegree)).card ≤ 1) :
    ∃ T ⊆ S, (m_box + 1) / 2 ≤ (∑ P ∈ T, P.natDegree) ∧
      (∑ P ∈ T, P.natDegree) ≤ (m_box + 1) / 2 + pmin := by
  by_cases hex : ∃ P₀ ∈ S, pmin < P₀.natDegree
  · obtain ⟨P₀, hP₀S, hP₀gt⟩ := hex
    have hP₀lt := hcap P₀ hP₀S
    have herase_small : ∀ P ∈ S.erase P₀, P.natDegree ≤ pmin := by
      intro P hP; by_contra hgt; push Not at hgt
      have hPne := (Finset.mem_erase.mp hP).1; have hPS := (Finset.mem_erase.mp hP).2
      have hsub : {P, P₀} ⊆ S.filter (fun Q => pmin < Q.natDegree) := by
        intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
        · exact Finset.mem_filter.mpr ⟨hPS, hgt⟩
        · rw [Finset.mem_singleton.mp hQ']; exact Finset.mem_filter.mpr ⟨hP₀S, hP₀gt⟩
      have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hPne] at h2; omega
    have hsum_er : (m_box + 1) / 2 - P₀.natDegree ≤ ∑ P ∈ S.erase P₀, P.natDegree := by
      have := Finset.add_sum_erase S Polynomial.natDegree hP₀S; omega
    obtain ⟨T', hT'S, hT'L, hT'U⟩ := subset_in_window_small herase_small
      (lo := (m_box + 1) / 2 - P₀.natDegree) (hi := (m_box + 1) / 2 + pmin - P₀.natDegree) (M := pmin)
      (by omega) hsum_er
    have hP₀not : P₀ ∉ T' := fun hm' => (Finset.mem_erase.mp (hT'S hm')).1 rfl
    refine ⟨insert P₀ T', Finset.insert_subset hP₀S (hT'S.trans (Finset.erase_subset _ _)), ?_, ?_⟩
    · rw [Finset.sum_insert hP₀not]; omega
    · rw [Finset.sum_insert hP₀not]; omega
  · push Not at hex
    exact subset_in_window_small hex (lo := (m_box + 1) / 2) (hi := (m_box + 1) / 2 + pmin) (M := pmin)
      (by omega) hsum

/-- Short-interval asymptotic parameter bundle parameterized by gap denominator `c_gap ≥ 1`. -/
theorem exists_short_interval_params (L D_bad H_max c_gap : ℕ) (hL : 1 ≤ L) (hcg : 1 ≤ c_gap) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    ∃ M₀ : ℕ, 100 * L + 100 + 4 * H_max + 12 * D_bad + 10 * c_gap ≤ M₀ ∧
      ∀ m H0 : ℕ, M₀ ≤ m → m / 2 ≤ H0 → H0 ≤ m + 1 →
        let j₀ := Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2)
        let hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1)
        let D₀ := H0 / (12 * L)
        12 * (6 * L + 4 + L) ≤ j₀ ∧
        4 * (6 * L + 2 + L) * c_gap ≤ j₀ ∧
        j₀ ≤ D₀ ∧
        D_bad + L * hstar + L * D₀ ≤ H0 / 6 ∧
        (2 * L + 1) * j₀ ≤ H0 / 4 ∧
        (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 ∧
        (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) * Real.exp (2 * (1 + Real.log (j₀ : ℝ))) ≤ 1 / (m : ℝ) ∧
        (2 : ℝ) ^ (-((H0 / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by
  intro E₀
  obtain ⟨M₁, hM1_ge, hM1⟩ := exists_large_m_params L D_bad H_max hL
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M_gap, _, h_gap⟩ := exists_pow_le_exp_linear E₀ (c := Real.log 2 / (3 * (c_gap : ℝ))) (by positivity)
  obtain ⟨M_rk, _, h_rk⟩ := exists_pow_le_exp_linear 5 (c := Real.log 2 / (120 * (L : ℝ))) (by positivity)
  set M_j0 : ℕ := max (Nat.ceil ((2 : ℝ) ^ (4 * (6 * L + 2 + L) * c_gap))) (40000 * L ^ 2 + M_rk ^ 2 + 20000)
  set M₀ : ℕ := max M₁ (max M_gap (max M_j0 (100 * L + 100 + 4 * H_max + 12 * D_bad + 10 * c_gap)))
  refine ⟨M₀, by omega, fun m H0 hm hmb hmd => ?_⟩
  intro j₀ hstar D₀
  obtain ⟨h1, h2, h3, h4, h5, _, h7, h8, _⟩ := hM1 m m H0 (by omega) hmb hmd le_rfl
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hj0_gap : 4 * (6 * L + 2 + L) * c_gap ≤ j₀ := by
    have hpow : (2 : ℝ) ^ (4 * (6 * L + 2 + L) * c_gap) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((2 : ℝ) ^ (4 * (6 * L + 2 + L) * c_gap)) ≤ m by dsimp only [M₀, M_j0] at hm; omega))
    have hlogm : ((4 * (6 * L + 2 + L) * c_gap : ℕ) : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
      have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
    have hE1 : (1 : ℝ) ≤ (E₀ : ℝ) := by
      dsimp only [E₀]; exact_mod_cast (le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 _))
    have hdiv : ((4 * (6 * L + 2 + L) * c_gap : ℕ) : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]; nlinarith only [hlogm, hE1, Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m) : (1 : ℝ) ≤ (m : ℝ))]
    exact Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))
  have h8' : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ) := h8
  have hj0_200L : 200 * L * j₀ ≤ m := by
    have hsqN : j₀ * j₀ ≤ m := by
      have hR : ((j₀ * j₀ : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; nlinarith only [h8', (Nat.cast_nonneg j₀ : (0 : ℝ) ≤ (j₀ : ℝ))]
      exact Nat.cast_le.mp hR
    have hL2 : 40000 * L ^ 2 ≤ m := by dsimp only [M₀, M_j0] at hm; omega
    have hmul : (200 * L * j₀) * (200 * L * j₀) ≤ m * m := by
      have h1' : (200 * L * j₀) * (200 * L * j₀) = (40000 * L ^ 2) * (j₀ * j₀) := by ring
      rw [h1']; exact Nat.mul_le_mul hL2 hsqN
    nlinarith only [hmul]
  have hj0_le_D0 : j₀ ≤ D₀ := by
    have h24 : 2 * (j₀ * (12 * L)) ≤ m := by linarith only [hj0_200L]
    have h12 : j₀ * (12 * L) ≤ H0 := by omega
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr h12
  have h_gap_exp : (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos _) ?_
    have he := h_gap m (by omega)
    have hnat : m ≤ 3 * c_gap * (m / (2 * c_gap)) := by
      have hdiv := Nat.div_add_mod m (2 * c_gap); have hmod := Nat.mod_lt m (by positivity : 0 < 2 * c_gap)
      have hge5 : 5 ≤ m / (2 * c_gap) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      nlinarith only [hdiv, hmod, hge5]
    have hR : (m : ℝ) / (3 * (c_gap : ℝ)) ≤ ((m / (2 * c_gap) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity), mul_comm]; exact_mod_cast hnat
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      have : Real.log 2 / (3 * (c_gap : ℝ)) * (m : ℝ) = ((m : ℝ) / (3 * (c_gap : ℝ))) * Real.log 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hR hlog2.le)
  have h_rk_short : (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) *
      Real.exp (2 * (1 + Real.log (j₀ : ℝ))) ≤ 1 / (m : ℝ) := by
    have hj0_pos_nat : 0 < j₀ := by
      have : 1 ≤ 4 * (6 * L + 2 + L) * c_gap := by nlinarith only [hL, hcg]
      omega
    have hj0_pos : (0 : ℝ) < (j₀ : ℝ) := by exact_mod_cast hj0_pos_nat
    have hexp_le : Real.exp (2 * (1 + Real.log (j₀ : ℝ))) ≤ 8 * (m : ℝ) := by
      rw [mul_add, mul_one, Real.exp_add, show 2 * Real.log (j₀ : ℝ) = Real.log ((j₀ : ℝ) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (pow_pos hj0_pos 2)]
      have he2 : Real.exp 2 ≤ 8 := by
        have h1' := Real.exp_one_lt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith only [h1', Real.exp_pos 1]
      nlinarith only [he2, h8', (Nat.cast_nonneg j₀ : (0 : ℝ) ≤ (j₀ : ℝ)), Real.exp_pos 2]
    set s := Nat.sqrt m
    have hs_ge : M_rk ≤ s := Nat.le_sqrt.mpr (by rw [← sq]; dsimp only [M₀, M_j0] at hm; omega)
    have hs128 : 128 ≤ s := Nat.le_sqrt.mpr (by dsimp only [M₀, M_j0] at hm; omega)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hm_le_s2 : (m : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by
      have h1' : m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt m
      have : m ≤ 4 * (s * s) := by nlinarith only [h1', hs128]
      exact_mod_cast (by rwa [sq])
    have hj0_le_s : (j₀ : ℝ) ≤ (s : ℝ) := by
      have hsqN : j₀ * j₀ ≤ m := by
        have hR : ((j₀ * j₀ : ℕ) : ℝ) ≤ (m : ℝ) := by push_cast; nlinarith only [h8', (Nat.cast_nonneg j₀ : (0 : ℝ) ≤ (j₀ : ℝ))]
        exact Nat.cast_le.mp hR
      exact_mod_cast Nat.le_sqrt.mpr hsqN
    have hexp_ge : (s : ℝ) / (120 * (L : ℝ)) ≤ (((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ))) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hD0_ge : (m : ℝ) / (26 * (L : ℝ)) ≤ (D₀ : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hnat : m ≤ 26 * L * D₀ := by
          have hd1 : 12 * L * D₀ + H0 % (12 * L) = H0 := Nat.div_add_mod H0 (12 * L)
          have hm1 := Nat.mod_lt H0 (by positivity : 0 < 12 * L)
          have hL2 : 40000 * L ^ 2 ≤ m := by dsimp only [M₀, M_j0] at hm; omega
          have hLL : L ≤ L ^ 2 := Nat.le_self_pow (by decide) L
          have hge12 : 12 ≤ D₀ := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
          have hm2 : m ≤ 2 * H0 + 1 := by omega
          nlinarith only [hd1, hm1, hge12, hm2, hL]
        exact_mod_cast (by linarith only [hnat] : m ≤ D₀ * (26 * L))
      have hs2_le : (s : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le m : s ^ 2 ≤ m)
      have hj0_small : (j₀ : ℝ) ≤ (m : ℝ) / (200 * (L : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by linarith only [hj0_200L] : j₀ * (200 * L) ≤ m)
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
      have hDj_ge : (m : ℝ) / (30 * (L : ℝ)) ≤ (D₀ : ℝ) - (j₀ : ℝ) := by
        have h1' : (m : ℝ) / (30 * (L : ℝ)) + (m : ℝ) / (200 * (L : ℝ)) ≤ (m : ℝ) / (26 * (L : ℝ)) := by
          rw [show (m : ℝ) / (30 * (L : ℝ)) + (m : ℝ) / (200 * (L : ℝ)) = (23 / 600) * ((m : ℝ) / (L : ℝ)) by ring,
            show (m : ℝ) / (26 * (L : ℝ)) = (1 / 26) * ((m : ℝ) / (L : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        linarith only [hD0_ge, hj0_small, h1']
      rw [Nat.cast_sub hj0_le_D0]
      have hstep1 : (s : ℝ) * (2 * (j₀ : ℝ)) ≤ 2 * (m : ℝ) := by nlinarith only [hj0_le_s, hs2_le, hs_pos]
      have hstep2 : 4 * (m : ℝ) ≤ ((D₀ : ℝ) - (j₀ : ℝ)) * (120 * (L : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hDj_ge (by positivity : (0 : ℝ) ≤ 120 * (L : ℝ))
        refine (le_of_eq ?_).trans this; field_simp; ring
      linarith only [hstep1, hstep2, hm_pos]
    have h2pow : 8 * (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ (((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ))) := by
      have hs5 := h_rk s hs_ge
      have h8m2 : 8 * (m : ℝ) ^ 2 ≤ (s : ℝ) ^ 5 := by
        have h128R : (128 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs128
        have hsq' : (m : ℝ) ^ 2 ≤ 16 * (s : ℝ) ^ 4 := by nlinarith only [hm_le_s2, hm_pos]
        have h4nn : (0 : ℝ) ≤ (s : ℝ) ^ 4 := pow_nonneg hs_pos.le 4
        nlinarith only [hsq', h128R, h4nn, show (s : ℝ) ^ 5 = (s : ℝ) * (s : ℝ) ^ 4 by ring]
      calc 8 * (m : ℝ) ^ 2 ≤ (s : ℝ) ^ 5 := h8m2
        _ ≤ Real.exp (Real.log 2 / (120 * (L : ℝ)) * (s : ℝ)) := hs5
        _ = (2 : ℝ) ^ ((s : ℝ) / (120 * (L : ℝ))) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div,
      show ((2 : ℝ) ^ (((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ))))⁻¹ * Real.exp (2 * (1 + Real.log (j₀ : ℝ))) =
        Real.exp (2 * (1 + Real.log (j₀ : ℝ))) / (2 : ℝ) ^ (((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ))) by ring,
      div_le_iff₀ (by positivity)]
    have hinv : 8 * (m : ℝ) ≤ (m : ℝ)⁻¹ * (2 : ℝ) ^ (((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ))) := by
      rw [le_inv_mul_iff₀ hm_pos]; linarith only [h2pow]
    exact hexp_le.trans hinv
  exact ⟨h1, hj0_gap, hj0_le_D0, h2, h3, h4, h5, h_rk_short, h7, h_gap_exp, h8⟩

/-! ## §3. Reusable Short-Interval Regime 3, Regime 4 & Unified Assembly -/

theorem shortInterval_regime3_L1 {L m H0 H1 K_eff j₀ hstar D₀ c3 : ℕ}
    {h : Fin L → (ZMod 2)[X]} {Bstar : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m)
    (hmb : m / 2 ≤ H0) (hmd : H0 ≤ m + 1) (hH1 : H1 ≤ m) (hgap : m + 1 - H0 ≤ 2 * K_eff)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ H0 / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ H0 / 4)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2mb14 : (2 : ℝ) ^ (-((H0 / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hv_lt : ∀ v ∈ fibreShifts h, v.natDegree < m)
    (hc3_pos : 1 ≤ c3) (hH1_sl3 : 2 ≤ H1 - (m - (H0 + 1) / 2))
    (hc3_le : c3 ≤ min ((H1 - (m - (H0 + 1) / 2)) / 2) ((H0 + 1) / 2 - 1) + 1)
    (avg : (ZMod 2)[X] → ℝ)
    (hvdc : ∀ F₁ ∈ shortInterval Bstar H1, ∀ S : AdmissibleSplit h F₁ H0 j₀, avg F₁ ≤ splitVdCRhs S) :
    let V := fibreShifts h
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let R3 := (shortInterval Bstar H1).filter (fun F₁ =>
      (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀) ∧
      (∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree < H0) ∧
      (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₁), H0 - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₂), H0 - j₀ ≤ P₂.natDegree))) ∧
      ∃ P ∈ largePrimes h F₁ j₀, (H0 + 1) / 2 ≤ P.natDegree)
    (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R3, avg F₁ ≤ Ctail / (m : ℝ) + (L : ℝ) * C3fac * Ggeom / (c3 : ℝ) := by
  intro V Ctail C3fac Ggeom R3
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpt3 : ∀ F₁ ∈ R3, avg F₁ ≤ Ctail / (m : ℝ) +
      ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (H0 / 2),
        if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree = H0 - r
        then C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 := by
    intro F₁ hF₁
    have hFm := Finset.mem_filter.mp hF₁
    obtain ⟨hn0, hn1, hn2, P₀, hP₀l, hP₀ge⟩ := hFm.2
    obtain ⟨Pstar, hPstar_mem, hPstar_max⟩ := Finset.exists_max_image (largePrimes h F₁ j₀) Polynomial.natDegree ⟨P₀, hP₀l⟩
    have hPstar_ge : (H0 + 1) / 2 ≤ Pstar.natDegree := le_trans hP₀ge (hPstar_max P₀ hP₀l)
    obtain ⟨vstar, hvstar, hPstar_v⟩ := Finset.mem_biUnion.mp hPstar_mem
    have hPstar_sf := (Finset.mem_filter.mp hPstar_v).1
    have hPstar_ir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPstar_sf).1
    have hPstar_lt : Pstar.natDegree < H0 := hn1 vstar hvstar Pstar hPstar_ir
    have hM_mon : ∀ v ∈ V, (F₁ + v).Monic ∧ (F₁ + v).natDegree = m := fun v hv =>
      shortInterval_monic_deg hBm hBd hH1 (hv_lt v hv) hFm.1
    have hF1_mon : F₁.Monic ∧ F₁.natDegree = m := by
      have := shortInterval_monic_deg hBm hBd hH1 (by rw [Polynomial.natDegree_zero]; omega : (0 : (ZMod 2)[X]).natDegree < m) hFm.1
      simpa using this
    have hrest : ∀ P ∈ largePrimes h F₁ j₀ \ {Pstar}, P.natDegree + j₀ ≤ H0 := by
      intro P hP; have hPm := Finset.mem_sdiff.mp hP
      have hne : P ≠ Pstar := fun hEq => hPm.2 (Finset.mem_singleton.mpr hEq)
      obtain ⟨v, hv, hPv⟩ := Finset.mem_biUnion.mp hPm.1
      have hPir := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hPv).1).1
      by_contra hbig; push Not at hbig
      by_cases hvv : v = vstar
      · subst hvv
        have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPir
        have hPspr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPstar_ir
        have hcop : IsCoprime P Pstar := hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
          hne (Char2Chowla.Part17a.prime_dvd_prime_eq hPpr hPspr hd))
        have hmul := hcop.mul_dvd
          ((Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hM_mon v hv).1.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPir))
          ((Char2Chowla.Part17a.dvd_iff_mult_pos hPspr (hM_mon v hv).1.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPstar_ir))
        have hdeg := Polynomial.natDegree_le_of_dvd hmul (hM_mon v hv).1.ne_zero
        rw [Polynomial.natDegree_mul hPpr.ne_zero hPspr.ne_zero, (hM_mon v hv).2] at hdeg
        have hPle := hPstar_max P hPm.1
        have hj0_le : j₀ ≤ H0 / 4 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hj0_cap
        have h20K : 20 * K_eff ≤ m := le_trans (Nat.mul_le_mul_right _ (by omega : 20 ≤ 20 * L)) hKm
        omega
      · exact hn2 v hv vstar hvstar hvv ⟨⟨P, hPir, by omega⟩, ⟨Pstar, hPstar_ir, by have := hPstar_max P hPm.1; omega⟩⟩
    let S := buildSplitOfTarget h (m_box := H0) (j₀ := j₀) (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1)
      (fun v hv => (hn0 v hv).2) (by omega) (T := {Pstar}) (Finset.singleton_subset_iff.mpr hPstar_mem)
      (by simpa using hPstar_ge) (by simpa using hPstar_lt) (by simp; omega) hrest
    have hpack := greedyBinPack_largePrimes_bounds hL hKm hmb le_rfl hgap hj0_cap h ⟨F₁, hF1_mon.1, hF1_mon.2⟩ hM_mon {Pstar}
    have hQ1 : (Char2Chowla.Part17a.irredSupp S.Qstar).card = 1 := by
      change (Char2Chowla.Part17a.irredSupp (∏ P ∈ ({Pstar} : Finset _), P)).card = 1
      rw [irredSupp_prod_primes_aux {Pstar} (fun P hP => (Finset.mem_singleton.mp hP) ▸ Char2Chowla.Part17a.prime_of_mem_irredSupp hPstar_ir)]
      simp
    have hQdeg : S.Qstar.natDegree = Pstar.natDegree := by
      change (∏ P ∈ ({Pstar} : Finset _), P).natDegree = _; simp
    have hRdeg := (smallBadMod_props h (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2.1
    have hv := (hvdc F₁ hFm.1 S).trans (splitVdCRhs_le_of_params hL (by omega) S hpack.1 hpack.2
      (by omega) (by change H0 / 14 ≤ H0 - 2 * (smallBadMod h F₁ j₀).natDegree; omega) h2j0 h2mb14)
    set r := H0 - Pstar.natDegree
    have hC1 : 1 ≤ C3fac := by dsimp only [C3fac]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 2) * (L : ℝ) by positivity]
    have hmain : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (Char2Chowla.Part17a.irredSupp S.Qstar).card) *
        (2 : ℝ) ^ (-((H0 - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤
        C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
      have hBs_len : S.Bs.length ≤ 2 * L := hpack.1
      rw [hQ1, pow_one, hQdeg, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; rw [neg_mul, neg_div, neg_le_neg_iff, mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show 3 * S.Bs.length + 2 ≤ 6 * L + 2 by omega))
    have hterm := (Finset.single_le_sum (f := fun r' =>
        if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + vstar), P.natDegree = H0 - r'
        then C3fac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity)
      (show r ∈ Finset.Icc 1 (H0 / 2) from Finset.mem_Icc.mpr ⟨by dsimp only [r]; omega, by dsimp only [r]; omega⟩))
    rw [ite_eq_left ⟨Pstar, hPstar_ir, by dsimp only [r]; omega⟩] at hterm
    have hterm2 := hterm.trans (Finset.single_le_sum (f := fun v =>
        ∑ r' ∈ Finset.Icc 1 (H0 / 2),
          if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree = H0 - r'
          then C3fac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)) hvstar)
    linarith
  calc _ ≤ (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R3, (Ctail / (m : ℝ) +
          ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (H0 / 2),
            if ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree = H0 - r
            then C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt3) (by positivity)
    _ ≤ Ctail / (m : ℝ) + ∑ v ∈ V, ∑ r ∈ Finset.Icc 1 (H0 / 2),
          ((((shortInterval Bstar H1).filter (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree = H0 - r)).card : ℝ) /
            (2 : ℝ) ^ H1) * (C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hle1 : (1 / (2 : ℝ) ^ H1) * (R3.card : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by positivity)]
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_shortInterval Bstar H1)
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R3, _
              ≤ (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ shortInterval Bstar H1, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun v _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_eq_div]
    _ ≤ Ctail / (m : ℝ) + (L : ℝ) * C3fac * Ggeom / (c3 : ℝ) := by
        refine add_le_add le_rfl ?_
        calc _ ≤ ∑ _v ∈ V, ∑ r ∈ Finset.Icc 1 (H0 / 2), (1 / (c3 : ℝ)) * (C3fac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) :=
              Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun r hr => by
                have hrm := Finset.mem_Icc.mp hr
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                refine (shortInterval_one_prime_density hBm hBd hH1 (hv_lt v hv) (by omega) (by omega) (by omega)).trans ?_
                exact one_div_le_one_div_of_le (by exact_mod_cast hc3_pos)
                  (by exact_mod_cast (by omega : c3 ≤ min ((H1 - (m - (H0 - r))) / 2) (H0 - r - 1) + 1))))
          _ = (V.card : ℝ) * ((1 / (c3 : ℝ)) * C3fac * ∑ r ∈ Finset.Icc 1 (H0 / 2), (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
              simp_rw [← mul_assoc, ← Finset.mul_sum]; rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (L : ℝ) * ((1 / (c3 : ℝ)) * C3fac * Ggeom) := by
              have hG_ge := geom_sum_rpow_half_le (6 * L + 2) (H0 / 2)
              exact mul_le_mul (by exact_mod_cast fibreShifts_card_le h)
                (mul_le_mul_of_nonneg_left hG_ge (by positivity))
                (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
          _ = _ := by ring

private theorem shortInterval_regime4_case4a {L m H0 K_eff j₀ hstar D₀ pmin c_gap : ℕ}
    {h : Fin L → (ZMod 2)[X]} {v₀ F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m) (hcg : 1 ≤ c_gap) (hcgm : c_gap ≤ m)
    (hmb : m / 2 ≤ H0) (hmd : H0 ≤ m + 1) (hgap : m + 1 - H0 ≤ 2 * K_eff)
    (hj0_gap : 4 * (6 * L + 2 + L) * c_gap ≤ j₀)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ H0 / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ H0 / 4)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2mb14 : (2 : ℝ) ^ (-((H0 / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hpmin_gap : m / c_gap ≤ H0 - ((H0 + 1) / 2 + pmin))
    (hv₀ : v₀ ∈ fibreShifts h) (hF1_mon : F₁.Monic ∧ F₁.natDegree = m)
    (hM_mon : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ (F₁ + v).natDegree = m)
    (hn0 : ∀ v ∈ fibreShifts h, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀)
    (hall_lt : ∀ P ∈ largePrimes h F₁ j₀, P.natDegree < (H0 + 1) / 2)
    (hS1_sum : (H0 + 1) / 2 ≤ ∑ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v₀))).filter
      (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h)), P.natDegree)
    (h4a : (((Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v₀))).filter
      (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h))).filter (fun P => pmin < P.natDegree)).card ≤ 1)
    (avg : (ZMod 2)[X] → ℝ) (hvdc : ∀ S : AdmissibleSplit h F₁ H0 j₀, avg F₁ ≤ splitVdCRhs S) :
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    avg F₁ ≤ (Ctail + 4) / (m : ℝ) := by
  intro Ctail
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set S1 := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v₀))).filter
    (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h))
  have hS1_sub : S1 ⊆ largePrimes h F₁ j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  have hRdeg := (smallBadMod_props h (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2.1
  have hj0_le_q : j₀ ≤ H0 / 4 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hj0_cap
  have hj0_ge4 : 4 ≤ j₀ := le_trans (by nlinarith only [hL, hcg] : 4 ≤ 4 * (6 * L + 2 + L) * c_gap) hj0_gap
  obtain ⟨T, hTS1, hTge, hTle⟩ := shortInterval_greedy_4a_target hS1_sum (fun P hP => hall_lt P (hS1_sub hP)) h4a
  have hTsub : T ⊆ largePrimes h F₁ j₀ := hTS1.trans hS1_sub
  have hmcg : 1 ≤ m / c_gap := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hTlt : (∑ P ∈ T, P.natDegree) < H0 := by omega
  let S := buildSplitOfTarget h (m_box := H0) (j₀ := j₀) (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1)
    (fun v hv => (hn0 v hv).2) (by omega) hTsub hTge hTlt (by omega)
    (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; omega)
  have hpack := greedyBinPack_largePrimes_bounds hL hKm hmb le_rfl hgap hj0_cap h ⟨F₁, hF1_mon.1, hF1_mon.2⟩ hM_mon T
  have hQirred : Char2Chowla.Part17a.irredSupp S.Qstar = T := by
    change Char2Chowla.Part17a.irredSupp (∏ P ∈ T, P) = T
    exact irredSupp_prod_primes_aux T (fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree := by
    change (∏ P ∈ T, P).natDegree = _
    exact Polynomial.natDegree_prod_of_monic T _ (fun P hP =>
      Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp (hTS1 hP)).1).ne_zero)
  have hTj0 : T.card * j₀ ≤ H0 := by
    calc T.card * j₀ = ∑ _P ∈ T, j₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => le_of_lt (Finset.mem_filter.mp (hTS1 hP)).2.1)
      _ ≤ H0 := le_of_lt hTlt
  have hTle_m : T.card ≤ m := by nlinarith only [hTj0, hj0_ge4, hmd]
  have hv := (hvdc S).trans (splitVdCRhs_le_of_params hL (by omega) S hpack.1 hpack.2
    (by rw [hQirred]; exact hTle_m) (by change H0 / 14 ≤ H0 - 2 * (smallBadMod h F₁ j₀).natDegree; omega) h2j0 h2mb14)
  have h4a_main : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (Char2Chowla.Part17a.irredSupp S.Qstar).card) *
      (2 : ℝ) ^ (-((H0 - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤ 4 / (m : ℝ) := by
    rw [hQirred, hQdeg]
    have h2L : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    have hbase_le : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ T.card ≤ (2 : ℝ) ^ ((6 * L + 2 + L) * T.card) :=
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2L (by positivity)) _).trans_eq (by rw [← pow_add, ← pow_mul])
    have hgap_card : (6 * L + 2 + L) * T.card + m / (2 * c_gap) ≤ H0 - ∑ P ∈ T, P.natDegree := by
      have h1' : 4 * c_gap * ((6 * L + 2 + L) * T.card) ≤ H0 := by
        have : 4 * (6 * L + 2 + L) * c_gap * T.card ≤ j₀ * T.card := Nat.mul_le_mul_right _ hj0_gap
        nlinarith only [this, hTj0]
      have h2' : 2 * (m / (2 * c_gap)) ≤ m / c_gap := by
        have := Nat.div_mul_le_self m (2 * c_gap)
        exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith only [this])
      have h4' : (6 * L + 2 + L) * T.card ≤ m / (2 * c_gap) :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith only [h1', hmd, hm100])
      omega
    have hprod_le : (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ T.card) *
        (2 : ℝ) ^ (-((H0 - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) ≤ 2 * (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) := by
      have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((6 * L + 2 + L) * T.card) := by exact_mod_cast Nat.one_le_two_pow
      have h12I : ((((6 * L + 2 + L) * T.card : ℕ) : ℤ) - ((H0 - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) ≤ -((m / (2 * c_gap) : ℕ) : ℤ) := by omega
      calc _ ≤ (2 * (2 : ℝ) ^ ((6 * L + 2 + L) * T.card)) * (2 : ℝ) ^ (-((H0 - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hbase_le, h1_le]) (by positivity)
        _ = 2 * (2 : ℝ) ^ ((((6 * L + 2 + L) * T.card : ℕ) : ℤ) - ((H0 - ∑ P ∈ T, P.natDegree : ℕ) : ℤ)) := by
            rw [mul_assoc, ← zpow_natCast (2 : ℝ), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← sub_eq_add_neg]
        _ ≤ 2 * (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left (by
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
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ m)) (by push_cast at hEgeR ⊢; linarith only [hEgeR])
    calc _ ≤ (2 * (m : ℝ) ^ (-((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (hprod_le.trans ((mul_le_mul_of_nonneg_left h2gap (by norm_num)).trans h2m)) (by positivity)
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
          exact mul_le_mul_of_nonneg_right (by linarith only [h21]) (by positivity)
  rw [add_div]; linarith only [hv, h4a_main]

private theorem shortInterval_regime4_pt {L m H0 K_eff j₀ hstar D₀ pmin c_gap : ℕ}
    {h : Fin L → (ZMod 2)[X]} {v₀ F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m) (hcg : 1 ≤ c_gap) (hcgm : c_gap ≤ m)
    (hmb : m / 2 ≤ H0) (hmd : H0 ≤ m + 1) (hgap : m + 1 - H0 ≤ 2 * K_eff)
    (hj0_gap : 4 * (6 * L + 2 + L) * c_gap ≤ j₀)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ H0 / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ H0 / 4)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2mb14 : (2 : ℝ) ^ (-((H0 / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hpmin_lo : H0 / 3 ≤ pmin) (hpmin_gap : m / c_gap ≤ H0 - ((H0 + 1) / 2 + pmin))
    (hv₀ : v₀ ∈ fibreShifts h) (hF1_mon : F₁.Monic ∧ F₁.natDegree = m)
    (hM_mon : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ (F₁ + v).natDegree = m)
    (hn0 : ∀ v ∈ fibreShifts h, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀)
    (hn4bi : ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
      P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree))
    (hall_lt : ∀ P ∈ largePrimes h F₁ j₀, P.natDegree < (H0 + 1) / 2)
    (avg : (ZMod 2)[X] → ℝ) (hvdc : ∀ S : AdmissibleSplit h F₁ H0 j₀, avg F₁ ≤ splitVdCRhs S) :
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    avg F₁ ≤ (Ctail + 4) / (m : ℝ) +
      ∑ r ∈ Finset.Icc 1 (H0 / 2), ∑ p₁ ∈ Finset.Icc pmin (H0 - r - pmin),
        if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = H0 - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 := by
  intro Ctail C4bfac
  set S1 := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v₀))).filter
    (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h))
  have hS1_sub : S1 ⊆ largePrimes h F₁ j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  have hS1_sum : (H0 + 1) / 2 ≤ ∑ P ∈ S1, P.natDegree := by
    have hM0 := (hM_mon v₀ hv₀).1; have hMd := (hM_mon v₀ hv₀).2
    set Ssf := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v₀))
    have hsf_deg : (Char2Chowla.Part17a.sqfreePart (F₁ + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      conv_lhs => rw [sqfreePart_eq_prod_irredSupp_aux (F₁ + v₀)]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun P hP =>
        Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero)
    have hfac : m = (Char2Chowla.Part17a.sqfreePart (F₁ + v₀)).natDegree + (Char2Chowla.Part17a.sqfullPart (F₁ + v₀)).natDegree := by
      rw [← hMd]; conv_lhs => rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hM0.ne_zero]
      exact Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero _) (Char2Chowla.Part17a.sqfullPart_ne_zero _)
    have hrest_le : (∑ P ∈ Ssf \ S1, P.natDegree) ≤ (badShiftPoly h).natDegree + D₀ := by
      have hsub : Ssf \ S1 ⊆ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪ Ssf.filter (fun P => P ∣ badShiftPoly h) := by
        intro P hP; have hm' := Finset.mem_sdiff.mp hP
        by_cases h1 : P.natDegree ≤ j₀
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm'.1, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm'.1, by
            by_contra hnb; exact hm'.2 (Finset.mem_filter.mpr ⟨hm'.1, by omega, hnb⟩)⟩)
      have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), P.natDegree) ≤ (badShiftPoly h).natDegree := by
        have hpr : ∀ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), Prime P := fun P hP =>
          Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
        have hdvd : (∏ P ∈ Ssf.filter (fun P => P ∣ badShiftPoly h), P) ∣ badShiftPoly h := by
          rw [Char2Chowla.Part17a.prod_primes_dvd_iff _ hpr]; exact fun P hP => (Finset.mem_filter.mp hP).2
        have hle := Polynomial.natDegree_le_of_dvd hdvd (badShiftPoly_monic h).ne_zero
        rwa [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hpr P hP).ne_zero)] at hle
      have hsm_eq : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) = (j0SmoothSqf j₀ (F₁ + v₀)).natDegree := by
        unfold j0SmoothSqf; symm
        exact Polynomial.natDegree_prod_of_monic _ _ (fun P hP =>
          Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
      have h1' := Finset.sum_le_sum_of_subset (f := Polynomial.natDegree) hsub
      have h2' := Finset.sum_union_inter (s₁ := Ssf.filter (fun P => P.natDegree ≤ j₀)) (s₂ := Ssf.filter (fun P => P ∣ badShiftPoly h)) (f := Polynomial.natDegree)
      have hD0v := (hn0 v₀ hv₀).2; omega
    have hpart := Finset.sum_sdiff (show S1 ⊆ Ssf from Finset.filter_subset _ Ssf) (f := Polynomial.natDegree)
    have hsqv := (hn0 v₀ hv₀).1
    have h1h : L * hstar ≥ hstar := Nat.le_mul_of_pos_left _ hL
    have h1d : L * D₀ ≥ D₀ := Nat.le_mul_of_pos_left _ hL
    omega
  have hRdeg := (smallBadMod_props h (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1) (fun v hv => (hn0 v hv).2)).2.1
  have hj0_le_q : j₀ ≤ H0 / 4 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hj0_cap
  by_cases h4a : (S1.filter (fun P => pmin < P.natDegree)).card ≤ 1
  · have hbound := shortInterval_regime4_case4a hL hm100 hKm hcg hcgm hmb hmd hgap hj0_gap hR_sum hj0_cap h2j0 h2mb14 h2gap
      hpmin_gap hv₀ hF1_mon hM_mon hn0 hall_lt hS1_sum h4a avg hvdc
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (H0 / 2), ∑ p₁ ∈ Finset.Icc pmin (H0 - r - pmin),
        if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = H0 - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0 :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
    linarith only [hbound, hsum_nn]
  · push Not at h4a
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp h4a
    have hP1m := Finset.mem_filter.mp hP₁; have hP2m := Finset.mem_filter.mp hP₂
    have hP1sf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP1m.1).1).1
    have hP2sf := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp hP2m.1).1).1
    have hsum_lt : P₁.natDegree + P₂.natDegree < H0 := by
      by_contra hge; push Not at hge; exact hn4bi ⟨P₁, hP1sf, P₂, hP2sf, hne, by omega, by omega, hge⟩
    let S := buildSplitOfTarget h (m_box := H0) (j₀ := j₀) (fun v hv => (hM_mon v hv).1) (fun v hv => (hn0 v hv).1)
      (fun v hv => (hn0 v hv).2) (by omega) (T := {P₁, P₂})
      (fun P hP => (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ hS1_sub hP1m.1) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hS1_sub hP2m.1))
      (by rw [Finset.sum_pair hne]; omega) (by rw [Finset.sum_pair hne]; exact hsum_lt)
      (by rw [Finset.sum_pair hne]; omega) (fun P hP => by have := hall_lt P (Finset.mem_sdiff.mp hP).1; omega)
    have hpack := greedyBinPack_largePrimes_bounds hL hKm hmb le_rfl hgap hj0_cap h ⟨F₁, hF1_mon.1, hF1_mon.2⟩ hM_mon {P₁, P₂}
    have hP1p := Char2Chowla.Part17a.prime_of_mem_irredSupp hP1sf
    have hP2p := Char2Chowla.Part17a.prime_of_mem_irredSupp hP2sf
    have hQdeg : S.Qstar.natDegree = P₁.natDegree + P₂.natDegree := by
      change (∏ P ∈ ({P₁, P₂} : Finset _), P).natDegree = _
      rw [Finset.prod_pair hne, Polynomial.natDegree_mul hP1p.ne_zero hP2p.ne_zero]
    have hQ2 : (Char2Chowla.Part17a.irredSupp S.Qstar).card = 2 := by
      change (Char2Chowla.Part17a.irredSupp (∏ P ∈ ({P₁, P₂} : Finset _), P)).card = 2
      rw [irredSupp_prod_primes_aux {P₁, P₂} (fun P hP => (Finset.mem_insert.mp hP).elim (fun h1 => h1 ▸ hP1p) (fun h2 => (Finset.mem_singleton.mp h2) ▸ hP2p)),
        Finset.card_pair hne]
    have hv := (hvdc S).trans (splitVdCRhs_le_of_params hL (by omega) S hpack.1 hpack.2
      (by omega) (by change H0 / 14 ≤ H0 - 2 * (smallBadMod h F₁ j₀).natDegree; omega) h2j0 h2mb14)
    set r := H0 - (P₁.natDegree + P₂.natDegree)
    have hC1 : 1 ≤ C4bfac := by dsimp only [C4bfac]; linarith [sq_nonneg ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ))]
    have hmain : ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ (Char2Chowla.Part17a.irredSupp S.Qstar).card) *
        (2 : ℝ) ^ (-((H0 - S.Qstar.natDegree : ℕ) : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) ≤
        C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
      have hBs_len : S.Bs.length ≤ 2 * L := hpack.1
      rw [hQ2, hQdeg, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
        (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _)) ?_ (by positivity) (by positivity)
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; rw [neg_mul, neg_div, neg_le_neg_iff, mul_one_div]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (show 3 * S.Bs.length + 2 ≤ 6 * L + 2 by omega))
    have hterm1 := Finset.single_le_sum (f := fun p₁ =>
        if ∃ Q₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ Q₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
            Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = H0 - r - p₁
        then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => by split_ifs <;> positivity)
      (show P₁.natDegree ∈ Finset.Icc pmin (H0 - r - pmin) from Finset.mem_Icc.mpr ⟨by omega, by dsimp only [r]; omega⟩)
    rw [ite_eq_left ⟨P₁, hP1sf, P₂, hP2sf, hne, rfl, by dsimp only [r]; omega⟩] at hterm1
    have hterm2 := hterm1.trans (Finset.single_le_sum (f := fun r' =>
        ∑ p₁ ∈ Finset.Icc pmin (H0 - r' - pmin),
          if ∃ Q₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ Q₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
              Q₁ ≠ Q₂ ∧ Q₁.natDegree = p₁ ∧ Q₂.natDegree = H0 - r' - p₁
          then C4bfac * (2 : ℝ) ^ (-(r' : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity))
      (show r ∈ Finset.Icc 1 (H0 / 2) from Finset.mem_Icc.mpr ⟨by dsimp only [r]; omega, by dsimp only [r]; omega⟩))
    rw [add_div]; linarith [show (0 : ℝ) ≤ 4 / (m : ℝ) by positivity]

theorem shortInterval_regime4_L1 {L m H0 H1 K_eff j₀ hstar D₀ pmin c_gap c4 : ℕ}
    {h : Fin L → (ZMod 2)[X]} {v₀ Bstar : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m) (hcg : 1 ≤ c_gap) (hcgm : c_gap ≤ m)
    (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m)
    (hmb : m / 2 ≤ H0) (hmd : H0 ≤ m + 1) (hH1 : H1 ≤ m) (hgap : m + 1 - H0 ≤ 2 * K_eff)
    (hj0_gap : 4 * (6 * L + 2 + L) * c_gap ≤ j₀)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ H0 / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ H0 / 4)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2mb14 : (2 : ℝ) ^ (-((H0 / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hpmin_lo : H0 / 3 ≤ pmin) (hpmin_gap : m / c_gap ≤ H0 - ((H0 + 1) / 2 + pmin))
    (hv₀ : v₀ ∈ fibreShifts h) (hv_lt : ∀ v ∈ fibreShifts h, v.natDegree < m)
    (hc4_pos : 1 ≤ c4) (hH1_sl4 : 2 ≤ H1 - (m - pmin))
    (hc4_le : c4 ≤ min ((H1 - (m - pmin)) / 2) (pmin - 1) + 1)
    (avg : (ZMod 2)[X] → ℝ)
    (hvdc : ∀ F₁ ∈ shortInterval Bstar H1, ∀ S : AdmissibleSplit h F₁ H0 j₀, avg F₁ ≤ splitVdCRhs S) :
    let V := fibreShifts h
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    let R4 := (shortInterval Bstar H1).filter (fun F₁ =>
      (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀) ∧
      ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
        P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree) ∧
      ∀ P ∈ largePrimes h F₁ j₀, P.natDegree < (H0 + 1) / 2)
    (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R4, avg F₁ ≤
      (Ctail + 4) / (m : ℝ) + (H0 : ℝ) * C4bfac * Ggeom / ((pmin : ℝ) * (c4 : ℝ)) := by
  intro V Ctail C4bfac Ggeom R4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hpmin_pos : (0 : ℝ) < (pmin : ℝ) := by exact_mod_cast (by omega : 0 < pmin)
  calc _ ≤ (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R4, ((Ctail + 4) / (m : ℝ) +
          ∑ r ∈ Finset.Icc 1 (H0 / 2), ∑ p₁ ∈ Finset.Icc pmin (H0 - r - pmin),
            if ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
                P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = H0 - r - p₁
            then C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ hF₁ => by
          have hFm := Finset.mem_filter.mp hF₁
          have hF1_mon : F₁.Monic ∧ F₁.natDegree = m := by
            have := shortInterval_monic_deg hBm hBd hH1 (by rw [Polynomial.natDegree_zero]; omega : (0 : (ZMod 2)[X]).natDegree < m) hFm.1
            simpa using this
          exact shortInterval_regime4_pt hL hm100 hKm hcg hcgm hmb hmd hgap hj0_gap hR_sum hj0_cap h2j0 h2mb14 h2gap
            hpmin_lo hpmin_gap hv₀ hF1_mon (fun v hv => shortInterval_monic_deg hBm hBd hH1 (hv_lt v hv) hFm.1)
            hFm.2.1 hFm.2.2.1 hFm.2.2.2 avg (hvdc F₁ hFm.1))) (by positivity)
    _ ≤ (Ctail + 4) / (m : ℝ) + ∑ r ∈ Finset.Icc 1 (H0 / 2), ∑ p₁ ∈ Finset.Icc pmin (H0 - r - pmin),
          ((((shortInterval Bstar H1).filter
            (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
              P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = H0 - r - p₁)).card : ℝ) / (2 : ℝ) ^ H1) *
          (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := by
        rw [Finset.sum_add_distrib, mul_add]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hle1 : (1 / (2 : ℝ) ^ H1) * (R4.card : ℝ) ≤ 1 := by
            rw [one_div_mul_eq_div, div_le_one (by positivity)]
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (card_shortInterval Bstar H1)
          exact (mul_le_mul_of_nonneg_right hle1 (by positivity)).trans_eq (one_mul _)
        · calc (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R4, _
              ≤ (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ shortInterval Bstar H1, _ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)))) (by positivity)
            _ = _ := by
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun p₁ _ => ?_)
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div_mul_eq_div]
    _ ≤ (Ctail + 4) / (m : ℝ) + (H0 : ℝ) * C4bfac * Ggeom / ((pmin : ℝ) * (c4 : ℝ)) := by
        refine add_le_add le_rfl ?_
        have hinner : ∀ r ∈ Finset.Icc 1 (H0 / 2),
            (∑ p₁ ∈ Finset.Icc pmin (H0 - r - pmin),
              ((((shortInterval Bstar H1).filter
                (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
                  P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = H0 - r - p₁)).card : ℝ) / (2 : ℝ) ^ H1) *
              (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))) ≤
            ((H0 : ℝ) / ((pmin : ℝ) * (c4 : ℝ))) * (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) := fun r hr => by
          have hrm := Finset.mem_Icc.mp hr; rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc _ ≤ ∑ _p₁ ∈ Finset.Icc pmin (H0 - r - pmin), 1 / ((pmin : ℝ) * (c4 : ℝ)) :=
                Finset.sum_le_sum (fun p₁ hp₁ => by
                  have hm1 := Finset.mem_Icc.mp hp₁
                  refine (shortInterval_two_prime_density hBm hBd hH1 (hv_lt v₀ hv₀) (by omega) (by omega) (by omega) (by omega)).trans ?_
                  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul (by exact_mod_cast hm1.1)
                    (by exact_mod_cast (by omega : c4 ≤ min ((H1 - (m - (H0 - r - p₁))) / 2) (H0 - r - p₁ - 1) + 1))
                    (by positivity) (by positivity)))
            _ = (((Finset.Icc pmin (H0 - r - pmin)).card : ℕ) : ℝ) / ((pmin : ℝ) * (c4 : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ (H0 : ℝ) / ((pmin : ℝ) * (c4 : ℝ)) := div_le_div_of_nonneg_right
                (by rw [Nat.card_Icc]; exact_mod_cast (by omega : H0 - r - pmin + 1 - pmin ≤ H0)) (by positivity)
        calc _ ≤ ∑ r ∈ Finset.Icc 1 (H0 / 2), ((H0 : ℝ) / ((pmin : ℝ) * (c4 : ℝ))) * (C4bfac * (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ))) :=
              Finset.sum_le_sum hinner
          _ = ((H0 : ℝ) / ((pmin : ℝ) * (c4 : ℝ))) * C4bfac * ∑ r ∈ Finset.Icc 1 (H0 / 2), (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) := by
              simp_rw [← mul_assoc, ← Finset.mul_sum]
          _ ≤ ((H0 : ℝ) / ((pmin : ℝ) * (c4 : ℝ))) * C4bfac * Ggeom :=
              mul_le_mul_of_nonneg_left (geom_sum_rpow_half_le (6 * L + 2) (H0 / 2)) (by positivity)
          _ = _ := by ring

private theorem shortInterval_sum_le_six_regimes {Bstar : (ZMod 2)[X]} {H1 : ℕ}
    (U0 U1 U2 U4bi R3 R4 : Finset (ZMod 2)[X])
    (h0s : U0 ⊆ shortInterval Bstar H1) (h1s : U1 ⊆ shortInterval Bstar H1)
    (h2s : U2 ⊆ shortInterval Bstar H1) (h4s : U4bi ⊆ shortInterval Bstar H1)
    (h3s : R3 ⊆ shortInterval Bstar H1) (hr4s : R4 ⊆ shortInterval Bstar H1)
    (avg : (ZMod 2)[X] → ℝ) (havg1 : ∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1)
    (hcov : ∀ F₁ ∈ shortInterval Bstar H1, F₁ ∈ U0 ∨ F₁ ∈ U1 ∨ F₁ ∈ U2 ∨ F₁ ∈ U4bi ∨ F₁ ∈ R3 ∨ F₁ ∈ R4) :
    (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ shortInterval Bstar H1, avg F₁ ≤
      (U0.card : ℝ) / (2 : ℝ) ^ H1 + (U1.card : ℝ) / (2 : ℝ) ^ H1 + (U2.card : ℝ) / (2 : ℝ) ^ H1 +
      (U4bi.card : ℝ) / (2 : ℝ) ^ H1 + (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R3, avg F₁ +
      (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R4, avg F₁ := by
  have hpt : ∀ F₁ ∈ shortInterval Bstar H1, avg F₁ ≤
      (if F₁ ∈ U0 then 1 else 0) + (if F₁ ∈ U1 then 1 else 0) + (if F₁ ∈ U2 then 1 else 0) +
      (if F₁ ∈ U4bi then 1 else 0) + (if F₁ ∈ R3 then avg F₁ else 0) + (if F₁ ∈ R4 then avg F₁ else 0) := fun F₁ hF₁ => by
    have ha := havg1 F₁
    have h0n : (0 : ℝ) ≤ if F₁ ∈ U0 then 1 else 0 := by split_ifs <;> norm_num
    have h1n : (0 : ℝ) ≤ if F₁ ∈ U1 then 1 else 0 := by split_ifs <;> norm_num
    have h2n : (0 : ℝ) ≤ if F₁ ∈ U2 then 1 else 0 := by split_ifs <;> norm_num
    have h4n : (0 : ℝ) ≤ if F₁ ∈ U4bi then 1 else 0 := by split_ifs <;> norm_num
    have h3n : (0 : ℝ) ≤ if F₁ ∈ R3 then avg F₁ else 0 := by split_ifs <;> linarith only [ha.1]
    have hr4n : (0 : ℝ) ≤ if F₁ ∈ R4 then avg F₁ else 0 := by split_ifs <;> linarith only [ha.1]
    rcases hcov F₁ hF₁ with h' | h' | h' | h' | h' | h' <;> (rw [ite_eq_left h']; linarith only [ha.1, ha.2, h0n, h1n, h2n, h4n, h3n, hr4n])
  have h1u : ∀ U : Finset (ZMod 2)[X], U ⊆ shortInterval Bstar H1 →
      (1 / (2 : ℝ) ^ H1) * (∑ F₁ ∈ shortInterval Bstar H1, if F₁ ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) / (2 : ℝ) ^ H1 := fun U hU => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU, one_div_mul_eq_div]
  have h2u : ∀ U : Finset (ZMod 2)[X], U ⊆ shortInterval Bstar H1 →
      (1 / (2 : ℝ) ^ H1) * (∑ F₁ ∈ shortInterval Bstar H1, if F₁ ∈ U then avg F₁ else 0) = (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ U, avg F₁ := fun U hU => by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hU]
  calc _ ≤ (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ shortInterval Bstar H1,
          ((if F₁ ∈ U0 then 1 else 0) + (if F₁ ∈ U1 then 1 else 0) + (if F₁ ∈ U2 then 1 else 0) +
           (if F₁ ∈ U4bi then 1 else 0) + (if F₁ ∈ R3 then avg F₁ else 0) + (if F₁ ∈ R4 then avg F₁ else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = _ := by
        simp only [Finset.sum_add_distrib, mul_add]
        rw [h1u U0 h0s, h1u U1 h1s, h1u U2 h2s, h1u U4bi h4s, h2u R3 h3s, h2u R4 hr4s]

set_option maxHeartbeats 800000 in
/-- **Unified short-interval Regime 0–4 assembly** on `anisoBox Astar Bstar H0 H1`. -/
theorem shortInterval_regime_assembly {L m H0 H1 K_eff j₀ hstar D₀ pmin c_gap c1 c3 c4 : ℕ}
    {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {Astar Bstar : (ZMod 2)[X]} (hL : 1 ≤ L) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m) (hcg : 1 ≤ c_gap)
    (hAdeg : Astar.natDegree ≤ m) (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m)
    (hmb : m / 2 ≤ H0) (hmd : H0 ≤ m + 1) (hH1 : H1 ≤ m) (hgap : m + 1 - H0 ≤ 2 * K_eff)
    (hH : shiftMaxDeg h + 1 ≤ m)
    (hD0_H1 : D₀ ≤ H1) (hj0_D0 : j₀ ≤ D₀) (hj0_pos : 1 ≤ j₀)
    (hj0_gap : 4 * (6 * L + 2 + L) * c_gap ≤ j₀)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ H0 / 6)
    (hj0_cap : (2 * L + 1) * j₀ ≤ H0 / 4)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2mb14 : (2 : ℝ) ^ (-((H0 / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (h2gap : (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hpmin_lo : H0 / 3 ≤ pmin) (hpmin_gap : m / c_gap ≤ H0 - ((H0 + 1) / 2 + pmin))
    (hBcap : 2 * (m - H0 + j₀) + 16 ≤ H1)
    (hc1_pos : 1 ≤ c1) (hH1_sl1 : 2 ≤ H1 - (m - H0)) (hc1_le : c1 ≤ min ((H1 - (m - H0)) / 2) (H0 - 1) + 1)
    (hc3_pos : 1 ≤ c3) (hH1_sl3 : 2 ≤ H1 - (m - (H0 + 1) / 2)) (hc3_le : c3 ≤ min ((H1 - (m - (H0 + 1) / 2)) / 2) ((H0 + 1) / 2 - 1) + 1)
    (hc4_pos : 1 ≤ c4) (hH1_sl4 : 2 ≤ H1 - (m - pmin)) (hc4_le : c4 ≤ min ((H1 - (m - pmin)) / 2) (pmin - 1) + 1) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
        (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
    anisoFibreL1 h Astar Bstar H0 H1 ≤
      (L : ℝ) * (Csqf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) + Csqf ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) +
        (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) * Real.exp (2 * (1 + Real.log (j₀ : ℝ)))) +
      (L : ℝ) * ((m + 1 - H0 : ℕ) : ℝ) / (c1 : ℝ) +
      Creg2 * ((m - H0 + j₀ + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * (m - H0 + j₀)) / 4 - 1 : ℕ) : ℝ) ^ 2 +
      ((m + 1 - H0 : ℕ) : ℝ) * (m : ℝ) / ((pmin : ℝ) * (c4 : ℝ)) +
      (2 * Ctail + 4) / (m : ℝ) + (L : ℝ) * C3fac * Ggeom / (c3 : ℝ) +
      (H0 : ℝ) * C4bfac * Ggeom / ((pmin : ℝ) * (c4 : ℝ)) := by
  intro V Csqf Creg2 Ctail C3fac C4bfac Ggeom
  have hv_lt : ∀ v ∈ V, v.natDegree < m := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
  have hVne : V.Nonempty := ⟨Char2Chowla.Part5.split1 (h ⟨0, by omega⟩),
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨v₀, hv₀⟩ := hVne
  let avg : (ZMod 2)[X] → ℝ := fun F₁ =>
    (|∑ F₀ ∈ shortInterval Astar H0, ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| : ℝ) /
      (2 : ℝ) ^ H0
  have havg1 : ∀ F₁, 0 ≤ avg F₁ ∧ avg F₁ ≤ 1 := fun F₁ => ⟨by positivity, by
    dsimp only [avg]; rw [div_le_one (by positivity)]
    have h1 : |∑ F₀ ∈ shortInterval Astar H0, ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| ≤ (2 : ℤ) ^ H0 := by
      calc _ ≤ ∑ _F₀ ∈ shortInterval Astar H0, (1 : ℤ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₀ _ => by
              have aux : ∀ s : Finset (Fin L), |∏ i ∈ s, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| ≤ 1 := fun s => by
                induction s using Finset.induction_on with
                | empty => simp
                | insert a s ha ih =>
                  rw [Finset.prod_insert ha, abs_mul]; have := Char2Chowla.Part17a.abs_muZMod2_le_one (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h a)
                  nlinarith [abs_nonneg (Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h a)),
                    abs_nonneg (∏ i ∈ s, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i))]
              exact aux Finset.univ))
        _ = (2 : ℤ) ^ H0 := by simp [card_shortInterval]
    exact_mod_cast h1⟩
  have hvdc : ∀ F₁ ∈ shortInterval Bstar H1, ∀ S : AdmissibleSplit h F₁ H0 j₀, avg F₁ ≤ splitVdCRhs S := fun F₁ hF₁ S => by
    have hF1m := shortInterval_monic_deg hBm hBd hH1 (by rw [Polynomial.natDegree_zero]; omega : (0 : (ZMod 2)[X]).natDegree < m) hF₁
    rw [add_zero] at hF1m
    exact anisoFibre_le_splitVdCRhs hinj hmd hH hAdeg hF1m.1 hF1m.2 S
  set U0 := (shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V, hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ∨ D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree)
  set U1 := (shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V, ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), H0 ≤ P.natDegree)
  set U2 := (shortInterval Bstar H1).filter (fun F₁ => ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
    (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₁), H0 - j₀ ≤ P₁.natDegree) ∧
    (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₂), H0 - j₀ ≤ P₂.natDegree))
  set U4bi := (shortInterval Bstar H1).filter (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
    ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree)
  set R3 := (shortInterval Bstar H1).filter (fun F₁ =>
    (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀) ∧
    (∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree < H0) ∧
    (∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₁), H0 - j₀ ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₂), H0 - j₀ ≤ P₂.natDegree))) ∧
    ∃ P ∈ largePrimes h F₁ j₀, (H0 + 1) / 2 ≤ P.natDegree)
  set R4 := (shortInterval Bstar H1).filter (fun F₁ =>
    (∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀) ∧
    ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
      P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree) ∧
    ∀ P ∈ largePrimes h F₁ j₀, P.natDegree < (H0 + 1) / 2)
  have hcov : ∀ F₁ ∈ shortInterval Bstar H1, F₁ ∈ U0 ∨ F₁ ∈ U1 ∨ F₁ ∈ U2 ∨ F₁ ∈ U4bi ∨ F₁ ∈ R3 ∨ F₁ ∈ R4 := fun F₁ hF₁ => by
    by_cases h0 : F₁ ∈ U0; · exact Or.inl h0
    by_cases h1 : F₁ ∈ U1; · exact Or.inr (Or.inl h1)
    by_cases h2 : F₁ ∈ U2; · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h4 : F₁ ∈ U4bi; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    have hn0 : ∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar ∧ (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀ := by
      intro v hv; by_contra hbad; apply h0; refine Finset.mem_filter.mpr ⟨hF₁, v, hv, ?_⟩; push Not at hbad; omega
    have hn1 : ∀ v ∈ V, ∀ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree < H0 := by
      intro v hv P hP; by_contra hbad; apply h1; exact Finset.mem_filter.mpr ⟨hF₁, v, hv, P, hP, by omega⟩
    have hn2 : ∀ v₁ ∈ V, ∀ v₂ ∈ V, v₁ ≠ v₂ → ¬ ((∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₁), H0 - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₂), H0 - j₀ ≤ P₂.natDegree)) := by
      intro v₁ hv1 v₂ hv2 hne hboth; apply h2; exact Finset.mem_filter.mpr ⟨hF₁, v₁, hv1, v₂, hv2, hne, hboth⟩
    have hn4 : ¬ (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
        P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree) :=
      fun hex => h4 (Finset.mem_filter.mpr ⟨hF₁, hex⟩)
    by_cases h3 : ∃ P ∈ largePrimes h F₁ j₀, (H0 + 1) / 2 ≤ P.natDegree
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hF₁, hn0, hn1, hn2, h3⟩)))))
    · push Not at h3; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hF₁, hn0, hn4, h3⟩)))))
  have hsplit : anisoFibreL1 h Astar Bstar H0 H1 ≤
      (U0.card : ℝ) / (2 : ℝ) ^ H1 + (U1.card : ℝ) / (2 : ℝ) ^ H1 + (U2.card : ℝ) / (2 : ℝ) ^ H1 +
      (U4bi.card : ℝ) / (2 : ℝ) ^ H1 + (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R3, avg F₁ + (1 / (2 : ℝ) ^ H1) * ∑ F₁ ∈ R4, avg F₁ :=
    shortInterval_sum_le_six_regimes U0 U1 U2 U4bi R3 R4 (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      avg havg1 hcov
  have hU0 := shortInterval_regime0_density (hstar := hstar) hBm hBd hH1 hv_lt hD0_H1 hj0_D0 hj0_pos
  have hU1 := shortInterval_regime1_density hBm hBd hH1 hv_lt (by omega) hH1_sl1 hc1_pos hc1_le
  have hU2 : (U2.card : ℝ) / (2 : ℝ) ^ H1 ≤
      Creg2 * ((m - H0 + j₀ + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * (m - H0 + j₀)) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
    set Bcap := m - H0 + j₀
    have hcov2 : U2 ⊆ ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
        (shortInterval Bstar H1).filter (fun F₁ =>
          (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + p.1), m - Bcap ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + p.2), m - Bcap ≤ P₂.natDegree))) := by
      intro F₁ hF₁; have hm := Finset.mem_filter.mp hF₁; obtain ⟨v₁, hv1, v₂, hv2, hne, ⟨P₁, hP1, hd1⟩, ⟨P₂, hP2, hd2⟩⟩ := hm.2
      exact Finset.mem_biUnion.mpr ⟨(v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1, hv2⟩, hne⟩,
        Finset.mem_filter.mpr ⟨hm.1, ⟨P₁, hP1, by dsimp only [Bcap]; omega⟩, ⟨P₂, hP2, by dsimp only [Bcap]; omega⟩⟩⟩
    have hnat2 := (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    have hR2 : (U2.card : ℝ) / (2 : ℝ) ^ H1 ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
        (((shortInterval Bstar H1).filter (fun F₁ =>
          (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + p.1), m - Bcap ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + p.2), m - Bcap ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ H1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1), Finset.sum_mul]
      have hcast : (U2.card : ℝ) ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (((shortInterval Bstar H1).filter (fun F₁ =>
            (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + p.1), m - Bcap ≤ P₁.natDegree) ∧
            (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + p.2), m - Bcap ≤ P₂.natDegree))).card : ℝ) := by exact_mod_cast hnat2
      refine hcast.trans_eq (Finset.sum_congr rfl (fun _ _ => by field_simp))
    refine hR2.trans ((Finset.sum_le_sum (fun p hp => by
      have hpm := Finset.mem_filter.mp hp; have hpr := Finset.mem_product.mp hpm.1
      exact shortInterval_regime2_density hpm.2 hBm hBd hH1 (hv_lt p.1 hpr.1) (hv_lt p.2 hpr.2) hBcap)).trans_eq ?_)
    simp_rw [← Finset.sum_div, ← Finset.sum_mul]; rfl
  have hU4bi := shortInterval_regime4bi_density (H0 := H0) hBm hBd hH1 (hv_lt v₀ hv₀) (by omega) hH1_sl4 hc4_pos hc4_le
  have hcgm : c_gap ≤ m := by
    have h1 : c_gap ≤ j₀ := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4 * (6 * L + 2 + L))) hj0_gap
    have h2 : j₀ ≤ H0 / 4 := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * L + 1)) hj0_cap
    omega
  have hR3 := shortInterval_regime3_L1 hL hm100 hKm hBm hBd hmb hmd hH1 hgap hR_sum hj0_cap h2j0 h2mb14 hv_lt hc3_pos hH1_sl3 hc3_le avg hvdc
  have hR4 := shortInterval_regime4_L1 hL hm100 hKm hcg hcgm hBm hBd hmb hmd hH1 hgap hj0_gap hR_sum hj0_cap h2j0 h2mb14 h2gap
    hpmin_lo hpmin_gap hv₀ hv_lt hc4_pos hH1_sl4 hc4_le avg hvdc
  have hsum2 : Ctail / (m : ℝ) + (Ctail + 4) / (m : ℝ) = (2 * Ctail + 4) / (m : ℝ) := by ring
  linarith only [hsplit, hU0, hU1, hU2, hU4bi, hR3, hR4, hsum2]

/-! ## §4. Main Theorem: Isotropic Short-Interval Chowla (`θ_0 = 1`) -/

private theorem iso_large_m_combine {L m Δ H0 H1 j₀ c : ℕ}
    {Csqf Creg2 Ctail C3fac C4bfac Ggeom M_cut lhs t0 t1 t2 : ℝ}
    (hL : 1 ≤ L) (hm400 : 400 ≤ m) (hΔm : 20 * (Δ + 1) ≤ m) (hj0_le : j₀ ≤ H0 / 4)
    (hH0_eq : H0 = ((2 * m + 1 - Δ) + 1) / 2) (hH1_eq : H1 = (2 * m + 1 - Δ) / 2) (hc_eq : c = m / 20)
    (hR2nn : 0 ≤ Creg2) (hGnn : 0 ≤ Ggeom) (hCt_nn : 0 ≤ Ctail) (hC3_nn : 0 ≤ C3fac) (hC4_nn : 0 ≤ C4bfac) (hM_nn : 0 ≤ M_cut)
    (ht0 : t0 ≤ 1 / (m : ℝ)) (ht1 : t1 ≤ 1 / (m : ℝ)) (ht2 : t2 ≤ 1 / (m : ℝ))
    (hj0_sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ))
    (hassem : lhs ≤
      (L : ℝ) * (Csqf ^ 2 * t0 + Csqf ^ 2 * t1 + t2) +
      (L : ℝ) * ((m + 1 - H0 : ℕ) : ℝ) / (c : ℝ) +
      Creg2 * ((m - H0 + j₀ + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * (m - H0 + j₀)) / 4 - 1 : ℕ) : ℝ) ^ 2 +
      ((m + 1 - H0 : ℕ) : ℝ) * (m : ℝ) / (((H0 / 3 : ℕ) : ℝ) * (c : ℝ)) +
      (2 * Ctail + 4) / (m : ℝ) + (L : ℝ) * C3fac * Ggeom / (c : ℝ) +
      (H0 : ℝ) * C4bfac * Ggeom / (((H0 / 3 : ℕ) : ℝ) * (c : ℝ))) :
    lhs ≤ (4 * (M_cut + 60 * (L : ℝ) + (L : ℝ) * (2 * Csqf ^ 2 + 1) + 25 * (L : ℝ) + 2048 * Creg2 +
      120 + 2 * Ctail + 4 + 25 * (L : ℝ) * C3fac * Ggeom + 120 * C4bfac * Ggeom)) *
      ((Δ + 1 : ℝ) / (2 * m + 1 : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hpmin_pos : (0 : ℝ) < ((H0 / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < H0 / 3)
  have hc_ge : (m : ℝ) / 21 ≤ (c : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 21)]; exact_mod_cast (by omega : m ≤ c * 21)
  have hpmin_ge : (m : ℝ) / 4 ≤ ((H0 / 3 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]; exact_mod_cast (by omega : m ≤ (H0 / 3) * 4)
  have hden_ge : (m : ℝ) / 16 ≤ (((H1 - 2 * (m - H0 + j₀)) / 4 - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
    exact_mod_cast (by omega : m ≤ ((H1 - 2 * (m - H0 + j₀)) / 4 - 1) * 16)
  have hden2 : (m : ℝ) ^ 2 / 256 ≤ (((H1 - 2 * (m - H0 + j₀)) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
    nlinarith only [hden_ge, hm_pos]
  have hnum_le : ((m - H0 + j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ 8 * (Δ + 1 : ℝ) * (m : ℝ) := by
    have hle : ((m - H0 + j₀ + 1 : ℕ) : ℝ) ≤ (Δ + 1 : ℝ) + ((j₀ : ℝ) + 1) := by
      have : m - H0 + j₀ + 1 ≤ Δ + 1 + (j₀ + 1) := by omega
      exact_mod_cast this
    have hΔmR : (Δ + 1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : Δ + 1 ≤ m)
    have hΔ1 : (1 : ℝ) ≤ (Δ + 1 : ℝ) := by linarith only [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ (Δ : ℝ))]
    have hle2 : ((m - H0 + j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ ((Δ + 1 : ℝ) + ((j₀ : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    nlinarith only [hle2, sq_nonneg ((Δ + 1 : ℝ) - ((j₀ : ℝ) + 1)), hΔmR, hΔ1, hj0_sq, hm_pos]
  have hr2_le : Creg2 * ((m - H0 + j₀ + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * (m - H0 + j₀)) / 4 - 1 : ℕ) : ℝ) ^ 2 ≤
      2048 * Creg2 * ((Δ + 1 : ℝ) / (m : ℝ)) := by
    have hden_pos : (0 : ℝ) < (((H1 - 2 * (m - H0 + j₀)) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith only [hden2, pow_pos hm_pos 2]
    rw [div_le_iff₀ hden_pos]
    have h1 : Creg2 * ((m - H0 + j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ Creg2 * (8 * (Δ + 1 : ℝ) * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hnum_le hR2nn
    have h2 : Creg2 * (8 * (Δ + 1 : ℝ) * (m : ℝ)) = 2048 * Creg2 * ((Δ + 1 : ℝ) / (m : ℝ)) * ((m : ℝ) ^ 2 / 256) := by
      field_simp; ring
    have h3 : 2048 * Creg2 * ((Δ + 1 : ℝ) / (m : ℝ)) * ((m : ℝ) ^ 2 / 256) ≤
        2048 * Creg2 * ((Δ + 1 : ℝ) / (m : ℝ)) * (((H1 - 2 * (m - H0 + j₀)) / 4 - 1 : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hden2 (by positivity)
    linarith only [h1, h2, h3]
  have h1_le : (L : ℝ) * ((m + 1 - H0 : ℕ) : ℝ) / (c : ℝ) ≤ 21 * (L : ℝ) * ((Δ + 1 : ℝ) / (m : ℝ)) := by
    have hnum : ((m + 1 - H0 : ℕ) : ℝ) ≤ (Δ + 1 : ℝ) := by exact_mod_cast (by omega : m + 1 - H0 ≤ Δ + 1)
    rw [div_le_iff₀ hc_pos]
    have h1 := mul_le_mul_of_nonneg_left hnum (Nat.cast_nonneg L)
    have h2 : (L : ℝ) * (Δ + 1 : ℝ) = 21 * (L : ℝ) * ((Δ + 1 : ℝ) / (m : ℝ)) * ((m : ℝ) / 21) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hc_ge (by positivity : 0 ≤ 21 * (L : ℝ) * ((Δ + 1 : ℝ) / (m : ℝ)))
    linarith only [h1, h2, h3]
  have hden84 : (m : ℝ) ^ 2 / 84 ≤ ((H0 / 3 : ℕ) : ℝ) * (c : ℝ) := by
    have := mul_le_mul hpmin_ge hc_ge (by positivity) (by positivity)
    linarith only [this]
  have h4bi_le : ((m + 1 - H0 : ℕ) : ℝ) * (m : ℝ) / (((H0 / 3 : ℕ) : ℝ) * (c : ℝ)) ≤ 84 * ((Δ + 1 : ℝ) / (m : ℝ)) := by
    have hnum : ((m + 1 - H0 : ℕ) : ℝ) ≤ (Δ + 1 : ℝ) := by exact_mod_cast (by omega : m + 1 - H0 ≤ Δ + 1)
    rw [div_le_iff₀ (mul_pos hpmin_pos hc_pos)]
    have h1 := mul_le_mul_of_nonneg_right hnum hm_pos.le
    have h2 : (Δ + 1 : ℝ) * (m : ℝ) = 84 * ((Δ + 1 : ℝ) / (m : ℝ)) * ((m : ℝ) ^ 2 / 84) := by field_simp
    have h3 := mul_le_mul_of_nonneg_left hden84 (by positivity : 0 ≤ 84 * ((Δ + 1 : ℝ) / (m : ℝ)))
    linarith only [h1, h2, h3]
  have h3_le : (L : ℝ) * C3fac * Ggeom / (c : ℝ) ≤ 21 * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
    rw [div_le_div_iff₀ hc_pos hm_pos]
    have hnn : 0 ≤ (L : ℝ) * C3fac * Ggeom := by positivity
    nlinarith only [hc_ge, hnn]
  have h4_le : (H0 : ℝ) * C4bfac * Ggeom / (((H0 / 3 : ℕ) : ℝ) * (c : ℝ)) ≤ 120 * C4bfac * Ggeom / (m : ℝ) := by
    have hH0_le : (H0 : ℝ) ≤ 10 * (m : ℝ) / 9 := by
      have : (9 : ℝ) * (H0 : ℝ) ≤ 10 * (m : ℝ) := by exact_mod_cast (by omega : 9 * H0 ≤ 10 * m)
      linarith only [this]
    rw [div_le_div_iff₀ (mul_pos hpmin_pos hc_pos) hm_pos]
    have hCG : 0 ≤ C4bfac * Ggeom := mul_nonneg hC4_nn hGnn
    have hprod : (H0 : ℝ) * (m : ℝ) ≤ 120 * (((H0 / 3 : ℕ) : ℝ) * (c : ℝ)) := by
      nlinarith only [hH0_le, hden84, hm_pos]
    calc (H0 : ℝ) * C4bfac * Ggeom * (m : ℝ) = (C4bfac * Ggeom) * ((H0 : ℝ) * (m : ℝ)) := by ring
      _ ≤ (C4bfac * Ggeom) * (120 * (((H0 / 3 : ℕ) : ℝ) * (c : ℝ))) := mul_le_mul_of_nonneg_left hprod hCG
      _ = 120 * C4bfac * Ggeom * (((H0 / 3 : ℕ) : ℝ) * (c : ℝ)) := by ring
  have h0_le : (L : ℝ) * (Csqf ^ 2 * t0 + Csqf ^ 2 * t1 + t2) ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) * (1 / (m : ℝ)) := by
    have hsq := sq_nonneg Csqf
    have h1 : Csqf ^ 2 * t0 + Csqf ^ 2 * t1 + t2 ≤ (2 * Csqf ^ 2 + 1) * (1 / (m : ℝ)) := by nlinarith only [ht0, ht1, ht2, hsq]
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg L)).trans_eq (by ring)
  have h2m1 : (2 * m + 1 : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ 3 * m)
  have h2m1_pos : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
  have hinv_le : (1 : ℝ) / (m : ℝ) ≤ 3 * ((Δ + 1 : ℝ) / (2 * m + 1 : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hm_pos h2m1_pos]
    have hΔ1 : (1 : ℝ) ≤ (Δ + 1 : ℝ) := by linarith only [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ (Δ : ℝ))]
    nlinarith only [h2m1, hΔ1, hm_pos]
  have hΔ_ratio : (Δ + 1 : ℝ) / (m : ℝ) ≤ 3 * ((Δ + 1 : ℝ) / (2 * m + 1 : ℝ)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hm_pos h2m1_pos]
    nlinarith only [h2m1, show (0 : ℝ) ≤ (Δ + 1 : ℝ) by positivity]
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hsq_nn : 0 ≤ Csqf ^ 2 := sq_nonneg Csqf
  have hA1 := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) by nlinarith only [hL_nn, hsq_nn])
  have hA2 := mul_le_mul_of_nonneg_left hΔ_ratio (show 0 ≤ 21 * (L : ℝ) by positivity)
  have hA3 := mul_le_mul_of_nonneg_left hΔ_ratio (show 0 ≤ 2048 * Creg2 by positivity)
  have hA4 := mul_le_mul_of_nonneg_left hΔ_ratio (show 0 ≤ (84 : ℝ) by norm_num)
  have hA5 := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ 2 * Ctail + 4 by linarith only [hCt_nn])
  have hA6 := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ 21 * (L : ℝ) * C3fac * Ggeom by positivity)
  have hA7 := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ 120 * C4bfac * Ggeom by positivity)
  have hC1 : 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) := by nlinarith only [hL_nn, hsq_nn]
  have hC2 : 0 ≤ (L : ℝ) * C3fac * Ggeom := by positivity
  have hC3 : 0 ≤ C4bfac * Ggeom := mul_nonneg hC4_nn hGnn
  have hfac_le : 3 * ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 21 * (L : ℝ) + 2048 * Creg2 + 84 + (2 * Ctail + 4) +
      21 * (L : ℝ) * C3fac * Ggeom + 120 * C4bfac * Ggeom) ≤
      4 * (M_cut + 60 * (L : ℝ) + (L : ℝ) * (2 * Csqf ^ 2 + 1) + 25 * (L : ℝ) + 2048 * Creg2 +
      120 + 2 * Ctail + 4 + 25 * (L : ℝ) * C3fac * Ggeom + 120 * C4bfac * Ggeom) := by
    linarith only [hM_nn, hL_nn, hR2nn, hCt_nn, hC1, hC2, hC3]
  have hfin := mul_le_mul_of_nonneg_right hfac_le (show 0 ≤ (Δ + 1 : ℝ) / (2 * m + 1 : ℝ) by positivity)
  rw [div_eq_mul_one_div (2 * Ctail + 4)] at hassem
  rw [div_eq_mul_one_div (21 * (L : ℝ) * C3fac * Ggeom)] at h3_le
  rw [div_eq_mul_one_div (120 * C4bfac * Ggeom)] at h4_le
  linarith only [hassem, h0_le, h1_le, hr2_le, h4bi_le, h3_le, h4_le, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hfin]

/-- **Theorem (Isotropic Short-Interval Chowla, `θ_0 = 1`)**:
for any `L ≥ 1` and injective `h : Fin L → (ZMod 2)[X]`, on `F* + V_H` with `F* ∈ MonicDeg (2*m + 1)`
and `H = 2*m + 1 - Δ` (`6 * Δ ≤ 2 * m + 1`), `anisoFibreL1 ≤ C * ((Δ + 1) / (2 * m + 1))`. -/
theorem thm_isotropic_short_interval_chowla (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ m Δ : ℕ, 6 * Δ ≤ 2 * m + 1 →
      ∀ Fstar : (ZMod 2)[X], Fstar.Monic → Fstar.natDegree = 2 * m + 1 →
        anisoFibreL1 h (Char2Chowla.Part5.split0 Fstar) (Char2Chowla.Part5.split1 Fstar)
          (((2 * m + 1 - Δ) + 1) / 2) ((2 * m + 1 - Δ) / 2) ≤
          C * ((Δ + 1 : ℝ) / (2 * m + 1 : ℝ)) := by
  set V := fibreShifts h; set H_max := shiftMaxDeg h; set D_bad := (badShiftPoly h).natDegree
  obtain ⟨M₀, hM0_ge, hM0_spec⟩ := exists_short_interval_params L D_bad H_max 8 hL (by decide)
  set Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  set Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
    64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
      (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
  set Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
  set Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
  set C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
  set C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
  set M_cut : ℕ := max M₀ (max (200 * L + H_max + D_bad + 400) 400)
  set C : ℝ := 4 * ((M_cut : ℝ) + 60 * (L : ℝ) + (L : ℝ) * (2 * Csqf ^ 2 + 1) + 25 * (L : ℝ) + 2048 * Creg2 +
    120 + 2 * Ctail + 4 + 25 * (L : ℝ) * C3fac * Ggeom + 120 * C4bfac * Ggeom)
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
    linarith)
  have hR2nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have _ := eulerFacSq_nonneg (p.1 + p.2); positivity)
  have hCt_nn : 0 ≤ Ctail := by dsimp only [Ctail]; positivity
  have hC3_nn : 0 ≤ C3fac := by dsimp only [C3fac]; positivity
  have hC4_nn : 0 ≤ C4bfac := by dsimp only [C4bfac]; positivity
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  have hM_nn : (0 : ℝ) ≤ (M_cut : ℝ) := Nat.cast_nonneg M_cut
  have hsq_nn : 0 ≤ Csqf ^ 2 := sq_nonneg Csqf
  have h1c : 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) := by nlinarith only [hL_nn, hsq_nn]
  have h2c : 0 ≤ 25 * (L : ℝ) * C3fac * Ggeom :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL_nn) hC3_nn) hGnn
  have h3c : 0 ≤ 120 * C4bfac * Ggeom := mul_nonneg (mul_nonneg (by norm_num) hC4_nn) hGnn
  have hCpos : 0 < C := by dsimp only [C]; linarith only [hM_nn, hL_nn, hR2nn, hCt_nn, h1c, h2c, h3c]
  refine ⟨C, hCpos, fun m Δ hΔ Fstar hFsm hFsd => ?_⟩
  set Astar := Char2Chowla.Part5.split0 Fstar
  set Bstar := Char2Chowla.Part5.split1 Fstar
  set H0 := ((2 * m + 1 - Δ) + 1) / 2
  set H1 := (2 * m + 1 - Δ) / 2
  by_cases htriv : m < M_cut ∨ m < 20 * L * (Δ + 1)
  · refine (anisoFibreL1_le_one h Astar Bstar H0 H1).trans ?_
    have hpos : (0 : ℝ) < (2 * m + 1 : ℝ) := by positivity
    rw [mul_div_assoc', le_div_iff₀ hpos, one_mul]
    rcases htriv with hm_small | hΔ_big
    · have hm_le : (2 * m + 1 : ℝ) ≤ 4 * (M_cut : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ 4 * M_cut)
      have h4C : 4 * (M_cut : ℝ) ≤ C := by dsimp only [C]; linarith only [hL_nn, hR2nn, hCt_nn, h1c, h2c, h3c]
      have hΔ1 : (1 : ℝ) ≤ (Δ + 1 : ℝ) := by linarith only [(Nat.cast_nonneg Δ : (0 : ℝ) ≤ (Δ : ℝ))]
      nlinarith only [hm_le, h4C, hΔ1, hM_nn]
    · have hΔ_le : (2 * m + 1 : ℝ) ≤ 60 * (L : ℝ) * ((Δ + 1 : ℝ)) := by
        have hnat : 2 * m + 1 ≤ 60 * L * (Δ + 1) := by nlinarith only [hΔ_big, hL]
        have hR : ((2 * m + 1 : ℕ) : ℝ) ≤ ((60 * L * (Δ + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; exact hR
      have h60C : 60 * (L : ℝ) ≤ C := by dsimp only [C]; linarith only [hM_nn, hL_nn, hR2nn, hCt_nn, h1c, h2c, h3c]
      nlinarith only [hΔ_le, h60C, show (0 : ℝ) ≤ (Δ + 1 : ℝ) by positivity]
  · push Not at htriv
    obtain ⟨hm_ge, hKm⟩ := htriv
    have hF_split : Astar.natDegree ≤ m ∧ Bstar.Monic ∧ Bstar.natDegree = m := by
      have hF := Char2Chowla.Part5.frobenius_split_exists Fstar
      have hA : Astar.natDegree ≤ m := by
        by_contra hgt; push Not at hgt
        have hA0 : Astar ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hgt; omega
        have hnz : Astar.coeff Astar.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
        rw [Char2Chowla.Part17d.coeff_split0_eq] at hnz
        exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hFsd]; omega))
      have hB0 : Bstar ≠ 0 := fun h0 => by
        rw [show Char2Chowla.Part5.split1 Fstar = Bstar from rfl, h0, zero_pow (by decide), mul_zero, add_zero] at hF
        have hd := congrArg Polynomial.natDegree hF; rw [hFsd, Polynomial.natDegree_pow] at hd; omega
      have hBdeg : Bstar.natDegree = m := by
        have hle : Bstar.natDegree ≤ m := by
          by_contra hgt; push Not at hgt
          have hnz : Bstar.coeff Bstar.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hB0
          rw [Char2Chowla.Part17d.coeff_split1_eq] at hnz
          exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hFsd]; omega))
        have hge : m ≤ Bstar.natDegree := by
          have hlc : Fstar.coeff (2 * m + 1) = 1 := by rw [← hFsd]; exact hFsm.coeff_natDegree
          exact Polynomial.le_natDegree_of_ne_zero (by rw [Char2Chowla.Part17d.coeff_split1_eq, hlc]; decide)
        omega
      exact ⟨hA, Char2Chowla.Part17a.monic_of_ne_zero hB0, hBdeg⟩
    have hΔm : 20 * (Δ + 1) ≤ m := le_trans (Nat.mul_le_mul_right _ (by omega : 20 ≤ 20 * L)) hKm
    have hmb : m / 2 ≤ H0 := by dsimp only [H0]; omega
    have hmd : H0 ≤ m + 1 := by dsimp only [H0]; omega
    have hH1_le : H1 ≤ m := by dsimp only [H1]; omega
    obtain ⟨hj0_12, hj0_gap, hj0_D0, hR_sum, hj0_cap, h2j0, h2hst, h_rk, h2mb14, h2gap, hj0_sq⟩ :=
      hM0_spec m H0 (by omega) hmb hmd
    set j₀ := Nat.ceil (((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ) * Real.log (m : ℝ) / Real.log 2)
    set hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1)
    set D₀ := H0 / (12 * L)
    set c := m / 20
    have hj0_le : j₀ ≤ H0 / 4 := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hj0_cap
    have hD0_le : D₀ ≤ H0 / 12 := Nat.div_le_div_left (by omega : 12 ≤ 12 * L) (by decide)
    have hassem := shortInterval_regime_assembly (K_eff := Δ + 1) (j₀ := j₀) (hstar := hstar) (D₀ := D₀)
      (pmin := H0 / 3) (c_gap := 8) (c1 := c) (c3 := c) (c4 := c)
      hinj hL (by omega) hKm (by decide) hF_split.1 hF_split.2.1 hF_split.2.2 hmb hmd hH1_le (by dsimp only [H0]; omega)
      (by omega) (by dsimp only [H0, H1] at hD0_le ⊢; omega) hj0_D0 (by omega) hj0_gap hR_sum hj0_cap h2j0 h2mb14 h2gap
      le_rfl (by dsimp only [H0]; omega) (by dsimp only [H0, H1] at hj0_le ⊢; omega)
      (by dsimp only [c]; omega) (by dsimp only [H0, H1]; omega) (by dsimp only [c, H0, H1]; omega)
      (by dsimp only [c]; omega) (by dsimp only [H0, H1]; omega) (by dsimp only [c, H0, H1]; omega)
      (by dsimp only [c]; omega) (by dsimp only [H0, H1]; omega) (by dsimp only [c, H0, H1]; omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h2H1 : (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) ≤ 1 / (m : ℝ) := by
      have h1' : (m : ℝ) / 2 - (H1 : ℝ) ≤ -((H0 / 14 : ℕ) : ℝ) := by
        have : H0 / 14 + m / 2 + 1 ≤ H1 := by dsimp only [H0, H1]; omega
        have hR : ((H0 / 14 + m / 2 + 1 : ℕ) : ℝ) ≤ (H1 : ℝ) := by exact_mod_cast this
        have hm2 : (m : ℝ) / 2 ≤ ((m / 2 : ℕ) : ℝ) + 1 := by
          have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m ≤ 2 * (m / 2) + 1)
          linarith only [this]
        push_cast at hR; linarith only [hR, hm2]
      calc (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ))
          ≤ (2 : ℝ) ^ (-((H0 / 14 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1'
        _ = (2 : ℝ) ^ (-((H0 / 14 : ℕ) : ℤ)) := by rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
        _ ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)) := h2mb14
        _ ≤ 1 / (m : ℝ) := by
            rw [_root_.zpow_neg, zpow_natCast, one_div]
            exact inv_anti₀ hm_pos (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity))
    have h2hst1 : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) := h2hst.trans (by
      rw [one_div_le_one_div (pow_pos hm_pos 2) hm_pos]; nlinarith only [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)])
    exact iso_large_m_combine hL (by omega) hΔm hj0_le rfl rfl rfl hR2nn hGnn hCt_nn hC3_nn hC4_nn hM_nn
      h2hst1 h2H1 h_rk hj0_sq hassem

end Char2Chowla.Part25a2
