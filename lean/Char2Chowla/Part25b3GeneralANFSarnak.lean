/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25b3BExtraRegimeBounds

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25b3: General Bounded-ANF Sarnak Disjointness (`O_h(2^D / n)`)

Formalizes Crown Jewel B3 over `(ZMod 2)[X]`:
1. `unconstrained_bot_step_stabilizer`: exact stabilizer density `2^{-deg P}` for unconstrained `U_bot` steps.
2. `prop_multifibre_vdc_extra_steps`: Multi-Fibre VdC with `e = D - (3 * t + 2)` extra `⊤` steps.
3. `thm_sarnak_bounded_anf_disjointness`: uniform `O_h(2^D / n)` disjointness for ALL `n ≥ 1`, `D ≥ 1`.
4. `cor_additive_poly_phase_sarnak`: polynomial-phase Sarnak disjointness `O_h((d + 1) / n)`.

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25b3

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25b1
open Char2Chowla.Part25b2A
open Char2Chowla.Part25b2
open Char2Chowla.Part25b3A
open scoped Classical

/-! ## §1. Unconstrained `U_bot` Stabilizer & Extra-Step Multi-Fibre VdC -/

/-- Unconstrained `U_bot` step has exact stabilizer density `2^{-deg P}` (zero `+1` error). -/
theorem unconstrained_bot_step_stabilizer {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    {P : (ZMod 2)[X]} (hPm : P.Monic) (hPd : P.natDegree ≤ α + β) (t : (ZMod 2)[X]) :
    ((subBox α β 0).filter (fun δ => P ∣ frobNormMap δ - t ^ 2)).card =
      2 ^ (α + β - P.natDegree) := by
  have heq : (subBox α β 0).filter (fun δ => P ∣ frobNormMap δ - t ^ 2) =
      (subBox α β 0).filter (fun δ => P ∣ frobNormMap δ + t ^ 2) := by
    ext δ; simp only [Finset.mem_filter, Char2Chowla.Part17c.char2_sub_eq_add]
  rw [heq]
  exact card_subBox_filter_dvd hbal 0 hPm hPd (t ^ 2)

/-- Multi-Fibre VdC with `e = D - (3 * data.t + 2)` unconstrained `U_bot` extra steps. -/
theorem prop_multifibre_vdc_extra_steps (data : FibreSplitData) (D : ℕ)
    (Φ : (ZMod 2)[X] × (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe D Φ) :
    (|Part25b2A.subBoxTwistedSum data (Part25b2A.boolPhase Φ)| / (2 : ℝ) ^ data.mBox) ^
      (2 ^ max (3 * data.t + 1) (D - 1)) ≤ extraStepVdCRHS data (D - (3 * data.t + 2)) := by
  have hΦ' : ANFDegreeLe (3 * data.t + 2 + (D - (3 * data.t + 2))) Φ := anf_mono (by omega) hΦ
  have hexp : data.kSteps + (D - (3 * data.t + 2)) = max (3 * data.t + 1) (D - 1) := by
    unfold FibreSplitData.kSteps; omega
  rw [← hexp]
  exact prop_multifibre_vdc_twisted_extra data (D - (3 * data.t + 2)) Φ hΦ'

/-! ## §2. Pointwise Extra-Step Fibre Bounds (Even & Odd) -/

private theorem evenMaxPhaseFibre_le_splitVdCRhsD {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) {m K j₀ D : ℕ} (hK1 : 1 ≤ K) (h2Km : 4 * K ≤ m)
    (hH : shiftMaxDeg h + 1 ≤ m - K) {F₁ : Char2Chowla.Part16.MonicDeg (m - K)}
    (S : AdmissibleSplit h F₁.1 (m - (2 * K - 1)) j₀) :
    evenMaxPhaseFibre h m D F₁.1 ≤ splitVdCRhsD S D := by
  set T := {r : ℝ | ∃ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ ∧
    r = |evenTwistedFibreSum h m F₁.1 Φ| / (2 : ℝ) ^ m}
  have hne : T.Nonempty := ⟨|evenTwistedFibreSum h m F₁.1 (fun _ => 0)| / (2 : ℝ) ^ m,
    ⟨fun _ => 0, anf_mono (Nat.zero_le D) (anf_const 0), rfl⟩⟩
  refine csSup_le hne ?_
  rintro r ⟨Φ, hΦ, rfl⟩
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvlt : (Char2Chowla.Part5.split1 (h i)).natDegree < m - K :=
      lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvlt)
    exact ⟨F₁.2.1.add_of_left hlt, by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvlt), F₁.2.2]; omega⟩
  unfold evenTwistedFibreSum
  refine abs_sum_monicDeg_real_le_subBox_avg (m := m) (K := K) hK1 (by omega)
    (fun F₀ => Part25b2.boolPhase Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2) *
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ))
    (splitVdCRhsD S D) (fun F₀_base => ?_)
  let m_box := m - (2 * K - 1)
  have hαβ : (m_box + 1) / 2 + m_box / 2 = m_box := by omega
  have hbal : (m_box + 1) / 2 = m_box / 2 ∨ (m_box + 1) / 2 = m_box / 2 + 1 := by omega
  let εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun v u => evenInfSign (F₀_base.1 + u) (F₁.1 + v)
  have hε_abs : ∀ v u, |εof v u| = 1 := fun _ _ => by unfold εof evenInfSign; split_ifs <;> norm_num
  have hsingle : ∀ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) (splitPair F₀_base.1),
      ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
        Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2) =
          εof v u * chiSingleHcan (F₁.1 + v) u x *
            ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v)),
              chiMultiP (F₁.1 + v) {u} P x := by
    intro x hx v hv u hu
    obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
    have hvi : Char2Chowla.Part5.split1 (h i) = v := (Finset.mem_filter.mp hi_f).2
    have hdeg_u : (Char2Chowla.Part5.split0 (h i)).natDegree < m :=
      lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).1 (by omega)
    have hdeg_v : v.natDegree < m - K := lt_of_le_of_lt (hvi ▸ (split_deg_le_shiftMaxDeg h i).2) (by omega)
    have hMb_deg : (F₁.1 + v).natDegree = m - K := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hdeg_v), F₁.2.2]
    have hFb_m : (F₀_base.1 + Char2Chowla.Part5.split0 (h i)).Monic :=
      F₀_base.2.1.add_of_left (by
        rw [Polynomial.degree_eq_natDegree F₀_base.2.1.ne_zero, F₀_base.2.2]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg_u))
    have hFb_d : (F₀_base.1 + Char2Chowla.Part5.split0 (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₀_base.2.2]; exact hdeg_u), F₀_base.2.2]
    have hdiff_lt : (frobNormMap x + F₀_base.1).natDegree < m_box := by
      have hx0 : x + splitPair F₀_base.1 ∈ subBox ((m_box + 1) / 2) (m_box / 2) 0 := by
        rw [mem_subBox_iff] at hx ⊢
        simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.fst_add, Prod.snd_add]; exact hx
      have hfm := (mem_subBox_zero_iff_frobNormMap_mem hbal _).mp hx0
      rw [frobNormMap_add, frobNormMap_splitPair, hαβ] at hfm
      by_cases h0 : frobNormMap x + F₀_base.1 = 0
      · rw [h0, Polynomial.natDegree_zero]; dsimp only [m_box]; omega
      · have hlt := Polynomial.mem_degreeLT.mp hfm
        rw [Polynomial.degree_eq_natDegree h0] at hlt; exact WithBot.coe_lt_coe.mp hlt
    have hrew_f : frobNormMap x + Char2Chowla.Part5.split0 (h i) =
        (F₀_base.1 + Char2Chowla.Part5.split0 (h i)) + (frobNormMap x + F₀_base.1) := by
      calc _ = (frobNormMap x + Char2Chowla.Part5.split0 (h i)) + (F₀_base.1 + F₀_base.1) := by
            rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    have hδ_deg : m + (frobNormMap x + F₀_base.1).natDegree ≤ 2 * (F₁.1 + v).natDegree := by
      rw [hMb_deg]; dsimp only [m_box] at hdiff_lt; omega
    exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2 x (εof v (Char2Chowla.Part5.split0 (h i)))
      (fun W hcop hW => by
        rw [hrew_f] at hcop hW ⊢
        exact muZMod2_frob_single_even hFb_m hFb_d (hM_pos v hv).1 (hM_pos v hv).2 (by rw [hMb_deg]; omega) hδ_deg hcop hW)
  exact subBox_twisted_le_extraStepVdCRHS hinj hM_pos (splitPair F₀_base.1) εof hε_abs hsingle S
    (D - (3 * S.Bs.length + 2)) Φ (anf_mono (by omega) hΦ)

private theorem oddMaxPhaseFibre_le_splitVdCRhsD {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) {m j₀ D : ℕ} (hH : shiftMaxDeg h + 1 ≤ m)
    {F₁ : Char2Chowla.Part16.MonicDeg m} (S : AdmissibleSplit h F₁.1 (m + 1) j₀) :
    oddMaxPhaseFibre h m D F₁.1 ≤ splitVdCRhsD S D := by
  set T := {r : ℝ | ∃ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ ∧
    r = |oddTwistedFibreSum h m F₁.1 Φ| / (2 : ℝ) ^ (m + 1)}
  have hne : T.Nonempty := ⟨|oddTwistedFibreSum h m F₁.1 (fun _ => 0)| / (2 : ℝ) ^ (m + 1),
    ⟨fun _ => 0, anf_mono (Nat.zero_le D) (anf_const 0), rfl⟩⟩
  refine csSup_le hne ?_
  rintro r ⟨Φ, hΦ, rfl⟩
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvlt : (Char2Chowla.Part5.split1 (h i)).natDegree < m :=
      lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvlt)
    exact ⟨F₁.2.1.add_of_left hlt, by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvlt), F₁.2.2]; omega⟩
  set α := (m + 2) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hbij : oddTwistedFibreSum h m F₁.1 Φ =
      ∑ x ∈ subBox α β 0, Part25b2.boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁.1 ^ 2) *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ) := by
    unfold oddTwistedFibreSum
    refine Finset.sum_bij (fun F₀ _ => splitPair F₀.1)
      (fun F₀ _ => (mem_subBox_zero_iff_frobNormMap_mem hbal _).mpr (by rw [frobNormMap_splitPair, hαβ]; exact F₀.2))
      (fun a _ b _ hab => Subtype.ext (splitPair_injective hab))
      (fun x hx => ⟨⟨frobNormMap x, by rw [← hαβ]; exact (mem_subBox_zero_iff_frobNormMap_mem hbal x).mp hx⟩,
        Finset.mem_univ _, splitPair_frobNormMap x⟩)
      (fun F₀ _ => by rw [frobNormMap_splitPair])
  let εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun _ _ => oddInfSign m
  have hε_abs : ∀ v u, |εof v u| = 1 := fun _ _ => by unfold εof oddInfSign; split_ifs <;> norm_num
  have hsingle : ∀ x ∈ subBox α β 0, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2) =
        εof v u * chiSingleHcan (F₁.1 + v) u x *
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v)),
            chiMultiP (F₁.1 + v) {u} P x := by
    intro x hx v hv u hu
    obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
    have hvi : Char2Chowla.Part5.split1 (h i) = v := (Finset.mem_filter.mp hi_f).2
    have hdeg_u : (Char2Chowla.Part5.split0 (h i)).natDegree ≤ m := le_trans (split_deg_le_shiftMaxDeg h i).1 (by omega)
    have hdeg_v : v.natDegree < m := lt_of_le_of_lt (hvi ▸ (split_deg_le_shiftMaxDeg h i).2) (by omega)
    have hMb_deg : (F₁.1 + v).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hdeg_v), F₁.2.2]
    have hx_deg : (frobNormMap x).natDegree ≤ m := by
      have hm := (mem_subBox_zero_iff_frobNormMap_mem hbal x).mp hx; rw [hαβ] at hm
      by_cases h0 : frobNormMap x = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · have hlt := Polynomial.mem_degreeLT.mp hm; rw [Polynomial.degree_eq_natDegree h0] at hlt
        have : (frobNormMap x).natDegree < m + 1 := WithBot.coe_lt_coe.mp hlt
        omega
    have hF0_le : (frobNormMap x + Char2Chowla.Part5.split0 (h i)).natDegree ≤ m :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hx_deg hdeg_u)
    exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2 x (oddInfSign m)
      (fun W hcop hW => muZMod2_frob_single_odd (by omega : 1 ≤ m) hF0_le (hM_pos v hv).1 hMb_deg hcop hW)
  rw [hbij, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
  simpa only [splitVdCRhsD] using subBox_twisted_le_extraStepVdCRHS hinj hM_pos 0 εof hε_abs hsingle S
    (D - (3 * S.Bs.length + 2)) Φ (anf_mono (by omega) hΦ)

/-! ## §4. Bounded-ANF Sarnak Disjointness & Additive Polynomial-Phase Corollary -/

private theorem degreeLT_avg_of_slice_unif {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, ∀ (f : ℕ → (ZMod 2)[X] → ℝ) (C_sl : ℝ), 0 < C_sl →
      (∀ m F₁, 0 ≤ f m F₁ ∧ f m F₁ ≤ 1) →
      (∀ m K : ℕ, 1 ≤ K → 20 * L * K ≤ m →
        (1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1 ≤ C_sl * (K : ℝ) / (m : ℝ)) →
      ∀ m : ℕ, 1 ≤ m →
        (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f m F₁.1 ≤ (2 * C_sl + 4 + (M₀ : ℝ)) / (m : ℝ) := by
  obtain ⟨M₀, _, hM0⟩ := Char2Chowla.Part24b2CR.exists_large_m_params L 0 0 hL
  refine ⟨M₀, fun f C_sl hCsl hf1 hslice m hm1 => ?_⟩
  have htriv : (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f m F₁.1 ≤ 1 := by
    calc _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _F₁ : Polynomial.degreeLT (ZMod 2) m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (hf1 m F₁.1).2)) (by positivity)
      _ = 1 := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]
  by_cases hmM : m < M₀
  · refine htriv.trans ?_; rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), one_mul]
    have : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hmM
    linarith
  · push Not at hmM
    have hpart : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f m F₁.1) =
        f m 0 + ∑ K ∈ Finset.Icc 1 m, ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1 := by
      have h0mem : (0 : Polynomial.degreeLT (ZMod 2) m) ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0mem]
      congr 1
      have hbi : (Finset.univ.erase (0 : Polynomial.degreeLT (ZMod 2) m)) =
          (Finset.Icc 1 m).biUnion (fun K => (Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 ≠ 0 ∧ F₁.1.natDegree = m - K))) := by
        ext F₁; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, true_and]
        constructor
        · intro hne
          have hne0 : F₁.1 ≠ 0 := fun h0 => hne (Subtype.ext h0)
          have hlt : F₁.1.natDegree < m := by
            have := Polynomial.mem_degreeLT.mp F₁.2; rw [Polynomial.degree_eq_natDegree hne0] at this; exact WithBot.coe_lt_coe.mp this
          exact ⟨m - F₁.1.natDegree, ⟨by omega, by omega⟩, hne0, by omega⟩
        · rintro ⟨_, _, hne0, _⟩ h0; exact hne0 (congrArg Subtype.val h0)
      rw [hbi, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl (fun K hK => ?_)
        have hKm := Finset.mem_Icc.mp hK
        refine Finset.sum_bij (fun (F₁ : Polynomial.degreeLT (ZMod 2) m) hF₁ => (⟨F₁.1, Char2Chowla.Part17a.monic_of_ne_zero (Finset.mem_filter.mp hF₁).2.1, (Finset.mem_filter.mp hF₁).2.2⟩ : Char2Chowla.Part16.MonicDeg (m - K)))
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h' => Subtype.ext (congrArg (fun x : Char2Chowla.Part16.MonicDeg (m - K) => x.1) h'))
          (fun M _ => ⟨⟨M.1, Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]; exact WithBot.coe_lt_coe.mpr (show m - K < m by omega))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.2.1.ne_zero, M.2.2⟩, rfl⟩) (fun _ _ => rfl)
      · intro K₁ _ K₂ _ hne; refine Finset.disjoint_left.mpr (fun F₁ h1 h2 => ?_)
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2
        have hK1 := Finset.mem_Icc.mp (by assumption : K₁ ∈ Finset.Icc 1 m)
        have hK2 := Finset.mem_Icc.mp (by assumption : K₂ ∈ Finset.Icc 1 m)
        omega
    have hdecomp : (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f m F₁.1 ≤
        1 / (2 : ℝ) ^ m + ∑ K ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ K *
          ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1) := by
      rw [hpart, mul_add, Finset.mul_sum]
      refine add_le_add (by have := (hf1 m 0).2; rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right this (by positivity)) ?_
      refine Finset.sum_le_sum (fun K hK => le_of_eq ?_)
      have hKm := Finset.mem_Icc.mp hK
      rw [← mul_assoc, _root_.one_div_pow, one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hKm.2]
    set K₀ := m / (20 * L)
    have hK0_le : K₀ ≤ m := Nat.div_le_self m (20 * L)
    have hsplit : (∑ K ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) =
        (∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) +
        (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun K h1 h2 => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega))]
      refine Finset.sum_congr (by generalize K₀ = k0 at hK0_le ⊢; ext K; simp only [Finset.mem_union, Finset.mem_Icc]; omega) (fun _ _ => rfl)
    have hmain : (∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) ≤
        2 * C_sl / (m : ℝ) := by
      calc _ ≤ ∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K * (C_sl * (K : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum (fun K hK => mul_le_mul_of_nonneg_left (hslice m K (Finset.mem_Icc.mp hK).1
              ((Nat.mul_le_mul_left (20 * L) (Finset.mem_Icc.mp hK).2).trans (Nat.mul_div_le m (20 * L)))) (by positivity))
        _ = (C_sl / (m : ℝ)) * ∑ K ∈ Finset.Icc 1 K₀, (K : ℝ) * (1 / 2 : ℝ) ^ K := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (C_sl / (m : ℝ)) * 2 := mul_le_mul_of_nonneg_left (Char2Chowla.Part24b2CR.sum_k_two_pow_neg_le K₀) (by positivity)
        _ = 2 * C_sl / (m : ℝ) := by ring
    have htail : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) ≤
        1 / (m : ℝ) := by
      have hgeom : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K) ≤ (1 / 2 : ℝ) ^ K₀ := by
        have hsh : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K) = (1 / 2 : ℝ) ^ (K₀ + 1) * ∑ j ∈ Finset.range (m - K₀), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun K _ => K - (K₀ + 1)) (fun K hK => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hK; omega))
            (fun a ha b hb h' => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
            (fun j hj => ⟨K₀ + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun K hK => by rw [← pow_add]; congr 1; have := Finset.mem_Icc.mp hK; omega)
        rw [hsh, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
          show (1 / 2 : ℝ) ^ (K₀ + 1) * (((1 / 2 : ℝ) ^ (m - K₀) - 1) / (1 / 2 - 1)) = (1 / 2 : ℝ) ^ K₀ * (1 - (1 / 2 : ℝ) ^ (m - K₀)) by rw [pow_succ]; ring]
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K₀ by positivity, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - K₀) by positivity]
      have hK0_inv : (1 / 2 : ℝ) ^ K₀ ≤ 1 / (m : ℝ) := by
        have h9 := (hM0 m m m hmM (by omega) (by omega) le_rfl).2.2.2.2.2.2.2.2
        rwa [_root_.zpow_neg, _root_.zpow_natCast, ← _root_.one_div, ← _root_.one_div_pow] at h9
      calc _ ≤ ∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K := Finset.sum_le_sum (fun K _ =>
              (mul_le_mul_of_nonneg_left (by
                calc _ ≤ (1 / (2 : ℝ) ^ (m - K)) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg (m - K), (1 : ℝ) :=
                      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (hf1 m F₁.1).2)) (by positivity)
                  _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]) (by positivity)).trans_eq (mul_one _))
        _ ≤ (1 / 2 : ℝ) ^ K₀ := hgeom
        _ ≤ 1 / (m : ℝ) := hK0_inv
    have h0term : 1 / (2 : ℝ) ^ m ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le)
    have : (2 * C_sl + 4 + (M₀ : ℝ)) / (m : ℝ) = 2 * C_sl / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) + 2 / (m : ℝ) + (M₀ : ℝ) / (m : ℝ) := by ring
    linarith [show (0 : ℝ) ≤ (M₀ : ℝ) / (m : ℝ) by positivity, show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity]

/-- **Theorem (Bounded-ANF Sarnak Disjointness)**: `O_h(2^D / n)` uniformly over ALL `n ≥ 1`, `D ≥ 1`. -/
theorem thm_sarnak_bounded_anf_disjointness (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n D : ℕ, 1 ≤ n → 1 ≤ D →
      fibreMaxPhaseL1 h n D ≤ C * (2 : ℝ) ^ D / (n : ℝ) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := unified_regime_L1_bound_extra hL h
  obtain ⟨M₀, hUnif⟩ := degreeLT_avg_of_slice_unif hL
  set M_H := 4 * shiftMaxDeg h + 20 * L + 20
  set C_sl : ℝ := C₀ + (M_H : ℝ)
  have hCsl_pos : 0 < C_sl := by positivity
  have hEven : ∀ D m : ℕ, 1 ≤ D → 1 ≤ m →
      (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, evenMaxPhaseFibre h m D F₁.1 ≤
        (2 * C_sl + 4 + (M₀ : ℝ)) * (2 : ℝ) ^ D / (m : ℝ) := fun D m hD hm1 => by
    have hslice : ∀ m' K : ℕ, 1 ≤ K → 20 * L * K ≤ m' →
        (1 / (2 : ℝ) ^ (m' - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m' - K), evenMaxPhaseFibre h m' D F₁.1 ≤
          (C_sl * (2 : ℝ) ^ D) * (K : ℝ) / (m' : ℝ) := fun m' K hK1 hKm => by
      by_cases hm_small : m' < M_H
      · have h1 : (1 / (2 : ℝ) ^ (m' - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m' - K), evenMaxPhaseFibre h m' D F₁.1 ≤ 1 := by
          calc _ ≤ (1 / (2 : ℝ) ^ (m' - K)) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg (m' - K), (1 : ℝ) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (evenMaxPhaseFibre_bounds h m' D F₁.1).2)) (by positivity)
            _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
        refine h1.trans ?_; rw [le_div_iff₀ (by exact_mod_cast (by nlinarith : 0 < m') : (0 : ℝ) < (m' : ℝ)), one_mul]
        have hm_le : (m' : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast le_of_lt hm_small
        have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have h2D1 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
        dsimp only [C_sl]; nlinarith [mul_le_mul h2D1 hK1R (by norm_num) (by positivity)]
      · push Not at hm_small
        have h20K : 20 * K ≤ m' := by nlinarith
        have hb := hC₀ D m' (m' - K) (m' - (2 * K - 1)) K hD hK1 hKm (by omega) (by omega) (by omega) (by omega)
          (fun F₁ => evenMaxPhaseFibre h m' D F₁.1) (fun F₁ => evenMaxPhaseFibre_bounds h m' D F₁.1)
          (fun F₁ j₀ S => evenMaxPhaseFibre_le_splitVdCRhsD hinj hK1 (by dsimp only [M_H] at hm_small; omega)
            (by dsimp only [M_H] at hm_small; omega) S)
        refine hb.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
        rw [show C_sl * (2 : ℝ) ^ D * (K : ℝ) = C_sl * (K : ℝ) * (2 : ℝ) ^ D by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_sl]; linarith) (Nat.cast_nonneg _)) (by positivity)
    have hE := hUnif (fun m' F₁ => evenMaxPhaseFibre h m' D F₁) (C_sl * (2 : ℝ) ^ D) (by positivity)
      (fun m' F₁ => evenMaxPhaseFibre_bounds h m' D F₁) hslice m hm1
    have h2D1 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
    refine hE.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    nlinarith [show (0 : ℝ) ≤ 4 + (M₀ : ℝ) by positivity]
  have hOdd : ∀ D m : ℕ, 1 ≤ D → 1 ≤ m →
      (1 / (2 : ℝ) ^ m) * ∑ F₁ : Char2Chowla.Part16.MonicDeg m, oddMaxPhaseFibre h m D F₁.1 ≤
        C_sl * (2 : ℝ) ^ D / (m : ℝ) := fun D m hD hm1 => by
    by_cases hm_small : m < M_H
    · have htriv : (1 / (2 : ℝ) ^ m) * ∑ F₁ : Char2Chowla.Part16.MonicDeg m, oddMaxPhaseFibre h m D F₁.1 ≤ 1 := by
        calc _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg m, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (oddMaxPhaseFibre_bounds h m D F₁.1).2)) (by positivity)
          _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
      refine htriv.trans ?_; rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), one_mul]
      have hm_le : (m : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast le_of_lt hm_small
      have h2D1 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      dsimp only [C_sl]; nlinarith
    · push Not at hm_small
      have hb := hC₀ D m m (m + 1) 1 hD le_rfl (by dsimp only [M_H] at hm_small; omega)
        (by omega) le_rfl le_rfl (by omega)
        (fun F₁ => oddMaxPhaseFibre h m D F₁.1) (fun F₁ => oddMaxPhaseFibre_bounds h m D F₁.1)
        (fun F₁ j₀ S => oddMaxPhaseFibre_le_splitVdCRhsD hinj (by dsimp only [M_H] at hm_small; omega) S)
      simp only [Nat.cast_one, mul_one] at hb
      exact hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_sl]; linarith) (by positivity)) (Nat.cast_nonneg _))
  set Ce : ℝ := 2 * C_sl + 4 + (M₀ : ℝ)
  refine ⟨3 * Ce + 2, by positivity, fun n D hn1 hD1 => ?_⟩
  unfold fibreMaxPhaseL1
  have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hm1 : 1 ≤ n / 2 := by obtain ⟨k, hk⟩ := hev; omega
    have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
    refine (hEven D (n / 2) hD1 hm1).trans ?_
    rw [div_le_div_iff₀ hhalf_pos (by positivity)]
    have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by obtain ⟨k, hk⟩ := hev; exact_mod_cast (by omega : n ≤ 3 * (n / 2))
    nlinarith [show (0 : ℝ) < Ce * (2 : ℝ) ^ D by positivity]
  · rw [ite_eq_right hev]
    by_cases hn1' : n = 1
    · subst hn1'
      have htriv : (1 / (2 : ℝ) ^ 0) * ∑ F₁ : Char2Chowla.Part16.MonicDeg 0, oddMaxPhaseFibre h 0 D F₁.1 ≤ 1 := by
        calc _ ≤ (1 / (2 : ℝ) ^ 0) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg 0, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (oddMaxPhaseFibre_bounds h 0 D F₁.1).2)) (by positivity)
          _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
      refine htriv.trans ?_; simp
      have h2D1 : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num)
      nlinarith [show (0 : ℝ) < Ce by positivity]
    · have hm1 : 1 ≤ n / 2 := by omega
      have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
      refine (hOdd D (n / 2) hD1 hm1).trans ?_
      rw [div_le_div_iff₀ hhalf_pos (by positivity)]
      have h3 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
      have hC_le : C_sl ≤ Ce := by dsimp only [Ce]; linarith [show (0 : ℝ) ≤ C_sl + 4 + (M₀ : ℝ) by positivity]
      nlinarith [mul_le_mul_of_nonneg_right hC_le h2D_pos.le, show (0 : ℝ) < Ce * (2 : ℝ) ^ D by positivity]

/-- Supremum of `|𝔼_{F ∈ MonicDeg n} (-1)^{ℓ(P(F))} ∏ μ(F + h_i)|` over all polynomial phases `deg P ≤ d`. -/
noncomputable def polyPhaseL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n d : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (P : Polynomial ((ZMod 2)[X])) (ℓ : (ZMod 2)[X] →+ ZMod 2),
    P.natDegree ≤ d ∧
    r = |(1 / (2 : ℝ) ^ n) * ∑ F : Char2Chowla.Part16.MonicDeg n,
      Part25b2.boolPhase (fun G => ℓ (P.eval G)) F.1 *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)|}

/-- Sharp binary-weight bound `2 ^ (binWeight k) ≤ k + 1` for every `k : ℕ`. -/
theorem two_pow_binWeight_le_succ (k : ℕ) : 2 ^ binWeight k ≤ k + 1 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [binWeight_zero]
    | succ m =>
      rcases Nat.even_or_odd (m + 1) with ⟨q, hq⟩ | ⟨q, hq⟩
      · have h2q : m + 1 = 2 * q := by omega
        rw [h2q, binWeight_two_mul]
        have := ih q (by omega); omega
      · have h2q1 : m + 1 = 2 * q + 1 := by omega
        rw [h2q1, binWeight_two_mul_add_one, pow_succ]
        have := ih q (by omega); omega

private theorem anf_finset_sum {V ι : Type*} [AddCommGroup V] (D : ℕ)
    (s : Finset ι) (fs : ι → V → ZMod 2) (hfs : ∀ i ∈ s, ANFDegreeLe D (fs i)) :
    ANFDegreeLe D (fun x => ∑ i ∈ s, fs i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using anf_mono (Nat.zero_le D) (anf_const (V := V) 0)
  | insert a t ha ih =>
    have hrew : (fun x => ∑ i ∈ insert a t, fs i x) = (fun x => fs a x + ∑ i ∈ t, fs i x) :=
      funext (fun x => Finset.sum_insert ha)
    rw [hrew]
    exact anf_add (hfs a (Finset.mem_insert_self a t)) (ih (fun i hi => hfs i (Finset.mem_insert_of_mem hi)))

/-- **Corollary**: Additive polynomial-phase Sarnak disjointness `O_h((d + 1) / n)` uniformly in `n ≥ 1` and `d`. -/
theorem cor_additive_poly_phase_sarnak (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) (d : ℕ) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → polyPhaseL1 h n d ≤ C * ((d + 1 : ℝ) / (n : ℝ)) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := thm_sarnak_bounded_anf_disjointness L hL h hinj
  refine ⟨2 * C₀, by positivity, fun n hn1 => ?_⟩
  set D_max := max 1 ((Finset.range (d + 1)).sup binWeight)
  have hD_ge1 : 1 ≤ D_max := le_max_left _ _
  have h2D_le : (2 : ℝ) ^ D_max ≤ 2 * ((d : ℝ) + 1) := by
    by_cases h1 : (Finset.range (d + 1)).sup binWeight ≤ 1
    · have hD1 : D_max = 1 := by dsimp only [D_max]; omega
      rw [hD1, pow_one]; linarith [Nat.cast_nonneg (α := ℝ) d]
    · push Not at h1
      have hD_eq : D_max = (Finset.range (d + 1)).sup binWeight := by dsimp only [D_max]; omega
      have hne : (Finset.range (d + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩
      obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup (Finset.range (d + 1)) hne binWeight
      have hpow : 2 ^ D_max ≤ d + 1 := by
        rw [hD_eq, hjeq]; exact (two_pow_binWeight_le_succ j).trans (by have := Finset.mem_range.mp hj; omega)
      have hpowR : (2 : ℝ) ^ D_max ≤ (d : ℝ) + 1 := by exact_mod_cast hpow
      linarith [Nat.cast_nonneg (α := ℝ) d]
  unfold polyPhaseL1
  have hneS : {r : ℝ | ∃ (P : Polynomial ((ZMod 2)[X])) (ℓ : (ZMod 2)[X] →+ ZMod 2), P.natDegree ≤ d ∧
      r = |(1 / (2 : ℝ) ^ n) * ∑ F : Char2Chowla.Part16.MonicDeg n, Part25b2.boolPhase (fun G => ℓ (P.eval G)) F.1 *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)|}.Nonempty :=
    ⟨_, ⟨0, 0, by simp, rfl⟩⟩
  refine csSup_le hneS ?_
  rintro r ⟨P, ℓ, hPdeg, rfl⟩
  have hΦ : ANFDegreeLe D_max (fun G => ℓ (P.eval G)) := by
    have heval : (fun G : (ZMod 2)[X] => ℓ (P.eval G)) =
        fun G => ∑ j ∈ Finset.range (d + 1), (ℓ.comp (AddMonoidHom.mulLeft (P.coeff j))) (G ^ j) := by
      funext G
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hPdeg), map_sum]
      exact Finset.sum_congr rfl (fun j _ => rfl)
    rw [heval]
    refine anf_finset_sum D_max (Finset.range (d + 1)) _ (fun j hj => ?_)
    have hle : binWeight j ≤ D_max := le_trans (Finset.le_sup (f := binWeight) hj) (le_max_right 1 _)
    exact anf_mono hle (polyMonomial_anfDegree_le_popcount j _)
  calc |(1 / (2 : ℝ) ^ n) * ∑ F : Char2Chowla.Part16.MonicDeg n, Part25b2.boolPhase (fun G => ℓ (P.eval G)) F.1 *
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)|
      ≤ fibreMaxPhaseL1 h n D_max := abs_twistedAvg_le_fibreMaxPhaseL1 h n D_max _ hΦ
    _ ≤ C₀ * (2 : ℝ) ^ D_max / (n : ℝ) := hC₀ n D_max hn1 hD_ge1
    _ ≤ C₀ * (2 * ((d : ℝ) + 1)) / (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2D_le hC₀pos.le) (Nat.cast_nonneg _)
    _ = 2 * C₀ * (((d : ℝ) + 1) / (n : ℝ)) := by ring

end Char2Chowla.Part25b3
