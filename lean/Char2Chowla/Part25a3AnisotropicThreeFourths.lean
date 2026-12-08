/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25a1AffineFibreSlicing
import Char2Chowla.Part25a2IsotropicShortInterval

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25a3: Anisotropic Short-Interval Breakthrough (`θ_aniso = 3/4 + ε`)

Formalizes Crown Jewel A3 over `(ZMod 2)[X]`:
1. `Regime4SplitData` & `sameComponent_eps_tuned_4b`: `ε`-tuned Regime 4b dichotomy producing
   either a divisor `Q* ∣ Qlarge` with `(mBox + 1)/2 ≤ deg Q* ≤ (1 - ε) * mBox` or two distinct
   irreducible factors `P₁, P₂ ∣ M₁` each of degree `> (1/2 - ε) * mBox`.
2. `thm_anisotropic_short_interval_chowla`: unconditional anisotropic short-interval Chowla
   for `H0 = m + 1` and any `H1 ≥ (1/2 + δ) * m` (`0 < δ < 1/2`), achieving full exponent-`1`
   `O_{h, δ}(1 / (2 * m + 1))` cancellation (`θ_aniso = 3/4 + δ/2` in total degree `2m + 1`).

Every declaration is `≤ 135` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25a3

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25a1
open Char2Chowla.Part25a2A
open Char2Chowla.Part25a2
open scoped Classical

/-! ## §1. `ε`-Tuned Same-Component Regime 4b Dichotomy -/

/-- Prime-factor data for a Regime 4 component `M₁` with all prime degrees `< (mBox + 1) / 2`. -/
structure Regime4SplitData (mBox : ℕ) where
  M1 : (ZMod 2)[X]
  S1 : Finset (ZMod 2)[X]
  Qlarge : (ZMod 2)[X]
  hM1_ne : M1 ≠ 0
  hS1_prime : ∀ P ∈ S1, Prime P
  hS1_dvd_M1 : ∀ P ∈ S1, P ∣ M1
  hQ_eq : Qlarge = ∏ P ∈ S1, P
  hS1_sum : (mBox + 1) / 2 ≤ ∑ P ∈ S1, P.natDegree
  hS1_lt : ∀ P ∈ S1, P.natDegree < (mBox + 1) / 2

private theorem subset_in_window_strict {S : Finset (ZMod 2)[X]} {lo hi M : ℕ}
    (hlo : 1 ≤ lo) (hsmall : ∀ P ∈ S, P.natDegree ≤ M)
    (hLU : lo - 1 + M ≤ hi) (hsum : lo ≤ ∑ P ∈ S, P.natDegree) :
    ∃ T ⊆ S, lo ≤ (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ hi := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty] at hsum; omega
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at hsum
    by_cases hS : lo ≤ ∑ P ∈ S, P.natDegree
    · obtain ⟨T, hTS, hTL, hTU⟩ := ih (fun P hP => hsmall P (Finset.mem_insert_of_mem hP)) hS
      exact ⟨T, hTS.trans (Finset.subset_insert a S), hTL, hTU⟩
    · refine ⟨insert a S, Subset.rfl, by rw [Finset.sum_insert ha]; exact hsum, ?_⟩
      rw [Finset.sum_insert ha]; have haM := hsmall a (Finset.mem_insert_self a S); omega

/-- **Same-component `ε`-tuned Regime 4b decomposition**: for `0 < ε < 1/6` and `12 ≤ mBox`,
either `data.Qlarge` has a monic divisor `Q*` in `[(mBox + 1)/2, (1 - ε) * mBox]`,
or `data.M1` is divisible by two distinct irreducibles `P₁, P₂` each of degree `> (1/2 - ε) * mBox`. -/
theorem sameComponent_eps_tuned_4b {mBox : ℕ} {ε : ℝ} (hε : 0 < ε ∧ ε < 1 / 6)
    (hm : 12 ≤ mBox) (data : Regime4SplitData mBox) :
    (∃ Qstar : (ZMod 2)[X], Qstar ∣ data.Qlarge ∧ (mBox + 1) / 2 ≤ Qstar.natDegree ∧
      (Qstar.natDegree : ℝ) ≤ (1 - ε) * (mBox : ℝ)) ∨
    (∃ P1 P2 : (ZMod 2)[X], Irreducible P1 ∧ Irreducible P2 ∧ P1 ≠ P2 ∧ P1 * P2 ∣ data.M1 ∧
      ((1 / 2 - ε) * (mBox : ℝ) < (P1.natDegree : ℝ)) ∧ ((1 / 2 - ε) * (mBox : ℝ) < (P2.natDegree : ℝ))) := by
  set pmin : ℕ := Nat.floor ((1 / 2 - ε) * (mBox : ℝ))
  have hhalf_nn : 0 ≤ (1 / 2 - ε) * (mBox : ℝ) := by nlinarith
  have hpmin_le : (pmin : ℝ) ≤ (1 / 2 - ε) * (mBox : ℝ) := Nat.floor_le hhalf_nn
  have hpmin_gt : (1 / 2 - ε) * (mBox : ℝ) < (pmin : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo_pos : 1 ≤ (mBox + 1) / 2 := by omega
  by_cases h4a : (data.S1.filter (fun P => pmin < P.natDegree)).card ≤ 1
  · left
    have hex_T : ∃ T ⊆ data.S1, (mBox + 1) / 2 ≤ (∑ P ∈ T, P.natDegree) ∧
        (∑ P ∈ T, P.natDegree) ≤ (mBox + 1) / 2 - 1 + pmin := by
      by_cases hex : ∃ P₀ ∈ data.S1, pmin < P₀.natDegree
      · obtain ⟨P₀, hP₀S, hP₀gt⟩ := hex
        have hP₀lt := data.hS1_lt P₀ hP₀S
        have herase_small : ∀ P ∈ data.S1.erase P₀, P.natDegree ≤ pmin := by
          intro P hP; by_contra hgt; push Not at hgt
          have hPne := (Finset.mem_erase.mp hP).1; have hPS := (Finset.mem_erase.mp hP).2
          have hsub : {P, P₀} ⊆ data.S1.filter (fun Q => pmin < Q.natDegree) := by
            intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
            · exact Finset.mem_filter.mpr ⟨hPS, hgt⟩
            · rw [Finset.mem_singleton.mp hQ']; exact Finset.mem_filter.mpr ⟨hP₀S, hP₀gt⟩
          have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hPne] at h2; omega
        have hsum_er : (mBox + 1) / 2 - P₀.natDegree ≤ ∑ P ∈ data.S1.erase P₀, P.natDegree := by
          have := Finset.add_sum_erase data.S1 Polynomial.natDegree hP₀S
          have := data.hS1_sum; omega
        obtain ⟨T', hT'S, hT'L, hT'U⟩ := subset_in_window_strict (by omega) herase_small
          (hi := (mBox + 1) / 2 - 1 + pmin - P₀.natDegree) (by omega) hsum_er
        have hP₀not : P₀ ∉ T' := fun hm' => (Finset.mem_erase.mp (hT'S hm')).1 rfl
        refine ⟨insert P₀ T', Finset.insert_subset hP₀S (hT'S.trans (Finset.erase_subset _ _)), ?_, ?_⟩
        · rw [Finset.sum_insert hP₀not]; omega
        · rw [Finset.sum_insert hP₀not]; omega
      · push Not at hex
        exact subset_in_window_strict hlo_pos hex le_rfl data.hS1_sum
    obtain ⟨T, hTS, hTge, hTle⟩ := hex_T
    refine ⟨∏ P ∈ T, P, ?_, ?_, ?_⟩
    · rw [data.hQ_eq]; exact Finset.prod_dvd_prod_of_subset T data.S1 _ hTS
    · rw [Polynomial.natDegree_prod_of_monic T _ (fun P hP =>
        Char2Chowla.Part17a.monic_of_ne_zero (data.hS1_prime P (hTS hP)).ne_zero)]
      exact hTge
    · rw [Polynomial.natDegree_prod_of_monic T _ (fun P hP =>
        Char2Chowla.Part17a.monic_of_ne_zero (data.hS1_prime P (hTS hP)).ne_zero)]
      have h1 : ((∑ P ∈ T, P.natDegree : ℕ) : ℝ) ≤ (((mBox + 1) / 2 - 1 : ℕ) : ℝ) + (pmin : ℝ) := by
        exact_mod_cast hTle
      have h2 : (((mBox + 1) / 2 - 1 : ℕ) : ℝ) ≤ (mBox : ℝ) / 2 := by
        have : 2 * ((mBox + 1) / 2 - 1) ≤ mBox := by omega
        have : (2 : ℝ) * (((mBox + 1) / 2 - 1 : ℕ) : ℝ) ≤ (mBox : ℝ) := by exact_mod_cast this
        linarith
      linarith
  · push Not at h4a
    right
    obtain ⟨P₁, hP₁, P₂, hP₂, hne⟩ := Finset.one_lt_card.mp h4a
    have h1m := Finset.mem_filter.mp hP₁; have h2m := Finset.mem_filter.mp hP₂
    have hP1pr := data.hS1_prime P₁ h1m.1; have hP2pr := data.hS1_prime P₂ h2m.1
    have hcop : IsCoprime P₁ P₂ := hP1pr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (Char2Chowla.Part17a.prime_dvd_prime_eq hP1pr hP2pr hd))
    have hmul : P₁ * P₂ ∣ data.M1 := hcop.mul_dvd (data.hS1_dvd_M1 P₁ h1m.1) (data.hS1_dvd_M1 P₂ h2m.1)
    have h1gt : (1 / 2 - ε) * (mBox : ℝ) < (P₁.natDegree : ℝ) :=
      lt_of_lt_of_le hpmin_gt (by exact_mod_cast (by omega : pmin + 1 ≤ P₁.natDegree))
    have h2gt : (1 / 2 - ε) * (mBox : ℝ) < (P₂.natDegree : ℝ) :=
      lt_of_lt_of_le hpmin_gt (by exact_mod_cast (by omega : pmin + 1 ≤ P₂.natDegree))
    exact ⟨P₁, P₂, hP1pr.irreducible, hP2pr.irreducible, hne, hmul, h1gt, h2gt⟩

/-! ## §2. Anisotropic Short-Interval Breakthrough (`θ_aniso = 3/4 + ε`) -/

private theorem aniso_large_m_combine {L m H1 j₀ pmin c k_δ : ℕ}
    {Csqf Creg2 Ctail C3fac C4bfac Ggeom M_cut lhs t0 t1 t2 : ℝ}
    (hm400 : 400 ≤ m) (hH1 : H1 ≤ m) (hj0_le : 3 * j₀ ≤ (m + 1) / 4) (hH1_ge : m / 2 + 4 * (m / k_δ) ≤ H1)
    (hmk_ge : 40 ≤ m / k_δ) (hmk_le : m / k_δ ≤ m / 12) (hpmin_eq : pmin = (m + 1) / 2 - m / k_δ)
    (hkδ_pos : (0 : ℝ) < (k_δ : ℝ)) (hc_ge : (m : ℝ) / (5 * (k_δ : ℝ)) ≤ (c : ℝ))
    (hR2nn : 0 ≤ Creg2) (hGnn : 0 ≤ Ggeom) (hCt_nn : 0 ≤ Ctail) (hC3_nn : 0 ≤ C3fac) (hC4_nn : 0 ≤ C4bfac) (hM_nn : 0 ≤ M_cut)
    (ht0 : t0 ≤ 1 / (m : ℝ)) (ht1 : t1 ≤ 1 / (m : ℝ)) (ht2 : t2 ≤ 1 / (m : ℝ))
    (hj0_sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ))
    (hassem : lhs ≤
      (L : ℝ) * (Csqf ^ 2 * t0 + Csqf ^ 2 * t1 + t2) +
      Creg2 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * j₀) / 4 - 1 : ℕ) : ℝ) ^ 2 +
      (2 * Ctail + 4) / (m : ℝ) + (L : ℝ) * C3fac * Ggeom / (c : ℝ) +
      ((m + 1 : ℕ) : ℝ) * C4bfac * Ggeom / ((pmin : ℝ) * (c : ℝ))) :
    lhs ≤ (4 * (M_cut + (L : ℝ) * (2 * Csqf ^ 2 + 1) + 256 * Creg2 +
      2 * Ctail + 4 + 5 * (k_δ : ℝ) * (L : ℝ) * C3fac * Ggeom + 25 * (k_δ : ℝ) * C4bfac * Ggeom)) /
      (2 * m + 1 : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hc_pos : (0 : ℝ) < (c : ℝ) := by linarith [div_pos hm_pos (by positivity : (0 : ℝ) < 5 * (k_δ : ℝ))]
  have h0_le : (L : ℝ) * (Csqf ^ 2 * t0 + Csqf ^ 2 * t1 + t2) ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) / (m : ℝ) := by
    have h1' : Csqf ^ 2 * t0 + Csqf ^ 2 * t1 + t2 ≤ (2 * Csqf ^ 2 + 1) * (1 / (m : ℝ)) := by nlinarith [sq_nonneg Csqf]
    exact (mul_le_mul_of_nonneg_left h1' (by positivity)).trans_eq (by ring)
  have hr2_le : Creg2 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * j₀) / 4 - 1 : ℕ) : ℝ) ^ 2 ≤ 256 * Creg2 / (m : ℝ) := by
    have hden_ge : (m : ℝ) / 16 ≤ (((H1 - 2 * j₀) / 4 - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]; exact_mod_cast (by omega : m ≤ ((H1 - 2 * j₀) / 4 - 1) * 16)
    have hden2 : (m : ℝ) ^ 2 / 256 ≤ (((H1 - 2 * j₀) / 4 - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hden_pos : (0 : ℝ) < (((H1 - 2 * j₀) / 4 - 1 : ℕ) : ℝ) ^ 2 := by nlinarith [pow_pos hm_pos 2]
    rw [div_le_iff₀ hden_pos]
    calc Creg2 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ Creg2 * (m : ℝ) := by push_cast; exact mul_le_mul_of_nonneg_left hj0_sq hR2nn
      _ = (256 * Creg2 / (m : ℝ)) * ((m : ℝ) ^ 2 / 256) := by field_simp
      _ ≤ (256 * Creg2 / (m : ℝ)) * (((H1 - 2 * j₀) / 4 - 1 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hden2 (by positivity)
  have h3_le : (L : ℝ) * C3fac * Ggeom / (c : ℝ) ≤ 5 * (k_δ : ℝ) * (L : ℝ) * C3fac * Ggeom / (m : ℝ) := by
    rw [div_le_div_iff₀ hc_pos hm_pos]
    have hnn : 0 ≤ (L : ℝ) * C3fac * Ggeom := by positivity
    have hmul : (m : ℝ) ≤ 5 * (k_δ : ℝ) * (c : ℝ) := by rwa [div_le_iff₀ (by positivity), mul_comm] at hc_ge
    nlinarith
  have h4_le : ((m + 1 : ℕ) : ℝ) * C4bfac * Ggeom / ((pmin : ℝ) * (c : ℝ)) ≤ 25 * (k_δ : ℝ) * C4bfac * Ggeom / (m : ℝ) := by
    have hpmin_ge : (m : ℝ) / 3 ≤ (pmin : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]; exact_mod_cast (by omega : m ≤ pmin * 3)
    have hpmin_pos : (0 : ℝ) < (pmin : ℝ) := by linarith [div_pos hm_pos (by norm_num : (0 : ℝ) < 3)]
    have hden : (m : ℝ) ^ 2 / (15 * (k_δ : ℝ)) ≤ (pmin : ℝ) * (c : ℝ) :=
      (le_of_eq (by ring)).trans (mul_le_mul hpmin_ge hc_ge (by positivity) (by positivity))
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 5 * (m : ℝ) / 3 := by
      have : (3 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast (by omega : 3 * (m + 1) ≤ 5 * m)
      linarith
    rw [div_le_div_iff₀ (mul_pos hpmin_pos hc_pos) hm_pos]
    have hCG : 0 ≤ C4bfac * Ggeom := mul_nonneg hC4_nn hGnn
    have hmul : (m : ℝ) ^ 2 ≤ 15 * (k_δ : ℝ) * ((pmin : ℝ) * (c : ℝ)) := by rwa [div_le_iff₀ (by positivity), mul_comm] at hden
    have hprod : ((m + 1 : ℕ) : ℝ) * (m : ℝ) ≤ 25 * (k_δ : ℝ) * ((pmin : ℝ) * (c : ℝ)) := by nlinarith only [hm1_le, hmul, hm_pos]
    calc ((m + 1 : ℕ) : ℝ) * C4bfac * Ggeom * (m : ℝ) = (C4bfac * Ggeom) * (((m + 1 : ℕ) : ℝ) * (m : ℝ)) := by ring
      _ ≤ (C4bfac * Ggeom) * (25 * (k_δ : ℝ) * ((pmin : ℝ) * (c : ℝ))) := mul_le_mul_of_nonneg_left hprod hCG
      _ = 25 * (k_δ : ℝ) * C4bfac * Ggeom * ((pmin : ℝ) * (c : ℝ)) := by ring
  set Nsum : ℝ := (L : ℝ) * (2 * Csqf ^ 2 + 1) + 256 * Creg2 + 2 * Ctail + 4 +
    5 * (k_δ : ℝ) * (L : ℝ) * C3fac * Ggeom + 25 * (k_δ : ℝ) * C4bfac * Ggeom
  have hsum_m : lhs ≤ Nsum / (m : ℝ) := by
    have hcomb : (L : ℝ) * (2 * Csqf ^ 2 + 1) / (m : ℝ) + 256 * Creg2 / (m : ℝ) +
        (2 * Ctail + 4) / (m : ℝ) + 5 * (k_δ : ℝ) * (L : ℝ) * C3fac * Ggeom / (m : ℝ) +
        25 * (k_δ : ℝ) * C4bfac * Ggeom / (m : ℝ) = Nsum / (m : ℝ) := by dsimp only [Nsum]; ring
    linarith
  refine hsum_m.trans ?_
  rw [div_le_div_iff₀ hm_pos (by positivity : (0 : ℝ) < (2 * m + 1 : ℝ))]
  have h2m1 : (2 * m + 1 : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ 3 * m)
  have hNnn : 0 ≤ Nsum := by dsimp only [Nsum]; positivity
  nlinarith only [h2m1, hNnn, hM_nn, hm_pos]

/-- **Theorem (Anisotropic Short-Interval Breakthrough, `θ_aniso = 3/4 + ε`)**:
for every `L ≥ 1`, injective `h : Fin L → (ZMod 2)[X]`, and `0 < δ < 1/2`, on any anisotropic
short interval `(A* + V_{m+1}) × (B* + V_{H1})` with `H1 ≥ (1/2 + δ) * m`, the fibrewise `L¹`
Chowla average satisfies `anisoFibreL1 ≤ C / (2 * m + 1)`. -/
theorem thm_anisotropic_short_interval_chowla (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) {δ : ℝ} (hδ : 0 < δ ∧ δ < 1 / 2) :
    ∃ C > 0, ∀ m H1 : ℕ, ((1 / 2 + δ) * (m : ℝ) ≤ (H1 : ℝ)) → H1 ≤ m →
      ∀ Astar Bstar : (ZMod 2)[X], Astar.natDegree ≤ m → Bstar.Monic → Bstar.natDegree = m →
        anisoFibreL1 h Astar Bstar (m + 1) H1 ≤ C / (2 * m + 1 : ℝ) := by
  set V := fibreShifts h; set H_max := shiftMaxDeg h; set D_bad := (badShiftPoly h).natDegree
  set k_δ : ℕ := max (Nat.ceil (4 / δ)) 12
  have hkδ_ge : 12 ≤ k_δ := le_max_right _ _
  have hkδ_pos : (0 : ℝ) < (k_δ : ℝ) := by exact_mod_cast (by omega : 0 < k_δ)
  have hinv_kδ : (1 : ℝ) / (k_δ : ℝ) ≤ δ / 4 := by
    rw [div_le_div_iff₀ hkδ_pos (by norm_num : (0 : ℝ) < 4), one_mul]
    have h4 : 4 / δ ≤ (k_δ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left (Nat.ceil (4 / δ)) 12)
    rwa [div_le_iff₀ hδ.1, mul_comm] at h4
  set c_gap : ℕ := 2 * k_δ
  obtain ⟨M₀, hM0_ge, hM0_spec⟩ := exists_short_interval_params L D_bad H_max c_gap hL (by dsimp only [c_gap]; omega)
  set Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  set Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
    64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
      (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
  set Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
  set Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)))⁻¹
  set C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 2) * (L : ℝ)
  set C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 2
  set M_cut : ℕ := max M₀ (max (200 * L + H_max + D_bad + 400 * k_δ) 400)
  set C : ℝ := 4 * ((M_cut : ℝ) + (L : ℝ) * (2 * Csqf ^ 2 + 1) + 256 * Creg2 +
    2 * Ctail + 4 + 5 * (k_δ : ℝ) * (L : ℝ) * C3fac * Ggeom + 25 * (k_δ : ℝ) * C4bfac * Ggeom)
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 2) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
    linarith)
  have hR2nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have _ := eulerFacSq_nonneg (p.1 + p.2); positivity)
  have hCt_nn : 0 ≤ Ctail := by dsimp only [Ctail]; positivity
  have hC3_nn : 0 ≤ C3fac := by dsimp only [C3fac]; positivity
  have hC4_nn : 0 ≤ C4bfac := by dsimp only [C4bfac]; positivity
  have h1c : 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith [sq_nonneg Csqf])
  have h2c : 0 ≤ 5 * (k_δ : ℝ) * (L : ℝ) * C3fac * Ggeom :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkδ_pos.le) (Nat.cast_nonneg _)) hC3_nn) hGnn
  have h3c : 0 ≤ 25 * (k_δ : ℝ) * C4bfac * Ggeom :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hkδ_pos.le) hC4_nn) hGnn
  have hCpos : 0 < C := by dsimp only [C]; linarith only [(Nat.cast_nonneg M_cut : (0 : ℝ) ≤ (M_cut : ℝ)), h1c, hR2nn, hCt_nn, h2c, h3c]
  refine ⟨C, hCpos, fun m H1 hH1_lo hH1_hi Astar Bstar hAdeg hBm hBd => ?_⟩
  by_cases hm_small : m < M_cut
  · refine (anisoFibreL1_le_one h Astar Bstar (m + 1) H1).trans ?_
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 * m + 1 : ℝ)), one_mul]
    have hm_le : (2 * m + 1 : ℝ) ≤ 4 * (M_cut : ℝ) := by exact_mod_cast (by omega : 2 * m + 1 ≤ 4 * M_cut)
    have h4C : 4 * (M_cut : ℝ) ≤ C := by dsimp only [C]; linarith only [h1c, hR2nn, hCt_nn, h2c, h3c]
    linarith only [hm_le, h4C]
  · push Not at hm_small
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    obtain ⟨hj0_12, hj0_gap, hj0_D0, hR_sum, hj0_cap, h2j0, h2hst, h_rk, h2mb14, h2gap, hj0_sq⟩ :=
      hM0_spec m (m + 1) (by omega) (by omega) le_rfl
    set j₀ := Nat.ceil (((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ) * Real.log (m : ℝ) / Real.log 2)
    set hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1)
    set D₀ := (m + 1) / (12 * L)
    set pmin := (m + 1) / 2 - m / k_δ
    set c := m / (4 * k_δ)
    have h400k : 400 * k_δ ≤ m := by dsimp only [M_cut] at hm_small; omega
    have hH1_nat : m / 2 + 4 * (m / k_δ) ≤ H1 := by
      have h1' : (m : ℝ) / (k_δ : ℝ) ≤ δ * (m : ℝ) / 4 := by rw [div_eq_mul_one_div]; nlinarith [hinv_kδ]
      have h2' : ((m / k_δ : ℕ) : ℝ) ≤ (m : ℝ) / (k_δ : ℝ) := by
        rw [le_div_iff₀ hkδ_pos]; exact_mod_cast Nat.div_mul_le_self m k_δ
      have h3' : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]; exact_mod_cast Nat.div_mul_le_self m 2
      have hR : ((m / 2 + 4 * (m / k_δ) : ℕ) : ℝ) ≤ (H1 : ℝ) := by push_cast; linarith
      exact Nat.cast_le.mp hR
    have hmk_ge : 40 ≤ m / k_δ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hc4 : 4 ≤ c := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hc_ge : (m : ℝ) / (5 * (k_δ : ℝ)) ≤ (c : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : m ≤ c * (5 * k_δ) := by
        have hd : 4 * k_δ * c + m % (4 * k_δ) = m := Nat.div_add_mod m (4 * k_δ)
        have hmo := Nat.mod_lt m (by omega : 0 < 4 * k_δ)
        have hkc : 4 * k_δ ≤ c * k_δ := Nat.mul_le_mul_right k_δ hc4
        linarith only [hd, hmo, hkc]
      exact_mod_cast hnat
    have hc_le_mk : 4 * c ≤ m / k_δ := by
      have : 4 * k_δ * c ≤ m := Nat.mul_div_le m (4 * k_δ)
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
    have hmk_le_m12 : m / k_δ ≤ m / 12 := Nat.div_le_div_left hkδ_ge (by decide)
    have hpmin_gap : m / c_gap ≤ (m + 1) - (((m + 1) + 1) / 2 + pmin) := by
      have h2c : 2 * (m / c_gap) ≤ m / k_δ := by
        have hle : 2 * k_δ * (m / c_gap) ≤ m := by simpa only [c_gap] using Nat.mul_div_le m c_gap
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      dsimp only [pmin]; omega
    have hj0_le : 3 * j₀ ≤ (m + 1) / 4 := le_trans (Nat.mul_le_mul_right j₀ (by omega : 3 ≤ 2 * L + 1)) hj0_cap
    have hD0_H1 : D₀ ≤ H1 := by
      have : D₀ ≤ (m + 1) / 12 := Nat.div_le_div_left (by omega : 12 ≤ 12 * L) (by decide)
      omega
    have hBcap : 2 * (m - (m + 1) + j₀) + 16 ≤ H1 := by
      have h0 : m - (m + 1) = 0 := by omega
      rw [h0, zero_add]; omega
    have hassem := shortInterval_regime_assembly (H0 := m + 1) (H1 := H1) (K_eff := 1) (j₀ := j₀) (hstar := hstar)
      (D₀ := D₀) (pmin := pmin) (c_gap := c_gap) (c1 := c) (c3 := c) (c4 := c)
      hinj hL (by omega) (by omega) (by dsimp only [c_gap]; omega) hAdeg hBm hBd (by omega) le_rfl hH1_hi (by omega)
      (by omega) hD0_H1 hj0_D0 (by omega) hj0_gap hR_sum hj0_cap h2j0 h2mb14 h2gap
      (by dsimp only [pmin]; omega) hpmin_gap hBcap
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by dsimp only [pmin]; omega) (by dsimp only [pmin]; omega)
    have hassem' : anisoFibreL1 h Astar Bstar (m + 1) H1 ≤
        (L : ℝ) * (Csqf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) + Csqf ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) +
          (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) * Real.exp (2 * (1 + Real.log (j₀ : ℝ)))) +
        Creg2 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * j₀) / 4 - 1 : ℕ) : ℝ) ^ 2 +
        (2 * Ctail + 4) / (m : ℝ) + (L : ℝ) * C3fac * Ggeom / (c : ℝ) +
        ((m + 1 : ℕ) : ℝ) * C4bfac * Ggeom / ((pmin : ℝ) * (c : ℝ)) := by
      have h0sub : m + 1 - (m + 1) = 0 := Nat.sub_self _
      have hm0sub : m - (m + 1) = 0 := by omega
      have h0a : (L : ℝ) * ((m + 1 - (m + 1) : ℕ) : ℝ) / (c : ℝ) = 0 := by rw [h0sub]; simp
      have h0b : ((m + 1 - (m + 1) : ℕ) : ℝ) * (m : ℝ) / ((pmin : ℝ) * (c : ℝ)) = 0 := by rw [h0sub]; simp
      change anisoFibreL1 h Astar Bstar (m + 1) H1 ≤
        (L : ℝ) * (Csqf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) + Csqf ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) +
          (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) * Real.exp (2 * (1 + Real.log (j₀ : ℝ)))) +
        (L : ℝ) * ((m + 1 - (m + 1) : ℕ) : ℝ) / (c : ℝ) +
        Creg2 * ((m - (m + 1) + j₀ + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * (m - (m + 1) + j₀)) / 4 - 1 : ℕ) : ℝ) ^ 2 +
        ((m + 1 - (m + 1) : ℕ) : ℝ) * (m : ℝ) / ((pmin : ℝ) * (c : ℝ)) +
        (2 * Ctail + 4) / (m : ℝ) + (L : ℝ) * C3fac * Ggeom / (c : ℝ) +
        ((m + 1 : ℕ) : ℝ) * C4bfac * Ggeom / ((pmin : ℝ) * (c : ℝ)) at hassem
      rw [h0a, h0b, hm0sub, zero_add, add_zero, add_zero] at hassem
      exact hassem
    have h2H1 : (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) ≤ 1 / (m : ℝ) := by
      have h1' : (m : ℝ) / 2 - (H1 : ℝ) ≤ -((m / (2 * c_gap) : ℕ) : ℝ) := by
        have hnat : m / (2 * c_gap) ≤ m / k_δ := Nat.div_le_div_left (by dsimp only [c_gap]; omega) (by omega)
        have hR : ((m / (2 * c_gap) : ℕ) : ℝ) ≤ (m : ℝ) / (k_δ : ℝ) :=
          (by exact_mod_cast hnat : ((m / (2 * c_gap) : ℕ) : ℝ) ≤ ((m / k_δ : ℕ) : ℝ)).trans
            ((le_div_iff₀ hkδ_pos).mpr (by exact_mod_cast Nat.div_mul_le_self m k_δ))
        have h4 : (m : ℝ) / (k_δ : ℝ) ≤ δ * (m : ℝ) / 4 := by rw [div_eq_mul_one_div]; nlinarith only [hinv_kδ, hm_pos]
        linarith only [hR, h4, hH1_lo, hδ.1, hm_pos]
      calc (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ))
          ≤ (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1'
        _ = (2 : ℝ) ^ (-((m / (2 * c_gap) : ℕ) : ℤ)) := by rw [← Real.rpow_intCast, Int.cast_neg, Int.cast_natCast]
        _ ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)) := h2gap
        _ ≤ 1 / (m : ℝ) := by
            rw [_root_.zpow_neg, zpow_natCast, one_div]
            exact inv_anti₀ hm_pos (le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ m)) (by positivity))
    have h2hst1 : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) := h2hst.trans (by
      rw [one_div_le_one_div (pow_pos hm_pos 2) hm_pos]; nlinarith only [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast (by omega : 1 ≤ m)])
    exact aniso_large_m_combine (by omega) hH1_hi hj0_le hH1_nat hmk_ge hmk_le_m12 rfl hkδ_pos hc_ge
      hR2nn hGnn hCt_nn hC3_nn hC4_nn (Nat.cast_nonneg M_cut) h2hst1 h2H1 h_rk hj0_sq hassem'

end Char2Chowla.Part25a3
