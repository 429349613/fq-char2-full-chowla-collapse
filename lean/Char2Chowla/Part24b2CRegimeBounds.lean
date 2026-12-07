/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24b2CFibreFactorization

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24b2C2: Regime 0–4 Density Lemmas, Windowed Divisors & Explicit Large-`m` Thresholds

This module provides the elementary analytic-combinatorial helpers shared by both the
even-degree top-slice and odd-degree full-space branches of `Part24b2CompleteChar2Chowla`:
1. `exists_divisor_in_window`: no-sort windowed divisor extraction for Regime 4A/4B-2.
2. Exact 1-prime and 2-prime shifted density bounds on `MonicDeg d` (`card_monicDeg_exists_prime_deg_le`,
   `card_monicDeg_exists_two_primes_deg_le`, `card_monicDeg_exists_prime_in_range_le`,
   `card_monicDeg_two_primes_sum_ge_le`).
3. Elementary real inequalities (`vdc_root_le_sum`, `geom_sum_rpow_half_le`, `sum_k_two_pow_neg_le`,
   `pow_le_two_rpow_linear`, `log_le_four_rpow_quarter`, and `rankin_regime0_decay`).

Every declaration is `≤ 120` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part24b2CR

open Polynomial Finset
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open scoped Classical

/-! ## §1. No-Sort Windowed Divisor Lemma (Regime 4A / 4B-2) -/

private theorem exists_subset_in_window_of_all_small {S : Finset (ZMod 2)[X]} {L U M : ℕ}
    (hsmall : ∀ P ∈ S, P.natDegree ≤ M)
    (hLU : L + M ≤ U) (hsum : L ≤ ∑ P ∈ S, P.natDegree) :
    ∃ T ⊆ S, L ≤ (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ U := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty] at hsum
    exact ⟨∅, Subset.rfl, by simp [hsum], by simp⟩
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at hsum
    by_cases hS : L ≤ ∑ P ∈ S, P.natDegree
    · obtain ⟨T, hTS, hTL, hTU⟩ := ih (fun P hP => hsmall P (Finset.mem_insert_of_mem hP)) hS
      exact ⟨T, hTS.trans (Finset.subset_insert a S), hTL, hTU⟩
    · refine ⟨insert a S, Subset.rfl, by rw [Finset.sum_insert ha]; exact hsum, ?_⟩
      rw [Finset.sum_insert ha]
      have haM := hsmall a (Finset.mem_insert_self a S)
      omega

/-- **Windowed divisor lemma**: if `∑_{P ∈ S} deg P ≥ (m_box + 1) / 2`, every `P ∈ S` has
`deg P ≤ (m_box + 1) / 2`, and at most one `P ∈ S` has `deg P > m_box / 3` (`18 ≤ m_box`),
then there exists `T ⊆ S` with `(m_box + 1) / 2 ≤ ∑_{P ∈ T} deg P ≤ 5 * m_box / 6 + 1`. -/
theorem exists_divisor_in_window {S : Finset (ZMod 2)[X]} {m_box : ℕ} (hm : 18 ≤ m_box)
    (hsum : (m_box + 1) / 2 ≤ ∑ P ∈ S, P.natDegree)
    (hcap : ∀ P ∈ S, P.natDegree ≤ (m_box + 1) / 2)
    (hatmost1 : (S.filter (fun P => m_box / 3 < P.natDegree)).card ≤ 1) :
    ∃ T ⊆ S, (m_box + 1) / 2 ≤ (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ 5 * m_box / 6 + 1 := by
  by_cases hex : ∃ P₀ ∈ S, m_box / 3 < P₀.natDegree
  · obtain ⟨P₀, hP₀S, hP₀gt⟩ := hex
    by_cases hge : (m_box + 1) / 2 ≤ P₀.natDegree
    · refine ⟨{P₀}, Finset.singleton_subset_iff.mpr hP₀S, by simpa using hge, ?_⟩
      have := hcap P₀ hP₀S; simp only [Finset.sum_singleton]; omega
    · have herase_small : ∀ P ∈ S.erase P₀, P.natDegree ≤ m_box / 3 := by
        intro P hP; by_contra hgt; push Not at hgt
        have hPne := (Finset.mem_erase.mp hP).1; have hPS := (Finset.mem_erase.mp hP).2
        have hsub : {P, P₀} ⊆ S.filter (fun Q => m_box / 3 < Q.natDegree) := by
          intro Q hQ; rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact Finset.mem_filter.mpr ⟨hPS, hgt⟩
          · rw [Finset.mem_singleton.mp hQ']; exact Finset.mem_filter.mpr ⟨hP₀S, hP₀gt⟩
        have h2 : ({P, P₀} : Finset (ZMod 2)[X]).card ≤ (S.filter (fun Q => m_box / 3 < Q.natDegree)).card :=
          Finset.card_le_card hsub
        rw [Finset.card_pair hPne] at h2; omega
      have hsum_er : (m_box + 1) / 2 - P₀.natDegree ≤ ∑ P ∈ S.erase P₀, P.natDegree := by
        have := Finset.add_sum_erase S Polynomial.natDegree hP₀S; omega
      obtain ⟨T', hT'S, hT'L, hT'U⟩ := exists_subset_in_window_of_all_small herase_small
        (L := (m_box + 1) / 2 - P₀.natDegree) (U := 5 * m_box / 6 + 1 - P₀.natDegree) (M := m_box / 3)
        (by omega) hsum_er
      have hP₀not : P₀ ∉ T' := fun hm' => (Finset.mem_erase.mp (hT'S hm')).1 rfl
      refine ⟨insert P₀ T', Finset.insert_subset hP₀S (hT'S.trans (Finset.erase_subset _ _)), ?_, ?_⟩
      · rw [Finset.sum_insert hP₀not]; omega
      · rw [Finset.sum_insert hP₀not]; omega
  · push Not at hex
    exact exists_subset_in_window_of_all_small hex (L := (m_box + 1) / 2) (U := 5 * m_box / 6 + 1) (M := m_box / 3)
      (by omega) hsum

/-! ## §2. Shifted Prime & Two-Prime Density Bounds on `MonicDeg d` -/

/-- Shifting `F₁ ↦ F₁ + v` is a bijection on `MonicDeg d` whenever `v.natDegree < d`. -/
noncomputable def monicDegShiftEquiv {d : ℕ} {v : (ZMod 2)[X]} (hv : v.natDegree < d) :
    Char2Chowla.Part16.MonicDeg d ≃ Char2Chowla.Part16.MonicDeg d where
  toFun F := ⟨F.1 + v, by
    have hlt : v.degree < F.1.degree := by
      rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hv)
    exact ⟨F.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F.2.2]; exact hv), F.2.2]⟩⟩
  invFun F := ⟨F.1 + v, by
    have hlt : v.degree < F.1.degree := by
      rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hv)
    exact ⟨F.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F.2.2]; exact hv), F.2.2]⟩⟩
  left_inv F := Subtype.ext (by dsimp only; rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero])
  right_inv F := Subtype.ext (by dsimp only; rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero])

/-- Density of `F₁ ∈ MonicDeg d` where `F₁ + v` has an irreducible factor of exact degree `p`: `≤ 1 / p`. -/
theorem card_monicDeg_exists_prime_deg_le {d p : ℕ} {v : (ZMod 2)[X]}
    (hv : v.natDegree < d) (hp1 : 1 ≤ p) (hpd : p ≤ d) :
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = p)).card : ℝ) /
      (2 : ℝ) ^ d ≤ 1 / (p : ℝ) := by
  set e := monicDegShiftEquiv hv
  have hcard_eq : ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = p)).card =
      ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun M => ∃ P ∈ Char2Chowla.Part17a.irredSupp M.1, P.natDegree = p)).card := by
    refine Finset.card_bij (fun F₁ _ => e F₁) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro F₁ hF₁; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, e, monicDegShiftEquiv, Equiv.coe_fn_mk] using hF₁
    · intro M hM
      refine ⟨e.symm M, ?_, e.apply_symm_apply M⟩
      have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
      have hM' : ∃ P ∈ Char2Chowla.Part17a.irredSupp M.1, P.natDegree = p := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hM
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, heq] using hM'
  rw [hcard_eq]
  have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun M => ∃ P ∈ Char2Chowla.Part17a.irredSupp M.1, P.natDegree = p) ⊆
      (Char2Chowla.Part17a.monicIrredFinset p).biUnion (fun P => Char2Chowla.Part17a.dvdFinset d P) := by
    intro M hM
    obtain ⟨P, hP, hPd⟩ := (Finset.mem_filter.mp hM).2
    have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    exact Finset.mem_biUnion.mpr ⟨P, Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hPr.irreducible, hPd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M, (Char2Chowla.Part17a.dvd_iff_mult_pos hPr M.2.1.ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)⟩⟩
  have hnat : ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun M => ∃ P ∈ Char2Chowla.Part17a.irredSupp M.1, P.natDegree = p)).card ≤
      Char2Chowla.Part17a.I2 p * 2 ^ (d - p) := by
    calc _ ≤ ∑ P ∈ Char2Chowla.Part17a.monicIrredFinset p, (Char2Chowla.Part17a.dvdFinset d P).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ _P ∈ Char2Chowla.Part17a.monicIrredFinset p, 2 ^ (d - p) :=
          Finset.sum_congr rfl (fun P hP => by
            have hm := Char2Chowla.Part17a.mem_monicIrredFinset.mp hP
            rw [Char2Chowla.Part17a.card_monicDeg_dvd d P (Char2Chowla.Part17a.monic_of_ne_zero hm.1.ne_zero),
              hm.2, ite_eq_left hpd])
      _ = Char2Chowla.Part17a.I2 p * 2 ^ (d - p) := by rw [Finset.sum_const, smul_eq_mul]; rfl
  have hI2 := Char2Chowla.Part17a.I2_upper_bound hp1
  rw [Real.rpow_natCast] at hI2
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
  have hR : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun M => ∃ P ∈ Char2Chowla.Part17a.irredSupp M.1, P.natDegree = p)).card : ℝ) ≤
      (Char2Chowla.Part17a.I2 p : ℝ) * (2 : ℝ) ^ (d - p) := by exact_mod_cast hnat
  have h2eq : (2 : ℝ) ^ d = (2 : ℝ) ^ p * (2 : ℝ) ^ (d - p) := by rw [← pow_add, Nat.add_sub_of_le hpd]
  have hppos : (0 : ℝ) < (p : ℝ) := by positivity
  calc _ ≤ (Char2Chowla.Part17a.I2 p : ℝ) * (2 : ℝ) ^ (d - p) := hR
    _ ≤ ((2 : ℝ) ^ p / (p : ℝ)) * (2 : ℝ) ^ (d - p) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [le_div_iff₀ hppos]; linarith
    _ = 1 / (p : ℝ) * (2 : ℝ) ^ d := by rw [h2eq]; ring

/-- Density of `F₁ ∈ MonicDeg d` where `F₁ + v` has two distinct primes of exact degrees `p₁, p₂`:
`≤ 1 / (p₁ * p₂)`. -/
theorem card_monicDeg_exists_two_primes_deg_le {d p₁ p₂ : ℕ} {v : (ZMod 2)[X]}
    (hv : v.natDegree < d) (hp1 : 1 ≤ p₁) (hp2 : 1 ≤ p₂) (hsum : p₁ + p₂ ≤ d) :
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
          ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) /
      (2 : ℝ) ^ d ≤ 1 / ((p₁ : ℝ) * (p₂ : ℝ)) := by
  set e := monicDegShiftEquiv hv
  have hcard_eq : ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
        ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card =
      ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun M => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp M.1,
          ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp M.1,
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card := by
    refine Finset.card_bij (fun F₁ _ => e F₁) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro F₁ hF₁; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, e, monicDegShiftEquiv, Equiv.coe_fn_mk] using hF₁
    · intro M hM
      refine ⟨e.symm M, ?_, e.apply_symm_apply M⟩
      have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
      have hM' : ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp M.1,
          ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp M.1,
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂ := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hM
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, heq] using hM'
  rw [hcard_eq]
  set Pairs := Char2Chowla.Part17a.monicIrredFinset p₁ ×ˢ Char2Chowla.Part17a.monicIrredFinset p₂
  have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun M => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp M.1,
        ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp M.1,
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂) ⊆
      Pairs.biUnion (fun pq => Char2Chowla.Part17a.dvdFinset d (pq.1 * pq.2)) := by
    intro M hM
    obtain ⟨P₁, hP₁, P₂, hP₂, hne, hd1, hd2⟩ := (Finset.mem_filter.mp hM).2
    have hPr1 := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₁
    have hPr2 := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₂
    have hdvd1 : P₁ ∣ M.1 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr1 M.2.1.ne_zero).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₁)
    have hdvd2 : P₂ ∣ M.1 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr2 M.2.1.ne_zero).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₂)
    have hcpr : IsCoprime P₁ P₂ := hPr1.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (Char2Chowla.Part17a.prime_dvd_prime_eq hPr1 hPr2 hd))
    exact Finset.mem_biUnion.mpr ⟨(P₁, P₂), Finset.mem_product.mpr
      ⟨Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hPr1.irreducible, hd1⟩,
       Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hPr2.irreducible, hd2⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M, hcpr.mul_dvd hdvd1 hdvd2⟩⟩
  have hnat : ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun M => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp M.1,
        ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp M.1,
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card ≤
      Char2Chowla.Part17a.I2 p₁ * Char2Chowla.Part17a.I2 p₂ * 2 ^ (d - (p₁ + p₂)) := by
    calc _ ≤ ∑ pq ∈ Pairs, (Char2Chowla.Part17a.dvdFinset d (pq.1 * pq.2)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ _pq ∈ Pairs, 2 ^ (d - (p₁ + p₂)) := Finset.sum_congr rfl (fun pq hpq => by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpq
          have hm1 := Char2Chowla.Part17a.mem_monicIrredFinset.mp h1
          have hm2 := Char2Chowla.Part17a.mem_monicIrredFinset.mp h2
          have hmon1 := Char2Chowla.Part17a.monic_of_ne_zero hm1.1.ne_zero
          have hmon2 := Char2Chowla.Part17a.monic_of_ne_zero hm2.1.ne_zero
          rw [Char2Chowla.Part17a.card_monicDeg_dvd d (pq.1 * pq.2) (hmon1.mul hmon2),
            Polynomial.natDegree_mul hmon1.ne_zero hmon2.ne_zero, hm1.2, hm2.2, ite_eq_left hsum])
      _ = Char2Chowla.Part17a.I2 p₁ * Char2Chowla.Part17a.I2 p₂ * 2 ^ (d - (p₁ + p₂)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_product]; rfl
  have hI1 := Char2Chowla.Part17a.I2_upper_bound hp1; rw [Real.rpow_natCast] at hI1
  have hI2 := Char2Chowla.Part17a.I2_upper_bound hp2; rw [Real.rpow_natCast] at hI2
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
  have hR : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun M => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp M.1,
        ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp M.1,
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) ≤
      (Char2Chowla.Part17a.I2 p₁ : ℝ) * (Char2Chowla.Part17a.I2 p₂ : ℝ) * (2 : ℝ) ^ (d - (p₁ + p₂)) := by
    exact_mod_cast hnat
  have h2eq : (2 : ℝ) ^ d = (2 : ℝ) ^ p₁ * (2 : ℝ) ^ p₂ * (2 : ℝ) ^ (d - (p₁ + p₂)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hsum]
  have hb1 : (Char2Chowla.Part17a.I2 p₁ : ℝ) ≤ (2 : ℝ) ^ p₁ / (p₁ : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p₁ : ℝ))]; linarith
  have hb2 : (Char2Chowla.Part17a.I2 p₂ : ℝ) ≤ (2 : ℝ) ^ p₂ / (p₂ : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (p₂ : ℝ))]; linarith
  calc _ ≤ (Char2Chowla.Part17a.I2 p₁ : ℝ) * (Char2Chowla.Part17a.I2 p₂ : ℝ) * (2 : ℝ) ^ (d - (p₁ + p₂)) := hR
    _ ≤ ((2 : ℝ) ^ p₁ / (p₁ : ℝ)) * ((2 : ℝ) ^ p₂ / (p₂ : ℝ)) * (2 : ℝ) ^ (d - (p₁ + p₂)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 1 / ((p₁ : ℝ) * (p₂ : ℝ)) * (2 : ℝ) ^ d := by rw [h2eq]; ring

/-- Regime 1 range density: `#{F₁ ∈ MonicDeg d : ∃ P ∣ F₁ + v, A ≤ deg P ≤ d} / 2^d ≤ (d + 1 - A) / A`. -/
theorem card_monicDeg_exists_prime_ge_le {d A : ℕ} {v : (ZMod 2)[X]}
    (hv : v.natDegree < d) (hA1 : 1 ≤ A) :
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), A ≤ P.natDegree)).card : ℝ) /
      (2 : ℝ) ^ d ≤ ((d + 1 - A : ℕ) : ℝ) / (A : ℝ) := by
  have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), A ≤ P.natDegree) ⊆
      (Finset.Icc A d).biUnion (fun p => (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = p)) := by
    intro F₁ hF₁
    have hF1' : ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), A ≤ P.natDegree := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hF₁
    obtain ⟨P, hP, hPA⟩ := hF1'
    have hMdeg : (F₁.1 + v).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv), F₁.2.2]
    have hM0 : F₁.1 + v ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hMdeg; omega
    have hPd : P.natDegree ≤ d := hMdeg ▸ Polynomial.natDegree_le_of_dvd
      ((Char2Chowla.Part17a.dvd_iff_mult_pos (Char2Chowla.Part17a.prime_of_mem_irredSupp hP) hM0).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)) hM0
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hPA, hPd⟩, by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P, hP, rfl⟩⟩
  calc _ ≤ (∑ p ∈ Finset.Icc A d, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = p)).card : ℝ)) / (2 : ℝ) ^ d := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hle := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
          have hleR := (Nat.cast_le (α := ℝ)).mpr hle
          rw [Nat.cast_sum] at hleR
          refine le_trans (le_of_eq ?_) (hleR.trans (le_of_eq ?_))
          · congr 2
          · refine Finset.sum_congr rfl (fun _ _ => by congr 2; ext F₁; simp)
    _ = ∑ p ∈ Finset.Icc A d, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), P.natDegree = p)).card : ℝ) / (2 : ℝ) ^ d :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _p ∈ Finset.Icc A d, (1 : ℝ) / (A : ℝ) := Finset.sum_le_sum (fun p hp => by
        have hm := Finset.mem_Icc.mp hp
        refine (card_monicDeg_exists_prime_deg_le hv (by omega) hm.2).trans ?_
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm.1))
    _ = ((d + 1 - A : ℕ) : ℝ) / (A : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring

/-- Regime 4b-i density: two distinct primes in `F₁ + v` both of deg `≥ A` with sum `≥ m_box`. -/
theorem card_monicDeg_two_primes_sum_ge_le {d A m_box : ℕ} {v : (ZMod 2)[X]}
    (hv : v.natDegree < d) (hA1 : 1 ≤ A) :
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
          ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
            P₁ ≠ P₂ ∧ A ≤ P₁.natDegree ∧ A ≤ P₂.natDegree ∧
            m_box ≤ P₁.natDegree + P₂.natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
      ((d + 1 - m_box : ℕ) : ℝ) * (d : ℝ) / (A : ℝ) ^ 2 := by
  set Idx := (Finset.Icc m_box d).biUnion (fun s =>
    ((Finset.Icc A d).filter (fun p₁ => A + p₁ ≤ s)).image (fun p₁ => (p₁, s - p₁)))
  have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
        ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
          P₁ ≠ P₂ ∧ A ≤ P₁.natDegree ∧ A ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ⊆
      Idx.biUnion (fun pq => (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
          ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
            P₁ ≠ P₂ ∧ P₁.natDegree = pq.1 ∧ P₂.natDegree = pq.2)) := by
    intro F₁ hF₁
    have hF1' : ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
        ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
          P₁ ≠ P₂ ∧ A ≤ P₁.natDegree ∧ A ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hF₁
    obtain ⟨P₁, hP₁, P₂, hP₂, hne, hA1', hA2', hsum⟩ := hF1'
    have hMdeg : (F₁.1 + v).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv), F₁.2.2]
    have hM0 : F₁.1 + v ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hMdeg; omega
    have hPr1 := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₁
    have hPr2 := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₂
    have hcpr : IsCoprime P₁ P₂ := hPr1.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (Char2Chowla.Part17a.prime_dvd_prime_eq hPr1 hPr2 hd))
    have hdvd12 : P₁ * P₂ ∣ F₁.1 + v := hcpr.mul_dvd
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr1 hM0).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₁))
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr2 hM0).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₂))
    have hsum_le : P₁.natDegree + P₂.natDegree ≤ d := by
      have := Polynomial.natDegree_le_of_dvd hdvd12 hM0
      rwa [Polynomial.natDegree_mul hPr1.ne_zero hPr2.ne_zero, hMdeg] at this
    refine Finset.mem_biUnion.mpr ⟨(P₁.natDegree, P₂.natDegree), Finset.mem_biUnion.mpr
      ⟨P₁.natDegree + P₂.natDegree, Finset.mem_Icc.mpr ⟨hsum, hsum_le⟩,
       Finset.mem_image.mpr ⟨P₁.natDegree, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hA1', by omega⟩, by omega⟩,
         by simp⟩⟩, by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P₁, hP₁, P₂, hP₂, hne, rfl, rfl⟩⟩
  have hterm : ∀ pq ∈ Idx, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
        ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
          P₁ ≠ P₂ ∧ P₁.natDegree = pq.1 ∧ P₂.natDegree = pq.2)).card : ℝ) / (2 : ℝ) ^ d ≤
      1 / (A : ℝ) ^ 2 := by
    intro pq hpq
    obtain ⟨s, hs, hp₁⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨p₁, hp₁m, hpqeq⟩ := Finset.mem_image.mp hp₁
    have hsle := (Finset.mem_Icc.mp hs).2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁m).1).1
    have h2 := (Finset.mem_filter.mp hp₁m).2
    rw [← hpqeq]
    refine (card_monicDeg_exists_two_primes_deg_le hv (by omega) (by omega) (by omega)).trans ?_
    rw [sq]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast (by omega : A ≤ s - p₁)) (by positivity) (by positivity))
  have hIdx_card : Idx.card ≤ (d + 1 - m_box) * d := by
    calc Idx.card ≤ ∑ _s ∈ Finset.Icc m_box d,
            (((Finset.Icc A d).filter (fun p₁ => A + p₁ ≤ _s)).image (fun p₁ => (p₁, _s - p₁))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.Icc m_box d, d := Finset.sum_le_sum (fun s _ =>
          Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans
            (by rw [Nat.card_Icc]; omega)))
      _ = (d + 1 - m_box) * d := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  calc _ ≤ (∑ pq ∈ Idx, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
              ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
                P₁ ≠ P₂ ∧ P₁.natDegree = pq.1 ∧ P₂.natDegree = pq.2)).card : ℝ)) / (2 : ℝ) ^ d := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ = ∑ pq ∈ Idx, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
            ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v),
              P₁ ≠ P₂ ∧ P₁.natDegree = pq.1 ∧ P₂.natDegree = pq.2)).card : ℝ) / (2 : ℝ) ^ d :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _pq ∈ Idx, (1 : ℝ) / (A : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (Idx.card : ℝ) / (A : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((d + 1 - m_box : ℕ) : ℝ) * (d : ℝ) / (A : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast hIdx_card

/-! ## §3. Elementary Real & Asymptotic Threshold Inequalities -/

/-- Root-splitting inequality: for `x, A, B ≥ 0` and `k ≥ 1`,
`x ^ (2 ^ k) ≤ A + B → x ≤ A ^ (1 / (2 ^ k : ℝ)) + B ^ (1 / (2 ^ k : ℝ))`. -/
theorem vdc_root_le_sum {x A B : ℝ} {k : ℕ} (_hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hpow : x ^ (2 ^ k) ≤ A + B) :
    x ≤ A ^ (1 / ((2 ^ k : ℕ) : ℝ)) + B ^ (1 / ((2 ^ k : ℕ) : ℝ)) := by
  set n : ℕ := 2 ^ k
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hnR : (0 : ℝ) < (n : ℝ) := by positivity
  set u := A ^ (1 / (n : ℝ)); set v := B ^ (1 / (n : ℝ))
  have hu : 0 ≤ u := Real.rpow_nonneg hA _
  have hv : 0 ≤ v := Real.rpow_nonneg hB _
  have hun : u ^ n = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA, one_div_mul_cancel hnR.ne', Real.rpow_one]
  have hvn : v ^ n = B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB, one_div_mul_cancel hnR.ne', Real.rpow_one]
  have huv_ge : A + B ≤ (u + v) ^ n := by
    rw [← hun, ← hvn]
    have hbin : ∀ m : ℕ, 1 ≤ m → u ^ m + v ^ m ≤ (u + v) ^ m := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m' =>
          have ih' := ih (by omega)
          rw [pow_succ u (m' + 1), pow_succ v (m' + 1), pow_succ (u + v) (m' + 1)]
          nlinarith [pow_nonneg hu (m' + 1), pow_nonneg hv (m' + 1)]
    exact hbin n hn1
  have hle : x ^ n ≤ (u + v) ^ n := hpow.trans huv_ge
  exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (add_nonneg hu hv) hle

/-- Convergent geometric sum `∑_{r=1}^N 2^{-r / 2^k} ≤ (1 - 2^{-1 / 2^k})⁻¹`. -/
theorem geom_sum_rpow_half_le (k N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ k : ℕ) : ℝ))) ≤
      (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ k : ℕ) : ℝ)))⁻¹ := by
  set q : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ k : ℕ) : ℝ))
  have hqpos : 0 < q := by positivity
  have hqlt : q < 1 := by
    dsimp only [q]
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
  have hterm : ∀ r ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-(r : ℝ) / ((2 ^ k : ℕ) : ℝ)) = q ^ r := fun r _ => by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun r hr =>
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
  calc ∑ r ∈ Finset.Icc 1 N, q ^ r ≤ ∑ r ∈ Finset.range (N + 1), q ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hqpos.le _)
    _ = (1 - q ^ (N + 1)) / (1 - q) := by
        rw [geom_sum_eq hqlt.ne, show q - 1 = -(1 - q) by ring, div_neg, ← neg_div, neg_sub]
    _ ≤ (1 - q)⁻¹ := by
        rw [← one_div, div_le_div_iff_of_pos_right (by linarith : 0 < 1 - q)]
        have : 0 ≤ q ^ (N + 1) := pow_nonneg hqpos.le _
        linarith

/-- Elementary identity `∑_{K=1}^N K * (1/2)^K ≤ 2`. -/
theorem sum_k_two_pow_neg_le (N : ℕ) :
    (∑ K ∈ Finset.Icc 1 N, (K : ℝ) * (1 / 2 : ℝ) ^ K) ≤ 2 := by
  have hind : ∀ n : ℕ, (∑ K ∈ Finset.range (n + 1), (K : ℝ) * (1 / 2 : ℝ) ^ K) =
      2 - ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun K hK =>
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hK; omega)
  calc _ ≤ ∑ K ∈ Finset.range (N + 1), (K : ℝ) * (1 / 2 : ℝ) ^ K :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2 - ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := hind N
    _ ≤ 2 := by
        have hnn : (0 : ℝ) ≤ ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := by positivity
        linarith

/-- Explicit elementary inequality `Real.log x ≤ 4 * x ^ (1/4)` for all `x > 0`. -/
theorem log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
  rw [Real.log_rpow hx] at h1; linarith

/-- Explicit polynomial-vs-exponential threshold: for any `a : ℕ` and `c > 0`,
there exists `M₀ ≥ 1` such that `∀ m ≥ M₀, (m : ℝ) ^ a ≤ Real.exp (c * (m : ℝ))`. -/
theorem exists_pow_le_exp_linear (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (m : ℝ) ^ a ≤ Real.exp (c * (m : ℝ)) := by
  set M₀ : ℕ := max 1 (Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)))
  refine ⟨M₀, le_max_left _ _, fun m hm => ?_⟩
  have hcm : 0 ≤ c * (m : ℝ) := by positivity
  have hexp : (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) hcm (a + 1)
  have hm_ge : (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ (m : ℝ) := by
    have h1 : Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ m := (le_max_right _ _).trans hm
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hm_ge' : ((a + 1).factorial : ℝ) ≤ c ^ (a + 1) * (m : ℝ) := by
    rwa [div_le_iff₀ (pow_pos hc (a + 1)), mul_comm] at hm_ge
  have hfac_pos : (0 : ℝ) < ((a + 1).factorial : ℝ) := by positivity
  have hle : (m : ℝ) ^ a ≤ (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) := by
    rw [le_div_iff₀ hfac_pos, mul_pow, pow_succ]
    calc (m : ℝ) ^ a * ((a + 1).factorial : ℝ)
        ≤ (m : ℝ) ^ a * (c ^ (a + 1) * (m : ℝ)) := mul_le_mul_of_nonneg_left hm_ge' (by positivity)
      _ = c ^ (a + 1) * ((m : ℝ) ^ a * (m : ℝ)) := by ring
  exact hle.trans hexp

/-- Explicit Rankin Regime-0 threshold: for any `E₀, L : ℕ` with `1 ≤ E₀, 1 ≤ L`,
there exists `M₀ ≥ 100` such that for all `m ≥ M₀` and `m_box ≥ m / 2`, setting
`j₀ := Nat.ceil ((E₀ : ℝ) * Real.log m / Real.log 2)` and `D₀ := m_box / (12 * L)`,
`(2 : ℝ) ^ (-(1 / (2 * E₀ : ℝ)) * D₀) * exp(j₀ * 2^((1 / (2 * E₀ : ℝ)) * j₀)) ≤ 1 / m`. -/
theorem exists_rankin_regime0_threshold (E₀ L : ℕ) (hE : 1 ≤ E₀) (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ m m_box : ℕ, M₀ ≤ m → m / 2 ≤ m_box →
      let j₀ := Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2)
      let D₀ := m_box / (12 * L)
      let α : ℝ := 1 / (2 * (E₀ : ℝ))
      (2 : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))) ≤ 1 / (m : ℝ) := by
  set c_lin : ℝ := Real.log 2 / (192 * (E₀ : ℝ) * (L : ℝ))
  have hc_pos : 0 < c_lin := by positivity
  obtain ⟨M1, hM1, hpow1⟩ := exists_pow_le_exp_linear 1 hc_pos
  set Cq : ℝ := 2 * (4 * (E₀ : ℝ) / Real.log 2 + 1)
  have hCq_pos : 0 < Cq := by positivity
  set M2 : ℕ := Nat.ceil ((Cq / c_lin) ^ 4) + 100 * L + 100
  refine ⟨max M1 M2, by omega, fun m m_box hm hmb => ?_⟩
  intro j₀ D₀ α
  have hm100 : 100 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := by positivity
  -- Bound j₀ ≤ (4 * E₀ / log 2 + 1) * m^(1/4)
  have hj0_le : (j₀ : ℝ) ≤ (4 * (E₀ : ℝ) / Real.log 2 + 1) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hlt : (j₀ : ℝ) < (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlog := log_le_four_rpow_quarter hm_pos
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
    have hdiv : (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 ≤ (4 * (E₀ : ℝ) / Real.log 2) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2_pos]
      nlinarith [show (0 : ℝ) ≤ (E₀ : ℝ) by positivity]
    nlinarith
  -- Bound 2^(α * j₀) ≤ 2 * m^(1/2)
  have h2αj0 : (2 : ℝ) ^ (α * (j₀ : ℝ)) ≤ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hlt : (j₀ : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hexp_le : α * (j₀ : ℝ) ≤ Real.log (m : ℝ) / (2 * Real.log 2) + 1 := by
      have h1 : α * ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 + 1) =
          Real.log (m : ℝ) / (2 * Real.log 2) + α := by dsimp only [α]; field_simp
      have hα1 : α ≤ 1 := by
        dsimp only [α]; rw [div_le_one (by positivity)]
        have hE1 : (1 : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast hE
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hlt hα_pos.le]
    calc (2 : ℝ) ^ (α * (j₀ : ℝ)) ≤ (2 : ℝ) ^ (Real.log (m : ℝ) / (2 * Real.log 2) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 2 * (2 : ℝ) ^ (Real.log (m : ℝ) / (2 * Real.log 2)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
      _ = 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
          congr 1; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hm_pos]
          congr 1; field_simp [hlog2_pos.ne']
  -- Product j₀ * 2^(α * j₀) ≤ Cq * m^(3/4) ≤ c_lin * m
  have hprod_le : (j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ)) ≤ c_lin * (m : ℝ) := by
    have h34 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hm_c : Cq / c_lin ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h4 : (Cq / c_lin) ^ 4 ≤ (m : ℝ) := by
        have : Nat.ceil ((Cq / c_lin) ^ 4) ≤ m := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hpow4 : ((Cq / c_lin) ^ 4) ^ (1 / 4 : ℝ) = Cq / c_lin := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      rw [← hpow4]; exact Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    have hCq_m : Cq * (m : ℝ) ^ (3 / 4 : ℝ) ≤ c_lin * (m : ℝ) := by
      have hm1 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (3 / 4 : ℝ) = (m : ℝ) := by
        rw [← Real.rpow_add hm_pos]; norm_num
      have h1 : Cq ≤ c_lin * (m : ℝ) ^ (1 / 4 : ℝ) := by rwa [div_le_iff₀ hc_pos, mul_comm] at hm_c
      calc Cq * (m : ℝ) ^ (3 / 4 : ℝ) ≤ (c_lin * (m : ℝ) ^ (1 / 4 : ℝ)) * (m : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = c_lin * (m : ℝ) := by rw [mul_assoc, hm1]
    calc (j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))
        ≤ ((4 * (E₀ : ℝ) / Real.log 2 + 1) * (m : ℝ) ^ (1 / 4 : ℝ)) * (2 * (m : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hj0_le h2αj0 (by positivity) (by positivity)
      _ = Cq * (m : ℝ) ^ (3 / 4 : ℝ) := by dsimp only [Cq]; rw [← h34]; ring
      _ ≤ c_lin * (m : ℝ) := hCq_m
  -- Lower bound α * D₀ * log 2 ≥ 2 * c_lin * m
  have hD0_ge : 2 * c_lin * (m : ℝ) ≤ α * (D₀ : ℝ) * Real.log 2 := by
    have hDnat : m ≤ 48 * L * D₀ := by
      have hdiv := Nat.div_add_mod m_box (12 * L)
      have hmod := Nat.mod_lt m_box (by positivity : 0 < 12 * L)
      have h24 : 24 * L ≤ m_box := by omega
      have hmul4 : 48 * L * (m_box / (12 * L)) = 4 * (12 * L * (m_box / (12 * L))) := by ring
      dsimp only [D₀]; omega
    have hDR : (m : ℝ) ≤ 48 * (L : ℝ) * (D₀ : ℝ) := by exact_mod_cast hDnat
    dsimp only [c_lin, α]
    rw [show 2 * (Real.log 2 / (192 * (E₀ : ℝ) * (L : ℝ))) * (m : ℝ) =
      Real.log 2 / (96 * (E₀ : ℝ) * (L : ℝ)) * (m : ℝ) by ring,
      show 1 / (2 * (E₀ : ℝ)) * (D₀ : ℝ) * Real.log 2 =
      Real.log 2 / (96 * (E₀ : ℝ) * (L : ℝ)) * (48 * (L : ℝ) * (D₀ : ℝ)) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left hDR (by positivity)
  -- Combine: exp(-α D₀ log 2 + j₀ 2^{α j₀}) ≤ exp(-c_lin * m) ≤ 1 / m
  have hcomb : (2 : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))) ≤
      Real.exp (-(c_lin * (m : ℝ))) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine hcomb.trans ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hm_pos (by simpa using hpow1 m (le_trans (le_max_left _ _) hm))

private theorem exists_large_m_poly_aux {L D_bad m m_box : ℕ} (hL : 1 ≤ L)
    (hmb : m / 2 ≤ m_box)
    (hm_lin : 500 + 48 * D_bad ≤ m)
    (hm_pow : Nat.ceil ((2 : ℝ) ^ (12 * (6 * L + 4 + L))) ≤ m)
    (hm_j : Nat.ceil ((8 * (2 * L + 1 : ℝ) * (4 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ) / Real.log 2 + 2)) ^ 2) ≤ m)
    (hm_h : Nat.ceil ((48 * (L : ℝ) * (4 * (4 / Real.log 2 + 2))) ^ 2) ≤ m)
    (hm_j4 : Nat.ceil ((4 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ) / Real.log 2 + 2) ^ 4) ≤ m) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    let j₀ := Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2)
    let hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1)
    let D₀ := m_box / (12 * L)
    12 * (6 * L + 4 + L) ≤ j₀ ∧
    D_bad + L * hstar + L * D₀ ≤ m_box / 6 ∧
    (2 * L + 1) * j₀ ≤ m_box / 4 ∧
    ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by
  intro E₀ j₀ hstar D₀
  have hE1 : 1 ≤ E₀ := le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 _)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog_le : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hm_pos
  have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  set Cj : ℝ := 4 * (E₀ : ℝ) / Real.log 2 + 2
  set Ch : ℝ := 4 * (4 / Real.log 2 + 2)
  have hj0_up : (j₀ : ℝ) + 1 ≤ Cj * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (j₀ : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 ≤ (4 * (E₀ : ℝ) / Real.log 2) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2]
      nlinarith [show (0 : ℝ) ≤ (E₀ : ℝ) by positivity]
    dsimp only [Cj]; nlinarith
  have hst_up : (hstar : ℝ) ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Nat.ceil (Real.log (m : ℝ) / Real.log 2) : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : Real.log (m : ℝ) / Real.log 2 ≤ (4 / Real.log 2) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2]; linarith
    dsimp only [hstar, Ch]; push_cast; nlinarith
  have hm12_eq : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hm34 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 4 : ℝ) + 1 / 2 ≤ 1)).trans_eq (Real.rpow_one _)
  have h1 : 12 * (6 * L + 4 + L) ≤ j₀ := by
    have hpow : (2 : ℝ) ^ (12 * (6 * L + 4 + L)) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_pow)
    have hlog_ge : ((12 * (6 * L + 4 + L) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
      have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
    have hdiv : ((12 * (6 * L + 4 + L) : ℕ) : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have hEge : (1 : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast hE1
      nlinarith [Real.log_nonneg hm1]
    exact_mod_cast hdiv.trans (Nat.le_ceil _)
  have h2 : D_bad + L * hstar + L * D₀ ≤ m_box / 6 := by
    have hst_le : (L * hstar : ℝ) ≤ (m : ℝ) / 48 := by
      have hsq : (48 * (L : ℝ) * Ch) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_h)
      have hroot : 48 * (L : ℝ) * Ch ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_sq (by positivity : 0 ≤ 48 * (L : ℝ) * Ch)).symm.trans_le (Real.sqrt_le_sqrt hsq)
      calc (L * hstar : ℝ) ≤ (L : ℝ) * (Ch * (m : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hst_up (Nat.cast_nonneg _)
        _ = (48 * (L : ℝ) * Ch) * (m : ℝ) ^ (1 / 4 : ℝ) / 48 := by ring
        _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) / 48 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot (by positivity)) (by norm_num)
        _ ≤ (m : ℝ) / 48 := by rw [mul_comm]; exact div_le_div_of_nonneg_right hm34 (by norm_num)
    have hst_nat : 48 * (L * hstar) ≤ m := by exact_mod_cast (by push_cast; linarith : (48 : ℝ) * ((L * hstar : ℕ) : ℝ) ≤ (m : ℝ))
    have hD0_nat : 12 * (L * D₀) ≤ m_box := by rw [← mul_assoc]; exact Nat.mul_div_le m_box (12 * L)
    omega
  have h3 : (2 * L + 1) * j₀ ≤ m_box / 4 := by
    have hsq : (8 * (2 * L + 1 : ℝ) * Cj) ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_j)
    have hroot : 8 * (2 * L + 1 : ℝ) * Cj ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (by positivity : 0 ≤ 8 * (2 * L + 1 : ℝ) * Cj)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    have hj_le : ((2 * L + 1 : ℕ) : ℝ) * (j₀ : ℝ) ≤ (m : ℝ) / 8 := by
      calc ((2 * L + 1 : ℕ) : ℝ) * (j₀ : ℝ) ≤ (2 * L + 1 : ℝ) * (Cj * (m : ℝ) ^ (1 / 4 : ℝ)) := by
            push_cast; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (8 * (2 * L + 1 : ℝ) * Cj) * (m : ℝ) ^ (1 / 4 : ℝ) / 8 := by ring
        _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) / 8 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hroot (by positivity)) (by norm_num)
        _ ≤ (m : ℝ) / 8 := by rw [mul_comm]; exact div_le_div_of_nonneg_right hm34 (by norm_num)
    have hnat : 8 * ((2 * L + 1) * j₀) ≤ m := by
      exact_mod_cast (by push_cast at hj_le ⊢; linarith : (8 : ℝ) * (((2 * L + 1) * j₀ : ℕ) : ℝ) ≤ (m : ℝ))
    omega
  have h8 : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by
    have h4' : Cj ^ 4 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_j4)
    have h2' : Cj ^ 2 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.sqrt_sq (by positivity : 0 ≤ Cj ^ 2)).symm.trans_le
        (Real.sqrt_le_sqrt (by rw [show (Cj ^ 2) ^ 2 = Cj ^ 4 by ring]; exact h4'))
    calc ((j₀ : ℝ) + 1) ^ 2 ≤ (Cj * (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hj0_up 2
      _ = Cj ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [mul_pow, hm12_eq]
      _ ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2' (by positivity)
      _ = (m : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
  exact ⟨h1, h2, h3, h8⟩

/-- Bundled explicit large-`m` threshold for Regimes 0–4 and even full-space assembly. -/
theorem exists_large_m_params (L D_bad H_max : ℕ) (hL : 1 ≤ L) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    ∃ M₀ : ℕ, 100 * L + 100 + 4 * H_max + 12 * D_bad ≤ M₀ ∧
      ∀ m d m_box : ℕ, M₀ ≤ m → m / 2 ≤ m_box → m_box ≤ d + 1 → d ≤ m →
        let j₀ := Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2)
        let hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1)
        let D₀ := m_box / (12 * L)
        12 * (6 * L + 4 + L) ≤ j₀ ∧
        D_bad + L * hstar + L * D₀ ≤ m_box / 6 ∧
        (2 * L + 1) * j₀ ≤ m_box / 4 ∧
        (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 ∧
        (2 : ℝ) ^ (-(1 / (2 * (E₀ : ℝ))) * (D₀ : ℝ)) *
          Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ ((1 / (2 * (E₀ : ℝ))) * (j₀ : ℝ))) ≤ 1 / (m : ℝ) ∧
        (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ) ∧
        (2 : ℝ) ^ (-((m / (20 * L) : ℕ) : ℤ)) ≤ 1 / (m : ℝ) := by
  intro E₀
  have hE1 : 1 ≤ E₀ := le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 _)
  obtain ⟨M_rk, _, h_rk⟩ := exists_rankin_regime0_threshold E₀ L hE1 hL
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M_exp1, _, h_exp1⟩ := exists_pow_le_exp_linear E₀ (c := Real.log 2 / 30) (by positivity)
  obtain ⟨M_exp2, _, h_exp2⟩ := exists_pow_le_exp_linear 1 (c := Real.log 2 / (24 * (L : ℝ))) (by positivity)
  set Cj : ℝ := 4 * (E₀ : ℝ) / Real.log 2 + 2
  set Ch : ℝ := 4 * (4 / Real.log 2 + 2)
  set M_poly : ℕ := max (Nat.ceil ((2 : ℝ) ^ (12 * (6 * L + 4 + L))))
    (max (Nat.ceil ((8 * (2 * L + 1 : ℝ) * Cj) ^ 2))
      (max (Nat.ceil ((48 * (L : ℝ) * Ch) ^ 2)) (Nat.ceil (Cj ^ 4))))
  set M₀ : ℕ := max (100 * L + 500 + 4 * H_max + 48 * D_bad + 48 * L) (max M_rk (max M_exp1 (max M_exp2 M_poly)))
  refine ⟨M₀, by omega, fun m d m_box hm hmb _hmd _hdm => ?_⟩
  intro j₀ hstar D₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨h1, h2, h3, h8⟩ := exists_large_m_poly_aux (D_bad := D_bad) hL hmb
    (by omega) (by omega)
    (by dsimp only [M₀, M_poly, Cj, E₀] at hm; omega)
    (by dsimp only [M₀, M_poly, Ch] at hm; omega)
    (by dsimp only [M₀, M_poly, Cj, E₀] at hm; omega)
  have h4 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos _) ?_
    have hce : (E₀ : ℝ) * Real.log (m : ℝ) ≤ (j₀ : ℝ) * Real.log 2 := by
      have := Nat.le_ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log 2); rwa [div_le_iff₀ hlog2] at this
    rw [← Real.exp_log (pow_pos hm_pos E₀), ← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) j₀),
      Real.log_pow, Real.log_pow]
    exact Real.exp_le_exp.mpr hce
  have h5 : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
    refine inv_anti₀ (pow_pos hm_pos 2) ?_
    have hce : Real.log (m : ℝ) ≤ (Nat.ceil (Real.log (m : ℝ) / Real.log 2) : ℝ) * Real.log 2 := by
      have := Nat.le_ceil (Real.log (m : ℝ) / Real.log 2); rwa [div_le_iff₀ hlog2] at this
    rw [← Real.exp_log (pow_pos hm_pos 2), Real.log_pow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    dsimp only [hstar]; push_cast; nlinarith
  have h6 := h_rk m m_box (by omega) hmb
  have h7 : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos _) ?_
    have he := h_exp1 m (by omega)
    have hnat : m ≤ 30 * (m_box / 14) := by omega
    have hR : (m : ℝ) / 30 ≤ ((m_box / 14 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 30)]; exact_mod_cast (by omega : m ≤ (m_box / 14) * 30)
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      have hrew : Real.log 2 / 30 * (m : ℝ) = ((m : ℝ) / 30) * Real.log 2 := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hR hlog2.le)
  have h9 : (2 : ℝ) ^ (-((m / (20 * L) : ℕ) : ℤ)) ≤ 1 / (m : ℝ) := by
    rw [_root_.zpow_neg, zpow_natCast, one_div]
    refine inv_anti₀ hm_pos ?_
    have he := h_exp2 m (by omega); simp only [pow_one] at he
    have hnat : m ≤ 24 * L * (m / (20 * L)) := by
      have hdiv := Nat.div_add_mod m (20 * L)
      have hmod := Nat.mod_lt m (by positivity : 0 < 20 * L)
      have hge5 : 5 ≤ m / (20 * L) := (Nat.le_div_iff_mul_le (by positivity : 0 < 20 * L)).mpr (by omega)
      have h4ge : 20 * L ≤ 4 * L * (m / (20 * L)) := by nlinarith
      have hsplit : 24 * L * (m / (20 * L)) = 20 * L * (m / (20 * L)) + 4 * L * (m / (20 * L)) := by ring
      omega
    have hR : (m : ℝ) / (24 * (L : ℝ)) ≤ ((m / (20 * L) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 24 * (L : ℝ)), mul_comm]
      exact_mod_cast hnat
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos (by norm_num : (0 : ℝ) < 2) _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      have : Real.log 2 / (24 * (L : ℝ)) * (m : ℝ) = ((m : ℝ) / (24 * (L : ℝ))) * Real.log 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hR hlog2.le)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

end Char2Chowla.Part24b2CR
