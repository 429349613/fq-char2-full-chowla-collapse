/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27b2CFibreFactorFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27b2CS: Admissible Splits, Regime 0–4 Density Bounds & Large-`m` Thresholds over `K[X]`

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = qK K`):
1. No-sort windowed divisor lemma (`exists_divisor_in_window_K`) and shifted 1-prime / 2-prime
   density bounds on `MonicDegK K d`.
2. Elementary base-`q` real inequalities (`vdc_root_le_sum_K`, `geom_sum_rpow_q_le`,
   `sum_k_q_pow_neg_le`, `exists_large_m_params_K`).
3. Canonical `AdmissibleSplitK`, `subBox_avg_le_splitVdCRhs_K`, greedy bin-pack builder
   `buildSplitOfTargetK`, numeric bound `splitVdCRhsK_le_of_params`, and unified Regime 0–2 + 4B-i
   density bounds (`regime012_4bi_density_bounds_K`).

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part27b2CS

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
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Windowed Divisor Lemma & Shifted Prime Density Bounds on `MonicDegK K d` -/

omit [Fintype K] [CharP K 2] in
private theorem exists_subset_in_window_of_all_small_K {S : Finset K[X]} {L U M : ℕ}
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

omit [Fintype K] [CharP K 2] in
/-- **Windowed divisor lemma over `K[X]`**: if `∑_{P ∈ S} deg P ≥ (m_box + 1) / 2`, every `P ∈ S`
has `deg P ≤ (m_box + 1) / 2`, and at most one `P ∈ S` has `deg P > m_box / 3` (`18 ≤ m_box`),
then there exists `T ⊆ S` with `(m_box + 1) / 2 ≤ ∑_{P ∈ T} deg P ≤ 5 * m_box / 6 + 1`. -/
theorem exists_divisor_in_window_K {S : Finset K[X]} {m_box : ℕ} (hm : 18 ≤ m_box)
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
        have h2 : ({P, P₀} : Finset K[X]).card ≤ (S.filter (fun Q => m_box / 3 < Q.natDegree)).card :=
          Finset.card_le_card hsub
        rw [Finset.card_pair hPne] at h2; omega
      have hsum_er : (m_box + 1) / 2 - P₀.natDegree ≤ ∑ P ∈ S.erase P₀, P.natDegree := by
        have := Finset.add_sum_erase S Polynomial.natDegree hP₀S; omega
      obtain ⟨T', hT'S, hT'L, hT'U⟩ := exists_subset_in_window_of_all_small_K herase_small
        (L := (m_box + 1) / 2 - P₀.natDegree) (U := 5 * m_box / 6 + 1 - P₀.natDegree) (M := m_box / 3)
        (by omega) hsum_er
      have hP₀not : P₀ ∉ T' := fun hm' => (Finset.mem_erase.mp (hT'S hm')).1 rfl
      refine ⟨insert P₀ T', Finset.insert_subset hP₀S (hT'S.trans (Finset.erase_subset _ _)), ?_, ?_⟩
      · rw [Finset.sum_insert hP₀not]; omega
      · rw [Finset.sum_insert hP₀not]; omega
  · push Not at hex
    exact exists_subset_in_window_of_all_small_K hex (L := (m_box + 1) / 2) (U := 5 * m_box / 6 + 1)
      (M := m_box / 3) (by omega) hsum

/-- Shifting `F₁ ↦ F₁ + v` is a self-inverse bijection on `MonicDegK K d` whenever `v.natDegree < d`. -/
noncomputable def monicDegShiftEquivK {d : ℕ} {v : K[X]} (hv : v.natDegree < d) :
    MonicDegK K d ≃ MonicDegK K d where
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
  left_inv F := Subtype.ext (by dsimp only; rw [add_assoc, add_self_polyK, add_zero])
  right_inv F := Subtype.ext (by dsimp only; rw [add_assoc, add_self_polyK, add_zero])

/-- Density of `F₁ ∈ MonicDegK K d` where `F₁ + v` has a prime of exact degree `p`: `≤ 1 / p`. -/
theorem card_monicDegK_exists_prime_deg_le {d p : ℕ} {v : K[X]}
    (hv : v.natDegree < d) (hp1 : 1 ≤ p) (hpd : p ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = p)).card : ℝ) /
      (qK K : ℝ) ^ d ≤ 1 / (p : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set e := monicDegShiftEquivK hv
  have hcard_eq : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = p)).card =
      ((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK M.1, P.natDegree = p)).card := by
    refine Finset.card_bij (fun F₁ _ => e F₁) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro F₁ hF₁; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, e, monicDegShiftEquivK, Equiv.coe_fn_mk] using hF₁
    · intro M hM
      refine ⟨e.symm M, ?_, e.apply_symm_apply M⟩
      have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
      have hM' : ∃ P ∈ irredSuppK M.1, P.natDegree = p := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hM
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, heq] using hM'
  rw [hcard_eq]
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P ∈ irredSuppK M.1, P.natDegree = p) ⊆
      (monicIrredFinsetK K p).biUnion (fun P => dvdFinsetK K d P) := by
    intro M hM
    obtain ⟨P, hP, hPd⟩ := (Finset.mem_filter.mp hM).2
    exact Finset.mem_biUnion.mpr ⟨P, mem_monicIrredFinsetK.mpr
      ⟨monic_of_mem_irredSuppK hP, hPd, irreducible_of_mem_irredSuppK hP⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M, ((mem_irredSuppK_iff M.2.1.ne_zero).mp hP).2.2⟩⟩
  have hnat : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P ∈ irredSuppK M.1, P.natDegree = p)).card ≤ Iq K p * qK K ^ (d - p) := by
    calc _ ≤ ∑ P ∈ monicIrredFinsetK K p, (dvdFinsetK K d P).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ _P ∈ monicIrredFinsetK K p, qK K ^ (d - p) :=
          Finset.sum_congr rfl (fun P hP => by
            obtain ⟨hPm, hPd, _⟩ := mem_monicIrredFinsetK.mp hP
            rw [card_monicDegK_dvd d hPm, hPd, ite_eq_left hpd])
      _ = Iq K p * qK K ^ (d - p) := by rw [Finset.sum_const, smul_eq_mul]; rfl
  have hIq : (p : ℝ) * (Iq K p : ℝ) ≤ (qK K : ℝ) ^ p := by exact_mod_cast Iq_upper_bound (K := K) hp1
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
  have hR : (((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P ∈ irredSuppK M.1, P.natDegree = p)).card : ℝ) ≤
      (Iq K p : ℝ) * (qK K : ℝ) ^ (d - p) := by exact_mod_cast hnat
  have hqeq : (qK K : ℝ) ^ d = (qK K : ℝ) ^ p * (qK K : ℝ) ^ (d - p) := by
    rw [← pow_add, Nat.add_sub_of_le hpd]
  have hppos : (0 : ℝ) < (p : ℝ) := by positivity
  calc _ ≤ (Iq K p : ℝ) * (qK K : ℝ) ^ (d - p) := hR
    _ ≤ ((qK K : ℝ) ^ p / (p : ℝ)) * (qK K : ℝ) ^ (d - p) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [le_div_iff₀ hppos]; linarith
    _ = 1 / (p : ℝ) * (qK K : ℝ) ^ d := by rw [hqeq]; ring

/-- Density of `F₁ ∈ MonicDegK K d` where `F₁ + v` has two distinct primes of degrees `p₁, p₂`:
`≤ 1 / (p₁ * p₂)`. -/
theorem card_monicDegK_exists_two_primes_deg_le {d p₁ p₂ : ℕ} {v : K[X]}
    (hv : v.natDegree < d) (hp1 : 1 ≤ p₁) (hp2 : 1 ≤ p₂) (hsum : p₁ + p₂ ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v), ∃ P₂ ∈ irredSuppK (F₁.1 + v),
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) /
      (qK K : ℝ) ^ d ≤ 1 / ((p₁ : ℝ) * (p₂ : ℝ)) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set e := monicDegShiftEquivK hv
  have hcard_eq : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v), ∃ P₂ ∈ irredSuppK (F₁.1 + v),
        P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card =
      ((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P₁ ∈ irredSuppK M.1, ∃ P₂ ∈ irredSuppK M.1,
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card := by
    refine Finset.card_bij (fun F₁ _ => e F₁) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro F₁ hF₁; simpa only [Finset.mem_filter, Finset.mem_univ, true_and, e, monicDegShiftEquivK, Equiv.coe_fn_mk] using hF₁
    · intro M hM
      refine ⟨e.symm M, ?_, e.apply_symm_apply M⟩
      have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
      have hM' : ∃ P₁ ∈ irredSuppK M.1, ∃ P₂ ∈ irredSuppK M.1,
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂ := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hM
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, heq] using hM'
  rw [hcard_eq]
  set Pairs := monicIrredFinsetK K p₁ ×ˢ monicIrredFinsetK K p₂
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P₁ ∈ irredSuppK M.1, ∃ P₂ ∈ irredSuppK M.1,
        P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂) ⊆
      Pairs.biUnion (fun pq => dvdFinsetK K d (pq.1 * pq.2)) := by
    intro M hM
    obtain ⟨P₁, hP₁, P₂, hP₂, hne, hd1, hd2⟩ := (Finset.mem_filter.mp hM).2
    have hPr1 := prime_of_mem_irredSuppK hP₁; have hPm1 := monic_of_mem_irredSuppK hP₁
    have hPr2 := prime_of_mem_irredSuppK hP₂; have hPm2 := monic_of_mem_irredSuppK hP₂
    have hcpr : IsCoprime P₁ P₂ := hPr1.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq hPm1 hPm2 hPr1 hPr2 hd))
    exact Finset.mem_biUnion.mpr ⟨(P₁, P₂), Finset.mem_product.mpr
      ⟨mem_monicIrredFinsetK.mpr ⟨hPm1, hd1, hPr1.irreducible⟩,
       mem_monicIrredFinsetK.mpr ⟨hPm2, hd2, hPr2.irreducible⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M, hcpr.mul_dvd
        ((mem_irredSuppK_iff M.2.1.ne_zero).mp hP₁).2.2
        ((mem_irredSuppK_iff M.2.1.ne_zero).mp hP₂).2.2⟩⟩
  have hnat : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P₁ ∈ irredSuppK M.1, ∃ P₂ ∈ irredSuppK M.1,
        P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card ≤
      Iq K p₁ * Iq K p₂ * qK K ^ (d - (p₁ + p₂)) := by
    calc _ ≤ ∑ pq ∈ Pairs, (dvdFinsetK K d (pq.1 * pq.2)).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ _pq ∈ Pairs, qK K ^ (d - (p₁ + p₂)) := Finset.sum_congr rfl (fun pq hpq => by
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpq
          obtain ⟨hmon1, hd1, _⟩ := mem_monicIrredFinsetK.mp h1
          obtain ⟨hmon2, hd2, _⟩ := mem_monicIrredFinsetK.mp h2
          rw [card_monicDegK_dvd d (hmon1.mul hmon2),
            Polynomial.natDegree_mul hmon1.ne_zero hmon2.ne_zero, hd1, hd2, ite_eq_left hsum])
      _ = Iq K p₁ * Iq K p₂ * qK K ^ (d - (p₁ + p₂)) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_product]; rfl
  have hI1 : (p₁ : ℝ) * (Iq K p₁ : ℝ) ≤ (qK K : ℝ) ^ p₁ := by exact_mod_cast Iq_upper_bound (K := K) hp1
  have hI2 : (p₂ : ℝ) * (Iq K p₂ : ℝ) ≤ (qK K : ℝ) ^ p₂ := by exact_mod_cast Iq_upper_bound (K := K) hp2
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
  have hR : (((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ P₁ ∈ irredSuppK M.1, ∃ P₂ ∈ irredSuppK M.1,
        P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) ≤
      (Iq K p₁ : ℝ) * (Iq K p₂ : ℝ) * (qK K : ℝ) ^ (d - (p₁ + p₂)) := by exact_mod_cast hnat
  have hqeq : (qK K : ℝ) ^ d = (qK K : ℝ) ^ p₁ * (qK K : ℝ) ^ p₂ * (qK K : ℝ) ^ (d - (p₁ + p₂)) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hsum]
  have hb1 : (Iq K p₁ : ℝ) ≤ (qK K : ℝ) ^ p₁ / (p₁ : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hb2 : (Iq K p₂ : ℝ) ≤ (qK K : ℝ) ^ p₂ / (p₂ : ℝ) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc _ ≤ (Iq K p₁ : ℝ) * (Iq K p₂ : ℝ) * (qK K : ℝ) ^ (d - (p₁ + p₂)) := hR
    _ ≤ ((qK K : ℝ) ^ p₁ / (p₁ : ℝ)) * ((qK K : ℝ) ^ p₂ / (p₂ : ℝ)) * (qK K : ℝ) ^ (d - (p₁ + p₂)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hb1 hb2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
    _ = 1 / ((p₁ : ℝ) * (p₂ : ℝ)) * (qK K : ℝ) ^ d := by rw [hqeq]; ring

/-- Regime 1 range density over `K[X]`: `#{F₁ ∈ MonicDegK K d : ∃ P ∣ F₁ + v, A ≤ deg P} / q^d ≤ (d+1-A)/A`. -/
theorem card_monicDegK_exists_prime_ge_le {d A : ℕ} {v : K[X]}
    (hv : v.natDegree < d) (hA1 : 1 ≤ A) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), A ≤ P.natDegree)).card : ℝ) /
      (qK K : ℝ) ^ d ≤ ((d + 1 - A : ℕ) : ℝ) / (A : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), A ≤ P.natDegree) ⊆
      (Finset.Icc A d).biUnion (fun p => (Finset.univ : Finset (MonicDegK K d)).filter
        (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = p)) := by
    intro F₁ hF₁
    obtain ⟨P, hP, hPA⟩ := (Finset.mem_filter.mp hF₁).2
    have hMdeg : (F₁.1 + v).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv), F₁.2.2]
    have hM0 : F₁.1 + v ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hMdeg; omega
    have hPd : P.natDegree ≤ d := hMdeg ▸ Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hM0).mp hP).2.2 hM0
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hPA, hPd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ F₁, ⟨P, hP, rfl⟩⟩⟩
  calc _ ≤ (∑ p ∈ Finset.Icc A d, (((Finset.univ : Finset (MonicDegK K d)).filter
            (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = p)).card : ℝ)) / (qK K : ℝ) ^ d := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ = ∑ p ∈ Finset.Icc A d, (((Finset.univ : Finset (MonicDegK K d)).filter
          (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), P.natDegree = p)).card : ℝ) / (qK K : ℝ) ^ d :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _p ∈ Finset.Icc A d, (1 : ℝ) / (A : ℝ) := Finset.sum_le_sum (fun p hp => by
        have hm := Finset.mem_Icc.mp hp
        refine (card_monicDegK_exists_prime_deg_le hv (by omega) hm.2).trans ?_
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm.1))
    _ = ((d + 1 - A : ℕ) : ℝ) / (A : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; ring

/-- Regime 4b-i density over `K[X]`: two distinct primes in `F₁ + v` both of deg `≥ A` with sum `≥ m_box`. -/
theorem card_monicDegK_two_primes_sum_ge_le {d A m_box : ℕ} {v : K[X]}
    (hv : v.natDegree < d) (hA1 : 1 ≤ A) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v), ∃ P₂ ∈ irredSuppK (F₁.1 + v),
          P₁ ≠ P₂ ∧ A ≤ P₁.natDegree ∧ A ≤ P₂.natDegree ∧
          m_box ≤ P₁.natDegree + P₂.natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      ((d + 1 - m_box : ℕ) : ℝ) * (d : ℝ) / (A : ℝ) ^ 2 := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set Idx := (Finset.Icc m_box d).biUnion (fun s =>
    ((Finset.Icc A d).filter (fun p₁ => A + p₁ ≤ s)).image (fun p₁ => (p₁, s - p₁)))
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v), ∃ P₂ ∈ irredSuppK (F₁.1 + v),
        P₁ ≠ P₂ ∧ A ≤ P₁.natDegree ∧ A ≤ P₂.natDegree ∧ m_box ≤ P₁.natDegree + P₂.natDegree) ⊆
      Idx.biUnion (fun pq => (Finset.univ : Finset (MonicDegK K d)).filter
        (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v), ∃ P₂ ∈ irredSuppK (F₁.1 + v),
          P₁ ≠ P₂ ∧ P₁.natDegree = pq.1 ∧ P₂.natDegree = pq.2)) := by
    intro F₁ hF₁
    obtain ⟨P₁, hP₁, P₂, hP₂, hne, hA1', hA2', hsum⟩ := (Finset.mem_filter.mp hF₁).2
    have hMdeg : (F₁.1 + v).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv), F₁.2.2]
    have hM0 : F₁.1 + v ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hMdeg; omega
    have hPr1 := prime_of_mem_irredSuppK hP₁; have hPm1 := monic_of_mem_irredSuppK hP₁
    have hPr2 := prime_of_mem_irredSuppK hP₂; have hPm2 := monic_of_mem_irredSuppK hP₂
    have hcpr : IsCoprime P₁ P₂ := hPr1.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (monic_prime_dvd_prime_eq hPm1 hPm2 hPr1 hPr2 hd))
    have hdvd12 : P₁ * P₂ ∣ F₁.1 + v := hcpr.mul_dvd ((mem_irredSuppK_iff hM0).mp hP₁).2.2 ((mem_irredSuppK_iff hM0).mp hP₂).2.2
    have hsum_le : P₁.natDegree + P₂.natDegree ≤ d := by
      have := Polynomial.natDegree_le_of_dvd hdvd12 hM0
      rwa [Polynomial.natDegree_mul hPr1.ne_zero hPr2.ne_zero, hMdeg] at this
    refine Finset.mem_biUnion.mpr ⟨(P₁.natDegree, P₂.natDegree), Finset.mem_biUnion.mpr
      ⟨P₁.natDegree + P₂.natDegree, Finset.mem_Icc.mpr ⟨hsum, hsum_le⟩,
       Finset.mem_image.mpr ⟨P₁.natDegree, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hA1', by omega⟩, by omega⟩,
         by simp⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ F₁, ⟨P₁, hP₁, P₂, hP₂, hne, rfl, rfl⟩⟩⟩
  have hterm : ∀ pq ∈ Idx, (((Finset.univ : Finset (MonicDegK K d)).filter
      (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v), ∃ P₂ ∈ irredSuppK (F₁.1 + v),
        P₁ ≠ P₂ ∧ P₁.natDegree = pq.1 ∧ P₂.natDegree = pq.2)).card : ℝ) / (qK K : ℝ) ^ d ≤
      1 / (A : ℝ) ^ 2 := by
    intro pq hpq
    obtain ⟨s, hs, hp₁⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨p₁, hp₁m, hpqeq⟩ := Finset.mem_image.mp hp₁
    have hsle := (Finset.mem_Icc.mp hs).2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁m).1).1
    have h2 := (Finset.mem_filter.mp hp₁m).2
    rw [← hpqeq]
    refine (card_monicDegK_exists_two_primes_deg_le hv (by omega) (by omega) (by omega)).trans ?_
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
  calc _ ≤ (∑ pq ∈ Idx, (((Finset.univ : Finset (MonicDegK K d)).filter
            (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v), ∃ P₂ ∈ irredSuppK (F₁.1 + v),
              P₁ ≠ P₂ ∧ P₁.natDegree = pq.1 ∧ P₂.natDegree = pq.2)).card : ℝ)) / (qK K : ℝ) ^ d := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ = ∑ pq ∈ Idx, (((Finset.univ : Finset (MonicDegK K d)).filter
          (fun F₁ => ∃ P₁ ∈ irredSuppK (F₁.1 + v), ∃ P₂ ∈ irredSuppK (F₁.1 + v),
            P₁ ≠ P₂ ∧ P₁.natDegree = pq.1 ∧ P₂.natDegree = pq.2)).card : ℝ) / (qK K : ℝ) ^ d :=
        Finset.sum_div _ _ _
    _ ≤ ∑ _pq ∈ Idx, (1 : ℝ) / (A : ℝ) ^ 2 := Finset.sum_le_sum hterm
    _ = (Idx.card : ℝ) / (A : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((d + 1 - m_box : ℕ) : ℝ) * (d : ℝ) / (A : ℝ) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        exact_mod_cast hIdx_card

/-! ## §2. Elementary Base-`q` Real & Asymptotic Threshold Inequalities -/

theorem vdc_root_le_sum_K {x A B : ℝ} {k : ℕ} (_hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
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
  exact le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (add_nonneg hu hv) (hpow.trans huv_ge)

/-- Convergent geometric sum `∑_{r=1}^N q^{-r / 2^k} ≤ (1 - q^{-1 / 2^k})⁻¹`. -/
theorem geom_sum_rpow_q_le (K : Type*) [Field K] [Fintype K] [CharP K 2] (k N : ℕ) :
    (∑ r ∈ Finset.Icc 1 N, (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ k : ℕ) : ℝ))) ≤
      (1 - (qK K : ℝ) ^ (-(1 : ℝ) / ((2 ^ k : ℕ) : ℝ)))⁻¹ := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  set ρ : ℝ := (qK K : ℝ) ^ (-(1 : ℝ) / ((2 ^ k : ℕ) : ℝ))
  have hρpos : 0 < ρ := by positivity
  have hρlt : ρ < 1 := by
    dsimp only [ρ]
    rw [neg_div, Real.rpow_neg hqpos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hqgt1 (by positivity))
  have hterm : ∀ r ∈ Finset.Icc 1 N, (qK K : ℝ) ^ (-(r : ℝ) / ((2 ^ k : ℕ) : ℝ)) = ρ ^ r := fun r _ => by
    dsimp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]; congr 1; ring
  rw [Finset.sum_congr rfl hterm]
  have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun r hr =>
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega)
  calc ∑ r ∈ Finset.Icc 1 N, ρ ^ r ≤ ∑ r ∈ Finset.range (N + 1), ρ ^ r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hρpos.le _)
    _ = (1 - ρ ^ (N + 1)) / (1 - ρ) := by
        rw [geom_sum_eq hρlt.ne, show ρ - 1 = -(1 - ρ) by ring, div_neg, ← neg_div, neg_sub]
    _ ≤ (1 - ρ)⁻¹ := by
        rw [← one_div, div_le_div_iff_of_pos_right (by linarith : 0 < 1 - ρ)]
        linarith [pow_nonneg hρpos.le (N + 1)]

/-- Elementary bound `∑_{j=1}^N j * q^{-j} ≤ 2` for every `q ≥ 2`. -/
theorem sum_k_q_pow_neg_le (K : Type*) [Field K] [Fintype K] [CharP K 2] (N : ℕ) :
    (∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (1 / (qK K : ℝ)) ^ j) ≤ 2 := by
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  have hle_half : (1 / (qK K : ℝ)) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) h2q
  have hind : ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j) =
      2 - ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring
  have hsub : Finset.Icc 1 N ⊆ Finset.range (N + 1) := fun j hj =>
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
  calc ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (1 / (qK K : ℝ)) ^ j
      ≤ ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hle_half j) (Nat.cast_nonneg _))
    _ ≤ ∑ j ∈ Finset.range (N + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2 - ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N := hind N
    _ ≤ 2 := by linarith [show (0 : ℝ) ≤ ((N : ℝ) + 2) * (1 / 2 : ℝ) ^ N by positivity]

private theorem log_le_four_rpow_quarter_K {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
  rw [Real.log_rpow hx] at h1; linarith

private theorem exists_pow_le_exp_linear_K (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (m : ℝ) ^ a ≤ Real.exp (c * (m : ℝ)) := by
  set M₀ : ℕ := max 1 (Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)))
  refine ⟨M₀, le_max_left _ _, fun m hm => ?_⟩
  have hexp : (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) (a + 1)
  have hm_ge : (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm_ge' : ((a + 1).factorial : ℝ) ≤ c ^ (a + 1) * (m : ℝ) := by
    rwa [div_le_iff₀ (pow_pos hc (a + 1)), mul_comm] at hm_ge
  have hle : (m : ℝ) ^ a ≤ (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((a + 1).factorial : ℝ)), mul_pow, pow_succ]
    calc (m : ℝ) ^ a * ((a + 1).factorial : ℝ)
        ≤ (m : ℝ) ^ a * (c ^ (a + 1) * (m : ℝ)) := mul_le_mul_of_nonneg_left hm_ge' (by positivity)
      _ = c ^ (a + 1) * ((m : ℝ) ^ a * (m : ℝ)) := by ring
  exact hle.trans hexp

/-- Explicit base-`q` Rankin Regime-0 threshold over any characteristic-2 finite field `K`. -/
theorem exists_rankin_regime0_threshold_K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (E₀ L : ℕ) (hE : 1 ≤ E₀) (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ m m_box : ℕ, M₀ ≤ m → m / 2 ≤ m_box →
      let j₀ := Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
      let D₀ := m_box / (12 * L)
      let α : ℝ := 1 / (2 * (E₀ : ℝ))
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) ≤ 1 / (m : ℝ) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  set c_lin : ℝ := Real.log (qK K : ℝ) / (192 * (E₀ : ℝ) * (L : ℝ))
  have hc_pos : 0 < c_lin := by positivity
  obtain ⟨M1, _, hpow1⟩ := exists_pow_le_exp_linear_K 1 hc_pos
  set Cq : ℝ := (qK K : ℝ) * (4 * (E₀ : ℝ) / Real.log (qK K : ℝ) + 1)
  have hCq_pos : 0 < Cq := by positivity
  set M2 : ℕ := Nat.ceil ((Cq / c_lin) ^ 4) + 100 * L + 100
  refine ⟨max M1 M2, by omega, fun m m_box hm hmb => ?_⟩
  intro j₀ D₀ α
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hα_pos : 0 < α := by positivity
  have hj0_le : (j₀ : ℝ) ≤ (4 * (E₀ : ℝ) / Real.log (qK K : ℝ) + 1) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have hlt : (j₀ : ℝ) < (E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hlog := log_le_four_rpow_quarter_K hm_pos
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ m)) (by norm_num)
    have hdiv : (E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) ≤
        (4 * (E₀ : ℝ) / Real.log (qK K : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlogq]
      nlinarith [show (0 : ℝ) ≤ (E₀ : ℝ) by positivity]
    nlinarith
  have hqαj0 : (qK K : ℝ) ^ (α * (j₀ : ℝ)) ≤ (qK K : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hlt : (j₀ : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hexp_le : α * (j₀ : ℝ) ≤ Real.log (m : ℝ) / (2 * Real.log (qK K : ℝ)) + 1 := by
      have h1 : α * ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1) =
          Real.log (m : ℝ) / (2 * Real.log (qK K : ℝ)) + α := by dsimp only [α]; field_simp
      have hα1 : α ≤ 1 := by
        dsimp only [α]; rw [div_le_one (by positivity)]
        have hE1 : (1 : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast hE
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hlt hα_pos.le]
    calc (qK K : ℝ) ^ (α * (j₀ : ℝ)) ≤ (qK K : ℝ) ^ (Real.log (m : ℝ) / (2 * Real.log (qK K : ℝ)) + 1) :=
          Real.rpow_le_rpow_of_exponent_le hqgt1.le hexp_le
      _ = (qK K : ℝ) * (qK K : ℝ) ^ (Real.log (m : ℝ) / (2 * Real.log (qK K : ℝ))) := by
          rw [Real.rpow_add hqpos, Real.rpow_one, mul_comm]
      _ = (qK K : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
          congr 1; rw [Real.rpow_def_of_pos hqpos, Real.rpow_def_of_pos hm_pos]
          congr 1; field_simp [hlogq.ne']
  have hprod_le : (j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ)) ≤ c_lin * (m : ℝ) := by
    have h34 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (3 / 4 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hm_c : Cq / c_lin ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h4 : (Cq / c_lin) ^ 4 ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil ((Cq / c_lin) ^ 4) ≤ m by omega))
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
    calc (j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))
        ≤ ((4 * (E₀ : ℝ) / Real.log (qK K : ℝ) + 1) * (m : ℝ) ^ (1 / 4 : ℝ)) * ((qK K : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hj0_le hqαj0 (by positivity) (by positivity)
      _ = Cq * (m : ℝ) ^ (3 / 4 : ℝ) := by dsimp only [Cq]; rw [← h34]; ring
      _ ≤ c_lin * (m : ℝ) := hCq_m
  have hD0_ge : 2 * c_lin * (m : ℝ) ≤ α * (D₀ : ℝ) * Real.log (qK K : ℝ) := by
    have hDnat : m ≤ 48 * L * D₀ := by
      have hdiv := Nat.div_add_mod m_box (12 * L)
      have hmod := Nat.mod_lt m_box (by positivity : 0 < 12 * L)
      have h24 : 24 * L ≤ m_box := by omega
      have hmul4 : 48 * L * (m_box / (12 * L)) = 4 * (12 * L * (m_box / (12 * L))) := by ring
      dsimp only [D₀]; omega
    have hDR : (m : ℝ) ≤ 48 * (L : ℝ) * (D₀ : ℝ) := by exact_mod_cast hDnat
    dsimp only [c_lin, α]
    rw [show 2 * (Real.log (qK K : ℝ) / (192 * (E₀ : ℝ) * (L : ℝ))) * (m : ℝ) =
      Real.log (qK K : ℝ) / (96 * (E₀ : ℝ) * (L : ℝ)) * (m : ℝ) by ring,
      show 1 / (2 * (E₀ : ℝ)) * (D₀ : ℝ) * Real.log (qK K : ℝ) =
      Real.log (qK K : ℝ) / (96 * (E₀ : ℝ) * (L : ℝ)) * (48 * (L : ℝ) * (D₀ : ℝ)) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left hDR (by positivity)
  have hcomb : (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) ≤
      Real.exp (-(c_lin * (m : ℝ))) := by
    rw [Real.rpow_def_of_pos hqpos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine hcomb.trans ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hm_pos (by simpa using hpow1 m (le_trans (le_max_left _ _) hm))

private theorem exists_large_m_poly_aux_K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L D_bad m m_box : ℕ} (hL : 1 ≤ L) (hmb : m / 2 ≤ m_box)
    (hm_lin : 500 + 48 * D_bad ≤ m)
    (hm_pow : Nat.ceil ((qK K : ℝ) ^ (12 * (6 * L + 4 + L))) ≤ m)
    (hm_j : Nat.ceil ((8 * (2 * L + 1 : ℝ) * (4 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ) / Real.log (qK K : ℝ) + 2)) ^ 2) ≤ m)
    (hm_h : Nat.ceil ((48 * (L : ℝ) * (4 * (4 / Real.log (qK K : ℝ) + 2))) ^ 2) ≤ m)
    (hm_j4 : Nat.ceil ((4 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ) / Real.log (qK K : ℝ) + 2) ^ 4) ≤ m) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    let j₀ := Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    let hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1)
    let D₀ := m_box / (12 * L)
    12 * (6 * L + 4 + L) ≤ j₀ ∧
    D_bad + L * hstar + L * D₀ ≤ m_box / 6 ∧
    (2 * L + 1) * j₀ ≤ m_box / 4 ∧
    ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by
  intro E₀ j₀ hstar D₀
  have hE1 : 1 ≤ E₀ := le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 _)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog_le : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_K hm_pos
  have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  set Cj : ℝ := 4 * (E₀ : ℝ) / Real.log (qK K : ℝ) + 2
  set Ch : ℝ := 4 * (4 / Real.log (qK K : ℝ) + 2)
  have hj0_up : (j₀ : ℝ) + 1 ≤ Cj * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (j₀ : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) ≤ (4 * (E₀ : ℝ) / Real.log (qK K : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlogq]; nlinarith [show (0 : ℝ) ≤ (E₀ : ℝ) by positivity]
    dsimp only [Cj]; nlinarith
  have hst_up : (hstar : ℝ) ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) ≤ Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : Real.log (m : ℝ) / Real.log (qK K : ℝ) ≤ (4 / Real.log (qK K : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlogq]; linarith
    dsimp only [hstar, Ch]; push_cast; nlinarith
  have hm12_eq : ((m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
  have hm34 : (m : ℝ) ^ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 4 : ℝ) + 1 / 2 ≤ 1)).trans_eq (Real.rpow_one _)
  have h1 : 12 * (6 * L + 4 + L) ≤ j₀ := by
    have hpow : (qK K : ℝ) ^ (12 * (6 * L + 4 + L)) ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_pow)
    have hlog_ge : ((12 * (6 * L + 4 + L) : ℕ) : ℝ) * Real.log (qK K : ℝ) ≤ Real.log (m : ℝ) := by
      have := Real.log_le_log (by positivity) hpow; rwa [Real.log_pow] at this
    have hdiv : ((12 * (6 * L + 4 + L) : ℕ) : ℝ) ≤ (E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) := by
      rw [le_div_iff₀ hlogq]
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

/-- Bundled explicit large-`m` threshold for Regimes 0–4 and even full-space assembly over `K[X]`. -/
theorem exists_large_m_params_K (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (L D_bad H_max : ℕ) (hL : 1 ≤ L) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    ∃ M₀ : ℕ, 100 * L + 100 + 4 * H_max + 12 * D_bad ≤ M₀ ∧
      ∀ m d m_box : ℕ, M₀ ≤ m → m / 2 ≤ m_box → m_box ≤ d + 1 → d ≤ m →
        let j₀ := Nat.ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
        let hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1)
        let D₀ := m_box / (12 * L)
        12 * (6 * L + 4 + L) ≤ j₀ ∧
        D_bad + L * hstar + L * D₀ ≤ m_box / 6 ∧
        (2 * L + 1) * j₀ ≤ m_box / 4 ∧
        (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 ∧
        (qK K : ℝ) ^ (-(1 / (2 * (E₀ : ℝ))) * (D₀ : ℝ)) *
          Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (E₀ : ℝ))) * (j₀ : ℝ))) ≤ 1 / (m : ℝ) ∧
        (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) ∧
        ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ) ∧
        (qK K : ℝ) ^ (-((m / (20 * L) : ℕ) : ℤ)) ≤ 1 / (m : ℝ) := by
  intro E₀
  have hE1 : 1 ≤ E₀ := le_trans (by decide : 1 ≤ 8) (Nat.le_add_left 8 _)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  obtain ⟨M_rk, _, h_rk⟩ := exists_rankin_regime0_threshold_K K E₀ L hE1 hL
  obtain ⟨M_exp1, _, h_exp1⟩ := exists_pow_le_exp_linear_K E₀ (c := Real.log (qK K : ℝ) / 30) (by positivity)
  obtain ⟨M_exp2, _, h_exp2⟩ := exists_pow_le_exp_linear_K 1 (c := Real.log (qK K : ℝ) / (24 * (L : ℝ))) (by positivity)
  set Cj : ℝ := 4 * (E₀ : ℝ) / Real.log (qK K : ℝ) + 2
  set Ch : ℝ := 4 * (4 / Real.log (qK K : ℝ) + 2)
  set M_poly : ℕ := max (Nat.ceil ((qK K : ℝ) ^ (12 * (6 * L + 4 + L))))
    (max (Nat.ceil ((8 * (2 * L + 1 : ℝ) * Cj) ^ 2))
      (max (Nat.ceil ((48 * (L : ℝ) * Ch) ^ 2)) (Nat.ceil (Cj ^ 4))))
  set M₀ : ℕ := max (100 * L + 500 + 4 * H_max + 48 * D_bad + 48 * L) (max M_rk (max M_exp1 (max M_exp2 M_poly)))
  refine ⟨M₀, by omega, fun m d m_box hm hmb _hmd _hdm => ?_⟩
  intro j₀ hstar D₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨h1, h2, h3, h8⟩ := exists_large_m_poly_aux_K K (D_bad := D_bad) hL hmb
    (by omega) (by omega)
    (by dsimp only [M₀, M_poly, Cj, E₀] at hm; omega)
    (by dsimp only [M₀, M_poly, Ch] at hm; omega)
    (by dsimp only [M₀, M_poly, Cj, E₀] at hm; omega)
  have h4 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos _) ?_
    have hce : (E₀ : ℝ) * Real.log (m : ℝ) ≤ (j₀ : ℝ) * Real.log (qK K : ℝ) := by
      have := Nat.le_ceil ((E₀ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ)); rwa [div_le_iff₀ hlogq] at this
    rw [← Real.exp_log (pow_pos hm_pos E₀), ← Real.exp_log (pow_pos hqpos j₀), Real.log_pow, Real.log_pow]
    exact Real.exp_le_exp.mpr hce
  have h5 : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [neg_div, Real.rpow_neg hqpos.le, one_div]
    refine inv_anti₀ (pow_pos hm_pos 2) ?_
    have hce : Real.log (m : ℝ) ≤ (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) * Real.log (qK K : ℝ) := by
      have := Nat.le_ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)); rwa [div_le_iff₀ hlogq] at this
    rw [← Real.exp_log (pow_pos hm_pos 2), Real.log_pow, Real.rpow_def_of_pos hqpos]
    refine Real.exp_le_exp.mpr ?_; dsimp only [hstar]; push_cast; nlinarith
  have h6 := h_rk m m_box (by omega) hmb
  have h7 : (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos _) ?_
    have he := h_exp1 m (by omega)
    have hR : (m : ℝ) / 30 ≤ ((m_box / 14 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 30)]; exact_mod_cast (by omega : m ≤ (m_box / 14) * 30)
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos hqpos _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      have hrew : Real.log (qK K : ℝ) / 30 * (m : ℝ) = ((m : ℝ) / 30) * Real.log (qK K : ℝ) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hR hlogq.le)
  have h9 : (qK K : ℝ) ^ (-((m / (20 * L) : ℕ) : ℤ)) ≤ 1 / (m : ℝ) := by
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
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 24 * (L : ℝ)), mul_comm]; exact_mod_cast hnat
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos hqpos _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      have : Real.log (qK K : ℝ) / (24 * (L : ℝ)) * (m : ℝ) = ((m : ℝ) / (24 * (L : ℝ))) * Real.log (qK K : ℝ) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hR hlogq.le)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## §3. Admissible Split & Shared Even/Odd VdC Bridge over `K[X]` -/

/-- An admissible coprime partition `(R, Bs, Qstar)` of the fibre moduli `F₁ + v` (`v ∈ fibreShiftsK h`). -/
structure AdmissibleSplitK {L : ℕ} (h : Fin L → K[X]) (F₁ : K[X]) (m_box j₀ : ℕ) where
  R : K[X]
  Bs : List K[X]
  Qstar : K[X]
  hRm : R.Monic
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : badShiftPolyK h ∣ R
  hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v) ∣ R
  hBs_mon : ∀ B ∈ Bs, B.Monic
  hBs_pw : Bs.Pairwise IsCoprime
  hBsR : ∀ B ∈ Bs, IsCoprime B R
  hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar
  hBs_deg : ∀ B ∈ Bs, B.natDegree + j₀ ≤ m_box
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQR : IsCoprime Qstar R
  hQdeg_ge : (m_box + 1) / 2 ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < m_box
  hQdeg1 : 1 ≤ Qstar.natDegree
  hQ_large : ∀ P ∈ irredSuppK Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ irredSuppK B, j₀ < P.natDegree
  hcover : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (F₁ + v)),
    P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
    ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))

/-- Abstract numeric VdC RHS associated to an `AdmissibleSplitK`. -/
noncomputable def splitVdCRhsK {L : ℕ} {h : Fin L → K[X]} {F₁ : K[X]}
    {m_box j₀ : ℕ} (S : AdmissibleSplitK h F₁ m_box j₀) : ℝ :=
  let t := S.Bs.length
  let k := 3 * t + 1
  let ω := (irredSuppK S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ irredSuppK (S.Bs[r.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))
  let diagT := (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (qK K : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

theorem subBox_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {F₁ : K[X]} (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : K[X] × K[X])
    (εof : K[X] → K[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) x₀, ∀ v ∈ fibreShiftsK h, ∀ u ∈ uShiftsAtK h v,
      muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcanK (F₁ + v) u x *
          ∏ P ∈ irredSuppK (sqfreePartK (F₁ + v)), chiMultiPK (F₁ + v) {u} P x)
    (S : AdmissibleSplitK h F₁ m_box j₀) :
    (|∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) x₀,
        ∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| : ℝ) ≤
      splitVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  obtain ⟨ε, fR, hε1, hfR1, hfR_per, hloc, hfac⟩ :=
    multi_fibre_crt_split_K hinj hM_pos εof hε_abs hsingle S.hbadR S.hsqfR
      S.hBs_mon S.hQmon S.hBs_pw S.hBsR S.hQR S.hBsQ S.hcover S.hsub
  let vOf : K[X] → K[X] := fun P =>
    if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))
    then Classical.choose hex else 0
  let Mof : K[X] → K[X] := fun P => F₁ + vOf P
  let Uof : K[X] → Finset K[X] := fun P => uShiftsAtK h (vOf P)
  have hBpm : S.Bs.prod.Monic := by
    have aux : ∀ l : List K[X], (∀ B ∈ l, B.Monic) → l.prod.Monic := fun l => by
      induction l with
      | nil => intro _; exact Polynomial.monic_one
      | cons B rest ih => intro hm; exact (hm B List.mem_cons_self).mul (ih (fun Q hQ => hm Q (List.mem_cons_of_mem B hQ)))
    exact aux S.Bs S.hBs_mon
  let data : FibreSplitDataK K := {
    α := α, β := β, hbal := hbal, x₀ := x₀, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar, fR := fR, compM := Mof, compU := Uof,
    hRm := S.hRm, hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := hfR1,
    hfR_inv := fun x t₁ t₂ => hfR_per x (S.R * t₁, S.R * t₂) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩,
    hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
    hQmon := S.hQmon, hQsqf := S.hQsqf,
    hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
    hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
    hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
    hQ_good := fun P hP => by
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
      exact ⟨h1, h2, S.hQ_large P hP, Finset.card_pos.mp h3, h4, h5⟩,
    hB_U := fun r P hP => by
      have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩
      exact (hloc P hPmem).2.2.2.1 }
  have hsum_abs : |∑ x ∈ subBoxK α β x₀,
      ∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| = |subBoxSumK data| := by
    have hprod_fin : ∀ x, (S.Bs.map (fun B => chiProdK Mof Uof B x)).prod =
        ∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x := fun x => by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp) (fun i _ _ => by simp)
    have hsum_eq : (∑ x ∈ subBoxK α β x₀,
        ∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) = ε * subBoxSumK data := by
      unfold subBoxSumK; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hfac x hx, hprod_fin x]; dsimp only [data]; ring
    rw [hsum_eq, abs_mul, hε1, one_mul]
  have hvdc := prop_multifibre_vdc_Fq data
  have hmBox : data.mBox = m_box := hαβ
  have hpow_le : ((|subBoxSumK data| : ℝ) / (qK K : ℝ) ^ m_box) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
    simpa [hmBox] using hvdc
  have hroot : (|subBoxSumK data| : ℝ) / (qK K : ℝ) ^ m_box ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
    have hle := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
    exact hle
  have hsum_absR : |∑ x ∈ subBoxK α β x₀,
      ∏ i : Fin L, (muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℝ)| =
      (|subBoxSumK data| : ℝ) := by exact_mod_cast hsum_abs
  rw [hsum_absR, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
  refine hroot.trans_eq ?_
  unfold splitVdCRhsK FibreSplitDataK.E_ind FibreSplitDataK.diagTerm FibreSplitDataK.divTerm
    FibreSplitDataK.stabTerm FibreSplitDataK.walshTerm FibreSplitDataK.maxBinInv
    FibreSplitDataK.omegaStar FibreSplitDataK.kSteps
  simp only [hmBox]; rfl

/-! ## §4. Large Primes, Small/Bad Modulus & Greedy Bin-Pack Split Builder -/

/-- Large non-bad simple primes across all shifted fibres `F₁ + v` (`v ∈ fibreShiftsK h`). -/
noncomputable def largePrimesK {L : ℕ} (h : Fin L → K[X]) (F₁ : K[X]) (j₀ : ℕ) : Finset K[X] :=
  (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h)))

/-- Absorbed small/bad/squarefull modulus `R(F₁)` over `K[X]`. -/
noncomputable def smallBadModK {L : ℕ} (h : Fin L → K[X]) (F₁ : K[X]) (j₀ : ℕ) : K[X] :=
  badShiftPolyK h *
    (∏ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v)) *
    (∏ P ∈ (fibreShiftsK h).biUnion (fun v =>
      (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P.natDegree ≤ j₀)), P)

private theorem sum_biUnion_nat_le_K {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

omit [Fintype K] [CharP K 2] in
theorem sqfreePartK_eq_prod_irredSuppK (F : K[X]) :
    sqfreePartK F = ∏ P ∈ irredSuppK (sqfreePartK F), P := by
  unfold sqfreePartK
  rw [irredSuppK_prod_monic_primes _ (fun P hP =>
    ⟨monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1,
     prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1⟩)]

omit [Fintype K] [CharP K 2] in
theorem squarefree_of_monic_prod_primes_K (T : Finset K[X])
    (hmon : ∀ P ∈ T, P.Monic) (hpr : ∀ P ∈ T, Prime P) : Squarefree (∏ P ∈ T, P) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ham := hmon a (Finset.mem_insert_self a S)
    have hapr := hpr a (Finset.mem_insert_self a S)
    have hSm : ∀ P ∈ S, P.Monic := fun P hP => hmon P (Finset.mem_insert_of_mem hP)
    have hSpr : ∀ P ∈ S, Prime P := fun P hP => hpr P (Finset.mem_insert_of_mem hP)
    have hcop : IsCoprime a (∏ P ∈ S, P) := IsCoprime.prod_right (fun Q hQ =>
      hapr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        ha (by rwa [monic_prime_dvd_prime_eq ham (hSm Q hQ) hapr (hSpr Q hQ) hd])))
    exact squarefree_mul_of_isCoprime hcop hapr.irreducible.squarefree (ih hSm hSpr)

omit [Fintype K] [CharP K 2] in
private theorem prime_dvd_finset_prod_K {ι : Type*} {s : Finset ι} {f : ι → K[X]} {P : K[X]}
    (hP : Prime P) (hdvd : P ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, P ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hP.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hP.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hPi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hPi⟩

theorem smallBadModK_props {L : ℕ} (h : Fin L → K[X]) {F₁ : K[X]} {j₀ hstar D₀ : ℕ}
    (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic)
    (hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁ + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₀ (F₁ + v)).natDegree ≤ D₀) :
    (smallBadModK h F₁ j₀).Monic ∧
    (smallBadModK h F₁ j₀).natDegree ≤ (badShiftPolyK h).natDegree + L * hstar + L * D₀ ∧
    badShiftPolyK h ∣ smallBadModK h F₁ j₀ ∧
    (∀ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v) ∣ smallBadModK h F₁ j₀) ∧
    (∀ P ∈ largePrimesK h F₁ j₀, IsCoprime P (smallBadModK h F₁ j₀)) := by
  set V := fibreShiftsK h
  set Usm := V.biUnion (fun v => (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P.natDegree ≤ j₀))
  have hsq_mon : ∀ v ∈ V, (sqfullPartK (F₁ + v)).Monic := fun v _ => sqfullPartK_monic _
  have hU_pr : ∀ P ∈ Usm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ Usm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hRmon : (smallBadModK h F₁ j₀).Monic :=
    ((badShiftPolyK_monic h).mul (Polynomial.monic_prod_of_monic V _ hsq_mon)).mul
      (Polynomial.monic_prod_of_monic Usm _ hU_mon)
  have hdeg_le : (smallBadModK h F₁ j₀).natDegree ≤ (badShiftPolyK h).natDegree + L * hstar + L * D₀ := by
    unfold smallBadModK
    have h1 : (∏ v ∈ V, sqfullPartK (F₁ + v)).natDegree ≤ L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic V _ hsq_mon]
      calc _ ≤ ∑ _v ∈ V, hstar := Finset.sum_le_sum (fun v hv => hsqf v hv)
        _ = V.card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    have h2 : (∏ P ∈ Usm, P).natDegree ≤ L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic Usm _ hU_mon]
      calc ∑ P ∈ Usm, P.natDegree
          ≤ ∑ v ∈ V, ∑ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P.natDegree ≤ j₀), P.natDegree :=
            sum_biUnion_nat_le_K V _ Polynomial.natDegree
        _ ≤ ∑ _v ∈ V, D₀ := Finset.sum_le_sum (fun v hv => by
            have hsm_deg : (j0SmoothSqfK j₀ (F₁ + v)).natDegree =
                ∑ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
              unfold j0SmoothSqfK
              exact Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
            rw [← hsm_deg]; exact hsm v hv)
        _ = V.card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * D₀ := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    calc (badShiftPolyK h * (∏ v ∈ V, sqfullPartK (F₁ + v)) * ∏ P ∈ Usm, P).natDegree
        ≤ (badShiftPolyK h * ∏ v ∈ V, sqfullPartK (F₁ + v)).natDegree + (∏ P ∈ Usm, P).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (badShiftPolyK h).natDegree + (∏ v ∈ V, sqfullPartK (F₁ + v)).natDegree + (∏ P ∈ Usm, P).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ _ := by omega
  have hcop : ∀ P ∈ largePrimesK h F₁ j₀, IsCoprime P (smallBadModK h F₁ j₀) := by
    intro P hP
    obtain ⟨v, hv, hPmem⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPsf, hPgt, hPnb⟩ := Finset.mem_filter.mp hPmem
    have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    unfold smallBadModK at hd
    rcases hPpr.dvd_or_dvd hd with h1 | h3
    · rcases hPpr.dvd_or_dvd h1 with hbad | hsq
      · exact hPnb hbad
      · obtain ⟨w, hw, hPw⟩ := prime_dvd_finset_prod_K hPpr hsq
        have hM0 := (hM_pos w hw).ne_zero
        have hPw2 : P ^ 2 ∣ F₁ + w := by
          unfold sqfullPartK at hPw
          obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_K hPpr hPw
          have hQf := Finset.mem_filter.mp hQm
          have hPQ1 : P ∣ Q := hPpr.dvd_of_dvd_pow hPQ
          have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
            hPpr (prime_of_mem_irredSuppK hQf.1) hPQ1
          subst heq
          exact (pow_dvd_iff_multK_le hPmon hPpr hM0 2).mpr hQf.2
        by_cases hvw : v = w
        · subst hvw
          have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
          have hm2 := (pow_dvd_iff_multK_le hPmon hPpr hM0 2).mp hPw2
          omega
        · have hPv : P ∣ F₁ + v := ((mem_irredSuppK_iff (hM_pos v hv).ne_zero).mp
            (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
          have hPw1 : P ∣ F₁ + w := dvd_trans ⟨P, sq P⟩ hPw2
          have hsum : v + w = (F₁ + v) + (F₁ + w) := by
            calc v + w = (F₁ + F₁) + (v + w) := by rw [add_self_polyK, zero_add]
              _ = (F₁ + v) + (F₁ + w) := by ring
          exact hPnb (dvd_trans (hsum ▸ dvd_add hPv hPw1) (dvd_badShiftPolyK_of_ne_fibre hv hw hvw))
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_K hPpr h3
      have hQdeg : Q.natDegree ≤ j₀ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  refine ⟨hRmon, hdeg_le, dvd_mul_of_dvd_left (dvd_mul_right _ _) _, fun v hv =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hv) _) _, hcop⟩

/-- Construct an `AdmissibleSplitK` from any target subset `T ⊆ largePrimesK h F₁ j₀` whose
complement elements all have `deg ≤ m_box - j₀`, using `greedyBinPackK (m_box - j₀)`. -/
noncomputable def buildSplitOfTargetK {L : ℕ} (h : Fin L → K[X]) {F₁ : K[X]}
    {m_box j₀ hstar D₀ : ℕ}
    (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic)
    (hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁ + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₀ (F₁ + v)).natDegree ≤ D₀)
    (hRcap : 2 * ((badShiftPolyK h).natDegree + L * hstar + L * D₀) + 2 ≤ m_box)
    {T : Finset K[X]} (hTsub : T ⊆ largePrimesK h F₁ j₀)
    (hTge : (m_box + 1) / 2 ≤ ∑ P ∈ T, P.natDegree) (hTlt : (∑ P ∈ T, P.natDegree) < m_box)
    (hT1 : 1 ≤ ∑ P ∈ T, P.natDegree)
    (hrest_cap : ∀ P ∈ largePrimesK h F₁ j₀ \ T, P.natDegree + j₀ ≤ m_box) :
    AdmissibleSplitK h F₁ m_box j₀ :=
  let R := smallBadModK h F₁ j₀
  let Ps := (largePrimesK h F₁ j₀ \ T).toList
  let Bs := greedyBinPackK (m_box - j₀) Ps
  let Qstar := ∏ P ∈ T, P
  have hRp := smallBadModK_props h hM_pos hsqf hsm
  have hLpr : ∀ P ∈ largePrimesK h F₁ j₀, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hLmon : ∀ P ∈ largePrimesK h F₁ j₀, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hPsmem : ∀ P ∈ Ps, P ∈ largePrimesK h F₁ j₀ \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hLpr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hLmon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hLmon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hLmon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hLmon P (hTsub hP), hLpr P (hTsub hP)⟩)
  have hQsqf : Squarefree Qstar :=
    squarefree_of_monic_prod_primes_K T (fun P hP => hLmon P (hTsub hP)) (fun P hP => hLpr P (hTsub hP))
  have hQR : IsCoprime Qstar R := IsCoprime.prod_left (fun P hP => hRp.2.2.2.2 P (hTsub hP))
  have hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar :=
    greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hLmon Q (hTsub hQ)) (hPs_pr P hP) (hLpr Q (hTsub hQ)) hd))))
  { R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRp.1,
    hRdeg := by have hRd : R.natDegree ≤ (badShiftPolyK h).natDegree + L * hstar + L * D₀ := hRp.2.1; omega,
    hbadR := hRp.2.2.1, hsqfR := hRp.2.2.2.1,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hRp.2.2.2.2 P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := hBsQ,
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by
        have := hrest_cap P (hPsmem P hP); omega) B hB
      have hj : j₀ ≤ m_box := by
        by_cases hemp : largePrimesK h F₁ j₀ \ T = ∅
        · have : Ps = [] := by simp [Ps, hemp]
          simp [Bs, this, greedyBinPackK] at hB
        · obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr hemp; have := hrest_cap P hP; omega
      omega,
    hQmon := hQmon, hQsqf := hQsqf, hQR := hQR,
    hQdeg_ge := by rw [hQdeg]; exact hTge, hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2.1,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2.1,
    hcover := fun v hv P hP => by
      by_cases h1 : P.natDegree ≤ j₀
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · by_cases h2 : P ∣ badShiftPolyK h
        · left; exact dvd_trans h2 hRp.2.2.1
        · have hPl : P ∈ largePrimesK h F₁ j₀ := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega, h2⟩⟩
          by_cases hPT : P ∈ T
          · right; right; exact Finset.dvd_prod_of_mem _ hPT
          · right; left; rw [greedyBinPackK_prod]
            exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩))
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hBpm : Bs.prod.Monic := by
        rw [greedyBinPackK_prod]
        have aux : ∀ l : List K[X], (∀ Q ∈ l, Q.Monic) → l.prod.Monic := fun l => by
          induction l with
          | nil => intro _; exact Polynomial.monic_one
          | cons Q rest ih => intro hm; exact (hm Q List.mem_cons_self).mul (ih (fun R hR => hm R (List.mem_cons_of_mem Q hR)))
        exact aux Ps hPs_mon
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      have hPl : P ∈ largePrimesK h F₁ j₀ := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPackK_prod] at hB
          have aux : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨R, hR, hPR⟩ := ih h2; exact ⟨R, List.mem_cons_of_mem Q hR, hPR⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [monic_prime_dvd_prime_eq hPmon (hPs_mon Q hQps) hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod_K hPpr hQ
          rw [monic_prime_dvd_prime_eq hPmon (hLmon Q (hTsub hQT)) hPpr (hLpr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }

/-! ## §5. Numeric VdC Upper Bound & Regime 0–2 + 4B-i Density Bounds over `K[X]` -/

private theorem splitVdCRhsK_tail_root_le {L m k : ℕ} (hL : 1 ≤ L) (hm1 : 1 ≤ m)
    (hk_le : k ≤ 6 * L + 1) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let A_tail := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) +
      Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)))
    A_tail ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ Ctail / (m : ℝ) := by
  intro E₀ Ctail A_tail
  have h2k_le : 2 ^ k ≤ 2 ^ (6 * L + 1) := Nat.pow_le_pow_right (by norm_num) hk_le
  have h4pow : 4 * 2 ^ (6 * L + 1) = 2 ^ (6 * L + 3) := by
    rw [show 6 * L + 3 = (6 * L + 1) + 2 by omega, pow_add]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_exp : (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 * (2 ^ k) : ℕ) : ℤ)) := by
    rw [show (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) = (m : ℝ) ^ (1 + -(E₀ : ℤ)) by
      rw [zpow_add₀ hm_pos.ne', zpow_one], ← Real.rpow_intCast, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1R (by
      have hle : 2 * 2 ^ k + 1 ≤ E₀ := by dsimp only [E₀]; omega
      have hleR : ((2 * 2 ^ k + 1 : ℕ) : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast hle
      push_cast at hleR ⊢; linarith)
  have hsq_m : Real.sqrt ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ≤ (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    refine (Real.sqrt_le_sqrt hm_exp).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have h1 : A_tail ≤ Ctail * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    have hsq_c : Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ)) ≤ 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 1 := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) := by
        have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast Nat.one_le_two_pow
        have h2' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        nlinarith
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
    have hpart1 : (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ≤
        (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
      refine mul_le_mul_of_nonneg_left (hm_exp.trans ?_) (by positivity)
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hm1R (by
        have hleR : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ k ≤ 2 * 2 ^ k)
        push_cast at hleR ⊢; linarith)
    have hpart2 : Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ≤
        (2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 1) * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
      rw [mul_assoc (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ)), Real.sqrt_mul (by positivity)]
      exact mul_le_mul hsq_c hsq_m (Real.sqrt_nonneg _) (by positivity)
    dsimp only [A_tail, Ctail]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) by positivity]
  have hC1 : 1 ≤ Ctail := by
    dsimp only [Ctail]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) by positivity]
  calc A_tail ^ (1 / ((2 ^ k : ℕ) : ℝ))
      ≤ (Ctail * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = Ctail ^ (1 / ((2 ^ k : ℕ) : ℝ)) * ((m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ Ctail * (1 / (m : ℝ)) := mul_le_mul
        ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
          (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _))
        (by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
          conv_rhs => rw [one_div, ← Real.rpow_neg_one]
          refine le_of_eq (congrArg ((m : ℝ) ^ ·) ?_); push_cast; field_simp)
        (by positivity) (by positivity)
    _ = Ctail / (m : ℝ) := by ring

private theorem splitVdCRhsK_inner_bounds_aux {L m m_box j₀ : ℕ} (hL : 1 ≤ L)
    {h : Fin L → K[X]} {F₁ : K[X]} (S : AdmissibleSplitK h F₁ m_box j₀)
    (ht : S.Bs.length ≤ 2 * L)
    (hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m)
    (hωm : (irredSuppK S.Qstar).card ≤ m)
    (hRgap : m_box / 14 ≤ m_box - 2 * S.R.natDegree)
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hgap : (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ))) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    let t := S.Bs.length
    let k := 3 * t + 1
    let r := m_box - S.Qstar.natDegree
    let ω := (irredSuppK S.Qstar).card
    (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) ∧
    (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
      (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
        ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) +
          (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
            (fun i => (qK K : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ)))) ≤
      (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ)) * (m : ℝ) ^ (-(E₀ : ℤ)) ∧
    (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) +
      ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) ≤
      (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ)) := by
  intro E₀ t k r ω
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hk_le : k ≤ 6 * L + 1 := by dsimp only [k, t]; omega
  have h2k_le : 2 ^ k ≤ 2 ^ (6 * L + 1) := Nat.pow_le_pow_right (by norm_num) hk_le
  refine ⟨?_, ?_, ?_⟩
  · have hsum_le : (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((L * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) := by
      calc _ ≤ ∑ i : Fin t, ∑ _P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := S.hB_large _ (List.getElem_mem i.2) P hP
              rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin t, (irredSuppK (S.Bs[i.1])).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((L * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (6 * L + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (((L * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le (Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  · have hmaxB_le : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
      have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
          (fun i => (qK K : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]; refine max_le ?_ ih
          have hBd := S.hBs_deg _ (List.getElem_mem a.2)
          have h1 : (qK K : ℝ) ^ (-(m_box - (S.Bs[a.1]).natDegree : ℤ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            have hsub : (-(↑m_box - ↑(S.Bs[a.1]).natDegree : ℤ)) = -((m_box - (S.Bs[a.1]).natDegree : ℕ) : ℤ) := by omega
            rw [hsub, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
          exact h1.trans hj0
      exact aux Finset.univ
    have hRterm : (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
      have hsub : (-(↑m_box - 2 * ↑S.R.natDegree : ℤ)) = -((m_box - 2 * S.R.natDegree : ℕ) : ℤ) := by
        have := S.hRdeg; omega
      have h1 : (qK K : ℝ) ^ (-((m_box - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) := by
        rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
      rw [hsub]; exact h1.trans hgap
    have hωR : (ω : ℝ) ≤ (m : ℝ) := by exact_mod_cast hωm
    have h2kR : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast h2k_le
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h1 : (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) :=
      mul_le_mul hωR hj0 (by positivity) (by positivity)
    have hfold_nn : (0 : ℝ) ≤ (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ))) := by
      have haux : ∀ s : Finset (Fin t), (0 : ℝ) ≤ s.fold max (0 : ℝ)
          (fun i => (qK K : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ))) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
      exact haux Finset.univ
    have h2 : (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
        ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) +
          (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
            (fun i => (qK K : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ)))) ≤
        (m : ℝ) * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (3 * (m : ℝ) ^ (-(E₀ : ℤ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hωR h2kR (by positivity) (by positivity)) (by positivity))
        (by linarith)
        (by linarith [hfold_nn, show (0 : ℝ) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) by positivity,
          show (0 : ℝ) ≤ (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) by positivity]) (by positivity)
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) := by
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast Nat.one_le_two_pow
      simpa only [one_mul] using mul_le_mul h2ge1 hL1 (by norm_num) (by positivity)
    have h1' : (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) ≤
        (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hge1
        (show (0 : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) by positivity)
    calc _ ≤ (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) +
            (m : ℝ) * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (3 * (m : ℝ) ^ (-(E₀ : ℤ))) := add_le_add h1 h2
      _ ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) +
            (m : ℝ) * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (3 * (m : ℝ) ^ (-(E₀ : ℤ))) := add_le_add h1' le_rfl
      _ = _ := by ring
  · have hsub : (-(↑m_box - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by have := S.hQdeg_lt; dsimp only [r]; omega
    rw [hsub, show (qK K : ℝ) ^ (-(r : ℤ)) + ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(r : ℤ)) =
      (1 + ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ)) by ring]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ (show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (L : ℝ) by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 1 ≤ 6 * L + 2 by omega)) (by positivity)) ω)) (by positivity)

/-- Numeric upper bound on `splitVdCRhsK S` separating the `m^{-1}` tail from `q^{-(m_box - deg Q_*)/2^{6L+2}}`. -/
theorem splitVdCRhsK_le_of_params {L m m_box j₀ : ℕ} (hL : 1 ≤ L) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {F₁ : K[X]} (S : AdmissibleSplitK h F₁ m_box j₀)
    (ht : S.Bs.length ≤ 2 * L)
    (hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m)
    (hωm : (irredSuppK S.Qstar).card ≤ m)
    (hRgap : m_box / 14 ≤ m_box - 2 * S.R.natDegree)
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hgap : (qK K : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ))) :
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let r := m_box - S.Qstar.natDegree
    let ω := (irredSuppK S.Qstar).card
    splitVdCRhsK S ≤ Ctail / (m : ℝ) +
      ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ))) ^
        (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) := by
  intro Ctail r ω
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set E₀ : ℕ := 2 ^ (6 * L + 3) + 8
  set t := S.Bs.length; set k := 3 * t + 1
  have hk_le : k ≤ 6 * L + 1 := by dsimp only [k, t]; omega
  obtain ⟨hE_le, hdiv_stab, hdiag_walsh⟩ := splitVdCRhsK_inner_bounds_aux hL S ht hsumB hωm hRgap hj0 hgap
  set A_tail := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) +
    Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)))
  set B_main := Real.sqrt ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ)))
  have hbase_nn : 0 ≤ (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) +
        (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))) :=
    add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _))))
      (Real.sqrt_nonneg _)
  have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by norm_num))
  have hrad_le : (splitVdCRhsK S) ^ (2 ^ k) ≤ A_tail + B_main := by
    unfold splitVdCRhsK
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, one_div_mul_cancel h2k_ne, Real.rpow_one]
    have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun a b ha hb => by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    have hsq_split : Real.sqrt ((qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) +
        (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))) ≤
        Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) + B_main :=
      (Real.sqrt_le_sqrt (by linarith)).trans (hsqrt_add _ _ (by positivity) (by positivity))
    linarith
  have hroot := vdc_root_le_sum_K (x := splitVdCRhsK S) (A := A_tail) (B := B_main) (k := k)
    (by unfold splitVdCRhsK; exact Real.rpow_nonneg hbase_nn _) (by positivity) (by positivity) hrad_le
  have hB_eq : B_main ^ (1 / ((2 ^ k : ℕ) : ℝ)) =
      ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (qK K : ℝ) ^ (-(r : ℤ))) ^
        (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ)) := by
    dsimp only [B_main]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; dsimp only [k]; rw [pow_succ]; push_cast; ring
  have hA_le := splitVdCRhsK_tail_root_le hL hm1 hk_le
  linarith

theorem greedyBinPackK_largePrimes_bounds {L m d m_box K_eff j₀ : ℕ}
    (hL : 1 ≤ L) (hKm : 20 * L * K_eff ≤ m) (hmb : m / 2 ≤ m_box)
    (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff) (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (h : Fin L → K[X]) (F₁ : MonicDegK K d)
    (hM_mon : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d)
    (T : Finset K[X]) :
    (greedyBinPackK (m_box - j₀) (largePrimesK h F₁.1 j₀ \ T).toList).length ≤ 2 * L ∧
    (∑ r : Fin (greedyBinPackK (m_box - j₀) (largePrimesK h F₁.1 j₀ \ T).toList).length,
      (irredSuppK ((greedyBinPackK (m_box - j₀) (largePrimesK h F₁.1 j₀ \ T).toList)[r.1])).card) ≤
      L * m := by
  set V := fibreShiftsK h
  set Ps := (largePrimesK h F₁.1 j₀ \ T).toList
  have hLmon : ∀ P ∈ largePrimesK h F₁.1 j₀, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP =>
    hLmon P (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1
  have hdeg_sum : (Ps.map Polynomial.natDegree).sum ≤ L * d := by
    have h1 : (Ps.map Polynomial.natDegree).sum = ∑ P ∈ largePrimesK h F₁.1 j₀ \ T, P.natDegree := by
      rw [Finset.sum_eq_multiset_sum]; dsimp only [Ps]
      rw [← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    rw [h1]
    calc ∑ P ∈ largePrimesK h F₁.1 j₀ \ T, P.natDegree
        ≤ ∑ P ∈ largePrimesK h F₁.1 j₀, P.natDegree := Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ ≤ ∑ v ∈ V, ∑ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter
            (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h)), P.natDegree :=
          sum_biUnion_nat_le_K V _ Polynomial.natDegree
      _ ≤ ∑ _v ∈ V, d := Finset.sum_le_sum (fun v hv => by
          set Ssf := irredSuppK (sqfreePartK (F₁.1 + v))
          have hsf_deg : (∑ P ∈ Ssf, P.natDegree) ≤ d := by
            have hprod_deg : (∏ P ∈ Ssf, P).natDegree = ∑ P ∈ Ssf, P.natDegree :=
              Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
            have hdvd : (∏ P ∈ Ssf, P) ∣ F₁.1 + v := by
              rw [← sqfreePartK_eq_prod_irredSuppK (F₁.1 + v)]
              conv_rhs => rw [monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v hv).1]
              exact dvd_mul_right _ _
            rw [← hprod_deg, ← (hM_mon v hv).2]; exact Polynomial.natDegree_le_of_dvd hdvd (hM_mon v hv).1.ne_zero
          exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsf_deg)
      _ = V.card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * d := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
  have hlen : (greedyBinPackK (m_box - j₀) Ps).length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_s hL hPs_mon (by
      have hd_le : d ≤ m_box + 2 * K_eff := by omega
      have h2mb : m ≤ 2 * m_box + 1 := by omega
      have h4mb : 4 * (m_box / 4) ≤ m_box := by omega
      have hmb_j0 : j₀ ≤ m_box := by nlinarith
      have hLd : 2 * (L * d) ≤ 2 * L * m_box + 4 * L * K_eff := by nlinarith
      have hsub : (2 * L + 1) * (m_box - j₀ + 1) + (2 * L + 1) * j₀ = (2 * L + 1) * (m_box + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h3 : 2 * (L * d) < (2 * L + 1) * (m_box - j₀ + 1) := by nlinarith
      omega)
  have hcard : (∑ r : Fin (greedyBinPackK (m_box - j₀) Ps).length,
      (irredSuppK ((greedyBinPackK (m_box - j₀) Ps)[r.1])).card) ≤ L * m := by
    have hstep : ∀ i : Fin (greedyBinPackK (m_box - j₀) Ps).length,
        (irredSuppK ((greedyBinPackK (m_box - j₀) Ps)[i.1])).card ≤
          ((greedyBinPackK (m_box - j₀) Ps)[i.1]).natDegree := fun i => by
      have hBm := greedyBinPackK_monic hPs_mon _ (List.getElem_mem i.2)
      have hprod_dvd : (∏ P ∈ irredSuppK ((greedyBinPackK (m_box - j₀) Ps)[i.1]), P) ∣
          (greedyBinPackK (m_box - j₀) Ps)[i.1] := by
        rw [prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
          (fun _ hP => prime_of_mem_irredSuppK hP)]
        intro P hP; exact ((mem_irredSuppK_iff hBm.ne_zero).mp hP).2.2
      have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hBm.ne_zero
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hle
      have hcard_le : (irredSuppK ((greedyBinPackK (m_box - j₀) Ps)[i.1])).card ≤
          ∑ P ∈ irredSuppK ((greedyBinPackK (m_box - j₀) Ps)[i.1]), P.natDegree := by
        calc (irredSuppK ((greedyBinPackK (m_box - j₀) Ps)[i.1])).card
            = ∑ _P ∈ irredSuppK ((greedyBinPackK (m_box - j₀) Ps)[i.1]), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
      exact hcard_le.trans hle
    calc _ ≤ ∑ i : Fin (greedyBinPackK (m_box - j₀) Ps).length, ((greedyBinPackK (m_box - j₀) Ps)[i.1]).natDegree :=
          Finset.sum_le_sum (fun i _ => hstep i)
      _ = ((greedyBinPackK (m_box - j₀) Ps).map Polynomial.natDegree).sum := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp) (fun i _ _ => by simp)
      _ = (Ps.map Polynomial.natDegree).sum := greedyBinPackK_deg_sum hPs_mon
      _ ≤ L * m := hdeg_sum.trans (Nat.mul_le_mul_left L hdm)
  exact ⟨hlen, hcard⟩

private theorem regime2_union_density_aux_K {L m d m_box K_eff j₀ : ℕ}
    (hL : 1 ≤ L) (hK1 : 1 ≤ K_eff) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4) (hj0_sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ))
    {h : Fin L → K[X]} (hv_lt_d : ∀ v ∈ fibreShiftsK h, v.natDegree < d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    let V := fibreShiftsK h
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      256 * Real.exp 3 * (qK K : ℝ) ^ ((p.1 + p.2).natDegree + 1) *
        (qK K : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSqK (p.1 + p.2)
    (((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
        ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
          (∃ P₁ ∈ irredSuppK (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))).card : ℝ) / (qK K : ℝ) ^ d ≤
      2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  intro V Creg2
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hK1R : (1 : ℝ) ≤ (K_eff : ℝ) := by exact_mod_cast hK1
  set Bcap := d - m_box + j₀
  have hK20 : 20 * K_eff ≤ m := by nlinarith
  have h3j0 : 3 * j₀ ≤ m_box / 4 := by nlinarith
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
      ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ irredSuppK (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree)) ⊆
      ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
        (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
          (∃ P₁ ∈ irredSuppK (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ irredSuppK (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))) := fun F₁ hF₁ => by
    obtain ⟨v₁, hv₁, v₂, hv₂, hne, ⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩ := (Finset.mem_filter.mp hF₁).2
    refine Finset.mem_biUnion.mpr ⟨(v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ F₁,
        ⟨⟨P₁, hP₁, by dsimp only [Bcap]; omega⟩, ⟨P₂, hP₂, by dsimp only [Bcap]; omega⟩⟩⟩⟩
  have hden_pos : (0 : ℝ) < (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) := by positivity
  have hfrac : ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2 ≤ 2560 * (K_eff : ℝ) / (m : ℝ) := by
    have hden : (m : ℝ) / 16 ≤ (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
      exact_mod_cast (by dsimp only [Bcap]; omega : m ≤ ((d - 2 * Bcap) / 4 + 1) * 16)
    have hnum : ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ 10 * (m : ℝ) * (K_eff : ℝ) := by
      have h1 : ((Bcap + 1 : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) + ((j₀ : ℝ) + 1) := by
        exact_mod_cast (by dsimp only [Bcap]; omega : Bcap + 1 ≤ 2 * K_eff + (j₀ + 1))
      have hKmR : (K_eff : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : K_eff ≤ m)
      have hsq_add : (2 * (K_eff : ℝ) + ((j₀ : ℝ) + 1)) ^ 2 ≤ 8 * (K_eff : ℝ) ^ 2 + 2 * ((j₀ : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg (2 * (K_eff : ℝ) - ((j₀ : ℝ) + 1))]
      have h1sq : ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (K_eff : ℝ) + ((j₀ : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [hj0_sq, hK1R, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
    have hden_sq : (m : ℝ) ^ 2 / 256 ≤ (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hden 2; linarith
    rw [div_le_div_iff₀ (pow_pos hden_pos 2) hm_pos]; nlinarith [show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
  calc _ ≤ (∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
            (∃ P₁ ∈ irredSuppK (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
            (∃ P₂ ∈ irredSuppK (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ)) / (qK K : ℝ) ^ d := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ = ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
            (∃ P₁ ∈ irredSuppK (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
            (∃ P₂ ∈ irredSuppK (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ) / (qK K : ℝ) ^ d :=
        Finset.sum_div _ _ _
    _ ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (256 * Real.exp 3 * (qK K : ℝ) ^ ((p.1 + p.2).natDegree + 1) *
            (qK K : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSqK (p.1 + p.2)) * (2560 * (K_eff : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum (fun p hp => by
          have hpm := Finset.mem_filter.mp hp; have hpp := Finset.mem_product.mp hpm.1
          refine (regime2_density_bound_K hpm.2 (hv_lt_d p.1 hpp.1) (hv_lt_d p.2 hpp.2) (Bcap := Bcap)
            (by dsimp only [Bcap]; omega)).trans ?_
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfrac (by have := eulerFacSqK_nonneg (p.1 + p.2); positivity))
    _ = 2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) := by rw [← Finset.sum_mul]; dsimp only [Creg2]; ring

theorem regime012_4bi_density_bounds_K {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    (hL : 1 ≤ L) (hK1 : 1 ≤ K_eff) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4) (hj0_sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ))
    (hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk0 : (qK K : ℝ) ^ (-(1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) * (D₀ : ℝ)) *
      Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    {h : Fin L → K[X]} (hv_lt_d : ∀ v ∈ fibreShiftsK h, v.natDegree < d)
    {v₀ : K[X]} (hv₀ : v₀ ∈ fibreShiftsK h) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    let V := fibreShiftsK h
    let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      256 * Real.exp 3 * (qK K : ℝ) ^ ((p.1 + p.2).natDegree + 1) *
        (qK K : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSqK (p.1 + p.2)
    (((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
        ∃ v ∈ V, hstar < (sqfullPartK (F₁.1 + v)).natDegree ∨
          D₀ < (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤ (L : ℝ) * (Csqf + 1) / (m : ℝ) ∧
    (((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
        ∃ v ∈ V, ∃ P ∈ irredSuppK (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) ∧
    (((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
        ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
          (∃ P₁ ∈ irredSuppK (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))).card : ℝ) / (qK K : ℝ) ^ d ≤
      2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) ∧
    (((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
        ∃ P₁ ∈ irredSuppK (F₁.1 + v₀), ∃ P₂ ∈ irredSuppK (F₁.1 + v₀),
          P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
            m_box ≤ P₁.natDegree + P₂.natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      72 * (K_eff : ℝ) / (m : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  intro V Csqf Creg2
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmb_pos : (0 : ℝ) < (m_box : ℝ) := by exact_mod_cast (by omega : 0 < m_box)
  have hmb3_pos : (0 : ℝ) < ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box / 3)
  refine ⟨?_, ?_, regime2_union_density_aux_K hL hK1 hm100 hKm hmb hmd hdm hgap hj0_cap hj0_sq hv_lt_d, ?_⟩
  · have hcov : (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
        ∃ v ∈ V, hstar < (sqfullPartK (F₁.1 + v)).natDegree ∨ D₀ < (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree) ⊆
        V.biUnion (fun v =>
          ((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ => hstar < (sqfullPartK (F₁.1 + v)).natDegree)) ∪
          ((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ => D₀ < (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree))) := fun F₁ hF₁ => by
      obtain ⟨v, hv, h1 | h2⟩ := (Finset.mem_filter.mp hF₁).2
      · exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)⟩
    have hper : ∀ v ∈ V, ((((Finset.univ : Finset (MonicDegK K d)).filter
          (fun F₁ => hstar < (sqfullPartK (F₁.1 + v)).natDegree)).card : ℝ) +
        (((Finset.univ : Finset (MonicDegK K d)).filter
          (fun F₁ => D₀ < (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree)).card : ℝ)) / (qK K : ℝ) ^ d ≤ (Csqf + 1) / (m : ℝ) := fun v hv => by
      set e := monicDegShiftEquivK (hv_lt_d v hv)
      have hsh : ∀ (P : K[X] → Prop) [DecidablePred P],
          ((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ => P (F₁.1 + v))).card =
          ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P M.1)).card := fun P _ =>
        Finset.card_bij (fun F₁ _ => e F₁) (fun F₁ hF₁ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF₁).2⟩)
          (fun _ _ _ _ h' => e.injective h') (fun M hM => ⟨e.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
            rw [heq]; exact (Finset.mem_filter.mp hM).2⟩, e.apply_symm_apply M⟩)
      rw [add_div, hsh (fun M => hstar < (sqfullPartK M).natDegree),
        hsh (fun M => D₀ < (j0SmoothSqfK j₀ M).natDegree)]
      have h1 := (sqfull_monicDegK_tail (K := K) d hstar).trans (mul_le_mul_of_nonneg_left hqhst (sq_nonneg _))
      have h2 := (rankin_j0_smooth_tail_K (K := K) d j₀ D₀
        (α := 1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) (by positivity)).trans hrk0
      have h1' : Csqf * (1 / (m : ℝ) ^ 2) ≤ Csqf / (m : ℝ) := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [show Csqf / (m : ℝ) = Csqf * (1 / (m : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hm_pos (show (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith)) (sq_nonneg _)
      dsimp only [Csqf] at h1' ⊢; rw [add_div]; linarith
    calc _ ≤ ∑ v ∈ V, ((((Finset.univ : Finset (MonicDegK K d)).filter
            (fun F₁ => hstar < (sqfullPartK (F₁.1 + v)).natDegree)).card : ℝ) +
          (((Finset.univ : Finset (MonicDegK K d)).filter
            (fun F₁ => D₀ < (j0SmoothSqfK j₀ (F₁.1 + v)).natDegree)).card : ℝ)) / (qK K : ℝ) ^ d := by
          rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hcov).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_union_le _ _)))
      _ ≤ (V.card : ℝ) * ((Csqf + 1) / (m : ℝ)) := (Finset.sum_le_sum hper).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (L : ℝ) * (Csqf + 1) / (m : ℝ) := by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShiftsK_card_le h) (by positivity)
  · have hcov : (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
        ∃ v ∈ V, ∃ P ∈ irredSuppK (F₁.1 + v), m_box ≤ P.natDegree) ⊆
        V.biUnion (fun v => (Finset.univ : Finset (MonicDegK K d)).filter
          (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), m_box ≤ P.natDegree)) := fun F₁ hF₁ => by
      obtain ⟨v, hv, P, hP, hPm⟩ := (Finset.mem_filter.mp hF₁).2
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ F₁, ⟨P, hP, hPm⟩⟩⟩
    calc _ ≤ (∑ v ∈ V, (((Finset.univ : Finset (MonicDegK K d)).filter
            (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ)) / (qK K : ℝ) ^ d := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ v ∈ V, (((Finset.univ : Finset (MonicDegK K d)).filter
            (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) / (qK K : ℝ) ^ d :=
          Finset.sum_div _ _ _
      _ ≤ (V.card : ℝ) * (6 * (K_eff : ℝ) / (m : ℝ)) := by
          have hper1 : ∀ v ∈ V, (((Finset.univ : Finset (MonicDegK K d)).filter
              (fun F₁ => ∃ P ∈ irredSuppK (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
              6 * (K_eff : ℝ) / (m : ℝ) := fun v hv =>
            (card_monicDegK_exists_prime_ge_le (hv_lt_d v hv) (by omega)).trans (by
              rw [div_le_div_iff₀ hmb_pos hm_pos]
              have h1 : ((d + 1 - m_box : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) := by exact_mod_cast hgap
              have h2 : (m : ℝ) ≤ 3 * (m_box : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * m_box)
              nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity])
          exact (Finset.sum_le_sum hper1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) := by
          rw [show 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) = (L : ℝ) * (6 * (K_eff : ℝ) / (m : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShiftsK_card_le h) (by positivity)
  · refine (card_monicDegK_two_primes_sum_ge_le (hv_lt_d v₀ hv₀) (by omega)).trans ?_
    rw [div_le_div_iff₀ (pow_pos hmb3_pos 2) hm_pos]
    have hK20 : 20 * K_eff ≤ m := by nlinarith
    have h1 : ((d + 1 - m_box : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) := by exact_mod_cast hgap
    have h5d : 5 * (d : ℝ) ≤ 6 * (m_box : ℝ) := by exact_mod_cast (by omega : 5 * d ≤ 6 * m_box)
    have h5m : 5 * (m : ℝ) ≤ 11 * (m_box : ℝ) := by exact_mod_cast (by omega : 5 * m ≤ 11 * m_box)
    have h3mb : 3 * (m_box : ℝ) ≤ 10 * ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * m_box ≤ 10 * (m_box / 3))
    have hdm_prod : 25 * ((d : ℝ) * (m : ℝ)) ≤ 66 * (m_box : ℝ) ^ 2 := by nlinarith
    have hmb_sq : 9 * (m_box : ℝ) ^ 2 ≤ 100 * ((m_box / 3 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hdm_le : (d : ℝ) * (m : ℝ) ≤ 36 * ((m_box / 3 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (m : ℝ) by positivity, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]

end Char2Chowla.Part27b2CS
