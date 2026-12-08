/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25a1AffineFibreSlicing
import Char2Chowla.Part24b2CompleteChar2Chowla

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25a2A: Short-Interval Prime, Two-Prime, and Regime 0/1/2/4b-i Densities

Provides all modular density bounds on `shortInterval Bstar H1` needed by both
`Part25a2IsotropicShortInterval` (`θ_0 = 1`) and `Part25a3AnisotropicThreeFourths` (`θ = 3/4 + ε`).
Every declaration is `≤ 135` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25a2A

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B1
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part25a1
open scoped Classical

/-! ## §1. Basic Monicity & Quotient-Irreducible Sieve Bound -/

theorem shortInterval_monic_deg {Bstar F₁ v : (ZMod 2)[X]} {m H1 : ℕ}
    (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m) (hv : v.natDegree < m)
    (hF₁ : F₁ ∈ shortInterval Bstar H1) :
    (F₁ + v).Monic ∧ (F₁ + v).natDegree = m := by
  have hFB : F₁ + Bstar ∈ Polynomial.degreeLT (ZMod 2) H1 := mem_shortInterval_iff.mp hF₁
  have hlt1 : (F₁ + Bstar).natDegree < m := by
    by_cases h0 : F₁ + Bstar = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have := Polynomial.mem_degreeLT.mp hFB; rw [Polynomial.degree_eq_natDegree h0] at this
      have : (F₁ + Bstar).natDegree < H1 := WithBot.coe_lt_coe.mp this
      omega
  have hdiff : ((F₁ + Bstar) + v).natDegree < m :=
    (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hlt1 hv)
  have hrew : F₁ + v = Bstar + ((F₁ + Bstar) + v) := by
    calc F₁ + v = F₁ + v + (Bstar + Bstar) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      _ = Bstar + ((F₁ + Bstar) + v) := by ring
  rw [hrew]
  have hlt_deg : ((F₁ + Bstar) + v).degree < Bstar.degree := by
    rw [Polynomial.degree_eq_natDegree hBm.ne_zero, hBd]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdiff)
  exact ⟨hBm.add_of_left hlt_deg,
    by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hBd]; exact hdiff), hBd]⟩

theorem card_shortInterval_div_irred_le {Bstar v D : (ZMod 2)[X]} {H1 z : ℕ}
    (hDm : D.Monic) (hDH1 : D.natDegree ≤ H1) (hz : 1 ≤ z) (hzN : 2 * z ≤ H1 - D.natDegree) :
    (((shortInterval Bstar H1).filter (fun F₁ => D ∣ (F₁ + v) ∧
      Irreducible ((F₁ + v) /ₘ D) ∧ z < ((F₁ + v) /ₘ D).natDegree)).card : ℝ) ≤
      (2 : ℝ) ^ (H1 - D.natDegree) / ((z + 1 : ℕ) : ℝ) := by
  set r := (Bstar + v) %ₘ D
  set P₀ := (Bstar + v + r) /ₘ D
  have hr_mem : r ∈ Polynomial.degreeLT (ZMod 2) H1 := by
    rw [Polynomial.mem_degreeLT]; by_cases hD1 : D = 1
    · rw [show r = 0 by simp [r, hD1], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr
        (lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt _ hDm hD1) hDH1))
  have hDP₀ : D * P₀ = Bstar + v + r := by
    have hdiv := Polynomial.modByMonic_add_div (Bstar + v) D
    have hadd : Bstar + v + r = D * ((Bstar + v) /ₘ D) := by
      calc Bstar + v + r = (r + D * ((Bstar + v) /ₘ D)) + r := by conv_lhs => rw [← hdiv]
        _ = D * ((Bstar + v) /ₘ D) + (r + r) := by ring
        _ = D * ((Bstar + v) /ₘ D) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    dsimp only [P₀]; rw [hadd, Polynomial.mul_divByMonic_cancel_left _ hDm]
  have hinj : ((shortInterval Bstar H1).filter (fun F₁ => D ∣ (F₁ + v) ∧
      Irreducible ((F₁ + v) /ₘ D) ∧ z < ((F₁ + v) /ₘ D).natDegree)).card ≤
      ((shortInterval P₀ (H1 - D.natDegree)).filter (fun P => Irreducible P ∧ z < P.natDegree)).card := by
    refine Finset.card_le_card_of_injOn (fun F₁ => (F₁ + v) /ₘ D) (fun F₁ hF₁ => ?_) (fun F₁ h1 F₂ h2 heq => ?_)
    · have hm := Finset.mem_filter.mp hF₁
      have hDF : D * ((F₁ + v) /ₘ D) = F₁ + v := by
        obtain ⟨q, hq⟩ := hm.2.1; rw [hq, Polynomial.mul_divByMonic_cancel_left _ hDm]
      have hdiff_eq : D * ((F₁ + v) /ₘ D + P₀) = (F₁ + Bstar) + r := by
        rw [mul_add, hDF, hDP₀]
        calc F₁ + v + (Bstar + v + r) = (F₁ + Bstar) + r + (v + v) := by ring
          _ = (F₁ + Bstar) + r := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      have hmem_s : (F₁ + v) /ₘ D + P₀ ∈ Polynomial.degreeLT (ZMod 2) (H1 - D.natDegree) := by
        rw [Polynomial.mem_degreeLT]; by_cases h0 : (F₁ + v) /ₘ D + P₀ = 0
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hDlt : D * ((F₁ + v) /ₘ D + P₀) ∈ Polynomial.degreeLT (ZMod 2) H1 :=
            hdiff_eq ▸ add_mem (mem_shortInterval_iff.mp hm.1) hr_mem
          have hlt := Polynomial.mem_degreeLT.mp hDlt
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hDm.ne_zero h0),
            Polynomial.natDegree_mul hDm.ne_zero h0] at hlt
          have hnat : D.natDegree + ((F₁ + v) /ₘ D + P₀).natDegree < H1 := WithBot.coe_lt_coe.mp hlt
          have hsub : ((F₁ + v) /ₘ D + P₀).natDegree < H1 - D.natDegree := by omega
          rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hsub
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨mem_shortInterval_iff.mpr hmem_s, hm.2.2⟩)
    · have h1m := Finset.mem_filter.mp h1; have h2m := Finset.mem_filter.mp h2
      obtain ⟨q₁, hq₁⟩ := h1m.2.1; obtain ⟨q₂, hq₂⟩ := h2m.2.1
      dsimp only at heq
      rw [hq₁, hq₂, Polynomial.mul_divByMonic_cancel_left _ hDm, Polynomial.mul_divByMonic_cancel_left _ hDm] at heq
      exact add_right_cancel (hq₁.trans (by rw [heq, ← hq₂]))
  exact (by exact_mod_cast hinj : _ ≤ _).trans (selberg_one_linear_sieve hz hzN P₀)

/-! ## §2. Short-Interval 1-Prime & 2-Prime Densities -/

theorem shortInterval_one_prime_density {Bstar v : (ZMod 2)[X]} {m H1 p : ℕ}
    (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m) (hv : v.natDegree < m)
    (hp : p ≤ m) (hN : 2 ≤ H1 - (m - p)) (hp2 : 2 ≤ p) :
    (((shortInterval Bstar H1).filter (fun F₁ =>
      ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree = p)).card : ℝ) / (2 : ℝ) ^ H1 ≤
      1 / ((min ((H1 - (m - p)) / 2) (p - 1) + 1 : ℕ) : ℝ) := by
  set q := m - p
  set z := min ((H1 - q) / 2) (p - 1)
  have hz1 : 1 ≤ z := by dsimp only [z, q]; omega
  have hzN : 2 * z ≤ H1 - q := by dsimp only [z, q]; omega
  have hcov : (shortInterval Bstar H1).filter (fun F₁ =>
        ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree = p) ⊆
      (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg q)).biUnion (fun Q =>
        (shortInterval Bstar H1).filter (fun F₁ => Q.1 ∣ (F₁ + v) ∧
          Irreducible ((F₁ + v) /ₘ Q.1) ∧ z < ((F₁ + v) /ₘ Q.1).natDegree)) := by
    intro F₁ hF₁
    have hFm := Finset.mem_filter.mp hF₁
    have ⟨hMmon, hMdeg⟩ := shortInterval_monic_deg hBm hBd hH1 hv hFm.1
    obtain ⟨P, hP, hPdeg⟩ := hFm.2
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    have hPm := Char2Chowla.Part17a.monic_of_ne_zero hPpr.ne_zero
    obtain ⟨Q, hQ⟩ := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr hMmon.ne_zero).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hMmon.ne_zero)
    have hQmon : Q.Monic := Char2Chowla.Part17a.monic_of_ne_zero hQ0
    have hQdeg : Q.natDegree = q := by
      have hd := congrArg Polynomial.natDegree hQ
      rw [hMdeg, Polynomial.natDegree_mul hPm.ne_zero hQ0, hPdeg] at hd; dsimp only [q]; omega
    have hdiv_eq : (F₁ + v) /ₘ Q = P := by
      rw [hQ, mul_comm, Polynomial.mul_divByMonic_cancel_left _ hQmon]
    refine Finset.mem_biUnion.mpr ⟨⟨Q, hQmon, hQdeg⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hFm.1, ⟨P, by rw [hQ, mul_comm]⟩, hdiv_eq ▸ hPpr.irreducible,
        by rw [hdiv_eq, hPdeg]; dsimp only [z]; omega⟩⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1)]
  have h1 : (((shortInterval Bstar H1).filter (fun F₁ =>
        ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), P.natDegree = p)).card : ℝ) ≤
      ∑ Q : Char2Chowla.Part16.MonicDeg q,
        (((shortInterval Bstar H1).filter (fun F₁ => Q.1 ∣ (F₁ + v) ∧
          Irreducible ((F₁ + v) /ₘ Q.1) ∧ z < ((F₁ + v) /ₘ Q.1).natDegree)).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc _ ≤ ∑ Q : Char2Chowla.Part16.MonicDeg q, (2 : ℝ) ^ (H1 - q) / ((z + 1 : ℕ) : ℝ) :=
        h1.trans (Finset.sum_le_sum (fun Q _ => by
          have := card_shortInterval_div_irred_le (Bstar := Bstar) (v := v) (H1 := H1) (z := z)
            Q.2.1 (by rw [Q.2.2]; dsimp only [q]; omega) hz1 (by rw [Q.2.2]; exact hzN)
          rwa [Q.2.2] at this))
    _ = (2 : ℝ) ^ q * ((2 : ℝ) ^ (H1 - q) / ((z + 1 : ℕ) : ℝ)) := by
        simp [Char2Chowla.Part16.card_monic_deg_zmod2]
    _ = 1 / ((z + 1 : ℕ) : ℝ) * (2 : ℝ) ^ H1 := by
        rw [mul_div_assoc', ← pow_add, Nat.add_sub_of_le (by dsimp only [q]; omega)]; ring

theorem shortInterval_two_prime_density {Bstar v : (ZMod 2)[X]} {m H1 p₁ p₂ : ℕ}
    (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m) (hv : v.natDegree < m)
    (hsum : p₁ + p₂ ≤ m) (hp₁ : 1 ≤ p₁) (hp₂ : 2 ≤ p₂) (hN : 2 ≤ H1 - (m - p₂)) :
    (((shortInterval Bstar H1).filter (fun F₁ =>
      ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v),
        P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) / (2 : ℝ) ^ H1 ≤
      1 / ((p₁ : ℝ) * ((min ((H1 - (m - p₂)) / 2) (p₂ - 1) + 1 : ℕ) : ℝ)) := by
  set q := m - (p₁ + p₂)
  set dD := m - p₂
  set z := min ((H1 - dD) / 2) (p₂ - 1)
  have hz1 : 1 ≤ z := by dsimp only [z, dD]; omega
  have hzN : 2 * z ≤ H1 - dD := by dsimp only [z, dD]; omega
  have hcov : (shortInterval Bstar H1).filter (fun F₁ =>
        ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v),
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂) ⊆
      (Char2Chowla.Part17a.monicIrredFinset p₁ ×ˢ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg q))).biUnion
        (fun pair => (shortInterval Bstar H1).filter (fun F₁ => (pair.1 * pair.2.1) ∣ (F₁ + v) ∧
          Irreducible ((F₁ + v) /ₘ (pair.1 * pair.2.1)) ∧ z < ((F₁ + v) /ₘ (pair.1 * pair.2.1)).natDegree)) := by
    intro F₁ hF₁
    have hFm := Finset.mem_filter.mp hF₁
    have ⟨hMmon, hMdeg⟩ := shortInterval_monic_deg hBm hBd hH1 hv hFm.1
    obtain ⟨P₁, hP₁, P₂, hP₂, hne, hd₁, hd₂⟩ := hFm.2
    have hP1pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₁
    have hP2pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₂
    have hP1m := Char2Chowla.Part17a.monic_of_ne_zero hP1pr.ne_zero
    have hP2m := Char2Chowla.Part17a.monic_of_ne_zero hP2pr.ne_zero
    have hcop : IsCoprime P₁ P₂ := hP1pr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (Char2Chowla.Part17a.prime_dvd_prime_eq hP1pr hP2pr hd))
    obtain ⟨Q, hQ⟩ := hcop.mul_dvd
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hP1pr hMmon.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₁))
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hP2pr hMmon.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₂))
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hMmon.ne_zero)
    have hQmon : Q.Monic := Char2Chowla.Part17a.monic_of_ne_zero hQ0
    have hQdeg : Q.natDegree = q := by
      have hd := congrArg Polynomial.natDegree hQ
      rw [hMdeg, Polynomial.natDegree_mul (mul_ne_zero hP1m.ne_zero hP2m.ne_zero) hQ0,
        Polynomial.natDegree_mul hP1m.ne_zero hP2m.ne_zero, hd₁, hd₂] at hd; dsimp only [q]; omega
    have hdiv_eq : (F₁ + v) /ₘ (P₁ * Q) = P₂ := by
      have heq : F₁ + v = (P₁ * Q) * P₂ := by rw [hQ]; ring
      rw [heq, Polynomial.mul_divByMonic_cancel_left _ (hP1m.mul hQmon)]
    refine Finset.mem_biUnion.mpr ⟨(P₁, ⟨Q, hQmon, hQdeg⟩),
      Finset.mem_product.mpr ⟨Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP1pr.irreducible, hd₁⟩, Finset.mem_univ _⟩,
      Finset.mem_filter.mpr ⟨hFm.1, ⟨P₂, by rw [hQ]; ring⟩, hdiv_eq ▸ hP2pr.irreducible,
        by rw [hdiv_eq, hd₂]; dsimp only [z]; omega⟩⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1)]
  have h1 : (((shortInterval Bstar H1).filter (fun F₁ =>
        ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v),
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) ≤
      ∑ pair ∈ Char2Chowla.Part17a.monicIrredFinset p₁ ×ˢ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg q)),
        (2 : ℝ) ^ (H1 - dD) / ((z + 1 : ℕ) : ℝ) := by
    have hnat : ((shortInterval Bstar H1).filter (fun F₁ =>
          ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card ≤
        ∑ pair ∈ Char2Chowla.Part17a.monicIrredFinset p₁ ×ˢ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg q)),
          ((shortInterval Bstar H1).filter (fun F₁ => (pair.1 * pair.2.1) ∣ (F₁ + v) ∧
            Irreducible ((F₁ + v) /ₘ (pair.1 * pair.2.1)) ∧ z < ((F₁ + v) /ₘ (pair.1 * pair.2.1)).natDegree)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hnatR : (((shortInterval Bstar H1).filter (fun F₁ =>
          ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v),
            P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) ≤
        ∑ pair ∈ Char2Chowla.Part17a.monicIrredFinset p₁ ×ˢ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg q)),
          (((shortInterval Bstar H1).filter (fun F₁ => (pair.1 * pair.2.1) ∣ (F₁ + v) ∧
            Irreducible ((F₁ + v) /ₘ (pair.1 * pair.2.1)) ∧ z < ((F₁ + v) /ₘ (pair.1 * pair.2.1)).natDegree)).card : ℝ) := by
      exact_mod_cast hnat
    refine hnatR.trans (Finset.sum_le_sum (fun pair hpair => ?_))
    have hP1m := Char2Chowla.Part17a.mem_monicIrredFinset.mp (Finset.mem_product.mp hpair).1
    have hP1mon := Char2Chowla.Part17a.monic_of_ne_zero hP1m.1.ne_zero
    have hDm : (pair.1 * pair.2.1).Monic := hP1mon.mul pair.2.2.1
    have hDdeg : (pair.1 * pair.2.1).natDegree = dD := by
      rw [Polynomial.natDegree_mul hP1mon.ne_zero pair.2.2.1.ne_zero, hP1m.2, pair.2.2.2]; dsimp only [q, dD]; omega
    have hb := card_shortInterval_div_irred_le (Bstar := Bstar) (v := v) (H1 := H1) (z := z)
      hDm (by rw [hDdeg]; dsimp only [dD]; omega) hz1 (by rw [hDdeg]; exact hzN)
    rwa [hDdeg] at hb
  have hI2 : (Char2Chowla.Part17a.I2 p₁ : ℝ) ≤ (2 : ℝ) ^ p₁ / (p₁ : ℝ) := by
    have hup := Char2Chowla.Part17a.I2_upper_bound hp₁
    rw [Real.rpow_natCast] at hup
    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < p₁) : (0 : ℝ) < (p₁ : ℝ))]; linarith
  calc _ ≤ (Char2Chowla.Part17a.I2 p₁ : ℝ) * (2 : ℝ) ^ q * ((2 : ℝ) ^ (H1 - dD) / ((z + 1 : ℕ) : ℝ)) := by
        refine h1.trans_eq ?_
        rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2,
          nsmul_eq_mul]; push_cast; rfl
    _ ≤ ((2 : ℝ) ^ p₁ / (p₁ : ℝ)) * (2 : ℝ) ^ q * ((2 : ℝ) ^ (H1 - dD) / ((z + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI2 (by positivity)) (by positivity)
    _ = 1 / ((p₁ : ℝ) * ((z + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ H1 := by
        have hpow : (2 : ℝ) ^ p₁ * (2 : ℝ) ^ q * (2 : ℝ) ^ (H1 - dD) = (2 : ℝ) ^ H1 := by
          rw [← pow_add, ← pow_add]; congr 1; dsimp only [q, dD]; omega
        rw [div_mul_eq_mul_div, mul_div_assoc', ← hpow]; ring

/-! ## §3. Short-Interval Regime 2 Density (Modular Split) -/

private theorem eulerFacSq_mul_le {A1 A2 B Δ : (ZMod 2)[X]}
    (hA1 : A1 ≠ 0) (hA2 : A2 ≠ 0) (hB : A1 * A2 * B ≠ 0) (hΔ : Δ ≠ 0) (hdvd : B ∣ Δ) :
    eulerFacSq (A1 * A2 * B) ≤ eulerFacSq A1 * eulerFacSq A2 * eulerFacSq Δ := by
  have hsub : (Char2Chowla.Part17a.irredSupp (A1 * A2 * B)).filter (fun P => 2 ≤ P.natDegree) ⊆
      (Char2Chowla.Part17a.irredSupp A1).filter (fun P => 2 ≤ P.natDegree) ∪
      ((Char2Chowla.Part17a.irredSupp A2).filter (fun P => 2 ≤ P.natDegree) ∪
       (Char2Chowla.Part17a.irredSupp Δ).filter (fun P => 2 ≤ P.natDegree)) := by
    intro P hP
    have hm := Finset.mem_filter.mp hP; have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1
    have hPB := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hm.1)
    rcases hPr.dvd_or_dvd hPB with h12 | h3
    · rcases hPr.dvd_or_dvd h12 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA1).mp h1)), hm.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA2).mp h2)), hm.2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hΔ).mp (dvd_trans h3 hdvd))), hm.2⟩))
  unfold eulerFacSq
  have h1le : ∀ P : (ZMod 2)[X], (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)) := fun P => by
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) by positivity]
  have hge1 : ∀ u : Finset (ZMod 2)[X], (1 : ℝ) ≤ ∏ P ∈ u, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) := fun u => by
    induction u using Finset.induction_on with
    | empty => simp
    | insert a u ha ih => rw [Finset.prod_insert ha]; nlinarith [h1le a]
  have hprod_sub : ∀ s t : Finset (ZMod 2)[X], s ⊆ t →
      (∏ P ∈ s, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤ ∏ P ∈ t, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) := fun s t hst => by
    rw [← Finset.prod_sdiff hst]
    nlinarith [hge1 (t \ s), Finset.prod_nonneg (s := s) (f := fun P => 1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) (fun P _ => by linarith [h1le P])]
  have hprod_un : ∀ s t : Finset (ZMod 2)[X],
      (∏ P ∈ s ∪ t, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      (∏ P ∈ s, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) * ∏ P ∈ t, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) := fun s t => by
    rw [← Finset.prod_union_inter]
    nlinarith [hge1 (s ∩ t), Finset.prod_nonneg (s := s ∪ t) (f := fun P => 1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) (fun P _ => by linarith [h1le P])]
  have hbase : (∏ P ∈ (Char2Chowla.Part17a.irredSupp (A1 * A2 * B)).filter (fun P => 2 ≤ P.natDegree),
        (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      (∏ P ∈ (Char2Chowla.Part17a.irredSupp A1).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) *
      (∏ P ∈ (Char2Chowla.Part17a.irredSupp A2).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) *
      (∏ P ∈ (Char2Chowla.Part17a.irredSupp Δ).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) :=
    (hprod_sub _ _ hsub).trans ((hprod_un _ _).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hprod_un _ _) (Finset.prod_nonneg (fun _ _ => by positivity))))
  rw [← mul_pow, ← mul_pow]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) hbase 2

private noncomputable def r2Fib (Bstar v₁ v₂ : (ZMod 2)[X]) (m H1 Bcap : ℕ)
    (G A1' A2' : (ZMod 2)[X]) : Finset (ZMod 2)[X] :=
  (shortInterval Bstar H1).filter (fun F₁ => ∃ P₁ P₂ : (ZMod 2)[X],
    F₁ + v₁ = G * A1' * P₁ ∧ F₁ + v₂ = G * A2' * P₂ ∧
    Irreducible P₁ ∧ m - Bcap ≤ P₁.natDegree ∧ Irreducible P₂ ∧ m - Bcap ≤ P₂.natDegree)

private theorem r2Fib_card_le_sieve {Bstar v₁ v₂ G A1' A2' F₀ P₁₀ P₂₀ : (ZMod 2)[X]}
    {m H1 Bcap z : ℕ} (hGmon : G.Monic) (hA1m : A1'.Monic) (hA2m : A2'.Monic) (hcpr : IsCoprime A1' A2')
    (hF₀mem : F₀ ∈ shortInterval Bstar H1) (h1₀ : F₀ + v₁ = G * A1' * P₁₀) (h2₀ : F₀ + v₂ = G * A2' * P₂₀)
    (hz_lt : z < m - Bcap) (hMle : (G * A1' * A2').natDegree ≤ H1) :
    (r2Fib Bstar v₁ v₂ m H1 Bcap G A1' A2').card ≤
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (H1 - (G * A1' * A2').natDegree))).filter
        (fun t => Irreducible (A2' * t.1 + P₁₀) ∧ z < (A2' * t.1 + P₁₀).natDegree ∧
          Irreducible (A1' * t.1 + P₂₀) ∧ z < (A1' * t.1 + P₂₀).natDegree)).card := by
  set M := G * A1' * A2'
  have hMm : M.Monic := (hGmon.mul hA1m).mul hA2m
  have hMdiv : ∀ F ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G A1' A2', M ∣ F + F₀ := fun F hF => by
    obtain ⟨P₁, P₂, h1, h2, _, _, _, _⟩ := (Finset.mem_filter.mp hF).2
    have hGA1 : G * A1' ∣ F + F₀ := ⟨P₁ + P₁₀, by
      calc F + F₀ = (F + v₁) + (F₀ + v₁) := by
            calc _ = F + F₀ + (v₁ + v₁) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
              _ = _ := by ring
        _ = G * A1' * (P₁ + P₁₀) := by rw [h1, h1₀]; ring⟩
    have hGA2 : G * A2' ∣ F + F₀ := ⟨P₂ + P₂₀, by
      calc F + F₀ = (F + v₂) + (F₀ + v₂) := by
            calc _ = F + F₀ + (v₂ + v₂) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
              _ = _ := by ring
        _ = G * A2' * (P₂ + P₂₀) := by rw [h2, h2₀]; ring⟩
    obtain ⟨q₁, hq₁⟩ := hGA1; obtain ⟨q₂, hq₂⟩ := hGA2
    obtain ⟨t, ht⟩ := hcpr.symm.dvd_of_dvd_mul_left ⟨q₂, mul_left_cancel₀ hGmon.ne_zero (by
      calc G * (A1' * q₁) = F + F₀ := by rw [hq₁]; ring
        _ = G * (A2' * q₂) := by rw [hq₂]; ring)⟩
    exact ⟨t, by dsimp only [M]; rw [hq₁, ht]; ring⟩
  have hMmul : ∀ F ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G A1' A2', M * ((F + F₀) /ₘ M) = F + F₀ := fun F hF => by
    obtain ⟨t, ht⟩ := hMdiv F hF; rw [ht, Polynomial.mul_divByMonic_cancel_left _ hMm]
  refine Finset.card_le_card_of_injOn (fun F₁ =>
      if hmem : F₁ ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G A1' A2' then
        ⟨(F₁ + F₀) /ₘ M, by
          have hdiff : F₁ + F₀ ∈ Polynomial.degreeLT (ZMod 2) H1 := by
            have hrew : F₁ + F₀ = (F₁ + Bstar) + (F₀ + Bstar) := by
              calc _ = F₁ + F₀ + (Bstar + Bstar) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
                _ = _ := by ring
            rw [hrew]; exact add_mem (mem_shortInterval_iff.mp (Finset.mem_filter.mp hmem).1) (mem_shortInterval_iff.mp hF₀mem)
          rw [Polynomial.mem_degreeLT]; by_cases h0 : (F₁ + F₀) /ₘ M = 0
          · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hlt := Polynomial.mem_degreeLT.mp (hMmul F₁ hmem ▸ hdiff)
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero hMm.ne_zero h0),
              Polynomial.natDegree_mul hMm.ne_zero h0] at hlt
            have hnat : M.natDegree + ((F₁ + F₀) /ₘ M).natDegree < H1 := WithBot.coe_lt_coe.mp hlt
            have hsub : ((F₁ + F₀) /ₘ M).natDegree < H1 - M.natDegree := by omega
            rw [Polynomial.degree_eq_natDegree h0]; exact WithBot.coe_lt_coe.mpr hsub⟩
      else 0)
    (fun F₁ hF₁ => by
      have hmem : F₁ ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G A1' A2' := hF₁
      obtain ⟨P₁, P₂, h1, h2, hI1, hd1, hI2, hd2⟩ := (Finset.mem_filter.mp hmem).2
      set t := (F₁ + F₀) /ₘ M
      have hMt : M * t = F₁ + F₀ := hMmul F₁ hmem
      have hP1eq : A2' * t + P₁₀ = P₁ := mul_left_cancel₀ (mul_ne_zero hGmon.ne_zero hA1m.ne_zero) (by
        calc G * A1' * (A2' * t + P₁₀) = M * t + G * A1' * P₁₀ := by dsimp only [M]; ring
          _ = (F₁ + F₀) + (F₀ + v₁) := by rw [hMt, h1₀]
          _ = F₁ + v₁ := by
              calc _ = F₁ + v₁ + (F₀ + F₀) := by ring
                _ = F₁ + v₁ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = G * A1' * P₁ := h1)
      have hP2eq : A1' * t + P₂₀ = P₂ := mul_left_cancel₀ (mul_ne_zero hGmon.ne_zero hA2m.ne_zero) (by
        calc G * A2' * (A1' * t + P₂₀) = M * t + G * A2' * P₂₀ := by dsimp only [M]; ring
          _ = (F₁ + F₀) + (F₀ + v₂) := by rw [hMt, h2₀]
          _ = F₁ + v₂ := by
              calc _ = F₁ + v₂ + (F₀ + F₀) := by ring
                _ = F₁ + v₂ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = G * A2' * P₂ := h2)
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simp only [dite_eq_left hmem, t, hP1eq, hP2eq]
      exact ⟨hI1, by omega, hI2, by omega⟩)
    (fun F₁ h1 F₂ h2 heq => by
      have h1m : F₁ ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G A1' A2' := h1
      have h2m : F₂ ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G A1' A2' := h2
      have hval := congrArg Subtype.val heq
      simp only [dite_eq_left h1m, dite_eq_left h2m] at hval
      exact add_right_cancel ((hMmul F₁ h1m).symm.trans (by rw [hval, hMmul F₂ h2m])))

private theorem shortInterval_regime2_fibre_bound {Bstar v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {m H1 Bcap a₁ a₂ : ℕ} (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m)
    (hv1 : v₁.natDegree < m) (hv2 : v₂.natDegree < m) (hcap : 2 * Bcap + 16 ≤ H1)
    {G : (ZMod 2)[X]} (hG0 : G ≠ 0) (_hGΔ : G ∣ v₁ + v₂)
    (A1' : Char2Chowla.Part16.MonicDeg a₁) (A2' : Char2Chowla.Part16.MonicDeg a₂) (hcpr : IsCoprime A1'.1 A2'.1) :
    let Δ := v₁ + v₂
    ((r2Fib Bstar v₁ v₂ m H1 Bcap G A1'.1 A2'.1).card : ℝ) ≤
      (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree * 64 *
        eulerFacSq A1'.1 * eulerFacSq A2'.1 * eulerFacSq Δ / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  intro Δ
  set z := (H1 - 2 * Bcap) / 2
  have hz4 : 4 ≤ z := by dsimp only [z]; omega
  have hz_eq : z / 2 = (H1 - 2 * Bcap) / 4 := by dsimp only [z]; omega
  by_cases hemp : (r2Fib Bstar v₁ v₂ m H1 Bcap G A1'.1 A2'.1).Nonempty
  · obtain ⟨F₀, hF₀⟩ := hemp
    have hF₀m := Finset.mem_filter.mp hF₀
    obtain ⟨P₁₀, P₂₀, h1₀, h2₀, _, hd1₀, _, hd2₀⟩ := hF₀m.2
    have hGmon : G.Monic := Char2Chowla.Part17a.monic_of_ne_zero hG0
    have ⟨hM1m, hM1d⟩ := shortInterval_monic_deg hBm hBd hH1 hv1 hF₀m.1
    have ⟨hM2m, hM2d⟩ := shortInterval_monic_deg hBm hBd hH1 hv2 hF₀m.1
    have hd1 : G.natDegree + a₁ + P₁₀.natDegree = m := by
      have := congrArg Polynomial.natDegree h1₀
      rw [hM1d, Polynomial.natDegree_mul (mul_ne_zero hGmon.ne_zero A1'.2.1.ne_zero) (right_ne_zero_of_mul (h1₀ ▸ hM1m.ne_zero)),
        Polynomial.natDegree_mul hGmon.ne_zero A1'.2.1.ne_zero, A1'.2.2] at this; omega
    have hd2 : G.natDegree + a₂ + P₂₀.natDegree = m := by
      have := congrArg Polynomial.natDegree h2₀
      rw [hM2d, Polynomial.natDegree_mul (mul_ne_zero hGmon.ne_zero A2'.2.1.ne_zero) (right_ne_zero_of_mul (h2₀ ▸ hM2m.ne_zero)),
        Polynomial.natDegree_mul hGmon.ne_zero A2'.2.1.ne_zero, A2'.2.2] at this; omega
    set M := G * A1'.1 * A2'.1
    have hMdeg : M.natDegree = G.natDegree + a₁ + a₂ := by
      rw [Polynomial.natDegree_mul (mul_ne_zero hGmon.ne_zero A1'.2.1.ne_zero) A2'.2.1.ne_zero,
        Polynomial.natDegree_mul hGmon.ne_zero A1'.2.1.ne_zero, A1'.2.2, A2'.2.2]
    have hMle : M.natDegree ≤ H1 := by omega
    set N := H1 - M.natDegree
    have hNge : 2 * z ≤ N := by dsimp only [N, z]; omega
    have hGA : G * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = Δ := by
      dsimp only [Δ]; calc _ = G * A1'.1 * P₁₀ + G * A2'.1 * P₂₀ := by ring
        _ = (F₀ + v₁) + (F₀ + v₂) := by rw [← h1₀, ← h2₀]
        _ = v₁ + v₂ := by
            calc _ = (F₀ + F₀) + (v₁ + v₂) := by ring
              _ = v₁ + v₂ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
    have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
    have hBne : A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀) ≠ 0 :=
      mul_ne_zero (mul_ne_zero A1'.2.1.ne_zero A2'.2.1.ne_zero) (fun h0 => by rw [h0, mul_zero] at hGA; exact hΔ0 hGA.symm)
    have hinj := r2Fib_card_le_sieve (m := m) (Bcap := Bcap) (z := z) hGmon A1'.2.1 A2'.2.1 hcpr hF₀m.1 h1₀ h2₀ (by dsimp only [z]; omega) hMle
    have hsieve := selberg_two_linear_sieve hz4 hNge hBne
    have heuler := eulerFacSq_mul_le A1'.2.1.ne_zero A2'.2.1.ne_zero hBne hΔ0 ⟨G, by rw [← hGA]; ring⟩
    have hN_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree := by
      have hleN : N ≤ H1 - a₁ - a₂ := by dsimp only [N]; omega
      calc (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (H1 - a₁ - a₂) := pow_le_pow_right₀ (by norm_num) hleN
        _ ≤ (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
    rw [← hz_eq]
    calc ((r2Fib Bstar v₁ v₂ m H1 Bcap G A1'.1 A2'.1).card : ℝ)
        ≤ (2 : ℝ) ^ N * 64 * eulerFacSq (A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀)) / ((z / 2 - 1 : ℕ) : ℝ) ^ 2 :=
          (by exact_mod_cast hinj : _ ≤ _).trans hsieve
      _ ≤ (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree * 64 *
            (eulerFacSq A1'.1 * eulerFacSq A2'.1 * eulerFacSq Δ) / ((z / 2 - 1 : ℕ) : ℝ) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hN_le (by norm_num)) heuler (eulerFacSq_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; have _ := eulerFacSq_nonneg Δ; positivity

private theorem shortInterval_regime2_cover {Bstar v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {m H1 Bcap : ℕ} (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m)
    (hv1 : v₁.natDegree < m) (hv2 : v₂.natDegree < m) :
    let Δ := v₁ + v₂
    let DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter
      (fun G => G.1 ≠ 0 ∧ G.1 ∣ Δ)
    let Bad := (shortInterval Bstar H1).filter (fun F₁ =>
      (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₁), m - Bcap ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₂), m - Bcap ≤ P₂.natDegree))
    (Bad.card : ℝ) ≤ ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
      ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((r2Fib Bstar v₁ v₂ m H1 Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0 := by
  intro Δ DivΔ Bad
  have hpt : ∀ F₁ ∈ Bad, (1 : ℝ) ≤ ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
      ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 ∧ F₁ ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G.1 A1'.1 A2'.1 then (1 : ℝ) else 0 := by
    intro F₁ hF₁
    have hFm := Finset.mem_filter.mp hF₁
    have ⟨hM1m, hM1d⟩ := shortInterval_monic_deg hBm hBd hH1 hv1 hFm.1
    have ⟨hM2m, hM2d⟩ := shortInterval_monic_deg hBm hBd hH1 hv2 hFm.1
    obtain ⟨⟨P₁, hP₁, hd₁⟩, ⟨P₂, hP₂, hd₂⟩⟩ := hFm.2
    have hP1pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₁
    have hP2pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₂
    obtain ⟨A1, hA1⟩ := (Char2Chowla.Part17a.dvd_iff_mult_pos hP1pr hM1m.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₁)
    obtain ⟨A2, hA2⟩ := (Char2Chowla.Part17a.dvd_iff_mult_pos hP2pr hM2m.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₂)
    have hA10 : A1 ≠ 0 := right_ne_zero_of_mul (hA1 ▸ hM1m.ne_zero)
    have hA20 : A2 ≠ 0 := right_ne_zero_of_mul (hA2 ▸ hM2m.ne_zero)
    set G := EuclideanDomain.gcd A1 A2
    have hG0 : G ≠ 0 := fun h0 => hA10 (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left A1 A2))
    obtain ⟨A1', hA1'⟩ := EuclideanDomain.gcd_dvd_left A1 A2
    obtain ⟨A2', hA2'⟩ := EuclideanDomain.gcd_dvd_right A1 A2
    have hA1'0 : A1' ≠ 0 := right_ne_zero_of_mul (hA1' ▸ hA10)
    have hA2'0 : A2' ≠ 0 := right_ne_zero_of_mul (hA2' ▸ hA20)
    have hGΔ : G ∣ Δ := by
      have h1 : G ∣ F₁ + v₁ := dvd_trans (EuclideanDomain.gcd_dvd_left A1 A2) ⟨P₁, by rw [hA1]; ring⟩
      have h2 : G ∣ F₁ + v₂ := dvd_trans (EuclideanDomain.gcd_dvd_right A1 A2) ⟨P₂, by rw [hA2]; ring⟩
      have hrew : Δ = (F₁ + v₁) + (F₁ + v₂) := by
        dsimp only [Δ]; calc v₁ + v₂ = (F₁ + F₁) + (v₁ + v₂) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
          _ = _ := by ring
      rw [hrew]; exact dvd_add h1 h2
    have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
    have hGmem : G ∈ Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hG0]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hGΔ hΔ0))
    have hcpr : IsCoprime A1' A2' := ⟨EuclideanDomain.gcdA A1 A2, EuclideanDomain.gcdB A1 A2,
      mul_left_cancel₀ hG0 (by
        have h1g : A1 = G * A1' := hA1'
        have h2g : A2 = G * A2' := hA2'
        calc G * (EuclideanDomain.gcdA A1 A2 * A1' + EuclideanDomain.gcdB A1 A2 * A2')
            = (G * A1') * EuclideanDomain.gcdA A1 A2 + (G * A2') * EuclideanDomain.gcdB A1 A2 := by ring
          _ = A1 * EuclideanDomain.gcdA A1 A2 + A2 * EuclideanDomain.gcdB A1 A2 := by rw [← h1g, ← h2g]
          _ = G * 1 := by rw [mul_one]; exact (EuclideanDomain.gcd_eq_gcd_ab A1 A2).symm)⟩
    have ha1_le : A1'.natDegree ≤ Bcap := by
      have h1 := congrArg Polynomial.natDegree hA1; rw [hM1d, Polynomial.natDegree_mul hP1pr.ne_zero hA10] at h1
      have h2 := congrArg Polynomial.natDegree hA1'; rw [Polynomial.natDegree_mul hG0 hA1'0] at h2; omega
    have ha2_le : A2'.natDegree ≤ Bcap := by
      have h1 := congrArg Polynomial.natDegree hA2; rw [hM2d, Polynomial.natDegree_mul hP2pr.ne_zero hA20] at h1
      have h2 := congrArg Polynomial.natDegree hA2'; rw [Polynomial.natDegree_mul hG0 hA2'0] at h2; omega
    have hfib_mem : F₁ ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G A1' A2' := Finset.mem_filter.mpr ⟨hFm.1, P₁, P₂,
      by rw [hA1, hA1']; ring, by rw [hA2, hA2']; ring, hP1pr.irreducible, hd₁, hP2pr.irreducible, hd₂⟩
    have h1s : ∀ {α : Type} {s : Finset α} {f : α → ℝ} {x : α}, (∀ a ∈ s, 0 ≤ f a) → x ∈ s → 1 ≤ f x → 1 ≤ ∑ a ∈ s, f a :=
      fun hnn hx hfx => hfx.trans (Finset.single_le_sum hnn hx)
    let G0 : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := ⟨G, hGmem⟩
    let M1 : Char2Chowla.Part16.MonicDeg A1'.natDegree := ⟨A1', Char2Chowla.Part17a.monic_of_ne_zero hA1'0, rfl⟩
    let M2 : Char2Chowla.Part16.MonicDeg A2'.natDegree := ⟨A2', Char2Chowla.Part17a.monic_of_ne_zero hA2'0, rfl⟩
    refine h1s (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))) (Finset.mem_filter.mpr ⟨Finset.mem_univ G0, hG0, hGΔ⟩) ?_
    refine h1s (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))) (Finset.mem_range.mpr (show A1'.natDegree < Bcap + 1 by omega)) ?_
    refine h1s (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))) (Finset.mem_range.mpr (show A2'.natDegree < Bcap + 1 by omega)) ?_
    refine h1s (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ M1) ?_
    refine h1s (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ M2) ?_
    rw [ite_eq_left ⟨hcpr, hfib_mem⟩]
  calc (Bad.card : ℝ) = ∑ _F₁ ∈ Bad, (1 : ℝ) := by simp
    _ ≤ ∑ F₁ ∈ shortInterval Bstar H1, ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
          ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
            if IsCoprime A1'.1 A2'.1 ∧ F₁ ∈ r2Fib Bstar v₁ v₂ m H1 Bcap G.1 A1'.1 A2'.1 then (1 : ℝ) else 0 :=
        (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)))))))
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun G _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a₁ _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a₂ _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun A1' _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun A2' _ => ?_)
        by_cases hc : IsCoprime A1'.1 A2'.1
        · simp only [hc, true_and, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext F₁; simp [r2Fib]
        · simp [hc]

theorem shortInterval_regime2_density {Bstar v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {m H1 Bcap : ℕ} (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m)
    (hv1 : v₁.natDegree < m) (hv2 : v₂.natDegree < m) (hcap : 2 * Bcap + 16 ≤ H1) :
    let Δ := v₁ + v₂
    let CΔ : ℝ := 64 * Real.exp 3 *
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).card : ℝ) *
      (2 : ℝ) ^ Δ.natDegree * eulerFacSq Δ
    (((shortInterval Bstar H1).filter (fun F₁ =>
        (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₁), m - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₂), m - Bcap ≤ P₂.natDegree))).card : ℝ) /
      (2 : ℝ) ^ H1 ≤
      CΔ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  intro Δ CΔ
  set DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter
    (fun G => G.1 ≠ 0 ∧ G.1 ∣ Δ)
  have hcov := shortInterval_regime2_cover hne hBm hBd hH1 hv1 hv2 (Bcap := Bcap)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1)]
  have hDiv_card : (DivΔ.card : ℝ) ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hinner : ∀ G ∈ DivΔ, ∀ a₁ ∈ Finset.range (Bcap + 1), ∀ a₂ ∈ Finset.range (Bcap + 1),
      (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((r2Fib Bstar v₁ v₂ m H1 Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
      (2 : ℝ) ^ H1 * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
        (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) := by
    intro G hG a₁ ha₁ a₂ ha₂
    have hGm := (Finset.mem_filter.mp hG).2
    have ha1le : a₁ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
    have ha2le : a₂ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
    set K := (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree * 64 * eulerFacSq Δ / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2
    have hsum2 : (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((r2Fib Bstar v₁ v₂ m H1 Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
        K * (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, eulerFacSq A1'.1) *
          (∑ A2' : Char2Chowla.Part16.MonicDeg a₂, eulerFacSq A2'.1) := by
      have hrew : K * (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, eulerFacSq A1'.1) *
          (∑ A2' : Char2Chowla.Part16.MonicDeg a₂, eulerFacSq A2'.1) =
          ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
            K * eulerFacSq A1'.1 * eulerFacSq A2'.1 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrew]; refine Finset.sum_le_sum (fun A1' _ => Finset.sum_le_sum (fun A2' _ => ?_))
      by_cases hc : IsCoprime A1'.1 A2'.1
      · rw [ite_eq_left hc]
        exact (shortInterval_regime2_fibre_bound hne hBm hBd hH1 hv1 hv2 hcap hGm.1 hGm.2 A1' A2' hc).trans_eq
          (by dsimp only [K]; ring)
      · rw [ite_eq_right hc]; have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; have _ := eulerFacSq_nonneg Δ; positivity
    have hE1 : (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, eulerFacSq A1'.1) ≤ (2 : ℝ) ^ a₁ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₁; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₁)] at h
    have hE2 : (∑ A2' : Char2Chowla.Part16.MonicDeg a₂, eulerFacSq A2'.1) ≤ (2 : ℝ) ^ a₂ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₂; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₂)] at h
    have h2eq : (2 : ℝ) ^ (H1 - a₁ - a₂) * (2 : ℝ) ^ a₁ * (2 : ℝ) ^ a₂ = (2 : ℝ) ^ H1 := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hexp3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by rw [← Real.exp_add]; congr 1; norm_num
    have hKnn : 0 ≤ K := by have _ := eulerFacSq_nonneg Δ; positivity
    calc _ ≤ K * ((2 : ℝ) ^ a₁ * Real.exp (3 / 2)) * ((2 : ℝ) ^ a₂ * Real.exp (3 / 2)) :=
          hsum2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hKnn) hE2
            (Finset.sum_nonneg (fun _ _ => eulerFacSq_nonneg _)) (by positivity))
      _ = _ := by dsimp only [K]; rw [← hexp3, ← h2eq]; ring
  calc _ ≤ ∑ _G ∈ DivΔ, ∑ _a₁ ∈ Finset.range (Bcap + 1), ∑ _a₂ ∈ Finset.range (Bcap + 1),
          (2 : ℝ) ^ H1 * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) :=
        hcov.trans (Finset.sum_le_sum (fun G hG => Finset.sum_le_sum (fun a₁ ha₁ =>
          Finset.sum_le_sum (fun a₂ ha₂ => hinner G hG a₁ ha₁ a₂ ha₂))))
    _ = (DivΔ.card : ℝ) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ H1 * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ CΔ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ H1 := by
        have hfac_nn : 0 ≤ (2 : ℝ) ^ H1 * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
            (((H1 - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) := by
          have _ := eulerFacSq_nonneg Δ; positivity
        have h1 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hDiv_card (sq_nonneg ((Bcap + 1 : ℕ) : ℝ))) hfac_nn
        refine h1.trans_eq ?_; dsimp only [CΔ]; ring

/-! ## §4. Short-Interval Regime 0, 1, and 4b-i Aggregate Density Bounds -/

theorem shortInterval_regime0_density {L m H1 j₀ hstar D₀ : ℕ} {h : Fin L → (ZMod 2)[X]}
    {Bstar : (ZMod 2)[X]} (_hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m)
    (hv_lt : ∀ v ∈ fibreShifts h, v.natDegree < m)
    (hD0 : D₀ ≤ H1) (hj0 : j₀ ≤ D₀) (hj0_pos : 1 ≤ j₀) :
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    (((shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ fibreShifts h,
        hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ∨
        D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree)).card : ℝ) / (2 : ℝ) ^ H1 ≤
      (L : ℝ) * (Csqf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) + Csqf ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) +
        (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) * Real.exp (2 * (1 + Real.log (j₀ : ℝ)))) := by
  intro Csqf
  set V := fibreShifts h
  have hcov : (shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V,
        hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ∨
        D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree) ⊆
      V.biUnion (fun v => (shortInterval Bstar H1).filter (fun F₁ =>
        hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree) ∪
        (shortInterval Bstar H1).filter (fun F₁ => D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree)) := by
    intro F₁ hF₁; have hm := Finset.mem_filter.mp hF₁; obtain ⟨v, hv, hdisj⟩ := hm.2
    refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    rcases hdisj with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm.1, h2⟩)
  have hshift_card : ∀ (v : (ZMod 2)[X]) (P : (ZMod 2)[X] → Prop),
      ((shortInterval Bstar H1).filter (fun F₁ => P (F₁ + v))).card =
        ((shortInterval (Bstar + v) H1).filter P).card := fun v P => by
    refine Finset.card_bij (fun F₁ _ => F₁ + v) (fun F₁ hF₁ => ?_) (fun _ _ _ _ heq => add_right_cancel heq) (fun G hG => ?_)
    · have hm := Finset.mem_filter.mp hF₁
      have hrew : (F₁ + v) + (Bstar + v) = F₁ + Bstar := by
        calc _ = (F₁ + Bstar) + (v + v) := by ring
          _ = F₁ + Bstar := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact Finset.mem_filter.mpr ⟨mem_shortInterval_iff.mpr (hrew ▸ mem_shortInterval_iff.mp hm.1), hm.2⟩
    · have hm := Finset.mem_filter.mp hG
      have hrew1 : (G + v) + Bstar = G + (Bstar + v) := by ring
      have hrew2 : (G + v) + v = G := by rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact ⟨G + v, Finset.mem_filter.mpr ⟨mem_shortInterval_iff.mpr (hrew1 ▸ mem_shortInterval_iff.mp hm.1), hrew2.symm ▸ hm.2⟩, hrew2⟩
  have h1 : (((shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V,
        hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ∨
        D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree)).card : ℝ) / (2 : ℝ) ^ H1 ≤
      ∑ v ∈ V, ((shortIntervalSqfullCount (Bstar + v) H1 hstar : ℝ) / (2 : ℝ) ^ H1 +
        (shortIntervalSmoothCount (Bstar + v) H1 j₀ D₀ : ℝ) / (2 : ℝ) ^ H1) := by
    have hnat : ((shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V,
          hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ∨
          D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree)).card ≤
        ∑ v ∈ V, (shortIntervalSqfullCount (Bstar + v) H1 hstar + shortIntervalSmoothCount (Bstar + v) H1 j₀ D₀) :=
      ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun v _ =>
        (Finset.card_union_le _ _).trans_eq (by
          unfold shortIntervalSqfullCount shortIntervalSmoothCount
          have hA : ((shortInterval Bstar H1).filter (fun F₁ => hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree)).card =
              ((shortInterval (Bstar + v) H1).filter (fun F => hstar < (Char2Chowla.Part17a.sqfullPart F).natDegree)).card := by
            convert hshift_card v (fun F => hstar < (Char2Chowla.Part17a.sqfullPart F).natDegree)
          have hB : ((shortInterval Bstar H1).filter (fun F₁ => D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree)).card =
              ((shortInterval (Bstar + v) H1).filter (fun F => D₀ < (j0SmoothSqf j₀ F).natDegree)).card := by
            convert hshift_card v (fun F => D₀ < (j0SmoothSqf j₀ F).natDegree)
          exact congrArg₂ (· + ·) hA hB)))
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1), Finset.sum_mul]
    have hnatR : (((shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V,
          hstar < (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ∨
          D₀ < (j0SmoothSqf j₀ (F₁ + v)).natDegree)).card : ℝ) ≤
        ∑ v ∈ V, ((shortIntervalSqfullCount (Bstar + v) H1 hstar : ℝ) +
          (shortIntervalSmoothCount (Bstar + v) H1 j₀ D₀ : ℝ)) := by exact_mod_cast hnat
    refine hnatR.trans_eq (Finset.sum_congr rfl (fun v _ => by field_simp))
  calc _ ≤ ∑ _v ∈ V, (Csqf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) + Csqf ^ 2 * (2 : ℝ) ^ ((m : ℝ) / 2 - (H1 : ℝ)) +
          (2 : ℝ) ^ (-(((D₀ - j₀ : ℕ) : ℝ) / (2 * (j₀ : ℝ)))) * Real.exp (2 * (1 + Real.log (j₀ : ℝ)))) :=
        h1.trans (Finset.sum_le_sum (fun v hv => by
          have hBv_deg : (Bstar + v).natDegree ≤ m := by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hBd]; exact hv_lt v hv), hBd]
          have hsqb := method1_squarefull_short_interval (Bstar := Bstar + v) (d1 := m) (hstar := hstar) hBv_deg hH1
          have hsmb := peelToD0_rankin_short_interval (Bstar := Bstar + v) hD0 hj0 hj0_pos
          dsimp only [Csqf] at hsqb ⊢; linarith))
    _ = (V.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)

theorem shortInterval_regime1_density {L m H0 H1 c_low : ℕ} {h : Fin L → (ZMod 2)[X]}
    {Bstar : (ZMod 2)[X]} (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m)
    (hv_lt : ∀ v ∈ fibreShifts h, v.natDegree < m)
    (hH0_ge : 2 ≤ H0) (hH1_sl : 2 ≤ H1 - (m - H0)) (hc_pos : 1 ≤ c_low)
    (hc_le : c_low ≤ min ((H1 - (m - H0)) / 2) (H0 - 1) + 1) :
    (((shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ fibreShifts h,
        ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), H0 ≤ P.natDegree)).card : ℝ) / (2 : ℝ) ^ H1 ≤
      (L : ℝ) * ((m + 1 - H0 : ℕ) : ℝ) / (c_low : ℝ) := by
  set V := fibreShifts h
  have hcov : (shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V,
        ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), H0 ≤ P.natDegree) ⊆
      (V ×ˢ Finset.Icc H0 m).biUnion (fun vp =>
        (shortInterval Bstar H1).filter (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + vp.1), P.natDegree = vp.2)) := by
    intro F₁ hF₁; have hm := Finset.mem_filter.mp hF₁; obtain ⟨v, hv, P, hP, hPge⟩ := hm.2
    have ⟨hMm, hMd⟩ := shortInterval_monic_deg hBm hBd hH1 (hv_lt v hv) hm.1
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    have hPdvd := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr hMm.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
    have hPle : P.natDegree ≤ m := hMd ▸ Polynomial.natDegree_le_of_dvd hPdvd hMm.ne_zero
    exact Finset.mem_biUnion.mpr ⟨(v, P.natDegree), Finset.mem_product.mpr ⟨hv, Finset.mem_Icc.mpr ⟨hPge, hPle⟩⟩,
      Finset.mem_filter.mpr ⟨hm.1, P, hP, rfl⟩⟩
  have h1 : (((shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V,
        ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), H0 ≤ P.natDegree)).card : ℝ) / (2 : ℝ) ^ H1 ≤
      ∑ vp ∈ V ×ˢ Finset.Icc H0 m,
        (((shortInterval Bstar H1).filter (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + vp.1), P.natDegree = vp.2)).card : ℝ) /
          (2 : ℝ) ^ H1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1), Finset.sum_mul]
    have hnat : ((shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V,
          ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), H0 ≤ P.natDegree)).card ≤
        ∑ vp ∈ V ×ˢ Finset.Icc H0 m,
          ((shortInterval Bstar H1).filter (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + vp.1), P.natDegree = vp.2)).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hnatR : (((shortInterval Bstar H1).filter (fun F₁ => ∃ v ∈ V,
          ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + v), H0 ≤ P.natDegree)).card : ℝ) ≤
        ∑ vp ∈ V ×ˢ Finset.Icc H0 m,
          (((shortInterval Bstar H1).filter (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁ + vp.1), P.natDegree = vp.2)).card : ℝ) := by
      exact_mod_cast hnat
    refine hnatR.trans_eq (Finset.sum_congr rfl (fun _ _ => by field_simp))
  calc _ ≤ ∑ _vp ∈ V ×ˢ Finset.Icc H0 m, (1 : ℝ) / (c_low : ℝ) :=
        h1.trans (Finset.sum_le_sum (fun vp hvp => by
          have hv := (Finset.mem_product.mp hvp).1; have hp := Finset.mem_Icc.mp (Finset.mem_product.mp hvp).2
          refine (shortInterval_one_prime_density hBm hBd hH1 (hv_lt vp.1 hv) hp.2 (by omega) (by omega)).trans ?_
          exact one_div_le_one_div_of_le (by exact_mod_cast hc_pos) (by exact_mod_cast (by omega : c_low ≤ min ((H1 - (m - vp.2)) / 2) (vp.2 - 1) + 1))))
    _ = ((V.card : ℝ) * ((Finset.Icc H0 m).card : ℝ)) / (c_low : ℝ) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    _ ≤ (L : ℝ) * ((m + 1 - H0 : ℕ) : ℝ) / (c_low : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hIcc : (Finset.Icc H0 m).card ≤ m + 1 - H0 := by rw [Nat.card_Icc]
        exact mul_le_mul (by exact_mod_cast fibreShifts_card_le h) (by exact_mod_cast hIcc) (by positivity) (by positivity)

theorem shortInterval_regime4bi_density {Bstar v₀ : (ZMod 2)[X]} {m H0 H1 pmin c_low : ℕ}
    (hBm : Bstar.Monic) (hBd : Bstar.natDegree = m) (hH1 : H1 ≤ m) (hv0 : v₀.natDegree < m)
    (hpmin : 2 ≤ pmin) (hH1_sl : 2 ≤ H1 - (m - pmin)) (hc_pos : 1 ≤ c_low)
    (hc_le : c_low ≤ min ((H1 - (m - pmin)) / 2) (pmin - 1) + 1) :
    (((shortInterval Bstar H1).filter (fun F₁ =>
        ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
          P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree)).card : ℝ) /
      (2 : ℝ) ^ H1 ≤
      ((m + 1 - H0 : ℕ) : ℝ) * (m : ℝ) / ((pmin : ℝ) * (c_low : ℝ)) := by
  have hcov : (shortInterval Bstar H1).filter (fun F₁ =>
        ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
          P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree) ⊆
      (Finset.Icc H0 m ×ˢ Finset.Icc pmin m).biUnion (fun sp =>
        (shortInterval Bstar H1).filter (fun F₁ =>
          ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = sp.2 ∧ P₂.natDegree = sp.1 - sp.2 ∧ pmin ≤ sp.1 - sp.2)) := by
    intro F₁ hF₁; have hm := Finset.mem_filter.mp hF₁; obtain ⟨P₁, hP₁, P₂, hP₂, hne, hd1, hd2, hsum⟩ := hm.2
    have ⟨hMm, hMd⟩ := shortInterval_monic_deg hBm hBd hH1 hv0 hm.1
    have hP1pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₁
    have hP2pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₂
    have hcop : IsCoprime P₁ P₂ := hP1pr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
      hne (Char2Chowla.Part17a.prime_dvd_prime_eq hP1pr hP2pr hd))
    have hP12 := hcop.mul_dvd
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hP1pr hMm.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₁))
      ((Char2Chowla.Part17a.dvd_iff_mult_pos hP2pr hMm.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₂))
    have hsum_le : P₁.natDegree + P₂.natDegree ≤ m := by
      have := Polynomial.natDegree_le_of_dvd hP12 hMm.ne_zero
      rwa [Polynomial.natDegree_mul hP1pr.ne_zero hP2pr.ne_zero, hMd] at this
    refine Finset.mem_biUnion.mpr ⟨(P₁.natDegree + P₂.natDegree, P₁.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hsum, hsum_le⟩, Finset.mem_Icc.mpr ⟨hd1, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨hm.1, P₁, hP₁, P₂, hP₂, hne, rfl, by omega, by omega⟩⟩
  have h1 : (((shortInterval Bstar H1).filter (fun F₁ =>
        ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
          P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree)).card : ℝ) /
        (2 : ℝ) ^ H1 ≤
      ∑ sp ∈ Finset.Icc H0 m ×ˢ Finset.Icc pmin m,
        (((shortInterval Bstar H1).filter (fun F₁ =>
          ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
            P₁ ≠ P₂ ∧ P₁.natDegree = sp.2 ∧ P₂.natDegree = sp.1 - sp.2 ∧ pmin ≤ sp.1 - sp.2)).card : ℝ) /
          (2 : ℝ) ^ H1 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1), Finset.sum_mul]
    have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hnatR : (((shortInterval Bstar H1).filter (fun F₁ =>
          ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
            P₁ ≠ P₂ ∧ pmin ≤ P₁.natDegree ∧ pmin ≤ P₂.natDegree ∧ H0 ≤ P₁.natDegree + P₂.natDegree)).card : ℝ) ≤
        ∑ sp ∈ Finset.Icc H0 m ×ˢ Finset.Icc pmin m,
          (((shortInterval Bstar H1).filter (fun F₁ =>
            ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
              P₁ ≠ P₂ ∧ P₁.natDegree = sp.2 ∧ P₂.natDegree = sp.1 - sp.2 ∧ pmin ≤ sp.1 - sp.2)).card : ℝ) := by
      exact_mod_cast hnat
    refine hnatR.trans_eq (Finset.sum_congr rfl (fun _ _ => by field_simp))
  calc _ ≤ ∑ _sp ∈ Finset.Icc H0 m ×ˢ Finset.Icc pmin m, (1 : ℝ) / ((pmin : ℝ) * (c_low : ℝ)) :=
        h1.trans (Finset.sum_le_sum (fun sp hsp => by
          have hs := Finset.mem_Icc.mp (Finset.mem_product.mp hsp).1
          have hp := Finset.mem_Icc.mp (Finset.mem_product.mp hsp).2
          by_cases hp2 : pmin ≤ sp.1 - sp.2
          · have hsub : (shortInterval Bstar H1).filter (fun F₁ =>
                ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
                  P₁ ≠ P₂ ∧ P₁.natDegree = sp.2 ∧ P₂.natDegree = sp.1 - sp.2 ∧ pmin ≤ sp.1 - sp.2) ⊆
                (shortInterval Bstar H1).filter (fun F₁ =>
                ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
                  P₁ ≠ P₂ ∧ P₁.natDegree = sp.2 ∧ P₂.natDegree = sp.1 - sp.2) := by
              intro F₁ hF₁; have hm := Finset.mem_filter.mp hF₁; obtain ⟨P₁, h1, P₂, h2, hne, e1, e2, _⟩ := hm.2
              exact Finset.mem_filter.mpr ⟨hm.1, P₁, h1, P₂, h2, hne, e1, e2⟩
            have hle : (((shortInterval Bstar H1).filter _).card : ℝ) / (2 : ℝ) ^ H1 ≤
                (((shortInterval Bstar H1).filter (fun F₁ =>
                  ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
                    P₁ ≠ P₂ ∧ P₁.natDegree = sp.2 ∧ P₂.natDegree = sp.1 - sp.2)).card : ℝ) / (2 : ℝ) ^ H1 :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
            refine hle.trans ((shortInterval_two_prime_density hBm hBd hH1 hv0 (by omega) (by omega) (by omega) (by omega)).trans ?_)
            exact one_div_le_one_div_of_le (by positivity) (mul_le_mul (by exact_mod_cast hp.1)
              (by exact_mod_cast (by omega : c_low ≤ min ((H1 - (m - (sp.1 - sp.2))) / 2) (sp.1 - sp.2 - 1) + 1))
              (by positivity) (by positivity))
          · have hemp : (shortInterval Bstar H1).filter (fun F₁ =>
                ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁ + v₀),
                  P₁ ≠ P₂ ∧ P₁.natDegree = sp.2 ∧ P₂.natDegree = sp.1 - sp.2 ∧ pmin ≤ sp.1 - sp.2) = ∅ := by
              ext F₁; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              rintro _ ⟨_, _, _, _, _, _, _, hbad⟩; exact hp2 hbad
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity))
    _ = (((Finset.Icc H0 m).card : ℝ) * ((Finset.Icc pmin m).card : ℝ)) / ((pmin : ℝ) * (c_low : ℝ)) := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]; push_cast; ring
    _ ≤ ((m + 1 - H0 : ℕ) : ℝ) * (m : ℝ) / ((pmin : ℝ) * (c_low : ℝ)) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1' : (Finset.Icc H0 m).card ≤ m + 1 - H0 := by rw [Nat.card_Icc]
        have h2' : (Finset.Icc pmin m).card ≤ m := by rw [Nat.card_Icc]; omega
        exact mul_le_mul (by exact_mod_cast h1') (by exact_mod_cast h2') (by positivity) (by positivity)

end Char2Chowla.Part25a2A
