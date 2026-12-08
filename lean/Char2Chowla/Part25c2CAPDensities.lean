/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c2BAPRegimes

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c2C: AP Prime, Two-Prime, Squarefull, Smooth, and Zero-Log-Loss Regime Densities

Using `card_monicDeg_ap_dvd`, `selberg1_ap_irred_le`, and `card_monicDeg_coprime_le` from
`Part25c2BAPRegimes`, establishes all quantitative density bounds for the affine AP family
`M(G) = c + S' * G` (`G ∈ MonicDeg dG`, `IsCoprime c S'`) with **zero log loss** in `deg S'`:
1. `ap_sqfull_tail`: squarefull part tail `≤ 2 * (1 - 2^{-1/2})⁻² * 2^{-hstar/2}`.
2. `ap_j0Smooth_tail`: `j₀`-smooth squarefree tail `≤ 2^{-α D₀} * exp(j₀ * 2^{α j₀})`.
3. `ap_prime_deg_density_le` & `ap_two_primes_deg_density_le`: exact `1/p` and `1/(p₁ p₂)` bounds.
4. `ap_div_irred_card_le`: quotient-irreducible count `≤ 2^{dG - deg B} * phiRatioInv S' / (z + 1)`.
5. `ap_prime_ge_density_le` (Regime 1): `≤ C * (deg S' + Bmax + 1) / (z + 1)` with zero log loss.
6. `ap_two_primes_sum_ge_le` (Regime 4b-i): zero-log-loss two-prime-sum bound.
7. `ap_regime2_density_le` (Regime 2): two-case split (`j₀ ≤ deg Qfn` vs `deg Qfn < j₀`).
-/

namespace Char2Chowla.Part25c2C

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B1
open Char2Chowla.Part24b2B2
open Char2Chowla.Part25c2B
open scoped Classical

/-! ## §1. Basic Affine AP Properties, Squarefull Tail, and `j₀`-Smooth Tail -/

theorem ap_monic_deg_of_lt {dG : ℕ} {c S' : (ZMod 2)[X]} (hSm : S'.Monic)
    (hc : c.natDegree < S'.natDegree + dG) (G : MonicDeg dG) :
    (c + S' * G.1).Monic ∧ (c + S' * G.1).natDegree = S'.natDegree + dG := by
  have hSGm : (S' * G.1).Monic := hSm.mul G.2.1
  have hSGd : (S' * G.1).natDegree = S'.natDegree + dG := by
    rw [Polynomial.natDegree_mul hSm.ne_zero G.2.1.ne_zero, G.2.2]
  have hclt : c.degree < (S' * G.1).degree := by
    rw [Polynomial.degree_eq_natDegree hSGm.ne_zero, hSGd]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hc)
  rw [add_comm]
  exact ⟨hSGm.add_of_left hclt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hSGd]; exact hc), hSGd]⟩

theorem ap_isCoprime_of_cop {c S' G : (ZMod 2)[X]} (hcop : IsCoprime c S') :
    IsCoprime (c + S' * G) S' := by
  obtain ⟨u, v, huv⟩ := hcop
  exact ⟨u, v - u * G, by linear_combination huv⟩

theorem card_monicDeg_ap_dvd_le_one {dG : ℕ} {c S' D : (ZMod 2)[X]}
    (hcop : IsCoprime D S') (hgt : dG < D.natDegree) :
    ((Finset.univ : Finset (MonicDeg dG)).filter (fun G => D ∣ (c + S' * G.1))).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun G₁ h1 G₂ h2 => ?_)
  have hd1 := (Finset.mem_filter.mp h1).2; have hd2 := (Finset.mem_filter.mp h2).2
  have hdiff : D ∣ S' * (G₁.1 + G₂.1) := by
    have hadd := dvd_add hd1 hd2
    have hrew : (c + S' * G₁.1) + (c + S' * G₂.1) = S' * (G₁.1 + G₂.1) := by
      calc (c + S' * G₁.1) + (c + S' * G₂.1) = S' * (G₁.1 + G₂.1) + (c + c) := by ring
        _ = S' * (G₁.1 + G₂.1) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    exact hrew ▸ hadd
  have hGdiff : D ∣ G₁.1 + G₂.1 := hcop.dvd_of_dvd_mul_left hdiff
  by_contra hne
  have h0 : G₁.1 + G₂.1 ≠ 0 := fun h => hne (Subtype.ext (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h))
  have hdeg_lt : (G₁.1 + G₂.1).natDegree < dG := by
    rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
    rw [Polynomial.coeff_add]
    by_cases hkd : k = dG
    · have hc1 : G₁.1.coeff dG = 1 := by simpa [G₁.2.2] using G₁.2.1.coeff_natDegree
      have hc2 : G₂.1.coeff dG = 1 := by simpa [G₂.2.2] using G₂.2.1.coeff_natDegree
      rw [hkd, hc1, hc2]; decide
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G₁.2.2]; omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G₂.2.2]; omega), add_zero]
  have := Polynomial.natDegree_le_of_dvd hGdiff h0; omega

theorem ap_sqfull_tail {dG hstar : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hhs : hstar + S'.natDegree ≤ dG) :
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        hstar < (sqfullPart (c + S' * G.1)).natDegree)).card : ℝ) / (2 : ℝ) ^ dG ≤
      2 * ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2) * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
  set Bad := (Finset.univ : Finset (MonicDeg dG)).filter (fun G => hstar < (sqfullPart (c + S' * G.1)).natDegree)
  set BadLo := Bad.filter (fun G => (sqfullPart (c + S' * G.1)).natDegree ≤ dG)
  set BadHi := Bad.filter (fun G => ¬ (sqfullPart (c + S' * G.1)).natDegree ≤ dG)
  have hcard_split : (Bad.card : ℝ) = (BadLo.card : ℝ) + (BadHi.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Bad)
      (p := fun G => (sqfullPart (c + S' * G.1)).natDegree ≤ dG)).symm
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    dsimp only [r]; rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (by
      have h1 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := by simp
      rw [h1]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num))
  have h1mr_pos : 0 < 1 - r := by linarith
  have hLo : (BadLo.card : ℝ) / (2 : ℝ) ^ dG ≤ (1 - r)⁻¹ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
    have hcov : BadLo ⊆ (Finset.Icc (hstar + 1) dG).biUnion (fun h =>
        ((Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S')).biUnion
          (fun H => (Finset.univ : Finset (MonicDeg dG)).filter (fun G => H.1 ∣ (c + S' * G.1)))) := fun G hG => by
      have hm := Finset.mem_filter.mp hG; have hgt := (Finset.mem_filter.mp hm.1).2
      set H := sqfullPart (c + S' * G.1)
      have hHm : H.Monic := monic_of_ne_zero (sqfullPart_ne_zero _)
      have hHM : H ∣ c + S' * G.1 :=
        ⟨sqfreePart (c + S' * G.1), (eq_sqfreePart_mul_sqfullPart (ap_monic_deg_of_lt hSm hc G).1.ne_zero).trans (mul_comm _ _)⟩
      have hHcop : IsCoprime H S' := by
        obtain ⟨u, v, huv⟩ := ap_isCoprime_of_cop (G := G.1) hcop
        obtain ⟨q, hq⟩ := hHM; exact ⟨u * q, v, by linear_combination huv - u * hq⟩
      exact Finset.mem_biUnion.mpr ⟨H.natDegree, Finset.mem_Icc.mpr ⟨by omega, hm.2⟩,
        Finset.mem_biUnion.mpr ⟨⟨H, hHm, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, sqfullPart_isSquarefull _, hHcop⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHM⟩⟩⟩
    have hcnt : (BadLo.card : ℝ) ≤ ∑ h ∈ Finset.Icc (hstar + 1) dG,
        ((1 - r)⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (dG - h) := by
      have h1 : BadLo.card ≤ ∑ h ∈ Finset.Icc (hstar + 1) dG,
          ∑ H ∈ (Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S'),
            ((Finset.univ : Finset (MonicDeg dG)).filter (fun G => H.1 ∣ (c + S' * G.1))).card :=
        (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))
      have h1R := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at h1R
      refine h1R.trans (Finset.sum_le_sum (fun h hh => ?_))
      have hhd : h ≤ dG := (Finset.mem_Icc.mp hh).2
      have hterm : ∀ H ∈ (Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S'),
          (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => H.1 ∣ (c + S' * G.1))).card : ℝ) = (2 : ℝ) ^ (dG - h) := fun H hH => by
        rw [card_monicDeg_ap_dvd H.2.1 (Finset.mem_filter.mp hH).2.2 (by rw [H.2.2]; exact hhd), H.2.2]; push_cast; rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsub : ((Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S')).card ≤
          ((Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1)).card :=
        Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
      exact (by exact_mod_cast hsub : _ ≤ _).trans (sqfull_monic_card_bound h)
    rw [div_le_iff₀ (by positivity)]
    calc (BadLo.card : ℝ) ≤ ∑ h ∈ Finset.Icc (hstar + 1) dG, (1 - r)⁻¹ * (2 : ℝ) ^ dG * (2 : ℝ) ^ (-(h : ℝ) / 2) :=
          hcnt.trans (Finset.sum_le_sum (fun h hh => by
            have hhd := (Finset.mem_Icc.mp hh).2
            have hpow : (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ (dG - h) = (2 : ℝ) ^ dG * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
              rw [← Real.rpow_natCast (2 : ℝ) (dG - h), ← Real.rpow_natCast (2 : ℝ) dG,
                ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; rw [Nat.cast_sub hhd]; ring
            linarith [show ((1 - r)⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (dG - h) =
              (1 - r)⁻¹ * (2 : ℝ) ^ dG * (2 : ℝ) ^ (-(h : ℝ) / 2) by rw [mul_assoc, hpow]; ring]))
      _ = (1 - r)⁻¹ * (2 : ℝ) ^ dG * ∑ h ∈ Finset.Icc (hstar + 1) dG, (2 : ℝ) ^ (-(h : ℝ) / 2) := by rw [← Finset.mul_sum]
      _ ≤ (1 - r)⁻¹ * (2 : ℝ) ^ dG * ((2 : ℝ) ^ (-(hstar : ℝ) / 2) * (1 - r)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hshift : (∑ h ∈ Finset.Icc (hstar + 1) dG, (2 : ℝ) ^ (-(h : ℝ) / 2)) ≤
              (2 : ℝ) ^ (-(hstar : ℝ) / 2) * ∑ k ∈ Finset.range (dG + 1), r ^ k := by
            rw [Finset.mul_sum]
            have hmaps : ∀ h ∈ Finset.Icc (hstar + 1) dG, h - hstar ∈ Finset.range (dG + 1) := fun h hh =>
              Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega)
            have hinj : ∀ h₁ ∈ Finset.Icc (hstar + 1) dG, ∀ h₂ ∈ Finset.Icc (hstar + 1) dG, h₁ - hstar = h₂ - hstar → h₁ = h₂ := fun h₁ h1 h₂ h2 heq => by
              have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
            have hterm : ∀ h ∈ Finset.Icc (hstar + 1) dG, (2 : ℝ) ^ (-(h : ℝ) / 2) = (2 : ℝ) ^ (-(hstar : ℝ) / 2) * r ^ (h - hstar) := fun h hh => by
              have hge := (Finset.mem_Icc.mp hh).1
              dsimp only [r]; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1; rw [Nat.cast_sub (by omega : hstar ≤ h)]; ring
            calc _ = ∑ h ∈ Finset.Icc (hstar + 1) dG, (2 : ℝ) ^ (-(hstar : ℝ) / 2) * r ^ (h - hstar) := Finset.sum_congr rfl hterm
              _ = ∑ k ∈ (Finset.Icc (hstar + 1) dG).image (· - hstar), (2 : ℝ) ^ (-(hstar : ℝ) / 2) * r ^ k :=
                (Finset.sum_image (f := fun k : ℕ => (2 : ℝ) ^ (-(hstar : ℝ) / 2) * r ^ k) (g := fun h => h - hstar) hinj).symm
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
          exact hshift.trans (mul_le_mul_of_nonneg_left (geom_range_sum_le hr0 hr1 _) (by positivity))
      _ = (1 - r)⁻¹ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) * (2 : ℝ) ^ dG := by ring
  have hHi : (BadHi.card : ℝ) / (2 : ℝ) ^ dG ≤ (1 - r)⁻¹ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
    have hcov : BadHi ⊆ (Finset.Icc (dG + 1) (dG + S'.natDegree)).biUnion (fun h =>
        ((Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S')).biUnion
          (fun H => (Finset.univ : Finset (MonicDeg dG)).filter (fun G => H.1 ∣ (c + S' * G.1)))) := fun G hG => by
      have hm := Finset.mem_filter.mp hG
      set H := sqfullPart (c + S' * G.1)
      have hHm : H.Monic := monic_of_ne_zero (sqfullPart_ne_zero _)
      have hMd := ap_monic_deg_of_lt hSm hc G
      have hHM : H ∣ c + S' * G.1 :=
        ⟨sqfreePart (c + S' * G.1), (eq_sqfreePart_mul_sqfullPart hMd.1.ne_zero).trans (mul_comm _ _)⟩
      have hHle : H.natDegree ≤ dG + S'.natDegree := by
        have := Polynomial.natDegree_le_of_dvd hHM hMd.1.ne_zero; rw [hMd.2] at this; omega
      have hHcop : IsCoprime H S' := by
        obtain ⟨u, v, huv⟩ := ap_isCoprime_of_cop (G := G.1) hcop; obtain ⟨q, hq⟩ := hHM
        exact ⟨u * q, v, by linear_combination huv - u * hq⟩
      exact Finset.mem_biUnion.mpr ⟨H.natDegree, Finset.mem_Icc.mpr ⟨by omega, hHle⟩,
        Finset.mem_biUnion.mpr ⟨⟨H, hHm, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, sqfullPart_isSquarefull _, hHcop⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHM⟩⟩⟩
    have hcnt : (BadHi.card : ℝ) ≤ ∑ h ∈ Finset.Icc (dG + 1) (dG + S'.natDegree), (1 - r)⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2) := by
      have h1 : BadHi.card ≤ ∑ h ∈ Finset.Icc (dG + 1) (dG + S'.natDegree),
          ∑ H ∈ (Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S'),
            ((Finset.univ : Finset (MonicDeg dG)).filter (fun G => H.1 ∣ (c + S' * G.1))).card :=
        (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))
      have h1R := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at h1R
      refine h1R.trans (Finset.sum_le_sum (fun h hh => ?_))
      have hgt : dG < h := (Finset.mem_Icc.mp hh).1
      have hle1 : (∑ H ∈ (Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S'),
          (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => H.1 ∣ (c + S' * G.1))).card : ℝ)) ≤
          (((Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1)).card : ℝ) := by
        calc _ ≤ ∑ _H ∈ (Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S'), (1 : ℝ) :=
              Finset.sum_le_sum (fun H hH => by exact_mod_cast card_monicDeg_ap_dvd_le_one (Finset.mem_filter.mp hH).2.2 (by rw [H.2.2]; exact hgt))
          _ = (((Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S')).card : ℝ) := by simp
          _ ≤ _ := by
              have hsub : ((Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1 ∧ IsCoprime H.1 S')).card ≤
                  ((Finset.univ : Finset (MonicDeg h)).filter (fun H => IsSquarefull H.1)).card :=
                Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
              exact_mod_cast hsub
      exact hle1.trans (sqfull_monic_card_bound h)
    rw [div_le_iff₀ (by positivity)]
    have hsum_hi : (∑ h ∈ Finset.Icc (dG + 1) (dG + S'.natDegree), (2 : ℝ) ^ ((h : ℝ) / 2)) ≤
        (2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) * (1 - r)⁻¹ := by
      have hmaps : ∀ h ∈ Finset.Icc (dG + 1) (dG + S'.natDegree), dG + S'.natDegree - h ∈ Finset.range (S'.natDegree + 1) := fun h hh =>
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega)
      have hinj : ∀ h₁ ∈ Finset.Icc (dG + 1) (dG + S'.natDegree), ∀ h₂ ∈ Finset.Icc (dG + 1) (dG + S'.natDegree),
          dG + S'.natDegree - h₁ = dG + S'.natDegree - h₂ → h₁ = h₂ := fun h₁ h1 h₂ h2 heq => by
        have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
      have hterm : ∀ h ∈ Finset.Icc (dG + 1) (dG + S'.natDegree),
          (2 : ℝ) ^ ((h : ℝ) / 2) = (2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) * r ^ (dG + S'.natDegree - h) := fun h hh => by
        have hle := (Finset.mem_Icc.mp hh).2
        dsimp only [r]; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1; rw [Nat.cast_sub hle]; ring
      calc _ = ∑ k ∈ (Finset.Icc (dG + 1) (dG + S'.natDegree)).image (fun h => dG + S'.natDegree - h),
              (2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) * r ^ k := by
            rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hterm
        _ ≤ ∑ k ∈ Finset.range (S'.natDegree + 1), (2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) * r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => by positivity)
        _ = (2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) * ∑ k ∈ Finset.range (S'.natDegree + 1), r ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ (2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) * (1 - r)⁻¹ :=
            mul_le_mul_of_nonneg_left (geom_range_sum_le hr0 hr1 _) (by positivity)
    have hpow_le : (2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(hstar : ℝ) / 2) * (2 : ℝ) ^ dG := by
      rw [← Real.rpow_natCast (2 : ℝ) dG, ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (hstar : ℝ) + (S'.natDegree : ℝ) ≤ (dG : ℝ) := by exact_mod_cast hhs
      push_cast; linarith
    calc (BadHi.card : ℝ) ≤ (1 - r)⁻¹ * ∑ h ∈ Finset.Icc (dG + 1) (dG + S'.natDegree), (2 : ℝ) ^ ((h : ℝ) / 2) := by
          rw [Finset.mul_sum]; exact hcnt
      _ ≤ (1 - r)⁻¹ * ((2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) * (1 - r)⁻¹) := mul_le_mul_of_nonneg_left hsum_hi (by positivity)
      _ = (1 - r)⁻¹ ^ 2 * (2 : ℝ) ^ (((dG + S'.natDegree : ℕ) : ℝ) / 2) := by ring
      _ ≤ (1 - r)⁻¹ ^ 2 * ((2 : ℝ) ^ (-(hstar : ℝ) / 2) * (2 : ℝ) ^ dG) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = _ := by ring
  rw [hcard_split, add_div]; linarith

private theorem exists_subset_sum_in_window_j0 {j₀ D₀ : ℕ} {T : Finset (ZMod 2)[X]}
    (hT : ∀ P ∈ T, P.natDegree ≤ j₀) (hgt : D₀ < ∑ P ∈ T, P.natDegree) :
    ∃ E ⊆ T, D₀ < (∑ P ∈ E, P.natDegree) ∧ (∑ P ∈ E, P.natDegree) ≤ D₀ + j₀ := by
  induction T using Finset.induction_on with
  | empty => simp at hgt
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hgt
    by_cases hs : D₀ < ∑ P ∈ s, P.natDegree
    · obtain ⟨E, hEs, h1, h2⟩ := ih (fun P hP => hT P (Finset.mem_insert_of_mem hP)) hs
      exact ⟨E, hEs.trans (Finset.subset_insert _ _), h1, h2⟩
    · have ha_le := hT a (Finset.mem_insert_self _ _)
      exact ⟨insert a s, Subset.rfl, by rw [Finset.sum_insert ha]; exact hgt,
        by rw [Finset.sum_insert ha]; omega⟩

theorem ap_j0Smooth_tail {dG j₀ D₀ : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hD0 : D₀ + j₀ ≤ dG) {α : ℝ} (hα0 : 0 < α) :
    (((Finset.univ : Finset (MonicDeg dG)).filter
        (fun G => D₀ < (j0SmoothSqf j₀ (c + S' * G.1)).natDegree)).card : ℝ) / (2 : ℝ) ^ dG ≤
      (2 : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))) := by
  set U := (smoothPrimes j₀).filter (fun P => ¬ (P ∣ S'))
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP => prime_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => monic_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1
  set BadG := (Finset.univ : Finset (MonicDeg dG)).filter (fun G => D₀ < (j0SmoothSqf j₀ (c + S' * G.1)).natDegree)
  set GoodE := U.powerset.filter (fun E => D₀ < (∑ P ∈ E, P.natDegree) ∧ (∑ P ∈ E, P.natDegree) ≤ dG)
  have hcov : BadG ⊆ GoodE.biUnion (fun E => (Finset.univ : Finset (MonicDeg dG)).filter (fun G => (∏ P ∈ E, P) ∣ (c + S' * G.1))) := fun G hG => by
    have hgt := (Finset.mem_filter.mp hG).2
    have hM0 := (ap_monic_deg_of_lt hSm hc G).1.ne_zero
    have hMcop := ap_isCoprime_of_cop (G := G.1) hcop
    set T := (irredSupp (sqfreePart (c + S' * G.1))).filter (fun P => P.natDegree ≤ j₀)
    have hTsub : T ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSupp hm.1
      have hPM : P ∣ c + S' * G.1 := dvd_trans ((dvd_iff_mult_pos hPr (sqfreePart_ne_zero _)).mpr (mult_pos_of_mem_irredSupp hm.1))
        ⟨sqfullPart (c + S' * G.1), eq_sqfreePart_mul_sqfullPart hM0⟩
      exact Finset.mem_filter.mpr ⟨mem_smoothPrimes.mpr ⟨hPr.irreducible, hm.2⟩, fun hPS => hPr.not_isUnit (hMcop.isUnit_of_dvd' hPM hPS)⟩
    have hTdeg : (j0SmoothSqf j₀ (c + S' * G.1)).natDegree = ∑ P ∈ T, P.natDegree :=
      Polynomial.natDegree_prod_of_monic T _ (fun P hP => hUmon P (hTsub hP))
    obtain ⟨E, hET, hEgt, hEle⟩ := exists_subset_sum_in_window_j0 (fun P hP => (Finset.mem_filter.mp hP).2) (hTdeg ▸ hgt)
    have hEU : E ⊆ U := hET.trans hTsub
    have hEdvd : (∏ P ∈ E, P) ∣ c + S' * G.1 := by
      rw [prod_primes_dvd_iff E (fun P hP => hUpr P (hEU hP))]
      intro P hP
      have hP1 := (Finset.mem_filter.mp (hET hP)).1
      exact dvd_trans ((dvd_iff_mult_pos (prime_of_mem_irredSupp hP1) (sqfreePart_ne_zero _)).mpr (mult_pos_of_mem_irredSupp hP1))
        ⟨sqfullPart (c + S' * G.1), eq_sqfreePart_mul_sqfullPart hM0⟩
    exact Finset.mem_biUnion.mpr ⟨E, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEU, hEgt, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEdvd⟩⟩
  have hsum_le : (BadG.card : ℝ) / (2 : ℝ) ^ dG ≤ ∑ E ∈ GoodE, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : BadG.card ≤ ∑ E ∈ GoodE, ((Finset.univ : Finset (MonicDeg dG)).filter (fun G => (∏ P ∈ E, P) ∣ (c + S' * G.1))).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h1R := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at h1R
    refine h1R.trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum (fun E hE => ?_)
    have hEm := Finset.mem_filter.mp hE; have hEU := Finset.mem_powerset.mp hEm.1
    have hDm : (∏ P ∈ E, P).Monic := Polynomial.monic_prod_of_monic E _ (fun P hP => hUmon P (hEU hP))
    have hDd : (∏ P ∈ E, P).natDegree = ∑ P ∈ E, P.natDegree := Polynomial.natDegree_prod_of_monic E _ (fun P hP => hUmon P (hEU hP))
    have hDcop : IsCoprime (∏ P ∈ E, P) S' := IsCoprime.prod_left (fun P hP =>
      (hUpr P (hEU hP)).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hEU hP)).2)
    rw [card_monicDeg_ap_dvd hDm hDcop (by rw [hDd]; exact hEm.2.2), hDd]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have h2eq : (2 : ℝ) ^ dG = (2 : ℝ) ^ (dG - ∑ P ∈ E, P.natDegree) * (2 : ℝ) ^ (∑ P ∈ E, P.natDegree) := by
      rw [← pow_add, Nat.sub_add_cancel hEm.2.2]
    push_cast; rw [h2eq]; field_simp; exact le_rfl
  -- Standard Rankin bound matching `Part24b2A.rankin_j0_smooth_tail`
  have hrankin : (∑ E ∈ GoodE, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ (-α * (D₀ : ℝ)) * ∑ E ∈ (smoothPrimes j₀).powerset, (2 : ℝ) ^ ((α - 1) * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    have hpt : ∀ E ∈ GoodE, (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (-α * (D₀ : ℝ)) * (2 : ℝ) ^ ((α - 1) * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) := fun E hE => by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : (D₀ : ℝ) ≤ ((∑ P ∈ E, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_filter.mp hE).2.1
      nlinarith
    exact (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun E hE => Finset.mem_powerset.mpr ((Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1).trans (Finset.filter_subset _ _)))
      (fun _ _ _ => by positivity))
  have hprod : (∑ E ∈ (smoothPrimes j₀).powerset, (2 : ℝ) ^ ((α - 1) * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ))) ≤
      Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))) := by
    have heq : (∑ E ∈ (smoothPrimes j₀).powerset, (2 : ℝ) ^ ((α - 1) * ((∑ P ∈ E, P.natDegree : ℕ) : ℝ))) =
        ∏ P ∈ smoothPrimes j₀, (1 + (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl (fun E _ => ?_)
      rw [Nat.cast_sum, Finset.mul_sum, Real.rpow_sum_of_pos (by norm_num)]
    rw [heq]
    have hfac : ∀ P ∈ smoothPrimes j₀, 1 + (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) ≤
        Real.exp ((2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := fun P _ => by linarith [Real.add_one_le_exp ((2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))]
    have hsumP : (∑ P ∈ smoothPrimes j₀, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) ≤ (j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ)) := by
      have hsub : smoothPrimes j₀ ⊆ (Finset.Icc 1 j₀).biUnion monicIrredFinset := fun P hP => by
        have hm := mem_smoothPrimes.mp hP
        exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨Irreducible.natDegree_pos hm.1, hm.2⟩,
          mem_monicIrredFinset.mpr ⟨hm.1, rfl⟩⟩
      calc _ ≤ ∑ P ∈ (Finset.Icc 1 j₀).biUnion monicIrredFinset, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = ∑ j ∈ Finset.Icc 1 j₀, ∑ P ∈ monicIrredFinset j, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
            rw [Finset.sum_biUnion]; intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
            exact hne ((mem_monicIrredFinset.mp h1).2.symm.trans (mem_monicIrredFinset.mp h2).2)
        _ ≤ ∑ _j ∈ Finset.Icc 1 j₀, (2 : ℝ) ^ (α * (j₀ : ℝ)) := Finset.sum_le_sum (fun j hj => by
            have hj1 := (Finset.mem_Icc.mp hj).1; have hjle := (Finset.mem_Icc.mp hj).2
            rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinset.mp hP).2]), Finset.sum_const, nsmul_eq_mul]
            change (I2 j : ℝ) * (2 : ℝ) ^ ((α - 1) * (j : ℝ)) ≤ _
            have hI2 : (I2 j : ℝ) ≤ (2 : ℝ) ^ (j : ℝ) := by
              have h1 := I2_upper_bound hj1; have hjR : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
              nlinarith [show (0 : ℝ) ≤ (I2 j : ℝ) by positivity]
            calc (I2 j : ℝ) * (2 : ℝ) ^ ((α - 1) * (j : ℝ))
                ≤ (2 : ℝ) ^ (j : ℝ) * (2 : ℝ) ^ ((α - 1) * (j : ℝ)) := mul_le_mul_of_nonneg_right hI2 (by positivity)
              _ = (2 : ℝ) ^ (α * (j : ℝ)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
              _ ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast hjle) hα0.le))
        _ = (j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show j₀ + 1 - 1 = j₀ by omega]
    calc _ ≤ ∏ P ∈ smoothPrimes j₀, Real.exp ((2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac
      _ = Real.exp (∑ P ∈ smoothPrimes j₀, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))) := Real.exp_le_exp.mpr hsumP
  exact hsum_le.trans (hrankin.trans (mul_le_mul_of_nonneg_left hprod (by positivity)))

/-! ## §2. Exact 1-Prime, 2-Prime, and Quotient-Irreducible AP Densities -/

theorem ap_prime_deg_density_le {dG p : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hp1 : 1 ≤ p) (hpd : p ≤ dG) :
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p)).card : ℝ) / (2 : ℝ) ^ dG ≤ 1 / (p : ℝ) := by
  set Ps := (monicIrredFinset p).filter (fun P => ¬ (P ∣ S'))
  have hcov : ((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p)) ⊆
      Ps.biUnion (fun P => (Finset.univ : Finset (MonicDeg dG)).filter (fun G => P ∣ (c + S' * G.1))) := fun G hG => by
    obtain ⟨P, hP, hPd⟩ : ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hG
    have hPr := prime_of_mem_irredSupp hP
    have hM0 := (ap_monic_deg_of_lt hSm hc G).1.ne_zero
    have hPM := (dvd_iff_mult_pos hPr hM0).mpr (mult_pos_of_mem_irredSupp hP)
    have hMcop := ap_isCoprime_of_cop (G := G.1) hcop
    exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨mem_monicIrredFinset.mpr ⟨hPr.irreducible, hPd⟩,
      fun hPS => hPr.not_isUnit (hMcop.isUnit_of_dvd' hPM hPS)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPM⟩⟩
  have h1 : (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p)).card : ℝ) ≤ (I2 p : ℝ) * (2 : ℝ) ^ (dG - p) := by
    have hnat : ((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
          ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p)).card ≤
        ∑ P ∈ Ps, ((Finset.univ : Finset (MonicDeg dG)).filter (fun G => P ∣ (c + S' * G.1))).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hR : _ ≤ _ := (Nat.cast_le (α := ℝ)).mpr hnat
    refine hR.trans ?_
    rw [Nat.cast_sum]
    have hterm : ∀ P ∈ Ps, (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => P ∣ (c + S' * G.1))).card : ℝ) = (2 : ℝ) ^ (dG - p) := fun P hP => by
      have hm := Finset.mem_filter.mp hP; have hmi := mem_monicIrredFinset.mp hm.1
      have hPr := irreducible_iff_prime_zmod2.mp hmi.1
      rw [card_monicDeg_ap_dvd (monic_of_ne_zero hPr.ne_zero)
        (hPr.irreducible.coprime_iff_not_dvd.mpr hm.2) (by rw [hmi.2]; exact hpd), hmi.2]; push_cast; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [div_le_div_iff₀ (by positivity) hp_pos, one_mul]
  have hI2 := I2_upper_bound hp1; rw [Real.rpow_natCast] at hI2
  calc _ ≤ (I2 p : ℝ) * (2 : ℝ) ^ (dG - p) * (p : ℝ) := mul_le_mul_of_nonneg_right h1 hp_pos.le
    _ = ((p : ℝ) * (I2 p : ℝ)) * (2 : ℝ) ^ (dG - p) := by ring
    _ ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ (dG - p) := mul_le_mul_of_nonneg_right hI2 (by positivity)
    _ = (2 : ℝ) ^ dG := by rw [← pow_add, Nat.add_sub_of_le hpd]

theorem ap_two_primes_deg_density_le {dG p₁ p₂ : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hp1 : 1 ≤ p₁) (hp2 : 1 ≤ p₂) (hsum : p₁ + p₂ ≤ dG) :
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) / (2 : ℝ) ^ dG ≤
      1 / ((p₁ : ℝ) * (p₂ : ℝ)) := by
  set Ps1 := (monicIrredFinset p₁).filter (fun P => ¬ (P ∣ S'))
  set Ps2 := (monicIrredFinset p₂).filter (fun P => ¬ (P ∣ S'))
  set Pairs := (Ps1 ×ˢ Ps2).filter (fun q => q.1 ≠ q.2)
  have hcov : ((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)) ⊆
      Pairs.biUnion (fun q => (Finset.univ : Finset (MonicDeg dG)).filter (fun G => q.1 * q.2 ∣ (c + S' * G.1))) := fun G hG => by
    obtain ⟨P₁, hP1, P₂, hP2, hne, hd1, hd2⟩ : ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
        P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂ := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hG
    have hPr1 := prime_of_mem_irredSupp hP1; have hPr2 := prime_of_mem_irredSupp hP2
    have hM0 := (ap_monic_deg_of_lt hSm hc G).1.ne_zero; have hMcop := ap_isCoprime_of_cop (G := G.1) hcop
    have h1M := (dvd_iff_mult_pos hPr1 hM0).mpr (mult_pos_of_mem_irredSupp hP1)
    have h2M := (dvd_iff_mult_pos hPr2 hM0).mpr (mult_pos_of_mem_irredSupp hP2)
    have hcop12 : IsCoprime P₁ P₂ := hPr1.irreducible.coprime_iff_not_dvd.mpr
      (fun hd => hne (prime_dvd_prime_eq hPr1 hPr2 hd))
    exact Finset.mem_biUnion.mpr ⟨(P₁, P₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨mem_monicIrredFinset.mpr ⟨hPr1.irreducible, hd1⟩, fun h => hPr1.not_isUnit (hMcop.isUnit_of_dvd' h1M h)⟩,
      Finset.mem_filter.mpr ⟨mem_monicIrredFinset.mpr ⟨hPr2.irreducible, hd2⟩, fun h => hPr2.not_isUnit (hMcop.isUnit_of_dvd' h2M h)⟩⟩, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcop12.mul_dvd h1M h2M⟩⟩
  have h1 : (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
          P₁ ≠ P₂ ∧ P₁.natDegree = p₁ ∧ P₂.natDegree = p₂)).card : ℝ) ≤ (I2 p₁ : ℝ) * (I2 p₂ : ℝ) * (2 : ℝ) ^ (dG - (p₁ + p₂)) := by
    have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hR : _ ≤ _ := (Nat.cast_le (α := ℝ)).mpr hnat
    refine hR.trans ?_
    rw [Nat.cast_sum]
    have hterm : ∀ q ∈ Pairs, (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => q.1 * q.2 ∣ (c + S' * G.1))).card : ℝ) =
        (2 : ℝ) ^ (dG - (p₁ + p₂)) := fun q hq => by
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      have h1m := Finset.mem_filter.mp hm.1; have h2m := Finset.mem_filter.mp hm.2
      have hi1 := mem_monicIrredFinset.mp h1m.1; have hi2 := mem_monicIrredFinset.mp h2m.1
      have hPr1 := irreducible_iff_prime_zmod2.mp hi1.1; have hPr2 := irreducible_iff_prime_zmod2.mp hi2.1
      have hm1 := monic_of_ne_zero hPr1.ne_zero; have hm2 := monic_of_ne_zero hPr2.ne_zero
      have hdeg : (q.1 * q.2).natDegree = p₁ + p₂ := by
        rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, hi1.2, hi2.2]
      have hqcop : IsCoprime (q.1 * q.2) S' := IsCoprime.mul_left
        (hPr1.irreducible.coprime_iff_not_dvd.mpr h1m.2)
        (hPr2.irreducible.coprime_iff_not_dvd.mpr h2m.2)
      rw [card_monicDeg_ap_dvd (hm1.mul hm2) hqcop (by rw [hdeg]; exact hsum), hdeg]; push_cast; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard : Pairs.card ≤ I2 p₁ * I2 p₂ := by
      calc Pairs.card ≤ (Ps1 ×ˢ Ps2).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Ps1.card * Ps2.card := Finset.card_product _ _
        _ ≤ I2 p₁ * I2 p₂ := Nat.mul_le_mul (Finset.card_le_card (Finset.filter_subset _ _))
            (Finset.card_le_card (Finset.filter_subset _ _))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hp1p : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 0 < p₁)
  have hp2p : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (by omega : 0 < p₂)
  rw [div_le_div_iff₀ (by positivity) (mul_pos hp1p hp2p), one_mul]
  have hI1 := I2_upper_bound hp1; have hI2 := I2_upper_bound hp2
  rw [Real.rpow_natCast] at hI1 hI2
  calc _ ≤ ((I2 p₁ : ℝ) * (I2 p₂ : ℝ) * (2 : ℝ) ^ (dG - (p₁ + p₂))) * ((p₁ : ℝ) * (p₂ : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((p₁ : ℝ) * (I2 p₁ : ℝ)) * ((p₂ : ℝ) * (I2 p₂ : ℝ)) * (2 : ℝ) ^ (dG - (p₁ + p₂)) := by ring
    _ ≤ ((2 : ℝ) ^ p₁ * (2 : ℝ) ^ p₂) * (2 : ℝ) ^ (dG - (p₁ + p₂)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hI1 hI2 (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ dG := by rw [← pow_add, ← pow_add, Nat.add_sub_of_le hsum]

/-- **Quotient-irreducible AP Selberg bound**: for monic `B` coprime to `S'` with `deg B ≤ dG`
and `2 * z ≤ dG - deg B`, at most `2^{dG - deg B} * phiRatioInv S' / (z + 1)` values `G ∈ MonicDeg dG`
have `B ∣ c + S' * G` and `(c + S' * G) /ₘ B` irreducible of degree `> z`. -/
theorem ap_div_irred_card_le {dG z : ℕ} {c S' B : (ZMod 2)[X]}
    (hSm : S'.Monic) (hBm : B.Monic) (hBcop : IsCoprime B S')
    (hBd : B.natDegree ≤ dG) (hzN : 2 * z ≤ dG - B.natDegree) :
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        B ∣ (c + S' * G.1) ∧ Irreducible ((c + S' * G.1) /ₘ B) ∧ z < ((c + S' * G.1) /ₘ B).natDegree)).card : ℝ) ≤
      (2 : ℝ) ^ (dG - B.natDegree) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) := by
  set Fib := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    B ∣ (c + S' * G.1) ∧ Irreducible ((c + S' * G.1) /ₘ B) ∧ z < ((c + S' * G.1) /ₘ B).natDegree)
  by_cases hemp : Fib.Nonempty
  · obtain ⟨G₀, hG₀⟩ := hemp
    have hB0 := (Finset.mem_filter.mp hG₀).2.1
    set N := dG - B.natDegree
    set P₀ := (c + S' * G₀.1) /ₘ B
    have hBP₀ : B * P₀ = c + S' * G₀.1 := by
      obtain ⟨q, hq⟩ := hB0; dsimp only [P₀]; rw [hq, Polynomial.mul_divByMonic_cancel_left _ hBm]
    set c' := P₀ + S' * Polynomial.X ^ N
    have hex_H : ∀ G ∈ Fib, ∃ H : MonicDeg N, G.1 + G₀.1 = B * (H.1 + Polynomial.X ^ N) ∧
        (c + S' * G.1) /ₘ B = c' + S' * H.1 := fun G hG => by
      have hm := (Finset.mem_filter.mp hG).2
      have hdiff : B ∣ S' * (G.1 + G₀.1) := by
        have hadd := dvd_add hm.1 hB0
        have hrew : (c + S' * G.1) + (c + S' * G₀.1) = S' * (G.1 + G₀.1) := by
          calc _ = S' * (G.1 + G₀.1) + (c + c) := by ring
            _ = _ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        exact hrew ▸ hadd
      obtain ⟨t, ht⟩ := hBcop.dvd_of_dvd_mul_left hdiff
      have ht_lt : t.degree < (Polynomial.X ^ N : (ZMod 2)[X]).degree := by
        rw [Polynomial.degree_X_pow]
        by_cases ht0 : t = 0
        · rw [ht0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hG0 : G.1 + G₀.1 ≠ 0 := fun h0 => mul_ne_zero hBm.ne_zero ht0 (ht.symm.trans h0)
          have hGlt : (G.1 + G₀.1).natDegree < dG := by
            rw [Polynomial.natDegree_lt_iff_degree_lt hG0, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
            rw [Polynomial.coeff_add]
            by_cases hkd : k = dG
            · have hc1 : G.1.coeff dG = 1 := by simpa [G.2.2] using G.2.1.coeff_natDegree
              have hc2 : G₀.1.coeff dG = 1 := by simpa [G₀.2.2] using G₀.2.1.coeff_natDegree
              rw [hkd, hc1, hc2]; decide
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G.2.2]; omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G₀.2.2]; omega), add_zero]
          rw [ht, Polynomial.natDegree_mul hBm.ne_zero ht0] at hGlt
          have htlt : t.natDegree < N := by dsimp only [N]; omega
          rw [Polynomial.degree_eq_natDegree ht0]; exact_mod_cast htlt
      have hHmon : (Polynomial.X ^ N + t).Monic ∧ (Polynomial.X ^ N + t).natDegree = N := by
        refine ⟨(Polynomial.monic_X_pow N).add_of_left ht_lt, ?_⟩
        by_cases hN0 : N = 0
        · have ht0 : t = 0 := by
            by_contra hne; rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_X_pow, hN0] at ht_lt
            exact absurd (WithBot.coe_lt_coe.mp ht_lt) (Nat.not_lt_zero _)
          rw [hN0, ht0, add_zero, pow_zero, Polynomial.natDegree_one]
        · have htn : t.natDegree < N := by
            by_cases ht0 : t = 0
            · rw [ht0, Polynomial.natDegree_zero]; omega
            · rw [Polynomial.degree_eq_natDegree ht0, Polynomial.degree_X_pow] at ht_lt; exact WithBot.coe_lt_coe.mp ht_lt
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact htn), Polynomial.natDegree_X_pow]
      refine ⟨⟨Polynomial.X ^ N + t, hHmon⟩, ?_, ?_⟩
      · have hrew : (Polynomial.X ^ N + t) + Polynomial.X ^ N = t := by
          calc _ = t + (Polynomial.X ^ N + Polynomial.X ^ N) := by ring
            _ = t := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        rw [hrew]; exact ht
      · apply mul_left_cancel₀ hBm.ne_zero
        have hBq : B * ((c + S' * G.1) /ₘ B) = c + S' * G.1 := by
          obtain ⟨q, hq⟩ := hm.1; rw [hq, Polynomial.mul_divByMonic_cancel_left _ hBm]
        rw [hBq, mul_add, mul_add, hBP₀]
        have hGG₀ : G.1 = G₀.1 + B * t := by
          calc G.1 = (G.1 + G₀.1) + G₀.1 := by rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
            _ = G₀.1 + B * t := by rw [ht, add_comm]
        rw [hGG₀]; dsimp only [c']
        linear_combination -B * S' * Polynomial.X ^ N * Char2Chowla.Part17d.two_eq_zero_poly
    have hinj : Fib.card ≤ ((Finset.univ : Finset (MonicDeg N)).filter
        (fun H => Irreducible (c' + S' * H.1) ∧ z < (c' + S' * H.1).natDegree)).card := by
      let f : MonicDeg dG → MonicDeg N := fun G => if h : G ∈ Fib then Classical.choose (hex_H G h) else ⟨Polynomial.X ^ N, Polynomial.monic_X_pow N, Polynomial.natDegree_X_pow N⟩
      refine Finset.card_le_card_of_injOn f (fun G hG => ?_) (fun G₁ h1 G₂ h2 heq => ?_)
      · have hm := Finset.mem_coe.mp hG
        have hf : f G = Classical.choose (hex_H G hm) := dite_eq_left hm
        have hsp := (Classical.choose_spec (hex_H G hm)).2
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [hf, ← hsp]; exact (Finset.mem_filter.mp hm).2.2
      · have hm1 := Finset.mem_coe.mp h1; have hm2 := Finset.mem_coe.mp h2
        have hsp1 := (Classical.choose_spec (hex_H G₁ hm1)).1
        have hsp2 := (Classical.choose_spec (hex_H G₂ hm2)).1
        have hfeq : Classical.choose (hex_H G₁ hm1) = Classical.choose (hex_H G₂ hm2) := by
          dsimp only [f] at heq; rw [dite_eq_left hm1, dite_eq_left hm2] at heq; exact heq
        rw [hfeq, ← hsp2] at hsp1
        exact Subtype.ext (add_right_cancel hsp1)
    exact (by exact_mod_cast hinj : (Fib.card : ℝ) ≤ _).trans (selberg1_ap_irred_le (c := c') hSm hzN)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have := phiRatioInv_pos S'; positivity

/-! ## §3. Zero-Log-Loss AP Regime 1 & Regime 4b-i Densities -/

private theorem nat_log_cube_le (n : ℕ) :
    ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ) ^ 3 ≤ 32 * ((n + 1 : ℕ) : ℝ) := by
  set k := Nat.log 2 (n + 2) + 1
  have hk_pow : 2 ^ (k - 1) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hcube : ∀ m : ℕ, 1 ≤ m → m ^ 3 ≤ 16 * 2 ^ (m - 1) := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      have h1 : t = 1 ∨ t = 2 ∨ t = 3 ∨ 4 ≤ t := by omega
      rcases h1 with rfl | rfl | rfl | h4
      · norm_num
      · norm_num
      · norm_num
      · have hstep : (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
          have hsq : 4 * t ^ 2 ≤ t ^ 3 := by nlinarith
          nlinarith
        have h2eq : 2 ^ (t + 1 - 1) = 2 * 2 ^ (t - 1) := by
          rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ, mul_comm]
        rw [h2eq]; nlinarith
  have hnat : k ^ 3 ≤ 32 * (n + 1) := by
    have hc := hcube k (by omega)
    have : n + 2 ≤ 2 * (n + 1) := by omega
    nlinarith
  exact_mod_cast hnat

/-- **Zero-log-loss AP Regime 1 density**: for any `A` with `A ≤ dG + deg S'` and `Bmax := dG + deg S' - A`,
if `2 * Bmax + 2 ≤ dG` and `2 ≤ A`, then
`Pr_G[∃ P ∈ irredSupp (c + S' * G), A ≤ deg P] ≤ (3072 * (deg S' + 1) + 6 * (Bmax + 1)) / (min ((dG - Bmax) / 2) (A - 1) + 1)`. -/
theorem ap_prime_ge_density_le {dG A : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hA2 : 2 ≤ A) (hAle : A ≤ dG + S'.natDegree) (hBcap : dG + S'.natDegree - A + 2 ≤ dG) :
    let Bmax := dG + S'.natDegree - A
    let z := min ((dG - Bmax) / 2) (A - 1)
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), A ≤ P.natDegree)).card : ℝ) / (2 : ℝ) ^ dG ≤
      (3072 * ((S'.natDegree + 1 : ℕ) : ℝ) + 6 * ((Bmax + 1 : ℕ) : ℝ)) / ((z + 1 : ℕ) : ℝ) := by
  intro Bmax z
  set kS := Nat.log 2 (S'.natDegree + 2) + 1
  have hz_lt_A : z < A := by dsimp only [z]; omega
  have hcov : ((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), A ≤ P.natDegree)) ⊆
      (Finset.range (Bmax + 1)).biUnion (fun b =>
        ((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).biUnion (fun B =>
          (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
            B.1 ∣ (c + S' * G.1) ∧ Irreducible ((c + S' * G.1) /ₘ B.1) ∧ z < ((c + S' * G.1) /ₘ B.1).natDegree))) := fun G hG => by
    obtain ⟨P, hP, hPA⟩ : ∃ P ∈ irredSupp (c + S' * G.1), A ≤ P.natDegree := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hG
    have hPr := prime_of_mem_irredSupp hP
    have hMd := ap_monic_deg_of_lt hSm hc G
    have hPM := (dvd_iff_mult_pos hPr hMd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
    obtain ⟨B, hB⟩ := hPM
    have hBm : B.Monic := monic_of_ne_zero (fun h0 => hMd.1.ne_zero (by rw [hB, h0, mul_zero]))
    have hBd : B.natDegree = dG + S'.natDegree - P.natDegree := by
      have h1 := hMd.2; rw [hB, Polynomial.natDegree_mul hPr.ne_zero hBm.ne_zero] at h1; omega
    have hBcop : IsCoprime B S' := by
      obtain ⟨u, v, huv⟩ := ap_isCoprime_of_cop (G := G.1) hcop
      exact ⟨u * P, v, by linear_combination huv - u * hB⟩
    have hdivP : (c + S' * G.1) /ₘ B = P := by
      rw [hB, mul_comm, Polynomial.mul_divByMonic_cancel_left _ hBm]
    exact Finset.mem_biUnion.mpr ⟨B.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨⟨B, hBm, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBcop⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨P, by rw [hB, mul_comm]⟩, by rw [hdivP]; exact hPr.irreducible, by rw [hdivP]; omega⟩⟩⟩
  have h1 : (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), A ≤ P.natDegree)).card : ℝ) ≤
      ∑ b ∈ Finset.range (Bmax + 1),
        (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ) *
          ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) := by
    have hnat := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))
    have hR : _ ≤ _ := (Nat.cast_le (α := ℝ)).mpr hnat
    push_cast at hR
    refine hR.trans (Finset.sum_le_sum (fun b hb => ?_))
    have hble : b ≤ Bmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    calc _ ≤ ∑ _B ∈ (Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S'),
            ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun B hB => by
            have h := ap_div_irred_card_le (dG := dG) (z := z) (c := c) hSm B.2.1 (Finset.mem_filter.mp hB).2
              (by rw [B.2.2]; omega) (by rw [B.2.2]; dsimp only [z]; omega)
            rwa [B.2.2] at h)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  -- Split `b < 8 * kS` vs `8 * kS ≤ b`
  have hterm : ∀ b ∈ Finset.range (Bmax + 1),
      (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ) *
        ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) ≤
      (if b < 8 * kS then (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)
       else 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) := fun b hb => by
    have hble : b ≤ Bmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have h2eq : (2 : ℝ) ^ b * (2 : ℝ) ^ (dG - b) = (2 : ℝ) ^ dG := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    split_ifs with hlt
    · have hcb : (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ) ≤ (2 : ℝ) ^ b := by
        have := Finset.card_le_card (Finset.filter_subset (fun B : MonicDeg b => IsCoprime B.1 S') Finset.univ)
        rw [Finset.card_univ, card_monic_deg_zmod2] at this; exact_mod_cast this
      calc _ ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcb (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
        _ = ((2 : ℝ) ^ b * (2 : ℝ) ^ (dG - b)) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) := by ring
        _ = _ := by rw [h2eq]
    · push Not at hlt
      have hcb := card_monicDeg_coprime_le hSm hlt
      calc _ ≤ (6 * (2 : ℝ) ^ b / phiRatioInv S') * ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcb (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
        _ = 6 * ((2 : ℝ) ^ b * (2 : ℝ) ^ (dG - b)) / ((z + 1 : ℕ) : ℝ) := by
            have hne := (phiRatioInv_pos S').ne'; field_simp [hne]
        _ = _ := by rw [h2eq]
  have hsum_le : (∑ b ∈ Finset.range (Bmax + 1),
        if b < 8 * kS then (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)
        else 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) ≤
      (3072 * ((S'.natDegree + 1 : ℕ) : ℝ) + 6 * ((Bmax + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ) := by
    have hsplit : ∀ b ∈ Finset.range (Bmax + 1),
        (if b < 8 * kS then (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) else 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) ≤
        (if b < 8 * kS then (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) else 0) + 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ) := fun b _ => by
      have hphi := (phiRatioInv_pos S').le; split_ifs <;> linarith [show (0 : ℝ) ≤ 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ) by positivity]
    calc _ ≤ (∑ b ∈ Finset.range (Bmax + 1), if b < 8 * kS then (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) else 0) +
            ∑ _b ∈ Finset.range (Bmax + 1), 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hsplit
      _ ≤ (8 * (kS : ℝ)) * ((2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) +
            ((Bmax + 1 : ℕ) : ℝ) * (6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) := by
          refine add_le_add ?_ (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
          have hsub : (Finset.range (Bmax + 1)).filter (· < 8 * kS) ⊆ Finset.range (8 * kS) :=
            fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
          have hcle := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
          exact_mod_cast hcle
      _ ≤ 3072 * ((S'.natDegree + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) +
            6 * ((Bmax + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) := by
          refine add_le_add ?_ (by ring_nf; rfl)
          have hphi_le := phiRatioInv_le hSm.ne_zero
          have hcube := nat_log_cube_le S'.natDegree
          have hprod_le : 8 * (kS : ℝ) * phiRatioInv S' ≤ 3072 * ((S'.natDegree + 1 : ℕ) : ℝ) := by
            have h1' : 8 * (kS : ℝ) * phiRatioInv S' ≤ 96 * (kS : ℝ) ^ 3 := by
              have hkn : (0 : ℝ) ≤ (kS : ℝ) := Nat.cast_nonneg _
              nlinarith [hphi_le]
            linarith [hcube]
          calc 8 * (kS : ℝ) * ((2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ))
              = (8 * (kS : ℝ) * phiRatioInv S') * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) := by ring
            _ ≤ 3072 * ((S'.natDegree + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = _ := by ring
  have htot := h1.trans ((Finset.sum_le_sum hterm).trans hsum_le)
  have hzpos : (0 : ℝ) < ((z + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hzpos] at htot
  linarith

private theorem ap_two_primes_sum_ge_lo {dG mAP : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hm30 : 30 ≤ mAP) (_hm_le : mAP ≤ dG + 1) :
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
          P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
          mAP ≤ P₁.natDegree + P₂.natDegree ∧ P₁.natDegree + P₂.natDegree ≤ dG)).card : ℝ) / (2 : ℝ) ^ dG ≤
      ((dG + 1 - mAP : ℕ) : ℝ) * (dG : ℝ) / ((mAP / 3 : ℕ) : ℝ) ^ 2 := by
  set BadLo := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
      P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
      mAP ≤ P₁.natDegree + P₂.natDegree ∧ P₁.natDegree + P₂.natDegree ≤ dG)
  set Pairs := (Finset.Icc (mAP / 3) dG ×ˢ Finset.Icc (mAP / 3) dG).filter (fun q => mAP ≤ q.1 + q.2 ∧ q.1 + q.2 ≤ dG)
  have hcov : BadLo ⊆ Pairs.biUnion (fun q => (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1), P₁ ≠ P₂ ∧ P₁.natDegree = q.1 ∧ P₂.natDegree = q.2)) := fun G hG => by
    obtain ⟨P₁, h1, P₂, h2, hne, ha, hb, hsum, hle⟩ : ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
        P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
        mAP ≤ P₁.natDegree + P₂.natDegree ∧ P₁.natDegree + P₂.natDegree ≤ dG := by
      simpa only [BadLo, Finset.mem_filter, Finset.mem_univ, true_and] using hG
    exact Finset.mem_biUnion.mpr ⟨(P₁.natDegree, P₂.natDegree),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, by omega⟩, Finset.mem_Icc.mpr ⟨hb, by omega⟩⟩, hsum, hle⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, P₁, h1, P₂, h2, hne, rfl, rfl⟩⟩
  have hcard_P : Pairs.card ≤ (dG + 1 - mAP) * dG := by
    have hsubP : Pairs ⊆ (Finset.Icc mAP dG).biUnion (fun s => (Finset.Icc 1 dG).image (fun p₁ => (p₁, s - p₁))) := fun q hq => by
      have hm := Finset.mem_filter.mp hq; have hp := Finset.mem_product.mp hm.1
      have h1 := Finset.mem_Icc.mp hp.1; have h2 := Finset.mem_Icc.mp hp.2
      exact Finset.mem_biUnion.mpr ⟨q.1 + q.2, Finset.mem_Icc.mpr hm.2,
        Finset.mem_image.mpr ⟨q.1, Finset.mem_Icc.mpr ⟨by omega, h1.2⟩, Prod.ext rfl (by omega)⟩⟩
    calc Pairs.card ≤ ∑ _s ∈ Finset.Icc mAP dG, ((Finset.Icc 1 dG).image (fun p₁ => (p₁, _s - p₁))).card :=
          (Finset.card_le_card hsubP).trans Finset.card_biUnion_le
      _ ≤ ∑ _s ∈ Finset.Icc mAP dG, dG := Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (by simp [Nat.card_Icc]))
      _ = (dG + 1 - mAP) * dG := by rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  have h1R : (BadLo.card : ℝ) / (2 : ℝ) ^ dG ≤ ∑ q ∈ Pairs, 1 / ((q.1 : ℝ) * (q.2 : ℝ)) := by
    have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    calc (BadLo.card : ℝ) / (2 : ℝ) ^ dG
        ≤ (∑ q ∈ Pairs, (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
            ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1), P₁ ≠ P₂ ∧ P₁.natDegree = q.1 ∧ P₂.natDegree = q.2)).card : ℝ)) / (2 : ℝ) ^ dG :=
          div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      _ = ∑ q ∈ Pairs, (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
            ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1), P₁ ≠ P₂ ∧ P₁.natDegree = q.1 ∧ P₂.natDegree = q.2)).card : ℝ) / (2 : ℝ) ^ dG :=
          Finset.sum_div _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun q hq => by
          have hm := Finset.mem_filter.mp hq; have hp := Finset.mem_product.mp hm.1
          have h1 := Finset.mem_Icc.mp hp.1; have h2 := Finset.mem_Icc.mp hp.2
          exact ap_two_primes_deg_density_le hSm hcop hc (by omega) (by omega) hm.2.2)
  have hmb3_pos : (0 : ℝ) < ((mAP / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mAP / 3)
  calc (BadLo.card : ℝ) / (2 : ℝ) ^ dG
      ≤ ∑ _q ∈ Pairs, 1 / ((mAP / 3 : ℕ) : ℝ) ^ 2 := h1R.trans (Finset.sum_le_sum (fun q hq => by
        have hp := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
        have h1 : ((mAP / 3 : ℕ) : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp.1).1
        have h2 : ((mAP / 3 : ℕ) : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hp.2).1
        rw [sq]; exact one_div_le_one_div_of_le (mul_pos hmb3_pos hmb3_pos) (mul_le_mul h1 h2 hmb3_pos.le (by linarith))))
    _ = (Pairs.card : ℝ) / ((mAP / 3 : ℕ) : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard_P) (sq_nonneg _)

private theorem ap_two_primes_sum_ge_hi_inner {dG mAP b : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hm30 : 30 ≤ mAP) (hm_le : mAP ≤ dG + 1) (hS_le : 4 * S'.natDegree ≤ mAP)
    (hblt : b < S'.natDegree) {B : MonicDeg b} (hBcop : IsCoprime B.1 S') :
    let z := mAP / 8
    (∑ p₁ ∈ Finset.Icc (mAP / 3) ((mAP + 1) / 2 - 1),
      ∑ P₁ ∈ (monicIrredFinset p₁).filter (fun P₁ => ¬ (P₁ ∣ S')),
        (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
          (B.1 * P₁) ∣ (c + S' * G.1) ∧ Irreducible ((c + S' * G.1) /ₘ (B.1 * P₁)) ∧
            z < ((c + S' * G.1) /ₘ (B.1 * P₁)).natDegree)).card : ℝ)) ≤
      (2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) := by
  intro z
  have hp_step : ∀ p₁ ∈ Finset.Icc (mAP / 3) ((mAP + 1) / 2 - 1),
      (∑ P₁ ∈ (monicIrredFinset p₁).filter (fun P₁ => ¬ (P₁ ∣ S')),
        (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
          (B.1 * P₁) ∣ (c + S' * G.1) ∧ Irreducible ((c + S' * G.1) /ₘ (B.1 * P₁)) ∧
            z < ((c + S' * G.1) /ₘ (B.1 * P₁)).natDegree)).card : ℝ)) ≤
      (1 / (p₁ : ℝ)) * ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) := fun p₁ hp1 => by
    have hp1m := Finset.mem_Icc.mp hp1
    have hsum_P1 : (∑ P₁ ∈ (monicIrredFinset p₁).filter (fun P₁ => ¬ (P₁ ∣ S')),
        (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
          (B.1 * P₁) ∣ (c + S' * G.1) ∧ Irreducible ((c + S' * G.1) /ₘ (B.1 * P₁)) ∧
            z < ((c + S' * G.1) /ₘ (B.1 * P₁)).natDegree)).card : ℝ)) ≤
        (I2 p₁ : ℝ) * ((2 : ℝ) ^ (dG - (b + p₁)) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) := by
      calc _ ≤ ∑ _P₁ ∈ (monicIrredFinset p₁).filter (fun P₁ => ¬ (P₁ ∣ S')),
              ((2 : ℝ) ^ (dG - (b + p₁)) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun P₁ hP1 => by
              have hm := Finset.mem_filter.mp hP1; have hi := mem_monicIrredFinset.mp hm.1
              have hPr := irreducible_iff_prime_zmod2.mp hi.1; have hPm := monic_of_ne_zero hPr.ne_zero
              have hdeg : (B.1 * P₁).natDegree = b + p₁ := by
                rw [Polynomial.natDegree_mul B.2.1.ne_zero hPm.ne_zero, B.2.2, hi.2]
              have hBPcop : IsCoprime (B.1 * P₁) S' := IsCoprime.mul_left hBcop
                (hPr.irreducible.coprime_iff_not_dvd.mpr hm.2)
              have h := ap_div_irred_card_le (dG := dG) (z := z) (c := c) hSm (B.2.1.mul hPm) hBPcop
                (by rw [hdeg]; omega) (by rw [hdeg]; dsimp only [z]; omega)
              rwa [hdeg] at h)
        _ = (((monicIrredFinset p₁).filter (fun P₁ => ¬ (P₁ ∣ S'))).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (I2 p₁ : ℝ) * _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
            (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
    refine hsum_P1.trans ?_
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 0 < p₁)
    have hI2 : (I2 p₁ : ℝ) ≤ (2 : ℝ) ^ p₁ / (p₁ : ℝ) := by
      rw [le_div_iff₀ hp1_pos]; have h1 := I2_upper_bound (by omega : 1 ≤ p₁); rw [Real.rpow_natCast] at h1; linarith
    have h2eq : (2 : ℝ) ^ p₁ * (2 : ℝ) ^ (dG - (b + p₁)) = (2 : ℝ) ^ (dG - b) := by
      rw [← pow_add, show p₁ + (dG - (b + p₁)) = dG - b by omega]
    calc (I2 p₁ : ℝ) * ((2 : ℝ) ^ (dG - (b + p₁)) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ))
        ≤ ((2 : ℝ) ^ p₁ / (p₁ : ℝ)) * ((2 : ℝ) ^ (dG - (b + p₁)) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hI2 (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
      _ = (1 / (p₁ : ℝ)) * (((2 : ℝ) ^ p₁ * (2 : ℝ) ^ (dG - (b + p₁))) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) := by ring
      _ = _ := by rw [h2eq]
  have hsum_inv : (∑ p₁ ∈ Finset.Icc (mAP / 3) ((mAP + 1) / 2 - 1), (1 : ℝ) / (p₁ : ℝ)) ≤ 1 := by
    have hmb3_pos : (0 : ℝ) < ((mAP / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mAP / 3)
    calc _ ≤ ∑ _p₁ ∈ Finset.Icc (mAP / 3) ((mAP + 1) / 2 - 1), 1 / ((mAP / 3 : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun p₁ hp1 => one_div_le_one_div_of_le hmb3_pos (by exact_mod_cast (Finset.mem_Icc.mp hp1).1))
      _ = (((Finset.Icc (mAP / 3) ((mAP + 1) / 2 - 1)).card : ℕ) : ℝ) / ((mAP / 3 : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ 1 := by rw [div_le_one hmb3_pos, Nat.card_Icc]; exact_mod_cast (by omega : (mAP + 1) / 2 - 1 + 1 - mAP / 3 ≤ mAP / 3)
  calc _ ≤ ∑ p₁ ∈ Finset.Icc (mAP / 3) ((mAP + 1) / 2 - 1), (1 / (p₁ : ℝ)) * ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hp_step
    _ = (∑ p₁ ∈ Finset.Icc (mAP / 3) ((mAP + 1) / 2 - 1), 1 / (p₁ : ℝ)) * ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_inv (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
    _ = _ := one_mul _

private theorem ap_two_primes_sum_ge_hi {dG mAP : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hm30 : 30 ≤ mAP) (hm_le : mAP ≤ dG + 1) (hS_le : 4 * S'.natDegree ≤ mAP) :
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
          P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
          P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧
          dG < P₁.natDegree + P₂.natDegree)).card : ℝ) / (2 : ℝ) ^ dG ≤
      3078 * ((S'.natDegree + 1 : ℕ) : ℝ) / (((mAP / 8 : ℕ) + 1 : ℕ) : ℝ) := by
  set BadHi := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
      P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
      P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧
      dG < P₁.natDegree + P₂.natDegree)
  by_cases hS0 : S'.natDegree = 0
  · have hemp : BadHi = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun G hG => by
      obtain ⟨P₁, h1, P₂, h2, hne, _, _, _, _, hgt⟩ : ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
          P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
          P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ dG < P₁.natDegree + P₂.natDegree := by
        simpa only [BadHi, Finset.mem_filter, Finset.mem_univ, true_and] using hG
      have hPr1 := prime_of_mem_irredSupp h1; have hPr2 := prime_of_mem_irredSupp h2
      have hMd := ap_monic_deg_of_lt hSm hc G
      have hcop12 : IsCoprime P₁ P₂ := hPr1.irreducible.coprime_iff_not_dvd.mpr
        (fun hd => hne (prime_dvd_prime_eq hPr1 hPr2 hd))
      have hdvd := hcop12.mul_dvd ((dvd_iff_mult_pos hPr1 hMd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp h1))
        ((dvd_iff_mult_pos hPr2 hMd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp h2))
      have hle := Polynomial.natDegree_le_of_dvd hdvd hMd.1.ne_zero
      rw [Polynomial.natDegree_mul hPr1.ne_zero hPr2.ne_zero, hMd.2, hS0] at hle; omega)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  · set z := mAP / 8
    set kS := Nat.log 2 (S'.natDegree + 2) + 1
    have hcov : BadHi ⊆ (Finset.range S'.natDegree).biUnion (fun b =>
        ((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).biUnion (fun B =>
          (Finset.Icc (mAP / 3) ((mAP + 1) / 2 - 1)).biUnion (fun p₁ =>
            ((monicIrredFinset p₁).filter (fun P₁ => ¬ (P₁ ∣ S'))).biUnion (fun P₁ =>
              (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
                (B.1 * P₁) ∣ (c + S' * G.1) ∧ Irreducible ((c + S' * G.1) /ₘ (B.1 * P₁)) ∧
                  z < ((c + S' * G.1) /ₘ (B.1 * P₁)).natDegree))))) := fun G hG => by
      obtain ⟨P₁, h1, P₂, h2, hne, ha, hb, hc1, hc2, hgt⟩ : ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
          P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
          P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ dG < P₁.natDegree + P₂.natDegree := by
        simpa only [BadHi, Finset.mem_filter, Finset.mem_univ, true_and] using hG
      have hPr1 := prime_of_mem_irredSupp h1; have hPr2 := prime_of_mem_irredSupp h2
      have hMd := ap_monic_deg_of_lt hSm hc G; have hMcop := ap_isCoprime_of_cop (G := G.1) hcop
      have h1M := (dvd_iff_mult_pos hPr1 hMd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp h1)
      have h2M := (dvd_iff_mult_pos hPr2 hMd.1.ne_zero).mpr (mult_pos_of_mem_irredSupp h2)
      have hcop12 : IsCoprime P₁ P₂ := hPr1.irreducible.coprime_iff_not_dvd.mpr
        (fun hd => hne (prime_dvd_prime_eq hPr1 hPr2 hd))
      obtain ⟨B, hB⟩ := hcop12.mul_dvd h1M h2M
      have hBm : B.Monic := monic_of_ne_zero (fun h0 => hMd.1.ne_zero (by rw [hB, h0, mul_zero]))
      have hBd : B.natDegree < S'.natDegree := by
        have h1d := hMd.2
        rw [hB, Polynomial.natDegree_mul (mul_ne_zero hPr1.ne_zero hPr2.ne_zero) hBm.ne_zero,
          Polynomial.natDegree_mul hPr1.ne_zero hPr2.ne_zero] at h1d; omega
      have hBcop : IsCoprime B S' := by
        obtain ⟨u, v, huv⟩ := hMcop; exact ⟨u * (P₁ * P₂), v, by linear_combination huv - u * hB⟩
      have hBPm : (B * P₁).Monic := hBm.mul (monic_of_ne_zero hPr1.ne_zero)
      have hdiv : (c + S' * G.1) /ₘ (B * P₁) = P₂ := by
        rw [show c + S' * G.1 = (B * P₁) * P₂ by rw [hB]; ring, Polynomial.mul_divByMonic_cancel_left _ hBPm]
      exact Finset.mem_biUnion.mpr ⟨B.natDegree, Finset.mem_range.mpr hBd,
        Finset.mem_biUnion.mpr ⟨⟨B, hBm, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBcop⟩,
          Finset.mem_biUnion.mpr ⟨P₁.natDegree, Finset.mem_Icc.mpr ⟨ha, by omega⟩,
            Finset.mem_biUnion.mpr ⟨P₁, Finset.mem_filter.mpr ⟨mem_monicIrredFinset.mpr ⟨hPr1.irreducible, rfl⟩,
              fun h => hPr1.not_isUnit (hMcop.isUnit_of_dvd' h1M h)⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨P₂, by rw [hB]; ring⟩,
                by rw [hdiv]; exact hPr2.irreducible, by rw [hdiv]; dsimp only [z]; omega⟩⟩⟩⟩⟩
    have hcard_le : (BadHi.card : ℝ) ≤ ∑ b ∈ Finset.range S'.natDegree,
        (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ) *
          ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) := by
      have hnat := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))))))
      have hR := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at hR
      refine hR.trans (Finset.sum_le_sum (fun b hb => ?_))
      calc _ ≤ ∑ _B ∈ (Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S'),
              ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum (fun B hB => ap_two_primes_sum_ge_hi_inner hSm hm30 hm_le hS_le (Finset.mem_range.mp hb) (Finset.mem_filter.mp hB).2)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hterm : ∀ b ∈ Finset.range S'.natDegree,
        (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ) *
          ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) ≤
        (if b < 8 * kS then (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) else 0) + 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ) := fun b hb => by
      have hblt := Finset.mem_range.mp hb
      have h2eq : (2 : ℝ) ^ b * (2 : ℝ) ^ (dG - b) = (2 : ℝ) ^ dG := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      by_cases hlt : b < 8 * kS
      · rw [ite_eq_left hlt]
        have hcb : (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ) ≤ (2 : ℝ) ^ b := by
          have := Finset.card_le_card (Finset.filter_subset (fun B : MonicDeg b => IsCoprime B.1 S') Finset.univ)
          rw [Finset.card_univ, card_monic_deg_zmod2] at this; exact_mod_cast this
        have hstep : (((Finset.univ : Finset (MonicDeg b)).filter (fun B => IsCoprime B.1 S')).card : ℝ) *
              ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) ≤
              (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) := by
          calc _ ≤ (2 : ℝ) ^ b * ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hcb (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
            _ = ((2 : ℝ) ^ b * (2 : ℝ) ^ (dG - b)) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) := by ring
            _ = _ := by rw [h2eq]
        linarith [show (0 : ℝ) ≤ 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ) by positivity]
      · rw [ite_eq_right hlt, zero_add]; push Not at hlt
        have hcb := card_monicDeg_coprime_le hSm hlt
        calc _ ≤ (6 * (2 : ℝ) ^ b / phiRatioInv S') * ((2 : ℝ) ^ (dG - b) * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right hcb (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
          _ = 6 * ((2 : ℝ) ^ b * (2 : ℝ) ^ (dG - b)) / ((z + 1 : ℕ) : ℝ) := by have hne := (phiRatioInv_pos S').ne'; field_simp [hne]
          _ = _ := by rw [h2eq]
    rw [div_le_iff₀ (by positivity)]
    calc (BadHi.card : ℝ)
        ≤ (∑ b ∈ Finset.range S'.natDegree, if b < 8 * kS then (2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ) else 0) +
            ∑ _b ∈ Finset.range S'.natDegree, 6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ) := by
          rw [← Finset.sum_add_distrib]; exact hcard_le.trans (Finset.sum_le_sum hterm)
      _ ≤ (8 * (kS : ℝ) * phiRatioInv S') * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) +
            (S'.natDegree : ℝ) * (6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) := by
          refine add_le_add ?_ (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcle : ((Finset.range S'.natDegree).filter (· < 8 * kS)).card ≤ 8 * kS :=
            (Finset.card_le_card (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)).trans_eq (Finset.card_range _)
          calc (((Finset.range S'.natDegree).filter (· < 8 * kS)).card : ℝ) * ((2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ))
              ≤ (8 * (kS : ℝ)) * ((2 : ℝ) ^ dG * phiRatioInv S' / ((z + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hcle) (div_nonneg (mul_nonneg (by positivity) (phiRatioInv_pos S').le) (by positivity))
            _ = _ := by ring
      _ ≤ 3072 * ((S'.natDegree + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) +
            6 * ((S'.natDegree + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) := by
          have hphi_le := phiRatioInv_le hSm.ne_zero
          have hcube := nat_log_cube_le S'.natDegree
          have hprod_le : 8 * (kS : ℝ) * phiRatioInv S' ≤ 3072 * ((S'.natDegree + 1 : ℕ) : ℝ) := by
            have hkn : (0 : ℝ) ≤ (kS : ℝ) := Nat.cast_nonneg _; nlinarith [hphi_le]
          refine add_le_add (mul_le_mul_of_nonneg_right hprod_le (by positivity)) ?_
          have hSle : (S'.natDegree : ℝ) ≤ ((S'.natDegree + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
          calc (S'.natDegree : ℝ) * (6 * (2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ))
              = 6 * (S'.natDegree : ℝ) * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) := by ring
            _ ≤ 6 * ((S'.natDegree + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ dG / ((z + 1 : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring

/-- **Zero-log-loss AP Regime 4b-i density**: combines `ap_two_primes_sum_ge_lo` and `ap_two_primes_sum_ge_hi`. -/
theorem ap_two_primes_sum_ge_le {dG mAP : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hm30 : 30 ≤ mAP) (hm_le : mAP ≤ dG + 1) (hS_le : 4 * S'.natDegree ≤ mAP) :
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
          P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
          P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧
          mAP ≤ P₁.natDegree + P₂.natDegree)).card : ℝ) / (2 : ℝ) ^ dG ≤
      ((dG + 1 - mAP : ℕ) : ℝ) * (dG : ℝ) / ((mAP / 3 : ℕ) : ℝ) ^ 2 +
        3078 * ((S'.natDegree + 1 : ℕ) : ℝ) / (((mAP / 8 : ℕ) + 1 : ℕ) : ℝ) := by
  set Bad := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
      P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
      P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧
      mAP ≤ P₁.natDegree + P₂.natDegree)
  set BadLo := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
      P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
      mAP ≤ P₁.natDegree + P₂.natDegree ∧ P₁.natDegree + P₂.natDegree ≤ dG)
  set BadHi := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
      P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
      P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧
      dG < P₁.natDegree + P₂.natDegree)
  have hsub : Bad ⊆ BadLo ∪ BadHi := fun G hG => by
    obtain ⟨P₁, h1, P₂, h2, hne, ha, hb, hc1, hc2, hsum⟩ : ∃ P₁ ∈ irredSupp (c + S' * G.1), ∃ P₂ ∈ irredSupp (c + S' * G.1),
        P₁ ≠ P₂ ∧ mAP / 3 ≤ P₁.natDegree ∧ mAP / 3 ≤ P₂.natDegree ∧
        P₁.natDegree < (mAP + 1) / 2 ∧ P₂.natDegree < (mAP + 1) / 2 ∧ mAP ≤ P₁.natDegree + P₂.natDegree := by
      simpa only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] using hG
    by_cases hle : P₁.natDegree + P₂.natDegree ≤ dG
    · refine Finset.mem_union_left _ ?_; dsimp only [BadLo]
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P₁, h1, P₂, h2, hne, ha, hb, hsum, hle⟩
    · refine Finset.mem_union_right _ ?_; dsimp only [BadHi]
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P₁, h1, P₂, h2, hne, ha, hb, hc1, hc2, by omega⟩
  have hcard_union : (Bad.card : ℝ) ≤ (BadLo.card : ℝ) + (BadHi.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc (Bad.card : ℝ) / (2 : ℝ) ^ dG ≤ ((BadLo.card : ℝ) + (BadHi.card : ℝ)) / (2 : ℝ) ^ dG :=
        div_le_div_of_nonneg_right hcard_union (by positivity)
    _ = (BadLo.card : ℝ) / (2 : ℝ) ^ dG + (BadHi.card : ℝ) / (2 : ℝ) ^ dG := add_div _ _ _
    _ ≤ _ := add_le_add (ap_two_primes_sum_ge_lo hSm hcop hc hm30 hm_le)
        (ap_two_primes_sum_ge_hi hSm hcop hc hm30 hm_le hS_le)

/-! ## §4. AP Regime 2 Density (Two-Case Split: `j₀ ≤ deg Qfn` vs `deg Qfn < j₀`) -/

/-- **AP Regime 2 when `j₀ ≤ deg Qfn`**: dropping the second prime completely gives `≤ 2 * deg Qfn / mAP`
with ZERO Selberg sieve! -/
theorem ap_regime2_small_j0 {dG mAP j₀ dQfn : ℕ} {c S' : (ZMod 2)[X]}
    (hSm : S'.Monic) (hcop : IsCoprime c S') (hc : c.natDegree < S'.natDegree + dG)
    (hj0_le : j₀ ≤ dQfn) (h2j : 2 * j₀ ≤ mAP) (hm_le : mAP ≤ dG + 1) (hm2 : 2 ≤ mAP) :
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), mAP - j₀ ≤ P.natDegree ∧ P.natDegree < mAP)).card : ℝ) / (2 : ℝ) ^ dG ≤
      2 * (dQfn : ℝ) / (mAP : ℝ) := by
  have hcov : ((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), mAP - j₀ ≤ P.natDegree ∧ P.natDegree < mAP)) ⊆
      (Finset.Icc (mAP - j₀) (mAP - 1)).biUnion (fun p =>
        (Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p)) := fun G hG => by
    obtain ⟨P, hP, hge, hlt⟩ : ∃ P ∈ irredSupp (c + S' * G.1), mAP - j₀ ≤ P.natDegree ∧ P.natDegree < mAP := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hG
    exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨hge, by omega⟩,
      by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P, hP, rfl⟩⟩
  have h1 : (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), mAP - j₀ ≤ P.natDegree ∧ P.natDegree < mAP)).card : ℝ) / (2 : ℝ) ^ dG ≤
      ∑ p ∈ Finset.Icc (mAP - j₀) (mAP - 1), 1 / (p : ℝ) := by
    have hnat := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hR : (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        ∃ P ∈ irredSupp (c + S' * G.1), mAP - j₀ ≤ P.natDegree ∧ P.natDegree < mAP)).card : ℝ) ≤
        ∑ p ∈ Finset.Icc (mAP - j₀) (mAP - 1),
          (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p)).card : ℝ) := by
      have hR' : _ ≤ _ := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at hR'
      convert hR' using 3; exact congrArg Finset.card (by ext G; simp)
    calc _ ≤ (∑ p ∈ Finset.Icc (mAP - j₀) (mAP - 1),
            (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p)).card : ℝ)) / (2 : ℝ) ^ dG :=
          div_le_div_of_nonneg_right hR (by positivity)
      _ = ∑ p ∈ Finset.Icc (mAP - j₀) (mAP - 1),
            (((Finset.univ : Finset (MonicDeg dG)).filter (fun G => ∃ P ∈ irredSupp (c + S' * G.1), P.natDegree = p)).card : ℝ) / (2 : ℝ) ^ dG :=
          Finset.sum_div _ _ _
      _ ≤ _ := Finset.sum_le_sum (fun p hp => by
          have hpm := Finset.mem_Icc.mp hp
          exact ap_prime_deg_density_le hSm hcop hc (by omega) (by omega))
  have hmj_pos : (0 : ℝ) < ((mAP - j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < mAP - j₀)
  have hm_pos : (0 : ℝ) < (mAP : ℝ) := by exact_mod_cast (by omega : 0 < mAP)
  calc _ ≤ ∑ _p ∈ Finset.Icc (mAP - j₀) (mAP - 1), 1 / ((mAP - j₀ : ℕ) : ℝ) :=
        h1.trans (Finset.sum_le_sum (fun p hp => one_div_le_one_div_of_le hmj_pos (by exact_mod_cast (Finset.mem_Icc.mp hp).1)))
    _ = (((Finset.Icc (mAP - j₀) (mAP - 1)).card : ℕ) : ℝ) / ((mAP - j₀ : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (j₀ : ℝ) / ((mAP - j₀ : ℕ) : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hmj_pos.le
        rw [Nat.card_Icc]; exact_mod_cast (by omega : mAP - 1 + 1 - (mAP - j₀) ≤ j₀)
    _ ≤ 2 * (dQfn : ℝ) / (mAP : ℝ) := by
        rw [div_le_div_iff₀ hmj_pos hm_pos]
        have hjR : (j₀ : ℝ) ≤ (dQfn : ℝ) := by exact_mod_cast hj0_le
        have hm2j : (mAP : ℝ) ≤ 2 * ((mAP - j₀ : ℕ) : ℝ) := by exact_mod_cast (by omega : mAP ≤ 2 * (mAP - j₀))
        nlinarith [Nat.cast_nonneg (α := ℝ) j₀]

private theorem two_pow_sub_degree (d a : ℕ) (ha : a ≤ d) :
    (2 : ℝ) ^ (d - a) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(a : ℤ)) := by
  rw [_root_.zpow_neg, zpow_natCast]
  conv_rhs => rw [← Nat.sub_add_cancel ha, pow_add]
  field_simp

/-- **AP Regime 2 when `deg Qfn < j₀` (so `deg S < j₀`)**: directly embeds `G ↦ aS + S * G`
into `MonicDeg (dG + deg S)`? No — uses `Part24b2B1.selberg_two_linear_sieve` directly on `G ∈ MonicDeg dG`
so we NEVER lose `2^{deg S}`! -/
theorem ap_regime2_large_j0_fiber {dG Bcap : ℕ} {c₁ c₂ S₁ S₂ G₀ : (ZMod 2)[X]}
    (hS1m : S₁.Monic) (hS2m : S₂.Monic)
    (hc1 : c₁.natDegree < S₁.natDegree + dG) (_hc2 : c₂.natDegree < S₂.natDegree + dG)
    (hΔ : S₂ * c₁ + S₁ * c₂ ≠ 0) (hcap : 2 * Bcap + 12 ≤ dG)
    (hG0m : G₀.Monic) (hG0dvd : G₀ ∣ S₂ * c₁ + S₁ * c₂)
    {a₁ a₂ : ℕ} (_ha1 : a₁ ≤ Bcap) (ha2 : a₂ ≤ Bcap)
    (A1' : MonicDeg a₁) (A2' : MonicDeg a₂) (hcpr : IsCoprime (S₂ * A1'.1) (S₁ * A2'.1)) :
    let Δ := S₂ * c₁ + S₁ * c₂
    let Fib := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      ∃ P₁ P₂ : (ZMod 2)[X], c₁ + S₁ * G.1 = G₀ * A1'.1 * P₁ ∧ c₂ + S₂ * G.1 = G₀ * A2'.1 * P₂ ∧
        Irreducible P₁ ∧ dG + S₁.natDegree - Bcap ≤ P₁.natDegree ∧
        Irreducible P₂ ∧ dG + S₂.natDegree - Bcap ≤ P₂.natDegree)
    (Fib.card : ℝ) ≤
      (2 : ℝ) ^ (dG - a₁ - a₂) * (2 : ℝ) ^ (-(G₀.natDegree : ℤ)) * 64 *
        eulerFacSq (S₂ * A1'.1) * eulerFacSq (S₁ * A2'.1) * eulerFacSq Δ /
        (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  intro Δ Fib
  by_cases hemp : Fib.Nonempty
  · obtain ⟨G₁, hG₁⟩ := hemp
    obtain ⟨P₁₀, P₂₀, hE1, hE2, hI1₀, hd1₀, _, _⟩ := (Finset.mem_filter.mp hG₁).2
    have hM1d := (ap_monic_deg_of_lt hS1m hc1 G₁).2
    have hP1₀_deg : P₁₀.natDegree = dG + S₁.natDegree - G₀.natDegree - a₁ := by
      have h1 : (G₀ * A1'.1 * P₁₀).natDegree = dG + S₁.natDegree := hE1 ▸ (hM1d.trans (add_comm _ _))
      rw [Polynomial.natDegree_mul (hG0m.mul A1'.2.1).ne_zero hI1₀.ne_zero,
        Polynomial.natDegree_mul hG0m.ne_zero A1'.2.1.ne_zero, A1'.2.2] at h1; omega
    have hGa1 : G₀.natDegree + a₁ ≤ Bcap := by omega
    set N := dG - G₀.natDegree - a₁ - a₂
    set z := (dG - 2 * Bcap) / 2
    have hz4 : 4 ≤ z := by omega
    have hzN : 2 * z ≤ N := by omega
    have hlin : (S₂ * A1'.1) * P₁₀ + (S₁ * A2'.1) * P₂₀ = Δ /ₘ G₀ := by
      have hmul : G₀ * ((S₂ * A1'.1) * P₁₀ + (S₁ * A2'.1) * P₂₀) = Δ := by
        calc G₀ * ((S₂ * A1'.1) * P₁₀ + (S₁ * A2'.1) * P₂₀)
            = S₂ * (G₀ * A1'.1 * P₁₀) + S₁ * (G₀ * A2'.1 * P₂₀) := by ring
          _ = S₂ * (c₁ + S₁ * G₁.1) + S₁ * (c₂ + S₂ * G₁.1) := by rw [← hE1, ← hE2]
          _ = Δ + (S₁ * S₂ * G₁.1 + S₁ * S₂ * G₁.1) := by dsimp only [Δ]; ring
          _ = Δ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      have hdiv := Polynomial.modByMonic_add_div Δ G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add] at hdiv
      exact mul_left_cancel₀ hG0m.ne_zero (hmul.trans hdiv.symm)
    have hΔG0 : Δ /ₘ G₀ ≠ 0 := fun h0 => by
      have hdiv := Polynomial.modByMonic_add_div Δ G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add, h0, mul_zero] at hdiv
      exact hΔ hdiv.symm
    have hB0 : (S₂ * A1'.1) * (S₁ * A2'.1) * ((S₂ * A1'.1) * P₁₀ + (S₁ * A2'.1) * P₂₀) ≠ 0 := by
      rw [hlin]; exact mul_ne_zero (mul_ne_zero (hS2m.mul A1'.2.1).ne_zero (hS1m.mul A2'.2.1).ne_zero) hΔG0
    have hex_t : ∀ G ∈ Fib, ∃ t : Polynomial.degreeLT (ZMod 2) N,
        c₁ + S₁ * G.1 = G₀ * A1'.1 * ((S₁ * A2'.1) * t.1 + P₁₀) ∧
        Irreducible ((S₁ * A2'.1) * t.1 + P₁₀) ∧ z < ((S₁ * A2'.1) * t.1 + P₁₀).natDegree ∧
        Irreducible ((S₂ * A1'.1) * t.1 + P₂₀) ∧ z < ((S₂ * A1'.1) * t.1 + P₂₀).natDegree := fun G hG => by
      obtain ⟨P₁, P₂, h1, h2, hI1, hd1, hI2, hd2⟩ := (Finset.mem_filter.mp hG).2
      have hdiff : (S₂ * A1'.1) * (P₁ + P₁₀) = (S₁ * A2'.1) * (P₂ + P₂₀) := by
        apply mul_left_cancel₀ hG0m.ne_zero
        calc G₀ * ((S₂ * A1'.1) * (P₁ + P₁₀)) = S₂ * ((c₁ + S₁ * G.1) + (c₁ + S₁ * G₁.1)) := by rw [h1, hE1]; ring
          _ = S₁ * S₂ * (G.1 + G₁.1) + S₂ * (c₁ + c₁) := by ring
          _ = S₁ * S₂ * (G.1 + G₁.1) + S₁ * (c₂ + c₂) := by
              rw [Char2Chowla.Part17d.add_self_eq_zero_poly, Char2Chowla.Part17d.add_self_eq_zero_poly]; ring
          _ = S₁ * ((c₂ + S₂ * G.1) + (c₂ + S₂ * G₁.1)) := by ring
          _ = G₀ * ((S₁ * A2'.1) * (P₂ + P₂₀)) := by rw [h2, hE2]; ring
      obtain ⟨t, ht⟩ := hcpr.symm.dvd_of_dvd_mul_left ⟨P₂ + P₂₀, hdiff⟩
      have ht_mem : t ∈ Polynomial.degreeLT (ZMod 2) N := by
        rw [Polynomial.mem_degreeLT]; by_cases ht0 : t = 0
        · rw [ht0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hP1m := monic_of_ne_zero hI1.ne_zero; have hP1₀m := monic_of_ne_zero hI1₀.ne_zero
          have hP1deg : P₁.natDegree = dG + S₁.natDegree - G₀.natDegree - a₁ := by
            have h1' : (G₀ * A1'.1 * P₁).natDegree = dG + S₁.natDegree :=
              h1 ▸ ((ap_monic_deg_of_lt hS1m hc1 G).2.trans (add_comm _ _))
            rw [Polynomial.natDegree_mul (hG0m.mul A1'.2.1).ne_zero hP1m.ne_zero,
              Polynomial.natDegree_mul hG0m.ne_zero A1'.2.1.ne_zero, A1'.2.2] at h1'; omega
          have hlt_add : (P₁ + P₁₀).natDegree < dG + S₁.natDegree - G₀.natDegree - a₁ := by
            rw [Polynomial.natDegree_lt_iff_degree_lt (fun h0 => mul_ne_zero (hS1m.mul A2'.2.1).ne_zero ht0 (ht.symm.trans h0)),
              Polynomial.degree_lt_iff_coeff_zero]; intro k hk; rw [Polynomial.coeff_add]
            by_cases hkeq : k = dG + S₁.natDegree - G₀.natDegree - a₁
            · subst hkeq; rw [← hP1deg, Polynomial.coeff_natDegree, hP1m.leadingCoeff,
                hP1deg, ← hP1₀_deg, Polynomial.coeff_natDegree, hP1₀m.leadingCoeff]; decide
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
          rw [ht, Polynomial.natDegree_mul (hS1m.mul A2'.2.1).ne_zero ht0,
            Polynomial.natDegree_mul hS1m.ne_zero A2'.2.1.ne_zero, A2'.2.2] at hlt_add
          have htlt : t.natDegree < N := by dsimp only [N]; omega
          rw [Polynomial.degree_eq_natDegree ht0]; exact_mod_cast htlt
      have hP1_eq : (S₁ * A2'.1) * t + P₁₀ = P₁ := by rw [← ht, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      have hP2_eq : (S₂ * A1'.1) * t + P₂₀ = P₂ := by
        have hsum := mul_left_cancel₀ (hS1m.mul A2'.2.1).ne_zero (show (S₁ * A2'.1) * (P₂ + P₂₀) = (S₁ * A2'.1) * ((S₂ * A1'.1) * t) by rw [← hdiff, ht]; ring)
        rw [← hsum, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact ⟨⟨t, ht_mem⟩, by rw [hP1_eq, h1], by rw [hP1_eq]; exact hI1, by rw [hP1_eq]; omega,
        by rw [hP2_eq]; exact hI2, by rw [hP2_eq]; omega⟩
    have hinj : Fib.card ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun t => Irreducible ((S₁ * A2'.1) * t.1 + P₁₀) ∧ z < ((S₁ * A2'.1) * t.1 + P₁₀).natDegree ∧
          Irreducible ((S₂ * A1'.1) * t.1 + P₂₀) ∧ z < ((S₂ * A1'.1) * t.1 + P₂₀).natDegree)).card := by
      let f : MonicDeg dG → Polynomial.degreeLT (ZMod 2) N := fun G => if h : G ∈ Fib then Classical.choose (hex_t G h) else 0
      refine Finset.card_le_card_of_injOn f (fun G hG => ?_) (fun G₁ h1 G₂ h2 heq => ?_)
      · have hm := Finset.mem_coe.mp hG; refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [show f G = Classical.choose (hex_t G hm) from dite_eq_left hm]; exact (Classical.choose_spec (hex_t G hm)).2
      · have hm1 := Finset.mem_coe.mp h1; have hm2 := Finset.mem_coe.mp h2
        have hfeq : Classical.choose (hex_t G₁ hm1) = Classical.choose (hex_t G₂ hm2) := by
          dsimp only [f] at heq; rw [dite_eq_left hm1, dite_eq_left hm2] at heq; exact heq
        have h1e := (Classical.choose_spec (hex_t G₁ hm1)).1; have h2e := (Classical.choose_spec (hex_t G₂ hm2)).1
        rw [hfeq, ← h2e] at h1e
        exact Subtype.ext (mul_left_cancel₀ hS1m.ne_zero (add_left_cancel h1e))
    have hsieve := selberg_two_linear_sieve hz4 hzN hB0
    have heul : eulerFacSq ((S₂ * A1'.1) * (S₁ * A2'.1) * ((S₂ * A1'.1) * P₁₀ + (S₁ * A2'.1) * P₂₀)) ≤
        eulerFacSq (S₂ * A1'.1) * eulerFacSq (S₁ * A2'.1) * eulerFacSq Δ := by
      rw [hlin]
      have hΔGdvd : Δ /ₘ G₀ ∣ Δ := by
        have hdiv := Polynomial.modByMonic_add_div Δ G₀; rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add] at hdiv
        exact ⟨G₀, by rw [mul_comm, hdiv]⟩
      have hprod_sub : ∀ {A B : Finset (ZMod 2)[X]}, A ⊆ B →
          (∏ P ∈ A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤ ∏ P ∈ B, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) := fun {A B} hAB => by
        rw [← Finset.prod_sdiff hAB]
        have h1ge : (1 : ℝ) ≤ ∏ P ∈ B \ A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
          Finset.prod_induction _ (fun x : ℝ => (1 : ℝ) ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
            (fun P _ => by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) by positivity])
        have hnn : (0 : ℝ) ≤ ∏ P ∈ A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) := Finset.prod_nonneg (fun _ _ => by positivity)
        nlinarith
      have heul_mul : ∀ X Y : (ZMod 2)[X], X ≠ 0 → Y ≠ 0 → eulerFacSq (X * Y) ≤ eulerFacSq X * eulerFacSq Y := fun X Y hX hY => by
        have hsub : (irredSupp (X * Y)).filter (fun P => 2 ≤ P.natDegree) ⊆
            (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ∪ (irredSupp Y).filter (fun P => 2 ≤ P.natDegree) := fun P hP => by
          have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSupp hm.1
          rcases hPr.dvd_or_dvd ((dvd_iff_mult_pos hPr (mul_ne_zero hX hY)).mpr (mult_pos_of_mem_irredSupp hm.1)) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hX).mp h)), hm.2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hY).mp h)), hm.2⟩)
        have h1ge : ∀ P : (ZMod 2)[X], (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)) := fun P => by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) by positivity]
        unfold eulerFacSq; rw [← mul_pow]
        refine pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) ?_ 2
        calc _ ≤ ∏ P ∈ (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ∪ (irredSupp Y).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
              hprod_sub hsub
          _ ≤ _ := by
              rw [← Finset.prod_union_inter]
              have hge1 : (1 : ℝ) ≤ ∏ P ∈ (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ∩ (irredSupp Y).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
                Finset.prod_induction _ (fun x : ℝ => (1 : ℝ) ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl (fun P _ => h1ge P)
              have hnn : (0 : ℝ) ≤ ∏ P ∈ (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ∪ (irredSupp Y).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
                Finset.prod_nonneg (fun _ _ => by positivity)
              nlinarith
      have heul_dvd : eulerFacSq (Δ /ₘ G₀) ≤ eulerFacSq Δ := by
        have hsub : (irredSupp (Δ /ₘ G₀)).filter (fun P => 2 ≤ P.natDegree) ⊆ (irredSupp Δ).filter (fun P => 2 ≤ P.natDegree) := fun P hP => by
          have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSupp hm.1
          exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hΔ).mp
            (dvd_trans ((dvd_iff_mult_pos hPr hΔG0).mpr (mult_pos_of_mem_irredSupp hm.1)) hΔGdvd))), hm.2⟩
        unfold eulerFacSq; exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) (hprod_sub hsub) 2
      calc _ ≤ eulerFacSq ((S₂ * A1'.1) * (S₁ * A2'.1)) * eulerFacSq (Δ /ₘ G₀) :=
            heul_mul _ _ (mul_ne_zero (hS2m.mul A1'.2.1).ne_zero (hS1m.mul A2'.2.1).ne_zero) hΔG0
        _ ≤ (eulerFacSq (S₂ * A1'.1) * eulerFacSq (S₁ * A2'.1)) * eulerFacSq Δ :=
            mul_le_mul (heul_mul _ _ (hS2m.mul A1'.2.1).ne_zero (hS1m.mul A2'.2.1).ne_zero) heul_dvd
              (eulerFacSq_nonneg _) (mul_nonneg (eulerFacSq_nonneg _) (eulerFacSq_nonneg _))
    have h2N := two_pow_sub_degree (dG - a₁ - a₂) G₀.natDegree (by omega)
    rw [show z / 2 = (dG - 2 * Bcap) / 4 by dsimp only [z]; omega] at hsieve
    calc (Fib.card : ℝ) ≤ _ := (by exact_mod_cast hinj : (Fib.card : ℝ) ≤ _).trans hsieve
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          rw [show N = dG - a₁ - a₂ - G₀.natDegree by dsimp only [N]; omega, h2N]
          calc (2 : ℝ) ^ (dG - a₁ - a₂) * (2 : ℝ) ^ (-(G₀.natDegree : ℤ)) * 64 *
                eulerFacSq ((S₂ * A1'.1) * (S₁ * A2'.1) * ((S₂ * A1'.1) * P₁₀ + (S₁ * A2'.1) * P₂₀))
              ≤ (2 : ℝ) ^ (dG - a₁ - a₂) * (2 : ℝ) ^ (-(G₀.natDegree : ℤ)) * 64 *
                (eulerFacSq (S₂ * A1'.1) * eulerFacSq (S₁ * A2'.1) * eulerFacSq Δ) :=
                mul_le_mul_of_nonneg_left heul (by positivity)
            _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have _ := eulerFacSq_nonneg (S₂ * A1'.1); have _ := eulerFacSq_nonneg (S₁ * A2'.1); have _ := eulerFacSq_nonneg Δ; positivity

end Char2Chowla.Part25c2C
