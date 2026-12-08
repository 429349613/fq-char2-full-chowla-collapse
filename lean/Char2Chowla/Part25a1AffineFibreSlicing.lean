/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24a1CubicAnnihilation
import Char2Chowla.Part24b2ABinPackAndRankin

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25a1: Anisotropic Affine-Fibre Slicing & Short-Interval Smooth/Squarefull Tails

Formalizes Crown Jewel A foundation over `(ZMod 2)[X]`:
1. `anisoBox` and exact affine-fibre slicing equivalence `isoShortInterval_equiv_anisoBox`.
2. Short-interval exact divisibility density `card_shortInterval_dvd` (`deg D ≤ H1`)
   and uniqueness `card_shortInterval_dvd_le_one` (`H1 ≤ deg D`).
3. Peel-to-`D0` short-interval Rankin smooth bound `peelToD0_rankin_short_interval`.
4. Method-1 short-interval squarefull tail `method1_squarefull_short_interval`.
5. Zero-remainder 1-linear-form polynomial Selberg sieve `selberg_one_linear_sieve`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part25a1

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24b2A
open scoped Classical

/-! ## §1. Anisotropic Frobenius Box & Exact Affine-Fibre Slicing -/

/-- Short-interval polynomial set `F* + V_H` in `(ZMod 2)[X]`. -/
noncomputable def shortInterval (Fstar : (ZMod 2)[X]) (H : ℕ) : Finset (ZMod 2)[X] :=
  (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) H)).image (fun g => Fstar + g.1)

/-- Anisotropic Frobenius box `(A* + V_{H0}) × (B* + V_{H1})`. -/
noncomputable def anisoBox (Astar Bstar : (ZMod 2)[X]) (H0 H1 : ℕ) :
    Finset ((ZMod 2)[X] × (ZMod 2)[X]) :=
  shortInterval Astar H0 ×ˢ shortInterval Bstar H1

/-- Exact `Φ^∞` codimension loss `c(m, H0, K) = max(0, 2*K - 1 - (m - H0))`. -/
def phiInfCodim (m H0 K : ℕ) : ℕ := (2 * K - 1) - (m - H0)

theorem card_shortInterval (Fstar : (ZMod 2)[X]) (H : ℕ) :
    (shortInterval Fstar H).card = 2 ^ H := by
  unfold shortInterval
  rw [Finset.card_image_of_injective _ (fun a b hab => Subtype.ext (add_left_cancel hab)),
    Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]

theorem card_anisoBox (Astar Bstar : (ZMod 2)[X]) (H0 H1 : ℕ) :
    (anisoBox Astar Bstar H0 H1).card = 2 ^ (H0 + H1) := by
  unfold anisoBox
  rw [Finset.card_product, card_shortInterval, card_shortInterval, pow_add]

theorem mem_shortInterval_iff {Fstar F : (ZMod 2)[X]} {H : ℕ} :
    F ∈ shortInterval Fstar H ↔ F + Fstar ∈ Polynomial.degreeLT (ZMod 2) H := by
  unfold shortInterval
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, rfl⟩
    have h : Fstar + g.1 + Fstar = g.1 := by
      calc Fstar + g.1 + Fstar = g.1 + (Fstar + Fstar) := by ring
        _ = g.1 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [h]; exact g.2
  · intro hmem
    refine ⟨⟨F + Fstar, hmem⟩, ?_⟩
    calc Fstar + (F + Fstar) = F + (Fstar + Fstar) := by ring
      _ = F := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]

/-- Exact affine-fibre slicing equivalence: `F* + V_H` bijects with `anisoBox (split0 F*) (split1 F*) ⌈H/2⌉ ⌊H/2⌋`. -/
theorem isoShortInterval_equiv_anisoBox (Fstar : (ZMod 2)[X]) (H : ℕ) :
    (shortInterval Fstar H).card =
      (anisoBox (Char2Chowla.Part5.split0 Fstar) (Char2Chowla.Part5.split1 Fstar)
        ((H + 1) / 2) (H / 2)).card := by
  rw [card_shortInterval, card_anisoBox, show (H + 1) / 2 + H / 2 = H by omega]

theorem shortInterval_image_splitPair (Fstar : (ZMod 2)[X]) (H : ℕ) :
    (shortInterval Fstar H).image splitPair =
      anisoBox (Char2Chowla.Part5.split0 Fstar) (Char2Chowla.Part5.split1 Fstar)
        ((H + 1) / 2) (H / 2) := by
  have hbal : (H + 1) / 2 = H / 2 ∨ (H + 1) / 2 = H / 2 + 1 := by omega
  have hsum : (H + 1) / 2 + H / 2 = H := by omega
  ext p
  simp only [Finset.mem_image, anisoBox, Finset.mem_product, mem_shortInterval_iff]
  constructor
  · rintro ⟨F, hF, rfl⟩
    have h0 : splitPair (F + Fstar) ∈ subBox ((H + 1) / 2) (H / 2) 0 :=
      (mem_subBox_zero_iff_frobNormMap_mem hbal _).mpr (by rw [frobNormMap_splitPair, hsum]; exact hF)
    have h1 := mem_subBox_iff.mp h0
    simp only [Prod.fst_zero, Prod.snd_zero, add_zero, splitPair_add, Prod.fst_add, Prod.snd_add] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    refine ⟨frobNormMap p, ?_, splitPair_frobNormMap p⟩
    have h0 : p + splitPair Fstar ∈ subBox ((H + 1) / 2) (H / 2) 0 := by
      rw [mem_subBox_iff]
      simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.fst_add, Prod.snd_add, splitPair]
      exact ⟨h1, h2⟩
    have hm := (mem_subBox_zero_iff_frobNormMap_mem hbal _).mp h0
    rwa [frobNormMap_add, frobNormMap_splitPair, hsum] at hm

/-! ## §2. Exact Short-Interval Divisibility Density -/

/-- Exact divisibility count in `B* + V_{H1}`: `2^{H1 - deg D}` when `D.Monic` and `deg D ≤ H1`. -/
theorem card_shortInterval_dvd (Bstar : (ZMod 2)[X]) (H1 : ℕ)
    {D : (ZMod 2)[X]} (hDm : D.Monic) (hDd : D.natDegree ≤ H1) :
    ((shortInterval Bstar H1).filter (fun F => D ∣ F)).card = 2 ^ (H1 - D.natDegree) := by
  set r := Bstar %ₘ D
  have hr_mem : r ∈ Polynomial.degreeLT (ZMod 2) H1 := by
    rw [Polynomial.mem_degreeLT]
    by_cases hD1 : D = 1
    · rw [show r = 0 by simp [r, hD1], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr
        (lt_of_lt_of_le (Polynomial.natDegree_modByMonic_lt Bstar hDm hD1) hDd))
  have hr_dvd : D ∣ Bstar + r := by
    refine ⟨Bstar /ₘ D, ?_⟩
    have hdiv := Polynomial.modByMonic_add_div Bstar D
    calc Bstar + r = (r + D * (Bstar /ₘ D)) + r := by conv_lhs => rw [← hdiv]
      _ = D * (Bstar /ₘ D) + (r + r) := by ring
      _ = D * (Bstar /ₘ D) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
  let f : Polynomial.degreeLT (ZMod 2) (H1 - D.natDegree) → (ZMod 2)[X] :=
    fun q => Bstar + r + D * q.1
  have himg : (shortInterval Bstar H1).filter (fun F => D ∣ F) = Finset.univ.image f := by
    ext F
    simp only [Finset.mem_filter, mem_shortInterval_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hmem, hDF⟩
      have hDq : D ∣ F + Bstar + r := by
        rw [show F + Bstar + r = F + (Bstar + r) by ring]; exact dvd_add hDF hr_dvd
      obtain ⟨q, hq⟩ := hDq
      have hq_mem : q ∈ Polynomial.degreeLT (ZMod 2) (H1 - D.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hDq_lt : D * q ∈ Polynomial.degreeLT (ZMod 2) H1 := hq ▸ add_mem hmem hr_mem
          have hlt := Polynomial.mem_degreeLT.mp hDq_lt
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hDm.ne_zero hq0),
            Polynomial.natDegree_mul hDm.ne_zero hq0] at hlt
          have hnat : D.natDegree + q.natDegree < H1 := WithBot.coe_lt_coe.mp hlt
          have hlt_q : q.natDegree < H1 - D.natDegree := by omega
          rw [Polynomial.degree_eq_natDegree hq0]; exact WithBot.coe_lt_coe.mpr hlt_q
      refine ⟨⟨q, hq_mem⟩, ?_⟩
      dsimp only [f]; rw [← hq]
      calc Bstar + r + (F + Bstar + r) = F + (Bstar + Bstar) + (r + r) := by ring
        _ = F := by simp [Char2Chowla.Part17d.add_self_eq_zero_poly]
    · rintro ⟨q, rfl⟩
      dsimp only [f]
      have hDq_mem : D * q.1 ∈ Polynomial.degreeLT (ZMod 2) H1 := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q.1 = 0
        · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp q.2
          rw [Polynomial.degree_eq_natDegree hq0] at hlt
          have hnat : q.1.natDegree < H1 - D.natDegree := WithBot.coe_lt_coe.mp hlt
          have hlt_Dq : D.natDegree + q.1.natDegree < H1 := by omega
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hDm.ne_zero hq0),
            Polynomial.natDegree_mul hDm.ne_zero hq0]
          exact WithBot.coe_lt_coe.mpr hlt_Dq
      refine ⟨?_, dvd_add hr_dvd (dvd_mul_right D q.1)⟩
      have hrew : Bstar + r + D * q.1 + Bstar = r + D * q.1 := by
        calc Bstar + r + D * q.1 + Bstar = r + D * q.1 + (Bstar + Bstar) := by ring
          _ = r + D * q.1 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      rw [hrew]; exact add_mem hr_mem hDq_mem
  rw [himg, Finset.card_image_of_injective _ (fun a b hab =>
      Subtype.ext (mul_left_cancel₀ hDm.ne_zero (add_left_cancel hab))),
    Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]

/-- If `deg D ≥ H1` and `D.Monic`, at most one element of `B* + V_{H1}` is divisible by `D`. -/
theorem card_shortInterval_dvd_le_one (Bstar : (ZMod 2)[X]) (H1 : ℕ)
    {D : (ZMod 2)[X]} (_hDm : D.Monic) (hDd : H1 ≤ D.natDegree) :
    ((shortInterval Bstar H1).filter (fun F => D ∣ F)).card ≤ 1 := by
  refine Finset.card_le_one.mpr (fun F₁ hF₁ F₂ hF₂ => ?_)
  have h1 := Finset.mem_filter.mp hF₁; have h2 := Finset.mem_filter.mp hF₂
  have hsum_mem : F₁ + F₂ ∈ Polynomial.degreeLT (ZMod 2) H1 := by
    have hrew : F₁ + F₂ = (F₁ + Bstar) + (F₂ + Bstar) := by
      calc F₁ + F₂ = F₁ + F₂ + (Bstar + Bstar) := by
            rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = (F₁ + Bstar) + (F₂ + Bstar) := by ring
    rw [hrew]; exact add_mem (mem_shortInterval_iff.mp h1.1) (mem_shortInterval_iff.mp h2.1)
  have hDsum : D ∣ F₁ + F₂ := dvd_add h1.2 h2.2
  have hzero : F₁ + F₂ = 0 := by
    by_contra hne
    have hle : D.natDegree ≤ (F₁ + F₂).natDegree := Polynomial.natDegree_le_of_dvd hDsum hne
    have hlt := Polynomial.mem_degreeLT.mp hsum_mem
    rw [Polynomial.degree_eq_natDegree hne] at hlt
    have hnat : (F₁ + F₂).natDegree < H1 := WithBot.coe_lt_coe.mp hlt
    omega
  exact Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp hzero

/-! ## §3. Peel-to-`D0` Short-Interval Rankin Smooth Bound -/

/-- Count of polynomials in `B* + V_{H1}` whose `j0`-smooth squarefree part has degree `> D0`. -/
noncomputable def shortIntervalSmoothCount (Bstar : (ZMod 2)[X]) (H1 j0 D0 : ℕ) : ℕ :=
  ((shortInterval Bstar H1).filter (fun F => D0 < (j0SmoothSqf j0 F).natDegree)).card

private theorem exists_peeled_subset {S : Finset (ZMod 2)[X]} {j0 D0 : ℕ}
    (hsmall : ∀ P ∈ S, P.natDegree ≤ j0) (hj0 : j0 ≤ D0) (hgt : D0 < ∑ P ∈ S, P.natDegree) :
    ∃ T ⊆ S, D0 - j0 < (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ D0 := by
  induction S using Finset.induction_on with
  | empty => simp at hgt
  | insert a S ha ih =>
    rw [Finset.sum_insert ha] at hgt
    by_cases hS : D0 < ∑ P ∈ S, P.natDegree
    · obtain ⟨T, hTS, h1, h2⟩ := ih (fun P hP => hsmall P (Finset.mem_insert_of_mem hP)) hS
      exact ⟨T, hTS.trans (Finset.subset_insert a S), h1, h2⟩
    · have ha_le := hsmall a (Finset.mem_insert_self a S)
      exact ⟨S, Finset.subset_insert a S, by omega, by omega⟩

private theorem harmonic_sum_le_one_add_log (j0 : ℕ) (hj0 : 1 ≤ j0) :
    (∑ k ∈ Finset.Icc 1 j0, (1 : ℝ) / (k : ℝ)) ≤ 1 + Real.log (j0 : ℝ) := by
  induction j0 with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hih := ih hm1
      have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hlog : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hstep := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hstep
        have hdiff : ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- **Peel-to-`D0` short-interval Rankin smooth bound** (zero `2^{Δ1}` inflation). -/
theorem peelToD0_rankin_short_interval {Bstar : (ZMod 2)[X]} {H1 j0 D0 : ℕ}
    (hD0 : D0 ≤ H1) (hj0 : j0 ≤ D0) (hC0 : 1 ≤ j0) :
    (shortIntervalSmoothCount Bstar H1 j0 D0 : ℝ) / (2 : ℝ) ^ H1 ≤
      (2 : ℝ) ^ (-(((D0 - j0 : ℕ) : ℝ) / (2 * (j0 : ℝ)))) *
        Real.exp (2 * (1 + Real.log (j0 : ℝ))) := by
  set U := Char2Chowla.Part17a.smoothPrimes j0
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_smoothPrimes hP
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => Char2Chowla.Part17a.monic_of_mem_smoothPrimes hP
  set Bad := (shortInterval Bstar H1).filter (fun F => D0 < (j0SmoothSqf j0 F).natDegree)
  set GoodS := U.powerset.filter (fun T => D0 - j0 < (∑ P ∈ T, P.natDegree) ∧ (∑ P ∈ T, P.natDegree) ≤ D0)
  have hcover : Bad ⊆ GoodS.biUnion (fun T => (shortInterval Bstar H1).filter (fun F => (∏ P ∈ T, P) ∣ F)) := by
    intro F hF
    have hFm := Finset.mem_filter.mp hF
    set S := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F)).filter (fun P => P.natDegree ≤ j0)
    have hSU : S ⊆ U := fun P hP => Char2Chowla.Part17a.mem_smoothPrimes.mpr
      ⟨(Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).irreducible,
        (Finset.mem_filter.mp hP).2⟩
    have hSdeg : (j0SmoothSqf j0 F).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    obtain ⟨T, hTS, hT1, hT2⟩ := exists_peeled_subset
      (fun P hP => (Finset.mem_filter.mp hP).2) hj0 (hSdeg ▸ hFm.2)
    have hTU : T ⊆ U := hTS.trans hSU
    have hF0 : F ≠ 0 := by
      intro h0; subst h0
      have hdeg0 : (j0SmoothSqf j0 0).natDegree = 0 := by
        unfold j0SmoothSqf
        have h1 : Char2Chowla.Part17a.sqfreePart (0 : (ZMod 2)[X]) = 1 := by
          unfold Char2Chowla.Part17a.sqfreePart; simp [Char2Chowla.Part17a.irredSupp]
        rw [h1]
        have h2 : Char2Chowla.Part17a.irredSupp (1 : (ZMod 2)[X]) = ∅ := by
          ext P; simp only [Finset.notMem_empty, iff_false]; intro hP
          have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
          exact hPr.not_dvd_one ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr one_ne_zero).mpr
            (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP))
        rw [h2]; simp
      have := hFm.2; omega
    have hdvd : (∏ P ∈ T, P) ∣ F := by
      have h1 : (∏ P ∈ T, P) ∣ Char2Chowla.Part17a.sqfreePart F := by
        rw [Char2Chowla.Part17a.prod_primes_dvd_iff T (fun P hP => hUpr P (hTU hP))]
        intro P hP
        exact (Char2Chowla.Part17a.dvd_iff_mult_pos (hUpr P (hTU hP))
          (Char2Chowla.Part17a.sqfreePart_ne_zero F)).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Finset.mem_filter.mp (hTS hP)).1)
      have h2 : Char2Chowla.Part17a.sqfreePart F ∣ F := by
        conv_rhs => rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF0]
        exact dvd_mul_right _ _
      exact dvd_trans h1 h2
    exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTU, hT1, hT2⟩,
      Finset.mem_filter.mpr ⟨hFm.1, hdvd⟩⟩
  set α : ℝ := 1 / (2 * (j0 : ℝ))
  have hα0 : 0 < α := by positivity
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hcard_le : (Bad.card : ℝ) / (2 : ℝ) ^ H1 ≤
      ∑ T ∈ GoodS, (2 : ℝ) ^ (-((∑ P ∈ T, P.natDegree : ℕ) : ℝ)) := by
    have h1R : (Bad.card : ℝ) ≤ ∑ T ∈ GoodS,
        (((shortInterval Bstar H1).filter (fun F => (∏ P ∈ T, P) ∣ F)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1)]
    refine h1R.trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun T hT => ?_)
    have hTU := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTle := (Finset.mem_filter.mp hT).2.2
    have hDm : (∏ P ∈ T, P).Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hUmon P (hTU hP))
    have hDd : (∏ P ∈ T, P).natDegree = ∑ P ∈ T, P.natDegree :=
      Polynomial.natDegree_prod_of_monic T _ (fun P hP => hUmon P (hTU hP))
    rw [card_shortInterval_dvd Bstar H1 hDm (by omega)]
    push_cast; rw [hDd]
    rw [← Real.rpow_natCast (2 : ℝ) H1, ← Real.rpow_add h2pos, ← Real.rpow_natCast (2 : ℝ)]
    refine le_of_eq (congrArg _ ?_); rw [Nat.cast_sub (by omega), Nat.cast_sum]; ring
  have hrankin : (∑ T ∈ GoodS, (2 : ℝ) ^ (-((∑ P ∈ T, P.natDegree : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ (-α * ((D0 - j0 : ℕ) : ℝ)) *
        ∑ T ∈ U.powerset, ∏ P ∈ T, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ T ∈ GoodS, (2 : ℝ) ^ (-α * ((D0 - j0 : ℕ) : ℝ)) *
            ∏ P ∈ T, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          have hgt := (Finset.mem_filter.mp hT).2.1
          have hprod : (∏ P ∈ T, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
              (2 : ℝ) ^ ((α - 1) * ((∑ P ∈ T, P.natDegree : ℕ) : ℝ)) := by
            rw [Nat.cast_sum, Finset.mul_sum]; simp_rw [Real.rpow_def_of_pos h2pos]
            rw [← Real.exp_sum, ← Finset.mul_sum]
          rw [hprod, ← Real.rpow_add h2pos]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hgtR : ((D0 - j0 : ℕ) : ℝ) ≤ ((∑ P ∈ T, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt hgt
          nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have heuler : (∑ T ∈ U.powerset, ∏ P ∈ T, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) ≤
      Real.exp (2 * (1 + Real.log (j0 : ℝ))) := by
    rw [← Finset.prod_one_add U]
    calc ∏ P ∈ U, (1 + (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))
        ≤ ∏ P ∈ U, Real.exp ((2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by
            have := Real.add_one_le_exp ((2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))); linarith)
      _ = Real.exp (∑ P ∈ U, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (2 * (1 + Real.log (j0 : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hpart : U = (Finset.Icc 1 j0).biUnion (fun k => Char2Chowla.Part17a.monicIrredFinset k) := by
            ext P; simp only [U, Char2Chowla.Part17a.mem_smoothPrimes, Finset.mem_biUnion,
              Finset.mem_Icc, Char2Chowla.Part17a.mem_monicIrredFinset]
            exact ⟨fun ⟨hIrr, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hIrr, hle⟩, hIrr, rfl⟩,
              fun ⟨k, ⟨_, hkj⟩, hIrr, hdeg⟩ => ⟨hIrr, hdeg ▸ hkj⟩⟩
          rw [hpart, Finset.sum_biUnion]
          · calc ∑ k ∈ Finset.Icc 1 j0, ∑ P ∈ Char2Chowla.Part17a.monicIrredFinset k,
                  (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))
                ≤ ∑ k ∈ Finset.Icc 1 j0, 2 * ((1 : ℝ) / (k : ℝ)) := by
                  refine Finset.sum_le_sum (fun k hk => ?_)
                  have hk1 := (Finset.mem_Icc.mp hk).1; have hkj := (Finset.mem_Icc.mp hk).2
                  have hcongr : (∑ P ∈ Char2Chowla.Part17a.monicIrredFinset k,
                      (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
                      (Char2Chowla.Part17a.I2 k : ℝ) * (2 : ℝ) ^ ((α - 1) * (k : ℝ)) := by
                    rw [Finset.sum_congr rfl (fun P hP => by rw [(Char2Chowla.Part17a.mem_monicIrredFinset.mp hP).2]),
                      Finset.sum_const, nsmul_eq_mul]; rfl
                  rw [hcongr]
                  have hI2 : (Char2Chowla.Part17a.I2 k : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) / (k : ℝ) := by
                    have hup := Char2Chowla.Part17a.I2_upper_bound hk1
                    rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < k) : (0 : ℝ) < (k : ℝ))]; linarith
                  have h2αk : (2 : ℝ) ^ (α * (k : ℝ)) ≤ 2 := by
                    have hexp : α * (k : ℝ) ≤ 1 := by
                      dsimp only [α]; rw [one_div_mul_eq_div, div_le_one (by positivity)]
                      have : (k : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast hkj
                      linarith
                    calc (2 : ℝ) ^ (α * (k : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
                      _ = 2 := Real.rpow_one 2
                  calc (Char2Chowla.Part17a.I2 k : ℝ) * (2 : ℝ) ^ ((α - 1) * (k : ℝ))
                      ≤ ((2 : ℝ) ^ (k : ℝ) / (k : ℝ)) * (2 : ℝ) ^ ((α - 1) * (k : ℝ)) :=
                        mul_le_mul_of_nonneg_right hI2 (by positivity)
                    _ = (2 : ℝ) ^ (α * (k : ℝ)) * ((1 : ℝ) / (k : ℝ)) := by
                        rw [div_mul_eq_mul_div, ← Real.rpow_add h2pos,
                          show (k : ℝ) + (α - 1) * (k : ℝ) = α * (k : ℝ) by ring]; ring
                    _ ≤ 2 * ((1 : ℝ) / (k : ℝ)) := mul_le_mul_of_nonneg_right h2αk (by positivity)
              _ = 2 * ∑ k ∈ Finset.Icc 1 j0, (1 : ℝ) / (k : ℝ) := (Finset.mul_sum _ _ _).symm
              _ ≤ 2 * (1 + Real.log (j0 : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log j0 hC0) (by norm_num)
          · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
            exact hij ((Char2Chowla.Part17a.mem_monicIrredFinset.mp hi).2.symm.trans
              (Char2Chowla.Part17a.mem_monicIrredFinset.mp hj).2)
  have hexp_eq : -α * ((D0 - j0 : ℕ) : ℝ) = -(((D0 - j0 : ℕ) : ℝ) / (2 * (j0 : ℝ))) := by
    dsimp only [α]; ring
  rw [← hexp_eq]
  exact hcard_le.trans (hrankin.trans (mul_le_mul_of_nonneg_left heuler (by positivity)))

/-! ## §4. Method-1 Short-Interval Squarefull Tail -/

/-- Count of polynomials in `B* + V_{H1}` whose squarefull part has degree `> hstar`. -/
noncomputable def shortIntervalSqfullCount (Bstar : (ZMod 2)[X]) (H1 hstar : ℕ) : ℕ :=
  ((shortInterval Bstar H1).filter (fun F => hstar < (Char2Chowla.Part17a.sqfullPart F).natDegree)).card

private theorem shortInterval_sqfull_geom_sum (H1 d1 : ℕ) :
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    (∑ h ∈ Finset.Icc (H1 + 1) d1, (2 : ℝ) ^ ((h : ℝ) / 2)) ≤ Csqf * (2 : ℝ) ^ ((d1 : ℝ) / 2) := by
  intro Csqf
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hbij : (∑ h ∈ Finset.Icc (H1 + 1) d1, (2 : ℝ) ^ ((h : ℝ) / 2)) ≤
      ∑ k ∈ Finset.range (d1 + 1), (2 : ℝ) ^ ((d1 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
    calc (∑ h ∈ Finset.Icc (H1 + 1) d1, (2 : ℝ) ^ ((h : ℝ) / 2))
        ≤ ∑ h ∈ Finset.Icc 0 d1, (2 : ℝ) ^ ((h : ℝ) / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hh).2⟩)
            (fun _ _ _ => by positivity)
      _ = ∑ k ∈ Finset.range (d1 + 1), (2 : ℝ) ^ ((d1 : ℝ) / 2) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by
          refine Finset.sum_bij (fun h _ => d1 - h)
            (fun h hh => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega))
            (fun a ha b hb hab => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
            (fun k hk => ⟨d1 - k, Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.sub_le _ _⟩,
              by have := Finset.mem_range.mp hk; omega⟩)
            (fun h hh => ?_)
          have hhd := (Finset.mem_Icc.mp hh).2
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add h2pos]
          congr 1; rw [Nat.cast_sub hhd]; ring
  rw [← Finset.mul_sum] at hbij
  have hlt1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hgs : (∑ k ∈ Finset.range (d1 + 1), ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ k) ≤ Csqf := by
    rw [geom_sum_eq hlt1.ne]
    have hpos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
    have hnn : (0 : ℝ) ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (d1 + 1) := by positivity
    rw [show (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (d1 + 1) - 1) / ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1) =
      (1 - ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (d1 + 1)) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) by
        have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 = -(1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        rw [this, div_neg]; ring]
    rw [div_le_iff₀ hpos, inv_mul_cancel₀ hpos.ne']; linarith
  calc _ ≤ (2 : ℝ) ^ ((d1 : ℝ) / 2) * Csqf := hbij.trans (mul_le_mul_of_nonneg_left hgs (by positivity))
    _ = Csqf * (2 : ℝ) ^ ((d1 : ℝ) / 2) := mul_comm _ _

/-- **Method-1 short-interval squarefull tail**: splits `deg(sqfullPart F) ≤ H1` (exact density `2^{-h}`)
against `deg(sqfullPart F) > H1` (`≤ 1` multiple per squarefull modulus `S`). -/
theorem method1_squarefull_short_interval {Bstar : (ZMod 2)[X]} {d1 H1 hstar : ℕ}
    (hdeg : Bstar.natDegree ≤ d1) (hH1d : H1 ≤ d1) :
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    (shortIntervalSqfullCount Bstar H1 hstar : ℝ) / (2 : ℝ) ^ H1 ≤
      Csqf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) +
        Csqf ^ 2 * (2 : ℝ) ^ ((d1 : ℝ) / 2 - (H1 : ℝ)) := by
  intro Csqf
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hCnn : 0 ≤ Csqf := inv_nonneg.mpr (by
    have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith)
  set Bad := (shortInterval Bstar H1).filter (fun F => hstar < (Char2Chowla.Part17a.sqfullPart F).natDegree)
  set BadLo := Bad.filter (fun F => (Char2Chowla.Part17a.sqfullPart F).natDegree ≤ H1)
  set BadHi := Bad.filter (fun F => H1 < (Char2Chowla.Part17a.sqfullPart F).natDegree)
  have hsplit : Bad.card ≤ BadLo.card + BadHi.card := by
    calc Bad.card ≤ (BadLo ∪ BadHi).card := Finset.card_le_card (fun F hF => by
          by_cases h : (Char2Chowla.Part17a.sqfullPart F).natDegree ≤ H1
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hF, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hF, by omega⟩))
      _ ≤ BadLo.card + BadHi.card := Finset.card_union_le _ _
  have hFdeg : ∀ F ∈ Bad, F ≠ 0 ∧ (Char2Chowla.Part17a.sqfullPart F).natDegree ≤ d1 := by
    intro F hF
    have hFm := Finset.mem_filter.mp hF
    have hF0 : F ≠ 0 := by
      intro h0; subst h0
      have : (Char2Chowla.Part17a.sqfullPart (0 : (ZMod 2)[X])).natDegree = 0 := by
        unfold Char2Chowla.Part17a.sqfullPart; simp [Char2Chowla.Part17a.irredSupp]
      have := hFm.2; omega
    have hdF : F.natDegree ≤ d1 := by
      have hm := mem_shortInterval_iff.mp hFm.1
      have hlt : (F + Bstar).natDegree ≤ d1 := by
        by_cases h0 : F + Bstar = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have := Polynomial.mem_degreeLT.mp hm
          rw [Polynomial.degree_eq_natDegree h0] at this
          have : (F + Bstar).natDegree < H1 := WithBot.coe_lt_coe.mp this
          omega
      have hFeq : F = (F + Bstar) + Bstar := by
        calc F = F + (Bstar + Bstar) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = (F + Bstar) + Bstar := by ring
      rw [hFeq]; exact (Polynomial.natDegree_add_le _ _).trans (max_le hlt hdeg)
    have hSdvd : Char2Chowla.Part17a.sqfullPart F ∣ F := by
      conv_rhs => rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF0]
      exact dvd_mul_left _ _
    exact ⟨hF0, (Polynomial.natDegree_le_of_dvd hSdvd hF0).trans hdF⟩
  have hLo : (BadLo.card : ℝ) / (2 : ℝ) ^ H1 ≤ Csqf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
    have hcov : BadLo ⊆ (Finset.Icc (hstar + 1) H1).biUnion (fun h =>
        (Char2Chowla.Part17a.sqfullPolyFinset h).biUnion (fun S =>
          (shortInterval Bstar H1).filter (fun F => S ∣ F))) := by
      intro F hF
      have hF1 := Finset.mem_filter.mp hF; have hF0 := (hFdeg F hF1.1).1
      refine Finset.mem_biUnion.mpr ⟨(Char2Chowla.Part17a.sqfullPart F).natDegree,
        Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hF1.1).2, hF1.2⟩,
        Finset.mem_biUnion.mpr ⟨Char2Chowla.Part17a.sqfullPart F,
          Char2Chowla.Part17a.mem_sqfullPolyFinset.mpr ⟨Char2Chowla.Part17a.sqfullPart_isSquarefull F, rfl⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF1.1).1, by
            have hfac := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF0
            exact ⟨Char2Chowla.Part17a.sqfreePart F, by rw [mul_comm]; exact hfac⟩⟩⟩⟩
    have hnat : BadLo.card ≤ ∑ h ∈ Finset.Icc (hstar + 1) H1,
        (Char2Chowla.Part17a.sqfullPolyFinset h).card * 2 ^ (H1 - h) := by
      refine ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun h hh => ?_))
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ S ∈ Char2Chowla.Part17a.sqfullPolyFinset h,
          ((shortInterval Bstar H1).filter (fun F => S ∣ F)).card = 2 ^ (H1 - h) := fun S hS => by
        have hSm := Char2Chowla.Part17a.mem_sqfullPolyFinset.mp hS
        rw [card_shortInterval_dvd Bstar H1 hSm.1.2.1 (by rw [hSm.2]; exact (Finset.mem_Icc.mp hh).2), hSm.2]
      rw [Finset.sum_congr rfl hle, Finset.sum_const, smul_eq_mul]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1)]
    have hR : (BadLo.card : ℝ) ≤ ∑ h ∈ Finset.Icc (hstar + 1) H1,
        (Csqf * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (H1 - h) := by
      have h1 : (BadLo.card : ℝ) ≤ ∑ h ∈ Finset.Icc (hstar + 1) H1,
          ((Char2Chowla.Part17a.sqfullPolyFinset h).card : ℝ) * (2 : ℝ) ^ (H1 - h) := by exact_mod_cast hnat
      refine h1.trans (Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_right ?_ (by positivity)))
      rw [Char2Chowla.Part17a.card_sqfullPolyFinset]; exact Char2Chowla.Part17a.sqfull_monic_card_bound h
    have hpt : ∀ h ∈ Finset.Icc (hstar + 1) H1,
        (Csqf * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (H1 - h) =
          Csqf * (2 : ℝ) ^ H1 * (2 : ℝ) ^ (-(h : ℝ) / 2) := fun h hh => by
      have hhd := (Finset.mem_Icc.mp hh).2
      rw [← Real.rpow_natCast (2 : ℝ) (H1 - h), ← Real.rpow_natCast (2 : ℝ) H1, Nat.cast_sub hhd]
      calc Csqf * (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ ((H1 : ℝ) - (h : ℝ))
          = Csqf * ((2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ ((H1 : ℝ) - (h : ℝ))) := by ring
        _ = Csqf * ((2 : ℝ) ^ (H1 : ℝ) * (2 : ℝ) ^ (-(h : ℝ) / 2)) := by
            rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]; congr 2; ring
        _ = _ := by ring
    have hgeom : (∑ h ∈ Finset.Icc (hstar + 1) H1, (2 : ℝ) ^ (-(h : ℝ) / 2)) ≤
        Csqf * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
      by_cases hle : hstar + 1 ≤ H1
      · have hIcc : Finset.Icc (hstar + 1) H1 = Finset.Ico (hstar + 1) (hstar + 1 + (H1 - hstar)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc]
        exact Char2Chowla.Part16.region_II_weight_bound (q := (2 : ℝ)) (by norm_num) hstar (H1 - hstar)
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    calc (BadLo.card : ℝ) ≤ Csqf * (2 : ℝ) ^ H1 * ∑ h ∈ Finset.Icc (hstar + 1) H1, (2 : ℝ) ^ (-(h : ℝ) / 2) := by
          rw [Finset.mul_sum]; exact hR.trans_eq (Finset.sum_congr rfl hpt)
      _ ≤ Csqf * (2 : ℝ) ^ H1 * (Csqf * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  have hHi : (BadHi.card : ℝ) / (2 : ℝ) ^ H1 ≤ Csqf ^ 2 * (2 : ℝ) ^ ((d1 : ℝ) / 2 - (H1 : ℝ)) := by
    have hcov : BadHi ⊆ (Finset.Icc (H1 + 1) d1).biUnion (fun h =>
        (Char2Chowla.Part17a.sqfullPolyFinset h).biUnion (fun S =>
          (shortInterval Bstar H1).filter (fun F => S ∣ F))) := by
      intro F hF
      have hF1 := Finset.mem_filter.mp hF; have ⟨hF0, hFd⟩ := hFdeg F hF1.1
      refine Finset.mem_biUnion.mpr ⟨(Char2Chowla.Part17a.sqfullPart F).natDegree,
        Finset.mem_Icc.mpr ⟨hF1.2, hFd⟩,
        Finset.mem_biUnion.mpr ⟨Char2Chowla.Part17a.sqfullPart F,
          Char2Chowla.Part17a.mem_sqfullPolyFinset.mpr ⟨Char2Chowla.Part17a.sqfullPart_isSquarefull F, rfl⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hF1.1).1, by
            have hfac := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF0
            exact ⟨Char2Chowla.Part17a.sqfreePart F, by rw [mul_comm]; exact hfac⟩⟩⟩⟩
    have hnat : BadHi.card ≤ ∑ h ∈ Finset.Icc (H1 + 1) d1, (Char2Chowla.Part17a.sqfullPolyFinset h).card := by
      refine ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun h hh => ?_))
      refine Finset.card_biUnion_le.trans ?_
      calc _ ≤ ∑ _S ∈ Char2Chowla.Part17a.sqfullPolyFinset h, 1 := Finset.sum_le_sum (fun S hS => by
            have hSm := Char2Chowla.Part17a.mem_sqfullPolyFinset.mp hS
            exact card_shortInterval_dvd_le_one Bstar H1 hSm.1.2.1 (by rw [hSm.2]; have := (Finset.mem_Icc.mp hh).1; omega))
        _ = (Char2Chowla.Part17a.sqfullPolyFinset h).card := by simp
    have hR : (BadHi.card : ℝ) ≤ Csqf * ∑ h ∈ Finset.Icc (H1 + 1) d1, (2 : ℝ) ^ ((h : ℝ) / 2) := by
      rw [Finset.mul_sum]
      have h1 : (BadHi.card : ℝ) ≤ ∑ h ∈ Finset.Icc (H1 + 1) d1,
          ((Char2Chowla.Part17a.sqfullPolyFinset h).card : ℝ) := by exact_mod_cast hnat
      refine h1.trans (Finset.sum_le_sum (fun h _ => ?_))
      rw [Char2Chowla.Part17a.card_sqfullPolyFinset]; exact Char2Chowla.Part17a.sqfull_monic_card_bound h
    have hsum_hi := shortInterval_sqfull_geom_sum H1 d1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ H1)]
    calc (BadHi.card : ℝ) ≤ Csqf * (Csqf * (2 : ℝ) ^ ((d1 : ℝ) / 2)) :=
          hR.trans (mul_le_mul_of_nonneg_left hsum_hi hCnn)
      _ = Csqf ^ 2 * (2 : ℝ) ^ ((d1 : ℝ) / 2 - (H1 : ℝ)) * (2 : ℝ) ^ H1 := by
          rw [← Real.rpow_natCast (2 : ℝ) H1, mul_assoc, ← Real.rpow_add h2pos]; ring_nf
  have hsplitR : (Bad.card : ℝ) ≤ (BadLo.card : ℝ) + (BadHi.card : ℝ) := by exact_mod_cast hsplit
  have hdiv : (Bad.card : ℝ) / (2 : ℝ) ^ H1 ≤ (BadLo.card : ℝ) / (2 : ℝ) ^ H1 + (BadHi.card : ℝ) / (2 : ℝ) ^ H1 := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hsplitR (by positivity)
  exact hdiv.trans (add_le_add hLo hHi)

/-! ## §5. Zero-Remainder 1-Linear-Form Polynomial Selberg Sieve -/

private noncomputable def selbergG1 (S : Finset (ZMod 2)[X]) : ℝ :=
  ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℤ))

private noncomputable def selbergH1 (S : Finset (ZMod 2)[X]) : ℝ :=
  ∏ P ∈ S, ((2 : ℝ) ^ P.natDegree - 1)

private theorem selbergG1_pos (S : Finset (ZMod 2)[X]) : 0 < selbergG1 S :=
  Finset.prod_pos (fun _ _ => by positivity)

private theorem selbergH1_pos {z : ℕ} {S : Finset (ZMod 2)[X]}
    (hS : S ⊆ Char2Chowla.Part17a.smoothPrimes z) : 0 < selbergH1 S := by
  refine Finset.prod_pos (fun P hP => ?_)
  have hd : 1 ≤ P.natDegree := Irreducible.natDegree_pos (Char2Chowla.Part17a.mem_smoothPrimes.mp (hS hP)).1
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hd
  linarith

private theorem selbergG1_union_eq (S₁ S₂ : Finset (ZMod 2)[X]) :
    selbergG1 (S₁ ∪ S₂) = selbergG1 S₁ * selbergG1 S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH1 E := by
  have h1 : selbergG1 (S₁ ∪ S₂) * selbergG1 (S₁ ∩ S₂) = selbergG1 S₁ * selbergG1 S₂ :=
    Finset.prod_union_inter
  have hinv : (selbergG1 (S₁ ∩ S₂))⁻¹ = ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH1 E := by
    unfold selbergG1 selbergH1
    rw [← Finset.prod_one_add (S₁ ∩ S₂), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [_root_.zpow_neg, zpow_natCast, inv_inv]; ring
  rw [← hinv, ← h1, mul_inv_cancel_right₀ (selbergG1_pos _).ne']

private theorem selberg1_J_ge (z : ℕ) :
    let U := (Char2Chowla.Part17a.smoothPrimes z).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)
    ((z + 1 : ℕ) : ℝ) ≤ ∑ E ∈ U, (selbergH1 E)⁻¹ := by
  intro U
  set AllM := (Finset.range (z + 1)).biUnion (fun k =>
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg k)).image Subtype.val)
  have hAll_sum : (∑ M ∈ AllM, (2 : ℝ) ^ (-(M.natDegree : ℤ))) = ((z + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_biUnion]
    · calc ∑ k ∈ Finset.range (z + 1), ∑ M ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg k)).image Subtype.val,
              (2 : ℝ) ^ (-(M.natDegree : ℤ))
          = ∑ k ∈ Finset.range (z + 1), (1 : ℝ) := by
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
            have hcon : ∀ M : Char2Chowla.Part16.MonicDeg k,
                (2 : ℝ) ^ (-(M.1.natDegree : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := fun M => by rw [M.2.2]
            simp_rw [hcon, Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2,
              nsmul_eq_mul, _root_.zpow_neg, zpow_natCast]
            push_cast; field_simp
        _ = ((z + 1 : ℕ) : ℝ) := by simp
    · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro M hi hj
      obtain ⟨Mi, _, rfl⟩ := Finset.mem_image.mp hi; obtain ⟨Mj, _, heq⟩ := Finset.mem_image.mp hj
      exact hij (Mi.2.2.symm.trans (by rw [← heq, Mj.2.2]))
  have hfiber : ∀ E ∈ U, (∑ M ∈ AllM.filter (fun M => Char2Chowla.Part17a.irredSupp M = E),
      (2 : ℝ) ^ (-(M.natDegree : ℤ))) ≤ (selbergH1 E)⁻¹ := by
    intro E hE
    have hEU := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
    have hinv_ge : ∀ P ∈ E, (∑ e ∈ Finset.Icc 1 z, (2 : ℝ) ^ (-(e * P.natDegree : ℤ))) ≤
        ((2 : ℝ) ^ P.natDegree - 1)⁻¹ := fun P hP => by
      have hd : 1 ≤ P.natDegree := Irreducible.natDegree_pos (Char2Chowla.Part17a.mem_smoothPrimes.mp (hEU hP)).1
      set r : ℝ := (2 : ℝ) ^ (-(P.natDegree : ℤ))
      have hr_pos : 0 < r := by positivity
      have hr_lt1 : r < 1 := by
        dsimp only [r]; rw [_root_.zpow_neg, zpow_natCast]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
      have hrew : (∑ e ∈ Finset.Icc 1 z, (2 : ℝ) ^ (-(e * P.natDegree : ℤ))) =
          r * ∑ j ∈ Finset.range z, r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e _ => e - 1)
          (fun e he => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp he; omega))
          (fun a ha b hb hab => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
          (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun e he => ?_)
        have he1 := (Finset.mem_Icc.mp he).1
        dsimp only [r]; rw [← pow_succ', Nat.sub_add_cancel he1, ← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring
      rw [hrew, geom_sum_eq hr_lt1.ne]
      have h1r : 0 < 1 - r := by linarith
      have hr_eq : ((2 : ℝ) ^ P.natDegree - 1)⁻¹ = r / (1 - r) := by
        dsimp only [r]; rw [_root_.zpow_neg, zpow_natCast]
        have h2p : (0 : ℝ) < (2 : ℝ) ^ P.natDegree := by positivity
        have h2p1 : (0 : ℝ) < (2 : ℝ) ^ P.natDegree - 1 := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
            calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
              _ ≤ (2 : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hd
          linarith
        field_simp [h2p.ne', h2p1.ne']
      rw [hr_eq, show r * ((r ^ z - 1) / (r - 1)) = r * (1 - r ^ z) / (1 - r) by
        have : r - 1 = -(1 - r) := by ring
        rw [this, div_neg]; ring]
      refine div_le_div_of_nonneg_right ?_ h1r.le
      nlinarith [pow_nonneg hr_pos.le z]
    have hprod_le : (∑ f ∈ Fintype.piFinset (fun _ : E => Finset.Icc 1 z),
        ∏ P : E, (2 : ℝ) ^ (-((f P : ℕ) * P.1.natDegree : ℤ))) ≤ (selbergH1 E)⁻¹ := by
      have hpi : (∑ f ∈ Fintype.piFinset (fun _ : E => Finset.Icc 1 z),
          ∏ P : E, (2 : ℝ) ^ (-((f P : ℕ) * P.1.natDegree : ℤ))) =
          ∏ P : E, ∑ e ∈ Finset.Icc 1 z, (2 : ℝ) ^ (-((e : ℕ) * P.1.natDegree : ℤ)) :=
        (Finset.prod_univ_sum (t := fun _ : E => Finset.Icc 1 z)
          (f := fun (P : E) (e : ℕ) => (2 : ℝ) ^ (-((e : ℕ) * P.1.natDegree : ℤ)))).symm
      rw [hpi]
      unfold selbergH1; rw [← Finset.prod_inv_distrib]
      conv_rhs => rw [← Finset.prod_coe_sort E (fun P => ((2 : ℝ) ^ P.natDegree - 1)⁻¹)]
      exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))
        (fun (P : E) _ => hinv_ge P.1 P.2)
    refine le_trans ?_ hprod_le
    let φ : (ZMod 2)[X] → (E → ℕ) := fun M P => Char2Chowla.Part17a.mult M P.1
    have hmaps_φ : ∀ M ∈ AllM.filter (fun M => Char2Chowla.Part17a.irredSupp M = E),
        φ M ∈ Fintype.piFinset (fun _ : E => Finset.Icc 1 z) := by
      intro M hM
      have hMm := Finset.mem_filter.mp hM
      obtain ⟨k, hk, hMk⟩ := Finset.mem_biUnion.mp hMm.1
      obtain ⟨M', _, rfl⟩ := Finset.mem_image.mp hMk
      rw [Fintype.mem_piFinset]; intro P
      have hPE : P.1 ∈ Char2Chowla.Part17a.irredSupp M'.1 := hMm.2.symm ▸ P.2
      have h1 : 1 ≤ Char2Chowla.Part17a.mult M'.1 P.1 := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hPE
      have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPE
      have hPdvd : P.1 ^ Char2Chowla.Part17a.mult M'.1 P.1 ∣ M'.1 :=
        (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPpr M'.2.1.ne_zero _).mpr le_rfl
      have hle_deg : Char2Chowla.Part17a.mult M'.1 P.1 * P.1.natDegree ≤ k := by
        have := Polynomial.natDegree_le_of_dvd hPdvd M'.2.1.ne_zero
        rw [Polynomial.natDegree_pow, M'.2.2] at this; exact this
      have hP1 : 1 ≤ P.1.natDegree := Irreducible.natDegree_pos hPpr.irreducible
      have hkz : k ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_Icc.mpr ⟨h1, by nlinarith⟩
    have hinj_φ : Set.InjOn φ (AllM.filter (fun M => Char2Chowla.Part17a.irredSupp M = E)) := by
      intro M₁ hM₁ M₂ hM₂ hmult
      have h1 := Finset.mem_filter.mp hM₁; have h2 := Finset.mem_filter.mp hM₂
      obtain ⟨k₁, _, hM1k⟩ := Finset.mem_biUnion.mp h1.1; obtain ⟨M₁', _, rfl⟩ := Finset.mem_image.mp hM1k
      obtain ⟨k₂, _, hM2k⟩ := Finset.mem_biUnion.mp h2.1; obtain ⟨M₂', _, rfl⟩ := Finset.mem_image.mp hM2k
      have hfac1 := Char2Chowla.Part17a.eq_prod_irredSupp M₁'.2.1.ne_zero
      have hfac2 := Char2Chowla.Part17a.eq_prod_irredSupp M₂'.2.1.ne_zero
      rw [hfac1, hfac2, h1.2, h2.2]
      exact Finset.prod_congr rfl (fun P hP => congrArg (P ^ ·) (congrFun hmult ⟨P, hP⟩))
    have hval_φ : ∀ M ∈ AllM.filter (fun M => Char2Chowla.Part17a.irredSupp M = E),
        (2 : ℝ) ^ (-(M.natDegree : ℤ)) = ∏ P : E, (2 : ℝ) ^ (-((φ M P : ℕ) * P.1.natDegree : ℤ)) := by
      intro M hM
      have hMm := Finset.mem_filter.mp hM
      obtain ⟨k, _, hMk⟩ := Finset.mem_biUnion.mp hMm.1; obtain ⟨M', _, rfl⟩ := Finset.mem_image.mp hMk
      have hfac := Char2Chowla.Part17a.eq_prod_irredSupp M'.2.1.ne_zero
      have hdeg : M'.1.natDegree = ∑ P ∈ E, Char2Chowla.Part17a.mult M'.1 P * P.natDegree := by
        conv_lhs => rw [hfac, hMm.2]
        rw [Polynomial.natDegree_prod_of_monic E _ (fun P hP =>
          (Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_smoothPrimes (hEU hP)).ne_zero).pow _)]
        exact Finset.sum_congr rfl (fun P _ => Polynomial.natDegree_pow _ _)
      rw [hdeg]
      have hcast : ∀ P : E, (2 : ℝ) ^ (-((φ M'.1 P : ℕ) * P.1.natDegree : ℤ)) =
          ((2 : ℝ) ^ (φ M'.1 P * P.1.natDegree))⁻¹ := fun P => by
        rw [show -((φ M'.1 P : ℕ) * P.1.natDegree : ℤ) = -((φ M'.1 P * P.1.natDegree : ℕ) : ℤ) by push_cast; rfl,
          _root_.zpow_neg, zpow_natCast]
      simp_rw [hcast]
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort E (fun P => Char2Chowla.Part17a.mult M'.1 P * P.natDegree),
        _root_.zpow_neg, zpow_natCast]
    rw [Finset.sum_congr rfl hval_φ, ← Finset.sum_image (f := fun f : E → ℕ =>
      ∏ P : E, (2 : ℝ) ^ (-((f P : ℕ) * P.1.natDegree : ℤ))) hinj_φ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps_φ) (fun _ _ _ => by positivity)
  rw [← hAll_sum]
  have hmaps : ∀ M ∈ AllM, Char2Chowla.Part17a.irredSupp M ∈ U := by
    intro M hM
    obtain ⟨k, hk, hMk⟩ := Finset.mem_biUnion.mp hM; obtain ⟨M', _, rfl⟩ := Finset.mem_image.mp hMk
    have hkz : k ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun P hP => ?_), ?_⟩
    · have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have hPM : P ∣ M'.1 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr M'.2.1.ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
      exact Char2Chowla.Part17a.mem_smoothPrimes.mpr
        ⟨hPpr.irreducible, (Polynomial.natDegree_le_of_dvd hPM M'.2.1.ne_zero).trans (by rw [M'.2.2]; exact hkz)⟩
    · have hprod_dvd : (∏ P ∈ Char2Chowla.Part17a.irredSupp M'.1, P) ∣ M'.1 := by
        rw [Char2Chowla.Part17a.prod_primes_dvd_iff _ (fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP)]
        intro P hP
        exact (Char2Chowla.Part17a.dvd_iff_mult_pos (Char2Chowla.Part17a.prime_of_mem_irredSupp hP) M'.2.1.ne_zero).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
      have hdeg := Polynomial.natDegree_le_of_dvd hprod_dvd M'.2.1.ne_zero
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP =>
        Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero),
        M'.2.2] at hdeg
      exact hdeg.trans hkz
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  exact Finset.sum_le_sum hfiber

private theorem selberg1_mobius_inv (z : ℕ) (y : Finset (ZMod 2)[X] → ℝ) :
    let U := (Char2Chowla.Part17a.smoothPrimes z).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)
    let lam : Finset (ZMod 2)[X] → ℝ := fun S =>
      (selbergG1 S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
    ∀ E₀ ∈ U, (∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * selbergG1 S) = y E₀ := by
  intro U lam E₀ hE₀
  have hrew : ∀ S ∈ U.filter (fun S => E₀ ⊆ S),
      lam S * selbergG1 S = ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := fun S _ => by
    dsimp only [lam]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (selbergG1_pos S).ne', one_mul]
  rw [Finset.sum_congr rfl hrew]
  have hswap : (∑ S ∈ U.filter (fun S => E₀ ⊆ S), ∑ E ∈ U.filter (fun E => S ⊆ E),
      (-1 : ℝ) ^ (E.card - S.card) * y E) =
      ∑ E ∈ U.filter (fun E => E₀ ⊆ E),
        y E * ∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) := by
    calc _ = ∑ S ∈ U, ∑ E ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun S _ => ?_)
          by_cases h : E₀ ⊆ S
          · rw [ite_eq_left h, Finset.sum_filter]; exact Finset.sum_congr rfl (fun E _ => by simp [h])
          · rw [ite_eq_right h]; symm; exact Finset.sum_eq_zero (fun E _ => by simp [h])
      _ = ∑ E ∈ U, ∑ S ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := Finset.sum_comm
      _ = _ := by
          conv_rhs => rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun E _ => ?_)
          by_cases hE : E₀ ⊆ E
          · rw [ite_eq_left hE, Finset.mul_sum]; conv_rhs => rw [Finset.sum_filter]
            exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
          · rw [ite_eq_right hE]
            exact Finset.sum_eq_zero (fun S _ => by rw [ite_eq_right (fun ⟨h1, h2⟩ => hE (h1.trans h2))])
  rw [hswap]
  have hinner : ∀ E ∈ U.filter (fun E => E₀ ⊆ E),
      (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) = if E = E₀ then 1 else 0 := by
    intro E hE
    have hEU := (Finset.mem_filter.mp hE).1; have hE₀E := (Finset.mem_filter.mp hE).2
    have hdown : U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E) = (E \ E₀).powerset.image (fun T => E₀ ∪ T) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨S \ E₀, Finset.sdiff_subset_sdiff h2 Subset.rfl, Finset.union_sdiff_of_subset h1⟩
      · rintro ⟨T, hT, rfl⟩
        have hsubE : E₀ ∪ T ⊆ E := Finset.union_subset hE₀E (hT.trans Finset.sdiff_subset)
        have hmE := Finset.mem_filter.mp hEU
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsubE.trans (Finset.mem_powerset.mp hmE.1)),
          (Finset.sum_le_sum_of_subset hsubE).trans hmE.2⟩, Finset.subset_union_left, hsubE⟩
    rw [hdown, Finset.sum_image]
    · have hcard : ∀ T ∈ (E \ E₀).powerset, E.card - (E₀ ∪ T).card = (E \ E₀).card - T.card := fun T hT => by
        have hdisj : Disjoint E₀ T := Finset.disjoint_left.mpr (fun x hx hxt =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hxt)).2 hx)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hE₀E]
        have := Finset.card_le_card hE₀E; omega
      have hrew2 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) =
          ∏ _x ∈ E \ E₀, ((1 : ℝ) + (-1 : ℝ)) := by
        have h1 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) =
            ∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ T.card := by
          refine Finset.sum_bij (fun T _ => (E \ E₀) \ T)
            (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
            (fun T₁ hT₁ T₂ hT₂ heq => by
              rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
                ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), heq])
            (fun T hT => ⟨(E \ E₀) \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
              Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
            (fun T hT => by
              rw [hcard T hT]; congr 1
              conv_rhs => rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT)])
        rw [h1, Finset.prod_one_add (E \ E₀)]; exact Finset.sum_congr rfl (fun T _ => by simp)
      rw [hrew2]
      by_cases hEE : E = E₀
      · subst hEE; simp
      · rw [ite_eq_right hEE]
        obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr (fun h => hEE (Finset.Subset.antisymm h hE₀E))
        exact Finset.prod_eq_zero hx (by norm_num)
    · intro T₁ hT₁ T₂ hT₂ heq
      have hd1 : Disjoint E₀ T₁ := Finset.disjoint_left.mpr (fun x hx hxt =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hxt)).2 hx)
      have hd2 : Disjoint E₀ T₂ := Finset.disjoint_left.mpr (fun x hx hxt =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hxt)).2 hx)
      dsimp only at heq
      rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
  rw [Finset.sum_congr rfl (fun E hE => by rw [hinner E hE]), Finset.sum_eq_single E₀]
  · simp
  · intro E _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hE₀, Subset.rfl⟩) hnot

private theorem selberg1_optimal_form (z : ℕ) :
    let U := (Char2Chowla.Part17a.smoothPrimes z).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)
    let J := ∑ E ∈ U, (selbergH1 E)⁻¹
    0 < J ∧ ∃ lam : Finset (ZMod 2)[X] → ℝ, lam ∅ = 1 ∧
      (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG1 (S₁ ∪ S₂)) = J⁻¹ := by
  intro U J
  have hHpos : ∀ E ∈ U, 0 < selbergH1 E := fun E hE =>
    selbergH1_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  have hJpos : 0 < J := lt_of_lt_of_le (by positivity) (selberg1_J_ge z)
  let y : Finset (ZMod 2)[X] → ℝ := fun E => (-1 : ℝ) ^ E.card / (selbergH1 E * J)
  let lam : Finset (ZMod 2)[X] → ℝ := fun S =>
    (selbergG1 S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  have hmob := selberg1_mobius_inv z y
  refine ⟨hJpos, lam, ?_, ?_⟩
  · dsimp only [lam, y]
    have hG0 : selbergG1 ∅ = 1 := rfl
    rw [hG0, inv_one, one_mul, show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset (ZMod 2)[X]).card) *
        ((-1 : ℝ) ^ E.card / (selbergH1 E * J)) = (selbergH1 E)⁻¹ / J := fun E _ => by
      simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (selbergH1 E * J))
          = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (selbergH1 E * J) := by ring
        _ = (selbergH1 E)⁻¹ / J := by rw [hsq]; field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hJpos.ne']
  · have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG1 (S₁ ∪ S₂)) =
        ∑ E ∈ U, selbergH1 E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * selbergG1 S) ^ 2 := by
      simp_rw [selbergG1_union_eq]
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * (selbergG1 S₁ * selbergG1 S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH1 E) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH1 E * (lam S₁ * selbergG1 S₁) * (lam S₂ * selbergG1 S₂) else 0 := by
        intro S₁ hS₁ S₂ _; rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        have hsub : (S₁ ∩ S₂).powerset ⊆ U := fun E hE => by
          have hm1 := Finset.mem_filter.mp hS₁
          have hES₁ : E ⊆ S₁ := (Finset.mem_powerset.mp hE).trans Finset.inter_subset_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hES₁.trans (Finset.mem_powerset.mp hm1.1)),
            (Finset.sum_le_sum_of_subset hES₁).trans hm1.2⟩
        have hfeq : U.filter (fun E => E ⊆ S₁ ∧ E ⊆ S₂) = (S₁ ∩ S₂).powerset := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub (Finset.mem_powerset.mpr (Finset.subset_inter h.1 h.2)), h⟩⟩
        rw [hfeq]; exact Finset.sum_congr rfl (fun E _ => by ring)
      calc _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, ∑ E ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH1 E * (lam S₁ * selbergG1 S₁) * (lam S₂ * selbergG1 S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH1 E * (lam S₁ * selbergG1 S₁) * (lam S₂ * selbergG1 S₂) else 0 := by
            rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        _ = _ := Finset.sum_congr rfl (fun E _ => by
            rw [sq, Finset.sum_mul, Finset.mul_sum]; conv_rhs => rw [Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S₁ _ => ?_)
            by_cases h1 : E ⊆ S₁
            · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum]; conv_rhs => rw [Finset.sum_filter]
              exact Finset.sum_congr rfl (fun S₂ _ => by by_cases h2 : E ⊆ S₂; simp [h1, h2]; ring; simp [h1, h2])
            · rw [ite_eq_right h1]; exact Finset.sum_eq_zero (fun S₂ _ => by simp [h1]))
    rw [hdiag]
    have hterm : ∀ E ∈ U, selbergH1 E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * selbergG1 S) ^ 2 =
        (selbergH1 E)⁻¹ / J ^ 2 := fun E hE => by
      rw [hmob E hE]; dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hHp := (hHpos E hE).ne'
      rw [div_pow, hsq]; field_simp [hHp, hJpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    change J / J ^ 2 = J⁻¹
    field_simp [hJpos.ne']

/-- **Zero-remainder 1-linear-form polynomial Selberg sieve** on `P₀ + V_N`:
for any `z ≥ 1` and `2 * z ≤ N`, at most `2^N / (z + 1)` elements of `P₀ + V_N` are irreducible
of degree `> z`. -/
theorem selberg_one_linear_sieve {N z : ℕ} (_hz : 1 ≤ z) (hN : 2 * z ≤ N) (P₀ : (ZMod 2)[X]) :
    (((shortInterval P₀ N).filter (fun F => Irreducible F ∧ z < F.natDegree)).card : ℝ) ≤
      (2 : ℝ) ^ N / ((z + 1 : ℕ) : ℝ) := by
  set U := (Char2Chowla.Part17a.smoothPrimes z).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)
  set J : ℝ := ∑ E ∈ U, (selbergH1 E)⁻¹
  obtain ⟨hJpos, lam, hlam0, hquad⟩ := selberg1_optimal_form z
  set Good := (shortInterval P₀ N).filter (fun F => Irreducible F ∧ z < F.natDegree)
  have hpt : ∀ F ∈ Good, (1 : ℝ) ≤ (∑ S ∈ U, if (∏ P ∈ S, P) ∣ F then lam S else 0) ^ 2 := by
    intro F hF
    obtain ⟨hIrr, hdeg⟩ := (Finset.mem_filter.mp hF).2
    have honly : ∀ S ∈ U, (∏ P ∈ S, P) ∣ F → S = ∅ := by
      intro S hS hdvd; by_contra hne
      obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hPsm := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hPS
      have hPpr := Char2Chowla.Part17a.prime_of_mem_smoothPrimes hPsm
      have hPdeg := (Char2Chowla.Part17a.mem_smoothPrimes.mp hPsm).2
      have hPF := dvd_trans (Finset.dvd_prod_of_mem (fun Q => Q) hPS) hdvd
      have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hPpr
        (Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mp hIrr) hPF
      rw [heq] at hPdeg; omega
    have hsum1 : (∑ S ∈ U, if (∏ P ∈ S, P) ∣ F then lam S else 0) = 1 := by
      rw [Finset.sum_eq_single ∅]
      · simp [hlam0]
      · intro S hS hne; rw [ite_eq_right (fun hd => hne (honly S hS hd))]
      · intro hnot; exact absurd (by simp [U]) hnot
    rw [hsum1]; norm_num
  have hcard_le : (Good.card : ℝ) ≤ (2 : ℝ) ^ N * J⁻¹ := by
    calc (Good.card : ℝ) = ∑ _F ∈ Good, (1 : ℝ) := by simp
      _ ≤ ∑ F ∈ shortInterval P₀ N, (∑ S ∈ U, if (∏ P ∈ S, P) ∣ F then lam S else 0) ^ 2 :=
          (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _))
      _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
            (((shortInterval P₀ N).filter (fun F => (∏ P ∈ S₁ ∪ S₂, P) ∣ F)).card : ℝ) := by
          have hsq : ∀ F : (ZMod 2)[X],
              (∑ S ∈ U, if (∏ P ∈ S, P) ∣ F then lam S else 0) ^ 2 =
              ∑ S₁ ∈ U, ∑ S₂ ∈ U, if (∏ P ∈ S₁ ∪ S₂, P) ∣ F then lam S₁ * lam S₂ else 0 := fun F => by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
            have hpr : ∀ S ∈ U, ∀ P ∈ S, Prime P := fun S hS P hP =>
              Char2Chowla.Part17a.prime_of_mem_smoothPrimes (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hP)
            have hiff : ((∏ P ∈ S₁, P) ∣ F ∧ (∏ P ∈ S₂, P) ∣ F) ↔ (∏ P ∈ S₁ ∪ S₂, P) ∣ F := by
              rw [Char2Chowla.Part17a.prod_primes_dvd_iff S₁ (hpr S₁ hS₁),
                Char2Chowla.Part17a.prod_primes_dvd_iff S₂ (hpr S₂ hS₂),
                Char2Chowla.Part17a.prod_primes_dvd_iff (S₁ ∪ S₂) (fun P hP =>
                  (Finset.mem_union.mp hP).elim (hpr S₁ hS₁ P) (hpr S₂ hS₂ P))]
              exact ⟨fun ⟨h1, h2⟩ P hP => (Finset.mem_union.mp hP).elim (h1 P) (h2 P),
                fun h => ⟨fun P hP => h P (Finset.mem_union_left _ hP), fun P hP => h P (Finset.mem_union_right _ hP)⟩⟩
            by_cases h1 : (∏ P ∈ S₁, P) ∣ F
            · by_cases h2 : (∏ P ∈ S₂, P) ∣ F
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
              · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun hu => h2 (hiff.mpr hu).2)]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hu => h1 (hiff.mpr hu).1)]
          simp_rw [hsq]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S₁ _ => ?_); rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun S₂ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm])
      _ = (2 : ℝ) ^ N * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG1 (S₁ ∪ S₂) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hmon : ∀ P ∈ S₁ ∪ S₂, P.Monic := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => Char2Chowla.Part17a.monic_of_mem_smoothPrimes (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1 h))
            (fun h => Char2Chowla.Part17a.monic_of_mem_smoothPrimes (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1 h))
          have hDm : (∏ P ∈ S₁ ∪ S₂, P).Monic := Polynomial.monic_prod_of_monic _ _ hmon
          have hDd : (∏ P ∈ S₁ ∪ S₂, P).natDegree = ∑ P ∈ S₁ ∪ S₂, P.natDegree :=
            Polynomial.natDegree_prod_of_monic _ _ hmon
          have hdeg_le : (∏ P ∈ S₁ ∪ S₂, P).natDegree ≤ N := by
            rw [hDd]; have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
            have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree); omega
          rw [card_shortInterval_dvd P₀ N hDm hdeg_le]
          have hGeq : ((2 ^ (N - (∏ P ∈ S₁ ∪ S₂, P).natDegree) : ℕ) : ℝ) = (2 : ℝ) ^ N * selbergG1 (S₁ ∪ S₂) := by
            unfold selbergG1; simp_rw [_root_.zpow_neg, zpow_natCast]
            rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hDd]
            push_cast
            rw [show (2 : ℝ) ^ N = (2 : ℝ) ^ (N - (∏ P ∈ S₁ ∪ S₂, P).natDegree) *
              (2 : ℝ) ^ (∏ P ∈ S₁ ∪ S₂, P).natDegree by rw [← pow_add, Nat.sub_add_cancel hdeg_le]]
            field_simp
          rw [hGeq]; ring
      _ = (2 : ℝ) ^ N * J⁻¹ := by rw [hquad]
  have hJinv : J⁻¹ ≤ ((z + 1 : ℕ) : ℝ)⁻¹ :=
    inv_anti₀ (by positivity) (selberg1_J_ge z)
  calc (Good.card : ℝ) ≤ (2 : ℝ) ^ N * J⁻¹ := hcard_le
    _ ≤ (2 : ℝ) ^ N * ((z + 1 : ℕ) : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hJinv (by positivity)
    _ = (2 : ℝ) ^ N / ((z + 1 : ℕ) : ℝ) := by rw [div_eq_mul_inv]

end Char2Chowla.Part25a1
