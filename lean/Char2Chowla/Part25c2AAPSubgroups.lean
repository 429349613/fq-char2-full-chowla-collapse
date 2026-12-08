/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c1ModulusDecompAndInjectivity
import Char2Chowla.Part24b1MultiFibreVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c2A-Subgroups: AP Sub-Box Subgroups & Prefactor-1 Fourier Completion

Helper module for `Part25c2AAPVdC`:
1. `qfnRem`: reduced modulus `Q_fn / gcd(Q_fn, R^2)` and exact cardinality/congruence bounds on
   `Y_AP,R = Y_FN(Q_fn) ∩ Y_0(R)` (requiring ZERO coprimality between `Q_fn` and `R`).
2. `card_frobNorm_congr_le_any`: congruence bound for arbitrary (not necessarily square) `c` mod `P`.
3. `abs_apSubBox_delta_chiProd_le`: exact prefactor-`1` Fourier completion over `Y_FN(Q_fn)` via
   `Part25c1.ap_fourier_completion_injective` and `Part17g.two_pow_mul_sum_frobBox_fourier`.

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25c2ASub

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1A
open Char2Chowla.Part24b1
open Char2Chowla.Part25c1
open scoped Classical

/-! ## §1. Multiplicity & Division Utilities, `qfnRem`, and AP Subgroups -/

theorem dvd_iff_mult_le_zmod2 {A B : (ZMod 2)[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    A ∣ B ↔ ∀ P : (ZMod 2)[X], Prime P → Char2Chowla.Part17a.mult A P ≤ Char2Chowla.Part17a.mult B P := by
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hA hB, Multiset.le_iff_count]
  constructor
  · intro h P _; exact h P
  · intro h P
    by_cases hmem : P ∈ UniqueFactorizationMonoid.normalizedFactors A
    · exact h P (UniqueFactorizationMonoid.prime_of_normalized_factor P hmem)
    · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le _

theorem mult_prime_self_zmod2 {P : (ZMod 2)[X]} (hP : Prime P) :
    Char2Chowla.Part17a.mult P P = 1 := by
  unfold Char2Chowla.Part17a.mult
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hP.irreducible,
    Char2Chowla.Part17a.normalize_zmod2 P]
  simp

theorem mul_divByMonic_cancel_left_zmod2 {R : (ZMod 2)[X]} (hRm : R.Monic) (a : (ZMod 2)[X]) :
    (R * a) /ₘ R = a := by
  have hdiv := Polynomial.modByMonic_add_div (R * a) R
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hRm).mpr (dvd_mul_right R a), zero_add] at hdiv
  exact mul_left_cancel₀ hRm.ne_zero hdiv

/-- Reduced modulus `Q_fn / gcd(Q_fn, R^2)` governing `Q_fn ∣ R^2 * Z`. -/
noncomputable def qfnRem (Qfn R : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ Char2Chowla.Part17a.irredSupp Qfn,
    P ^ (Char2Chowla.Part17a.mult Qfn P - min (Char2Chowla.Part17a.mult Qfn P) (2 * Char2Chowla.Part17a.mult R P))

theorem qfnRem_monic (Qfn R : (ZMod 2)[X]) : (qfnRem Qfn R).Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ hP =>
    (Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero).pow _)

theorem qfnRem_dvd_self {Qfn : (ZMod 2)[X]} (hQfn : Qfn.Monic) (R : (ZMod 2)[X]) :
    qfnRem Qfn R ∣ Qfn := by
  conv_rhs => rw [Char2Chowla.Part17a.eq_prod_irredSupp hQfn.ne_zero]
  unfold qfnRem
  exact Finset.prod_dvd_prod_of_dvd _ _ (fun P _ => pow_dvd_pow P (Nat.sub_le _ _))

private theorem mult_qfnRem_of_mem {Qfn R P : (ZMod 2)[X]} (hP : Prime P)
    (hPQ : P ∈ Char2Chowla.Part17a.irredSupp Qfn) :
    Char2Chowla.Part17a.mult (qfnRem Qfn R) P =
      Char2Chowla.Part17a.mult Qfn P - min (Char2Chowla.Part17a.mult Qfn P) (2 * Char2Chowla.Part17a.mult R P) := by
  unfold qfnRem
  rw [← Finset.mul_prod_erase _ _ hPQ, Char2Chowla.Part17a.mult_mul (pow_ne_zero _ hP.ne_zero)
    (Finset.prod_ne_zero_iff.mpr (fun Q hQ => pow_ne_zero _ (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_erase.mp hQ).2).ne_zero))]
  have h1 : ∀ k : ℕ, Char2Chowla.Part17a.mult (P ^ k) P = k := fun k => by
    induction k with
    | zero => simp [Char2Chowla.Part17a.mult]
    | succ n ih =>
      rw [pow_succ, Char2Chowla.Part17a.mult_mul (pow_ne_zero n hP.ne_zero) hP.ne_zero, ih, mult_prime_self_zmod2 hP]
  have h2 : Char2Chowla.Part17a.mult (∏ Q ∈ (Char2Chowla.Part17a.irredSupp Qfn).erase P,
      Q ^ (Char2Chowla.Part17a.mult Qfn Q - min (Char2Chowla.Part17a.mult Qfn Q) (2 * Char2Chowla.Part17a.mult R Q))) P = 0 := by
    by_contra hpos
    have hdvd := (Char2Chowla.Part17a.dvd_iff_mult_pos hP (Finset.prod_ne_zero_iff.mpr (fun Q hQ =>
      pow_ne_zero _ (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_erase.mp hQ).2).ne_zero))).mpr (Nat.pos_of_ne_zero hpos)
    obtain ⟨Q, hQ, hPQ'⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hP hdvd
    exact (Finset.mem_erase.mp hQ).1 (Char2Chowla.Part17a.prime_dvd_prime_eq hP
      (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_erase.mp hQ).2) (hP.dvd_of_dvd_pow hPQ')).symm
  rw [h1, h2, add_zero]

theorem qfnRem_deg_le_sub_of_dvd {Qfn R S : (ZMod 2)[X]} (hQfn : Qfn.Monic) (hRm : R.Monic) (hSm : S.Monic)
    (hSQ : S ∣ Qfn) (hSR : S ∣ R) :
    (qfnRem Qfn R).natDegree + S.natDegree ≤ Qfn.natDegree := by
  have hprod_dvd : qfnRem Qfn R * S ∣ Qfn := by
    rw [dvd_iff_mult_le_zmod2 (mul_ne_zero (qfnRem_monic Qfn R).ne_zero hSm.ne_zero) hQfn.ne_zero]
    intro P hP
    rw [Char2Chowla.Part17a.mult_mul (qfnRem_monic Qfn R).ne_zero hSm.ne_zero]
    have hS_le_Q := (dvd_iff_mult_le_zmod2 hSm.ne_zero hQfn.ne_zero).mp hSQ P hP
    have hS_le_R := (dvd_iff_mult_le_zmod2 hSm.ne_zero hRm.ne_zero).mp hSR P hP
    by_cases hPQ : P ∈ Char2Chowla.Part17a.irredSupp Qfn
    · rw [mult_qfnRem_of_mem hP hPQ]; omega
    · have h0 : Char2Chowla.Part17a.mult Qfn P = 0 := by
        by_contra hne; exact hPQ (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
      have hq0 : Char2Chowla.Part17a.mult (qfnRem Qfn R) P = 0 :=
        Nat.eq_zero_of_le_zero (h0 ▸ (dvd_iff_mult_le_zmod2 (qfnRem_monic Qfn R).ne_zero hQfn.ne_zero).mp (qfnRem_dvd_self hQfn R) P hP)
      omega
  have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hQfn.ne_zero
  rwa [Polynomial.natDegree_mul (qfnRem_monic Qfn R).ne_zero hSm.ne_zero] at hle

theorem dvd_mul_sq_iff_qfnRem_dvd {Qfn R : (ZMod 2)[X]} (hQfn : Qfn.Monic) (hRm : R.Monic) (Z : (ZMod 2)[X]) :
    Qfn ∣ R ^ 2 * Z ↔ qfnRem Qfn R ∣ Z := by
  by_cases hZ : Z = 0
  · subst hZ; simp
  · rw [dvd_iff_mult_le_zmod2 hQfn.ne_zero (mul_ne_zero (pow_ne_zero 2 hRm.ne_zero) hZ),
      dvd_iff_mult_le_zmod2 (qfnRem_monic Qfn R).ne_zero hZ]
    refine forall₂_congr (fun P hP => ?_)
    rw [Char2Chowla.Part17a.mult_mul (pow_ne_zero 2 hRm.ne_zero) hZ,
      show R ^ 2 = R * R from sq R, Char2Chowla.Part17a.mult_mul hRm.ne_zero hRm.ne_zero]
    by_cases hPQ : P ∈ Char2Chowla.Part17a.irredSupp Qfn
    · rw [mult_qfnRem_of_mem hP hPQ]; omega
    · have h0 : Char2Chowla.Part17a.mult Qfn P = 0 := by
        by_contra hne; exact hPQ (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
      have hq0 : Char2Chowla.Part17a.mult (qfnRem Qfn R) P = 0 :=
        Nat.eq_zero_of_le_zero (h0 ▸ (dvd_iff_mult_le_zmod2 (qfnRem_monic Qfn R).ne_zero hQfn.ne_zero).mp (qfnRem_dvd_self hQfn R) P hP)
      rw [h0, hq0]; simp

/-- Finite `F_2`-vector space `GAP α β Qfn = {g : GBox α β // g ∈ subgroupFN α β Qfn}`. -/
abbrev GAP (α β : ℕ) (Qfn : (ZMod 2)[X]) := ↥(subgroupFN α β Qfn)

theorem card_GAP {α β : ℕ} (hbal : α = β ∨ α = β + 1) {Qfn : (ZMod 2)[X]}
    (hQfn : Qfn.Monic) (hQle : Qfn.natDegree ≤ α + β) :
    Fintype.card (GAP α β Qfn) = 2 ^ (α + β - Qfn.natDegree) := by
  have h1 := card_subgroupFN hbal hQfn hQle
  unfold subgroupCard at h1; rwa [Fintype.card_subtype]

/-- Step-0 subgroup `Y_AP,R ≤ GAP α β Qfn` of elements divisible by `R` in both coordinates. -/
noncomputable def subgroupAP_R (α β : ℕ) (Qfn R : (ZMod 2)[X]) : AddSubgroup (GAP α β Qfn) where
  carrier := {g | g.1 ∈ subgroupR α β R}
  zero_mem' := (subgroupR α β R).zero_mem
  add_mem' ha hb := (subgroupR α β R).add_mem ha hb
  neg_mem' ha := (subgroupR α β R).neg_mem ha

/-- Bin/final subgroup `Y_AP,FN(Bmod) ≤ GAP α β Qfn` (`Qfn ∣ Bmod`). -/
noncomputable def subgroupAP_FN (α β : ℕ) (Qfn Bmod : (ZMod 2)[X]) : AddSubgroup (GAP α β Qfn) where
  carrier := {g | g.1 ∈ subgroupFN α β Bmod}
  zero_mem' := (subgroupFN α β Bmod).zero_mem
  add_mem' ha hb := (subgroupFN α β Bmod).add_mem ha hb
  neg_mem' ha := (subgroupFN α β Bmod).neg_mem ha

theorem card_subgroupAP_R {α β : ℕ} (hbal : α = β ∨ α = β + 1) {Qfn R : (ZMod 2)[X]}
    (hQfn : Qfn.Monic) (hRm : R.Monic) (hRA : R.natDegree ≤ α) (hRB : R.natDegree ≤ β)
    (hrem : (qfnRem Qfn R).natDegree ≤ (α - R.natDegree) + (β - R.natDegree)) :
    subgroupCard (subgroupAP_R α β Qfn R) =
      2 ^ ((α - R.natDegree) + (β - R.natDegree) - (qfnRem Qfn R).natDegree) := by
  have hbal' : α - R.natDegree = β - R.natDegree ∨ α - R.natDegree = β - R.natDegree + 1 := by omega
  have hbij : (Finset.univ.filter (· ∈ subgroupAP_R α β Qfn R)).card =
      (frobNormSubspace (α - R.natDegree) (β - R.natDegree) (qfnRem Qfn R)).card := by
    refine Finset.card_bij (fun g _ => (g.1.1.1 /ₘ R, g.1.2.1 /ₘ R)) ?_ ?_ ?_
    · intro g hg
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp hg).2
      have hq1 : g.1.1.1 /ₘ R = a := by rw [ha, mul_divByMonic_cancel_left_zmod2 hRm]
      have hq2 : g.1.2.1 /ₘ R = b := by rw [hb, mul_divByMonic_cancel_left_zmod2 hRm]
      rw [hq1, hq2, mem_frobNormSubspace_iff hbal' (qfnRem_monic Qfn R) hrem]
      have ha_lt : a ∈ Polynomial.degreeLT (ZMod 2) (α - R.natDegree) := by
        rw [Polynomial.mem_degreeLT]; by_cases ha0 : a = 0
        · rw [ha0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp g.1.1.2
          rw [ha, Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero ha0), Polynomial.natDegree_mul hRm.ne_zero ha0] at hlt
          have h1 : R.natDegree + a.natDegree < α := WithBot.coe_lt_coe.mp hlt
          rw [Polynomial.degree_eq_natDegree ha0]; exact WithBot.coe_lt_coe.mpr (show a.natDegree < α - R.natDegree by omega)
      have hb_lt : b ∈ Polynomial.degreeLT (ZMod 2) (β - R.natDegree) := by
        rw [Polynomial.mem_degreeLT]; by_cases hb0 : b = 0
        · rw [hb0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp g.1.2.2
          rw [hb, Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero hb0), Polynomial.natDegree_mul hRm.ne_zero hb0] at hlt
          have h1 : R.natDegree + b.natDegree < β := WithBot.coe_lt_coe.mp hlt
          rw [Polynomial.degree_eq_natDegree hb0]; exact WithBot.coe_lt_coe.mpr (show b.natDegree < β - R.natDegree by omega)
      refine ⟨mem_subBox_iff.mpr ⟨by simpa using ha_lt, by simpa using hb_lt⟩, ?_⟩
      have hfn : frobNormMap (gboxVal g.1) = R ^ 2 * frobNormMap (a, b) := by unfold frobNormMap gboxVal; rw [ha, hb]; ring
      exact (dvd_mul_sq_iff_qfnRem_dvd hQfn hRm _).mp (hfn ▸ g.2)
    · intro g₁ h1 g₂ h2 heq
      obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := (Finset.mem_filter.mp h2).2
      have h1' : a₁ = a₂ := by
        have := congrArg Prod.fst heq; dsimp only at this
        rwa [ha₁, ha₂, mul_divByMonic_cancel_left_zmod2 hRm, mul_divByMonic_cancel_left_zmod2 hRm] at this
      have h2' : b₁ = b₂ := by
        have := congrArg Prod.snd heq; dsimp only at this
        rwa [hb₁, hb₂, mul_divByMonic_cancel_left_zmod2 hRm, mul_divByMonic_cancel_left_zmod2 hRm] at this
      exact Subtype.ext (Prod.ext (Subtype.ext (by rw [ha₁, ha₂, h1'])) (Subtype.ext (by rw [hb₁, hb₂, h2'])))
    · intro δ hδ
      obtain ⟨hsub, hdvd⟩ := (mem_frobNormSubspace_iff hbal' (qfnRem_monic Qfn R) hrem δ).mp hδ
      obtain ⟨ha, hb⟩ := mem_subBox_iff.mp hsub; simp only [Prod.fst_zero, Prod.snd_zero, add_zero] at ha hb
      have hRa : R * δ.1 ∈ Polynomial.degreeLT (ZMod 2) α := by
        rw [Polynomial.mem_degreeLT]; by_cases h0 : δ.1 = 0
        · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp ha; rw [Polynomial.degree_eq_natDegree h0] at hlt
          have h1 : δ.1.natDegree < α - R.natDegree := WithBot.coe_lt_coe.mp hlt
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero h0), Polynomial.natDegree_mul hRm.ne_zero h0]
          exact WithBot.coe_lt_coe.mpr (show R.natDegree + δ.1.natDegree < α by omega)
      have hRb : R * δ.2 ∈ Polynomial.degreeLT (ZMod 2) β := by
        rw [Polynomial.mem_degreeLT]; by_cases h0 : δ.2 = 0
        · rw [h0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp hb; rw [Polynomial.degree_eq_natDegree h0] at hlt
          have h1 : δ.2.natDegree < β - R.natDegree := WithBot.coe_lt_coe.mp hlt
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero h0), Polynomial.natDegree_mul hRm.ne_zero h0]
          exact WithBot.coe_lt_coe.mpr (show R.natDegree + δ.2.natDegree < β by omega)
      have hfn : frobNormMap (gboxVal (⟨R * δ.1, hRa⟩, ⟨R * δ.2, hRb⟩)) = R ^ 2 * frobNormMap δ := by unfold frobNormMap gboxVal; ring
      refine ⟨⟨(⟨R * δ.1, hRa⟩, ⟨R * δ.2, hRb⟩), by change Qfn ∣ frobNormMap _; rw [hfn]; exact (dvd_mul_sq_iff_qfnRem_dvd hQfn hRm _).mpr hdvd⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨δ.1, rfl⟩, ⟨δ.2, rfl⟩⟩⟩, Prod.ext ?_ ?_⟩
      · exact mul_divByMonic_cancel_left_zmod2 hRm δ.1
      · exact mul_divByMonic_cancel_left_zmod2 hRm δ.2
  unfold subgroupCard; rw [hbij, card_frobNormSubspace hbal' (qfnRem_monic Qfn R) hrem]

theorem card_subgroupAP_FN {α β : ℕ} (hbal : α = β ∨ α = β + 1) {Qfn Bmod : (ZMod 2)[X]}
    (hBmod : Bmod.Monic) (hQB : Qfn ∣ Bmod) (hBle : Bmod.natDegree ≤ α + β) :
    subgroupCard (subgroupAP_FN α β Qfn Bmod) = 2 ^ (α + β - Bmod.natDegree) := by
  have hbij : (Finset.univ.filter (· ∈ subgroupAP_FN α β Qfn Bmod)).card =
      (Finset.univ.filter (· ∈ subgroupFN α β Bmod)).card :=
    Finset.card_bij (fun g _ => g.1) (fun g hg => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, dvd_trans hQB (Finset.mem_filter.mp hx).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, rfl⟩)
  unfold subgroupCard; rw [hbij]; exact card_subgroupFN hbal hBmod hBle

theorem card_subgroupAP_R_congr_le {α β : ℕ} (hbal : α = β ∨ α = β + 1) {Qfn R P : (ZMod 2)[X]}
    (hQfn : Qfn.Monic) (hRm : R.Monic) (hPm : P.Monic)
    (hcprQ : IsCoprime Qfn P) (hcprR : IsCoprime R P)
    (hRA : R.natDegree ≤ α) (hRB : R.natDegree ≤ β)
    (hrem : (qfnRem Qfn R).natDegree ≤ (α - R.natDegree) + (β - R.natDegree)) (t : (ZMod 2)[X]) :
    ((Finset.univ.filter (· ∈ subgroupAP_R α β Qfn R)).filter
      (fun g => P ∣ frobNormMap (gboxVal g.1) - t ^ 2)).card ≤
      2 ^ ((α - R.natDegree) + (β - R.natDegree) - (qfnRem Qfn R).natDegree) / 2 ^ P.natDegree + 1 := by
  have hbal' : α - R.natDegree = β - R.natDegree ∨ α - R.natDegree = β - R.natDegree + 1 := by omega
  obtain ⟨u, v, huv⟩ := hcprR
  have hcpr_rem : IsCoprime (qfnRem Qfn R) P := by
    obtain ⟨q, hq⟩ := qfnRem_dvd_self hQfn R; rw [hq] at hcprQ; exact IsCoprime.of_mul_left_left hcprQ
  have hinj : ((Finset.univ.filter (· ∈ subgroupAP_R α β Qfn R)).filter
      (fun g => P ∣ frobNormMap (gboxVal g.1) - t ^ 2)).card ≤
      ((frobNormSubspace (α - R.natDegree) (β - R.natDegree) (qfnRem Qfn R)).filter
        (fun δ => P ∣ frobNormMap δ - (u * t) ^ 2)).card := by
    refine Finset.card_le_card_of_injOn (fun g => (g.1.1.1 /ₘ R, g.1.2.1 /ₘ R)) (fun g hg => ?_) (fun g₁ h1 g₂ h2 heq => ?_)
    · have hm := Finset.mem_filter.mp hg
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (Finset.mem_filter.mp hm.1).2
      have hq1 : g.1.1.1 /ₘ R = a := by rw [ha, mul_divByMonic_cancel_left_zmod2 hRm]
      have hq2 : g.1.2.1 /ₘ R = b := by rw [hb, mul_divByMonic_cancel_left_zmod2 hRm]
      dsimp only; rw [hq1, hq2]
      have ha_lt : a ∈ Polynomial.degreeLT (ZMod 2) (α - R.natDegree) := by
        rw [Polynomial.mem_degreeLT]; by_cases ha0 : a = 0
        · rw [ha0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp g.1.1.2
          rw [ha, Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero ha0), Polynomial.natDegree_mul hRm.ne_zero ha0] at hlt
          have h1 : R.natDegree + a.natDegree < α := WithBot.coe_lt_coe.mp hlt
          rw [Polynomial.degree_eq_natDegree ha0]; exact WithBot.coe_lt_coe.mpr (show a.natDegree < α - R.natDegree by omega)
      have hb_lt : b ∈ Polynomial.degreeLT (ZMod 2) (β - R.natDegree) := by
        rw [Polynomial.mem_degreeLT]; by_cases hb0 : b = 0
        · rw [hb0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hlt := Polynomial.mem_degreeLT.mp g.1.2.2
          rw [hb, Polynomial.degree_eq_natDegree (mul_ne_zero hRm.ne_zero hb0), Polynomial.natDegree_mul hRm.ne_zero hb0] at hlt
          have h1 : R.natDegree + b.natDegree < β := WithBot.coe_lt_coe.mp hlt
          rw [Polynomial.degree_eq_natDegree hb0]; exact WithBot.coe_lt_coe.mpr (show b.natDegree < β - R.natDegree by omega)
      have hfn : frobNormMap (gboxVal g.1) = R ^ 2 * frobNormMap (a, b) := by unfold frobNormMap gboxVal; rw [ha, hb]; ring
      have hmem : (a, b) ∈ frobNormSubspace (α - R.natDegree) (β - R.natDegree) (qfnRem Qfn R) :=
        (mem_frobNormSubspace_iff hbal' (qfnRem_monic Qfn R) hrem _).mpr
          ⟨mem_subBox_iff.mpr ⟨by simpa using ha_lt, by simpa using hb_lt⟩, (dvd_mul_sq_iff_qfnRem_dvd hQfn hRm _).mp (hfn ▸ g.2)⟩
      have hdvd : P ∣ frobNormMap (a, b) - (u * t) ^ 2 := by
        have h1 : P ∣ u ^ 2 * (R ^ 2 * frobNormMap (a, b) - t ^ 2) := dvd_mul_of_dvd_right (hfn ▸ hm.2) _
        have h2 : (u * R) ^ 2 = (1 - v * P) ^ 2 := by rw [show u * R = 1 - v * P from eq_sub_of_add_eq huv]
        have hrew : frobNormMap (a, b) - (u * t) ^ 2 = u ^ 2 * (R ^ 2 * frobNormMap (a, b) - t ^ 2) +
            P * ((2 * v - v ^ 2 * P) * frobNormMap (a, b)) := by
          have : (u * R) ^ 2 = 1 - 2 * v * P + v ^ 2 * P ^ 2 := by rw [h2]; ring
          linear_combination -frobNormMap (a, b) * this
        rw [hrew]; exact dvd_add h1 (dvd_mul_right P _)
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, hdvd⟩)
    · obtain ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1).2
      obtain ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1).2
      have h1' : a₁ = a₂ := by
        have := congrArg Prod.fst heq; dsimp only at this
        rwa [ha₁, ha₂, mul_divByMonic_cancel_left_zmod2 hRm, mul_divByMonic_cancel_left_zmod2 hRm] at this
      have h2' : b₁ = b₂ := by
        have := congrArg Prod.snd heq; dsimp only at this
        rwa [hb₁, hb₂, mul_divByMonic_cancel_left_zmod2 hRm, mul_divByMonic_cancel_left_zmod2 hRm] at this
      exact Subtype.ext (Prod.ext (Subtype.ext (by rw [ha₁, ha₂, h1'])) (Subtype.ext (by rw [hb₁, hb₂, h2'])))
  exact hinj.trans (card_frobNorm_congr_le hbal' (qfnRem_monic Qfn R) hPm hcpr_rem hrem (u * t))

/-- Every polynomial `c` is a square mod any irreducible `P` over `F_2` (Frobenius surjectivity),
giving the general congruence bound on `frobNormSubspace α β Qfn`. -/
theorem card_frobNorm_congr_le_any {α β : ℕ} (hbal : α = β ∨ α = β + 1) {Qfn P : (ZMod 2)[X]}
    (hQfn : Qfn.Monic) (hPr : Prime P) (hcpr : IsCoprime Qfn P) (hQle : Qfn.natDegree ≤ α + β)
    (c : (ZMod 2)[X]) :
    ((frobNormSubspace α β Qfn).filter (fun δ => P ∣ frobNormMap δ - c)).card ≤
      2 ^ (α + β - Qfn.natDegree) / 2 ^ P.natDegree + 1 := by
  have hPm := Char2Chowla.Part17a.monic_of_ne_zero hPr.ne_zero
  let : Fact (Irreducible P) := ⟨hPr.irreducible⟩
  let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hPr.irreducible
  let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPm
  have hsurj : Function.Surjective (frobenius (AdjoinRoot P) 2) :=
    Finite.injective_iff_surjective.mp (frobenius_inj (AdjoinRoot P) 2)
  obtain ⟨a, ha⟩ := hsurj (AdjoinRoot.mk P c)
  obtain ⟨t, rfl⟩ : ∃ t : (ZMod 2)[X], a = AdjoinRoot.mk P t := AdjoinRoot.induction_on P a (fun tp => ⟨tp, rfl⟩)
  have hct : P ∣ c - t ^ 2 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow]
    have hsq : (AdjoinRoot.mk P t) ^ 2 = AdjoinRoot.mk P c := ha
    rw [hsq, sub_self]
  have heq : (frobNormSubspace α β Qfn).filter (fun δ => P ∣ frobNormMap δ - c) =
      (frobNormSubspace α β Qfn).filter (fun δ => P ∣ frobNormMap δ - t ^ 2) := by
    ext δ; simp only [Finset.mem_filter]; refine and_congr_right (fun _ => ⟨fun h => ?_, fun h => ?_⟩)
    · rw [show frobNormMap δ - t ^ 2 = (frobNormMap δ - c) + (c - t ^ 2) by ring]; exact dvd_add h hct
    · rw [show frobNormMap δ - c = (frobNormMap δ - t ^ 2) - (c - t ^ 2) by ring]; exact dvd_sub h hct
  rw [heq]; exact card_frobNorm_congr_le hbal hQfn hPm hcpr hQle t

/-! ## §2. Prefactor-`1` AP Fourier Completion via `ap_fourier_completion_injective` -/

private theorem ap_fourier_sum_le_of_walsh {α β : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) {Qfn Qstar : (ZMod 2)[X]}
    (hQfn : Qfn.Monic) (hQfn_le : Qfn.natDegree ≤ α + β)
    (hQmon : Qstar.Monic) (hQdeg1 : 1 ≤ Qstar.natDegree)
    (hcpr : IsCoprime Qfn Qstar) (hdeg_ap : α + β - Qfn.natDegree ≤ 2 * Qstar.natDegree)
    (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hG_per : ∀ a b, G a b = G (a %ₘ Qstar) (b %ₘ Qstar))
    (Bbound : ℤ) (hwalsh_G : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 Qstar G v w| ≤ Bbound) :
    |∑ g : GAP α β Qfn, G (x₀.1 + (gboxVal g.1).1) (x₀.2 + (gboxVal g.1).2)| ≤ Bbound := by
  let Svw : Polynomial.degreeLT (ZMod 2) Qstar.natDegree → Polynomial.degreeLT (ZMod 2) Qstar.natDegree → ℤ :=
    fun v w => ∑ g : GAP α β Qfn, Char2Chowla.Part17d.resChar Qstar (v.1 * (gboxVal g.1).1 + w.1 * (gboxVal g.1).2)
  have hSvw_nn : ∀ v w, 0 ≤ Svw v w := fun v w => by
    let f : GAP α β Qfn → ℤ := fun g => Char2Chowla.Part17d.resChar Qstar (v.1 * (gboxVal g.1).1 + w.1 * (gboxVal g.1).2)
    have hf_add : ∀ g₁ g₂ : GAP α β Qfn, f (g₁ + g₂) = f g₁ * f g₂ := fun g₁ g₂ => by
      dsimp only [f]; rw [show gboxVal (g₁ + g₂).1 = gboxVal g₁.1 + gboxVal g₂.1 from gboxVal_add g₁.1 g₂.1,
        Prod.fst_add, Prod.snd_add, mul_add, mul_add,
        show v.1 * (gboxVal g₁.1).1 + v.1 * (gboxVal g₂.1).1 + (w.1 * (gboxVal g₁.1).2 + w.1 * (gboxVal g₂.1).2) =
          (v.1 * (gboxVal g₁.1).1 + w.1 * (gboxVal g₁.1).2) + (v.1 * (gboxVal g₂.1).1 + w.1 * (gboxVal g₂.1).2) by ring,
        Char2Chowla.Part17d.resChar_add]
    by_cases hall : ∀ g : GAP α β Qfn, f g = 1
    · exact Finset.sum_nonneg (fun g _ => by change 0 ≤ f g; rw [hall g]; norm_num)
    · push Not at hall; obtain ⟨g₀, hg₀⟩ := hall
      have hneg1 : f g₀ = -1 := by
        have h1 : |f g₀| = 1 := Char2Chowla.Part17g.abs_resChar_eq_one (M := Qstar) _
        rcases eq_or_eq_neg_of_abs_eq h1 with h | h
        · exact absurd h hg₀
        · exact h
      have hsh : (∑ g : GAP α β Qfn, f g) = ∑ g : GAP α β Qfn, f (g + g₀) :=
        (Fintype.sum_equiv (Equiv.addRight g₀) (fun g => f (g + g₀)) f (fun _ => rfl)).symm
      have hflip : (∑ g : GAP α β Qfn, f g) = -(∑ g : GAP α β Qfn, f g) := by
        conv_lhs => rw [hsh]
        simp_rw [hf_add, hneg1, mul_neg_one, Finset.sum_neg_distrib]
      change 0 ≤ ∑ g : GAP α β Qfn, f g; linarith
  have hSvw_sum : (∑ v : Polynomial.degreeLT (ZMod 2) Qstar.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) Qstar.natDegree, Svw v w) = (2 : ℤ) ^ (2 * Qstar.natDegree) := by
    have hswap1 : ∀ v : Polynomial.degreeLT (ZMod 2) Qstar.natDegree,
        (∑ w : Polynomial.degreeLT (ZMod 2) Qstar.natDegree, Svw v w) =
        ∑ g : GAP α β Qfn, ∑ w : Polynomial.degreeLT (ZMod 2) Qstar.natDegree,
          Char2Chowla.Part17d.resChar Qstar (v.1 * (gboxVal g.1).1 + w.1 * (gboxVal g.1).2) := fun v =>
      Finset.sum_comm
    simp_rw [hswap1]; rw [Finset.sum_comm]
    have hpt : ∀ g : GAP α β Qfn, (∑ v : Polynomial.degreeLT (ZMod 2) Qstar.natDegree,
        ∑ w : Polynomial.degreeLT (ZMod 2) Qstar.natDegree,
          Char2Chowla.Part17d.resChar Qstar (v.1 * (gboxVal g.1).1 + w.1 * (gboxVal g.1).2)) =
        if g = 0 then (2 : ℤ) ^ (2 * Qstar.natDegree) else 0 := fun g => by
      simp_rw [Char2Chowla.Part17d.resChar_add, ← Finset.mul_sum, ← Finset.sum_mul,
        Char2Chowla.Part17d.sum_resChar_mul_eq hQmon hQdeg1]
      by_cases hg0 : g = 0
      · subst hg0; simp [gboxVal_zero, two_mul, pow_add]
      · rw [ite_eq_right hg0]; by_contra hne
        have h1 : (gboxVal g.1).1 %ₘ Qstar = 0 := by by_contra hc; simp [hc] at hne
        have h2 : (gboxVal g.1).2 %ₘ Qstar = 0 := by by_contra hc; simp [hc] at hne
        have hmem : gboxVal g.1 ∈ frobNormSubspace α β Qfn :=
          (mem_frobNormSubspace_iff hbal hQfn hQfn_le _).mpr ⟨mem_subBox_iff.mpr ⟨by simp [gboxVal], by simp [gboxVal]⟩, g.2⟩
        have h0 := ap_fourier_completion_injective hbal hQfn hQmon hcpr hQfn_le hdeg_ap hmem
          ⟨(Polynomial.modByMonic_eq_zero_iff_dvd hQmon).mp h1, (Polynomial.modByMonic_eq_zero_iff_dvd hQmon).mp h2⟩
        exact hg0 (Subtype.ext (gboxVal_injective (h0.trans gboxVal_zero.symm)))
    simp [hpt]
  have h2pos : (0 : ℤ) < (2 : ℤ) ^ (2 * Qstar.natDegree) := by positivity
  have hpt_inv : ∀ g : GAP α β Qfn, (2 : ℤ) ^ (2 * Qstar.natDegree) * G (x₀.1 + (gboxVal g.1).1) (x₀.2 + (gboxVal g.1).2) =
      ∑ v : Polynomial.degreeLT (ZMod 2) Qstar.natDegree, ∑ w : Polynomial.degreeLT (ZMod 2) Qstar.natDegree,
        Char2Chowla.Part17g.walsh2 Qstar G v.1 w.1 * Char2Chowla.Part17d.resChar Qstar (v.1 * x₀.1) *
          Char2Chowla.Part17d.resChar Qstar (w.1 * x₀.2) *
          Char2Chowla.Part17d.resChar Qstar (v.1 * (gboxVal g.1).1 + w.1 * (gboxVal g.1).2) := fun g => by
    have h4 := Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hQmon hQdeg1 G hG_per
      (Nat.zero_le _) (Nat.zero_le _) (x₀.1 + (gboxVal g.1).1) (x₀.2 + (gboxVal g.1).2)
    have h0card : ∀ f : Polynomial.degreeLT (ZMod 2) 0 → ℤ, (∑ a : Polynomial.degreeLT (ZMod 2) 0, f a) = f 0 := fun f => by
      have huniq : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) 0)) = {0} := by
        ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Polynomial.mem_degreeLT.mp a.2 |> fun h => by
          by_contra hne; rw [Polynomial.degree_eq_natDegree hne] at h; exact absurd (WithBot.coe_lt_coe.mp h) (Nat.not_lt_zero _))
      rw [huniq, Finset.sum_singleton]
    rw [h0card] at h4; simp only [h0card, ZeroMemClass.coe_zero, zero_add, Nat.sub_zero, add_zero, pow_zero, one_mul] at h4
    rw [h4]; refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    rw [mul_add, mul_add, Char2Chowla.Part17d.resChar_add, Char2Chowla.Part17d.resChar_add, Char2Chowla.Part17d.resChar_add]; ring
  have hmul : (2 : ℤ) ^ (2 * Qstar.natDegree) *
      |∑ g : GAP α β Qfn, G (x₀.1 + (gboxVal g.1).1) (x₀.2 + (gboxVal g.1).2)| ≤
      (2 : ℤ) ^ (2 * Qstar.natDegree) * Bbound := by
    conv_lhs => rw [← abs_of_pos h2pos, ← abs_mul, Finset.mul_sum]
    have hrew : (∑ g : GAP α β Qfn, (2 : ℤ) ^ (2 * Qstar.natDegree) * G (x₀.1 + (gboxVal g.1).1) (x₀.2 + (gboxVal g.1).2)) =
        ∑ v : Polynomial.degreeLT (ZMod 2) Qstar.natDegree, ∑ w : Polynomial.degreeLT (ZMod 2) Qstar.natDegree,
          Char2Chowla.Part17g.walsh2 Qstar G v.1 w.1 * Char2Chowla.Part17d.resChar Qstar (v.1 * x₀.1) *
            Char2Chowla.Part17d.resChar Qstar (w.1 * x₀.2) * Svw v w := by
      simp_rw [hpt_inv]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun w _ => (Finset.mul_sum _ _ _).symm)
    rw [hrew]
    calc _ ≤ ∑ v : Polynomial.degreeLT (ZMod 2) Qstar.natDegree, ∑ w : Polynomial.degreeLT (ZMod 2) Qstar.natDegree, Bbound * Svw v w :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun w _ => by
              rw [abs_mul, abs_mul, abs_mul, Char2Chowla.Part17g.abs_resChar_eq_one,
                Char2Chowla.Part17g.abs_resChar_eq_one, mul_one, mul_one, abs_of_nonneg (hSvw_nn v w)]
              exact mul_le_mul_of_nonneg_right (hwalsh_G v.1 w.1) (hSvw_nn v w)))))
      _ = Bbound * ∑ v : Polynomial.degreeLT (ZMod 2) Qstar.natDegree, ∑ w : Polynomial.degreeLT (ZMod 2) Qstar.natDegree, Svw v w := by
          simp_rw [← Finset.mul_sum]
      _ = (2 : ℤ) ^ (2 * Qstar.natDegree) * Bbound := by rw [hSvw_sum, mul_comm]
  exact le_of_mul_le_mul_left hmul h2pos

/-- Exact prefactor-`1` Walsh bound over `Y_FN(Q_fn)` using `Part25c1.ap_fourier_completion_injective`. -/
theorem abs_apSubBox_delta_chiProd_le {α β L : ℕ} (hbal : α = β ∨ α = β + 1)
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) (compM : (ZMod 2)[X] → (ZMod 2)[X])
    (compU : (ZMod 2)[X] → Finset (ZMod 2)[X]) {Qfn Qstar : (ZMod 2)[X]}
    (hQfn : Qfn.Monic) (hQfn_le : Qfn.natDegree ≤ α + β)
    (hQmon : Qstar.Monic) (hQsqf : Squarefree Qstar) (hQdeg1 : 1 ≤ Qstar.natDegree)
    (hcpr : IsCoprime Qfn Qstar) (hdeg_ap : α + β - Qfn.natDegree ≤ 2 * Qstar.natDegree)
    (ds : List ((ZMod 2)[X] × (ZMod 2)[X])) (δk : (ZMod 2)[X] × (ZMod 2)[X])
    (hku : Qstar ∣ frobNormMap δk)
    (hgood : ∀ P ∈ Char2Chowla.Part17a.irredSupp Qstar,
      P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).card ≤ L ∧
      (∀ u₁ ∈ compU P, ∀ u₂ ∈ compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧ ¬ (P ∣ δk.2) ∧
      ∀ (hIrr : Irreducible P),
        let _ : Fact (Irreducible P) := ⟨hIrr⟩
        let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        let _ : Fintype (AdjoinRoot P) :=
          Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
        (iterSymmDiff (ds.map (poleCoord P)) (poleSet P (compU P))).Nonempty) :
    |∑ g : GAP α β Qfn, deltaList (ds ++ [δk]) (chiProd compM compU Qstar) (x₀ + gboxVal g.1)| ≤
      ((2 : ℤ) ^ (ds.length + 1) * (L : ℤ)) ^ (Char2Chowla.Part17a.irredSupp Qstar).card *
        (2 : ℤ) ^ Qstar.natDegree := by
  set S := Char2Chowla.Part17a.irredSupp Qstar
  have hS_prime : ∀ P ∈ S, Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS_mon : ∀ P ∈ S, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hS_prime P hP).ne_zero
  have hS_deg : ∀ P ∈ S, 1 ≤ P.natDegree := fun P hP => Irreducible.natDegree_pos (hS_prime P hP).irreducible
  have hS_cop : ∀ P ∈ S, ∀ Q ∈ S, P ≠ Q → IsCoprime P Q := fun P hP Q hQ hne =>
    ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (hS_prime P hP).ne_zero).mpr
      (fun D hD1 hD2 hDp => hne ((Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hS_prime P hP) hD1).symm.trans
        (Char2Chowla.Part17a.prime_dvd_prime_eq hDp (hS_prime Q hQ) hD2)))).isCoprime
  have hQeq : Qstar = ∏ P ∈ S, P := by
    conv_lhs => rw [Char2Chowla.Part17a.eq_prod_irredSupp hQmon.ne_zero]
    have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hQmon.ne_zero).mp hQsqf
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have h1 := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP
    have hle : Char2Chowla.Part17a.mult Qstar P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnd P
    rw [show Char2Chowla.Part17a.mult Qstar P = 1 by omega, pow_one]
  have hQdeg_sum : Qstar.natDegree = ∑ P ∈ S, P.natDegree := by conv_lhs => rw [hQeq]; exact Polynomial.natDegree_prod_of_monic S _ hS_mon
  let χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P a b => deltaList (ds ++ [δk]) (chiMultiP (compM P) (compU P) P) (a, b)
  have hχ_per : ∀ P ∈ S, ∀ a b : (ZMod 2)[X], χ P a b = χ P (a %ₘ P) (b %ₘ P) := fun P hP a b => by
    dsimp only [χ]; rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits]; refine Finset.prod_congr rfl (fun ε _ => ?_)
    rw [chiMultiP_modByMonic, chiMultiP_modByMonic (compM P) (compU P) P (((a %ₘ P, b %ₘ P) + _))]
    congr 1; exact Prod.ext
      (Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub (hS_mon P hP) (by
        have hd := Char2Chowla.Part17e.dvd_modByMonic_sub P a
        simpa [show a + (bitShiftSum (ds ++ [δk]) ε).1 - (a %ₘ P + (bitShiftSum (ds ++ [δk]) ε).1) = -(a %ₘ P - a) by ring] using dvd_neg.mpr hd))
      (Char2Chowla.Part17e.modByMonic_eq_of_dvd_sub (hS_mon P hP) (by
        have hd := Char2Chowla.Part17e.dvd_modByMonic_sub P b
        simpa [show b + (bitShiftSum (ds ++ [δk]) ε).2 - (b %ₘ P + (bitShiftSum (ds ++ [δk]) ε).2) = -(b %ₘ P - b) by ring] using dvd_neg.mpr hd))
  let G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun a b => ∏ P ∈ S, χ P a b
  have hG_eq : ∀ x, deltaList (ds ++ [δk]) (chiProd compM compU Qstar) x = G x.1 x.2 := fun x => by
    unfold chiProd G χ; exact deltaList_finset_prod (ds ++ [δk]) S _ x
  have hG_per : ∀ a b, G a b = G (a %ₘ Qstar) (b %ₘ Qstar) := fun a b => Finset.prod_congr rfl (fun P hP => by
    have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem (fun Q => Q) hP
    rw [hχ_per P hP a b, hχ_per P hP (a %ₘ Qstar) (b %ₘ Qstar),
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS_mon P hP) hPQ,
      Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS_mon P hP) hPQ])
  obtain ⟨e, _, hfac⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S χ hS_mon hS_deg hS_cop hχ_per
  set Bbound : ℤ := ((2 : ℤ) ^ (ds.length + 1) * (L : ℤ)) ^ S.card * (2 : ℤ) ^ Qstar.natDegree
  have hwalsh_G : ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 Qstar G v w| ≤ Bbound := fun v w => by
    have hcw : Char2Chowla.Part17g.walsh2 Qstar G v w = Char2Chowla.Part17e.crtWalsh S χ v w := by
      have hgen : ∀ M : (ZMod 2)[X], M = Qstar → Char2Chowla.Part17g.walsh2 Qstar G v w =
          ∑ x : Polynomial.degreeLT (ZMod 2) M.natDegree, ∑ y : Polynomial.degreeLT (ZMod 2) M.natDegree,
            (∏ P ∈ S, χ P x.1 y.1) * Char2Chowla.Part17d.resChar M (v * x.1) * Char2Chowla.Part17d.resChar M (w * y.1) := by
        rintro _ rfl; unfold Char2Chowla.Part17g.walsh2; rw [Finset.sum_comm]
      exact hgen (∏ P ∈ S, P) hQeq.symm
    rw [hcw, hfac v w, Finset.abs_prod]
    calc ∏ P ∈ S, |Char2Chowla.Part17e.localWalsh P χ ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
        ≤ ∏ P ∈ S, ((2 : ℤ) ^ (ds.length + 1) * (L : ℤ) * (2 : ℤ) ^ P.natDegree) :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P hP => by
            obtain ⟨hP1, hP2, hUL, hUinj, hnd2, hne⟩ := hgood P hP
            have hIrr := (hS_prime P hP).irreducible
            have hPQ : P ∣ Qstar := by rw [hQeq]; exact Finset.dvd_prod_of_mem (fun Q => Q) hP
            let : Fact (Irreducible P) := ⟨hIrr⟩
            let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
            let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)
            exact (abs_localWalsh_deltaList_chiMultiP_le (hS_mon P hP) hIrr hP1 hP2 hUinj ds δk
              (dvd_trans hPQ hku) hnd2 (hne hIrr) ((v * e P) %ₘ P) ((w * e P) %ₘ P)).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hUL) (by positivity)) (by positivity)))
      _ = Bbound := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hQdeg_sum]
  have hsum_eq : (∑ g : GAP α β Qfn, deltaList (ds ++ [δk]) (chiProd compM compU Qstar) (x₀ + gboxVal g.1)) =
      ∑ g : GAP α β Qfn, G (x₀.1 + (gboxVal g.1).1) (x₀.2 + (gboxVal g.1).2) :=
    Finset.sum_congr rfl (fun g _ => by rw [hG_eq]; rfl)
  rw [hsum_eq]
  exact ap_fourier_sum_le_of_walsh hbal x₀ hQfn hQfn_le hQmon hQdeg1 hcpr hdeg_ap G hG_per Bbound hwalsh_G

end Char2Chowla.Part25c2ASub
