import Char2Chowla.Part3EvenOrders2s
import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part23b1GoodFibreAndMasterTwoTerm
import Char2Chowla.Part23b2Theorem13EvenBranch
import Char2Chowla.Part23c1AdmissibleEulerDensity
import Mathlib.Analysis.SpecificLimits.Normed

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset BigOperators

namespace Char2Chowla.Part23c2

/-!
# Part 23c2: Unconditional Corollary 1.4(ii)–(v) — Rademacher Moments, Antipodal Equidistribution & Sign Changes

Using unconditional Theorem 1.3(i) (`Part23b2`), Corollary 1.4(i) (`Part23c1`), and the
exact algebraic identities of `Part3`, this module unconditionally proves:

* **Corollary 1.4(ii)**: `corollary_1_4_ii_even_rademacher_moments`, `rademacherEvenMoment_one`,
  `rademacherEvenMoment_two`, `rademacherEvenMoment_one_two`, `corollary_1_4_ii_kurtosis_limit`.
* **Corollary 1.4(iii)**: `corollary_1_4_iii_antipodal_equidistribution`,
  `corollary_1_4_iii_antipodal_realization_and_extremal`.
* **Corollary 1.4(iv)**: `corollary_1_4_iv_sign_change_half`, `corollary_1_4_iv_mixed_sign_density`.
* **Corollary 1.4(v)**: `corollary_1_4_v_singleton_exact`.
-/

/-- Sum of shifted Möbius values `S_L(F) = ∑_{j=1}^L μ(F + h_j²)`. -/
noncomputable def SL {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F : (ZMod 2)[X]) : ℝ :=
  ∑ j : Fin L, (Part7.muZMod2 (F + (h j) ^ 2) : ℝ)

/-- Exact `2r`-th moment of i.i.d. fair Rademacher sum `E[(∑_{j=1}^L ε_j)^{2r}]`. -/
noncomputable def rademacherEvenMoment (L r : ℕ) : ℝ :=
  ((∑ ε : Fin L → Bool, (∑ i : Fin L, Part3.radSign (ε i)) ^ (2 * r) : ℤ) : ℝ) / (2 : ℝ) ^ L

open Classical in
/-- Count of `F ∈ F_{m, d}^{adm}(h)` realizing the antipodal sign-pattern pair `{ε, -ε}`. -/
noncomputable def antipodalCount {L : ℕ} (m d : ℕ) (h : Fin L → (ZMod 2)[X])
    (ε : Fin L → Bool) : ℕ :=
  ((Part23c1.FamilyFmdAdm m d h).filter (fun F =>
    (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign (ε i)) ∨
    (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign (ε i)))).card

/-! ## 1. Corollary 1.4(ii): All even Rademacher moments, `r = 1, 2`, and kurtosis -/

/-- Whenever `2 * r < S.card`, `evenMomentCoeff L r S = 0`. -/
theorem evenMomentCoeff_eq_zero_of_two_mul_lt {L r : ℕ} {S : Finset (Fin L)}
    (hgt : 2 * r < S.card) : Part3.evenMomentCoeff L r S = 0 := by
  unfold Part3.evenMomentCoeff
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ hEq
  have hsub : Part3.oddSupport f ⊆ Finset.univ.image f := by
    intro i hi
    have hodd := (Finset.mem_filter.mp hi).2
    have hpos : 0 < (Finset.univ.filter (fun t : Fin (2 * r) => f t = i)).card :=
      Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; exact Nat.not_odd_zero hodd
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
  have hle : S.card ≤ 2 * r := by
    rw [← hEq]
    calc (Part3.oddSupport f).card ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin (2 * r))).card := Finset.card_image_le
      _ = 2 * r := by simp
  omega

/-- Bound a single even-subset correlation on `FamilyFmdAdm` via unconditional Theorem 1.3(i). -/
private lemma even_subset_adm_corr_bound {L : ℕ} (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    {θ : ℝ} (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1)
    (S : Finset (Fin L)) (hSev : Even S.card) (hS2 : 2 ≤ S.card) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (Fintype.card (Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊) : ℝ)) *
        |∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h,
          ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)| ≤
        C_S * (m : ℝ) ^ Part23b1.Cexp (S.card / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
  classical
  set s := S.card / 2
  have hs1 : 1 ≤ s := by omega
  have h2s : 2 * s = S.card := by obtain ⟨k, hk⟩ := hSev; omega
  let eS : Fin (2 * s) ≃ S := (Fintype.equivFinOfCardEq (by simp [h2s])).symm
  let hS : Fin (2 * s) → (ZMod 2)[X] := fun j => h (eS j).1
  have hinjS : Function.Injective hS := fun _ _ hab => eS.injective (Subtype.ext (hinj hab))
  obtain ⟨C, hC, hthm⟩ := Part23b2.theorem_1_3_i_exponential_saving s hs1 hS hinjS θ hθ1 hθ2
  refine ⟨C, hC, fun m hm => ?_⟩
  have h1 := hthm m hm (Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h)
    (Part23b1.isEvenCosetInvariant_admissible m ⌊θ * (m : ℝ)⌋₊ L h)
  have hprod_eq : ∀ F : Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊,
      (∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (hS j) ^ 2)) =
        ∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) := fun F => by
    rw [← Finset.prod_coe_sort S]; exact Fintype.prod_equiv eS _ _ (fun _ => rfl)
  simp_rw [hprod_eq] at h1; exact h1

/-- **Unconditional Corollary 1.4(ii): All even Rademacher moments** for `L ≥ 2, r ≥ 1`. -/
theorem corollary_1_4_ii_even_rademacher_moments
    {L r : ℕ} (hL : 2 ≤ L) (_hr : 1 ≤ r)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    {θ : ℝ} (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀,
      0 < (Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card ∧
      |(1 / ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ)) *
          (∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h, (SL h F.1) ^ (2 * r)) -
        rademacherEvenMoment L r| ≤
        C * (m : ℝ) ^ Part23b1.Cexp (min r (L / 2)) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
  classical
  set Ev := (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card ∧ 2 ≤ S.card ∧ S.card ≤ 2 * r)
  have hC_each : ∀ S ∈ Ev, ∃ C_S : ℝ, 0 < C_S ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (Fintype.card (Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊) : ℝ)) *
        |∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h,
          ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)| ≤
        C_S * (m : ℝ) ^ Part23b1.Cexp (S.card / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) :=
    fun S hS => even_subset_adm_corr_bound h hinj hθ1 hθ2 S
      (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2.1
  let CS : Finset (Fin L) → ℝ := fun S => if hS : S ∈ Ev then Classical.choose (hC_each S hS) else 0
  have hCS_pos : ∀ S ∈ Ev, 0 < CS S := fun S hS => by
    dsimp only [CS]; rw [dite_eq_left hS]; exact (Classical.choose_spec (hC_each S hS)).1
  have hCS_bd : ∀ S ∈ Ev, ∀ m : ℕ, 1 ≤ m →
      (1 / (Fintype.card (Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊) : ℝ)) *
        |∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h,
          ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)| ≤
        CS S * (m : ℝ) ^ Part23b1.Cexp (S.card / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) :=
    fun S hS => by dsimp only [CS]; rw [dite_eq_left hS]; exact (Classical.choose_spec (hC_each S hS)).2
  obtain ⟨M₀, hM₀1, hAdm_ge⟩ := Part23c1.eventually_admissible_density_ge_half (by omega : 1 ≤ L) h hθ1 hθ2
  have hc2 : 0 < Part23c1.c2SingularSeries h := Part23c1.c2SingularSeries_pos (by omega : 1 ≤ L) h
  set C_tot : ℝ := (2 / Part23c1.c2SingularSeries h) *
    (1 + ∑ S ∈ Ev, (Part3.evenMomentCoeff L r S : ℝ) * CS S)
  refine ⟨C_tot, mul_pos (by positivity)
    (by linarith [Finset.sum_nonneg fun S hS => mul_nonneg (Nat.cast_nonneg (Part3.evenMomentCoeff L r S)) (hCS_pos S hS).le]),
    M₀, hM₀1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans hM₀1 hm
  obtain ⟨hAdm_lo, hAdm_pos⟩ := hAdm_ge m hm
  refine ⟨hAdm_pos, ?_⟩
  set d := ⌊θ * (m : ℝ)⌋₊
  set Adm := Part23c1.FamilyFmdAdm m d h
  have hAdm_posR : (0 : ℝ) < (Adm.card : ℝ) := by exact_mod_cast hAdm_pos
  have hpt : ∀ F ∈ Adm,
      (SL h F.1) ^ (2 * r) - rademacherEvenMoment L r =
        ∑ S ∈ Ev, (Part3.evenMomentCoeff L r S : ℝ) *
          ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ) := by
    intro F hF
    have hxsq : ∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) ^ 2 = 1 := fun i => by
      rw [Part7.mu_eq_pow_factors _ ((Finset.mem_filter.mp hF).2 i), ← pow_mul, mul_comm, pow_mul]; norm_num
    have hR := congrArg (fun q : ℚ => (q : ℝ))
      (Part3.even_moment_minus_rademacher_eq_even_correlations L r (fun i => Part7.muZMod2 (F.1 + (h i) ^ 2)) hxsq)
    simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod, Int.cast_pow, Int.cast_sum] at hR
    have hfilter_eq :
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card ∧ 2 ≤ S.card),
          (Part3.evenMomentCoeff L r S : ℝ) * ∏ i ∈ S, (Part7.muZMod2 (F.1 + (h i) ^ 2) : ℝ)) =
        ∑ S ∈ Ev, (Part3.evenMomentCoeff L r S : ℝ) * ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ) := by
      have hsub : Ev ⊆ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card ∧ 2 ≤ S.card) :=
        fun S hS => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.1, (Finset.mem_filter.mp hS).2.2.1⟩
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun S _ => by simp [Int.cast_prod]
      · intro S hS hnot
        have hgt : 2 * r < S.card := by
          by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hS).2.1, (Finset.mem_filter.mp hS).2.2, by omega⟩)
        rw [evenMomentCoeff_eq_zero_of_two_mul_lt hgt]; simp
    rw [← hfilter_eq]; unfold SL rademacherEvenMoment
    simpa [Int.cast_sum, Int.cast_pow] using hR
  have havg : (1 / (Adm.card : ℝ)) * (∑ F ∈ Adm, (SL h F.1) ^ (2 * r)) - rademacherEvenMoment L r =
      (1 / (Adm.card : ℝ)) * ∑ S ∈ Ev, (Part3.evenMomentCoeff L r S : ℝ) *
        ∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ) := by
    have h1 : (∑ F ∈ Adm, ((SL h F.1) ^ (2 * r) - rademacherEvenMoment L r)) =
        (∑ F ∈ Adm, (SL h F.1) ^ (2 * r)) - (Adm.card : ℝ) * rademacherEvenMoment L r := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ F ∈ Adm, ((SL h F.1) ^ (2 * r) - rademacherEvenMoment L r)) =
        ∑ S ∈ Ev, (Part3.evenMomentCoeff L r S : ℝ) *
          ∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ) := by
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    rw [← h2, h1, mul_sub]; field_simp [hAdm_posR.ne']
  rw [havg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (Adm.card : ℝ))]
  have hinv_le : 1 / (Adm.card : ℝ) ≤
      (2 / Part23c1.c2SingularSeries h) * (1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) := by
    have hFpos : (0 : ℝ) < (Fintype.card (Part7.FamilyFmd m d) : ℝ) := by
      have hd_lt : d < m := by
        have h1 : (d : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
        have h2 : θ * (m : ℝ) < (m : ℝ) := by
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
          nlinarith
        exact_mod_cast (lt_of_le_of_lt h1 h2)
      rw [Part7.family_Fmd_card_exact m d hd_lt]; positivity
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ hAdm_posR (mul_pos hc2 hFpos)]; linarith
  calc _ ≤ (2 / Part23c1.c2SingularSeries h) * ((1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) *
          ∑ S ∈ Ev, (Part3.evenMomentCoeff L r S : ℝ) *
            |∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)|) := by
        calc _ ≤ (2 / Part23c1.c2SingularSeries h) * (1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) *
              |∑ S ∈ Ev, (Part3.evenMomentCoeff L r S : ℝ) *
                ∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
          _ ≤ _ := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => by
              rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)])
    _ ≤ (2 / Part23c1.c2SingularSeries h) *
          ((∑ S ∈ Ev, (Part3.evenMomentCoeff L r S : ℝ) * CS S) *
            ((m : ℝ) ^ Part23b1.Cexp (min r (L / 2)) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun S hS => ?_
        have hScard_le : S.card / 2 ≤ min r (L / 2) := by
          have h1 := (Finset.mem_filter.mp hS).2.2.2
          have h2 : S.card ≤ L := by have := Finset.card_le_univ S; simpa using this
          omega
        have hCmono : (m : ℝ) ^ Part23b1.Cexp (S.card / 2) ≤ (m : ℝ) ^ Part23b1.Cexp (min r (L / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (Part23b1.Cexp_mono hScard_le)
        have hCS_nn : 0 ≤ CS S := (hCS_pos S hS).le
        calc _ = (Part3.evenMomentCoeff L r S : ℝ) * ((1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) *
              |∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)|) := by ring
          _ ≤ (Part3.evenMomentCoeff L r S : ℝ) *
              (CS S * (m : ℝ) ^ Part23b1.Cexp (S.card / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ))) :=
              mul_le_mul_of_nonneg_left (hCS_bd S hS m hm1) (Nat.cast_nonneg _)
          _ ≤ (Part3.evenMomentCoeff L r S : ℝ) *
              (CS S * (m : ℝ) ^ Part23b1.Cexp (min r (L / 2)) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ))) := by gcongr
          _ = _ := by ring
    _ ≤ C_tot * (m : ℝ) ^ Part23b1.Cexp (min r (L / 2)) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
        dsimp only [C_tot]
        have hnn : 0 ≤ (m : ℝ) ^ Part23b1.Cexp (min r (L / 2)) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by positivity
        have h2c : 0 ≤ 2 / Part23c1.c2SingularSeries h := by positivity
        nlinarith

private lemma rademacherEvenMoment_eq_coeff (L r : ℕ) :
    rademacherEvenMoment L r = (Part3.evenMomentCoeff L r ∅ : ℝ) := by
  unfold rademacherEvenMoment
  rw [Part3.rademacher_even_moment_sum]; push_cast
  have hne : (2 : ℝ) ^ L ≠ 0 := by positivity
  field_simp

/-- Explicit second Rademacher moment: `E[(∑ ε_j)²] = L`. -/
theorem rademacherEvenMoment_one (L : ℕ) : rademacherEvenMoment L 1 = (L : ℝ) := by
  rw [rademacherEvenMoment_eq_coeff]
  have hcard : Part3.evenMomentCoeff L 1 ∅ = L := by
    unfold Part3.evenMomentCoeff
    have hbij : (Finset.univ.filter (fun f : Fin (2 * 1) → Fin L => Part3.oddSupport f = ∅)) =
        Finset.univ.image (fun i : Fin L => (fun _ : Fin (2 * 1) => i)) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hf; refine ⟨f 0, ?_⟩
        funext t; fin_cases t
        · rfl
        · by_contra hne
          have hne' : f 1 ≠ f 0 := Ne.symm hne
          have hmem : f 0 ∈ Part3.oddSupport f := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hfilt : Finset.univ.filter (fun s : Fin (2 * 1) => f s = f 0) = {0} := by
              ext s; fin_cases s <;> simp [hne']
            rw [hfilt, Finset.card_singleton]; exact odd_one
          rw [hf] at hmem; exact Finset.notMem_empty _ hmem
      · rintro ⟨i, rfl⟩
        ext j; simp only [Part3.oddSupport, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        by_cases hj : i = j
        · subst hj; have : (Finset.univ.filter (fun _ : Fin (2 * 1) => i = i)).card = 2 := by simp
          rw [this]; decide
        · have : (Finset.univ.filter (fun _ : Fin (2 * 1) => i = j)).card = 0 := by simp [hj]
          rw [this]; exact Nat.not_odd_zero
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => congrFun h ⟨0, by decide⟩),
      Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard

private lemma rademacher_fourth_pair_count (L : ℕ) :
    (∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L, ∑ d : Fin L,
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℤ) else 0) =
      3 * (L : ℤ) ^ 2 - 2 * (L : ℤ) := by
  have hstep : ∀ a : Fin L, (∑ b : Fin L, ∑ c : Fin L, ∑ d : Fin L,
      if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℤ) else 0) =
      3 * (L : ℤ) - 2 := by
    intro a
    have hb_split : ∀ b : Fin L,
        (∑ c : Fin L, ∑ d : Fin L,
          if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℤ) else 0) =
        if b = a then (L : ℤ) else 2 := by
      intro b
      by_cases hba : b = a
      · subst hba
        rw [ite_eq_left rfl]
        have hsimp : ∀ c d : Fin L, ((b = b ∧ c = d) ∨ (b = c ∧ b = d) ∨ (b = d ∧ b = c)) ↔ c = d :=
          fun c d => ⟨fun h => by rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl, fun h => Or.inl ⟨rfl, h⟩⟩
        have hinner : ∀ c : Fin L, (∑ d : Fin L, if (b = b ∧ c = d) ∨ (b = c ∧ b = d) ∨ (b = d ∧ b = c) then (1 : ℤ) else 0) = 1 := by
          intro c
          have hcongr : (∑ d : Fin L, if (b = b ∧ c = d) ∨ (b = c ∧ b = d) ∨ (b = d ∧ b = c) then (1 : ℤ) else 0) =
              ∑ d : Fin L, if c = d then (1 : ℤ) else 0 :=
            Finset.sum_congr rfl fun d _ => if_congr (hsimp c d) rfl rfl
          rw [hcongr, Finset.sum_ite_eq]; simp
        rw [Finset.sum_congr rfl fun c _ => hinner c,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      · rw [ite_eq_right hba]
        have hsimp : ∀ c d : Fin L, ((a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ↔
            (c = a ∧ d = b) ∨ (c = b ∧ d = a) := fun c d =>
          ⟨fun h => by rcases h with ⟨h, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                       · exact absurd h.symm hba
                       · exact Or.inl ⟨rfl, rfl⟩
                       · exact Or.inr ⟨rfl, rfl⟩,
           fun h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                       · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
                       · exact Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
        simp_rw [hsimp]
        have hcd : ∀ c : Fin L, (∑ d : Fin L, if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then (1 : ℤ) else 0) =
            if c = a then 1 else if c = b then 1 else 0 := fun c => by
          by_cases hca : c = a
          · subst hca; simp [Ne.symm hba]
          · by_cases hcb : c = b
            · subst hcb; simp [hba]
            · simp [hca, hcb]
        simp_rw [hcd]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ite_eq_left rfl]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
        rw [← Finset.add_sum_erase _ _ hb_mem, ite_eq_right hba, ite_eq_left rfl]
        have hrest : (∑ x ∈ (Finset.univ.erase a).erase b, if x = a then (1 : ℤ) else if x = b then 1 else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => by
            simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
        rw [hrest, add_zero]; ring
    simp_rw [hb_split]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), ite_eq_left rfl]
    have hrest : (∑ x ∈ Finset.univ.erase a, if x = a then (L : ℤ) else 2) = 2 * ((L : ℤ) - 1) := by
      rw [Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Fin.pos a)]; push_cast; ring
    rw [hrest]; ring
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Explicit fourth Rademacher moment: `E[(∑ ε_j)⁴] = 3 L² - 2 L`. -/
theorem rademacherEvenMoment_two (L : ℕ) :
    rademacherEvenMoment L 2 = 3 * (L : ℝ) ^ 2 - 2 * (L : ℝ) := by
  rw [rademacherEvenMoment_eq_coeff]
  have hsum : (∑ ε : Fin L → Bool, (∑ i : Fin L, Part3.radSign (ε i)) ^ 4) =
      (2 ^ L : ℤ) * (3 * (L : ℤ) ^ 2 - 2 * (L : ℤ)) := by
    have hexp : ∀ ε : Fin L → Bool, (∑ i : Fin L, Part3.radSign (ε i)) ^ 4 =
        ∑ a : Fin L, ∑ b : Fin L, ∑ c : Fin L, ∑ d : Fin L,
          Part3.radSign (ε a) * Part3.radSign (ε b) * Part3.radSign (ε c) * Part3.radSign (ε d) := fun ε => by
      have hpow : (∑ i : Fin L, Part3.radSign (ε i)) ^ 4 =
          (∑ a : Fin L, Part3.radSign (ε a)) *
            ((∑ b : Fin L, Part3.radSign (ε b)) *
              ((∑ c : Fin L, Part3.radSign (ε c)) * (∑ d : Fin L, Part3.radSign (ε d)))) := by ring
      rw [hpow]
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    simp_rw [hexp]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin L → Bool)))]
    have h4 : ∀ a b c d : Fin L,
        (∑ ε : Fin L → Bool, Part3.radSign (ε a) * Part3.radSign (ε b) *
          Part3.radSign (ε c) * Part3.radSign (ε d)) =
        if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (2 ^ L : ℤ) else 0 := by
      intro a b c d
      have hsq : ∀ (ε : Fin L → Bool) (i : Fin L), Part3.radSign (ε i) * Part3.radSign (ε i) = 1 :=
        fun ε i => by cases ε i <;> decide
      by_cases h1 : (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c)
      · rw [ite_eq_left h1]
        have hterm1 : ∀ ε : Fin L → Bool,
            Part3.radSign (ε a) * Part3.radSign (ε b) * Part3.radSign (ε c) * Part3.radSign (ε d) = 1 := fun ε => by
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hsq ε a, one_mul, hsq ε c]
          · calc _ = (Part3.radSign (ε a) * Part3.radSign (ε a)) * (Part3.radSign (ε b) * Part3.radSign (ε b)) := by ring
              _ = 1 := by rw [hsq ε a, hsq ε b, one_mul]
          · calc _ = (Part3.radSign (ε a) * Part3.radSign (ε a)) * (Part3.radSign (ε b) * Part3.radSign (ε b)) := by ring
              _ = 1 := by rw [hsq ε a, hsq ε b, one_mul]
        simp [hterm1]
      · rw [ite_eq_right h1]
        let f : Fin 4 → Fin L := ![a, b, c, d]
        have hred : ∀ ε : Fin L → Bool,
            Part3.radSign (ε a) * Part3.radSign (ε b) * Part3.radSign (ε c) * Part3.radSign (ε d) =
            ∏ i ∈ Part3.oddSupport f, Part3.radSign (ε i) := fun ε => by
          rw [← Part3.prod_eq_prod_oddSupport (fun i => Part3.radSign (ε i)) (fun i => Part3.radSign_sq (ε i)) f]
          simp [Fin.prod_univ_four, f, mul_assoc]
        simp_rw [hred]; refine Part3.rademacher_prod_sum_eq_zero _ ?_
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have ha_ev : ¬ Odd (Finset.univ.filter (fun t : Fin 4 => f t = a)).card := fun hodd => by
          have hmem : a ∈ Part3.oddSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        have hb_ev : ¬ Odd (Finset.univ.filter (fun t : Fin 4 => f t = b)).card := fun hodd => by
          have hmem : b ∈ Part3.oddSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        have hc_ev : ¬ Odd (Finset.univ.filter (fun t : Fin 4 => f t = c)).card := fun hodd => by
          have hmem : c ∈ Part3.oddSupport f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hodd⟩
          rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
        have ha_cnt : (Finset.univ.filter (fun t : Fin 4 => f t = a)).card =
            1 + (if b = a then 1 else 0) + (if c = a then 1 else 0) + (if d = a then 1 else 0) := by
          rw [Finset.card_filter, Fin.sum_univ_four]
          simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true]
          by_cases hba : b = a <;> by_cases hca : c = a <;> by_cases hda : d = a <;> simp [hba, hca, hda]
        have hb_cnt : (Finset.univ.filter (fun t : Fin 4 => f t = b)).card =
            (if a = b then 1 else 0) + 1 + (if c = b then 1 else 0) + (if d = b then 1 else 0) := by
          rw [Finset.card_filter, Fin.sum_univ_four]
          simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true]
          by_cases hab : a = b <;> by_cases hcb : c = b <;> by_cases hdb : d = b <;> simp [hab, hcb, hdb]
        have hc_cnt : (Finset.univ.filter (fun t : Fin 4 => f t = c)).card =
            (if a = c then 1 else 0) + (if b = c then 1 else 0) + 1 + (if d = c then 1 else 0) := by
          rw [Finset.card_filter, Fin.sum_univ_four]
          simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ite_true]
          by_cases hac : a = c <;> by_cases hbc : b = c <;> by_cases hdc : d = c <;> simp [hac, hbc, hdc]
        apply h1
        by_cases hab : a = b
        · subst hab
          by_cases hcd : c = d
          · exact Or.inl ⟨rfl, hcd⟩
          · by_cases hac : a = c
            · subst hac
              rw [hc_cnt, ite_eq_left rfl, ite_eq_right (Ne.symm hcd)] at hc_ev
              exact absurd (by decide : Odd (1 + 1 + 1 + 0)) hc_ev
            · rw [hc_cnt, ite_eq_right hac, ite_eq_right (Ne.symm hcd)] at hc_ev
              exact absurd (by decide : Odd (0 + 0 + 1 + 0)) hc_ev
        · by_cases hac : a = c
          · subst hac
            by_cases hbd : b = d
            · exact Or.inr (Or.inl ⟨rfl, hbd⟩)
            · rw [hb_cnt, ite_eq_right hab, ite_eq_right (Ne.symm hbd)] at hb_ev
              exact absurd (by decide : Odd (0 + 1 + 0 + 0)) hb_ev
          · by_cases had : a = d
            · subst had
              by_cases hbc : b = c
              · exact Or.inr (Or.inr ⟨rfl, hbc⟩)
              · rw [hb_cnt, ite_eq_right hab, ite_eq_right (Ne.symm hbc)] at hb_ev
                exact absurd (by decide : Odd (0 + 1 + 0 + 0)) hb_ev
            · rw [ha_cnt, ite_eq_right (Ne.symm hab), ite_eq_right (Ne.symm hac),
                ite_eq_right (Ne.symm had)] at ha_ev
              exact absurd (by decide : Odd (1 + 0 + 0 + 0)) ha_ev
    simp_rw [h4]
    have hfactor : ∀ a b c d : Fin L,
        (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (2 ^ L : ℤ) else 0) =
        (2 ^ L : ℤ) * (if (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) then (1 : ℤ) else 0) :=
      fun _ _ _ _ => by split_ifs <;> ring
    simp_rw [hfactor, ← Finset.mul_sum]; rw [rademacher_fourth_pair_count]
  have h3 : (Part3.evenMomentCoeff L 2 ∅ : ℤ) = 3 * (L : ℤ) ^ 2 - 2 * (L : ℤ) :=
    mul_left_cancel₀ (pow_ne_zero L (by decide : (2 : ℤ) ≠ 0))
      (by rw [← Part3.rademacher_even_moment_sum L 2, hsum])
  exact_mod_cast h3

/-- Combined explicit second and fourth Rademacher moments:
`E[(∑ ε_j)²] = L` and `E[(∑ ε_j)⁴] = 3 L² - 2 L`. -/
theorem rademacherEvenMoment_one_two (L : ℕ) :
    rademacherEvenMoment L 1 = (L : ℝ) ∧
    rademacherEvenMoment L 2 = 3 * (L : ℝ) ^ 2 - 2 * (L : ℝ) :=
  ⟨rademacherEvenMoment_one L, rademacherEvenMoment_two L⟩

/-- Helper: `C · m^α · 2^{-δ m} → 0` as `m → ∞` for any `δ > 0`. -/
private lemma tendsto_poly_exp_decay (C α δ : ℝ) (hδ : 0 < δ) :
    Filter.Tendsto (fun m : ℕ => C * (m : ℝ) ^ α * (2 : ℝ) ^ (-δ * (m : ℝ)))
      Filter.atTop (nhds 0) := by
  set k : ℕ := Nat.ceil (max 0 α)
  set r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := by
    have : (2 : ℝ) ^ (-δ) < (2 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa [r] using this
  have hsum := (summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hr_pos.le])).mul_left |C|
  have hlim0 : Filter.Tendsto (fun m : ℕ => |C| * ((m : ℝ) ^ k * r ^ m)) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  refine squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩) hlim0
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg m) _),
    abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα : α ≤ (k : ℝ) := le_trans (le_max_right 0 α) (Nat.le_ceil _)
  have hpow1 : (m : ℝ) ^ α ≤ (m : ℝ) ^ k := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hm1 hα
  have hpow2 : (2 : ℝ) ^ (-δ * (m : ℝ)) = r ^ m := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hpow2]
  exact mul_le_mul_of_nonneg_right hpow1 (pow_nonneg hr_pos.le m)

/-- **Corollary 1.4(ii), asymptotic kurtosis**:
`E[S_L⁴] / (E[S_L²])² → 3 - 2 / L` as `m → ∞` for every `L ≥ 2`. -/
theorem corollary_1_4_ii_kurtosis_limit
    {L : ℕ} (hL : 2 ≤ L) (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    {θ : ℝ} (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    Filter.Tendsto
      (fun m : ℕ =>
        ((1 / ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ)) *
          ∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h, (SL h F.1) ^ 4) /
        ((1 / ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ)) *
          ∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h, (SL h F.1) ^ 2) ^ 2)
      Filter.atTop (nhds (3 - 2 / (L : ℝ))) := by
  have hδ : 0 < Part23b1.deltaTheta θ := Part23b1.deltaTheta_pos hθ1 hθ2
  have hlim_r : ∀ r : ℕ, 1 ≤ r →
      Filter.Tendsto
        (fun m : ℕ => (1 / ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ)) *
          ∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h, (SL h F.1) ^ (2 * r))
        Filter.atTop (nhds (rademacherEvenMoment L r)) := by
    intro r hr
    obtain ⟨C, _, M₀, _, hbd⟩ := corollary_1_4_ii_even_rademacher_moments hL hr h hinj hθ1 hθ2
    have h0 := tendsto_poly_exp_decay C (Part23b1.Cexp (min r (L / 2))) (Part23b1.deltaTheta θ) hδ
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) ε hε
    refine ⟨max M₀ N, fun m hm => ?_⟩
    rw [Real.dist_eq]
    have h1 := (hbd m (le_trans (le_max_left _ _) hm)).2
    have h2 := hN m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    linarith
  have hm2 := hlim_r 1 (le_refl 1)
  have hm4 := hlim_r 2 (by decide)
  rw [rademacherEvenMoment_one] at hm2
  rw [rademacherEvenMoment_two] at hm4
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hdiv := hm4.div (hm2.pow 2) (pow_ne_zero 2 hLpos.ne')
  have hval : (3 * (L : ℝ) ^ 2 - 2 * (L : ℝ)) / (L : ℝ) ^ 2 = 3 - 2 / (L : ℝ) := by
    field_simp [hLpos.ne']
  rw [← hval]
  exact hdiv

/-! ## 2. Corollary 1.4(iii): Antipodal equidistribution, realization & extremal `|S_L| = L` -/

/-- **Unconditional Corollary 1.4(iii): Full `2^{-(L-1)}` antipodal sign-pattern equidistribution**. -/
theorem corollary_1_4_iii_antipodal_equidistribution
    {L : ℕ} (hL : 2 ≤ L) (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    {θ : ℝ} (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀,
      0 < (Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card ∧
      ∀ ε : Fin L → Bool,
        |(antipodalCount m ⌊θ * (m : ℝ)⌋₊ h ε : ℝ) / ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ) -
          1 / (2 : ℝ) ^ (L - 1)| ≤
          C * (m : ℝ) ^ Part23b1.Cexp (L / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
  classical
  set Ev := (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card ∧ 2 ≤ S.card)
  have hC_each : ∀ S ∈ Ev, ∃ C_S : ℝ, 0 < C_S ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (Fintype.card (Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊) : ℝ)) *
        |∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h,
          ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)| ≤
        C_S * (m : ℝ) ^ Part23b1.Cexp (S.card / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) :=
    fun S hS => even_subset_adm_corr_bound h hinj hθ1 hθ2 S
      (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2
  let CS : Finset (Fin L) → ℝ := fun S => if hS : S ∈ Ev then Classical.choose (hC_each S hS) else 0
  have hCS_pos : ∀ S ∈ Ev, 0 < CS S := fun S hS => by
    dsimp only [CS]; rw [dite_eq_left hS]; exact (Classical.choose_spec (hC_each S hS)).1
  have hCS_bd : ∀ S ∈ Ev, ∀ m : ℕ, 1 ≤ m →
      (1 / (Fintype.card (Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊) : ℝ)) *
        |∑ F ∈ Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h,
          ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)| ≤
        CS S * (m : ℝ) ^ Part23b1.Cexp (S.card / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) :=
    fun S hS => by dsimp only [CS]; rw [dite_eq_left hS]; exact (Classical.choose_spec (hC_each S hS)).2
  obtain ⟨M₀, hM₀1, hAdm_ge⟩ := Part23c1.eventually_admissible_density_ge_half (by omega : 1 ≤ L) h hθ1 hθ2
  have hc2 : 0 < Part23c1.c2SingularSeries h := Part23c1.c2SingularSeries_pos (by omega : 1 ≤ L) h
  set C_tot : ℝ := (2 / (Part23c1.c2SingularSeries h * (2 : ℝ) ^ (L - 1))) * (1 + ∑ S ∈ Ev, CS S)
  refine ⟨C_tot, mul_pos (by positivity) (by linarith [Finset.sum_nonneg fun S hS => (hCS_pos S hS).le]),
    M₀, hM₀1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans hM₀1 hm
  obtain ⟨hAdm_lo, hAdm_pos⟩ := hAdm_ge m hm
  refine ⟨hAdm_pos, fun ε => ?_⟩
  set d := ⌊θ * (m : ℝ)⌋₊
  set Adm := Part23c1.FamilyFmdAdm m d h
  have hAdm_posR : (0 : ℝ) < (Adm.card : ℝ) := by exact_mod_cast hAdm_pos
  have hpt : ∀ F ∈ Adm,
      (if (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign (ε i)) ∨
          (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign (ε i))
        then (2 : ℝ) ^ (L - 1) else 0) =
      1 + ∑ S ∈ Ev, ((∏ i ∈ S, Part3.radSign (ε i) : ℤ) : ℝ) *
        ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ) := by
    intro F hF
    let y : Fin L → ℤ := fun i => Part3.radSign (ε i) * Part7.muZMod2 (F.1 + (h i) ^ 2)
    have hy : ∀ i : Fin L, y i ^ 2 = 1 := fun i => by
      dsimp only [y]; rw [mul_pow, Part3.radSign_sq, one_mul]
      rw [Part7.mu_eq_pow_factors _ ((Finset.mem_filter.mp hF).2 i), ← pow_mul, mul_comm, pow_mul]; norm_num
    have hfour := Part3.antipodal_sign_pattern_fourier (by omega : 0 < L) y hy
    have hcond_iff :
        ((∀ i : Fin L, y i = 1) ∨ (∀ i : Fin L, y i = -1)) ↔
        ((∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign (ε i)) ∨
         (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign (ε i))) := by
      have h1 : ∀ i : Fin L, y i = 1 ↔ Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign (ε i) := fun i => by
        dsimp only [y]; cases ε i
        · simp [Part3.radSign]; omega
        · simp [Part3.radSign]
      have h2 : ∀ i : Fin L, y i = -1 ↔ Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign (ε i) := fun i => by
        dsimp only [y]; cases ε i <;> simp [Part3.radSign]
      simp_rw [h1, h2]
    have hite : (if (∀ i : Fin L, y i = 1) ∨ (∀ i : Fin L, y i = -1) then (2 : ℤ) ^ (L - 1) else 0) =
        if (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign (ε i)) ∨
           (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign (ε i))
        then (2 : ℤ) ^ (L - 1) else 0 := if_congr hcond_iff rfl rfl
    rw [hite] at hfour
    have hmem0 : (∅ : Finset (Fin L)) ∈ (Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, rfl⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem0, Finset.prod_empty] at hfour
    have herase : ((Finset.univ : Finset (Finset (Fin L))).filter (fun S => Even S.card)).erase ∅ = Ev := by
      ext S; simp only [Ev, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hne, ⟨k, hk⟩⟩ => ⟨⟨k, hk⟩, by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne); omega⟩,
        fun ⟨he, h2⟩ => ⟨fun h0 => by rw [h0, Finset.card_empty] at h2; omega, he⟩⟩
    rw [herase] at hfour
    have hR := congrArg (fun z : ℤ => (z : ℝ)) hfour
    simp only [Int.cast_add, Int.cast_one, Int.cast_sum, Int.cast_ite, Int.cast_pow,
      Int.cast_ofNat, Int.cast_zero] at hR
    rw [← hR]; congr 1
    exact Finset.sum_congr rfl fun S _ => by dsimp only [y]; rw [Finset.prod_mul_distrib, Int.cast_mul]
  have hsum_eq :
      (antipodalCount m d h ε : ℝ) / (Adm.card : ℝ) - 1 / (2 : ℝ) ^ (L - 1) =
      (1 / ((Adm.card : ℝ) * (2 : ℝ) ^ (L - 1))) *
        ∑ S ∈ Ev, ((∏ i ∈ S, Part3.radSign (ε i) : ℤ) : ℝ) *
          ∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ) := by
    have hL1 : (2 : ℝ) ^ (L - 1) * (antipodalCount m d h ε : ℝ) =
        (Adm.card : ℝ) + ∑ S ∈ Ev, ((∏ i ∈ S, Part3.radSign (ε i) : ℤ) : ℝ) *
          ∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ) := by
      unfold antipodalCount
      have h1 : (2 : ℝ) ^ (L - 1) * ((Adm.filter (fun F =>
          (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign (ε i)) ∨
          (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign (ε i)))).card : ℝ) =
          ∑ F ∈ Adm, if (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign (ε i)) ∨
              (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign (ε i))
            then (2 : ℝ) ^ (L - 1) else 0 := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [h1, Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
    field_simp [hAdm_posR.ne', h2pos.ne']; linarith
  rw [hsum_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((Adm.card : ℝ) * (2 : ℝ) ^ (L - 1)))]
  have hFpos : (0 : ℝ) < (Fintype.card (Part7.FamilyFmd m d) : ℝ) := by
    have hd_lt : d < m := by
      have h1 : (d : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
      have h2 : θ * (m : ℝ) < (m : ℝ) := by
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      exact_mod_cast (lt_of_le_of_lt h1 h2)
    rw [Part7.family_Fmd_card_exact m d hd_lt]; positivity
  have hinv_le : 1 / ((Adm.card : ℝ) * (2 : ℝ) ^ (L - 1)) ≤
      (2 / (Part23c1.c2SingularSeries h * (2 : ℝ) ^ (L - 1))) * (1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (L - 1) := by positivity
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hAdm_posR h2pos) (mul_pos (mul_pos hc2 h2pos) hFpos)]
    nlinarith
  calc _ ≤ (2 / (Part23c1.c2SingularSeries h * (2 : ℝ) ^ (L - 1))) *
          ((1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) *
            ∑ S ∈ Ev, |∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)|) := by
        calc _ ≤ (2 / (Part23c1.c2SingularSeries h * (2 : ℝ) ^ (L - 1))) * (1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) *
              |∑ S ∈ Ev, ((∏ i ∈ S, Part3.radSign (ε i) : ℤ) : ℝ) *
                ∑ F ∈ Adm, ((∏ i ∈ S, Part7.muZMod2 (F.1 + (h i) ^ 2) : ℤ) : ℝ)| :=
            mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
          _ ≤ _ := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
            rw [abs_mul]
            have hsign1 : |((∏ i ∈ S, Part3.radSign (ε i) : ℤ) : ℝ)| = 1 := by
              rw [← Int.cast_abs, Finset.abs_prod]
              rw [Finset.prod_congr rfl (fun i _ => show |Part3.radSign (ε i)| = 1 by cases ε i <;> decide),
                Finset.prod_const_one, Int.cast_one]
            rw [hsign1, one_mul]
    _ ≤ (2 / (Part23c1.c2SingularSeries h * (2 : ℝ) ^ (L - 1))) *
          ((∑ S ∈ Ev, CS S) * ((m : ℝ) ^ Part23b1.Cexp (L / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun S hS => ?_
        have hScard_le : S.card / 2 ≤ L / 2 := Nat.div_le_div_right (by have := Finset.card_le_univ S; simpa using this)
        have hCmono : (m : ℝ) ^ Part23b1.Cexp (S.card / 2) ≤ (m : ℝ) ^ Part23b1.Cexp (L / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (Part23b1.Cexp_mono hScard_le)
        have hCS_nn : 0 ≤ CS S := (hCS_pos S hS).le
        calc _ ≤ CS S * (m : ℝ) ^ Part23b1.Cexp (S.card / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) :=
              hCS_bd S hS m hm1
          _ ≤ CS S * (m : ℝ) ^ Part23b1.Cexp (L / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by gcongr
          _ = CS S * ((m : ℝ) ^ Part23b1.Cexp (L / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ))) := by ring
    _ ≤ C_tot * (m : ℝ) ^ Part23b1.Cexp (L / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
        dsimp only [C_tot]
        have hnn : 0 ≤ (m : ℝ) ^ Part23b1.Cexp (L / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by positivity
        have hpre : 0 ≤ 2 / (Part23c1.c2SingularSeries h * (2 : ℝ) ^ (L - 1)) := by positivity
        nlinarith

open Classical in
/-- **Corollary 1.4(iii), eventual realization & extremal `|S_L(F)| = L` density**:
for all sufficiently large `m`, every antipodal pair `{ε, -ε}` is realized (`antipodalCount > 0`),
and the extremal event `|S_L(F)| = L` has density `2^{-(L - 1)} + O(m^{C_{⌊L/2⌋}} 2^{-δ(θ) m})`. -/
theorem corollary_1_4_iii_antipodal_realization_and_extremal
    {L : ℕ} (hL : 2 ≤ L) (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    {θ : ℝ} (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₁ : ℕ, 1 ≤ M₁ ∧ ∀ m ≥ M₁,
      (∀ ε : Fin L → Bool, 0 < antipodalCount m ⌊θ * (m : ℝ)⌋₊ h ε) ∧
      |(((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).filter (fun F => |SL h F.1| = (L : ℝ))).card : ℝ) /
        ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ) - 1 / (2 : ℝ) ^ (L - 1)| ≤
        C * (m : ℝ) ^ Part23b1.Cexp (L / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
  classical
  obtain ⟨C, hC, M₀, hM₀1, hmain⟩ := corollary_1_4_iii_antipodal_equidistribution hL h hinj hθ1 hθ2
  have hlim0 := tendsto_poly_exp_decay C (Part23b1.Cexp (L / 2)) (Part23b1.deltaTheta θ)
    (Part23b1.deltaTheta_pos hθ1 hθ2)
  have htarget : (0 : ℝ) < 1 / (2 : ℝ) ^ (L - 1) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim0) (1 / (2 : ℝ) ^ (L - 1)) htarget
  refine ⟨C, hC, max M₀ N, le_trans hM₀1 (le_max_left _ _), fun m hm => ?_⟩
  obtain ⟨hAdm_pos, hanti⟩ := hmain m (le_trans (le_max_left _ _) hm)
  have herr := hN m (le_trans (le_max_right _ _) hm)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at herr
  refine ⟨fun ε => ?_, ?_⟩
  · have hb := hanti ε
    have hAdmR : (0 : ℝ) < ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ) := by exact_mod_cast hAdm_pos
    have hposR : (0 : ℝ) < (antipodalCount m ⌊θ * (m : ℝ)⌋₊ h ε : ℝ) /
        ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ) := by
      have := (abs_sub_le_iff.mp hb).2; linarith
    have hnum : (0 : ℝ) < (antipodalCount m ⌊θ * (m : ℝ)⌋₊ h ε : ℝ) :=
      (div_pos_iff_of_pos_right hAdmR).mp hposR
    exact_mod_cast hnum
  · -- Show `{F ∈ Adm | |SL h F| = L}` equals the constant antipodal filter for `ε = fun _ => true`
    have heq : ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).filter (fun F => |SL h F.1| = (L : ℝ))).card =
        antipodalCount m ⌊θ * (m : ℝ)⌋₊ h (fun _ => true) := by
      unfold antipodalCount; congr 1; ext F
      simp only [Finset.mem_filter]
      refine and_congr_right fun hF => ?_
      have hpm : ∀ i : Fin L, (Part7.muZMod2 (F.1 + (h i) ^ 2) : ℝ) = 1 ∨
          (Part7.muZMod2 (F.1 + (h i) ^ 2) : ℝ) = -1 := fun i => by
        rw [Part7.mu_eq_pow_factors _ ((Finset.mem_filter.mp hF).2 i)]
        rcases Nat.even_or_odd _ with he | ho
        · left; rw [he.neg_one_pow]; norm_num
        · right; rw [ho.neg_one_pow]; norm_num
      constructor
      · intro hSL
        rcases eq_or_eq_neg_of_abs_eq hSL with hpos | hneg
        · left; intro i
          by_contra hne
          have hm1 : (Part7.muZMod2 (F.1 + (h i) ^ 2) : ℝ) = -1 := by
            rcases hpm i with h1 | hm1
            · exfalso; apply hne; simp [Part3.radSign]; exact_mod_cast h1
            · exact hm1
          have hlt : SL h F.1 < (L : ℝ) := by
            unfold SL
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hm1]
            have hrest : (∑ j ∈ Finset.univ.erase i, (Part7.muZMod2 (F.1 + (h j) ^ 2) : ℝ)) ≤ (L : ℝ) - 1 := by
              calc _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
                    rcases hpm j with h1 | h1 <;> linarith
                _ = ((L - 1 : ℕ) : ℝ) := by simp [Finset.card_erase_of_mem]
                _ = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ L)]; simp
            linarith
          linarith
        · right; intro i
          by_contra hne
          have hp1 : (Part7.muZMod2 (F.1 + (h i) ^ 2) : ℝ) = 1 := by
            rcases hpm i with h1 | hm1
            · exact h1
            · exfalso; apply hne; simp [Part3.radSign]; exact_mod_cast hm1
          have hgt : -(L : ℝ) < SL h F.1 := by
            unfold SL
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hp1]
            have hrest : -((L : ℝ) - 1) ≤ ∑ j ∈ Finset.univ.erase i, (Part7.muZMod2 (F.1 + (h j) ^ 2) : ℝ) := by
              calc -((L : ℝ) - 1) = ∑ _j ∈ Finset.univ.erase i, (-1 : ℝ) := by
                    simp [Finset.card_erase_of_mem, Nat.cast_sub (by omega : 1 ≤ L)]
                _ ≤ _ := Finset.sum_le_sum fun j _ => by rcases hpm j with h1 | h1 <;> linarith
            linarith
          linarith
      · rintro (hall1 | hallm1)
        · unfold SL
          rw [Finset.sum_congr rfl (fun i _ => show (Part7.muZMod2 (F.1 + (h i) ^ 2) : ℝ) = 1 by rw [hall1 i]; simp [Part3.radSign]),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            abs_of_nonneg (Nat.cast_nonneg L)]
        · unfold SL
          rw [Finset.sum_congr rfl (fun i _ => show (Part7.muZMod2 (F.1 + (h i) ^ 2) : ℝ) = -1 by rw [hallm1 i]; simp [Part3.radSign]),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one,
            abs_neg, abs_of_nonneg (Nat.cast_nonneg L)]
    rw [heq]; exact hanti (fun _ => true)

/-! ## 3. Corollary 1.4(iv)–(v): Sign-change densities and degenerate `L = 1` identity -/

open Classical in
/-- **Corollary 1.4(iv), Part 1 (exact pairwise sign-change density `1/2`)**. -/
theorem corollary_1_4_iv_sign_change_half
    {L : ℕ} (_hL : 2 ≤ L) (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    (i j : Fin L) (hij : i ≠ j)
    {θ : ℝ} (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀,
      0 < (Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card ∧
      |(((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).filter
          (fun F => Part7.muZMod2 (F.1 + (h i) ^ 2) ≠ Part7.muZMod2 (F.1 + (h j) ^ 2))).card : ℝ) /
        ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ) - 1 / 2| ≤
        C * (m : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
  classical
  let h2 : Fin (2 * 1) → (ZMod 2)[X] := ![h i, h j]
  have hinj2 : Function.Injective h2 := by
    intro a b hab; fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (hinj hab) hij
    · exact absurd (hinj hab) hij.symm
    · rfl
  obtain ⟨C1, hC1, hthm⟩ := Part23b2.theorem_1_3_i_exponential_saving 1 (le_refl 1) h2 hinj2 θ hθ1 hθ2
  obtain ⟨M₀, hM₀1, hAdm_ge⟩ := Part23c1.eventually_admissible_density_ge_half (by omega : 1 ≤ L) h hθ1 hθ2
  have hc2 : 0 < Part23c1.c2SingularSeries h := Part23c1.c2SingularSeries_pos (by omega : 1 ≤ L) h
  refine ⟨C1 / Part23c1.c2SingularSeries h, by positivity, M₀, hM₀1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans hM₀1 hm
  obtain ⟨hAdm_lo, hAdm_pos⟩ := hAdm_ge m hm
  refine ⟨hAdm_pos, ?_⟩
  set d := ⌊θ * (m : ℝ)⌋₊
  set Adm := Part23c1.FamilyFmdAdm m d h
  have hAdm_posR : (0 : ℝ) < (Adm.card : ℝ) := by exact_mod_cast hAdm_pos
  have hpt : ∀ F ∈ Adm,
      (if Part7.muZMod2 (F.1 + (h i) ^ 2) ≠ Part7.muZMod2 (F.1 + (h j) ^ 2) then (1 : ℝ) else 0) =
      (1 - ((∏ k : Fin (2 * 1), Part7.muZMod2 (F.1 + (h2 k) ^ 2) : ℤ) : ℝ)) / 2 := by
    intro F hF
    have hpm : ∀ t : Fin L, Part7.muZMod2 (F.1 + (h t) ^ 2) = 1 ∨ Part7.muZMod2 (F.1 + (h t) ^ 2) = -1 := fun t => by
      rw [Part7.mu_eq_pow_factors _ ((Finset.mem_filter.mp hF).2 t)]
      rcases Nat.even_or_odd _ with he | ho
      · left; exact he.neg_one_pow
      · right; exact ho.neg_one_pow
    have hprod : (∏ k : Fin (2 * 1), Part7.muZMod2 (F.1 + (h2 k) ^ 2)) =
        Part7.muZMod2 (F.1 + (h i) ^ 2) * Part7.muZMod2 (F.1 + (h j) ^ 2) := by simp [Fin.prod_univ_two, h2]
    rw [hprod]
    rcases hpm i with hi1 | hi1 <;> rcases hpm j with hj1 | hj1 <;> rw [hi1, hj1] <;> norm_num
  have hdiff :
      ((Adm.filter (fun F => Part7.muZMod2 (F.1 + (h i) ^ 2) ≠ Part7.muZMod2 (F.1 + (h j) ^ 2))).card : ℝ) /
        (Adm.card : ℝ) - 1 / 2 =
      -(1 / (2 * (Adm.card : ℝ))) * ∑ F ∈ Adm, ((∏ k : Fin (2 * 1), Part7.muZMod2 (F.1 + (h2 k) ^ 2) : ℤ) : ℝ) := by
    have hsum : ((Adm.filter (fun F => Part7.muZMod2 (F.1 + (h i) ^ 2) ≠ Part7.muZMod2 (F.1 + (h j) ^ 2))).card : ℝ) =
        ((Adm.card : ℝ) - ∑ F ∈ Adm, ((∏ k : Fin (2 * 1), Part7.muZMod2 (F.1 + (h2 k) ^ 2) : ℤ) : ℝ)) / 2 := by
      rw [Finset.card_filter, Nat.cast_sum,
        Finset.sum_congr rfl (fun F _ => show ((if Part7.muZMod2 (F.1 + (h i) ^ 2) ≠ Part7.muZMod2 (F.1 + (h j) ^ 2) then 1 else 0 : ℕ) : ℝ) =
          if Part7.muZMod2 (F.1 + (h i) ^ 2) ≠ Part7.muZMod2 (F.1 + (h j) ^ 2) then (1 : ℝ) else 0 by split_ifs <;> simp),
        Finset.sum_congr rfl hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum]; field_simp [hAdm_posR.ne']; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * (Adm.card : ℝ)))]
  have hC1_eq : Part23b1.Cexp 1 = 2 := by
    unfold Part23b1.Cexp
    refine max_eq_left ?_
    have hsq6 : Real.sqrt 6 ≤ 3 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [Nat.cast_one, mul_one]; linarith
  have hbd := hthm m hm1 Adm (Part23b1.isEvenCosetInvariant_admissible m d L h)
  rw [hC1_eq] at hbd
  have hFpos : (0 : ℝ) < (Fintype.card (Part7.FamilyFmd m d) : ℝ) := by
    have hd_lt : d < m := by
      have h1 : (d : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
      have h2 : θ * (m : ℝ) < (m : ℝ) := by
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        nlinarith
      exact_mod_cast (lt_of_le_of_lt h1 h2)
    rw [Part7.family_Fmd_card_exact m d hd_lt]; positivity
  have hinv_le : 1 / (2 * (Adm.card : ℝ)) ≤
      (1 / Part23c1.c2SingularSeries h) * (1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) := by
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (mul_pos hc2 hFpos)]; linarith
  calc _ ≤ (1 / Part23c1.c2SingularSeries h) * ((1 / (Fintype.card (Part7.FamilyFmd m d) : ℝ)) *
          |∑ F ∈ Adm, ((∏ k : Fin (2 * 1), Part7.muZMod2 (F.1 + (h2 k) ^ 2) : ℤ) : ℝ)|) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
    _ ≤ (1 / Part23c1.c2SingularSeries h) * (C1 * (m : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = _ := by ring

open Classical in
/-- **Corollary 1.4(iv), Part 2 (exact mixed-sign density `1 - 2^{-(L-1)}`)**. -/
theorem corollary_1_4_iv_mixed_sign_density
    {L : ℕ} (hL : 2 ≤ L) (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h)
    {θ : ℝ} (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m ≥ M₀,
      0 < (Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card ∧
      |(((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).filter
          (fun F => (∃ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = 1) ∧
                    (∃ j : Fin L, Part7.muZMod2 (F.1 + (h j) ^ 2) = -1))).card : ℝ) /
        ((Part23c1.FamilyFmdAdm m ⌊θ * (m : ℝ)⌋₊ h).card : ℝ) - (1 - 1 / (2 : ℝ) ^ (L - 1))| ≤
        C * (m : ℝ) ^ Part23b1.Cexp (L / 2) * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
  classical
  obtain ⟨C, hC, M₀, hM₀1, hmain⟩ := corollary_1_4_iii_antipodal_equidistribution hL h hinj hθ1 hθ2
  refine ⟨C, hC, M₀, hM₀1, fun m hm => ?_⟩
  obtain ⟨hAdm_pos, hanti⟩ := hmain m hm
  refine ⟨hAdm_pos, ?_⟩
  set d := ⌊θ * (m : ℝ)⌋₊
  set Adm := Part23c1.FamilyFmdAdm m d h
  have hAdm_posR : (0 : ℝ) < (Adm.card : ℝ) := by exact_mod_cast hAdm_pos
  have hcomp :
      (Adm.filter (fun F => (∃ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = 1) ∧
        (∃ j : Fin L, Part7.muZMod2 (F.1 + (h j) ^ 2) = -1))).card +
      antipodalCount m d h (fun _ => true) = Adm.card := by
    unfold antipodalCount
    have hdisj : Disjoint
        (Adm.filter (fun F => (∃ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = 1) ∧
          (∃ j : Fin L, Part7.muZMod2 (F.1 + (h j) ^ 2) = -1)))
        (Adm.filter (fun F => (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign true) ∨
          (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign true))) := by
      rw [Finset.disjoint_left]; intro F h1 h2
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := (Finset.mem_filter.mp h1).2
      rcases (Finset.mem_filter.mp h2).2 with hall1 | hallm1
      · have := hall1 j; simp [Part3.radSign] at this; linarith
      · have := hallm1 i; simp [Part3.radSign] at this; linarith
    have hunion :
        (Adm.filter (fun F => (∃ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = 1) ∧
          (∃ j : Fin L, Part7.muZMod2 (F.1 + (h j) ^ 2) = -1))) ∪
        (Adm.filter (fun F => (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign true) ∨
          (∀ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign true))) = Adm := by
      ext F; simp only [Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h => h.elim (fun x => x.1) (fun x => x.1), fun hF => ?_⟩
      have hpm : ∀ t : Fin L, Part7.muZMod2 (F.1 + (h t) ^ 2) = 1 ∨ Part7.muZMod2 (F.1 + (h t) ^ 2) = -1 := fun t => by
        rw [Part7.mu_eq_pow_factors _ ((Finset.mem_filter.mp hF).2 t)]
        rcases Nat.even_or_odd _ with he | ho
        · left; exact he.neg_one_pow
        · right; exact ho.neg_one_pow
      by_cases h1 : ∀ t : Fin L, Part7.muZMod2 (F.1 + (h t) ^ 2) = 1
      · exact Or.inr ⟨hF, Or.inl fun t => by simp [Part3.radSign, h1 t]⟩
      · by_cases hm1 : ∀ t : Fin L, Part7.muZMod2 (F.1 + (h t) ^ 2) = -1
        · exact Or.inr ⟨hF, Or.inr fun t => by simp [Part3.radSign, hm1 t]⟩
        · push Not at h1 hm1; obtain ⟨j, hj⟩ := h1; obtain ⟨i, hi⟩ := hm1
          exact Or.inl ⟨hF, ⟨i, (hpm i).resolve_right hi⟩, ⟨j, (hpm j).resolve_left hj⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcompR :
      (((Adm.filter (fun F => (∃ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = 1) ∧
          (∃ j : Fin L, Part7.muZMod2 (F.1 + (h j) ^ 2) = -1))).card : ℝ) / (Adm.card : ℝ) -
        (1 - 1 / (2 : ℝ) ^ (L - 1))) =
      -((antipodalCount m d h (fun _ => true) : ℝ) / (Adm.card : ℝ) - 1 / (2 : ℝ) ^ (L - 1)) := by
    have hR : ((Adm.filter (fun F => (∃ i : Fin L, Part7.muZMod2 (F.1 + (h i) ^ 2) = 1) ∧
        (∃ j : Fin L, Part7.muZMod2 (F.1 + (h j) ^ 2) = -1))).card : ℝ) +
        (antipodalCount m d h (fun _ => true) : ℝ) = (Adm.card : ℝ) := by exact_mod_cast hcomp
    field_simp [hAdm_posR.ne']; linear_combination hR * (2 : ℝ) ^ (L - 1)
  rw [hcompR, abs_neg]; exact hanti (fun _ => true)

open Classical in
/-- **Corollary 1.4(v): Exact degenerate `L = 1` identities with zero error term.** -/
theorem corollary_1_4_v_singleton_exact
    (m d : ℕ) (h : Fin 1 → (ZMod 2)[X]) (hne : (Part23c1.FamilyFmdAdm m d h).Nonempty)
    (r : ℕ) (ε : Fin 1 → Bool) :
    ((1 / ((Part23c1.FamilyFmdAdm m d h).card : ℝ)) *
        (∑ F ∈ Part23c1.FamilyFmdAdm m d h, (SL h F.1) ^ (2 * r)) = rademacherEvenMoment 1 r ∧
      rademacherEvenMoment 1 r = 1) ∧
    (antipodalCount m d h ε : ℝ) / ((Part23c1.FamilyFmdAdm m d h).card : ℝ) = 1 / (2 : ℝ) ^ (1 - 1) ∧
    ((Part23c1.FamilyFmdAdm m d h).filter
      (fun F => (∃ i : Fin 1, Part7.muZMod2 (F.1 + (h i) ^ 2) = 1) ∧
                (∃ j : Fin 1, Part7.muZMod2 (F.1 + (h j) ^ 2) = -1))).card = 0 := by
  classical
  set Adm := Part23c1.FamilyFmdAdm m d h
  have hposR : (0 : ℝ) < (Adm.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hrad1 : rademacherEvenMoment 1 r = 1 := by
    unfold rademacherEvenMoment
    have hsum : (∑ η : Fin 1 → Bool, (∑ i : Fin 1, Part3.radSign (η i)) ^ (2 * r)) = 2 := by
      have hterm : ∀ η : Fin 1 → Bool, (∑ i : Fin 1, Part3.radSign (η i)) ^ (2 * r) = 1 := fun η => by
        rw [Fin.sum_univ_one, pow_mul, Part3.radSign_sq, one_pow]
      rw [Finset.sum_congr rfl (fun η _ => hterm η)]; simp
    rw [hsum]; norm_num
  have hSL1 : ∀ F ∈ Adm, (SL h F.1) ^ (2 * r) = 1 := by
    intro F hF; unfold SL; rw [Fin.sum_univ_one, pow_mul]
    have hmu : (Part7.muZMod2 (F.1 + (h 0) ^ 2) : ℝ) ^ 2 = 1 := by
      rw [Part7.mu_eq_pow_factors _ ((Finset.mem_filter.mp hF).2 0)]; push_cast
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hmu, one_pow]
  refine ⟨⟨?_, hrad1⟩, ?_, ?_⟩
  · rw [Finset.sum_congr rfl hSL1, Finset.sum_const, nsmul_eq_mul, mul_one, hrad1]; field_simp [hposR.ne']
  · have hall : antipodalCount m d h ε = Adm.card := by
      unfold antipodalCount
      have hEq : Adm.filter (fun F =>
          (∀ i : Fin 1, Part7.muZMod2 (F.1 + (h i) ^ 2) = Part3.radSign (ε i)) ∨
          (∀ i : Fin 1, Part7.muZMod2 (F.1 + (h i) ^ 2) = -Part3.radSign (ε i))) = Adm := by
        rw [Finset.filter_eq_self]; intro F hF
        have hpm : Part7.muZMod2 (F.1 + (h 0) ^ 2) = 1 ∨ Part7.muZMod2 (F.1 + (h 0) ^ 2) = -1 := by
          rw [Part7.mu_eq_pow_factors _ ((Finset.mem_filter.mp hF).2 0)]
          rcases Nat.even_or_odd _ with he | ho
          · left; exact he.neg_one_pow
          · right; exact ho.neg_one_pow
        cases hε : ε 0
        · rcases hpm with h1 | hm1
          · right; intro i; fin_cases i; simp [Part3.radSign, hε, h1]
          · left; intro i; fin_cases i; simp [Part3.radSign, hε, hm1]
        · rcases hpm with h1 | hm1
          · left; intro i; fin_cases i; simp [Part3.radSign, hε, h1]
          · right; intro i; fin_cases i; simp [Part3.radSign, hε, hm1]
      rw [hEq]
    rw [hall]; norm_num; exact Finset.nonempty_iff_ne_empty.mp hne
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro F _ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; rw [Subsingleton.elim i j] at hi; linarith

end Char2Chowla.Part23c2
