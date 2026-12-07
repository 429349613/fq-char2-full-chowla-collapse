/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24b2B1SelbergCore

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24b2B2: Average Euler Factor Bound & Regime 2 Simultaneous Large-Prime Density

This module proves:
1. `sum_euler_factor_le`: `(1 / 2^a) * ∑_{A ∈ MonicDeg a} ∏_{P ∣ A, deg P ≥ 2} (1 + 2^{-deg P})² ≤ exp(3/2)`.
2. `regime2_density_bound`: for any distinct shifts `v₁ ≠ v₂`, the fraction of `F₁ ∈ MonicDeg d`
   for which both `F₁ + v₁` and `F₁ + v₂` possess an irreducible factor of degree `≥ d - Bcap`
   is at most `CΔ · (Bcap + 1)² / ((d - 2 * Bcap) / 4 - 1)²`.

Every declaration is `≤ 140` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part24b2B2

open Polynomial Finset
open Char2Chowla.Part24b2B1
open scoped Classical

/-- Shorthand for the squared degree-`≥ 2` Euler factor `∏_{P ∣ A, deg P ≥ 2} (1 + 2^{-deg P})²`. -/
noncomputable def eulerFacSq (A : (ZMod 2)[X]) : ℝ :=
  (∏ P ∈ (Char2Chowla.Part17a.irredSupp A).filter (fun P => 2 ≤ P.natDegree),
    (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2

theorem eulerFacSq_nonneg (A : (ZMod 2)[X]) : 0 ≤ eulerFacSq A := sq_nonneg _

/-- Average Euler factor bound on `MonicDeg a`:
`(1 / 2^a) * ∑_{A ∈ MonicDeg a} eulerFacSq A ≤ exp(3 / 2)`. -/
theorem sum_euler_factor_le (a : ℕ) :
    (1 / (2 : ℝ) ^ a) * ∑ A : Char2Chowla.Part16.MonicDeg a, eulerFacSq A.1 ≤ Real.exp (3 / 2) := by
  set U := (Char2Chowla.Part17a.smoothPrimes a).filter (fun P => 2 ≤ P.natDegree)
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    Char2Chowla.Part17a.prime_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP =>
    Char2Chowla.Part17a.monic_of_mem_smoothPrimes (Finset.mem_filter.mp hP).1
  have hpt : ∀ A : Char2Chowla.Part16.MonicDeg a, eulerFacSq A.1 ≤
      ∑ S ∈ U.powerset, if (∏ P ∈ S, P) ∣ A.1 then ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) else 0 := by
    intro A
    set SA := (Char2Chowla.Part17a.irredSupp A.1).filter (fun P => 2 ≤ P.natDegree)
    have hSA_U : SA ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP; have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1
      have hPA : P ∣ A.1 := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr A.2.1.ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hm.1)
      exact Finset.mem_filter.mpr ⟨Char2Chowla.Part17a.mem_smoothPrimes.mpr
        ⟨hPr.irreducible, by rw [← A.2.2]; exact Polynomial.natDegree_le_of_dvd hPA A.2.1.ne_zero⟩, hm.2⟩
    calc eulerFacSq A.1 = ∏ P ∈ SA, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) ^ 2 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ P ∈ SA, (1 + 3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => ?_)
          have hle1 : (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ 1 := by
            rw [_root_.zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by positivity
          nlinarith
      _ = ∑ S ∈ SA.powerset, ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) := Finset.prod_one_add SA
      _ ≤ _ := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun _ _ _ => by positivity)
          have hSSA := Finset.mem_powerset.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSSA.trans hSA_U), ?_⟩
          rw [Char2Chowla.Part17a.prod_primes_dvd_iff S (fun P hP => hUpr P (hSA_U (hSSA hP)))]
          intro P hP
          exact (Char2Chowla.Part17a.dvd_iff_mult_pos (hUpr P (hSA_U (hSSA hP))) A.2.1.ne_zero).mpr
            (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Finset.mem_filter.mp (hSSA hP)).1)
  calc (1 / (2 : ℝ) ^ a) * ∑ A : Char2Chowla.Part16.MonicDeg a, eulerFacSq A.1
      ≤ (1 / (2 : ℝ) ^ a) * ∑ A : Char2Chowla.Part16.MonicDeg a,
          ∑ S ∈ U.powerset, if (∏ P ∈ S, P) ∣ A.1 then ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun A _ => hpt A)) (by positivity)
    _ = ∑ S ∈ U.powerset, (1 / (2 : ℝ) ^ a) * ((Char2Chowla.Part17a.dvdFinset a (∏ P ∈ S, P)).card : ℝ) *
          ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(P.natDegree : ℤ))) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        unfold Char2Chowla.Part17a.dvdFinset; ring
    _ ≤ ∑ S ∈ U.powerset, ∏ P ∈ S, (3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))) := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        have hSU := Finset.mem_powerset.mp hS
        have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
        have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
          Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
        rw [Char2Chowla.Part17a.card_monicDeg_dvd a (∏ P ∈ S, P) hDmon]
        by_cases hle : (∏ P ∈ S, P).natDegree ≤ a
        · rw [ite_eq_left hle]; push_cast
          have hfac : (1 / (2 : ℝ) ^ a) * (2 : ℝ) ^ (a - (∏ P ∈ S, P).natDegree) =
              ∏ P ∈ S, (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by
            simp_rw [_root_.zpow_neg, zpow_natCast]
            rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hDdeg,
              show (2 : ℝ) ^ a = (2 : ℝ) ^ (a - (∏ P ∈ S, P).natDegree) * (2 : ℝ) ^ (∏ P ∈ S, P).natDegree by
                rw [← pow_add, Nat.sub_add_cancel hle]]
            field_simp
          rw [hfac, ← Finset.prod_mul_distrib]
          refine le_of_eq (Finset.prod_congr rfl (fun P _ => ?_))
          rw [show -(2 * (P.natDegree : ℤ)) = -((2 * P.natDegree : ℕ) : ℤ) by push_cast; ring]
          simp_rw [_root_.zpow_neg, zpow_natCast]
          rw [show (2 : ℝ) ^ (2 * P.natDegree) = (2 : ℝ) ^ P.natDegree * (2 : ℝ) ^ P.natDegree by
            rw [← pow_add, two_mul]]; ring
        · rw [ite_eq_right hle, Nat.cast_zero, mul_zero, zero_mul]
          exact Finset.prod_nonneg (fun _ _ => by positivity)
    _ = ∏ P ∈ U, (1 + 3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))) := (Finset.prod_one_add U).symm
    _ ≤ Real.exp (∑ P ∈ U, 3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by
          have := Real.add_one_le_exp (3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))); linarith)
    _ ≤ Real.exp (3 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hpart : U = (Finset.Icc 2 a).biUnion (fun k => Char2Chowla.Part17a.monicIrredFinset k) := by
          ext P; simp only [U, Finset.mem_filter, Char2Chowla.Part17a.mem_smoothPrimes,
            Finset.mem_biUnion, Finset.mem_Icc, Char2Chowla.Part17a.mem_monicIrredFinset]
          exact ⟨fun ⟨⟨hIrr, hle⟩, h2⟩ => ⟨P.natDegree, ⟨h2, hle⟩, hIrr, rfl⟩,
            fun ⟨k, ⟨h2, ha⟩, hIrr, hdeg⟩ => ⟨⟨hIrr, hdeg ▸ ha⟩, hdeg ▸ h2⟩⟩
        rw [hpart, Finset.sum_biUnion]
        · calc ∑ k ∈ Finset.Icc 2 a, ∑ P ∈ Char2Chowla.Part17a.monicIrredFinset k,
                3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))
              ≤ ∑ k ∈ Finset.Icc 2 a, 3 * (1 / 2 : ℝ) ^ k := by
                refine Finset.sum_le_sum (fun k hk => ?_)
                have hk2 := (Finset.mem_Icc.mp hk).1
                have hcongr : (∑ P ∈ Char2Chowla.Part17a.monicIrredFinset k, 3 * (2 : ℝ) ^ (-(2 * P.natDegree : ℤ))) =
                    (Char2Chowla.Part17a.I2 k : ℝ) * (3 * (2 : ℝ) ^ (-(2 * k : ℤ))) := by
                  rw [Finset.sum_congr rfl (fun P hP => by rw [(Char2Chowla.Part17a.mem_monicIrredFinset.mp hP).2]),
                    Finset.sum_const, nsmul_eq_mul]; rfl
                rw [hcongr]
                have hI2 : (Char2Chowla.Part17a.I2 k : ℝ) ≤ (2 : ℝ) ^ k := by
                  have hup := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ k)
                  rw [Real.rpow_natCast] at hup
                  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
                  nlinarith [show (0 : ℝ) ≤ (Char2Chowla.Part17a.I2 k : ℝ) by positivity]
                calc (Char2Chowla.Part17a.I2 k : ℝ) * (3 * (2 : ℝ) ^ (-(2 * k : ℤ)))
                    ≤ (2 : ℝ) ^ k * (3 * (2 : ℝ) ^ (-(2 * k : ℤ))) := mul_le_mul_of_nonneg_right hI2 (by positivity)
                  _ = 3 * (1 / 2 : ℝ) ^ k := by
                      rw [show (-(2 * k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; rfl,
                        _root_.zpow_neg, zpow_natCast, one_div, inv_pow,
                        show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← pow_add, two_mul]]
                      field_simp
            _ ≤ 3 / 2 := by
                rw [← Finset.mul_sum]
                have hgeom : (∑ k ∈ Finset.Icc 2 a, (1 / 2 : ℝ) ^ k) ≤ 1 / 2 := by
                  by_cases ha2 : 2 ≤ a
                  · have hshift : (∑ k ∈ Finset.Icc 2 a, (1 / 2 : ℝ) ^ k) =
                        (1 / 4 : ℝ) * ∑ j ∈ Finset.range (a - 1), (1 / 2 : ℝ) ^ j := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_bij (fun k _ => k - 2)
                        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
                        (fun k₁ hk₁ k₂ hk₂ h => by
                          have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
                        (fun j hj => ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                        (fun k hk => by
                          rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_add,
                            Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1])
                    rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a - 1) := by positivity
                    have hrew : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (a - 1) - 1) / (1 / 2 - 1)) =
                        1 / 2 - 1 / 2 * (1 / 2 : ℝ) ^ (a - 1) := by ring
                    rw [hrew]; linarith
                  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
                linarith
        · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
          exact hij ((Char2Chowla.Part17a.mem_monicIrredFinset.mp hi).2.symm.trans
            (Char2Chowla.Part17a.mem_monicIrredFinset.mp hj).2)

private theorem one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem prod_le_prod_subset_real {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ i ∈ t, (1 : ℝ) ≤ f i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : (1 : ℝ) ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real _ f (fun i hi => hf i (Finset.sdiff_subset hi))
  have h2 : (0 : ℝ) ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => by linarith [hf i (hst hi)])
  nlinarith

private theorem eulerFacSq_mul_le {A B : (ZMod 2)[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    eulerFacSq (A * B) ≤ eulerFacSq A * eulerFacSq B := by
  set SA := (Char2Chowla.Part17a.irredSupp A).filter (fun P => 2 ≤ P.natDegree)
  set SB := (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree)
  have hsub : (Char2Chowla.Part17a.irredSupp (A * B)).filter (fun P => 2 ≤ P.natDegree) ⊆ SA ∪ SB := by
    intro P hP
    have hm := Finset.mem_filter.mp hP; have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1
    have hPAB : P ∣ A * B := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr (mul_ne_zero hA hB)).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hm.1)
    rcases hPr.dvd_or_dvd hPAB with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA).mp h1)), hm.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mp h2)), hm.2⟩)
  have h1ge : ∀ P : (ZMod 2)[X], (1 : ℝ) ≤ 1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)) := fun P => by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by positivity
    linarith
  have hprod : (∏ P ∈ (Char2Chowla.Part17a.irredSupp (A * B)).filter (fun P => 2 ≤ P.natDegree),
      (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      (∏ P ∈ SA, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) *
      (∏ P ∈ SB, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) := by
    calc _ ≤ ∏ P ∈ SA ∪ SB, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
          prod_le_prod_subset_real hsub _ (fun P _ => h1ge P)
      _ ≤ _ := by
          rw [← Finset.prod_union_inter]
          have hge1 : (1 : ℝ) ≤ ∏ P ∈ SA ∩ SB, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
            one_le_prod_real _ _ (fun P _ => h1ge P)
          have hnn : (0 : ℝ) ≤ ∏ P ∈ SA ∪ SB, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
            Finset.prod_nonneg (fun _ _ => by positivity)
          nlinarith
  unfold eulerFacSq; rw [← mul_pow]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) hprod 2

private theorem eulerFacSq_dvd_le {A B : (ZMod 2)[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hdvd : A ∣ B) :
    eulerFacSq A ≤ eulerFacSq B := by
  have hsub : (Char2Chowla.Part17a.irredSupp A).filter (fun P => 2 ≤ P.natDegree) ⊆
      (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree) := fun P hP => by
    have hm := Finset.mem_filter.mp hP; have hPr := Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1
    have hPA := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hA).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hm.1)
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mp (dvd_trans hPA hdvd))), hm.2⟩
  unfold eulerFacSq
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity))
    (prod_le_prod_subset_real hsub _ (fun P _ => by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) := by positivity
      linarith)) 2

/-- Fiber cardinality set for Regime 2 counting. -/
noncomputable def regime2Fiber (v₁ v₂ : (ZMod 2)[X]) (d Bcap : ℕ) (G A1' A2' : (ZMod 2)[X]) :
    Finset (Char2Chowla.Part16.MonicDeg d) :=
  (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
    ∃ P₁ P₂ : (ZMod 2)[X], F₁.1 + v₁ = G * A1' * P₁ ∧ F₁.1 + v₂ = G * A2' * P₂ ∧
      Irreducible P₁ ∧ d - Bcap ≤ P₁.natDegree ∧ Irreducible P₂ ∧ d - Bcap ≤ P₂.natDegree)

private theorem regime2_fiber_bound {v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (_hv2 : v₂.natDegree < d) (hcap : 2 * Bcap + 12 ≤ d)
    {G : (ZMod 2)[X]} (hG0 : G ≠ 0) (hGΔ : G ∣ v₁ + v₂)
    {a₁ a₂ : ℕ} (ha₁ : a₁ ≤ Bcap) (ha₂ : a₂ ≤ Bcap)
    (A1' : Char2Chowla.Part16.MonicDeg a₁) (A2' : Char2Chowla.Part16.MonicDeg a₂)
    (hcpr : IsCoprime A1'.1 A2'.1) :
    ((regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ) ≤
      (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ (v₁ + v₂).natDegree * 64 *
        eulerFacSq A1'.1 * eulerFacSq A2'.1 * eulerFacSq (v₁ + v₂) /
        (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  set Δ := v₁ + v₂
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  have hGm := Char2Chowla.Part17a.monic_of_ne_zero hG0
  by_cases hemp : (regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).Nonempty
  · obtain ⟨F₀, hF₀⟩ := hemp
    obtain ⟨P₁₀, P₂₀, hE1, hE2, hI1₀, hd1₀, _, _⟩ := (Finset.mem_filter.mp hF₀).2
    have hdegM1 : (F₀.1 + v₁).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₀.2.2]; exact hv1), F₀.2.2]
    have hP1₀_deg : P₁₀.natDegree = d - G.natDegree - a₁ := by
      have h1 : (G * A1'.1 * P₁₀).natDegree = d := hE1 ▸ hdegM1
      rw [Polynomial.natDegree_mul (hGm.mul A1'.2.1).ne_zero hI1₀.ne_zero,
        Polynomial.natDegree_mul hGm.ne_zero A1'.2.1.ne_zero, A1'.2.2] at h1; omega
    have hGa1 : G.natDegree + a₁ ≤ Bcap := by omega
    set N := d - G.natDegree - a₁ - a₂; set z := (d - 2 * Bcap) / 2
    have hz4 : 4 ≤ z := by omega
    have hzN : 2 * z ≤ N := by omega
    have hlin_sum : A1'.1 * P₁₀ + A2'.1 * P₂₀ = Δ /ₘ G := by
      have hmul : G * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = Δ := by
        calc G * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = (G * A1'.1 * P₁₀) + (G * A2'.1 * P₂₀) := by ring
          _ = (F₀.1 + v₁) + (F₀.1 + v₂) := by rw [← hE1, ← hE2]
          _ = Δ := by
            dsimp only [Δ]
            calc F₀.1 + v₁ + (F₀.1 + v₂) = (F₀.1 + F₀.1) + (v₁ + v₂) := by ring
              _ = v₁ + v₂ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
      have hdiv := Polynomial.modByMonic_add_div Δ G
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add] at hdiv
      exact mul_left_cancel₀ hGm.ne_zero (hmul.trans hdiv.symm)
    have hΔG0 : Δ /ₘ G ≠ 0 := fun h0 => by
      have hdiv := Polynomial.modByMonic_add_div Δ G
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add, h0, mul_zero] at hdiv
      exact hΔ0 hdiv.symm
    have hB0 : A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀) ≠ 0 := by
      rw [hlin_sum]; exact mul_ne_zero (mul_ne_zero A1'.2.1.ne_zero A2'.2.1.ne_zero) hΔG0
    have hex_t : ∀ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1,
        ∃ t : Polynomial.degreeLT (ZMod 2) N,
          F₁.1 + v₁ = G * A1'.1 * (A2'.1 * t.1 + P₁₀) ∧
          Irreducible (A2'.1 * t.1 + P₁₀) ∧ z < (A2'.1 * t.1 + P₁₀).natDegree ∧
          Irreducible (A1'.1 * t.1 + P₂₀) ∧ z < (A1'.1 * t.1 + P₂₀).natDegree := by
      intro F₁ hF₁
      obtain ⟨P₁, P₂, h1, h2, hI1, hd1, hI2, hd2⟩ := (Finset.mem_filter.mp hF₁).2
      have hdiff : A1'.1 * (P₁ + P₁₀) = A2'.1 * (P₂ + P₂₀) := by
        apply mul_left_cancel₀ hGm.ne_zero
        calc G * (A1'.1 * (P₁ + P₁₀)) = (F₁.1 + v₁) + (F₀.1 + v₁) := by rw [h1, hE1]; ring
          _ = F₁.1 + F₀.1 + (v₁ + v₁) := by ring
          _ = F₁.1 + F₀.1 + (v₂ + v₂) := by
              rw [Char2Chowla.Part17d.add_self_eq_zero_poly, Char2Chowla.Part17d.add_self_eq_zero_poly]
          _ = (F₁.1 + v₂) + (F₀.1 + v₂) := by ring
          _ = G * (A2'.1 * (P₂ + P₂₀)) := by rw [h2, hE2]; ring
      obtain ⟨t, ht⟩ := hcpr.symm.dvd_of_dvd_mul_left ⟨P₂ + P₂₀, hdiff⟩
      have ht_mem : t ∈ Polynomial.degreeLT (ZMod 2) N := by
        rw [Polynomial.mem_degreeLT]
        by_cases ht0 : t = 0
        · rw [ht0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hP1m := Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero
          have hP1₀m := Char2Chowla.Part17a.monic_of_ne_zero hI1₀.ne_zero
          have hP1deg : P₁.natDegree = d - G.natDegree - a₁ := by
            have hdm : (F₁.1 + v₁).natDegree = d := by
              rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv1), F₁.2.2]
            have h1' : (G * A1'.1 * P₁).natDegree = d := h1 ▸ hdm
            rw [Polynomial.natDegree_mul (hGm.mul A1'.2.1).ne_zero hP1m.ne_zero,
              Polynomial.natDegree_mul hGm.ne_zero A1'.2.1.ne_zero, A1'.2.2] at h1'; omega
          have hlt_add : (P₁ + P₁₀).natDegree < d - G.natDegree - a₁ := by
            rw [Polynomial.natDegree_lt_iff_degree_lt (fun h0 =>
              mul_ne_zero A2'.2.1.ne_zero ht0 (ht.symm.trans h0)), Polynomial.degree_lt_iff_coeff_zero]
            intro k hk; rw [Polynomial.coeff_add]
            by_cases hkeq : k = d - G.natDegree - a₁
            · subst hkeq; rw [← hP1deg, Polynomial.coeff_natDegree, hP1m.leadingCoeff,
                hP1deg, ← hP1₀_deg, Polynomial.coeff_natDegree, hP1₀m.leadingCoeff]; decide
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
          rw [ht, Polynomial.natDegree_mul A2'.2.1.ne_zero ht0, A2'.2.2] at hlt_add
          have htnat : t.natDegree < N := by omega
          rw [Polynomial.degree_eq_natDegree ht0]; exact WithBot.coe_lt_coe.mpr htnat
      have hP1_eq : A2'.1 * t + P₁₀ = P₁ := by
        rw [← ht, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      have hP2_eq : A1'.1 * t + P₂₀ = P₂ := by
        have hsum := mul_left_cancel₀ A2'.2.1.ne_zero (show A2'.1 * (P₂ + P₂₀) = A2'.1 * (A1'.1 * t) by
          rw [← hdiff, ht]; ring)
        rw [← hsum, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
      exact ⟨⟨t, ht_mem⟩, by rw [hP1_eq, h1], by rw [hP1_eq]; exact hI1, by rw [hP1_eq]; omega,
        by rw [hP2_eq]; exact hI2, by rw [hP2_eq]; omega⟩
    have hinj : (regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).card ≤
        ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
          (fun t => Irreducible (A2'.1 * t.1 + P₁₀) ∧ z < (A2'.1 * t.1 + P₁₀).natDegree ∧
            Irreducible (A1'.1 * t.1 + P₂₀) ∧ z < (A1'.1 * t.1 + P₂₀).natDegree)).card := by
      let f : Char2Chowla.Part16.MonicDeg d → Polynomial.degreeLT (ZMod 2) N :=
        fun F₁ => if h : F₁ ∈ regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1 then Classical.choose (hex_t F₁ h) else 0
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro F₁ hF₁
        have hm := Finset.mem_coe.mp hF₁
        have hf : f F₁ = Classical.choose (hex_t F₁ hm) := dite_eq_left hm
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [hf]; exact (Classical.choose_spec (hex_t F₁ hm)).2
      · intro F₁ hF₁ F₂ hF₂ heq
        have hm1 := Finset.mem_coe.mp hF₁; have hm2 := Finset.mem_coe.mp hF₂
        have h1 := (Classical.choose_spec (hex_t F₁ hm1)).1; have h2 := (Classical.choose_spec (hex_t F₂ hm2)).1
        have hfeq : Classical.choose (hex_t F₁ hm1) = Classical.choose (hex_t F₂ hm2) := by
          simpa [f, hm1, hm2] using heq
        rw [hfeq, ← h2] at h1; exact Subtype.ext (add_right_cancel h1)
    have hsieve := selberg_two_linear_sieve hz4 hzN hB0
    have heul_le : eulerFacSq (A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀)) ≤
        eulerFacSq A1'.1 * eulerFacSq A2'.1 * eulerFacSq Δ := by
      rw [hlin_sum]
      have hΔGdvd : Δ /ₘ G ∣ Δ := by
        have hdiv := Polynomial.modByMonic_add_div Δ G
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add] at hdiv
        exact ⟨G, by rw [mul_comm, hdiv]⟩
      calc eulerFacSq (A1'.1 * A2'.1 * (Δ /ₘ G))
          ≤ eulerFacSq (A1'.1 * A2'.1) * eulerFacSq (Δ /ₘ G) :=
            eulerFacSq_mul_le (mul_ne_zero A1'.2.1.ne_zero A2'.2.1.ne_zero) hΔG0
        _ ≤ (eulerFacSq A1'.1 * eulerFacSq A2'.1) * eulerFacSq Δ :=
            mul_le_mul (eulerFacSq_mul_le A1'.2.1.ne_zero A2'.2.1.ne_zero)
              (eulerFacSq_dvd_le hΔG0 hΔ0 hΔGdvd) (eulerFacSq_nonneg _) (mul_nonneg (eulerFacSq_nonneg _) (eulerFacSq_nonneg _))
    have h2N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [show z / 2 = (d - 2 * Bcap) / 4 by dsimp only [z]; omega] at hsieve
    calc ((regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ)
        ≤ _ := (by exact_mod_cast hinj : ((regime2Fiber v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ) ≤ _).trans hsieve
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          calc (2 : ℝ) ^ N * 64 * eulerFacSq (A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀))
              ≤ ((2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree) * 64 *
                (eulerFacSq A1'.1 * eulerFacSq A2'.1 * eulerFacSq Δ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h2N (by norm_num)) heul_le (eulerFacSq_nonneg _) (by positivity)
            _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; have _ := eulerFacSq_nonneg Δ
    positivity

private theorem one_le_sum_of_mem {α : Type*} {s : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s, 0 ≤ f x) {a : α} (ha : a ∈ s) (h1 : (1 : ℝ) ≤ f a) :
    (1 : ℝ) ≤ ∑ x ∈ s, f x :=
  h1.trans (Finset.single_le_sum hf ha)

private theorem regime2_bad_cover {v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (hv2 : v₂.natDegree < d) :
    let Δ := v₁ + v₂
    let DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter
      (fun G => G.1 ≠ 0 ∧ G.1 ∣ Δ)
    let Bad := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
      (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))
    (Bad.card : ℝ) ≤
      ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
        ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
          if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0 := by
  intro Δ DivΔ Bad
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  have hpt : ∀ F₁ ∈ Bad, (1 : ℝ) ≤
      ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
        ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
          if IsCoprime A1'.1 A2'.1 ∧ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1 then (1 : ℝ) else 0 := by
    intro F₁ hF₁
    have hF1' : (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree) := by
      simpa [Bad] using hF₁
    obtain ⟨⟨P₁, hP₁, hd1⟩, ⟨P₂, hP₂, hd2⟩⟩ := hF1'
    have hM1d : (F₁.1 + v₁).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv1), F₁.2.2]
    have hM2d : (F₁.1 + v₂).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv2), F₁.2.2]
    have hM10 : F₁.1 + v₁ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hM1d; omega
    have hM20 : F₁.1 + v₂ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hM2d; omega
    have hP1pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₁
    have hP2pr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP₂
    obtain ⟨A1, hA1⟩ := (Char2Chowla.Part17a.dvd_iff_mult_pos hP1pr hM10).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₁)
    obtain ⟨A2, hA2⟩ := (Char2Chowla.Part17a.dvd_iff_mult_pos hP2pr hM20).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP₂)
    have hA10 : A1 ≠ 0 := fun h0 => hM10 (by rw [hA1, h0, mul_zero])
    have hA20 : A2 ≠ 0 := fun h0 => hM20 (by rw [hA2, h0, mul_zero])
    set G := EuclideanDomain.gcd A1 A2
    have hG0 : G ≠ 0 := fun h0 => hA10 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hGA1 : G ∣ A1 := EuclideanDomain.gcd_dvd_left A1 A2
    have hGA2 : G ∣ A2 := EuclideanDomain.gcd_dvd_right A1 A2
    have hGΔ : G ∣ Δ := by
      have hsum : Δ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
        dsimp only [Δ]; linear_combination -F₁.1 * Char2Chowla.Part17d.two_eq_zero_poly
      rw [hsum]
      exact dvd_add (dvd_trans hGA1 ⟨P₁, by rw [hA1]; ring⟩) (dvd_trans hGA2 ⟨P₂, by rw [hA2]; ring⟩)
    have hGmem : G ∈ Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hG0]
      have hle : G.natDegree < Δ.natDegree + 1 := Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hGΔ hΔ0)
      exact WithBot.coe_lt_coe.mpr hle
    obtain ⟨A1', hA1'⟩ := hGA1; obtain ⟨A2', hA2'⟩ := hGA2
    have hA1'0 : A1' ≠ 0 := fun h0 => hA10 (by rw [hA1', h0, mul_zero])
    have hA2'0 : A2' ≠ 0 := fun h0 => hA20 (by rw [hA2', h0, mul_zero])
    have hA1'd : A1'.natDegree ≤ Bcap := le_trans (Polynomial.natDegree_le_of_dvd ⟨G, by rw [hA1']; ring⟩ hA10) (by
      have := congrArg Polynomial.natDegree hA1; rw [hM1d, Polynomial.natDegree_mul hP1pr.ne_zero hA10] at this; omega)
    have hA2'd : A2'.natDegree ≤ Bcap := le_trans (Polynomial.natDegree_le_of_dvd ⟨G, by rw [hA2']; ring⟩ hA20) (by
      have := congrArg Polynomial.natDegree hA2; rw [hM2d, Polynomial.natDegree_mul hP2pr.ne_zero hA20] at this; omega)
    have hcpr : IsCoprime A1' A2' := by
      refine ⟨EuclideanDomain.gcdA A1 A2, EuclideanDomain.gcdB A1 A2, mul_left_cancel₀ hG0 ?_⟩
      calc G * (EuclideanDomain.gcdA A1 A2 * A1' + EuclideanDomain.gcdB A1 A2 * A2')
          = A1 * EuclideanDomain.gcdA A1 A2 + A2 * EuclideanDomain.gcdB A1 A2 := by rw [hA1', hA2']; ring
        _ = G * 1 := by rw [mul_one]; exact (EuclideanDomain.gcd_eq_gcd_ab A1 A2).symm
    have hfib_mem : F₁ ∈ regime2Fiber v₁ v₂ d Bcap G A1' A2' := Finset.mem_filter.mpr
      ⟨Finset.mem_univ F₁, P₁, P₂, by rw [hA1, hA1']; ring, by rw [hA2, hA2']; ring,
        hP1pr.irreducible, hd1, hP2pr.irreducible, hd2⟩
    let term : ∀ (G0 : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1)) (b1 b2 : ℕ)
        (M1 : Char2Chowla.Part16.MonicDeg b1) (M2 : Char2Chowla.Part16.MonicDeg b2), ℝ :=
      fun G0 _ _ M1 M2 => if IsCoprime M1.1 M2.1 ∧ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G0.1 M1.1 M2.1 then 1 else 0
    have htnn : ∀ G0 b1 b2 M1 M2, 0 ≤ term G0 b1 b2 M1 M2 := fun _ _ _ _ _ => by
      dsimp only [term]; split_ifs <;> norm_num
    let G0 : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := ⟨G, hGmem⟩
    let M1 : Char2Chowla.Part16.MonicDeg A1'.natDegree := ⟨A1', Char2Chowla.Part17a.monic_of_ne_zero hA1'0, rfl⟩
    let M2 : Char2Chowla.Part16.MonicDeg A2'.natDegree := ⟨A2', Char2Chowla.Part17a.monic_of_ne_zero hA2'0, rfl⟩
    have h5 : (1 : ℝ) ≤ ∑ A2m : Char2Chowla.Part16.MonicDeg A2'.natDegree, term G0 A1'.natDegree A2'.natDegree M1 A2m :=
      one_le_sum_of_mem (fun _ _ => htnn _ _ _ _ _) (Finset.mem_univ M2) (by
        dsimp only [term, G0, M1, M2]; rw [ite_eq_left ⟨hcpr, hfib_mem⟩])
    have h4 : (1 : ℝ) ≤ ∑ A1m : Char2Chowla.Part16.MonicDeg A1'.natDegree,
        ∑ A2m : Char2Chowla.Part16.MonicDeg A2'.natDegree, term G0 A1'.natDegree A2'.natDegree A1m A2m :=
      one_le_sum_of_mem (fun _ _ => Finset.sum_nonneg (fun _ _ => htnn _ _ _ _ _)) (Finset.mem_univ M1) h5
    have h3 : (1 : ℝ) ≤ ∑ b2 ∈ Finset.range (Bcap + 1), ∑ A1m : Char2Chowla.Part16.MonicDeg A1'.natDegree,
        ∑ A2m : Char2Chowla.Part16.MonicDeg b2, term G0 A1'.natDegree b2 A1m A2m :=
      one_le_sum_of_mem (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => htnn _ _ _ _ _)))
        (Finset.mem_range.mpr (by omega)) h4
    have h2 : (1 : ℝ) ≤ ∑ b1 ∈ Finset.range (Bcap + 1), ∑ b2 ∈ Finset.range (Bcap + 1),
        ∑ A1m : Char2Chowla.Part16.MonicDeg b1, ∑ A2m : Char2Chowla.Part16.MonicDeg b2, term G0 b1 b2 A1m A2m :=
      one_le_sum_of_mem (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => htnn _ _ _ _ _)))) (Finset.mem_range.mpr (by omega)) h3
    exact one_le_sum_of_mem (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => htnn _ _ _ _ _)))))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ G0, hG0, hGΔ⟩) h2
  calc (Bad.card : ℝ) = ∑ _F₁ ∈ Bad, (1 : ℝ) := by simp
    _ ≤ ∑ F₁ ∈ Bad, ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
          ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
            if IsCoprime A1'.1 A2'.1 ∧ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1 then (1 : ℝ) else 0 :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ F₁ : Char2Chowla.Part16.MonicDeg d, ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
          ∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
            if IsCoprime A1'.1 A2'.1 ∧ F₁ ∈ regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1 then (1 : ℝ) else 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))))))
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun G _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a₁ _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a₂ _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun A1' _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun A2' _ => ?_)
        by_cases hc : IsCoprime A1'.1 A2'.1
        · simp only [hc, true_and, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext F₁; simp
        · simp [hc]

/-- **Regime 2 density bound (`regime2_density_bound`)**. -/
theorem regime2_density_bound {v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (hv2 : v₂.natDegree < d)
    (hcap : 2 * Bcap + 12 ≤ d) :
    let Δ := v₁ + v₂
    let CΔ : ℝ := 64 * Real.exp 3 *
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).card : ℝ) *
      (2 : ℝ) ^ Δ.natDegree * eulerFacSq Δ
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))).card : ℝ) /
      (2 : ℝ) ^ d ≤
      CΔ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  intro Δ CΔ
  set DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter
    (fun G => G.1 ≠ 0 ∧ G.1 ∣ Δ)
  have hcover := regime2_bad_cover hne hv1 hv2 (Bcap := Bcap)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
  have hDiv_card : (DivΔ.card : ℝ) ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hinner_a : ∀ G ∈ DivΔ, ∀ a₁ ∈ Finset.range (Bcap + 1), ∀ a₂ ∈ Finset.range (Bcap + 1),
      (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
      (2 : ℝ) ^ d * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
        (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) := by
    intro G hG a₁ ha₁ a₂ ha₂
    have ha1le : a₁ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
    have ha2le : a₂ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
    have hGm := Finset.mem_filter.mp hG
    set K := (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ Δ.natDegree * 64 * eulerFacSq Δ /
      (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2
    have hKnn : 0 ≤ K := by have _ := eulerFacSq_nonneg Δ; positivity
    have hsum2 : (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, ∑ A2' : Char2Chowla.Part16.MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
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
        exact (regime2_fiber_bound hne hv1 hv2 hcap hGm.2.1 hGm.2.2 ha1le ha2le A1' A2' hc).trans_eq
          (by dsimp only [K]; ring)
      · rw [ite_eq_right hc]; have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; positivity
    have hE1 : (∑ A1' : Char2Chowla.Part16.MonicDeg a₁, eulerFacSq A1'.1) ≤ (2 : ℝ) ^ a₁ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₁; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₁)] at h
    have hE2 : (∑ A2' : Char2Chowla.Part16.MonicDeg a₂, eulerFacSq A2'.1) ≤ (2 : ℝ) ^ a₂ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₂; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₂)] at h
    have h2eq : (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ a₁ * (2 : ℝ) ^ a₂ = (2 : ℝ) ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hexp3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by rw [← Real.exp_add]; congr 1; norm_num
    calc _ ≤ K * ((2 : ℝ) ^ a₁ * Real.exp (3 / 2)) * ((2 : ℝ) ^ a₂ * Real.exp (3 / 2)) :=
          hsum2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hKnn) hE2
            (Finset.sum_nonneg (fun _ _ => eulerFacSq_nonneg _)) (by positivity))
      _ = _ := by dsimp only [K]; rw [← hexp3, ← h2eq]; ring
  calc _ ≤ ∑ _G ∈ DivΔ, ∑ _a₁ ∈ Finset.range (Bcap + 1), ∑ _a₂ ∈ Finset.range (Bcap + 1),
          (2 : ℝ) ^ d * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) :=
        hcover.trans (Finset.sum_le_sum (fun G hG => Finset.sum_le_sum (fun a₁ ha₁ =>
          Finset.sum_le_sum (fun a₂ ha₂ => hinner_a G hG a₁ ha₁ a₂ ha₂))))
    _ = (DivΔ.card : ℝ) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ d * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).card : ℝ) *
          ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ d * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiv_card (sq_nonneg _))
          (by have _ := eulerFacSq_nonneg Δ; positivity)
    _ = CΔ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d := by
        dsimp only [CΔ]; ring

end Char2Chowla.Part24b2B2
