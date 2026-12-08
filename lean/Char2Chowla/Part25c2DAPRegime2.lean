/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c2CAPDensities

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c2D1: Uniform Regime 2 Density (Crown C3) & AP Regime 2 Density on `a₁ + S * G`

1. `eulerFacSq_one`, `eulerFacSq_of_dvd`, `eulerFacSq_mul_le`: multiplicative bounds on `eulerFacSq`.
2. `uniform_regime2_density_bound`: shift-uniform Regime 2 density on `MonicDeg d`
   `≤ 6912 * exp 3 * (log₂(d + 2) + 1)⁶ * (Bcap + 1)² / ((d - 2 Bcap) / 4 - 1)²`
   with **ZERO dependence on `deg(v₁ + v₂)`** (used in Crown Jewel C3).
3. `ap_regime2_sameS_density`: AP Regime 2 density on `a₁ + S * G` (`G ∈ MonicDeg dG`)
   with **ZERO `2^{deg S}` loss** (only `(eulerFacSq S)^5`).

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25c2D1

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24b2B1
open Char2Chowla.Part24b2B2
open Char2Chowla.Part25c2B
open Char2Chowla.Part25c2C
open scoped Classical

/-! ## §1. Multiplicative `eulerFacSq` Helpers & Shift-Uniform Regime 2 Density (Crown C3) -/

private theorem prod_one_add_le_of_subset {A B : Finset (ZMod 2)[X]} (hAB : A ⊆ B) :
    (∏ P ∈ A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      ∏ P ∈ B, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) := by
  rw [← Finset.prod_sdiff hAB]
  have h1 : (1 : ℝ) ≤ ∏ P ∈ B \ A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
    Finset.prod_induction _ (fun x : ℝ => (1 : ℝ) ≤ x)
      (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      (fun P _ => by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) by positivity])
  have hnn : (0 : ℝ) ≤ ∏ P ∈ A, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  nlinarith

theorem eulerFacSq_one : eulerFacSq (1 : (ZMod 2)[X]) = 1 := by
  have h1 : irredSupp (1 : (ZMod 2)[X]) = ∅ := by
    ext P; simp only [Finset.notMem_empty, iff_false]; intro hP
    have hPr := prime_of_mem_irredSupp hP
    exact hPr.not_dvd_one ((dvd_iff_mult_pos hPr one_ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
  unfold eulerFacSq; rw [h1]; simp

theorem eulerFacSq_of_dvd {X Y : (ZMod 2)[X]} (hX : X ≠ 0) (hY : Y ≠ 0) (hdvd : X ∣ Y) :
    eulerFacSq X ≤ eulerFacSq Y := by
  have hsub : (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ⊆
      (irredSupp Y).filter (fun P => 2 ≤ P.natDegree) := fun P hP => by
    have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSupp hm.1
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      ((dvd_iff_mult_pos hPr hY).mp (dvd_trans ((dvd_iff_mult_pos hPr hX).mpr
        (mult_pos_of_mem_irredSupp hm.1)) hdvd))), hm.2⟩
  unfold eulerFacSq
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) (prod_one_add_le_of_subset hsub) 2

theorem eulerFacSq_mul_le {X Y : (ZMod 2)[X]} (hX : X ≠ 0) (hY : Y ≠ 0) :
    eulerFacSq (X * Y) ≤ eulerFacSq X * eulerFacSq Y := by
  have hsub : (irredSupp (X * Y)).filter (fun P => 2 ≤ P.natDegree) ⊆
      (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ∪
      (irredSupp Y).filter (fun P => 2 ≤ P.natDegree) := fun P hP => by
    have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSupp hm.1
    rcases hPr.dvd_or_dvd ((dvd_iff_mult_pos hPr (mul_ne_zero hX hY)).mpr (mult_pos_of_mem_irredSupp hm.1)) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hX).mp h)), hm.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hY).mp h)), hm.2⟩)
  unfold eulerFacSq; rw [← mul_pow]
  refine pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => by positivity)) ?_ 2
  calc _ ≤ ∏ P ∈ (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ∪
          (irredSupp Y).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
        prod_one_add_le_of_subset hsub
    _ ≤ _ := by
        rw [← Finset.prod_union_inter]
        have h1 : (1 : ℝ) ≤ ∏ P ∈ (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ∩
            (irredSupp Y).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
          Finset.prod_induction _ (fun x : ℝ => (1 : ℝ) ≤ x)
            (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
            (fun P _ => by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(P.natDegree : ℤ)) by positivity])
        have hnn : (0 : ℝ) ≤ ∏ P ∈ (irredSupp X).filter (fun P => 2 ≤ P.natDegree) ∪
            (irredSupp Y).filter (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ))) :=
          Finset.prod_nonneg (fun _ _ => by positivity)
        nlinarith

private theorem uniform_regime2_cover {v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (hv2 : v₂.natDegree < d) :
    let Δ := v₁ + v₂
    let DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter
      (fun G => G.1 ≠ 0 ∧ G.1 ∣ Δ)
    ((Finset.univ : Finset (MonicDeg d)).filter (fun F₁ =>
        (∃ P₁ ∈ irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))).card ≤
      ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
        ∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂,
          if IsCoprime A1'.1 A2'.1 then (regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card else 0 := by
  intro Δ DivΔ
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  set Bad := (Finset.univ : Finset (MonicDeg d)).filter (fun F₁ =>
    (∃ P₁ ∈ irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
    (∃ P₂ ∈ irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))
  let fib : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) → (a₁ a₂ : ℕ) → MonicDeg a₁ → MonicDeg a₂ → Finset (MonicDeg d) :=
    fun G _ _ A1' A2' => if IsCoprime A1'.1 A2'.1 then regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1 else ∅
  have hcov : Bad ⊆ DivΔ.biUnion (fun G => (Finset.range (Bcap + 1)).biUnion (fun a₁ =>
      (Finset.range (Bcap + 1)).biUnion (fun a₂ => (Finset.univ : Finset (MonicDeg a₁)).biUnion (fun A1' =>
        (Finset.univ : Finset (MonicDeg a₂)).biUnion (fun A2' => fib G a₁ a₂ A1' A2'))))) := fun F₁ hF₁ => by
    obtain ⟨⟨P₁, hP1, hd1⟩, ⟨P₂, hP2, hd2⟩⟩ :
        (∃ P₁ ∈ irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree) := by
      simpa only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] using hF₁
    have hM1d : (F₁.1 + v₁).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv1), F₁.2.2]
    have hM2d : (F₁.1 + v₂).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv2), F₁.2.2]
    have hM10 : F₁.1 + v₁ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hM1d; omega
    have hM20 : F₁.1 + v₂ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at hM2d; omega
    have hPr1 := prime_of_mem_irredSupp hP1; have hPr2 := prime_of_mem_irredSupp hP2
    obtain ⟨A1, hA1⟩ := (dvd_iff_mult_pos hPr1 hM10).mpr (mult_pos_of_mem_irredSupp hP1)
    obtain ⟨A2, hA2⟩ := (dvd_iff_mult_pos hPr2 hM20).mpr (mult_pos_of_mem_irredSupp hP2)
    have hA10 : A1 ≠ 0 := fun h0 => hM10 (by rw [hA1, h0, mul_zero])
    have hA20 : A2 ≠ 0 := fun h0 => hM20 (by rw [hA2, h0, mul_zero])
    set G := EuclideanDomain.gcd A1 A2
    have hG0 : G ≠ 0 := fun h0 => hA10 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    obtain ⟨A1', hA1'⟩ := EuclideanDomain.gcd_dvd_left A1 A2
    obtain ⟨A2', hA2'⟩ := EuclideanDomain.gcd_dvd_right A1 A2
    have hA1'0 : A1' ≠ 0 := fun h0 => hA10 (by rw [hA1', h0, mul_zero])
    have hA2'0 : A2' ≠ 0 := fun h0 => hA20 (by rw [hA2', h0, mul_zero])
    have hGΔ : G ∣ Δ := by
      have hsum : Δ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
        dsimp only [Δ]; linear_combination -F₁.1 * Char2Chowla.Part17d.two_eq_zero_poly
      rw [hsum]; exact dvd_add (dvd_trans (EuclideanDomain.gcd_dvd_left A1 A2) ⟨P₁, by rw [hA1]; ring⟩)
        (dvd_trans (EuclideanDomain.gcd_dvd_right A1 A2) ⟨P₂, by rw [hA2]; ring⟩)
    have hGmem : G ∈ Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hG0]
      exact_mod_cast Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hGΔ hΔ0)
    have hA1'd : A1'.natDegree ≤ Bcap := le_trans (Polynomial.natDegree_le_of_dvd ⟨G, by rw [hA1']; ring⟩ hA10) (by
      have := congrArg Polynomial.natDegree hA1; rw [hM1d, Polynomial.natDegree_mul hPr1.ne_zero hA10] at this; omega)
    have hA2'd : A2'.natDegree ≤ Bcap := le_trans (Polynomial.natDegree_le_of_dvd ⟨G, by rw [hA2']; ring⟩ hA20) (by
      have := congrArg Polynomial.natDegree hA2; rw [hM2d, Polynomial.natDegree_mul hPr2.ne_zero hA20] at this; omega)
    have hcpr : IsCoprime A1' A2' := by
      have hGA1 : A1 = G * A1' := hA1'; have hGA2 : A2 = G * A2' := hA2'
      refine ⟨EuclideanDomain.gcdA A1 A2, EuclideanDomain.gcdB A1 A2, mul_left_cancel₀ hG0 ?_⟩
      calc G * (EuclideanDomain.gcdA A1 A2 * A1' + EuclideanDomain.gcdB A1 A2 * A2')
          = (G * A1') * EuclideanDomain.gcdA A1 A2 + (G * A2') * EuclideanDomain.gcdB A1 A2 := by ring
        _ = A1 * EuclideanDomain.gcdA A1 A2 + A2 * EuclideanDomain.gcdB A1 A2 := by rw [← hGA1, ← hGA2]
        _ = G * 1 := by rw [mul_one]; exact (EuclideanDomain.gcd_eq_gcd_ab A1 A2).symm
    refine Finset.mem_biUnion.mpr ⟨⟨G, hGmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG0, hGΔ⟩,
      Finset.mem_biUnion.mpr ⟨A1'.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨A2'.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨⟨A1', monic_of_ne_zero hA1'0, rfl⟩, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨⟨A2', monic_of_ne_zero hA2'0, rfl⟩, Finset.mem_univ _, ?_⟩⟩⟩⟩⟩
    dsimp only [fib]; rw [ite_eq_left hcpr]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ F₁, P₁, P₂, by rw [hA1, hA1']; ring,
      by rw [hA2, hA2']; ring, hPr1.irreducible, hd1, hPr2.irreducible, hd2⟩
  refine ((Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))))))))).trans_eq ?_
  refine Finset.sum_congr rfl (fun G _ => Finset.sum_congr rfl (fun a₁ _ => Finset.sum_congr rfl (fun a₂ _ =>
    Finset.sum_congr rfl (fun A1' _ => Finset.sum_congr rfl (fun A2' _ => by
      dsimp only [fib]; split_ifs <;> simp)))))

/-- **Shift-Uniform Regime 2 Density (Crown Jewel C3)**: for ANY distinct shifts `v₁ ≠ v₂`
with `deg v₁, deg v₂ < d` and `2 * Bcap + 12 ≤ d`, the Regime 2 density is bounded by
`6912 * exp 3 * (Nat.log 2 (d + 2) + 1)⁶ * (Bcap + 1)² / ((d - 2 * Bcap) / 4 - 1)²`
with **ZERO dependence on `deg(v₁ + v₂)`**! -/
theorem uniform_regime2_density_bound {v₁ v₂ : (ZMod 2)[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (hv2 : v₂.natDegree < d)
    (hcap : 2 * Bcap + 12 ≤ d) :
    (((Finset.univ : Finset (MonicDeg d)).filter (fun F₁ =>
        (∃ P₁ ∈ irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ d ≤
      6912 * Real.exp 3 * ((Nat.log 2 (d + 2) + 1 : ℕ) : ℝ) ^ 6 *
        ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  set Δ := v₁ + v₂
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  have hΔdeg : Δ.natDegree < d := (Polynomial.natDegree_add_le v₁ v₂).trans_lt (max_lt hv1 hv2)
  set DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter
    (fun G => G.1 ≠ 0 ∧ G.1 ∣ Δ)
  have hcovR := (Nat.cast_le (α := ℝ)).mpr (uniform_regime2_cover hne hv1 hv2 (Bcap := Bcap))
  push_cast at hcovR
  have hinner : ∀ G ∈ DivΔ, ∀ a₁ ∈ Finset.range (Bcap + 1), ∀ a₂ ∈ Finset.range (Bcap + 1),
      (∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
      (2 : ℝ) ^ d * ((2 : ℝ) ^ (-(G.1.natDegree : ℤ)) * 64 * Real.exp 3 * eulerFacSq Δ /
        (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) := by
    intro G hG a₁ ha₁ a₂ ha₂
    have ha1le : a₁ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
    have ha2le : a₂ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
    have hGm := (Finset.mem_filter.mp hG).2
    set K := (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ (-(G.1.natDegree : ℤ)) * 64 * eulerFacSq Δ /
      (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2
    have hKnn : 0 ≤ K := by have _ := eulerFacSq_nonneg Δ; positivity
    have hsum2 : (∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂,
        if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
        K * (∑ A1' : MonicDeg a₁, eulerFacSq A1'.1) * (∑ A2' : MonicDeg a₂, eulerFacSq A2'.1) := by
      have hrew : K * (∑ A1' : MonicDeg a₁, eulerFacSq A1'.1) * (∑ A2' : MonicDeg a₂, eulerFacSq A2'.1) =
          ∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂, K * eulerFacSq A1'.1 * eulerFacSq A2'.1 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrew]; refine Finset.sum_le_sum (fun A1' _ => Finset.sum_le_sum (fun A2' _ => ?_))
      by_cases hc : IsCoprime A1'.1 A2'.1
      · rw [ite_eq_left hc]
        have hfib := ap_regime2_large_j0_fiber (dG := d) (Bcap := Bcap) (c₁ := v₁) (c₂ := v₂)
          (S₁ := 1) (S₂ := 1) (G₀ := G.1) Polynomial.monic_one Polynomial.monic_one
          (by simpa using hv1) (by simpa using hv2) (by simpa [Δ] using hΔ0) hcap
          (monic_of_ne_zero hGm.1) (by simpa [Δ] using hGm.2) ha1le ha2le A1' A2' (by simpa using hc)
        have hfeq : (regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1) =
            (Finset.univ : Finset (MonicDeg d)).filter (fun F₁ =>
              ∃ P₁ P₂ : (ZMod 2)[X], v₁ + 1 * F₁.1 = G.1 * A1'.1 * P₁ ∧ v₂ + 1 * F₁.1 = G.1 * A2'.1 * P₂ ∧
                Irreducible P₁ ∧ d + (1 : (ZMod 2)[X]).natDegree - Bcap ≤ P₁.natDegree ∧
                Irreducible P₂ ∧ d + (1 : (ZMod 2)[X]).natDegree - Bcap ≤ P₂.natDegree) := by
          ext F₁; unfold regime2Fiber; simp [add_comm]
        rw [hfeq]; refine hfib.trans_eq ?_; simp only [one_mul, K, Δ]; ring
      · rw [ite_eq_right hc]; have _ := eulerFacSq_nonneg A1'.1; have _ := eulerFacSq_nonneg A2'.1; positivity
    have hE1 : (∑ A1' : MonicDeg a₁, eulerFacSq A1'.1) ≤ (2 : ℝ) ^ a₁ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₁; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₁)] at h
    have hE2 : (∑ A2' : MonicDeg a₂, eulerFacSq A2'.1) ≤ (2 : ℝ) ^ a₂ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a₂; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a₂)] at h
    have h2eq : (2 : ℝ) ^ (d - a₁ - a₂) * (2 : ℝ) ^ a₁ * (2 : ℝ) ^ a₂ = (2 : ℝ) ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hexp3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by rw [← Real.exp_add]; congr 1; norm_num
    calc _ ≤ K * ((2 : ℝ) ^ a₁ * Real.exp (3 / 2)) * ((2 : ℝ) ^ a₂ * Real.exp (3 / 2)) :=
          hsum2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hKnn) hE2
            (Finset.sum_nonneg (fun _ _ => eulerFacSq_nonneg _)) (by positivity))
      _ = _ := by dsimp only [K]; rw [← hexp3, ← h2eq]; ring
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
  have hlog_mono : ((Nat.log 2 (Δ.natDegree + 2) + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 (d + 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
  have hphi_le : phiRatioInv Δ ≤ 12 * ((Nat.log 2 (d + 2) + 1 : ℕ) : ℝ) ^ 2 :=
    (phiRatioInv_le hΔ0).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_mono 2) (by norm_num))
  have heul_le : eulerFacSq Δ ≤ 9 * ((Nat.log 2 (d + 2) + 1 : ℕ) : ℝ) ^ 4 :=
    (eulerFacSq_le_log hΔ0).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hlog_mono 4) (by norm_num))
  have hDiv_sum : (∑ G ∈ DivΔ, (2 : ℝ) ^ (-(G.1.natDegree : ℤ))) ≤ phiRatioInv Δ :=
    sum_divisors_two_pow_neg_le hΔ0
  have hcovR' : (((Finset.univ : Finset (MonicDeg d)).filter (fun F₁ =>
        (∃ P₁ ∈ irredSupp (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))).card : ℝ) ≤
      ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
        ∑ A1' : MonicDeg a₁, ∑ A2' : MonicDeg a₂,
          if IsCoprime A1'.1 A2'.1 then ((regime2Fiber v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0 := by
    refine hcovR.trans_eq (Finset.sum_congr rfl (fun G _ => Finset.sum_congr rfl (fun a₁ _ =>
      Finset.sum_congr rfl (fun a₂ _ => Finset.sum_congr rfl (fun A1' _ => Finset.sum_congr rfl (fun A2' _ => by
        split_ifs <;> rfl))))))
  calc _ ≤ ∑ G ∈ DivΔ, ∑ _a₁ ∈ Finset.range (Bcap + 1), ∑ _a₂ ∈ Finset.range (Bcap + 1),
          (2 : ℝ) ^ d * ((2 : ℝ) ^ (-(G.1.natDegree : ℤ)) * 64 * Real.exp 3 * eulerFacSq Δ /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) :=
        hcovR'.trans (Finset.sum_le_sum (fun G hG => Finset.sum_le_sum (fun a₁ ha₁ =>
          Finset.sum_le_sum (fun a₂ ha₂ => hinner G hG a₁ ha₁ a₂ ha₂))))
    _ = (∑ G ∈ DivΔ, (2 : ℝ) ^ (-(G.1.natDegree : ℤ))) *
          (64 * Real.exp 3 * eulerFacSq Δ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d) := by
        simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun G _ => by ring)
    _ ≤ phiRatioInv Δ * (64 * Real.exp 3 * eulerFacSq Δ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 /
          (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d) :=
        mul_le_mul_of_nonneg_right hDiv_sum (by have _ := eulerFacSq_nonneg Δ; positivity)
    _ ≤ (12 * ((Nat.log 2 (d + 2) + 1 : ℕ) : ℝ) ^ 2) *
          (64 * Real.exp 3 * (9 * ((Nat.log 2 (d + 2) + 1 : ℕ) : ℝ) ^ 4) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 /
            (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ d) := by
        refine mul_le_mul hphi_le ?_ (by have _ := eulerFacSq_nonneg Δ; positivity) (by positivity)
        refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (sq_nonneg _)) (by positivity)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heul_le (by positivity)) (sq_nonneg _)
    _ = _ := by ring

/-! ## §2. AP Regime 2 Density on `a₁ + S * G` (Zero `2^{deg S}` Loss) -/

private theorem gcd_S_dvd_g1_mul_g2 {S a₁ v₁ v₂ G M₁ M₂ G₀ B₁ B₂ : (ZMod 2)[X]}
    (hSm : S.Monic) (hM10 : M₁ ≠ 0) (hM20 : M₂ ≠ 0) (_hG00 : G₀ ≠ 0)
    (hB1 : M₁ = G₀ * B₁) (hB2 : M₂ = G₀ * B₂)
    (h1 : M₁ ∣ (a₁ + v₁ + S * G)) (h2 : M₂ ∣ (a₁ + v₂ + S * G)) :
    EuclideanDomain.gcd S (G₀ * B₁ * B₂) ∣
      EuclideanDomain.gcd (a₁ + v₁) S * EuclideanDomain.gcd (a₁ + v₂) S := by
  set g₁ := EuclideanDomain.gcd (a₁ + v₁) S
  set g₂ := EuclideanDomain.gcd (a₁ + v₂) S
  set D := EuclideanDomain.gcd S (G₀ * B₁ * B₂)
  have hD0 : D ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  have hg10 : g₁ ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hg20 : g₂ ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hDS : D ∣ S := EuclideanDomain.gcd_dvd_left _ _
  have hDM : D ∣ M₁ * M₂ := dvd_trans (EuclideanDomain.gcd_dvd_right _ _) ⟨G₀, by rw [hB1, hB2]; ring⟩
  rw [eq_prod_irredSupp hD0]
  have hpr : ∀ P ∈ irredSupp D, Prime P := fun _ hP => prime_of_mem_irredSupp hP
  have hprod_dvd : ∀ s : Finset (ZMod 2)[X], (∀ P ∈ s, P ∣ D → P ^ mult D P ∣ g₁ * g₂) →
      (∀ P ∈ s, Prime P) → (∀ P ∈ s, P ∣ D) → (∏ P ∈ s, P ^ mult D P) ∣ g₁ * g₂ := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _ _ _; simp
    | insert P t hPt ih =>
      intro hall hprs hds; rw [Finset.prod_insert hPt]
      have hPpr := hprs P (Finset.mem_insert_self _ _)
      have hPcop : IsCoprime (P ^ mult D P) (∏ Q ∈ t, Q ^ mult D Q) :=
        IsCoprime.prod_right (fun Q hQt =>
          (hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => hPt (prime_dvd_prime_eq hPpr
            (hprs Q (Finset.mem_insert_of_mem hQt)) hd ▸ hQt))).pow)
      exact hPcop.mul_dvd (hall P (Finset.mem_insert_self _ _) (hds P (Finset.mem_insert_self _ _)))
        (ih (fun Q hQ => hall Q (Finset.mem_insert_of_mem hQ))
          (fun Q hQ => hprs Q (Finset.mem_insert_of_mem hQ))
          (fun Q hQ => hds Q (Finset.mem_insert_of_mem hQ)))
  refine hprod_dvd (irredSupp D) (fun P hP _ => ?_) hpr (fun P hP =>
    (dvd_iff_mult_pos (hpr P hP) hD0).mpr (mult_pos_of_mem_irredSupp hP))
  have hPpr := hpr P hP
  rw [pow_dvd_iff_mult_le hPpr (mul_ne_zero hg10 hg20), mult_mul hg10 hg20]
  have he : mult D P ≤ mult S P := (pow_dvd_iff_mult_le hPpr hSm.ne_zero _).mp
    (dvd_trans ((pow_dvd_iff_mult_le hPpr hD0 _).mpr le_rfl) hDS)
  by_cases hfull : mult S P ≤ mult g₁ P ∨ mult S P ≤ mult g₂ P
  · omega
  · push Not at hfull
    have hle_m : ∀ (c M : (ZMod 2)[X]), M ≠ 0 → M ∣ (c + S * G) →
        mult (EuclideanDomain.gcd c S) P < mult S P → mult M P ≤ mult (EuclideanDomain.gcd c S) P := by
      intro c M hM0 hMlt hlt; by_contra hgt; push Not at hgt
      set k := mult (EuclideanDomain.gcd c S) P + 1
      have hkS : P ^ k ∣ S := (pow_dvd_iff_mult_le hPpr hSm.ne_zero k).mpr (by omega)
      have hkM : P ^ k ∣ M := (pow_dvd_iff_mult_le hPpr hM0 k).mpr (by omega)
      have hkc : P ^ k ∣ c := by
        have hsum : c = (c + S * G) + S * G := by linear_combination -S * G * Char2Chowla.Part17d.two_eq_zero_poly
        rw [hsum]; exact dvd_add (dvd_trans hkM hMlt) (dvd_mul_of_dvd_left hkS G)
      have hkg := EuclideanDomain.dvd_gcd hkc hkS
      have hle' := (pow_dvd_iff_mult_le hPpr (fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2) k).mp hkg
      omega
    have hm1 : mult M₁ P ≤ mult g₁ P := hle_m (a₁ + v₁) M₁ hM10 h1 hfull.1
    have hm2 : mult M₂ P ≤ mult g₂ P := hle_m (a₁ + v₂) M₂ hM20 h2 hfull.2
    have hdm : mult D P ≤ mult M₁ P + mult M₂ P := by
      rw [← mult_mul hM10 hM20]
      exact (pow_dvd_iff_mult_le hPpr (mul_ne_zero hM10 hM20) _).mp
        (dvd_trans ((pow_dvd_iff_mult_le hPpr hD0 _).mpr le_rfl) hDM)
    omega

private theorem ap_regime2_sameS_exist_u {dG Bcap a1 a2 : ℕ} {S a₁ v₁ v₂ G₀ B₁ B₂ D S₀ P₁₀ P₂₀ : (ZMod 2)[X]}
    (hSm : S.Monic) (hG0m : G₀.Monic) (hB1m : B₁.Monic) (hB2m : B₂.Monic)
    (hDm : D.Monic) (hS0m : S₀.Monic) (hSD : S = D * S₀)
    (hD_eq : D = EuclideanDomain.gcd S (G₀ * B₁ * B₂))
    (hcprB : IsCoprime B₁ B₂)
    {A1 : MonicDeg a1} {A2 : MonicDeg a2}
    (hMB1 : EuclideanDomain.gcd (a₁ + v₁) S * A1.1 = G₀ * B₁)
    (hMB2 : EuclideanDomain.gcd (a₁ + v₂) S * A2.1 = G₀ * B₂)
    (hDdeg : D.natDegree ≤ (EuclideanDomain.gcd (a₁ + v₁) S).natDegree + (EuclideanDomain.gcd (a₁ + v₂) S).natDegree)
    {G₁ G : MonicDeg dG} {P₁ P₂ : (ZMod 2)[X]}
    (hE1 : a₁ + v₁ + S * G₁.1 = (G₀ * B₁) * P₁₀) (hE2 : a₁ + v₂ + S * G₁.1 = (G₀ * B₂) * P₂₀)
    (h1 : a₁ + v₁ + S * G.1 = (G₀ * B₁) * P₁) (h2 : a₁ + v₂ + S * G.1 = (G₀ * B₂) * P₂)
    (hI1 : Irreducible P₁) (hd1 : dG + S.natDegree - Bcap ≤ P₁.natDegree)
    (hI2 : Irreducible P₂) (hd2 : dG + S.natDegree - Bcap ≤ P₂.natDegree)
    (hcap : 2 * Bcap + 12 ≤ dG) :
    let N := dG - a1 - a2 + G₀.natDegree
    let z := (dG - 2 * Bcap) / 2
    ∃ u : Polynomial.degreeLT (ZMod 2) N,
      a₁ + v₁ + S * G.1 = (G₀ * B₁) * ((B₂ * S₀) * u.1 + P₁₀) ∧
      Irreducible ((B₂ * S₀) * u.1 + P₁₀) ∧ z < ((B₂ * S₀) * u.1 + P₁₀).natDegree ∧
      Irreducible ((B₁ * S₀) * u.1 + P₂₀) ∧ z < ((B₁ * S₀) * u.1 + P₂₀).natDegree := by
  intro N z
  have hg10 : EuclideanDomain.gcd (a₁ + v₁) S ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hg20 : EuclideanDomain.gcd (a₁ + v₂) S ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hSdiff1 : S * (G.1 + G₁.1) = G₀ * B₁ * (P₁ + P₁₀) := by
    have hadd : (a₁ + v₁ + S * G.1) + (a₁ + v₁ + S * G₁.1) = S * (G.1 + G₁.1) := by
      linear_combination (a₁ + v₁) * Char2Chowla.Part17d.two_eq_zero_poly
    rw [← hadd, h1, hE1]; ring
  have hSdiff2 : S * (G.1 + G₁.1) = G₀ * B₂ * (P₂ + P₂₀) := by
    have hadd : (a₁ + v₂ + S * G.1) + (a₁ + v₂ + S * G₁.1) = S * (G.1 + G₁.1) := by
      linear_combination (a₁ + v₂) * Char2Chowla.Part17d.two_eq_zero_poly
    rw [← hadd, h2, hE2]; ring
  have hBdiff : B₁ * (P₁ + P₁₀) = B₂ * (P₂ + P₂₀) := mul_left_cancel₀ hG0m.ne_zero (by
    calc G₀ * (B₁ * (P₁ + P₁₀)) = G₀ * B₁ * (P₁ + P₁₀) := by ring
      _ = G₀ * B₂ * (P₂ + P₂₀) := hSdiff1.symm.trans hSdiff2
      _ = G₀ * (B₂ * (P₂ + P₂₀)) := by ring)
  obtain ⟨t, ht⟩ := hcprB.symm.dvd_of_dvd_mul_left ⟨P₂ + P₂₀, hBdiff⟩
  have hSt : S * (G.1 + G₁.1) = G₀ * B₁ * B₂ * t := by rw [hSdiff1, ht]; ring
  have hDM' : G₀ * B₁ * B₂ = D * ((G₀ * B₁ * B₂) /ₘ D) := by
    have hd := Polynomial.modByMonic_add_div (G₀ * B₁ * B₂) D
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (hD_eq ▸ EuclideanDomain.gcd_dvd_right _ _), zero_add] at hd
    exact hd.symm
  have hDcop : IsCoprime S₀ ((G₀ * B₁ * B₂) /ₘ D) := by
    refine ⟨EuclideanDomain.gcdA S (G₀ * B₁ * B₂), EuclideanDomain.gcdB S (G₀ * B₁ * B₂), mul_left_cancel₀ hDm.ne_zero ?_⟩
    calc D * (EuclideanDomain.gcdA S (G₀ * B₁ * B₂) * S₀ + EuclideanDomain.gcdB S (G₀ * B₁ * B₂) * ((G₀ * B₁ * B₂) /ₘ D))
        = (D * S₀) * EuclideanDomain.gcdA S (G₀ * B₁ * B₂) + (D * ((G₀ * B₁ * B₂) /ₘ D)) * EuclideanDomain.gcdB S (G₀ * B₁ * B₂) := by ring
      _ = S * EuclideanDomain.gcdA S (G₀ * B₁ * B₂) + (G₀ * B₁ * B₂) * EuclideanDomain.gcdB S (G₀ * B₁ * B₂) := by rw [← hSD, ← hDM']
      _ = D * 1 := by rw [mul_one, hD_eq]; exact (EuclideanDomain.gcd_eq_gcd_ab S (G₀ * B₁ * B₂)).symm
  have hS0t : S₀ ∣ t := hDcop.dvd_of_dvd_mul_left ⟨G.1 + G₁.1, mul_left_cancel₀ hDm.ne_zero (by
    calc D * (((G₀ * B₁ * B₂) /ₘ D) * t) = (D * ((G₀ * B₁ * B₂) /ₘ D)) * t := by ring
      _ = G₀ * B₁ * B₂ * t := by rw [← hDM']
      _ = S * (G.1 + G₁.1) := hSt.symm
      _ = D * (S₀ * (G.1 + G₁.1)) := by rw [hSD]; ring)⟩
  obtain ⟨u, hu⟩ := hS0t
  have hu_mem : u ∈ Polynomial.degreeLT (ZMod 2) N := by
    rw [Polynomial.mem_degreeLT]; by_cases hu0 : u = 0
    · rw [hu0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hGdiff0 : G.1 + G₁.1 ≠ 0 := fun h0 => by
        have : G₀ * B₁ * B₂ * (S₀ * u) = 0 := by rw [← hu, ← hSt, h0, mul_zero]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero hG0m.ne_zero hB1m.ne_zero) hB2m.ne_zero) (mul_ne_zero hS0m.ne_zero hu0) this
      have hGlt : (G.1 + G₁.1).natDegree < dG := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hGdiff0, Polynomial.degree_lt_iff_coeff_zero]
        intro k hk; rw [Polynomial.coeff_add]
        by_cases hkd : k = dG
        · have hc1 : G.1.coeff dG = 1 := by simpa [G.2.2] using G.2.1.coeff_natDegree
          have hc2 : G₁.1.coeff dG = 1 := by simpa [G₁.2.2] using G₁.2.1.coeff_natDegree
          rw [hkd, hc1, hc2]; decide
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G.2.2]; omega),
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [G₁.2.2]; omega), add_zero]
      have hdeg_eq := congrArg Polynomial.natDegree (hSt.trans (by rw [hu]))
      rw [Polynomial.natDegree_mul hSm.ne_zero hGdiff0,
        Polynomial.natDegree_mul (mul_ne_zero (mul_ne_zero hG0m.ne_zero hB1m.ne_zero) hB2m.ne_zero) (mul_ne_zero hS0m.ne_zero hu0),
        Polynomial.natDegree_mul (mul_ne_zero hG0m.ne_zero hB1m.ne_zero) hB2m.ne_zero,
        Polynomial.natDegree_mul hG0m.ne_zero hB1m.ne_zero, Polynomial.natDegree_mul hS0m.ne_zero hu0] at hdeg_eq
      have hSd : S.natDegree = D.natDegree + S₀.natDegree := by
        conv_lhs => rw [hSD]; exact Polynomial.natDegree_mul hDm.ne_zero hS0m.ne_zero
      have hM1d : (EuclideanDomain.gcd (a₁ + v₁) S).natDegree + a1 = G₀.natDegree + B₁.natDegree := by
        have := congrArg Polynomial.natDegree hMB1
        rwa [Polynomial.natDegree_mul hg10 A1.2.1.ne_zero, A1.2.2, Polynomial.natDegree_mul hG0m.ne_zero hB1m.ne_zero] at this
      have hM2d : (EuclideanDomain.gcd (a₁ + v₂) S).natDegree + a2 = G₀.natDegree + B₂.natDegree := by
        have := congrArg Polynomial.natDegree hMB2
        rwa [Polynomial.natDegree_mul hg20 A2.2.1.ne_zero, A2.2.2, Polynomial.natDegree_mul hG0m.ne_zero hB2m.ne_zero] at this
      have hult : u.natDegree < N := by dsimp only [N]; omega
      rw [Polynomial.degree_eq_natDegree hu0]; exact_mod_cast hult
  have hP1eq : (B₂ * S₀) * u + P₁₀ = P₁ := by
    rw [show (B₂ * S₀) * u = B₂ * t by rw [hu]; ring, ← ht, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
  have hP2eq : (B₁ * S₀) * u + P₂₀ = P₂ := by
    have hsum := mul_left_cancel₀ hB2m.ne_zero (show B₂ * (P₂ + P₂₀) = B₂ * ((B₁ * S₀) * u) by rw [← hBdiff, ht, hu]; ring)
    rw [← hsum, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
  exact ⟨⟨u, hu_mem⟩, by rw [hP1eq, h1], by rw [hP1eq]; exact hI1, by rw [hP1eq]; dsimp only [z]; omega,
    by rw [hP2eq]; exact hI2, by rw [hP2eq]; dsimp only [z]; omega⟩

private theorem ap_regime2_sameS_fiber {dG Bcap : ℕ} {S a₁ v₁ v₂ G₀ : (ZMod 2)[X]}
    (hSm : S.Monic) (hne : v₁ ≠ v₂) (hcap : 2 * Bcap + 12 ≤ dG)
    (hG0m : G₀.Monic) (hG0dvd : G₀ ∣ v₁ + v₂)
    {a1 a2 : ℕ} (ha1 : a1 ≤ Bcap) (ha2 : a2 ≤ Bcap)
    (A1 : MonicDeg a1) (A2 : MonicDeg a2) :
    let g₁ := EuclideanDomain.gcd (a₁ + v₁) S
    let g₂ := EuclideanDomain.gcd (a₁ + v₂) S
    let Δ := v₁ + v₂
    let Fib := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      G₀ = EuclideanDomain.gcd (g₁ * A1.1) (g₂ * A2.1) ∧
      ∃ P₁ P₂ : (ZMod 2)[X], a₁ + v₁ + S * G.1 = (g₁ * A1.1) * P₁ ∧ a₁ + v₂ + S * G.1 = (g₂ * A2.1) * P₂ ∧
        Irreducible P₁ ∧ dG + S.natDegree - Bcap ≤ P₁.natDegree ∧
        Irreducible P₂ ∧ dG + S.natDegree - Bcap ≤ P₂.natDegree)
    (Fib.card : ℝ) ≤
      (2 : ℝ) ^ (dG - a1 - a2) * (2 : ℝ) ^ Δ.natDegree * 64 *
        eulerFacSq Δ * (eulerFacSq S) ^ 5 * eulerFacSq A1.1 * eulerFacSq A2.1 /
        (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  intro g₁ g₂ Δ Fib
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  have hg10 : g₁ ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hg20 : g₂ ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hg1m : g₁.Monic := monic_of_ne_zero hg10; have hg2m : g₂.Monic := monic_of_ne_zero hg20
  by_cases hemp : Fib.Nonempty
  · obtain ⟨G₁, hG₁⟩ := hemp
    obtain ⟨hG0eq, P₁₀, P₂₀, hE1, hE2, _, _, _, _⟩ := (Finset.mem_filter.mp hG₁).2
    set M₁ := g₁ * A1.1; set M₂ := g₂ * A2.1
    have hM1m : M₁.Monic := hg1m.mul A1.2.1; have hM2m : M₂.Monic := hg2m.mul A2.2.1
    set B₁ := M₁ /ₘ G₀; set B₂ := M₂ /ₘ G₀
    have hMB1 : M₁ = G₀ * B₁ := by
      have hd := Polynomial.modByMonic_add_div M₁ G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr (hG0eq ▸ EuclideanDomain.gcd_dvd_left M₁ M₂), zero_add] at hd
      exact hd.symm
    have hMB2 : M₂ = G₀ * B₂ := by
      have hd := Polynomial.modByMonic_add_div M₂ G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr (hG0eq ▸ EuclideanDomain.gcd_dvd_right M₁ M₂), zero_add] at hd
      exact hd.symm
    have hB1m : B₁.Monic := monic_of_ne_zero (fun h0 => hM1m.ne_zero (by rw [hMB1, h0, mul_zero]))
    have hB2m : B₂.Monic := monic_of_ne_zero (fun h0 => hM2m.ne_zero (by rw [hMB2, h0, mul_zero]))
    have hcprB : IsCoprime B₁ B₂ := by
      refine ⟨EuclideanDomain.gcdA M₁ M₂, EuclideanDomain.gcdB M₁ M₂, mul_left_cancel₀ hG0m.ne_zero ?_⟩
      calc G₀ * (EuclideanDomain.gcdA M₁ M₂ * B₁ + EuclideanDomain.gcdB M₁ M₂ * B₂)
          = M₁ * EuclideanDomain.gcdA M₁ M₂ + M₂ * EuclideanDomain.gcdB M₁ M₂ := by rw [hMB1, hMB2]; ring
        _ = G₀ * 1 := by rw [mul_one, hG0eq]; exact (EuclideanDomain.gcd_eq_gcd_ab M₁ M₂).symm
    set D := EuclideanDomain.gcd S (G₀ * B₁ * B₂)
    have hDm : D.Monic := monic_of_ne_zero (fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1)
    set S₀ := S /ₘ D
    have hSD : S = D * S₀ := by
      have hd := Polynomial.modByMonic_add_div S D
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (EuclideanDomain.gcd_dvd_left _ _), zero_add] at hd; exact hd.symm
    have hS0m : S₀.Monic := monic_of_ne_zero (fun h0 => hSm.ne_zero (by rw [hSD, h0, mul_zero]))
    have hDdeg : D.natDegree ≤ g₁.natDegree + g₂.natDegree := by
      have h := Polynomial.natDegree_le_of_dvd (gcd_S_dvd_g1_mul_g2 hSm hM1m.ne_zero hM2m.ne_zero hG0m.ne_zero hMB1 hMB2 ⟨P₁₀, hE1⟩ ⟨P₂₀, hE2⟩) (mul_ne_zero hg10 hg20)
      rwa [Polynomial.natDegree_mul hg10 hg20] at h
    set N := dG - a1 - a2 + G₀.natDegree; set z := (dG - 2 * Bcap) / 2
    have hlin : B₁ * P₁₀ + B₂ * P₂₀ = Δ /ₘ G₀ := by
      have hmul : G₀ * (B₁ * P₁₀ + B₂ * P₂₀) = Δ := by
        calc G₀ * (B₁ * P₁₀ + B₂ * P₂₀) = (a₁ + v₁ + S * G₁.1) + (a₁ + v₂ + S * G₁.1) := by rw [hE1, hE2, hMB1, hMB2]; ring
          _ = Δ := by dsimp only [Δ]; linear_combination (a₁ + S * G₁.1) * Char2Chowla.Part17d.two_eq_zero_poly
      have hd := Polynomial.modByMonic_add_div Δ G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add] at hd
      exact mul_left_cancel₀ hG0m.ne_zero (hmul.trans hd.symm)
    have hΔG0 : Δ /ₘ G₀ ≠ 0 := fun h0 => by
      have hd := Polynomial.modByMonic_add_div Δ G₀
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add, h0, mul_zero] at hd; exact hΔ0 hd.symm
    have hB0 : (B₁ * S₀) * (B₂ * S₀) * ((B₁ * S₀) * P₁₀ + (B₂ * S₀) * P₂₀) ≠ 0 := by
      rw [show (B₁ * S₀) * P₁₀ + (B₂ * S₀) * P₂₀ = S₀ * (B₁ * P₁₀ + B₂ * P₂₀) by ring, hlin]
      exact mul_ne_zero (mul_ne_zero (hB1m.mul hS0m).ne_zero (hB2m.mul hS0m).ne_zero) (mul_ne_zero hS0m.ne_zero hΔG0)
    have hex_u : ∀ G ∈ Fib, ∃ u : Polynomial.degreeLT (ZMod 2) N,
        a₁ + v₁ + S * G.1 = (G₀ * B₁) * ((B₂ * S₀) * u.1 + P₁₀) ∧
        Irreducible ((B₂ * S₀) * u.1 + P₁₀) ∧ z < ((B₂ * S₀) * u.1 + P₁₀).natDegree ∧
        Irreducible ((B₁ * S₀) * u.1 + P₂₀) ∧ z < ((B₁ * S₀) * u.1 + P₂₀).natDegree := fun G hG => by
      obtain ⟨_, P₁, P₂, h1, h2, hI1, hd1, hI2, hd2⟩ := (Finset.mem_filter.mp hG).2
      exact ap_regime2_sameS_exist_u hSm hG0m hB1m hB2m hDm hS0m hSD rfl hcprB hMB1 hMB2 hDdeg
        (hMB1 ▸ hE1) (hMB2 ▸ hE2) (hMB1 ▸ h1) (hMB2 ▸ h2) hI1 hd1 hI2 hd2 hcap
    have hinj : Fib.card ≤ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun u => Irreducible ((B₂ * S₀) * u.1 + P₁₀) ∧ z < ((B₂ * S₀) * u.1 + P₁₀).natDegree ∧
          Irreducible ((B₁ * S₀) * u.1 + P₂₀) ∧ z < ((B₁ * S₀) * u.1 + P₂₀).natDegree)).card := by
      let f : MonicDeg dG → Polynomial.degreeLT (ZMod 2) N := fun G => if h : G ∈ Fib then Classical.choose (hex_u G h) else 0
      refine Finset.card_le_card_of_injOn f (fun G hG => ?_) (fun G₁ h1 G₂ h2 heq => ?_)
      · have hm := Finset.mem_coe.mp hG; refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [show f G = Classical.choose (hex_u G hm) from dite_eq_left hm]; exact (Classical.choose_spec (hex_u G hm)).2
      · have hm1 := Finset.mem_coe.mp h1; have hm2 := Finset.mem_coe.mp h2
        have hfeq : Classical.choose (hex_u G₁ hm1) = Classical.choose (hex_u G₂ hm2) := by
          dsimp only [f] at heq; rw [dite_eq_left hm1, dite_eq_left hm2] at heq; exact heq
        have h1e := (Classical.choose_spec (hex_u G₁ hm1)).1; have h2e := (Classical.choose_spec (hex_u G₂ hm2)).1
        rw [hfeq, ← h2e] at h1e; exact Subtype.ext (mul_left_cancel₀ hSm.ne_zero (add_left_cancel h1e))
    have hsieve := selberg_two_linear_sieve (N := N) (z := z) (A1 := B₁ * S₀) (A2 := B₂ * S₀) (r1 := P₁₀) (r2 := P₂₀) (by dsimp only [z]; omega) (by dsimp only [N, z]; omega) hB0
    have heul : eulerFacSq ((B₁ * S₀) * (B₂ * S₀) * ((B₁ * S₀) * P₁₀ + (B₂ * S₀) * P₂₀)) ≤
        eulerFacSq Δ * (eulerFacSq S) ^ 5 * eulerFacSq A1.1 * eulerFacSq A2.1 := by
      rw [show (B₁ * S₀) * P₁₀ + (B₂ * S₀) * P₂₀ = S₀ * (B₁ * P₁₀ + B₂ * P₂₀) by ring, hlin]
      have hnn := eulerFacSq_nonneg
      have hS0le : eulerFacSq S₀ ≤ eulerFacSq S := eulerFacSq_of_dvd hS0m.ne_zero hSm.ne_zero ⟨D, by rw [hSD, mul_comm]⟩
      have hB1le : eulerFacSq B₁ ≤ eulerFacSq S * eulerFacSq A1.1 :=
        (eulerFacSq_of_dvd hB1m.ne_zero hM1m.ne_zero ⟨G₀, by rw [hMB1, mul_comm]⟩).trans
          ((eulerFacSq_mul_le hg10 A1.2.1.ne_zero).trans (mul_le_mul_of_nonneg_right
            (eulerFacSq_of_dvd hg10 hSm.ne_zero (EuclideanDomain.gcd_dvd_right _ _)) (hnn _)))
      have hB2le : eulerFacSq B₂ ≤ eulerFacSq S * eulerFacSq A2.1 :=
        (eulerFacSq_of_dvd hB2m.ne_zero hM2m.ne_zero ⟨G₀, by rw [hMB2, mul_comm]⟩).trans
          ((eulerFacSq_mul_le hg20 A2.2.1.ne_zero).trans (mul_le_mul_of_nonneg_right
            (eulerFacSq_of_dvd hg20 hSm.ne_zero (EuclideanDomain.gcd_dvd_right _ _)) (hnn _)))
      have hΔGle : eulerFacSq (Δ /ₘ G₀) ≤ eulerFacSq Δ := eulerFacSq_of_dvd hΔG0 hΔ0 (by
        have hd := Polynomial.modByMonic_add_div Δ G₀
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mpr hG0dvd, zero_add] at hd; exact ⟨G₀, by rw [mul_comm, hd]⟩)
      have h12 := (eulerFacSq_mul_le (hB1m.mul hS0m).ne_zero (hB2m.mul hS0m).ne_zero).trans
        (mul_le_mul (eulerFacSq_mul_le hB1m.ne_zero hS0m.ne_zero) (eulerFacSq_mul_le hB2m.ne_zero hS0m.ne_zero)
          (hnn _) (mul_nonneg (hnn _) (hnn _)))
      have h123 := (eulerFacSq_mul_le (mul_ne_zero (hB1m.mul hS0m).ne_zero (hB2m.mul hS0m).ne_zero)
        (mul_ne_zero hS0m.ne_zero hΔG0)).trans (mul_le_mul h12 (eulerFacSq_mul_le hS0m.ne_zero hΔG0)
          (hnn _) (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (hnn _) (hnn _))))
      have hA := mul_le_mul hB1le hS0le (hnn _) (mul_nonneg (hnn _) (hnn _))
      have hB := mul_le_mul hB2le hS0le (hnn _) (mul_nonneg (hnn _) (hnn _))
      have hC := mul_le_mul hS0le hΔGle (hnn _) (hnn _)
      have hAB := mul_le_mul hA hB (mul_nonneg (hnn _) (hnn _)) (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _))
      have hABC := mul_le_mul hAB hC (mul_nonneg (hnn _) (hnn _))
        (mul_nonneg (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _)) (mul_nonneg (mul_nonneg (hnn _) (hnn _)) (hnn _)))
      exact (h123.trans hABC).trans_eq (by ring)
    have h2N : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ (dG - a1 - a2) * (2 : ℝ) ^ Δ.natDegree := by
      rw [show N = (dG - a1 - a2) + G₀.natDegree from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Polynomial.natDegree_le_of_dvd hG0dvd hΔ0)) (by positivity)
    rw [show z / 2 = (dG - 2 * Bcap) / 4 by dsimp only [z]; omega] at hsieve
    calc (Fib.card : ℝ) ≤ _ := (by exact_mod_cast hinj : (Fib.card : ℝ) ≤ _).trans hsieve
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          calc (2 : ℝ) ^ N * 64 * eulerFacSq ((B₁ * S₀) * (B₂ * S₀) * ((B₁ * S₀) * P₁₀ + (B₂ * S₀) * P₂₀))
              ≤ ((2 : ℝ) ^ (dG - a1 - a2) * (2 : ℝ) ^ Δ.natDegree) * 64 *
                  (eulerFacSq Δ * (eulerFacSq S) ^ 5 * eulerFacSq A1.1 * eulerFacSq A2.1) :=
                mul_le_mul (mul_le_mul_of_nonneg_right h2N (by norm_num)) heul (eulerFacSq_nonneg _) (by positivity)
            _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have _ := eulerFacSq_nonneg Δ; have _ := eulerFacSq_nonneg S
    have _ := eulerFacSq_nonneg A1.1; have _ := eulerFacSq_nonneg A2.1; positivity

/-- **AP Regime 2 density on `a₁ + S * G`**: zero `2^{deg S}` loss (only `(eulerFacSq S)^5`). -/
theorem ap_regime2_sameS_density {dG Bcap : ℕ} {S a₁ v₁ v₂ : (ZMod 2)[X]}
    (hSm : S.Monic) (h1lt : (a₁ + v₁).natDegree < S.natDegree + dG)
    (h2lt : (a₁ + v₂).natDegree < S.natDegree + dG)
    (hne : v₁ ≠ v₂) (hcap : 2 * Bcap + 12 ≤ dG) :
    let Δ := v₁ + v₂
    (((Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
        (∃ P₁ ∈ irredSupp (a₁ + v₁ + S * G.1), dG + S.natDegree - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (a₁ + v₂ + S * G.1), dG + S.natDegree - Bcap ≤ P₂.natDegree))).card : ℝ) /
      (2 : ℝ) ^ dG ≤
      64 * Real.exp 3 * (2 : ℝ) ^ (2 * Δ.natDegree + 1) * eulerFacSq Δ * (eulerFacSq S) ^ 5 *
        ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
  intro Δ
  have hΔ0 : Δ ≠ 0 := fun h0 => hne (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0)
  set g₁ := EuclideanDomain.gcd (a₁ + v₁) S; set g₂ := EuclideanDomain.gcd (a₁ + v₂) S
  have hg10 : g₁ ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hg20 : g₂ ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  have hg1le : g₁.natDegree ≤ S.natDegree := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _) hSm.ne_zero
  have hg2le : g₂.natDegree ≤ S.natDegree := Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right _ _) hSm.ne_zero
  set DivΔ := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1))).filter (fun G₀ => G₀.1 ≠ 0 ∧ G₀.1 ∣ Δ)
  set Bad := (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
    (∃ P₁ ∈ irredSupp (a₁ + v₁ + S * G.1), dG + S.natDegree - Bcap ≤ P₁.natDegree) ∧
    (∃ P₂ ∈ irredSupp (a₁ + v₂ + S * G.1), dG + S.natDegree - Bcap ≤ P₂.natDegree))
  let fibOf : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) → (a1 a2 : ℕ) → MonicDeg a1 → MonicDeg a2 → Finset (MonicDeg dG) :=
    fun G₀ _ _ A1 A2 => (Finset.univ : Finset (MonicDeg dG)).filter (fun G =>
      G₀.1 = EuclideanDomain.gcd (g₁ * A1.1) (g₂ * A2.1) ∧
      ∃ P₁ P₂ : (ZMod 2)[X], a₁ + v₁ + S * G.1 = (g₁ * A1.1) * P₁ ∧ a₁ + v₂ + S * G.1 = (g₂ * A2.1) * P₂ ∧
        Irreducible P₁ ∧ dG + S.natDegree - Bcap ≤ P₁.natDegree ∧ Irreducible P₂ ∧ dG + S.natDegree - Bcap ≤ P₂.natDegree)
  have hcov : Bad ⊆ DivΔ.biUnion (fun G₀ => (Finset.range (Bcap + 1)).biUnion (fun a1 =>
      (Finset.range (Bcap + 1)).biUnion (fun a2 => (Finset.univ : Finset (MonicDeg a1)).biUnion (fun A1 =>
        (Finset.univ : Finset (MonicDeg a2)).biUnion (fun A2 => fibOf G₀ a1 a2 A1 A2))))) := fun G hG => by
    obtain ⟨⟨P₁, hP1, hd1⟩, ⟨P₂, hP2, hd2⟩⟩ :
        (∃ P₁ ∈ irredSupp (a₁ + v₁ + S * G.1), dG + S.natDegree - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSupp (a₁ + v₂ + S * G.1), dG + S.natDegree - Bcap ≤ P₂.natDegree) := by
      simpa only [Bad, Finset.mem_filter, Finset.mem_univ, true_and] using hG
    have hMd1 := ap_monic_deg_of_lt hSm h1lt G; have hMd2 := ap_monic_deg_of_lt hSm h2lt G
    have hPr1 := prime_of_mem_irredSupp hP1; have hPr2 := prime_of_mem_irredSupp hP2
    obtain ⟨M₁, hM1⟩ := (dvd_iff_mult_pos hPr1 hMd1.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hP1)
    obtain ⟨M₂, hM2⟩ := (dvd_iff_mult_pos hPr2 hMd2.1.ne_zero).mpr (mult_pos_of_mem_irredSupp hP2)
    have hM10 : M₁ ≠ 0 := fun h0 => hMd1.1.ne_zero (by rw [hM1, h0, mul_zero])
    have hM20 : M₂ ≠ 0 := fun h0 => hMd2.1.ne_zero (by rw [hM2, h0, mul_zero])
    have hg1M1 : g₁ ∣ M₁ := (hPr1.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
      have := Polynomial.natDegree_le_of_dvd hd hg10; omega)).symm.dvd_of_dvd_mul_left
        (hM1 ▸ dvd_add (EuclideanDomain.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _))
    have hg2M2 : g₂ ∣ M₂ := (hPr2.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
      have := Polynomial.natDegree_le_of_dvd hd hg20; omega)).symm.dvd_of_dvd_mul_left
        (hM2 ▸ dvd_add (EuclideanDomain.gcd_dvd_left _ _) (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right _ _) _))
    obtain ⟨A1, hA1⟩ := hg1M1; obtain ⟨A2, hA2⟩ := hg2M2
    have hA10 : A1 ≠ 0 := fun h0 => hM10 (by rw [hA1, h0, mul_zero])
    have hA20 : A2 ≠ 0 := fun h0 => hM20 (by rw [hA2, h0, mul_zero])
    have hA1d : A1.natDegree ≤ Bcap := by
      have h1 := hMd1.2; rw [hM1, Polynomial.natDegree_mul hPr1.ne_zero hM10, hA1, Polynomial.natDegree_mul hg10 hA10] at h1; omega
    have hA2d : A2.natDegree ≤ Bcap := by
      have h2 := hMd2.2; rw [hM2, Polynomial.natDegree_mul hPr2.ne_zero hM20, hA2, Polynomial.natDegree_mul hg20 hA20] at h2; omega
    set G₀ := EuclideanDomain.gcd M₁ M₂
    have hG00 : G₀ ≠ 0 := fun h0 => hM10 (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hG0Δ : G₀ ∣ Δ := by
      have hsum : Δ = (a₁ + v₁ + S * G.1) + (a₁ + v₂ + S * G.1) := by
        dsimp only [Δ]; linear_combination -(a₁ + S * G.1) * Char2Chowla.Part17d.two_eq_zero_poly
      rw [hsum]; exact dvd_add (dvd_trans (EuclideanDomain.gcd_dvd_left M₁ M₂) ⟨P₁, by rw [hM1, mul_comm]⟩)
        (dvd_trans (EuclideanDomain.gcd_dvd_right M₁ M₂) ⟨P₂, by rw [hM2, mul_comm]⟩)
    have hG0mem : G₀ ∈ Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hG00]
      exact_mod_cast Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hG0Δ hΔ0)
    refine Finset.mem_biUnion.mpr ⟨⟨G₀, hG0mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG00, hG0Δ⟩,
      Finset.mem_biUnion.mpr ⟨A1.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨A2.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨⟨A1, monic_of_ne_zero hA10, rfl⟩, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨⟨A2, monic_of_ne_zero hA20, rfl⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hA1, ← hA2], P₁, P₂,
        by rw [hM1, hA1, mul_comm], by rw [hM2, hA2, mul_comm], hPr1.irreducible, hd1, hPr2.irreducible, hd2⟩⟩⟩⟩⟩⟩
  have hnat := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))))))))
  have hR := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at hR
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ dG)]
  have hDiv_le : (DivΔ.card : ℝ) ≤ (2 : ℝ) ^ (Δ.natDegree + 1) := by
    have h1 := Finset.card_le_card (Finset.filter_subset (fun G₀ : Polynomial.degreeLT (ZMod 2) (Δ.natDegree + 1) => G₀.1 ≠ 0 ∧ G₀.1 ∣ Δ) Finset.univ)
    rw [Finset.card_univ, card_degreeLT_zmod2] at h1; exact_mod_cast h1
  have hinner : ∀ G₀ ∈ DivΔ, ∀ a1 ∈ Finset.range (Bcap + 1), ∀ a2 ∈ Finset.range (Bcap + 1),
      (∑ A1 : MonicDeg a1, ∑ A2 : MonicDeg a2, ((fibOf G₀ a1 a2 A1 A2).card : ℝ)) ≤
      (2 : ℝ) ^ dG * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ * (eulerFacSq S) ^ 5 /
        (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) := fun G₀ hG₀ a1 ha1 a2 ha2 => by
    have hGm := (Finset.mem_filter.mp hG₀).2
    have ha1le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha1); have ha2le := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha2)
    set K := (2 : ℝ) ^ (dG - a1 - a2) * (2 : ℝ) ^ Δ.natDegree * 64 * eulerFacSq Δ * (eulerFacSq S) ^ 5 /
      (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2
    have hKnn : 0 ≤ K := by have _ := eulerFacSq_nonneg Δ; have _ := eulerFacSq_nonneg S; positivity
    have hsum2 : (∑ A1 : MonicDeg a1, ∑ A2 : MonicDeg a2, ((fibOf G₀ a1 a2 A1 A2).card : ℝ)) ≤
        K * (∑ A1 : MonicDeg a1, eulerFacSq A1.1) * (∑ A2 : MonicDeg a2, eulerFacSq A2.1) := by
      have hrew : K * (∑ A1 : MonicDeg a1, eulerFacSq A1.1) * (∑ A2 : MonicDeg a2, eulerFacSq A2.1) =
          ∑ A1 : MonicDeg a1, ∑ A2 : MonicDeg a2, K * eulerFacSq A1.1 * eulerFacSq A2.1 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrew]; refine Finset.sum_le_sum (fun A1 _ => Finset.sum_le_sum (fun A2 _ =>
        (ap_regime2_sameS_fiber hSm hne hcap (monic_of_ne_zero hGm.1) hGm.2 ha1le ha2le A1 A2).trans_eq
          (by dsimp only [K]; ring)))
    have hE1 : (∑ A1 : MonicDeg a1, eulerFacSq A1.1) ≤ (2 : ℝ) ^ a1 * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a1; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a1)] at h
    have hE2 : (∑ A2 : MonicDeg a2, eulerFacSq A2.1) ≤ (2 : ℝ) ^ a2 * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le a2; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a2)] at h
    have h2eq : (2 : ℝ) ^ (dG - a1 - a2) * (2 : ℝ) ^ a1 * (2 : ℝ) ^ a2 = (2 : ℝ) ^ dG := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hexp3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by rw [← Real.exp_add]; congr 1; norm_num
    calc _ ≤ K * ((2 : ℝ) ^ a1 * Real.exp (3 / 2)) * ((2 : ℝ) ^ a2 * Real.exp (3 / 2)) :=
          hsum2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hKnn) hE2
            (Finset.sum_nonneg (fun _ _ => eulerFacSq_nonneg _)) (by positivity))
      _ = _ := by dsimp only [K]; rw [← hexp3, ← h2eq]; ring
  calc (Bad.card : ℝ)
      ≤ ∑ _G₀ ∈ DivΔ, ∑ _a1 ∈ Finset.range (Bcap + 1), ∑ _a2 ∈ Finset.range (Bcap + 1),
          (2 : ℝ) ^ dG * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ * (eulerFacSq S) ^ 5 /
            (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2) :=
        hR.trans (Finset.sum_le_sum (fun G₀ hG₀ => Finset.sum_le_sum (fun a1 ha1 =>
          Finset.sum_le_sum (fun a2 ha2 => hinner G₀ hG₀ a1 ha1 a2 ha2))))
    _ = (DivΔ.card : ℝ) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ dG * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ * (eulerFacSq S) ^ 5 /
            (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ (2 : ℝ) ^ (Δ.natDegree + 1) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((2 : ℝ) ^ dG * ((2 : ℝ) ^ Δ.natDegree * 64 * Real.exp 3 * eulerFacSq Δ * (eulerFacSq S) ^ 5 /
            (((dG - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiv_le (sq_nonneg _))
          (by have _ := eulerFacSq_nonneg Δ; have _ := eulerFacSq_nonneg S; positivity)
    _ = _ := by rw [show 2 * Δ.natDegree + 1 = (Δ.natDegree + 1) + Δ.natDegree by ring, pow_add]; ring

end Char2Chowla.Part25c2D1
