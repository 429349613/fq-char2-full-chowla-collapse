/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17dRegionIIIRegionIVAndFullSpaceUnconditional
import Char2Chowla.Part17eRegionIVAndTheorem11Assembly
import Char2Chowla.Part24b2ABinPackAndRankin

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24b2B1: Elementary Zero-Remainder 2-Variable Polynomial Selberg Sieve

This module formalizes the self-contained 2-variable polynomial Selberg sieve over `(ZMod 2)[X]`
with zero remainder term:
- `selberg_optimal_form`: exact quadratic form diagonalization `= J⁻¹` via Möbius inversion;
- `card_degreeLT_two_linear_dvd`: exact root count `2^N * selbergG S` for two coprime linear forms;
- `selberg_J_lower_bound`: elementary lower bound `J ≥ ((z/2 - 1) / (8 · F_B))²`;
- `selberg_two_linear_sieve`: upper bound on simultaneous irreducibility of two linear forms.

Every declaration is `≤ 140` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part24b2B1

open Polynomial Finset
open scoped Classical

/-! ## §1. Selberg Weights and Exact Quadratic Form Diagonalization -/

/-- Sieve prime set: monic irreducibles `P` with `2 ≤ deg P ≤ z` and `P ∤ B`. -/
noncomputable def sievePrimes (z : ℕ) (B : (ZMod 2)[X]) : Finset (ZMod 2)[X] :=
  (Char2Chowla.Part17a.smoothPrimes z).filter (fun P => 2 ≤ P.natDegree ∧ ¬ (P ∣ B))

/-- Sieve support subsets `S ⊆ sievePrimes z B` with `∑_{P ∈ S} deg P ≤ z`. -/
noncomputable def sieveSupports (z : ℕ) (B : (ZMod 2)[X]) : Finset (Finset (ZMod 2)[X]) :=
  (sievePrimes z B).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)

/-- Multiplicative Selberg denominator weight `h(S) = ∏_{P ∈ S} (2^{deg P} / 2 - 1)`. -/
noncomputable def selbergH (S : Finset (ZMod 2)[X]) : ℝ :=
  ∏ P ∈ S, ((2 : ℝ) ^ P.natDegree / 2 - 1)

/-- Selberg divisor density `g(S) = 2^{|S|} / 2^{∑_{P ∈ S} deg P}`. -/
noncomputable def selbergG (S : Finset (ZMod 2)[X]) : ℝ :=
  ∏ P ∈ S, (2 / (2 : ℝ) ^ P.natDegree)

theorem selbergH_pos {z : ℕ} {B : (ZMod 2)[X]} {S : Finset (ZMod 2)[X]}
    (hS : S ⊆ sievePrimes z B) : 0 < selbergH S := by
  unfold selbergH
  refine Finset.prod_pos (fun P hP => ?_)
  have hd : 2 ≤ P.natDegree := (Finset.mem_filter.mp (hS hP)).2.1
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ P.natDegree := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hd
  linarith

theorem selbergG_pos (S : Finset (ZMod 2)[X]) : 0 < selbergG S :=
  Finset.prod_pos (fun _ _ => by positivity)

theorem selbergG_union_eq (S₁ S₂ : Finset (ZMod 2)[X]) :
    selbergG (S₁ ∪ S₂) =
      selbergG S₁ * selbergG S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH E := by
  have h1 : selbergG (S₁ ∪ S₂) * selbergG (S₁ ∩ S₂) = selbergG S₁ * selbergG S₂ :=
    Finset.prod_union_inter
  have hinv : (selbergG (S₁ ∩ S₂))⁻¹ = ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH E := by
    unfold selbergG selbergH
    rw [← Finset.prod_one_add (S₁ ∩ S₂), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ P.natDegree := by positivity
    field_simp [h2pos.ne']; ring
  rw [← hinv, ← h1, mul_inv_cancel_right₀ (selbergG_pos _).ne']

private theorem selberg_mobius_inv (z : ℕ) (B : (ZMod 2)[X])
    (y : Finset (ZMod 2)[X] → ℝ) :
    let U := sieveSupports z B
    let lam : Finset (ZMod 2)[X] → ℝ := fun S =>
      (selbergG S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
    ∀ E₀ ∈ U, (∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * selbergG S) = y E₀ := by
  intro U lam E₀ hE₀
  have hrew : ∀ S ∈ U.filter (fun S => E₀ ⊆ S),
      lam S * selbergG S = ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := by
    intro S _; dsimp only [lam]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (selbergG_pos S).ne', one_mul]
  rw [Finset.sum_congr rfl hrew]
  have hswap : (∑ S ∈ U.filter (fun S => E₀ ⊆ S), ∑ E ∈ U.filter (fun E => S ⊆ E),
      (-1 : ℝ) ^ (E.card - S.card) * y E) =
      ∑ E ∈ U.filter (fun E => E₀ ⊆ E),
        y E * ∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) := by
    calc _ = ∑ S ∈ U, if E₀ ⊆ S then ∑ E ∈ U, if S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 else 0 := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> simp [Finset.sum_filter])
      _ = ∑ S ∈ U, ∑ E ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 :=
          Finset.sum_congr rfl (fun S _ => by
            by_cases h : E₀ ⊆ S
            · rw [ite_eq_left h]; exact Finset.sum_congr rfl (fun E _ => by simp [h])
            · rw [ite_eq_right h]; symm; exact Finset.sum_eq_zero (fun E _ => by simp [h]))
      _ = ∑ E ∈ U, ∑ S ∈ U, if E₀ ⊆ S ∧ S ⊆ E then (-1 : ℝ) ^ (E.card - S.card) * y E else 0 := Finset.sum_comm
      _ = _ := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun E _ => ?_)
          by_cases hE : E₀ ⊆ E
          · rw [ite_eq_left hE, Finset.mul_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
          · rw [ite_eq_right hE]
            exact Finset.sum_eq_zero (fun S _ => by rw [ite_eq_right (fun ⟨h1, h2⟩ => hE (h1.trans h2))])
  rw [hswap]
  have hinner : ∀ E ∈ U.filter (fun E => E₀ ⊆ E),
      (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) =
        if E = E₀ then 1 else 0 := by
    intro E hE
    have hEU := (Finset.mem_filter.mp hE).1; have hE₀E := (Finset.mem_filter.mp hE).2
    have hdown : U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E) = (E \ E₀).powerset.image (fun T => E₀ ∪ T) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨S \ E₀, Finset.sdiff_subset_sdiff h2 Subset.rfl, Finset.union_sdiff_of_subset h1⟩
      · rintro ⟨T, hT, rfl⟩
        have hsubE : E₀ ∪ T ⊆ E := Finset.union_subset hE₀E (hT.trans Finset.sdiff_subset)
        have hmE := Finset.mem_filter.mp hEU
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsubE.trans (Finset.mem_powerset.mp hmE.1)),
          (Finset.sum_le_sum_of_subset_of_nonneg hsubE (fun _ _ _ => Nat.zero_le _)).trans hmE.2⟩,
          Finset.subset_union_left, hsubE⟩
    rw [hdown, Finset.sum_image]
    · have hcard_eq : ∀ T ∈ (E \ E₀).powerset, E.card - (E₀ ∪ T).card = (E \ E₀).card - T.card := fun T hT => by
        have hdisj : Disjoint E₀ T := Finset.disjoint_left.mpr (fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT hx2)).2 hx1)
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff, Finset.inter_eq_left.mpr hE₀E]
        have hle := Finset.card_le_card hE₀E; omega
      have hrew2 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) =
          ∏ _x ∈ E \ E₀, ((1 : ℝ) + (-1 : ℝ)) := by
        have h1 : (∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ (E.card - (E₀ ∪ T).card)) =
            ∑ T ∈ (E \ E₀).powerset, (-1 : ℝ) ^ T.card := by
          refine Finset.sum_bij (fun T _ => (E \ E₀) \ T)
            (fun T _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
            (fun T₁ hT₁ T₂ hT₂ heq => by
              rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
                ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), heq])
            (fun T hT => ⟨(E \ E₀) \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
              Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
            (fun T hT => by
              rw [hcard_eq T hT]; congr 1
              conv_rhs => rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT)])
        rw [h1, Finset.prod_one_add (E \ E₀)]; exact Finset.sum_congr rfl (fun T _ => by simp)
      rw [hrew2]
      by_cases heq : E = E₀
      · subst heq; simp
      · rw [ite_eq_right heq]
        obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr (fun h => heq (Finset.Subset.antisymm h hE₀E))
        exact Finset.prod_eq_zero hx (by norm_num)
    · intro T₁ hT₁ T₂ hT₂ heq
      have hd1 : Disjoint E₀ T₁ := Finset.disjoint_left.mpr (fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hx2)).2 hx1)
      have hd2 : Disjoint E₀ T₂ := Finset.disjoint_left.mpr (fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hx2)).2 hx1)
      dsimp only at heq
      rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
  rw [Finset.sum_congr rfl (fun E hE => by rw [hinner E hE]), Finset.sum_eq_single E₀]
  · simp
  · intro E _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hE₀, Subset.rfl⟩) hnot

/-- Exact Selberg optimal quadratic form: `∃ λ` with `λ ∅ = 1` and quadratic form `= J⁻¹`. -/
theorem selberg_optimal_form (z : ℕ) (B : (ZMod 2)[X]) :
    let U := sieveSupports z B
    let J := ∑ E ∈ U, (selbergH E)⁻¹
    0 < J ∧ ∃ lam : Finset (ZMod 2)[X] → ℝ, lam ∅ = 1 ∧
      (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG (S₁ ∪ S₂)) = J⁻¹ := by
  intro U J
  have hEmpty : (∅ : Finset (ZMod 2)[X]) ∈ U := by simp [U, sieveSupports]
  have hHpos : ∀ E ∈ U, 0 < selbergH E := fun E hE =>
    selbergH_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  have hJpos : 0 < J := by
    have h1 : (selbergH ∅)⁻¹ ≤ J :=
      Finset.single_le_sum (fun E hE => inv_nonneg.mpr (hHpos E hE).le) hEmpty
    have h0 : (selbergH ∅)⁻¹ = 1 := by simp [selbergH]
    linarith
  let y : Finset (ZMod 2)[X] → ℝ := fun E => (-1 : ℝ) ^ E.card / (selbergH E * J)
  let lam : Finset (ZMod 2)[X] → ℝ := fun S =>
    (selbergG S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  have hmob := selberg_mobius_inv z B y
  refine ⟨hJpos, lam, ?_, ?_⟩
  · dsimp only [lam, y]
    have hG0 : selbergG ∅ = 1 := rfl
    rw [hG0, inv_one, one_mul, show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset (ZMod 2)[X]).card) *
        ((-1 : ℝ) ^ E.card / (selbergH E * J)) = (selbergH E)⁻¹ / J := fun E _ => by
      simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (selbergH E * J))
          = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (selbergH E * J) := by ring
        _ = (selbergH E)⁻¹ / J := by rw [hsq]; field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hJpos.ne']
  · have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG (S₁ ∪ S₂)) =
        ∑ E ∈ U, selbergH E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * selbergG S) ^ 2 := by
      simp_rw [selbergG_union_eq]
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * (selbergG S₁ * selbergG S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selbergH E) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH E * (lam S₁ * selbergG S₁) * (lam S₂ * selbergG S₂) else 0 := by
        intro S₁ hS₁ S₂ _; rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        have hsub : (S₁ ∩ S₂).powerset ⊆ U := fun E hE => by
          have hm1 := Finset.mem_filter.mp hS₁
          have hES₁ : E ⊆ S₁ := (Finset.mem_powerset.mp hE).trans Finset.inter_subset_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hES₁.trans (Finset.mem_powerset.mp hm1.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg hES₁ (fun _ _ _ => Nat.zero_le _)).trans hm1.2⟩
        have hfeq : U.filter (fun E => E ⊆ S₁ ∧ E ⊆ S₂) = (S₁ ∩ S₂).powerset := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub (Finset.mem_powerset.mpr (Finset.subset_inter h.1 h.2)), h⟩⟩
        rw [hfeq]; exact Finset.sum_congr rfl (fun E _ => by ring)
      calc _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, ∑ E ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH E * (lam S₁ * selbergG S₁) * (lam S₂ * selbergG S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selbergH E * (lam S₁ * selbergG S₁) * (lam S₂ * selbergG S₂) else 0 := by
            rw [Finset.sum_congr rfl (fun _ _ => Finset.sum_comm), Finset.sum_comm]
        _ = _ := Finset.sum_congr rfl (fun E _ => by
            rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl (fun S₁ _ => ?_)
            by_cases h1 : E ⊆ S₁
            · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
              exact Finset.sum_congr rfl (fun S₂ _ => by
                by_cases h2 : E ⊆ S₂
                · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h2]; ring
                · simp [h2])
            · simp [h1])
    rw [hdiag, Finset.sum_congr rfl (fun E hE => by rw [hmob E hE])]
    have hterm : ∀ E ∈ U, selbergH E * y E ^ 2 = (selbergH E)⁻¹ / J ^ 2 := fun E hE => by
      dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, hsq, mul_pow]; field_simp [(hHpos E hE).ne', hJpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sq, div_mul_eq_div_div, div_self hJpos.ne', one_div]

/-! ## §2. Exact Root Count for Two Coprime Linear Forms -/

private theorem card_mod_prime_two_linear {A1 A2 r1 r2 P : (ZMod 2)[X]}
    (hPpr : Prime P) (hnd : ¬ (P ∣ A1 * A2 * (A1 * r1 + A2 * r2))) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) P.natDegree)).filter
      (fun t => P ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card = 2 := by
  have hPm := Char2Chowla.Part17a.monic_of_ne_zero hPpr.ne_zero
  have hndA1 : ¬ (P ∣ A1) := fun h => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hndA2 : ¬ (P ∣ A2) := fun h => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hndD : ¬ (P ∣ A1 * r1 + A2 * r2) := fun h => hnd (dvd_mul_of_dvd_right h _)
  obtain ⟨u1, v1, huv1⟩ := (hPpr.irreducible.coprime_iff_not_dvd.mpr hndA1).symm
  obtain ⟨u2, v2, huv2⟩ := (hPpr.irreducible.coprime_iff_not_dvd.mpr hndA2).symm
  set t1 := (u2 * r1) %ₘ P; set t2 := (u1 * r2) %ₘ P
  have ht1m : t1 ∈ Polynomial.degreeLT (ZMod 2) P.natDegree := Char2Chowla.Part17e.modByMonic_mem_degreeLT' hPm _
  have ht2m : t2 ∈ Polynomial.degreeLT (ZMod 2) P.natDegree := Char2Chowla.Part17e.modByMonic_mem_degreeLT' hPm _
  have hsol1 : P ∣ A2 * t1 + r1 := by
    have heq : A2 * t1 + r1 = A2 * (t1 - u2 * r1) + (u2 * A2 - 1) * r1 + 2 * r1 := by ring
    rw [heq, Char2Chowla.Part17d.two_eq_zero_poly, zero_mul, add_zero]
    exact dvd_add (dvd_mul_of_dvd_right (Char2Chowla.Part17e.dvd_modByMonic_sub P _) _)
      (dvd_mul_of_dvd_left ⟨-v2, by linear_combination huv2⟩ _)
  have hsol2 : P ∣ A1 * t2 + r2 := by
    have heq : A1 * t2 + r2 = A1 * (t2 - u1 * r2) + (u1 * A1 - 1) * r2 + 2 * r2 := by ring
    rw [heq, Char2Chowla.Part17d.two_eq_zero_poly, zero_mul, add_zero]
    exact dvd_add (dvd_mul_of_dvd_right (Char2Chowla.Part17e.dvd_modByMonic_sub P _) _)
      (dvd_mul_of_dvd_left ⟨-v1, by linear_combination huv1⟩ _)
  have hne12 : (⟨t1, ht1m⟩ : Polynomial.degreeLT (ZMod 2) P.natDegree) ≠ ⟨t2, ht2m⟩ := by
    intro heq
    have ht : t1 = t2 := congrArg Subtype.val heq
    have hsum : A1 * r1 + A2 * r2 = A1 * (A2 * t1 + r1) + A2 * (A1 * t1 + r2) := by
      linear_combination -(A1 * A2 * t1) * Char2Chowla.Part17d.two_eq_zero_poly
    exact hndD (hsum ▸ dvd_add (dvd_mul_of_dvd_right hsol1 _) (ht ▸ dvd_mul_of_dvd_right hsol2 _))
  have hfilt_eq : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) P.natDegree)).filter
      (fun t => P ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)) = {⟨t1, ht1m⟩, ⟨t2, ht2m⟩} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd
      rcases hPpr.dvd_or_dvd hd with h1 | h2
      · left; apply Subtype.ext
        have hdiff : P ∣ A2 * (t.1 - t1) := by
          rw [show A2 * (t.1 - t1) = (A2 * t.1 + r1) - (A2 * t1 + r1) by ring]; exact dvd_sub h1 hsol1
        exact sub_eq_zero.mp (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hPm
          (sub_mem t.2 ht1m) ((hPpr.dvd_or_dvd hdiff).resolve_left hndA2))
      · right; apply Subtype.ext
        have hdiff : P ∣ A1 * (t.1 - t2) := by
          rw [show A1 * (t.1 - t2) = (A1 * t.1 + r2) - (A1 * t2 + r2) by ring]; exact dvd_sub h2 hsol2
        exact sub_eq_zero.mp (Char2Chowla.Part17d.eq_zero_of_dvd_of_mem_degreeLT hPm
          (sub_mem t.2 ht2m) ((hPpr.dvd_or_dvd hdiff).resolve_left hndA1))
    · rintro (rfl | rfl); exact dvd_mul_of_dvd_left hsol1 _; exact dvd_mul_of_dvd_right hsol2 _
  rw [hfilt_eq, Finset.card_pair hne12]

private theorem two_lin_congr_dvd {A1 A2 r1 r2 M u v : (ZMod 2)[X]}
    (huv : M ∣ u - v) (hv : M ∣ (A2 * v + r1) * (A1 * v + r2)) :
    M ∣ (A2 * u + r1) * (A1 * u + r2) := by
  have hdiff : M ∣ (A2 * u + r1) * (A1 * u + r2) - (A2 * v + r1) * (A1 * v + r2) := by
    rw [show (A2 * u + r1) * (A1 * u + r2) - (A2 * v + r1) * (A1 * v + r2) =
      (u - v) * (A1 * A2 * (u + v) + A2 * r2 + A1 * r1) by ring]
    exact dvd_mul_of_dvd_left huv _
  simpa using dvd_add hdiff hv

private theorem card_mod_prod_two_linear {A1 A2 r1 r2 : (ZMod 2)[X]} (T : Finset (ZMod 2)[X])
    (hTpr : ∀ P ∈ T, Prime P) (hTnd : ∀ P ∈ T, ¬ (P ∣ A1 * A2 * (A1 * r1 + A2 * r2))) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (∏ P ∈ T, P).natDegree)).filter
      (fun t => (∏ P ∈ T, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card = 2 ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero]
    simp only [one_dvd, Finset.filter_true, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2,
      Polynomial.natDegree_one, pow_zero]
  | insert P T hPT ih =>
    have hPpr := hTpr P (Finset.mem_insert_self P T)
    have hPm := Char2Chowla.Part17a.monic_of_ne_zero hPpr.ne_zero
    have hTpr' : ∀ Q ∈ T, Prime Q := fun Q hQ => hTpr Q (Finset.mem_insert_of_mem hQ)
    have hTm : (∏ Q ∈ T, Q).Monic :=
      Polynomial.monic_prod_of_monic T _ (fun Q hQ => Char2Chowla.Part17a.monic_of_ne_zero (hTpr' Q hQ).ne_zero)
    have hPTcop : IsCoprime P (∏ Q ∈ T, Q) := hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
      obtain ⟨Q, hQ, hPQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hPpr hd
      exact hPT ((Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (hTpr' Q hQ) hPQ) ▸ hQ))
    rw [Finset.prod_insert hPT, Finset.card_insert_of_notMem hPT]
    set Q := ∏ q ∈ T, q
    let eCRT := Char2Chowla.Part17e.crtTwoEquiv hPm hTm hPTcop
    have hcard_crt : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (P * Q).natDegree)).filter
        (fun t => P * Q ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card =
        (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) P.natDegree)).filter
          (fun t => P ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))) ×ˢ
        ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) Q.natDegree)).filter
          (fun t => Q ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)))).card := by
      refine Finset.card_bij (fun t _ => eCRT t) ?_ (fun _ _ _ _ h => eCRT.injective h) ?_
      · intro t ht
        have hd := (Finset.mem_filter.mp ht).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            two_lin_congr_dvd (Char2Chowla.Part17e.dvd_modByMonic_sub P t.1) (dvd_trans (dvd_mul_right P Q) hd)⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            two_lin_congr_dvd (Char2Chowla.Part17e.dvd_modByMonic_sub Q t.1) (dvd_trans (dvd_mul_left Q P) hd)⟩⟩
      · intro ab hab
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
        refine ⟨eCRT.symm ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPTcop.mul_dvd ?_ ?_⟩, eCRT.apply_symm_apply ab⟩
        · have hmod : P ∣ (eCRT.symm ab).1 - ab.1.1 := by
            have heq : ab.1.1 = (eCRT.symm ab).1 %ₘ P := congrArg (fun p => p.1.1) (eCRT.apply_symm_apply ab).symm
            rw [heq]; simpa using dvd_neg.mpr (Char2Chowla.Part17e.dvd_modByMonic_sub P (eCRT.symm ab).1)
          exact two_lin_congr_dvd hmod (Finset.mem_filter.mp h1).2
        · have hmod : Q ∣ (eCRT.symm ab).1 - ab.2.1 := by
            have heq : ab.2.1 = (eCRT.symm ab).1 %ₘ Q := congrArg (fun p => p.2.1) (eCRT.apply_symm_apply ab).symm
            rw [heq]; simpa using dvd_neg.mpr (Char2Chowla.Part17e.dvd_modByMonic_sub Q (eCRT.symm ab).1)
          exact two_lin_congr_dvd hmod (Finset.mem_filter.mp h2).2
    rw [hcard_crt, Finset.card_product,
      card_mod_prime_two_linear hPpr (hTnd P (Finset.mem_insert_self P T)),
      ih hTpr' (fun Q hQ => hTnd Q (Finset.mem_insert_of_mem hQ)), pow_succ']

private theorem card_lift_degreeLT_two_linear {N : ℕ} {A1 A2 r1 r2 M : (ZMod 2)[X]}
    (hMmon : M.Monic) (hMN : M.natDegree ≤ N) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
      (fun t => M ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card =
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M.natDegree)).filter
      (fun t => M ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card * 2 ^ (N - M.natDegree) := by
  have hbij : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
      (fun t => M ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card =
      (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M.natDegree)).filter
        (fun t => M ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))) ×ˢ
      (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N - M.natDegree)))).card := by
    refine Finset.card_bij
      (fun t _ => (⟨t.1 %ₘ M, Char2Chowla.Part17e.modByMonic_mem_degreeLT' hMmon t.1⟩,
        ⟨t.1 /ₘ M, by
          rw [Polynomial.mem_degreeLT]
          by_cases hq0 : t.1 /ₘ M = 0
          · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hm_lt : (t.1 %ₘ M).degree < (M * (t.1 /ₘ M)).degree := by
              rw [Polynomial.degree_eq_natDegree (mul_ne_zero hMmon.ne_zero hq0),
                Polynomial.natDegree_mul hMmon.ne_zero hq0]
              exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (Char2Chowla.Part17e.modByMonic_mem_degreeLT' hMmon t.1))
                (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
            have hdeg_t : t.1.degree = (M * (t.1 /ₘ M)).degree := by
              conv_lhs => rw [← Polynomial.modByMonic_add_div t.1 M]
              exact Polynomial.degree_add_eq_right_of_degree_lt hm_lt
            have htlt := Polynomial.mem_degreeLT.mp t.2
            rw [hdeg_t, Polynomial.degree_eq_natDegree (mul_ne_zero hMmon.ne_zero hq0),
              Polynomial.natDegree_mul hMmon.ne_zero hq0] at htlt
            have hnat : M.natDegree + (t.1 /ₘ M).natDegree < N := WithBot.coe_lt_coe.mp htlt
            have hsub : (t.1 /ₘ M).natDegree < N - M.natDegree := by omega
            rw [Polynomial.degree_eq_natDegree hq0]; exact WithBot.coe_lt_coe.mpr hsub⟩)) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        two_lin_congr_dvd (Char2Chowla.Part17e.dvd_modByMonic_sub M t.1) (Finset.mem_filter.mp ht).2⟩,
        Finset.mem_univ _⟩
    · intro t₁ _ t₂ _ heq
      have h1 : t₁.1 %ₘ M = t₂.1 %ₘ M := congrArg (fun p => p.1.1) heq
      have h2 : t₁.1 /ₘ M = t₂.1 /ₘ M := congrArg (fun p => p.2.1) heq
      exact Subtype.ext (by rw [← Polynomial.modByMonic_add_div t₁.1 M, ← Polynomial.modByMonic_add_div t₂.1 M, h1, h2])
    · intro rq hrq
      obtain ⟨hr, _⟩ := Finset.mem_product.mp hrq
      have ht_mem : rq.1.1 + M * rq.2.1 ∈ Polynomial.degreeLT (ZMod 2) N := by
        refine add_mem (Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp rq.1.2)
          (WithBot.coe_le_coe.mpr hMN))) ?_
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : rq.2.1 = 0
        · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hqlt : rq.2.1.natDegree < N - M.natDegree := by
            have := Polynomial.mem_degreeLT.mp rq.2.2
            rw [Polynomial.degree_eq_natDegree hq0] at this; exact WithBot.coe_lt_coe.mp this
          have hsum : M.natDegree + rq.2.1.natDegree < N := by omega
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hMmon.ne_zero hq0),
            Polynomial.natDegree_mul hMmon.ne_zero hq0]; exact WithBot.coe_lt_coe.mpr hsum
      refine ⟨⟨rq.1.1 + M * rq.2.1, ht_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        two_lin_congr_dvd ⟨rq.2.1, by ring⟩ (Finset.mem_filter.mp hr).2⟩, ?_⟩
      have hrlt : rq.1.1.degree < M.degree := by
        rw [Polynomial.degree_eq_natDegree hMmon.ne_zero]; exact Polynomial.mem_degreeLT.mp rq.1.2
      have hrem : (rq.1.1 + M * rq.2.1) %ₘ M = rq.1.1 := by
        have hmul0 : (M * rq.2.1) %ₘ M = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hMmon).mpr (dvd_mul_right M rq.2.1)
        rw [Polynomial.add_modByMonic, hmul0, add_zero,
          (Polynomial.modByMonic_eq_self_iff hMmon).mpr hrlt]
      have hquo : (rq.1.1 + M * rq.2.1) /ₘ M = rq.2.1 := by
        have hdiv := Polynomial.modByMonic_add_div (rq.1.1 + M * rq.2.1) M
        rw [hrem] at hdiv; exact mul_left_cancel₀ hMmon.ne_zero (add_left_cancel hdiv)
      exact Prod.ext (Subtype.ext hrem) (Subtype.ext hquo)
  rw [hbij, Finset.card_product, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]

/-- Exact congruence count for two coprime linear forms mod `∏ S`. -/
theorem card_degreeLT_two_linear_dvd {N : ℕ} {A1 A2 r1 r2 : (ZMod 2)[X]}
    (S : Finset (ZMod 2)[X]) (hSpr : ∀ P ∈ S, Prime P)
    (hSnd : ∀ P ∈ S, ¬ (P ∣ A1 * A2 * (A1 * r1 + A2 * r2)))
    (hSN : (∑ P ∈ S, P.natDegree) ≤ N) :
    (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun t => (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card : ℝ) =
      (2 : ℝ) ^ N * selbergG S := by
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hSpr P hP).ne_zero
  set M := ∏ P ∈ S, P
  have hMmon : M.Monic := Polynomial.monic_prod_of_monic S _ hSmon
  have hMdeg : M.natDegree = ∑ P ∈ S, P.natDegree := Polynomial.natDegree_prod_of_monic S _ hSmon
  have hMN : M.natDegree ≤ N := hMdeg ▸ hSN
  rw [card_lift_degreeLT_two_linear hMmon hMN, card_mod_prod_two_linear S hSpr hSnd]
  push_cast; unfold selbergG
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hMdeg]
  have h2pow : (2 : ℝ) ^ N = (2 : ℝ) ^ (N - M.natDegree) * (2 : ℝ) ^ M.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hMN]
  rw [h2pow]; field_simp

/-! ## §3. Elementary Lower Bound on the Selberg Denominator `J` -/

private theorem union_pair_sum_eq (E : Finset (ZMod 2)[X]) :
    (∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E),
      (2 : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ))) =
    ∏ P ∈ E, ((2 + (2 : ℝ) ^ (-(P.natDegree : ℝ))) / (2 : ℝ) ^ P.natDegree) := by
  have hterm : ∀ p : Finset (ZMod 2)[X] × Finset (ZMod 2)[X], p.1 ∪ p.2 = E →
      (2 : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ)) =
      (∏ P ∈ E, ((2 : ℝ) ^ P.natDegree)⁻¹) * (∏ P ∈ p.1 ∩ p.2, (2 : ℝ) ^ (-(P.natDegree : ℝ))) := by
    intro ⟨S₁, S₂⟩ heq
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hsum_ui : (∑ P ∈ S₁, P.natDegree) + (∑ P ∈ S₂, P.natDegree) =
        (∑ P ∈ E, P.natDegree) + (∑ P ∈ S₁ ∩ S₂, P.natDegree) := by rw [← heq]; exact (Finset.sum_union_inter).symm
    rw [← Real.rpow_add h2pos]
    have hprod1 : (∏ P ∈ E, ((2 : ℝ) ^ P.natDegree)⁻¹) = (2 : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) := by
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Real.rpow_neg h2pos.le, Real.rpow_natCast]
    have hprod2 : (∏ P ∈ S₁ ∩ S₂, (2 : ℝ) ^ (-(P.natDegree : ℝ))) =
        (2 : ℝ) ^ (-((∑ P ∈ S₁ ∩ S₂, P.natDegree : ℕ) : ℝ)) := by
      simp_rw [Real.rpow_neg h2pos.le, Real.rpow_natCast]
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod1, hprod2, ← Real.rpow_add h2pos]; congr 1
    have : ((∑ P ∈ S₁, P.natDegree : ℕ) : ℝ) + ((∑ P ∈ S₂, P.natDegree : ℕ) : ℝ) =
        ((∑ P ∈ E, P.natDegree : ℕ) : ℝ) + ((∑ P ∈ S₁ ∩ S₂, P.natDegree : ℕ) : ℝ) := by exact_mod_cast hsum_ui
    linarith
  rw [Finset.sum_congr rfl (fun p hp => hterm p (Finset.mem_filter.mp hp).2), ← Finset.mul_sum]
  have hbi : (∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E),
      ∏ P ∈ p.1 ∩ p.2, (2 : ℝ) ^ (-(P.natDegree : ℝ))) =
      ∑ D ∈ E.powerset, (2 : ℝ) ^ (E \ D).card * ∏ P ∈ D, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
    have hmp : ∀ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E), p.1 ∩ p.2 ∈ E.powerset :=
      fun p hp => Finset.mem_powerset.mpr
        (Finset.inter_subset_left.trans (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1))
    rw [← Finset.sum_fiberwise_of_maps_to hmp]
    refine Finset.sum_congr rfl (fun D hD => ?_)
    have hDE := Finset.mem_powerset.mp hD
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_fib : (((E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E)).filter
        (fun p => p.1 ∩ p.2 = D)).card = 2 ^ (E \ D).card := by
      rw [← Finset.card_powerset (E \ D)]
      refine Finset.card_bij (fun p _ => p.1 \ D) ?_ ?_ ?_
      · intro ⟨S₁, S₂⟩ hp
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1) Subset.rfl)
      · intro ⟨S₁, S₂⟩ hp₁ ⟨T₁, T₂⟩ hp₂ heq
        have hD1 : S₁ ∩ S₂ = D := (Finset.mem_filter.mp hp₁).2
        have hD2 : T₁ ∩ T₂ = D := (Finset.mem_filter.mp hp₂).2
        have hU1 : S₁ ∪ S₂ = E := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hU2 : T₁ ∪ T₂ = E := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hS1T1 : S₁ = T₁ := by
          have h1 := Finset.union_sdiff_of_subset (hD1 ▸ Finset.inter_subset_left)
          have h2 := Finset.union_sdiff_of_subset (hD2 ▸ Finset.inter_subset_left)
          rw [← h1, ← h2, heq]
        have hS2T2 : S₂ = T₂ := by
          ext x
          have h1 := congrArg (fun s => x ∈ s) hU1; have h2 := congrArg (fun s => x ∈ s) hU2
          have h3 := congrArg (fun s => x ∈ s) hD1; have h4 := congrArg (fun s => x ∈ s) hD2
          simp only [Finset.mem_union, Finset.mem_inter, hS1T1] at h1 h2 h3 h4; tauto
        exact Prod.ext hS1T1 hS2T2
      · intro A hA
        have hAE := Finset.mem_powerset.mp hA
        have hdisj : Disjoint D A := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (hAE hx2)).2 hx1)
        refine ⟨(D ∪ A, E \ A), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hDE (hAE.trans Finset.sdiff_subset)),
           Finset.mem_powerset.mpr Finset.sdiff_subset⟩, ?_⟩, ?_⟩, Finset.union_sdiff_cancel_left hdisj⟩
        · ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
          constructor
          · rintro ((h | h) | ⟨h, _⟩); exact hDE h; exact (Finset.mem_sdiff.mp (hAE h)).1; exact h
          · intro hx; by_cases hxA : x ∈ A; exact Or.inl (Or.inr hxA); exact Or.inr ⟨hx, hxA⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨h1, _, hna⟩ => h1.elim id (fun h => absurd h hna),
            fun hxD => ⟨Or.inl hxD, hDE hxD, fun hxA => (Finset.mem_sdiff.mp (hAE hxA)).2 hxD⟩⟩
    exact_mod_cast hcard_fib
  rw [hbi]
  have hprod_add : (∏ P ∈ E, ((2 : ℝ) ^ (-(P.natDegree : ℝ)) + (2 : ℝ))) =
      ∑ D ∈ E.powerset, (2 : ℝ) ^ (E \ D).card * ∏ P ∈ D, (2 : ℝ) ^ (-(P.natDegree : ℝ)) := by
    rw [Finset.prod_add]; exact Finset.sum_congr rfl (fun D _ => by simp [mul_comm])
  rw [← hprod_add, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun P _ => by ring)

private theorem selberg_W_sq_le_J (z : ℕ) (B : (ZMod 2)[X]) :
    (∑ S ∈ sieveSupports (z / 2) B, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ^ 2 ≤
      ∑ E ∈ sieveSupports z B, (selbergH E)⁻¹ := by
  set U := sieveSupports z B; set h2z := z / 2
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ sieveSupports h2z B ×ˢ sieveSupports h2z B, p.1 ∪ p.2 ∈ U := by
    intro ⟨S₁, S₂⟩ hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hm1 := Finset.mem_filter.mp h1; have hm2 := Finset.mem_filter.mp h2
    have hup : ∀ S, S ⊆ sievePrimes h2z B → S ⊆ sievePrimes z B := fun S hS P hP => by
      have hm := Finset.mem_filter.mp (hS hP)
      have hs := Char2Chowla.Part17a.mem_smoothPrimes.mp hm.1
      exact Finset.mem_filter.mpr ⟨Char2Chowla.Part17a.mem_smoothPrimes.mpr ⟨hs.1, by omega⟩, hm.2⟩
    have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (hup S₁ (Finset.mem_powerset.mp hm1.1)) (hup S₂ (Finset.mem_powerset.mp hm2.1))),
      by have h1' := hm1.2; have h2' := hm2.2; dsimp only at *; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum (fun E hE => ?_)
  have hEsub : E ⊆ sievePrimes z B := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  have hfib_le : (∑ p ∈ (sieveSupports h2z B ×ˢ sieveSupports h2z B).filter (fun p => p.1 ∪ p.2 = E),
      (2 : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) * (2 : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ))) ≤
      ∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E),
        (2 : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) * (2 : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨S₁, S₂⟩ hp => ?_) (fun _ _ _ => by positivity)
    have heq := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_left),
       Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_right)⟩, heq⟩
  refine hfib_le.trans ((union_pair_sum_eq E).trans_le ?_)
  unfold selbergH; rw [← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => ?_)
  have hd : 2 ≤ P.natDegree := (Finset.mem_filter.mp (hEsub hP)).2.1
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ P.natDegree :=
    (show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hd
  have hpos1 : (0 : ℝ) < (2 : ℝ) ^ P.natDegree := by positivity
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ P.natDegree / 2 - 1 := by linarith
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_le_iff₀ hpos1,
    inv_mul_eq_div, le_div_iff₀ hpos2]
  have hinv_le : ((2 : ℝ) ^ P.natDegree)⁻¹ * (2 : ℝ) ^ P.natDegree = 1 := inv_mul_cancel₀ hpos1.ne'
  have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ P.natDegree)⁻¹ := by positivity
  nlinarith

private theorem card_monicDeg_coprime_X_X1 (d : ℕ) (hd : 2 ≤ d) :
    ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun F => ¬ (Polynomial.X ∣ F.1) ∧ ¬ (Polynomial.X + 1 ∣ F.1))).card = 2 ^ (d - 2) := by
  let mkF : Polynomial.degreeLT (ZMod 2) (d - 2) → Char2Chowla.Part16.MonicDeg d := fun q =>
    let top := Polynomial.X ^ d + Polynomial.X ^ 2 * q.1 + 1
    let c1 : ZMod 2 := 1 + top.eval 1
    let F := top + Polynomial.C c1 * Polynomial.X
    ⟨F, by
      have hqlt : (Polynomial.X ^ 2 * q.1).natDegree < d := by
        by_cases hq0 : q.1 = 0
        · rw [hq0, mul_zero, Polynomial.natDegree_zero]; omega
        · have := Polynomial.mem_degreeLT.mp q.2
          rw [Polynomial.degree_eq_natDegree hq0] at this
          have hnat : q.1.natDegree < d - 2 := WithBot.coe_lt_coe.mp this
          rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq0,
            Polynomial.natDegree_X_pow]; omega
      have hrest_lt : (Polynomial.X ^ 2 * q.1 + 1 + Polynomial.C c1 * Polynomial.X).natDegree < d :=
        lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt
          (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt hqlt (by simp; omega)))
          (lt_of_le_of_lt Polynomial.natDegree_mul_le (by simp; omega)))
      have hFeq : F = Polynomial.X ^ d + (Polynomial.X ^ 2 * q.1 + 1 + Polynomial.C c1 * Polynomial.X) := by
        dsimp only [F, top]; ring
      have hlt_deg : (Polynomial.X ^ 2 * q.1 + 1 + Polynomial.C c1 * Polynomial.X).degree <
          (Polynomial.X ^ d : (ZMod 2)[X]).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hrest_lt)
      rw [hFeq]
      exact ⟨(Polynomial.monic_X_pow d).add_of_left hlt_deg,
        by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hrest_lt),
          Polynomial.natDegree_X_pow]⟩⟩
  rw [← Char2Chowla.Part16.card_degreeLT_zmod2 (d - 2), ← Finset.card_univ]
  refine Finset.card_bij (fun F _ => ⟨(F.1.divX).divX - Polynomial.X ^ (d - 2), by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_divX, Polynomial.coeff_divX, Polynomial.coeff_X_pow]
      by_cases hjd : j = d - 2
      · subst hjd
        have hlc : F.1.coeff d = 1 := by
          have := F.2.1.leadingCoeff; rwa [Polynomial.leadingCoeff, F.2.2] at this
        rw [show d - 2 + 1 + 1 = d by omega, ite_eq_left rfl, hlc, sub_self]
      · rw [ite_eq_right hjd, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro F₁ hF₁ F₂ hF₂ heq
    have hdiv2 : (F₁.1.divX).divX = (F₂.1.divX).divX := sub_left_inj.mp (congrArg Subtype.val heq)
    have hc_ge2 : ∀ k ≥ 2, F₁.1.coeff k = F₂.1.coeff k := fun k hk => by
      have := congrArg (fun p : (ZMod 2)[X] => p.coeff (k - 2)) hdiv2
      simp only [Polynomial.coeff_divX] at this; rwa [show k - 2 + 1 + 1 = k by omega] at this
    have hnd1 := (Finset.mem_filter.mp hF₁).2; have hnd2 := (Finset.mem_filter.mp hF₂).2
    have h01 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
    have hc0_1 : F₁.1.coeff 0 = 1 := h01 _ (fun hz => hnd1.1 (Polynomial.X_dvd_iff.mpr hz))
    have hc0_2 : F₂.1.coeff 0 = 1 := h01 _ (fun hz => hnd2.1 (Polynomial.X_dvd_iff.mpr hz))
    have hev1 : F₁.1.eval 1 = 1 := h01 _ (fun hz => hnd1.2 (by
      simpa [Char2Chowla.Part17c.char2_sub_eq_add] using Polynomial.dvd_iff_isRoot.mpr hz))
    have hev2 : F₂.1.eval 1 = 1 := h01 _ (fun hz => hnd2.2 (by
      simpa [Char2Chowla.Part17c.char2_sub_eq_add] using Polynomial.dvd_iff_isRoot.mpr hz))
    have hdiff_c : ∀ k, k ≠ 1 → (F₁.1 + F₂.1).coeff k = 0 := fun k hk => by
      rw [Polynomial.coeff_add]
      by_cases hk0 : k = 0
      · subst hk0; rw [hc0_1, hc0_2]; decide
      · rw [hc_ge2 k (by omega), CharTwo.add_self_eq_zero]
    have hc1 : (F₁.1 + F₂.1).coeff 1 = 0 := by
      have hdiff_ev : (F₁.1 + F₂.1).eval 1 = 0 := by rw [Polynomial.eval_add, hev1, hev2]; decide
      have hev_sum : (F₁.1 + F₂.1).eval 1 = ∑ k ∈ Finset.range (d + 1), (F₁.1 + F₂.1).coeff k := by
        rw [Polynomial.eval_eq_sum_range' (n := d + 1) (lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
          (max_lt (by rw [F₁.2.2]; omega) (by rw [F₂.2.2]; omega)))]; simp
      rw [hev_sum, Finset.sum_eq_single 1] at hdiff_ev
      · exact hdiff_ev
      · intro k _ hk1; exact hdiff_c k hk1
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    apply Subtype.ext; apply Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp
    ext k; by_cases hk : k = 1; exact hk ▸ hc1; exact hdiff_c k hk
  · intro q _
    refine ⟨mkF q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [Polynomial.X_dvd_iff]; dsimp only [mkF]
      simp [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ d by omega]
    · intro hdvd
      have hroot : (mkF q).1.eval 1 = 0 := Polynomial.dvd_iff_isRoot.mp
        (by simpa [Char2Chowla.Part17c.char2_sub_eq_add] using hdvd)
      dsimp only [mkF] at hroot
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one] at hroot
      have h1 : ∀ a : ZMod 2, a + (1 + a) = 1 := by decide
      rw [h1] at hroot; exact one_ne_zero hroot
    · apply Subtype.ext; ext j
      rw [Polynomial.coeff_sub, Polynomial.coeff_divX, Polynomial.coeff_divX, Polynomial.coeff_X_pow]
      dsimp only [mkF]
      rw [show j + 1 + 1 = j + 2 by omega, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul, Polynomial.coeff_one, Polynomial.coeff_C_mul_X]
      simp only [show ¬ (j + 2 = 0) by omega, show ¬ (j + 2 = 1) by omega, ↓reduceIte, add_zero]
      by_cases hjd : j = d - 2
      · subst hjd; simp [show d - 2 + 2 = d by omega,
          Char2Chowla.Part17d.coeff_eq_zero_of_mem_degreeLT q.2 (le_refl _)]
      · simp [show ¬ (j + 2 = d) by omega, show ¬ (j = d - 2) by omega]

private theorem odd_square_factorization {h2z : ℕ} {F : (ZMod 2)[X]}
    (hF0 : F ≠ 0) (hX : ¬ (Polynomial.X ∣ F)) (hX1 : ¬ (Polynomial.X + 1 ∣ F))
    (hFdeg : F.natDegree ≤ h2z) :
    ∃ S ∈ sieveSupports h2z 1, ∃ G : (ZMod 2)[X], G.Monic ∧ F = (∏ P ∈ S, P) * G ^ 2 := by
  set S := (Char2Chowla.Part17a.irredSupp F).filter (fun P => Odd (Char2Chowla.Part17a.mult F P))
  set G := ∏ P ∈ Char2Chowla.Part17a.irredSupp F, P ^ (Char2Chowla.Part17a.mult F P / 2)
  have hFpr : ∀ P ∈ Char2Chowla.Part17a.irredSupp F, Prime P :=
    fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hFmon : ∀ P ∈ Char2Chowla.Part17a.irredSupp F, P.Monic :=
    fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hFpr P hP).ne_zero
  have hGm : G.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => (hFmon P hP).pow _)
  have hFeq : F = (∏ P ∈ S, P) * G ^ 2 := by
    conv_lhs => rw [Char2Chowla.Part17a.eq_prod_irredSupp hF0]
    rw [← Finset.prod_filter_mul_prod_filter_not (Char2Chowla.Part17a.irredSupp F)
      (fun P => Odd (Char2Chowla.Part17a.mult F P))]
    have hG2 : G ^ 2 = (∏ P ∈ S, P ^ (2 * (Char2Chowla.Part17a.mult F P / 2))) *
        (∏ P ∈ (Char2Chowla.Part17a.irredSupp F).filter (fun P => ¬ Odd (Char2Chowla.Part17a.mult F P)),
          P ^ (2 * (Char2Chowla.Part17a.mult F P / 2))) := by
      dsimp only [G]; rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not (Char2Chowla.Part17a.irredSupp F)
        (fun P => Odd (Char2Chowla.Part17a.mult F P))]
      congr 1 <;> refine Finset.prod_congr rfl (fun P _ => by rw [← pow_mul, mul_comm])
    rw [hG2, ← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    · refine Finset.prod_congr rfl (fun P hP => ?_)
      rw [← pow_succ']; congr 1; rcases (Finset.mem_filter.mp hP).2 with ⟨k, hk⟩; omega
    · refine Finset.prod_congr rfl (fun P hP => ?_)
      congr 1; rcases Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hP).2 with ⟨k, hk⟩; omega
  have hSUall : S ∈ sieveSupports h2z 1 := by
    have hSsub : S ⊆ sievePrimes h2z 1 := fun P hP => by
      have hm := Finset.mem_filter.mp hP; have hPr := hFpr P hm.1
      have hPF : P ∣ F := (Char2Chowla.Part17a.dvd_iff_mult_pos hPr hF0).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hm.1)
      have hPdeg2 : 2 ≤ P.natDegree := by
        have hpos := Irreducible.natDegree_pos hPr.irreducible
        by_contra hlt; have hd1 : P.natDegree = 1 := by omega
        have hPm := hFmon P hm.1
        have hP_eq : P = Polynomial.X + Polynomial.C (P.coeff 0) := by
          ext k; rcases k with _ | _ | k
          · simp
          · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]; simp
            have := hPm.leadingCoeff; rwa [Polynomial.leadingCoeff, hd1] at this
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Polynomial.coeff_X]
        rcases ((by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (P.coeff 0)) with hc0 | hc1
        · rw [hc0, map_zero, add_zero] at hP_eq; exact hX (hP_eq ▸ hPF)
        · rw [hc1, map_one] at hP_eq; exact hX1 (hP_eq ▸ hPF)
      exact Finset.mem_filter.mpr ⟨Char2Chowla.Part17a.mem_smoothPrimes.mpr
        ⟨hPr.irreducible, le_trans (Polynomial.natDegree_le_of_dvd hPF hF0) hFdeg⟩,
        hPdeg2, fun hd1 => hPr.not_isUnit (isUnit_of_dvd_one hd1)⟩
    have hSdeg : (∑ P ∈ S, P.natDegree) ≤ h2z := by
      rw [← Polynomial.natDegree_prod_of_monic S _ (fun P hP => hFmon P (Finset.mem_filter.mp hP).1)]
      exact le_trans (Polynomial.natDegree_le_of_dvd ⟨G ^ 2, hFeq⟩ hF0) hFdeg
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSdeg⟩
  exact ⟨S, hSUall, G, hGm, hFeq⟩

private theorem selberg_Uall_lower (h2z : ℕ) (hh : 2 ≤ h2z) :
    ((h2z - 1 : ℕ) : ℝ) / 8 ≤
      ∑ S ∈ sieveSupports h2z 1, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
  set Uall := sieveSupports h2z 1
  set Pairs := (Finset.Icc 2 h2z).biUnion (fun d =>
    ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
      (fun F => ¬ (Polynomial.X ∣ F.1) ∧ ¬ (Polynomial.X + 1 ∣ F.1))).image Subtype.val)
  have hlhs_eq : ((h2z - 1 : ℕ) : ℝ) / 4 = ∑ F ∈ Pairs, (2 : ℝ) ^ (-(F.natDegree : ℝ)) := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ d ∈ Finset.Icc 2 h2z,
          (∑ F ∈ ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F => ¬ (Polynomial.X ∣ F.1) ∧ ¬ (Polynomial.X + 1 ∣ F.1))).image Subtype.val,
            (2 : ℝ) ^ (-(F.natDegree : ℝ))) = 1 / 4 := fun d hd => by
        have hd2 := (Finset.mem_Icc.mp hd).1
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h),
          Finset.sum_congr rfl (fun F _ => by rw [F.2.2]), Finset.sum_const, nsmul_eq_mul,
          card_monicDeg_coprime_X_X1 d hd2, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
        push_cast
        rw [show (2 : ℝ) ^ d = (2 : ℝ) ^ (d - 2) * 4 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel hd2]]
        field_simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
        show h2z + 1 - 2 = h2z - 1 by omega]; ring
    · intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro F h1 h2
      obtain ⟨F₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨F₂, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (F₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2').symm.trans F₂.2.2))
  set Gs := (Finset.range (h2z + 1)).biUnion (fun g =>
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg g)).image Subtype.val)
  have hPairs_sub : Pairs ⊆ (Uall ×ˢ Gs).image (fun p => (∏ P ∈ p.1, P) * p.2 ^ 2) := by
    intro F hF
    obtain ⟨d, hd, hF'⟩ := Finset.mem_biUnion.mp hF; obtain ⟨Fm, hFm, rfl⟩ := Finset.mem_image.mp hF'
    have hnd := (Finset.mem_filter.mp hFm).2
    obtain ⟨S, hSU, G, hGm, hFeq⟩ := odd_square_factorization (h2z := h2z) Fm.2.1.ne_zero hnd.1 hnd.2
      (by rw [Fm.2.2]; exact (Finset.mem_Icc.mp hd).2)
    have hGdeg : G.natDegree ≤ h2z := by
      have hle : (G ^ 2).natDegree ≤ Fm.1.natDegree :=
        Polynomial.natDegree_le_of_dvd ⟨_, by rw [hFeq]; ring⟩ Fm.2.1.ne_zero
      rw [Polynomial.natDegree_pow, Fm.2.2] at hle; have := (Finset.mem_Icc.mp hd).2; omega
    exact Finset.mem_image.mpr ⟨(S, G), Finset.mem_product.mpr ⟨hSU, Finset.mem_biUnion.mpr
      ⟨G.natDegree, Finset.mem_range.mpr (by omega),
       Finset.mem_image.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _, rfl⟩⟩⟩, hFeq.symm⟩
  have hGsum : (∑ G ∈ Gs, (2 : ℝ) ^ (-(2 * G.natDegree : ℝ))) ≤ 2 := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ g ∈ Finset.range (h2z + 1),
          (∑ G ∈ (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg g)).image Subtype.val,
            (2 : ℝ) ^ (-(2 * G.natDegree : ℝ))) = (1 / 2 : ℝ) ^ g := fun g _ => by
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h),
          Finset.sum_congr rfl (fun G _ => by rw [G.2.2]), Finset.sum_const, Finset.card_univ,
          Char2Chowla.Part16.card_monic_deg_zmod2, nsmul_eq_mul,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (2 * g : ℝ) = ((2 * g : ℕ) : ℝ) by push_cast; rfl,
          Real.rpow_natCast, one_div, inv_pow,
          show (2 : ℝ) ^ (2 * g) = (2 : ℝ) ^ g * (2 : ℝ) ^ g by rw [← pow_add, two_mul]]
        push_cast; field_simp
      rw [Finset.sum_congr rfl hterm, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (h2z + 1) := by positivity
      have heq : ((1 / 2 : ℝ) ^ (h2z + 1) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ (h2z + 1) := by ring
      linarith
    · intro g₁ _ g₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro G h1 h2
      obtain ⟨G₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨G₂, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (G₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2').symm.trans G₂.2.2))
  have hbound : ((h2z - 1 : ℕ) : ℝ) / 4 ≤
      2 * ∑ S ∈ Uall, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    rw [hlhs_eq]
    set Img : Finset (ZMod 2)[X] := (Uall ×ˢ Gs).image (fun p => (∏ P ∈ p.1, P) * p.2 ^ 2)
    have hstep1 : ∑ F ∈ Pairs, (2 : ℝ) ^ (-(F.natDegree : ℝ)) ≤ ∑ F ∈ Img, (2 : ℝ) ^ (-(F.natDegree : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hPairs_sub (fun _ _ _ => Real.rpow_nonneg (by norm_num) _)
    have hstep2 : ∑ F ∈ Img, (2 : ℝ) ^ (-(F.natDegree : ℝ)) ≤
        ∑ p ∈ Uall ×ˢ Gs, (2 : ℝ) ^ (-(((∏ P ∈ p.1, P) * p.2 ^ 2).natDegree : ℝ)) :=
      Finset.sum_image_le_of_nonneg (fun _ _ => Real.rpow_nonneg (by norm_num) _)
    calc ∑ F ∈ Pairs, (2 : ℝ) ^ (-(F.natDegree : ℝ))
        ≤ ∑ p ∈ Uall ×ˢ Gs, (2 : ℝ) ^ (-(((∏ P ∈ p.1, P) * p.2 ^ 2).natDegree : ℝ)) := hstep1.trans hstep2
      _ = (∑ S ∈ Uall, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) *
          (∑ G ∈ Gs, (2 : ℝ) ^ (-(2 * G.natDegree : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun S hS => ?_); rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun G hG => ?_)
          have hSm : ∀ P ∈ S, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_mem_smoothPrimes
            (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1
          obtain ⟨g, _, hGm⟩ := Finset.mem_biUnion.mp hG; obtain ⟨Gm, _, rfl⟩ := Finset.mem_image.mp hGm
          rw [Polynomial.natDegree_mul (Polynomial.monic_prod_of_monic S _ hSm).ne_zero (Gm.2.1.pow 2).ne_zero,
            Polynomial.natDegree_prod_of_monic S _ hSm, Polynomial.natDegree_pow,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; push_cast; ring
      _ ≤ (∑ S ∈ Uall, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) * 2 :=
          mul_le_mul_of_nonneg_left hGsum (Finset.sum_nonneg (fun _ _ => by positivity))
      _ = _ := by ring
  linarith

private theorem finset_sum_le_of_inj {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : Finset β) (φ : α → β) (g : β → ℝ)
    (hmaps : ∀ a ∈ s, φ a ∈ t) (hinj : ∀ a₁ ∈ s, ∀ a₂ ∈ s, φ a₁ = φ a₂ → a₁ = a₂)
    (hnn : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, g (φ a) ≤ ∑ b ∈ t, g b := by
  rw [← Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h => hinj a₁ ha₁ a₂ ha₂ h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) (fun b hb _ => hnn b hb)

/-- Lower bound on the Selberg denominator `J = ∑_{E ∈ sieveSupports z B} (selbergH E)⁻¹`. -/
theorem selberg_J_lower_bound (z : ℕ) (hz : 4 ≤ z) {B : (ZMod 2)[X]} (hB : B ≠ 0) :
    ((z / 2 - 1 : ℕ) : ℝ) ^ 2 /
      (64 * (∏ P ∈ (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree),
        (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2) ≤
      ∑ E ∈ sieveSupports z B, (selbergH E)⁻¹ := by
  set h2z := z / 2
  set W := ∑ S ∈ sieveSupports h2z B, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))
  set Pbad := (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree)
  set Fbad := ∏ P ∈ Pbad, (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))
  have hFbad_pos : 0 < Fbad := Finset.prod_pos (fun _ _ => by positivity)
  have hUall_le : (∑ S ∈ sieveSupports h2z 1, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤ W * Fbad := by
    have hFexp : Fbad = ∑ T ∈ Pbad.powerset, (2 : ℝ) ^ (-((∑ P ∈ T, P.natDegree : ℕ) : ℝ)) := by
      unfold Fbad; rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      simp_rw [_root_.zpow_neg, zpow_natCast]
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hFexp, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    have hmaps : ∀ S ∈ sieveSupports h2z 1, (S.filter (fun P => ¬ (P ∣ B)), S.filter (fun P => P ∣ B)) ∈
        sieveSupports h2z B ×ˢ Pbad.powerset := fun S hS => by
      have hm := Finset.mem_filter.mp hS; have hS1 := Finset.mem_powerset.mp hm.1
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun P hP => ?_),
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hm.2⟩,
        Finset.mem_powerset.mpr (fun P hP => ?_)⟩
      · have hf := Finset.mem_filter.mp hP; have h1 := Finset.mem_filter.mp (hS1 hf.1)
        exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, hf.2⟩
      · have hf := Finset.mem_filter.mp hP; have h1 := Finset.mem_filter.mp (hS1 hf.1)
        have hPr := Char2Chowla.Part17a.prime_of_mem_smoothPrimes h1.1
        exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
          ((Char2Chowla.Part17a.dvd_iff_mult_pos hPr hB).mp hf.2)), h1.2.1⟩
    have hinj : ∀ S₁ ∈ sieveSupports h2z 1, ∀ S₂ ∈ sieveSupports h2z 1,
        (S₁.filter (fun P => ¬ (P ∣ B)), S₁.filter (fun P => P ∣ B)) =
        (S₂.filter (fun P => ¬ (P ∣ B)), S₂.filter (fun P => P ∣ B)) → S₁ = S₂ := fun S₁ _ S₂ _ heq => by
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
      ext P; constructor <;> intro hP
      · by_cases hd : P ∣ B
        · have h1 : P ∈ S₁.filter (fun P => P ∣ B) := Finset.mem_filter.mpr ⟨hP, hd⟩
          rw [hsnd] at h1; exact (Finset.mem_filter.mp h1).1
        · have h1 : P ∈ S₁.filter (fun P => ¬ (P ∣ B)) := Finset.mem_filter.mpr ⟨hP, hd⟩
          rw [hfst] at h1; exact (Finset.mem_filter.mp h1).1
      · by_cases hd : P ∣ B
        · have h1 : P ∈ S₂.filter (fun P => P ∣ B) := Finset.mem_filter.mpr ⟨hP, hd⟩
          rw [← hsnd] at h1; exact (Finset.mem_filter.mp h1).1
        · have h1 : P ∈ S₂.filter (fun P => ¬ (P ∣ B)) := Finset.mem_filter.mpr ⟨hP, hd⟩
          rw [← hfst] at h1; exact (Finset.mem_filter.mp h1).1
    let φ : Finset (ZMod 2)[X] → Finset (ZMod 2)[X] × Finset (ZMod 2)[X] :=
      fun S => (S.filter (fun P => ¬ (P ∣ B)), S.filter (fun P => P ∣ B))
    let g : Finset (ZMod 2)[X] × Finset (ZMod 2)[X] → ℝ :=
      fun p => (2 : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) * (2 : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ))
    calc _ = ∑ S ∈ sieveSupports h2z 1, g (φ S) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          dsimp only [g, φ]; rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
          have haddR : ((∑ P ∈ S.filter (fun P => P ∣ B), P.natDegree : ℕ) : ℝ) +
              ((∑ P ∈ S.filter (fun P => ¬ P ∣ B), P.natDegree : ℕ) : ℝ) =
              ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by
            exact_mod_cast Finset.sum_filter_add_sum_filter_not S (fun P => P ∣ B) Polynomial.natDegree
          linarith
      _ ≤ ∑ p ∈ sieveSupports h2z B ×ˢ Pbad.powerset, g p :=
          finset_sum_le_of_inj (sieveSupports h2z 1) (sieveSupports h2z B ×ˢ Pbad.powerset) φ g
            hmaps hinj (fun _ _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _))
  have hW_ge : ((h2z - 1 : ℕ) : ℝ) / (8 * Fbad) ≤ W := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Fbad)]
    linarith [(selberg_Uall_lower h2z (by omega)).trans hUall_le]
  refine (le_of_eq (by rw [div_pow, mul_pow]; norm_num)).trans
    ((pow_le_pow_left₀ (by positivity) hW_ge 2).trans (selberg_W_sq_le_J z B))

/-! ## §4. Two-Variable Polynomial Selberg Sieve Upper Bound -/

/-- **2-variable polynomial Selberg sieve upper bound** (`selberg_two_linear_sieve`). -/
theorem selberg_two_linear_sieve {N z : ℕ} (hz : 4 ≤ z) (hzN : 2 * z ≤ N)
    {A1 A2 r1 r2 : (ZMod 2)[X]} (hB : A1 * A2 * (A1 * r1 + A2 * r2) ≠ 0) :
    (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
        (fun t => Irreducible (A2 * t.1 + r1) ∧ z < (A2 * t.1 + r1).natDegree ∧
          Irreducible (A1 * t.1 + r2) ∧ z < (A1 * t.1 + r2).natDegree)).card : ℝ) ≤
      (2 : ℝ) ^ N * 64 *
        (∏ P ∈ (Char2Chowla.Part17a.irredSupp (A1 * A2 * (A1 * r1 + A2 * r2))).filter
          (fun P => 2 ≤ P.natDegree), (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2 /
        ((z / 2 - 1 : ℕ) : ℝ) ^ 2 := by
  set B := A1 * A2 * (A1 * r1 + A2 * r2)
  set U := sieveSupports z B; set J := ∑ E ∈ U, (selbergH E)⁻¹
  obtain ⟨hJpos, lam, hlam0, hquad⟩ := selberg_optimal_form z B
  set Tgood := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
    (fun t => Irreducible (A2 * t.1 + r1) ∧ z < (A2 * t.1 + r1).natDegree ∧
      Irreducible (A1 * t.1 + r2) ∧ z < (A1 * t.1 + r2).natDegree)
  have hpt_ge : ∀ t ∈ Tgood, (1 : ℝ) ≤ (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S else 0) ^ 2 := by
    intro t ht
    obtain ⟨hI1, hd1, hI2, hd2⟩ := (Finset.mem_filter.mp ht).2
    have honly : ∀ S ∈ U, ((∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)) → S = ∅ := by
      intro S hS hdvd; by_contra hne
      obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hPm := Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hPS)
      have hPpr := Char2Chowla.Part17a.prime_of_mem_smoothPrimes hPm.1
      have hPdeg := (Char2Chowla.Part17a.mem_smoothPrimes.mp hPm.1).2
      rcases hPpr.dvd_or_dvd (dvd_trans (Finset.dvd_prod_of_mem (fun Q => Q) hPS) hdvd) with h1 | h2
      · have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mp hI1) h1
        rw [heq] at hPdeg; omega
      · have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mp hI2) h2
        rw [heq] at hPdeg; omega
    have hsum1 : (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S else 0) = 1 := by
      rw [Finset.sum_eq_single ∅]
      · simp [hlam0]
      · intro S hS hne; rw [ite_eq_right (fun hd => hne (honly S hS hd))]
      · intro hnot; exact absurd (by simp [U, sieveSupports]) hnot
    rw [hsum1]; norm_num
  have hcard_le : (Tgood.card : ℝ) ≤ (2 : ℝ) ^ N * J⁻¹ := by
    calc (Tgood.card : ℝ) = ∑ _t ∈ Tgood, (1 : ℝ) := by simp
      _ ≤ ∑ t : Polynomial.degreeLT (ZMod 2) N,
            (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S else 0) ^ 2 :=
          (Finset.sum_le_sum hpt_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
      _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
            (((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) N)).filter
              (fun t => (∏ P ∈ S₁ ∪ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card : ℝ) := by
          have hsq : ∀ t : Polynomial.degreeLT (ZMod 2) N,
              (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S else 0) ^ 2 =
              ∑ S₁ ∈ U, ∑ S₂ ∈ U,
                if (∏ P ∈ S₁ ∪ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S₁ * lam S₂ else 0 := fun t => by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_); rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
            have hpr : ∀ S ∈ U, ∀ P ∈ S, Prime P := fun S hS P hP => Char2Chowla.Part17a.prime_of_mem_smoothPrimes
              (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1
            have hiff : ((∏ P ∈ S₁, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) ∧
                (∏ P ∈ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)) ↔
                (∏ P ∈ S₁ ∪ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) := by
              rw [Char2Chowla.Part17a.prod_primes_dvd_iff S₁ (hpr S₁ hS₁),
                Char2Chowla.Part17a.prod_primes_dvd_iff S₂ (hpr S₂ hS₂),
                Char2Chowla.Part17a.prod_primes_dvd_iff (S₁ ∪ S₂) (fun P hP =>
                  (Finset.mem_union.mp hP).elim (hpr S₁ hS₁ P) (hpr S₂ hS₂ P))]
              exact ⟨fun ⟨h1, h2⟩ P hP => (Finset.mem_union.mp hP).elim (h1 P) (h2 P),
                fun h => ⟨fun P hP => h P (Finset.mem_union_left _ hP), fun P hP => h P (Finset.mem_union_right _ hP)⟩⟩
            by_cases h1 : (∏ P ∈ S₁, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)
            · by_cases h2 : (∏ P ∈ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
              · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun hu => h2 (hiff.mpr hu).2)]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hu => h1 (hiff.mpr hu).1)]
          simp_rw [hsq]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun S₁ _ => ?_); rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun S₂ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm])
      _ = (2 : ℝ) ^ N * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergG (S₁ ∪ S₂) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hpr : ∀ P ∈ S₁ ∪ S₂, Prime P := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => Char2Chowla.Part17a.prime_of_mem_smoothPrimes (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)).1)
            (fun h => Char2Chowla.Part17a.prime_of_mem_smoothPrimes (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)).1)
          have hnd : ∀ P ∈ S₁ ∪ S₂, ¬ (P ∣ B) := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)).2.2)
            (fun h => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)).2.2)
          have hdeg : (∑ P ∈ S₁ ∪ S₂, P.natDegree) ≤ N := by
            have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
            have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree); omega
          rw [card_degreeLT_two_linear_dvd (S₁ ∪ S₂) hpr hnd hdeg]; ring
      _ = (2 : ℝ) ^ N * J⁻¹ := by rw [hquad]
  have hJlo := selberg_J_lower_bound z hz hB
  have hpos_num : (0 : ℝ) < ((z / 2 - 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((z / 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ z / 2 - 1)
    positivity
  have hFpos : (0 : ℝ) < 64 * (∏ P ∈ (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree),
      (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2 :=
    mul_pos (by norm_num) (pow_pos (Finset.prod_pos (fun _ _ => by positivity)) 2)
  have hJinv : J⁻¹ ≤ 64 * (∏ P ∈ (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree),
      (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2 / ((z / 2 - 1 : ℕ) : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hJpos, div_mul_eq_mul_div, one_le_div hpos_num]
    rw [div_le_iff₀ hFpos] at hJlo; linarith
  calc (Tgood.card : ℝ) ≤ (2 : ℝ) ^ N * J⁻¹ := hcard_le
    _ ≤ (2 : ℝ) ^ N * (64 * (∏ P ∈ (Char2Chowla.Part17a.irredSupp B).filter (fun P => 2 ≤ P.natDegree),
          (1 + (2 : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2 / ((z / 2 - 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hJinv (by positivity)
    _ = _ := by ring

end Char2Chowla.Part24b2B1
