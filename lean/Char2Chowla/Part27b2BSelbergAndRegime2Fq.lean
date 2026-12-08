/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27b2ABinPackAndRankinFq
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27b2B: Zero-Remainder 2-Variable Polynomial Selberg Sieve & Regime-2 Density over `K[X]`

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = qK K`):
1. Exact Selberg optimal quadratic form (`selberg_optimal_form_K`).
2. Exact 2-linear congruence root count (`card_degreeLTK_two_linear_dvd`).
3. Universal Selberg denominator lower bound (`selberg_J_lower_bound_K`) via degree-1 + odd-square
   factorization (works uniformly for all `q = 2^r ≥ 2`, giving `J ≥ ((z/2 + 1) / (16 F_B))²`).
4. Two-variable polynomial Selberg sieve (`selberg_two_linear_sieve_K`), average Euler factor
   (`sum_euler_factor_le_K`), and Regime-2 simultaneous large-prime density (`regime2_density_bound_K`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part27b2B

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Selberg Weights and Exact Quadratic Form Diagonalization -/

/-- Sieve prime set: monic irreducibles `P ∈ K[X]` with `2 ≤ deg P ≤ z` and `P ∤ B`. -/
noncomputable def sievePrimesK (K : Type*) [Field K] [Fintype K] (z : ℕ) (B : K[X]) : Finset K[X] :=
  (smoothPrimesK K z).filter (fun P => 2 ≤ P.natDegree ∧ ¬ (P ∣ B))

/-- Sieve support subsets `S ⊆ sievePrimesK K z B` with `∑_{P ∈ S} deg P ≤ z`. -/
noncomputable def sieveSupportsK (K : Type*) [Field K] [Fintype K] (z : ℕ) (B : K[X]) :
    Finset (Finset K[X]) :=
  (sievePrimesK K z B).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)

/-- Multiplicative Selberg denominator weight `h(S) = ∏_{P ∈ S} (q^{deg P} / 2 - 1)`. -/
noncomputable def selbergHK (S : Finset K[X]) : ℝ :=
  ∏ P ∈ S, ((qK K : ℝ) ^ P.natDegree / 2 - 1)

/-- Selberg divisor density `g(S) = ∏_{P ∈ S} (2 / q^{deg P})`. -/
noncomputable def selbergGK (S : Finset K[X]) : ℝ :=
  ∏ P ∈ S, (2 / (qK K : ℝ) ^ P.natDegree)

theorem selbergHK_pos {z : ℕ} {B : K[X]} {S : Finset K[X]}
    (hS : S ⊆ sievePrimesK K z B) : 0 < selbergHK S := by
  unfold selbergHK
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  refine Finset.prod_pos (fun P hP => ?_)
  have hd : 2 ≤ P.natDegree := (Finset.mem_filter.mp (hS hP)).2.1
  have h4 : (4 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (qK K : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h2q 2
      _ ≤ (qK K : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) hd
  linarith

theorem selbergGK_pos (S : Finset K[X]) : 0 < selbergGK S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  exact Finset.prod_pos (fun _ _ => by positivity)

theorem selbergGK_union_eq (S₁ S₂ : Finset K[X]) :
    selbergGK (S₁ ∪ S₂) =
      selbergGK S₁ * selbergGK S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selbergHK E := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h1 : selbergGK (S₁ ∪ S₂) * selbergGK (S₁ ∩ S₂) = selbergGK S₁ * selbergGK S₂ :=
    Finset.prod_union_inter
  have hinv : (selbergGK (S₁ ∩ S₂))⁻¹ = ∑ E ∈ (S₁ ∩ S₂).powerset, selbergHK E := by
    unfold selbergGK selbergHK
    rw [← Finset.prod_one_add (S₁ ∩ S₂), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    have hqp : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree := by positivity
    field_simp [hqp.ne']; ring
  rw [← hinv, ← h1, mul_inv_cancel_right₀ (selbergGK_pos _).ne']

private theorem selberg_mobius_inv_K (z : ℕ) (B : K[X]) (y : Finset K[X] → ℝ) :
    let U := sieveSupportsK K z B
    let lam : Finset K[X] → ℝ := fun S =>
      (selbergGK S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
    ∀ E₀ ∈ U, (∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * selbergGK S) = y E₀ := by
  intro U lam E₀ hE₀
  have hrew : ∀ S ∈ U.filter (fun S => E₀ ⊆ S),
      lam S * selbergGK S = ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := by
    intro S _; dsimp only [lam]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (selbergGK_pos S).ne', one_mul]
  rw [Finset.sum_congr rfl hrew]
  have hswap : (∑ S ∈ U.filter (fun S => E₀ ⊆ S), ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E) =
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
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun E _ => ?_)
          by_cases hE : E₀ ⊆ E
          · rw [ite_eq_left hE, Finset.mul_sum, Finset.sum_filter]
            exact Finset.sum_congr rfl (fun S _ => by split_ifs <;> ring)
          · rw [ite_eq_right hE]
            exact Finset.sum_eq_zero (fun S _ => by rw [ite_eq_right (fun ⟨h1, h2⟩ => hE (h1.trans h2))])
  rw [hswap]
  have hinner : ∀ E ∈ U.filter (fun E => E₀ ⊆ E),
      (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) = if E = E₀ then 1 else 0 := by
    intro E hE; have hEU := (Finset.mem_filter.mp hE).1; have hE₀E := (Finset.mem_filter.mp hE).2
    have hdown : U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E) = (E \ E₀).powerset.image (fun T => E₀ ∪ T) := by
      ext S; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powerset]
      constructor
      · rintro ⟨_, h1, h2⟩; exact ⟨S \ E₀, Finset.sdiff_subset_sdiff h2 Subset.rfl, Finset.union_sdiff_of_subset h1⟩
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
          refine Finset.sum_bij (fun T _ => (E \ E₀) \ T) (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset)
            (fun T₁ hT₁ T₂ hT₂ heq => by
              rw [← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₁),
                ← Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT₂), heq])
            (fun T hT => ⟨(E \ E₀) \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
              Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩)
            (fun T hT => by
              rw [hcard_eq T hT]; congr 1
              symm; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT)])
        rw [h1, Finset.prod_one_add (E \ E₀)]; exact Finset.sum_congr rfl (fun _ _ => by simp)
      rw [hrew2]; by_cases heq : E = E₀
      · subst heq; simp
      · rw [ite_eq_right heq]
        obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr (fun h => heq (Finset.Subset.antisymm h hE₀E))
        exact Finset.prod_eq_zero hx (by norm_num)
    · intro T₁ hT₁ T₂ hT₂ heq
      have hd1 : Disjoint E₀ T₁ := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₁ hx2)).2 hx1)
      have hd2 : Disjoint E₀ T₂ := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hT₂ hx2)).2 hx1)
      dsimp only at heq; rw [← Finset.union_sdiff_cancel_left hd1, ← Finset.union_sdiff_cancel_left hd2, heq]
  rw [Finset.sum_congr rfl (fun E hE => by rw [hinner E hE]), Finset.sum_eq_single E₀]
  · simp
  · intro _ _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hE₀, Subset.rfl⟩) hnot

theorem selberg_optimal_form_K (z : ℕ) (B : K[X]) :
    let U := sieveSupportsK K z B
    let J := ∑ E ∈ U, (selbergHK E)⁻¹
    0 < J ∧ ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergGK (S₁ ∪ S₂)) = J⁻¹ := by
  intro U J
  have hEmpty : (∅ : Finset K[X]) ∈ U := by simp [U, sieveSupportsK]
  have hHpos : ∀ E ∈ U, 0 < selbergHK E := fun _ hE =>
    selbergHK_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  have hJpos : 0 < J := by
    have h1 := Finset.single_le_sum (fun E hE => inv_nonneg.mpr (hHpos E hE).le) hEmpty
    have h0 : (selbergHK (K := K) ∅)⁻¹ = 1 := by simp [selbergHK]
    linarith
  let y : Finset K[X] → ℝ := fun E => (-1 : ℝ) ^ E.card / (selbergHK E * J)
  let lam : Finset K[X] → ℝ := fun S =>
    (selbergGK S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  have hmob := selberg_mobius_inv_K z B y
  refine ⟨hJpos, lam, ?_, ?_⟩
  · dsimp only [lam, y]
    rw [show selbergGK (K := K) ∅ = 1 from rfl, inv_one, one_mul,
      show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset K[X]).card) *
        ((-1 : ℝ) ^ E.card / (selbergHK E * J)) = (selbergHK E)⁻¹ / J := fun E _ => by
      simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc (-1 : ℝ) ^ E.card * ((-1 : ℝ) ^ E.card / (selbergHK E * J))
          = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (selbergHK E * J) := by ring
        _ = (selbergHK E)⁻¹ / J := by rw [hsq]; field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hJpos.ne']
  · have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergGK (S₁ ∪ S₂)) =
        ∑ E ∈ U, selbergHK E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * selbergGK S) ^ 2 := by
      simp_rw [selbergGK_union_eq]
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * (selbergGK S₁ * selbergGK S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selbergHK E) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then selbergHK E * (lam S₁ * selbergGK S₁) * (lam S₂ * selbergGK S₂) else 0 := by
        intro S₁ hS₁ S₂ _; rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_filter]
        have hsub : (S₁ ∩ S₂).powerset ⊆ U := fun E hE => by
          have hm1 := Finset.mem_filter.mp hS₁
          have hES₁ : E ⊆ S₁ := (Finset.mem_powerset.mp hE).trans Finset.inter_subset_left
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hES₁.trans (Finset.mem_powerset.mp hm1.1)),
            (Finset.sum_le_sum_of_subset_of_nonneg hES₁ (fun _ _ _ => Nat.zero_le _)).trans hm1.2⟩
        have hfeq : U.filter (fun E => E ⊆ S₁ ∧ E ⊆ S₂) = (S₁ ∩ S₂).powerset := by
          ext E; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub (Finset.mem_powerset.mpr (Finset.subset_inter h.1 h.2)), h⟩⟩
        rw [hfeq]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      calc _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, ∑ E ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selbergHK E * (lam S₁ * selbergGK S₁) * (lam S₂ * selbergGK S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selbergHK E * (lam S₁ * selbergGK S₁) * (lam S₂ * selbergGK S₂) else 0 := by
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
    have hterm : ∀ E ∈ U, selbergHK E * y E ^ 2 = (selbergHK E)⁻¹ / J ^ 2 := fun E hE => by
      dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, hsq, mul_pow]; field_simp [(hHpos E hE).ne', hJpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sq, div_mul_eq_div_div, div_self hJpos.ne', one_div]

/-! ## §2. Exact Root Count for Two Coprime Linear Forms over `K[X]` -/

omit [Fintype K] [CharP K 2] in
private theorem modByMonic_mem_degreeLTK {M : K[X]} (hMm : M.Monic) (p : K[X]) :
    p %ₘ M ∈ Polynomial.degreeLT K M.natDegree := by
  rw [Polynomial.mem_degreeLT]
  by_cases hM1 : M = 1
  · rw [hM1, Polynomial.modByMonic_one, Polynomial.degree_zero, Polynomial.natDegree_one]
    exact WithBot.bot_lt_coe 0
  · by_cases h0 : p %ₘ M = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr (Polynomial.natDegree_modByMonic_lt p hMm hM1)

omit [Fintype K] [CharP K 2] in
private theorem dvd_modByMonic_sub_K (M p : K[X]) : M ∣ p %ₘ M - p :=
  ⟨-(p /ₘ M), by linear_combination Polynomial.modByMonic_add_div p M⟩

private theorem card_mod_prime_two_linear_K {A1 A2 r1 r2 P : K[X]}
    (hPm : P.Monic) (hPpr : Prime P) (hnd : ¬ (P ∣ A1 * A2 * (A1 * r1 + A2 * r2))) :
    let : Fintype (Polynomial.degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
    ((Finset.univ : Finset (Polynomial.degreeLT K P.natDegree)).filter
      (fun t => P ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card = 2 := by
  let : Fintype (Polynomial.degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
  have hndA1 : ¬ P ∣ A1 := fun h => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
  have hndA2 : ¬ P ∣ A2 := fun h => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)
  have hndD : ¬ P ∣ A1 * r1 + A2 * r2 := fun h => hnd (dvd_mul_of_dvd_right h _)
  obtain ⟨u1, v1, huv1⟩ := (hPpr.irreducible.coprime_iff_not_dvd.mpr hndA1).symm
  obtain ⟨u2, v2, huv2⟩ := (hPpr.irreducible.coprime_iff_not_dvd.mpr hndA2).symm
  set t1 := (u2 * r1) %ₘ P; set t2 := (u1 * r2) %ₘ P
  have ht1m : t1 ∈ Polynomial.degreeLT K P.natDegree := modByMonic_mem_degreeLTK hPm _
  have ht2m : t2 ∈ Polynomial.degreeLT K P.natDegree := modByMonic_mem_degreeLTK hPm _
  have hsol1 : P ∣ A2 * t1 + r1 := by
    rw [show A2 * t1 + r1 = A2 * (t1 - u2 * r1) + (u2 * A2 - 1) * r1 + 2 * r1 by ring,
      two_eq_zero_polyK, zero_mul, add_zero]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_modByMonic_sub_K P _) _)
      (dvd_mul_of_dvd_left ⟨-v2, by linear_combination huv2⟩ _)
  have hsol2 : P ∣ A1 * t2 + r2 := by
    rw [show A1 * t2 + r2 = A1 * (t2 - u1 * r2) + (u1 * A1 - 1) * r2 + 2 * r2 by ring,
      two_eq_zero_polyK, zero_mul, add_zero]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_modByMonic_sub_K P _) _)
      (dvd_mul_of_dvd_left ⟨-v1, by linear_combination huv1⟩ _)
  have hne12 : (⟨t1, ht1m⟩ : Polynomial.degreeLT K P.natDegree) ≠ ⟨t2, ht2m⟩ := by
    intro heq; have ht : t1 = t2 := congrArg Subtype.val heq
    have hsum : A1 * r1 + A2 * r2 = A1 * (A2 * t1 + r1) + A2 * (A1 * t1 + r2) := by
      linear_combination -(A1 * A2 * t1) * (two_eq_zero_polyK (K := K))
    exact hndD (hsum ▸ dvd_add (dvd_mul_of_dvd_right hsol1 _) (ht ▸ dvd_mul_of_dvd_right hsol2 _))
  have hfilt_eq : (Finset.univ : Finset (Polynomial.degreeLT K P.natDegree)).filter
      (fun t => P ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)) = {⟨t1, ht1m⟩, ⟨t2, ht2m⟩} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
      · left; apply Subtype.ext
        have hdiff : P ∣ A2 * (t.1 - t1) := by
          rw [show A2 * (t.1 - t1) = (A2 * t.1 + r1) - (A2 * t1 + r1) by ring]; exact dvd_sub h1 hsol1
        exact sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hPm (sub_mem t.2 ht1m) ((hPpr.dvd_or_dvd hdiff).resolve_left hndA2))
      · right; apply Subtype.ext
        have hdiff : P ∣ A1 * (t.1 - t2) := by
          rw [show A1 * (t.1 - t2) = (A1 * t.1 + r2) - (A1 * t2 + r2) by ring]; exact dvd_sub h2 hsol2
        exact sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hPm (sub_mem t.2 ht2m) ((hPpr.dvd_or_dvd hdiff).resolve_left hndA1))
    · rintro (rfl | rfl); exact dvd_mul_of_dvd_left hsol1 _; exact dvd_mul_of_dvd_right hsol2 _
  change ((Finset.univ : Finset (Polynomial.degreeLT K P.natDegree)).filter
      (fun t => P ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card = 2
  rw [hfilt_eq, Finset.card_pair hne12]

omit [Fintype K] [CharP K 2] in
private theorem two_lin_congr_dvd_K {A1 A2 r1 r2 M u v : K[X]}
    (huv : M ∣ u - v) (hv : M ∣ (A2 * v + r1) * (A1 * v + r2)) :
    M ∣ (A2 * u + r1) * (A1 * u + r2) := by
  have hdiff : M ∣ (A2 * u + r1) * (A1 * u + r2) - (A2 * v + r1) * (A1 * v + r2) := by
    rw [show (A2 * u + r1) * (A1 * u + r2) - (A2 * v + r1) * (A1 * v + r2) =
      (u - v) * (A1 * A2 * (u + v) + A2 * r2 + A1 * r1) by ring]
    exact dvd_mul_of_dvd_left huv _
  simpa using dvd_add hdiff hv

private theorem card_mod_prod_two_linear_K {A1 A2 r1 r2 : K[X]} (T : Finset K[X])
    (hTmon : ∀ P ∈ T, P.Monic) (hTpr : ∀ P ∈ T, Prime P)
    (hTnd : ∀ P ∈ T, ¬ (P ∣ A1 * A2 * (A1 * r1 + A2 * r2))) :
    letI : Fintype (Polynomial.degreeLT K (∏ P ∈ T, P).natDegree) := fintypeDegreeLTK K _
    ((Finset.univ : Finset (Polynomial.degreeLT K (∏ P ∈ T, P).natDegree)).filter
      (fun t => (∏ P ∈ T, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card = 2 ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    let : Fintype (Polynomial.degreeLT K (∏ P ∈ (∅ : Finset K[X]), P).natDegree) := fintypeDegreeLTK K _
    have hfilt : (Finset.univ : Finset (Polynomial.degreeLT K (∏ P ∈ (∅ : Finset K[X]), P).natDegree)).filter
        (fun t => (∏ P ∈ (∅ : Finset K[X]), P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)) = Finset.univ := by
      ext t; simp [Finset.prod_empty]
    rw [hfilt, Finset.card_univ, card_degreeLTK, Finset.prod_empty, Finset.card_empty,
      Polynomial.natDegree_one, pow_zero, pow_zero]
  | insert P T hPT ih =>
    have hPm := hTmon P (Finset.mem_insert_self P T)
    have hPpr := hTpr P (Finset.mem_insert_self P T)
    have hTmon' : ∀ Q ∈ T, Q.Monic := fun Q hQ => hTmon Q (Finset.mem_insert_of_mem hQ)
    have hTpr' : ∀ Q ∈ T, Prime Q := fun Q hQ => hTpr Q (Finset.mem_insert_of_mem hQ)
    have hTm : (∏ Q ∈ T, Q).Monic := Polynomial.monic_prod_of_monic T _ hTmon'
    have hPTcop : IsCoprime P (∏ Q ∈ T, Q) := IsCoprime.prod_right (fun Q hQ =>
      hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hPT ((monic_prime_dvd_prime_eq hPm (hTmon' Q hQ) hPpr (hTpr' Q hQ) hd) ▸ hQ)))
    rw [Finset.prod_insert hPT, Finset.card_insert_of_notMem hPT]
    set Q := ∏ q ∈ T, q
    let : Fintype (Polynomial.degreeLT K (P * Q).natDegree) := fintypeDegreeLTK K _
    let : Fintype (Polynomial.degreeLT K P.natDegree) := fintypeDegreeLTK K _
    let : Fintype (Polynomial.degreeLT K Q.natDegree) := fintypeDegreeLTK K _
    let fwd : Polynomial.degreeLT K (P * Q).natDegree →
        Polynomial.degreeLT K P.natDegree × Polynomial.degreeLT K Q.natDegree :=
      fun t => (⟨t.1 %ₘ P, modByMonic_mem_degreeLTK hPm t.1⟩, ⟨t.1 %ₘ Q, modByMonic_mem_degreeLTK hTm t.1⟩)
    have hfwd_inj : Function.Injective fwd := by
      intro a b hab
      have h1 : a.1 %ₘ P = b.1 %ₘ P := congrArg (fun p => p.1.1) hab
      have h2 : a.1 %ₘ Q = b.1 %ₘ Q := congrArg (fun p => p.2.1) hab
      have hd1 : P ∣ a.1 - b.1 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mp
        (by rw [Polynomial.sub_modByMonic, h1, sub_self])
      have hd2 : Q ∣ a.1 - b.1 := (Polynomial.modByMonic_eq_zero_iff_dvd hTm).mp
        (by rw [Polynomial.sub_modByMonic, h2, sub_self])
      exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK (hPm.mul hTm)
        (sub_mem a.2 b.2) (hPTcop.mul_dvd hd1 hd2)))
    have hcard_eq : Fintype.card (Polynomial.degreeLT K (P * Q).natDegree) =
        Fintype.card (Polynomial.degreeLT K P.natDegree × Polynomial.degreeLT K Q.natDegree) := by
      rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK,
        Polynomial.natDegree_mul hPm.ne_zero hTm.ne_zero, pow_add]
    let eCRT := Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, hcard_eq⟩)
    have hcard_crt : ((Finset.univ : Finset (Polynomial.degreeLT K (P * Q).natDegree)).filter
        (fun t => P * Q ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card =
        (((Finset.univ : Finset (Polynomial.degreeLT K P.natDegree)).filter
          (fun t => P ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))) ×ˢ
        ((Finset.univ : Finset (Polynomial.degreeLT K Q.natDegree)).filter
          (fun t => Q ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)))).card := by
      refine Finset.card_bij (fun t _ => eCRT t) ?_ (fun _ _ _ _ h => eCRT.injective h) ?_
      · intro t ht; have hd := (Finset.mem_filter.mp ht).2
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, two_lin_congr_dvd_K (dvd_modByMonic_sub_K P t.1) (dvd_trans (dvd_mul_right P Q) hd)⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ _, two_lin_congr_dvd_K (dvd_modByMonic_sub_K Q t.1) (dvd_trans (dvd_mul_left Q P) hd)⟩⟩
      · intro ab hab; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hab
        refine ⟨eCRT.symm ab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPTcop.mul_dvd ?_ ?_⟩, eCRT.apply_symm_apply ab⟩
        · have heq : ab.1.1 = (eCRT.symm ab).1 %ₘ P := congrArg (fun p => p.1.1) (eCRT.apply_symm_apply ab).symm
          exact two_lin_congr_dvd_K (by rw [heq]; simpa using dvd_neg.mpr (dvd_modByMonic_sub_K P _)) (Finset.mem_filter.mp h1).2
        · have heq : ab.2.1 = (eCRT.symm ab).1 %ₘ Q := congrArg (fun p => p.2.1) (eCRT.apply_symm_apply ab).symm
          exact two_lin_congr_dvd_K (by rw [heq]; simpa using dvd_neg.mpr (dvd_modByMonic_sub_K Q _)) (Finset.mem_filter.mp h2).2
    rw [hcard_crt, Finset.card_product,
      card_mod_prime_two_linear_K hPm hPpr (hTnd P (Finset.mem_insert_self P T)),
      ih hTmon' hTpr' (fun Q hQ => hTnd Q (Finset.mem_insert_of_mem hQ)), pow_succ']

omit [CharP K 2] in
private theorem card_lift_degreeLTK_two_linear {N : ℕ} {A1 A2 r1 r2 M : K[X]}
    (hMmon : M.Monic) (hMN : M.natDegree ≤ N) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    letI : Fintype (Polynomial.degreeLT K M.natDegree) := fintypeDegreeLTK K M.natDegree
    ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
      (fun t => M ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card =
    ((Finset.univ : Finset (Polynomial.degreeLT K M.natDegree)).filter
      (fun t => M ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card * qK K ^ (N - M.natDegree) := by
  let : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  let : Fintype (Polynomial.degreeLT K M.natDegree) := fintypeDegreeLTK K M.natDegree
  let : Fintype (Polynomial.degreeLT K (N - M.natDegree)) := fintypeDegreeLTK K _
  have hbij : ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
      (fun t => M ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card =
      (((Finset.univ : Finset (Polynomial.degreeLT K M.natDegree)).filter
        (fun t => M ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))) ×ˢ
      (Finset.univ : Finset (Polynomial.degreeLT K (N - M.natDegree)))).card := by
    refine Finset.card_bij
      (fun t _ => (⟨t.1 %ₘ M, modByMonic_mem_degreeLTK hMmon t.1⟩,
        ⟨t.1 /ₘ M, by
          rw [Polynomial.mem_degreeLT]; by_cases hq0 : t.1 /ₘ M = 0
          · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hm_lt : (t.1 %ₘ M).degree < (M * (t.1 /ₘ M)).degree := by
              rw [Polynomial.degree_eq_natDegree (mul_ne_zero hMmon.ne_zero hq0),
                Polynomial.natDegree_mul hMmon.ne_zero hq0]
              exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (modByMonic_mem_degreeLTK hMmon t.1))
                (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
            have hdeg_t : t.1.degree = (M * (t.1 /ₘ M)).degree := by
              conv_lhs => rw [← Polynomial.modByMonic_add_div t.1 M]
              exact Polynomial.degree_add_eq_right_of_degree_lt hm_lt
            have htlt := Polynomial.mem_degreeLT.mp t.2
            rw [hdeg_t, Polynomial.degree_eq_natDegree (mul_ne_zero hMmon.ne_zero hq0),
              Polynomial.natDegree_mul hMmon.ne_zero hq0] at htlt
            have hnat : M.natDegree + (t.1 /ₘ M).natDegree < N := WithBot.coe_lt_coe.mp htlt
            rw [Polynomial.degree_eq_natDegree hq0]; exact_mod_cast (show (t.1 /ₘ M).natDegree < N - M.natDegree by omega)⟩)) ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        two_lin_congr_dvd_K (dvd_modByMonic_sub_K M t.1) (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _⟩
    · intro t₁ _ t₂ _ heq
      have h1 : t₁.1 %ₘ M = t₂.1 %ₘ M := congrArg (fun p => p.1.1) heq
      have h2 : t₁.1 /ₘ M = t₂.1 /ₘ M := congrArg (fun p => p.2.1) heq
      exact Subtype.ext (by rw [← Polynomial.modByMonic_add_div t₁.1 M, ← Polynomial.modByMonic_add_div t₂.1 M, h1, h2])
    · intro rq hrq; obtain ⟨hr, _⟩ := Finset.mem_product.mp hrq
      have ht_mem : rq.1.1 + M * rq.2.1 ∈ Polynomial.degreeLT K N := by
        refine add_mem (Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp rq.1.2)
          (WithBot.coe_le_coe.mpr hMN))) ?_
        rw [Polynomial.mem_degreeLT]; by_cases hq0 : rq.2.1 = 0
        · rw [hq0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hqlt : rq.2.1.natDegree < N - M.natDegree := by
            have := Polynomial.mem_degreeLT.mp rq.2.2; rw [Polynomial.degree_eq_natDegree hq0] at this
            exact WithBot.coe_lt_coe.mp this
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero hMmon.ne_zero hq0),
            Polynomial.natDegree_mul hMmon.ne_zero hq0]
          exact_mod_cast (show M.natDegree + rq.2.1.natDegree < N by omega)
      refine ⟨⟨rq.1.1 + M * rq.2.1, ht_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        two_lin_congr_dvd_K ⟨rq.2.1, by ring⟩ (Finset.mem_filter.mp hr).2⟩, ?_⟩
      have hrlt : rq.1.1.degree < M.degree := by
        rw [Polynomial.degree_eq_natDegree hMmon.ne_zero]; exact Polynomial.mem_degreeLT.mp rq.1.2
      have hrem : (rq.1.1 + M * rq.2.1) %ₘ M = rq.1.1 := by
        rw [Polynomial.add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd hMmon).mpr (dvd_mul_right M rq.2.1),
          add_zero, (Polynomial.modByMonic_eq_self_iff hMmon).mpr hrlt]
      have hquo : (rq.1.1 + M * rq.2.1) /ₘ M = rq.2.1 := by
        have hdiv := Polynomial.modByMonic_add_div (rq.1.1 + M * rq.2.1) M
        rw [hrem] at hdiv; exact mul_left_cancel₀ hMmon.ne_zero (add_left_cancel hdiv)
      exact Prod.ext (Subtype.ext hrem) (Subtype.ext hquo)
  rw [hbij, Finset.card_product, Finset.card_univ, card_degreeLTK]

theorem card_degreeLTK_two_linear_dvd {N : ℕ} {A1 A2 r1 r2 : K[X]}
    (S : Finset K[X]) (hSmon : ∀ P ∈ S, P.Monic) (hSpr : ∀ P ∈ S, Prime P)
    (hSnd : ∀ P ∈ S, ¬ (P ∣ A1 * A2 * (A1 * r1 + A2 * r2))) (hSN : (∑ P ∈ S, P.natDegree) ≤ N) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    (((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
        (fun t => (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card : ℝ) =
      (qK K : ℝ) ^ N * selbergGK S := by
  let : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set M := ∏ P ∈ S, P
  have hMmon : M.Monic := Polynomial.monic_prod_of_monic S _ hSmon
  have hMdeg : M.natDegree = ∑ P ∈ S, P.natDegree := Polynomial.natDegree_prod_of_monic S _ hSmon
  have hMN : M.natDegree ≤ N := hMdeg ▸ hSN
  rw [card_lift_degreeLTK_two_linear hMmon hMN, card_mod_prod_two_linear_K S hSmon hSpr hSnd]
  push_cast; unfold selbergGK
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum, ← hMdeg]
  have hqpow : (qK K : ℝ) ^ N = (qK K : ℝ) ^ (N - M.natDegree) * (qK K : ℝ) ^ M.natDegree := by
    rw [← pow_add, Nat.sub_add_cancel hMN]
  rw [hqpow]; field_simp [hqpos.ne']

/-! ## §3. Universal Lower Bound on the Selberg Denominator `J` over Every `K` -/

private theorem union_pair_sum_eq_K (E : Finset K[X]) :
    (∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E),
      (qK K : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) *
        (qK K : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ))) =
    ∏ P ∈ E, ((2 + (qK K : ℝ) ^ (-(P.natDegree : ℝ))) / (qK K : ℝ) ^ P.natDegree) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hterm : ∀ p : Finset K[X] × Finset K[X], p.1 ∪ p.2 = E →
      (qK K : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) * (qK K : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ)) =
      (∏ P ∈ E, ((qK K : ℝ) ^ P.natDegree)⁻¹) * (∏ P ∈ p.1 ∩ p.2, (qK K : ℝ) ^ (-(P.natDegree : ℝ))) := by
    intro ⟨S₁, S₂⟩ heq
    have hsum_ui : (∑ P ∈ S₁, P.natDegree) + (∑ P ∈ S₂, P.natDegree) =
        (∑ P ∈ E, P.natDegree) + (∑ P ∈ S₁ ∩ S₂, P.natDegree) := by rw [← heq]; exact Finset.sum_union_inter.symm
    rw [← Real.rpow_add hqpos]
    have hprod1 : (∏ P ∈ E, ((qK K : ℝ) ^ P.natDegree)⁻¹) = (qK K : ℝ) ^ (-((∑ P ∈ E, P.natDegree : ℕ) : ℝ)) := by
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Real.rpow_neg hqpos.le, Real.rpow_natCast]
    have hprod2 : (∏ P ∈ S₁ ∩ S₂, (qK K : ℝ) ^ (-(P.natDegree : ℝ))) =
        (qK K : ℝ) ^ (-((∑ P ∈ S₁ ∩ S₂, P.natDegree : ℕ) : ℝ)) := by
      simp_rw [Real.rpow_neg hqpos.le, Real.rpow_natCast]; rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    rw [hprod1, hprod2, ← Real.rpow_add hqpos]; congr 1
    have : ((∑ P ∈ S₁, P.natDegree : ℕ) : ℝ) + ((∑ P ∈ S₂, P.natDegree : ℕ) : ℝ) =
        ((∑ P ∈ E, P.natDegree : ℕ) : ℝ) + ((∑ P ∈ S₁ ∩ S₂, P.natDegree : ℕ) : ℝ) := by exact_mod_cast hsum_ui
    linarith
  rw [Finset.sum_congr rfl (fun p hp => hterm p (Finset.mem_filter.mp hp).2), ← Finset.mul_sum]
  have hbi : (∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E),
      ∏ P ∈ p.1 ∩ p.2, (qK K : ℝ) ^ (-(P.natDegree : ℝ))) =
      ∑ D ∈ E.powerset, (2 : ℝ) ^ (E \ D).card * ∏ P ∈ D, (qK K : ℝ) ^ (-(P.natDegree : ℝ)) := by
    have hmp : ∀ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E), p.1 ∩ p.2 ∈ E.powerset :=
      fun p hp => Finset.mem_powerset.mpr
        (Finset.inter_subset_left.trans (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1))
    rw [← Finset.sum_fiberwise_of_maps_to hmp]; refine Finset.sum_congr rfl (fun D hD => ?_)
    have hDE := Finset.mem_powerset.mp hD
    rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const, nsmul_eq_mul]; congr 1
    have hcard_fib : (((E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E)).filter
        (fun p => p.1 ∩ p.2 = D)).card = 2 ^ (E \ D).card := by
      rw [← Finset.card_powerset (E \ D)]; refine Finset.card_bij (fun p _ => p.1 \ D) ?_ ?_ ?_
      · intro ⟨_, _⟩ hp
        exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff
          (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1) Subset.rfl)
      · intro ⟨S₁, S₂⟩ hp₁ ⟨T₁, T₂⟩ hp₂ heq
        have hD1 := (Finset.mem_filter.mp hp₁).2; have hD2 := (Finset.mem_filter.mp hp₂).2
        have hU1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        have hU2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
        have hS1T1 : S₁ = T₁ := by
          have h1 : D ⊆ S₁ := hD1 ▸ Finset.inter_subset_left
          have h2 : D ⊆ T₁ := hD2 ▸ Finset.inter_subset_left
          rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
        have hS2T2 : S₂ = T₂ := by
          ext x
          have h1 := congrArg (fun s => x ∈ s) hU1; have h2 := congrArg (fun s => x ∈ s) hU2
          have h3 := congrArg (fun s => x ∈ s) hD1; have h4 := congrArg (fun s => x ∈ s) hD2
          simp only [Finset.mem_union, Finset.mem_inter, hS1T1] at h1 h2 h3 h4; tauto
        exact Prod.ext hS1T1 hS2T2
      · intro A hA; have hAE := Finset.mem_powerset.mp hA
        have hdisj : Disjoint D A := Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_sdiff.mp (hAE hx2)).2 hx1)
        refine ⟨(D ∪ A, E \ A), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (Finset.union_subset hDE (hAE.trans Finset.sdiff_subset)),
           Finset.mem_powerset.mpr Finset.sdiff_subset⟩, ?_⟩, ?_⟩, Finset.union_sdiff_cancel_left hdisj⟩
        · ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun h => h.elim (fun h' => h'.elim (fun hd => hDE hd) (fun ha => (Finset.mem_sdiff.mp (hAE ha)).1)) (fun h' => h'.1),
            fun hx => by by_cases hxA : x ∈ A; exact Or.inl (Or.inr hxA); exact Or.inr ⟨hx, hxA⟩⟩
        · ext x; simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨h1, _, hna⟩ => h1.elim id (fun h => absurd h hna),
            fun hxD => ⟨Or.inl hxD, hDE hxD, fun hxA => (Finset.mem_sdiff.mp (hAE hxA)).2 hxD⟩⟩
    exact_mod_cast hcard_fib
  rw [hbi]
  have hprod_add : (∏ P ∈ E, ((qK K : ℝ) ^ (-(P.natDegree : ℝ)) + (2 : ℝ))) =
      ∑ D ∈ E.powerset, (2 : ℝ) ^ (E \ D).card * ∏ P ∈ D, (qK K : ℝ) ^ (-(P.natDegree : ℝ)) := by
    rw [Finset.prod_add]; exact Finset.sum_congr rfl (fun _ _ => by simp [mul_comm])
  rw [← hprod_add, ← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl (fun _ _ => by ring)

private theorem selberg_W_sq_le_J_K (z : ℕ) (B : K[X]) :
    (∑ S ∈ sieveSupportsK K (z / 2) B, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ^ 2 ≤
      ∑ E ∈ sieveSupportsK K z B, (selbergHK E)⁻¹ := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  set U := sieveSupportsK K z B; set h2z := z / 2
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
  have hmaps : ∀ p ∈ sieveSupportsK K h2z B ×ˢ sieveSupportsK K h2z B, p.1 ∪ p.2 ∈ U := by
    intro ⟨S₁, S₂⟩ hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have hm1 := Finset.mem_filter.mp h1; have hm2 := Finset.mem_filter.mp h2
    have hup : ∀ S, S ⊆ sievePrimesK K h2z B → S ⊆ sievePrimesK K z B := fun S hS P hP => by
      have hm := Finset.mem_filter.mp (hS hP); have hs := mem_smoothPrimesK_iff.mp hm.1
      exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hs.1, hs.2.1, by omega⟩, hm.2⟩
    have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (hup S₁ (Finset.mem_powerset.mp hm1.1)) (hup S₂ (Finset.mem_powerset.mp hm2.1))),
      by have h1' := hm1.2; have h2' := hm2.2; dsimp only at *; omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_le_sum (fun E hE => ?_)
  have hEsub : E ⊆ sievePrimesK K z B := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
  have hfib_le : (∑ p ∈ (sieveSupportsK K h2z B ×ˢ sieveSupportsK K h2z B).filter (fun p => p.1 ∪ p.2 = E),
      (qK K : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) * (qK K : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ))) ≤
      ∑ p ∈ (E.powerset ×ˢ E.powerset).filter (fun p => p.1 ∪ p.2 = E),
        (qK K : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) * (qK K : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨_, _⟩ hp => ?_) (fun _ _ _ => by positivity)
    have heq := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_left),
       Finset.mem_powerset.mpr (heq ▸ Finset.subset_union_right)⟩, heq⟩
  refine hfib_le.trans ((union_pair_sum_eq_K E).trans_le ?_)
  unfold selbergHK; rw [← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P hP => ?_)
  have hd : 2 ≤ P.natDegree := (Finset.mem_filter.mp (hEsub hP)).2.1
  have h4 : (4 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (qK K : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h2q 2
      _ ≤ (qK K : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) hd
  have hpos1 : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree := by positivity
  have hpos2 : (0 : ℝ) < (qK K : ℝ) ^ P.natDegree / 2 - 1 := by linarith
  rw [Real.rpow_neg hqpos.le, Real.rpow_natCast, div_le_iff₀ hpos1, inv_mul_eq_div, le_div_iff₀ hpos2]
  have hinv_le : ((qK K : ℝ) ^ P.natDegree)⁻¹ * (qK K : ℝ) ^ P.natDegree = 1 := inv_mul_cancel₀ hpos1.ne'
  have hinv_nn : (0 : ℝ) ≤ ((qK K : ℝ) ^ P.natDegree)⁻¹ := by positivity
  nlinarith

omit [CharP K 2] in
/-- Every monic polynomial of degree `≤ h2z` factors as `L * (∏ P ∈ S, P) * G²` with `L`
degree-1-smooth, `S ∈ sieveSupportsK K h2z 1`, and `G` monic of degree `≤ h2z`. -/
private theorem selberg_AllF_cover_K (h2z : ℕ) :
    let AllF : Finset K[X] := (Finset.range (h2z + 1)).biUnion (fun d =>
      letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
      (Finset.univ : Finset (MonicDegK K d)).image Subtype.val)
    let Deg1 : Finset K[X] := (Finset.univ : Finset (K → Fin (h2z + 1))).image
      (fun e => ∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1)
    AllF ⊆ (Deg1 ×ˢ sieveSupportsK K h2z 1 ×ˢ AllF).image
      (fun p => p.1 * (∏ P ∈ p.2.1, P) * p.2.2 ^ 2) := by
  intro AllF Deg1 F hF
  obtain ⟨d, hd, hFm'⟩ := Finset.mem_biUnion.mp hF; obtain ⟨Fm, _, rfl⟩ := Finset.mem_image.mp hFm'
  have hFd : Fm.1.natDegree ≤ h2z := by rw [Fm.2.2]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  set S₁ := (irredSuppK Fm.1).filter (fun P => P.natDegree = 1)
  set S₂ := (irredSuppK Fm.1).filter (fun P => 2 ≤ P.natDegree)
  set S := S₂.filter (fun P => Odd (multK Fm.1 P))
  set G := ∏ P ∈ S₂, P ^ (multK Fm.1 P / 2)
  let e : K → Fin (h2z + 1) := fun a =>
    ⟨multK Fm.1 (Polynomial.X + Polynomial.C a), by
      have hle : multK Fm.1 (Polynomial.X + Polynomial.C a) ≤ Fm.1.natDegree := by
        have hdvd := (pow_dvd_iff_multK_le (Polynomial.monic_X_add_C a)
          (UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.irreducible_of_degree_eq_one
            (by rw [Polynomial.degree_eq_natDegree (Polynomial.monic_X_add_C a).ne_zero, Polynomial.natDegree_X_add_C]; rfl)))
          Fm.2.1.ne_zero (multK Fm.1 (Polynomial.X + Polynomial.C a))).mpr (le_refl _)
        have := Polynomial.natDegree_le_of_dvd hdvd Fm.2.1.ne_zero
        rw [(Polynomial.monic_X_add_C a).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one] at this; exact this
      omega⟩
  set L := ∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1
  have hL_eq : L = ∏ P ∈ S₁, P ^ multK Fm.1 P := by
    have hL_filt : L = ∏ a ∈ Finset.univ.filter (fun a : K => Polynomial.X + Polynomial.C a ∈ S₁),
        (Polynomial.X + Polynomial.C a) ^ multK Fm.1 (Polynomial.X + Polynomial.C a) := by
      dsimp only [L]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : K => Polynomial.X + Polynomial.C a ∈ S₁)]
      have h1 : (∏ a ∈ Finset.univ.filter (fun a : K => Polynomial.X + Polynomial.C a ∉ S₁),
          (Polynomial.X + Polynomial.C a) ^ (e a).1) = 1 := by
        refine Finset.prod_eq_one (fun a ha => ?_)
        have hnot : Polynomial.X + Polynomial.C a ∉ irredSuppK Fm.1 := fun hm =>
          (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mpr ⟨hm, Polynomial.natDegree_X_add_C a⟩)
        have h0 : multK Fm.1 (Polynomial.X + Polynomial.C a) = 0 := by
          unfold multK; rw [Multiset.count_eq_zero]; exact fun hm => hnot (Multiset.mem_toFinset.mpr hm)
        change (Polynomial.X + Polynomial.C a) ^ multK Fm.1 (Polynomial.X + Polynomial.C a) = 1
        rw [h0, pow_zero]
      rw [h1, mul_one]
    rw [hL_filt]
    refine Finset.prod_bij (fun a _ => Polynomial.X + Polynomial.C a)
      (fun _ ha => (Finset.mem_filter.mp ha).2)
      (fun a _ b _ heq => by
        have := congrArg (fun p : K[X] => p.coeff 0) heq; simpa using this)
      (fun P hP => ?_) (fun _ _ => rfl)
    have hPm := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    have hPd := (Finset.mem_filter.mp hP).2
    have hPeq : Polynomial.X + Polynomial.C (P.coeff 0) = P := by
      ext k; rcases k with _ | _ | k
      · simp
      · simp [show P.coeff 1 = 1 by have := hPm.leadingCoeff; rwa [Polynomial.leadingCoeff, hPd] at this]
      · rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C,
          ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact ⟨P.coeff 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPeq.symm ▸ hP⟩, hPeq⟩
  have hFm_fac : Fm.1 = L * (∏ P ∈ S, P) * G ^ 2 := by
    have hpart : (∏ P ∈ irredSuppK Fm.1, P ^ multK Fm.1 P) =
        (∏ P ∈ S₁, P ^ multK Fm.1 P) * (∏ P ∈ S₂, P ^ multK Fm.1 P) := by
      rw [← Finset.prod_filter_mul_prod_filter_not (irredSuppK Fm.1) (fun P => P.natDegree = 1)]
      congr 1; congr 1; ext P; simp only [S₂, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by have := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK h1); omega⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
    rw [monic_eq_prod_irredSuppK Fm.2.1, hpart, ← hL_eq, mul_assoc]; congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not S₂ (fun P => Odd (multK Fm.1 P))]
    have hG2 : G ^ 2 = (∏ P ∈ S, P ^ (2 * (multK Fm.1 P / 2))) *
        (∏ P ∈ S₂.filter (fun P => ¬ Odd (multK Fm.1 P)), P ^ (2 * (multK Fm.1 P / 2))) := by
      dsimp only [G]; rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not S₂ (fun P => Odd (multK Fm.1 P))]
      congr 1 <;> exact Finset.prod_congr rfl (fun _ _ => by rw [← pow_mul, mul_comm])
    rw [hG2, ← mul_assoc, ← Finset.prod_mul_distrib]; congr 1
    · exact Finset.prod_congr rfl (fun P hP => by
        rw [← pow_succ']; congr 1; rcases (Finset.mem_filter.mp hP).2 with ⟨k, hk⟩; omega)
    · exact Finset.prod_congr rfl (fun P hP => by
        congr 1; rcases Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hP).2 with ⟨k, hk⟩; omega)
  have hGm : G.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)
  have hGd : G.natDegree ≤ h2z := by
    have hdvdG2 : G ^ 2 ∣ Fm.1 := ⟨L * ∏ P ∈ S, P, by rw [hFm_fac]; ring⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvdG2 Fm.2.1.ne_zero
    rw [hGm.natDegree_pow] at hle; omega
  have hSU : S ∈ sieveSupportsK K h2z 1 := by
    have hSsub : S ⊆ sievePrimesK K h2z 1 := fun P hP => by
      have hm1 := Finset.mem_filter.mp (Finset.mem_filter.mp hP).1
      have hPr := prime_of_mem_irredSuppK hm1.1
      have hPF := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hm1.1) hPr Fm.2.1.ne_zero).mpr (multK_pos_of_mem_irredSuppK hm1.1)
      exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨monic_of_mem_irredSuppK hm1.1,
        hPr.irreducible, le_trans (Polynomial.natDegree_le_of_dvd hPF Fm.2.1.ne_zero) hFd⟩,
        hm1.2, fun hd1 => hPr.not_isUnit (isUnit_of_dvd_one hd1)⟩
    have hSdeg : (∑ P ∈ S, P.natDegree) ≤ h2z := by
      rw [← Polynomial.natDegree_prod_of_monic S _ (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp (Finset.mem_filter.mp hP).1).1)]
      exact le_trans (Polynomial.natDegree_le_of_dvd ⟨L * G ^ 2, by rw [hFm_fac]; ring⟩ Fm.2.1.ne_zero) hFd
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSdeg⟩
  let : Fintype (MonicDegK K G.natDegree) := fintypeMonicDegK K _
  exact Finset.mem_image.mpr ⟨(L, S, G), Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩,
    Finset.mem_product.mpr ⟨hSU, Finset.mem_biUnion.mpr ⟨G.natDegree, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _, rfl⟩⟩⟩⟩, hFm_fac.symm⟩

/-- Degree-1-smooth Euler factor upper bound `∑_{L ∈ Deg1} q^{-deg L} ≤ 8` for every `q ≥ 2`. -/
private theorem selberg_Deg1_sum_le_eight (h2z : ℕ) :
    (∑ L ∈ (Finset.univ : Finset (K → Fin (h2z + 1))).image
      (fun e => ∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1),
      (qK K : ℝ) ^ (-(L.natDegree : ℝ))) ≤ 8 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  have hstep1 : (∑ L ∈ (Finset.univ : Finset (K → Fin (h2z + 1))).image
      (fun e => ∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1), (qK K : ℝ) ^ (-(L.natDegree : ℝ))) ≤
      ∑ e : K → Fin (h2z + 1), (qK K : ℝ) ^ (-((∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1).natDegree : ℝ)) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Real.rpow_nonneg hqpos.le _)
  have hprod_deg : ∀ e : K → Fin (h2z + 1),
      (∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1).natDegree = ∑ a : K, (e a).1 := fun e => by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => (Polynomial.monic_X_add_C a).pow _)]
    exact Finset.sum_congr rfl (fun a _ => by rw [(Polynomial.monic_X_add_C a).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one])
  have hfac : (∑ e : K → Fin (h2z + 1), (qK K : ℝ) ^ (-((∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1).natDegree : ℝ))) =
      ∏ _a : K, ∑ k ∈ Finset.range (h2z + 1), ((qK K : ℝ)⁻¹) ^ k := by
    have hterm : ∀ e : K → Fin (h2z + 1),
        (qK K : ℝ) ^ (-((∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1).natDegree : ℝ)) =
        ∏ a : K, ((qK K : ℝ)⁻¹) ^ (e a).1 := fun e => by
      rw [hprod_deg, Real.rpow_neg hqpos.le, Real.rpow_natCast, ← inv_pow, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (_ : K) (k : Fin (h2z + 1)) => ((qK K : ℝ)⁻¹) ^ k.1)]
    exact Finset.prod_congr rfl (fun _ _ => Fin.sum_univ_eq_sum_range (fun k => ((qK K : ℝ)⁻¹) ^ k) _)
  have hgeom : (∑ k ∈ Finset.range (h2z + 1), ((qK K : ℝ)⁻¹) ^ k) ≤ Real.exp (1 / ((qK K : ℝ) - 1)) := by
    have hinv_lt : (qK K : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    rw [geom_sum_eq hinv_lt.ne]
    have h1 : (((qK K : ℝ)⁻¹) ^ (h2z + 1) - 1) / ((qK K : ℝ)⁻¹ - 1) ≤ (1 - (qK K : ℝ)⁻¹)⁻¹ := by
      have hrew : (((qK K : ℝ)⁻¹) ^ (h2z + 1) - 1) / ((qK K : ℝ)⁻¹ - 1) =
          (1 - ((qK K : ℝ)⁻¹) ^ (h2z + 1)) / (1 - (qK K : ℝ)⁻¹) := by
        have ha : (qK K : ℝ)⁻¹ - 1 ≠ 0 := by linarith
        have hb : 1 - (qK K : ℝ)⁻¹ ≠ 0 := by linarith
        rw [div_eq_div_iff ha hb]; ring
      rw [hrew, show (1 - (qK K : ℝ)⁻¹)⁻¹ = 1 / (1 - (qK K : ℝ)⁻¹) by rw [one_div]]
      have hpow_nn : (0 : ℝ) ≤ ((qK K : ℝ)⁻¹) ^ (h2z + 1) := pow_nonneg (inv_nonneg.mpr hqpos.le) _
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : (1 - (qK K : ℝ)⁻¹)⁻¹ = 1 + 1 / ((qK K : ℝ) - 1) := by
      have hq1 : (qK K : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hqpos.ne', hq1]; ring
    exact h1.trans (h2 ▸ by linarith [Real.add_one_le_exp (1 / ((qK K : ℝ) - 1))])
  have hexp_le : Real.exp ((qK K : ℝ) / ((qK K : ℝ) - 1)) ≤ 8 := by
    have hdiv2 : (qK K : ℝ) / ((qK K : ℝ) - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have he1 : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 < 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    exact (Real.exp_le_exp.mpr hdiv2).trans he2.le
  calc _ ≤ ∏ _a : K, ∑ k ∈ Finset.range (h2z + 1), ((qK K : ℝ)⁻¹) ^ k := hstep1.trans_eq hfac
    _ ≤ ∏ _a : K, Real.exp (1 / ((qK K : ℝ) - 1)) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun _ _ => hgeom)
    _ = Real.exp ((qK K : ℝ) / ((qK K : ℝ) - 1)) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]; congr 1; unfold qK; ring
    _ ≤ 8 := hexp_le

/-- Universal lower bound `((h2z + 1) : ℝ) / 16 ≤ ∑_{S ∈ sieveSupportsK K h2z 1} q^{-deg S}`
via degree-1 + odd-square factorization (valid for ALL `q = qK K ≥ 2` and ALL `h2z : ℕ`). -/
private theorem selberg_Uall_lower_K (h2z : ℕ) :
    ((h2z + 1 : ℕ) : ℝ) / 16 ≤
      ∑ S ∈ sieveSupportsK K h2z 1, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  set Uall := sieveSupportsK K h2z 1
  set AllF : Finset K[X] := (Finset.range (h2z + 1)).biUnion (fun d =>
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (Finset.univ : Finset (MonicDegK K d)).image Subtype.val)
  set Deg1 : Finset K[X] := (Finset.univ : Finset (K → Fin (h2z + 1))).image
    (fun e => ∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1)
  set Gs : Finset K[X] := AllF
  have hlhs_eq : ((h2z + 1 : ℕ) : ℝ) = ∑ F ∈ AllF, (qK K : ℝ) ^ (-(F.natDegree : ℝ)) := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ d ∈ Finset.range (h2z + 1),
          (∑ F ∈ (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
            (Finset.univ : Finset (MonicDegK K d)).image Subtype.val),
            (qK K : ℝ) ^ (-(F.natDegree : ℝ))) = 1 := fun d _ => by
        let : Fintype (MonicDegK K d) := fintypeMonicDegK K d
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h),
          Finset.sum_congr rfl (fun F _ => by rw [F.2.2]), Finset.sum_const, Finset.card_univ,
          card_monicDegK, nsmul_eq_mul, Real.rpow_neg hqpos.le, Real.rpow_natCast, Nat.cast_pow,
          mul_inv_cancel₀ (by positivity)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    · intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro F h1 h2
      obtain ⟨F₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨F₂, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (F₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2').symm.trans F₂.2.2))
  have hcover := selberg_AllF_cover_K (K := K) h2z
  have hDeg1_sum := selberg_Deg1_sum_le_eight (K := K) h2z
  have hGsum : (∑ G ∈ Gs, (qK K : ℝ) ^ (-(2 * G.natDegree : ℝ))) ≤ 2 := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ g ∈ Finset.range (h2z + 1),
          (∑ G ∈ (letI : Fintype (MonicDegK K g) := fintypeMonicDegK K g
            (Finset.univ : Finset (MonicDegK K g)).image Subtype.val),
            (qK K : ℝ) ^ (-(2 * G.natDegree : ℝ))) = ((qK K : ℝ)⁻¹) ^ g := fun g _ => by
        let : Fintype (MonicDegK K g) := fintypeMonicDegK K g
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h),
          Finset.sum_congr rfl (fun G _ => by rw [G.2.2]), Finset.sum_const, Finset.card_univ,
          card_monicDegK, nsmul_eq_mul, Real.rpow_neg hqpos.le,
          show (2 * g : ℝ) = ((2 * g : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast, inv_pow,
          show (qK K : ℝ) ^ (2 * g) = (qK K : ℝ) ^ g * (qK K : ℝ) ^ g by rw [← pow_add, two_mul]]
        push_cast; field_simp [hqpos.ne']
      rw [Finset.sum_congr rfl hterm, geom_sum_eq (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (qK K : ℝ))).ne]
      have hrew : (((qK K : ℝ)⁻¹) ^ (h2z + 1) - 1) / ((qK K : ℝ)⁻¹ - 1) =
          (1 - ((qK K : ℝ)⁻¹) ^ (h2z + 1)) / (1 - (qK K : ℝ)⁻¹) := by
        have ha : (qK K : ℝ)⁻¹ - 1 ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (qK K : ℝ))]
        have hb : 1 - (qK K : ℝ)⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (qK K : ℝ))]
        rw [div_eq_div_iff ha hb]; ring
      rw [hrew, div_le_iff₀ (by linarith [inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (qK K : ℝ))])]
      have hinv_le : (qK K : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hqpos (by norm_num)]; linarith
      have hnn : (0 : ℝ) ≤ ((qK K : ℝ)⁻¹) ^ (h2z + 1) := by positivity
      linarith
    · intro g₁ _ g₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro G h1 h2
      obtain ⟨G₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨G₂, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne (G₁.2.2.symm.trans ((congrArg Polynomial.natDegree h2').symm.trans G₂.2.2))
  have hbound : ((h2z + 1 : ℕ) : ℝ) ≤ 16 * ∑ S ∈ Uall, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    rw [hlhs_eq]
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun F : K[X] => (qK K : ℝ) ^ (-(F.natDegree : ℝ)))
      hcover (fun _ _ _ => Real.rpow_nonneg hqpos.le _)
    have h2 := Finset.sum_image_le_of_nonneg (g := fun p : K[X] × Finset K[X] × K[X] => p.1 * (∏ P ∈ p.2.1, P) * p.2.2 ^ 2)
      (f := fun F : K[X] => (qK K : ℝ) ^ (-(F.natDegree : ℝ))) (s := Deg1 ×ˢ Uall ×ˢ Gs)
      (fun _ _ => Real.rpow_nonneg hqpos.le _)
    have hsplit : (∑ p ∈ Deg1 ×ˢ Uall ×ˢ Gs, (qK K : ℝ) ^ (-((p.1 * (∏ P ∈ p.2.1, P) * p.2.2 ^ 2).natDegree : ℝ))) =
        (∑ L ∈ Deg1, (qK K : ℝ) ^ (-(L.natDegree : ℝ))) *
        (∑ S ∈ Uall, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) *
        (∑ G ∈ Gs, (qK K : ℝ) ^ (-(2 * G.natDegree : ℝ))) := by
      rw [Finset.sum_product, mul_assoc, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun L hL => ?_)
      rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun S hS => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun G hG => ?_)
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hL
      have hLm : (∏ a : K, (Polynomial.X + Polynomial.C a) ^ (e a).1).Monic :=
        Polynomial.monic_prod_of_monic _ _ (fun a _ => (Polynomial.monic_X_add_C a).pow _)
      have hSm : ∀ P ∈ S, P.Monic := fun P hP => (mem_smoothPrimesK_iff.mp
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1).1
      obtain ⟨g, _, hGm'⟩ := Finset.mem_biUnion.mp hG; obtain ⟨Gm, _, rfl⟩ := Finset.mem_image.mp hGm'
      rw [Polynomial.natDegree_mul (hLm.mul (Polynomial.monic_prod_of_monic S _ hSm)).ne_zero (Gm.2.1.pow 2).ne_zero,
        Polynomial.natDegree_mul hLm.ne_zero (Polynomial.monic_prod_of_monic S _ hSm).ne_zero,
        Polynomial.natDegree_prod_of_monic S _ hSm, Gm.2.1.natDegree_pow,
        ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
      congr 1; push_cast; ring
    have hnnU : 0 ≤ ∑ S ∈ Uall, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) :=
      Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg hqpos.le _)
    calc _ ≤ (∑ L ∈ Deg1, (qK K : ℝ) ^ (-(L.natDegree : ℝ))) *
            (∑ S ∈ Uall, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) *
            (∑ G ∈ Gs, (qK K : ℝ) ^ (-(2 * G.natDegree : ℝ))) := (h1.trans h2).trans_eq hsplit
      _ ≤ 8 * (∑ S ∈ Uall, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hDeg1_sum hnnU) hGsum
            (Finset.sum_nonneg (fun _ _ => Real.rpow_nonneg hqpos.le _)) (by positivity)
      _ = _ := by ring
  linarith

/-- Lower bound on the Selberg denominator `J` over EVERY finite field `K`. -/
theorem selberg_J_lower_bound_K (z : ℕ) {B : K[X]} (hB : B ≠ 0) :
    ((z / 2 + 1 : ℕ) : ℝ) ^ 2 /
      (256 * (∏ P ∈ (irredSuppK B).filter (fun P => 2 ≤ P.natDegree),
        (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2) ≤
      ∑ E ∈ sieveSupportsK K z B, (selbergHK E)⁻¹ := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set h2z := z / 2
  set W := ∑ S ∈ sieveSupportsK K h2z B, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))
  set Pbad := (irredSuppK B).filter (fun P => 2 ≤ P.natDegree)
  set Fbad := ∏ P ∈ Pbad, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))
  have hFbad_pos : 0 < Fbad := Finset.prod_pos (fun _ _ => by positivity)
  have hUall_le : (∑ S ∈ sieveSupportsK K h2z 1, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤ W * Fbad := by
    have hFexp : Fbad = ∑ T ∈ Pbad.powerset, (qK K : ℝ) ^ (-((∑ P ∈ T, P.natDegree : ℕ) : ℝ)) := by
      unfold Fbad; rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl (fun T _ => ?_)
      simp_rw [_root_.zpow_neg, zpow_natCast]
      rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, Real.rpow_neg hqpos.le, Real.rpow_natCast]
    rw [hFexp, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    let φ : Finset K[X] → Finset K[X] × Finset K[X] :=
      fun S => (S.filter (fun P => ¬ (P ∣ B)), S.filter (fun P => P ∣ B))
    let g : Finset K[X] × Finset K[X] → ℝ :=
      fun p => (qK K : ℝ) ^ (-((∑ P ∈ p.1, P.natDegree : ℕ) : ℝ)) * (qK K : ℝ) ^ (-((∑ P ∈ p.2, P.natDegree : ℕ) : ℝ))
    have hmaps : ∀ S ∈ sieveSupportsK K h2z 1, φ S ∈ sieveSupportsK K h2z B ×ˢ Pbad.powerset := fun S hS => by
      have hm := Finset.mem_filter.mp hS; have hS1 := Finset.mem_powerset.mp hm.1
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun P hP => ?_),
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hm.2⟩,
        Finset.mem_powerset.mpr (fun P hP => ?_)⟩
      · have hf := Finset.mem_filter.mp hP; have h1 := Finset.mem_filter.mp (hS1 hf.1)
        exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, hf.2⟩
      · have hf := Finset.mem_filter.mp hP; have h1 := Finset.mem_filter.mp (hS1 hf.1)
        have hs := mem_smoothPrimesK_iff.mp h1.1
        exact Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hB).mpr ⟨hs.1, hs.2.1, hf.2⟩, h1.2.1⟩
    have hinj : ∀ S₁ ∈ sieveSupportsK K h2z 1, ∀ S₂ ∈ sieveSupportsK K h2z 1, φ S₁ = φ S₂ → S₁ = S₂ := fun S₁ _ S₂ _ heq => by
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq; ext P; constructor <;> intro hP
      · by_cases hd : P ∣ B
        · exact (Finset.mem_filter.mp (hsnd ▸ Finset.mem_filter.mpr ⟨hP, hd⟩)).1
        · exact (Finset.mem_filter.mp (hfst ▸ Finset.mem_filter.mpr ⟨hP, hd⟩)).1
      · by_cases hd : P ∣ B
        · exact (Finset.mem_filter.mp (hsnd.symm ▸ Finset.mem_filter.mpr ⟨hP, hd⟩)).1
        · exact (Finset.mem_filter.mp (hfst.symm ▸ Finset.mem_filter.mpr ⟨hP, hd⟩)).1
    calc _ = ∑ S ∈ sieveSupportsK K h2z 1, g (φ S) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          dsimp only [g, φ]; rw [← Real.rpow_add hqpos]; congr 1
          have haddR : ((∑ P ∈ S.filter (fun P => P ∣ B), P.natDegree : ℕ) : ℝ) +
              ((∑ P ∈ S.filter (fun P => ¬ P ∣ B), P.natDegree : ℕ) : ℝ) = ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by
            exact_mod_cast Finset.sum_filter_add_sum_filter_not S (fun P => P ∣ B) Polynomial.natDegree
          linarith
      _ ≤ ∑ p ∈ sieveSupportsK K h2z B ×ˢ Pbad.powerset, g p := by
          rw [← Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h => hinj a₁ ha₁ a₂ ha₂ h)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => mul_nonneg (Real.rpow_nonneg hqpos.le _) (Real.rpow_nonneg hqpos.le _))
  have hW_ge : ((h2z + 1 : ℕ) : ℝ) / (16 * Fbad) ≤ W := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * Fbad)]
    linarith [(selberg_Uall_lower_K (K := K) h2z).trans hUall_le]
  refine (le_of_eq (by rw [div_pow, mul_pow]; norm_num)).trans
    ((pow_le_pow_left₀ (by positivity) hW_ge 2).trans (selberg_W_sq_le_J_K z B))

/-! ## §4. Two-Variable Polynomial Selberg Sieve & Regime-2 Density Bound over `K[X]` -/

/-- Shorthand for squared degree-`≥ 2` Euler factor `∏_{P ∣ A, deg P ≥ 2} (1 + q^{-deg P})²`. -/
noncomputable def eulerFacSqK (A : K[X]) : ℝ :=
  (∏ P ∈ (irredSuppK A).filter (fun P => 2 ≤ P.natDegree), (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) ^ 2

omit [CharP K 2] in
theorem eulerFacSqK_nonneg (A : K[X]) : 0 ≤ eulerFacSqK A := sq_nonneg _

/-- **2-variable polynomial Selberg sieve upper bound over `K[X]`**. -/
theorem selberg_two_linear_sieve_K {N z : ℕ} (hzN : 2 * z ≤ N)
    {A1 A2 r1 r2 : K[X]} (hB : A1 * A2 * (A1 * r1 + A2 * r2) ≠ 0) :
    letI : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    (((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
        (fun t => Irreducible (A2 * t.1 + r1) ∧ z < (A2 * t.1 + r1).natDegree ∧
          Irreducible (A1 * t.1 + r2) ∧ z < (A1 * t.1 + r2).natDegree)).card : ℝ) ≤
      (qK K : ℝ) ^ N * 256 * eulerFacSqK (A1 * A2 * (A1 * r1 + A2 * r2)) /
        ((z / 2 + 1 : ℕ) : ℝ) ^ 2 := by
  let : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set B := A1 * A2 * (A1 * r1 + A2 * r2)
  set U := sieveSupportsK K z B; set J := ∑ E ∈ U, (selbergHK E)⁻¹
  obtain ⟨hJpos, lam, hlam0, hquad⟩ := selberg_optimal_form_K z B
  set Tgood := (Finset.univ : Finset (Polynomial.degreeLT K N)).filter
    (fun t => Irreducible (A2 * t.1 + r1) ∧ z < (A2 * t.1 + r1).natDegree ∧
      Irreducible (A1 * t.1 + r2) ∧ z < (A1 * t.1 + r2).natDegree)
  have hpt_ge : ∀ t ∈ Tgood, (1 : ℝ) ≤
      (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S else 0) ^ 2 := by
    intro t ht; obtain ⟨hI1, hd1, hI2, hd2⟩ := (Finset.mem_filter.mp ht).2
    have honly : ∀ S ∈ U, ((∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)) → S = ∅ := by
      intro S hS hdvd; by_contra hne
      obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hPm := Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hPS)
      have hPs := mem_smoothPrimesK_iff.mp hPm.1
      have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPs.2.1
      rcases hPpr.dvd_or_dvd (dvd_trans (Finset.dvd_prod_of_mem id hPS) hdvd) with h1 | h2
      · have hdeg := Polynomial.natDegree_le_of_dvd h1 hI1.ne_zero
        rcases hI1.dvd_iff.mp h1 with hu | hass
        · exact hPpr.not_isUnit hu
        · obtain ⟨u, hu⟩ := hass
          have hdu := congrArg Polynomial.natDegree hu
          rw [Polynomial.natDegree_mul hI1.ne_zero u.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero] at hdu
          omega
      · rcases hI2.dvd_iff.mp h2 with hu | hass
        · exact hPpr.not_isUnit hu
        · obtain ⟨u, hu⟩ := hass
          have hdu := congrArg Polynomial.natDegree hu
          rw [Polynomial.natDegree_mul hI2.ne_zero u.ne_zero, Polynomial.natDegree_eq_zero_of_isUnit u.isUnit, add_zero] at hdu
          omega
    have hsum1 : (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S else 0) = 1 := by
      rw [Finset.sum_eq_single ∅]
      · simp [hlam0]
      · intro S hS hne; rw [ite_eq_right (fun hd => hne (honly S hS hd))]
      · intro hnot; exact absurd (by simp [U, sieveSupportsK]) hnot
    rw [hsum1]; norm_num
  have hcard_le : (Tgood.card : ℝ) ≤ (qK K : ℝ) ^ N * J⁻¹ := by
    calc (Tgood.card : ℝ) = ∑ _t ∈ Tgood, (1 : ℝ) := by simp
      _ ≤ ∑ t : Polynomial.degreeLT K N,
            (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S else 0) ^ 2 :=
          (Finset.sum_le_sum hpt_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _))
      _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
            (((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
              (fun t => (∏ P ∈ S₁ ∪ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2))).card : ℝ) := by
          have hsq : ∀ t : Polynomial.degreeLT K N,
              (∑ S ∈ U, if (∏ P ∈ S, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S else 0) ^ 2 =
              ∑ S₁ ∈ U, ∑ S₂ ∈ U,
                if (∏ P ∈ S₁ ∪ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) then lam S₁ * lam S₂ else 0 := fun t => by
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_); rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
            have hmon : ∀ S ∈ U, ∀ P ∈ S, P.Monic := fun S hS P hP =>
              (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1).1
            have hpr : ∀ S ∈ U, ∀ P ∈ S, Prime P := fun S hS P hP =>
              UniqueFactorizationMonoid.irreducible_iff_prime.mp
                (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) hP)).1).2.1
            have hiff : ((∏ P ∈ S₁, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) ∧
                (∏ P ∈ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)) ↔
                (∏ P ∈ S₁ ∪ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2) := by
              rw [prod_monic_primes_dvd_iff_K (hmon S₁ hS₁) (hpr S₁ hS₁),
                prod_monic_primes_dvd_iff_K (hmon S₂ hS₂) (hpr S₂ hS₂),
                prod_monic_primes_dvd_iff_K (fun P hP => (Finset.mem_union.mp hP).elim (hmon S₁ hS₁ P) (hmon S₂ hS₂ P))
                  (fun P hP => (Finset.mem_union.mp hP).elim (hpr S₁ hS₁ P) (hpr S₂ hS₂ P))]
              exact ⟨fun ⟨h1, h2⟩ P hP => (Finset.mem_union.mp hP).elim (h1 P) (h2 P),
                fun h => ⟨fun P hP => h P (Finset.mem_union_left _ hP), fun P hP => h P (Finset.mem_union_right _ hP)⟩⟩
            by_cases h1 : (∏ P ∈ S₁, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)
            · by_cases h2 : (∏ P ∈ S₂, P) ∣ (A2 * t.1 + r1) * (A1 * t.1 + r2)
              · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
              · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun hu => h2 (hiff.mpr hu).2)]
            · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun hu => h1 (hiff.mpr hu).1)]
          simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun S₁ _ => ?_)
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun S₂ _ => by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm])
      _ = (qK K : ℝ) ^ N * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selbergGK (S₁ ∪ S₂) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hmon : ∀ P ∈ S₁ ∪ S₂, P.Monic := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)).1).1)
            (fun h => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)).1).1)
          have hpr : ∀ P ∈ S₁ ∪ S₂, Prime P := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => UniqueFactorizationMonoid.irreducible_iff_prime.mp
              (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)).1).2.1)
            (fun h => UniqueFactorizationMonoid.irreducible_iff_prime.mp
              (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)).1).2.1)
          have hnd : ∀ P ∈ S₁ ∪ S₂, ¬ P ∣ B := fun P hP => (Finset.mem_union.mp hP).elim
            (fun h => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1) h)).2.2)
            (fun h => (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1) h)).2.2)
          have hdeg : (∑ P ∈ S₁ ∪ S₂, P.natDegree) ≤ N := by
            have h1 := (Finset.mem_filter.mp hS₁).2; have h2 := (Finset.mem_filter.mp hS₂).2
            have hui := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂) (f := Polynomial.natDegree); omega
          rw [card_degreeLTK_two_linear_dvd (S₁ ∪ S₂) hmon hpr hnd hdeg]; ring
      _ = (qK K : ℝ) ^ N * J⁻¹ := by rw [hquad]
  have hJlo := selberg_J_lower_bound_K z hB
  have hpos_num : (0 : ℝ) < ((z / 2 + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hFpos : (0 : ℝ) < 256 * eulerFacSqK B :=
    mul_pos (by norm_num) (pow_pos (Finset.prod_pos (fun _ _ => by positivity)) 2)
  have hJinv : J⁻¹ ≤ 256 * eulerFacSqK B / ((z / 2 + 1 : ℕ) : ℝ) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hJpos, div_mul_eq_mul_div, one_le_div hpos_num]
    change ((z / 2 + 1 : ℕ) : ℝ) ^ 2 / (256 * eulerFacSqK B) ≤ J at hJlo
    rw [div_le_iff₀ hFpos] at hJlo; linarith
  calc (Tgood.card : ℝ) ≤ (qK K : ℝ) ^ N * J⁻¹ := hcard_le
    _ ≤ (qK K : ℝ) ^ N * (256 * eulerFacSqK B / ((z / 2 + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hJinv (by positivity)
    _ = _ := by ring

/-- Average Euler factor bound on `MonicDegK K a`: `≤ exp(3 / 2)` uniformly in `K`! -/
theorem sum_euler_factor_le_K (a : ℕ) :
    letI : Fintype (MonicDegK K a) := fintypeMonicDegK K a
    (1 / (qK K : ℝ) ^ a) * ∑ A : MonicDegK K a, eulerFacSqK A.1 ≤ Real.exp (3 / 2) := by
  let : Fintype (MonicDegK K a) := fintypeMonicDegK K a
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  set U := (smoothPrimesK K a).filter (fun P => 2 ≤ P.natDegree)
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP =>
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).2.1
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp hP).1).1
  have hpt : ∀ A : MonicDegK K a, eulerFacSqK A.1 ≤
      ∑ S ∈ U.powerset, if (∏ P ∈ S, P) ∣ A.1 then ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) else 0 := by
    intro A; set SA := (irredSuppK A.1).filter (fun P => 2 ≤ P.natDegree)
    have hSA_U : SA ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSuppK hm.1
      have hPA := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hm.1) hPr A.2.1.ne_zero).mpr (multK_pos_of_mem_irredSuppK hm.1)
      exact Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨monic_of_mem_irredSuppK hm.1,
        hPr.irreducible, by rw [← A.2.2]; exact Polynomial.natDegree_le_of_dvd hPA A.2.1.ne_zero⟩, hm.2⟩
    calc eulerFacSqK A.1 = ∏ P ∈ SA, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ^ 2 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ P ∈ SA, (1 + 3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => ?_)
          have hle1 : (qK K : ℝ) ^ (-(P.natDegree : ℤ)) ≤ 1 := by
            rw [_root_.zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
          have hnn : (0 : ℝ) ≤ (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by positivity
          nlinarith
      _ = ∑ S ∈ SA.powerset, ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := Finset.prod_one_add SA
      _ ≤ _ := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_) (fun _ _ _ => by positivity)
          have hSSA := Finset.mem_powerset.mp hS
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSSA.trans hSA_U), ?_⟩
          rw [prod_monic_primes_dvd_iff_K (fun P hP => hUmon P (hSA_U (hSSA hP)))
            (fun P hP => hUpr P (hSA_U (hSSA hP)))]
          intro P hP
          exact (dvd_iff_multK_pos (hUmon P (hSA_U (hSSA hP))) (hUpr P (hSA_U (hSSA hP))) A.2.1.ne_zero).mpr
            (multK_pos_of_mem_irredSuppK (Finset.mem_filter.mp (hSSA hP)).1)
  calc (1 / (qK K : ℝ) ^ a) * ∑ A : MonicDegK K a, eulerFacSqK A.1
      ≤ (1 / (qK K : ℝ) ^ a) * ∑ A : MonicDegK K a,
          ∑ S ∈ U.powerset, if (∏ P ∈ S, P) ∣ A.1 then ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun A _ => hpt A)) (by positivity)
    _ = ∑ S ∈ U.powerset, (1 / (qK K : ℝ) ^ a) * ((dvdFinsetK K a (∏ P ∈ S, P)).card : ℝ) *
          ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := by
        rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl (fun S _ => ?_)
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        unfold dvdFinsetK; ring
    _ ≤ ∑ S ∈ U.powerset, ∏ P ∈ S, (3 * (qK K : ℝ) ^ (-(2 * P.natDegree : ℤ))) := by
        refine Finset.sum_le_sum (fun S hS => ?_)
        have hSU := Finset.mem_powerset.mp hS
        have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
        have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
          Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
        rw [card_monicDegK_dvd a hDmon]
        by_cases hle : (∏ P ∈ S, P).natDegree ≤ a
        · rw [ite_eq_left hle]; push_cast
          have hfac : (1 / (qK K : ℝ) ^ a) * (qK K : ℝ) ^ (a - (∏ P ∈ S, P).natDegree) =
              ∏ P ∈ S, (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
            simp_rw [_root_.zpow_neg, zpow_natCast]
            rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum, ← hDdeg,
              show (qK K : ℝ) ^ a = (qK K : ℝ) ^ (a - (∏ P ∈ S, P).natDegree) * (qK K : ℝ) ^ (∏ P ∈ S, P).natDegree by
                rw [← pow_add, Nat.sub_add_cancel hle]]; field_simp [hqpos.ne']
          rw [hfac, ← Finset.prod_mul_distrib]
          refine le_of_eq (Finset.prod_congr rfl (fun P _ => ?_))
          rw [show -(2 * (P.natDegree : ℤ)) = -((2 * P.natDegree : ℕ) : ℤ) by push_cast; ring]
          simp_rw [_root_.zpow_neg, zpow_natCast]
          rw [show (qK K : ℝ) ^ (2 * P.natDegree) = (qK K : ℝ) ^ P.natDegree * (qK K : ℝ) ^ P.natDegree by
            rw [← pow_add, two_mul]]; ring
        · rw [ite_eq_right hle, Nat.cast_zero, mul_zero, zero_mul]
          exact Finset.prod_nonneg (fun _ _ => by positivity)
    _ = ∏ P ∈ U, (1 + 3 * (qK K : ℝ) ^ (-(2 * P.natDegree : ℤ))) := (Finset.prod_one_add U).symm
    _ ≤ Real.exp (∑ P ∈ U, 3 * (qK K : ℝ) ^ (-(2 * P.natDegree : ℤ))) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by
          have := Real.add_one_le_exp (3 * (qK K : ℝ) ^ (-(2 * P.natDegree : ℤ))); linarith)
    _ ≤ Real.exp (3 / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hpart : U = (Finset.Icc 2 a).biUnion (fun k => monicIrredFinsetK K k) := by
          ext P; simp only [U, Finset.mem_filter, mem_smoothPrimesK_iff, Finset.mem_biUnion,
            Finset.mem_Icc, mem_monicIrredFinsetK_iff]
          exact ⟨fun ⟨⟨hm, hIrr, hle⟩, h2⟩ => ⟨P.natDegree, ⟨h2, hle⟩, hm, hIrr, rfl⟩,
            fun ⟨k, ⟨h2, ha⟩, hm, hIrr, hdeg⟩ => ⟨⟨hm, hIrr, hdeg ▸ ha⟩, hdeg ▸ h2⟩⟩
        rw [hpart, Finset.sum_biUnion]
        · calc ∑ k ∈ Finset.Icc 2 a, ∑ P ∈ monicIrredFinsetK K k, 3 * (qK K : ℝ) ^ (-(2 * P.natDegree : ℤ))
              ≤ ∑ k ∈ Finset.Icc 2 a, 3 * (1 / 2 : ℝ) ^ k := by
                refine Finset.sum_le_sum (fun k hk => ?_)
                have hk2 := (Finset.mem_Icc.mp hk).1
                have hcongr : (∑ P ∈ monicIrredFinsetK K k, 3 * (qK K : ℝ) ^ (-(2 * P.natDegree : ℤ))) =
                    (Iq K k : ℝ) * (3 * (qK K : ℝ) ^ (-(2 * k : ℤ))) := by
                  rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]),
                    Finset.sum_const, nsmul_eq_mul]; rfl
                rw [hcongr]
                have hIq : (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by
                  have hup : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound (K := K) (by omega : 1 ≤ k)
                  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
                  nlinarith [show (0 : ℝ) ≤ (Iq K k : ℝ) by positivity]
                calc (Iq K k : ℝ) * (3 * (qK K : ℝ) ^ (-(2 * k : ℤ)))
                    ≤ (qK K : ℝ) ^ k * (3 * (qK K : ℝ) ^ (-(2 * k : ℤ))) := mul_le_mul_of_nonneg_right hIq (by positivity)
                  _ = 3 * ((qK K : ℝ)⁻¹) ^ k := by
                      rw [show (-(2 * k : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; rfl,
                        _root_.zpow_neg, zpow_natCast, inv_pow,
                        show (qK K : ℝ) ^ (2 * k) = (qK K : ℝ) ^ k * (qK K : ℝ) ^ k by rw [← pow_add, two_mul]]
                      field_simp [hqpos.ne']
                  _ ≤ 3 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) h2q) k) (by norm_num)
            _ ≤ 3 / 2 := by
                rw [← Finset.mul_sum]
                have hgeom : (∑ k ∈ Finset.Icc 2 a, (1 / 2 : ℝ) ^ k) ≤ 1 / 2 := by
                  by_cases ha2 : 2 ≤ a
                  · have hshift : (∑ k ∈ Finset.Icc 2 a, (1 / 2 : ℝ) ^ k) =
                        (1 / 4 : ℝ) * ∑ j ∈ Finset.range (a - 1), (1 / 2 : ℝ) ^ j := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_bij (fun k _ => k - 2)
                        (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
                        (fun k₁ hk₁ k₂ hk₂ h => by have := Finset.mem_Icc.mp hk₁; have := Finset.mem_Icc.mp hk₂; omega)
                        (fun j hj => ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                        (fun k hk => by rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_add,
                          Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1])
                    rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
                    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (a - 1) := by positivity
                    have hrew : (1 / 4 : ℝ) * (((1 / 2 : ℝ) ^ (a - 1) - 1) / (1 / 2 - 1)) = 1 / 2 - 1 / 2 * (1 / 2 : ℝ) ^ (a - 1) := by ring
                    rw [hrew]; linarith
                  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
                linarith
        · intro _ _ _ _ hij; rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
          exact hij ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hj).2.2)

private theorem eulerFacSqK_mul_le {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) :
    eulerFacSqK (A * B) ≤ eulerFacSqK A * eulerFacSqK B := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set SA := (irredSuppK A).filter (fun P => 2 ≤ P.natDegree)
  set SB := (irredSuppK B).filter (fun P => 2 ≤ P.natDegree)
  have hsub : (irredSuppK (A * B)).filter (fun P => 2 ≤ P.natDegree) ⊆ SA ∪ SB := by
    intro P hP; have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSuppK hm.1
    have hPAB := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hm.1) hPr (mul_ne_zero hA hB)).mpr (multK_pos_of_mem_irredSuppK hm.1)
    rcases hPr.dvd_or_dvd hPAB with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hA).mpr
        ⟨monic_of_mem_irredSuppK hm.1, hPr.irreducible, h1⟩, hm.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hB).mpr
        ⟨monic_of_mem_irredSuppK hm.1, hPr.irreducible, h2⟩, hm.2⟩)
  have h1ge : ∀ P : K[X], (1 : ℝ) ≤ 1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := fun P => by
    have : (0 : ℝ) ≤ (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := zpow_nonneg hqpos.le _
    linarith
  have hone_le : ∀ s : Finset K[X], (1 : ℝ) ≤ ∏ P ∈ s, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha]; nlinarith [h1ge a]
  have hprod : (∏ P ∈ (irredSuppK (A * B)).filter (fun P => 2 ≤ P.natDegree), (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      (∏ P ∈ SA, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) * (∏ P ∈ SB, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) := by
    have h1 : (∏ P ∈ (irredSuppK (A * B)).filter (fun P => 2 ≤ P.natDegree), (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
        ∏ P ∈ SA ∪ SB, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := by
      rw [← Finset.prod_sdiff hsub]
      nlinarith [hone_le ((SA ∪ SB) \ ((irredSuppK (A * B)).filter (fun P => 2 ≤ P.natDegree))),
        Finset.prod_nonneg (s := (irredSuppK (A * B)).filter (fun P => 2 ≤ P.natDegree))
          (f := fun P => 1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))
          (fun _ _ => add_nonneg zero_le_one (zpow_nonneg hqpos.le _))]
    refine h1.trans ?_; rw [← Finset.prod_union_inter]
    nlinarith [hone_le (SA ∩ SB), Finset.prod_nonneg (s := SA ∪ SB)
      (f := fun P => 1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))
      (fun _ _ => add_nonneg zero_le_one (zpow_nonneg hqpos.le _))]
  unfold eulerFacSqK; rw [← mul_pow]
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => add_nonneg zero_le_one (zpow_nonneg hqpos.le _))) hprod 2

private theorem eulerFacSqK_dvd_le {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hdvd : A ∣ B) :
    eulerFacSqK A ≤ eulerFacSqK B := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hsub : (irredSuppK A).filter (fun P => 2 ≤ P.natDegree) ⊆ (irredSuppK B).filter (fun P => 2 ≤ P.natDegree) := by
    intro P hP; have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSuppK hm.1
    have hPA := (dvd_iff_multK_pos (monic_of_mem_irredSuppK hm.1) hPr hA).mpr (multK_pos_of_mem_irredSuppK hm.1)
    exact Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hB).mpr ⟨monic_of_mem_irredSuppK hm.1, hPr.irreducible, dvd_trans hPA hdvd⟩, hm.2⟩
  have h1 : (∏ P ∈ (irredSuppK A).filter (fun P => 2 ≤ P.natDegree), (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ)))) ≤
      ∏ P ∈ (irredSuppK B).filter (fun P => 2 ≤ P.natDegree), (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := by
    rw [← Finset.prod_sdiff hsub]
    have hge1 : (1 : ℝ) ≤ ∏ P ∈ ((irredSuppK B).filter (fun P => 2 ≤ P.natDegree)) \
        ((irredSuppK A).filter (fun P => 2 ≤ P.natDegree)), (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := by
      have hgen : ∀ s : Finset K[X], (1 : ℝ) ≤ ∏ P ∈ s, (1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have : (0 : ℝ) ≤ (qK K : ℝ) ^ (-(a.natDegree : ℤ)) := zpow_nonneg hqpos.le _
          nlinarith
      exact hgen _
    nlinarith [Finset.prod_nonneg (s := (irredSuppK A).filter (fun P => 2 ≤ P.natDegree))
      (f := fun P => 1 + (qK K : ℝ) ^ (-(P.natDegree : ℤ))) (fun _ _ => add_nonneg zero_le_one (zpow_nonneg hqpos.le _))]
  unfold eulerFacSqK
  exact pow_le_pow_left₀ (Finset.prod_nonneg (fun _ _ => add_nonneg zero_le_one (zpow_nonneg hqpos.le _))) h1 2

/-- Fiber cardinality set for Regime-2 counting over `K[X]`. -/
noncomputable def regime2FiberK (v₁ v₂ : K[X]) (d Bcap : ℕ) (G A1' A2' : K[X]) :
    Finset (MonicDegK K d) :=
  letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  Finset.univ.filter (fun F₁ =>
    ∃ P₁ P₂ : K[X], F₁.1 + v₁ = G * A1' * P₁ ∧ F₁.1 + v₂ = G * A2' * P₂ ∧
      P₁.Monic ∧ Irreducible P₁ ∧ d - Bcap ≤ P₁.natDegree ∧
      P₂.Monic ∧ Irreducible P₂ ∧ d - Bcap ≤ P₂.natDegree)

private theorem regime2_fiber_bound_K {v₁ v₂ : K[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (_hv2 : v₂.natDegree < d) (hcap : 2 * Bcap + 8 ≤ d)
    {G : K[X]} (hGm : G.Monic) (hGΔ : G ∣ v₁ + v₂)
    {a₁ a₂ : ℕ} (ha₁ : a₁ ≤ Bcap) (ha₂ : a₂ ≤ Bcap)
    (A1' : MonicDegK K a₁) (A2' : MonicDegK K a₂) (hcpr : IsCoprime A1'.1 A2'.1) :
    ((regime2FiberK v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ) ≤
      (qK K : ℝ) ^ (d - a₁ - a₂) * (qK K : ℝ) ^ (v₁ + v₂).natDegree * 256 *
        eulerFacSqK A1'.1 * eulerFacSqK A2'.1 * eulerFacSqK (v₁ + v₂) /
        (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set Δ := v₁ + v₂
  have hΔ0 : Δ ≠ 0 := fun h0 => hne ((add_eq_zero_iff_eq_polyK).mp h0)
  by_cases hemp : (regime2FiberK v₁ v₂ d Bcap G A1'.1 A2'.1).Nonempty
  · obtain ⟨F₀, hF₀⟩ := hemp
    obtain ⟨P₁₀, P₂₀, hE1, hE2, hP1₀m, hI1₀, hd1₀, _, _, _⟩ := (Finset.mem_filter.mp hF₀).2
    have hdegM1 : (F₀.1 + v₁).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₀.2.2]; exact hv1), F₀.2.2]
    have hP1₀_deg : P₁₀.natDegree = d - G.natDegree - a₁ := by
      have h1 : (G * A1'.1 * P₁₀).natDegree = d := hE1 ▸ hdegM1
      rw [Polynomial.natDegree_mul (hGm.mul A1'.2.1).ne_zero hI1₀.ne_zero,
        Polynomial.natDegree_mul hGm.ne_zero A1'.2.1.ne_zero, A1'.2.2] at h1; omega
    have hGa1 : G.natDegree + a₁ ≤ Bcap := by omega
    set N := d - G.natDegree - a₁ - a₂; set z := (d - 2 * Bcap) / 2
    have hzN : 2 * z ≤ N := by omega
    have hlin_sum : A1'.1 * P₁₀ + A2'.1 * P₂₀ = Δ /ₘ G := by
      have hmul : G * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = Δ := by
        calc G * (A1'.1 * P₁₀ + A2'.1 * P₂₀) = (G * A1'.1 * P₁₀) + (G * A2'.1 * P₂₀) := by ring
          _ = (F₀.1 + v₁) + (F₀.1 + v₂) := by rw [← hE1, ← hE2]
          _ = Δ := by dsimp only [Δ]; calc F₀.1 + v₁ + (F₀.1 + v₂) = (F₀.1 + F₀.1) + (v₁ + v₂) := by ring
                _ = v₁ + v₂ := by rw [add_self_polyK, zero_add]
      have hdiv := Polynomial.modByMonic_add_div Δ G
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add] at hdiv
      exact mul_left_cancel₀ hGm.ne_zero (hmul.trans hdiv.symm)
    have hΔG0 : Δ /ₘ G ≠ 0 := fun h0 => by
      have hdiv := Polynomial.modByMonic_add_div Δ G
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add, h0, mul_zero] at hdiv; exact hΔ0 hdiv.symm
    have hB0 : A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀) ≠ 0 := by
      rw [hlin_sum]; exact mul_ne_zero (mul_ne_zero A1'.2.1.ne_zero A2'.2.1.ne_zero) hΔG0
    have hex_t : ∀ F₁ ∈ regime2FiberK v₁ v₂ d Bcap G A1'.1 A2'.1,
        ∃ t : Polynomial.degreeLT K N,
          F₁.1 + v₁ = G * A1'.1 * (A2'.1 * t.1 + P₁₀) ∧
          Irreducible (A2'.1 * t.1 + P₁₀) ∧ z < (A2'.1 * t.1 + P₁₀).natDegree ∧
          Irreducible (A1'.1 * t.1 + P₂₀) ∧ z < (A1'.1 * t.1 + P₂₀).natDegree := by
      intro F₁ hF₁; obtain ⟨P₁, P₂, h1, h2, hP1m, hI1, hd1, _, hI2, hd2⟩ := (Finset.mem_filter.mp hF₁).2
      have hdiff : A1'.1 * (P₁ + P₁₀) = A2'.1 * (P₂ + P₂₀) := by
        apply mul_left_cancel₀ hGm.ne_zero
        calc G * (A1'.1 * (P₁ + P₁₀)) = (F₁.1 + v₁) + (F₀.1 + v₁) := by rw [h1, hE1]; ring
          _ = F₁.1 + F₀.1 + (v₁ + v₁) := by ring
          _ = F₁.1 + F₀.1 + (v₂ + v₂) := by rw [add_self_polyK, add_self_polyK]
          _ = (F₁.1 + v₂) + (F₀.1 + v₂) := by ring
          _ = G * (A2'.1 * (P₂ + P₂₀)) := by rw [h2, hE2]; ring
      obtain ⟨t, ht⟩ := hcpr.symm.dvd_of_dvd_mul_left ⟨P₂ + P₂₀, hdiff⟩
      have ht_mem : t ∈ Polynomial.degreeLT K N := by
        rw [Polynomial.mem_degreeLT]; by_cases ht0 : t = 0
        · rw [ht0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hP1deg : P₁.natDegree = d - G.natDegree - a₁ := by
            have hdm : (F₁.1 + v₁).natDegree = d := by
              rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv1), F₁.2.2]
            have h1' : (G * A1'.1 * P₁).natDegree = d := h1 ▸ hdm
            rw [Polynomial.natDegree_mul (hGm.mul A1'.2.1).ne_zero hP1m.ne_zero,
              Polynomial.natDegree_mul hGm.ne_zero A1'.2.1.ne_zero, A1'.2.2] at h1'; omega
          have hlt_add : (P₁ + P₁₀).natDegree < d - G.natDegree - a₁ := by
            rw [Polynomial.natDegree_lt_iff_degree_lt (fun h0 => mul_ne_zero A2'.2.1.ne_zero ht0 (ht.symm.trans h0)),
              Polynomial.degree_lt_iff_coeff_zero]
            intro k hk; rw [Polynomial.coeff_add]
            by_cases hkeq : k = d - G.natDegree - a₁
            · subst hkeq; rw [← hP1deg, Polynomial.coeff_natDegree, hP1m.leadingCoeff,
                hP1deg, ← hP1₀_deg, Polynomial.coeff_natDegree, hP1₀m.leadingCoeff, add_self_K]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), add_zero]
          rw [ht, Polynomial.natDegree_mul A2'.2.1.ne_zero ht0, A2'.2.2] at hlt_add
          rw [Polynomial.degree_eq_natDegree ht0]; exact_mod_cast (show t.natDegree < N by omega)
      have hP1_eq : A2'.1 * t + P₁₀ = P₁ := by rw [← ht, add_assoc, add_self_polyK, add_zero]
      have hP2_eq : A1'.1 * t + P₂₀ = P₂ := by
        have hsum := mul_left_cancel₀ A2'.2.1.ne_zero (show A2'.1 * (P₂ + P₂₀) = A2'.1 * (A1'.1 * t) by rw [← hdiff, ht]; ring)
        rw [← hsum, add_assoc, add_self_polyK, add_zero]
      exact ⟨⟨t, ht_mem⟩, by rw [hP1_eq, h1], by rw [hP1_eq]; exact hI1, by rw [hP1_eq]; omega,
        by rw [hP2_eq]; exact hI2, by rw [hP2_eq]; omega⟩
    let : Fintype (Polynomial.degreeLT K N) := fintypeDegreeLTK K N
    have hinj : (regime2FiberK v₁ v₂ d Bcap G A1'.1 A2'.1).card ≤
        ((Finset.univ : Finset (Polynomial.degreeLT K N)).filter
          (fun t => Irreducible (A2'.1 * t.1 + P₁₀) ∧ z < (A2'.1 * t.1 + P₁₀).natDegree ∧
            Irreducible (A1'.1 * t.1 + P₂₀) ∧ z < (A1'.1 * t.1 + P₂₀).natDegree)).card := by
      let f : MonicDegK K d → Polynomial.degreeLT K N :=
        fun F₁ => if h : F₁ ∈ regime2FiberK v₁ v₂ d Bcap G A1'.1 A2'.1 then Classical.choose (hex_t F₁ h) else 0
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro F₁ hF₁; have hm := Finset.mem_coe.mp hF₁
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        rw [show f F₁ = Classical.choose (hex_t F₁ hm) from dite_eq_left hm]
        exact (Classical.choose_spec (hex_t F₁ hm)).2
      · intro F₁ hF₁ F₂ hF₂ heq; have hm1 := Finset.mem_coe.mp hF₁; have hm2 := Finset.mem_coe.mp hF₂
        have h1 := (Classical.choose_spec (hex_t F₁ hm1)).1; have h2 := (Classical.choose_spec (hex_t F₂ hm2)).1
        have hfeq : Classical.choose (hex_t F₁ hm1) = Classical.choose (hex_t F₂ hm2) := by simpa [f, hm1, hm2] using heq
        rw [hfeq, ← h2] at h1; exact Subtype.ext (add_right_cancel h1)
    have hsieve := selberg_two_linear_sieve_K hzN hB0
    have heul_le : eulerFacSqK (A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀)) ≤
        eulerFacSqK A1'.1 * eulerFacSqK A2'.1 * eulerFacSqK Δ := by
      rw [hlin_sum]
      have hΔGdvd : Δ /ₘ G ∣ Δ := by
        have hdiv := Polynomial.modByMonic_add_div Δ G
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hGm).mpr hGΔ, zero_add] at hdiv; exact ⟨G, by rw [mul_comm, hdiv]⟩
      calc eulerFacSqK (A1'.1 * A2'.1 * (Δ /ₘ G))
          ≤ eulerFacSqK (A1'.1 * A2'.1) * eulerFacSqK (Δ /ₘ G) := eulerFacSqK_mul_le (mul_ne_zero A1'.2.1.ne_zero A2'.2.1.ne_zero) hΔG0
        _ ≤ (eulerFacSqK A1'.1 * eulerFacSqK A2'.1) * eulerFacSqK Δ :=
            mul_le_mul (eulerFacSqK_mul_le A1'.2.1.ne_zero A2'.2.1.ne_zero) (eulerFacSqK_dvd_le hΔG0 hΔ0 hΔGdvd)
              (eulerFacSqK_nonneg _) (mul_nonneg (eulerFacSqK_nonneg _) (eulerFacSqK_nonneg _))
    have hqN : (qK K : ℝ) ^ N ≤ (qK K : ℝ) ^ (d - a₁ - a₂) * (qK K : ℝ) ^ Δ.natDegree := by
      rw [← pow_add]; exact pow_le_pow_right₀ hqge1 (by omega)
    rw [show z / 2 = (d - 2 * Bcap) / 4 by dsimp only [z]; omega] at hsieve
    calc ((regime2FiberK v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ)
        ≤ _ := (by exact_mod_cast hinj : ((regime2FiberK v₁ v₂ d Bcap G A1'.1 A2'.1).card : ℝ) ≤ _).trans hsieve
      _ ≤ _ := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          calc (qK K : ℝ) ^ N * 256 * eulerFacSqK (A1'.1 * A2'.1 * (A1'.1 * P₁₀ + A2'.1 * P₂₀))
              ≤ ((qK K : ℝ) ^ (d - a₁ - a₂) * (qK K : ℝ) ^ Δ.natDegree) * 256 *
                (eulerFacSqK A1'.1 * eulerFacSqK A2'.1 * eulerFacSqK Δ) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hqN (by norm_num)) heul_le (eulerFacSqK_nonneg _) (by positivity)
            _ = _ := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty, Nat.cast_zero]
    have _ := eulerFacSqK_nonneg A1'.1; have _ := eulerFacSqK_nonneg A2'.1; have _ := eulerFacSqK_nonneg Δ; positivity

private theorem regime2_bad_cover_K {v₁ v₂ : K[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (hv2 : v₂.natDegree < d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    letI : Fintype (Polynomial.degreeLT K ((v₁ + v₂).natDegree + 1)) := fintypeDegreeLTK K _
    let Δ := v₁ + v₂
    let DivΔ := (Finset.univ : Finset (Polynomial.degreeLT K (Δ.natDegree + 1))).filter
      (fun G => G.1.Monic ∧ G.1 ∣ Δ)
    let Bad := (Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
      (∃ P₁ ∈ irredSuppK (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
      (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))
    (Bad.card : ℝ) ≤
      ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1),
        letI : Fintype (MonicDegK K a₁) := fintypeMonicDegK K a₁
        letI : Fintype (MonicDegK K a₂) := fintypeMonicDegK K a₂
        ∑ A1' : MonicDegK K a₁, ∑ A2' : MonicDegK K a₂,
          if IsCoprime A1'.1 A2'.1 then ((regime2FiberK v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0 := by
  let : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  let : Fintype (Polynomial.degreeLT K ((v₁ + v₂).natDegree + 1)) := fintypeDegreeLTK K _
  intro Δ DivΔ Bad
  have hΔ0 : Δ ≠ 0 := fun h0 => hne ((add_eq_zero_iff_eq_polyK).mp h0)
  let ind (F₁ : MonicDegK K d) (G : Polynomial.degreeLT K (Δ.natDegree + 1)) (a₁ a₂ : ℕ) : ℝ :=
    letI : Fintype (MonicDegK K a₁) := fintypeMonicDegK K a₁
    letI : Fintype (MonicDegK K a₂) := fintypeMonicDegK K a₂
    ∑ A1m : MonicDegK K a₁, ∑ A2m : MonicDegK K a₂,
      if IsCoprime A1m.1 A2m.1 ∧ F₁ ∈ regime2FiberK v₁ v₂ d Bcap G.1 A1m.1 A2m.1 then (1 : ℝ) else 0
  have hind_nn : ∀ F₁ G a₁ a₂, 0 ≤ ind F₁ G a₁ a₂ := fun F₁ G a₁ a₂ => by
    dsimp only [ind]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num))
  have hpt : ∀ F₁ ∈ Bad, (1 : ℝ) ≤
      ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1), ind F₁ G a₁ a₂ := by
    intro F₁ hF₁
    obtain ⟨⟨P₁, hP₁, hd1⟩, ⟨P₂, hP₂, hd2⟩⟩ := (Finset.mem_filter.mp hF₁).2
    have hM1m : (F₁.1 + v₁).Monic := F₁.2.1.add_of_left (by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hv1))
    have hM2m : (F₁.1 + v₂).Monic := F₁.2.1.add_of_left (by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hv2))
    have hM1d : (F₁.1 + v₁).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv1), F₁.2.2]
    have hM2d : (F₁.1 + v₂).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv2), F₁.2.2]
    have hP1m := monic_of_mem_irredSuppK hP₁; have hP2m := monic_of_mem_irredSuppK hP₂
    have hP1pr := prime_of_mem_irredSuppK hP₁; have hP2pr := prime_of_mem_irredSuppK hP₂
    obtain ⟨A1, hA1⟩ := (dvd_iff_multK_pos hP1m hP1pr hM1m.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP₁)
    obtain ⟨A2, hA2⟩ := (dvd_iff_multK_pos hP2m hP2pr hM2m.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP₂)
    have hA1m : A1.Monic := by
      have h := congrArg Polynomial.leadingCoeff hA1
      rw [hM1m.leadingCoeff, Polynomial.leadingCoeff_mul, hP1m.leadingCoeff, one_mul] at h; exact h.symm
    have hA2m : A2.Monic := by
      have h := congrArg Polynomial.leadingCoeff hA2
      rw [hM2m.leadingCoeff, Polynomial.leadingCoeff_mul, hP2m.leadingCoeff, one_mul] at h; exact h.symm
    set g := EuclideanDomain.gcd A1 A2
    have hg0 : g ≠ 0 := fun h0 => hA1m.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    set G := Polynomial.C g.leadingCoeff⁻¹ * g
    have hGm : G.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg0)]
    have hgG : Associated g G :=
      ⟨Units.map Polynomial.C.toMonoidHom
        (Units.mk0 g.leadingCoeff⁻¹ (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0))),
       by dsimp only [G]; simp [mul_comm]⟩
    have hGA1 : G ∣ A1 := dvd_trans hgG.symm.dvd (EuclideanDomain.gcd_dvd_left A1 A2)
    have hGA2 : G ∣ A2 := dvd_trans hgG.symm.dvd (EuclideanDomain.gcd_dvd_right A1 A2)
    have hGΔ : G ∣ Δ := by
      have hsum : Δ = (F₁.1 + v₁) + (F₁.1 + v₂) := by dsimp only [Δ]; linear_combination -F₁.1 * (two_eq_zero_polyK (K := K))
      rw [hsum]; exact dvd_add (dvd_trans hGA1 ⟨P₁, by rw [hA1]; ring⟩) (dvd_trans hGA2 ⟨P₂, by rw [hA2]; ring⟩)
    have hGmem : G ∈ Polynomial.degreeLT K (Δ.natDegree + 1) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hGm.ne_zero]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le (Polynomial.natDegree_le_of_dvd hGΔ hΔ0))
    obtain ⟨A1', hA1'⟩ := hGA1; obtain ⟨A2', hA2'⟩ := hGA2
    have hA1'm : A1'.Monic := by
      have h := congrArg Polynomial.leadingCoeff hA1'
      rw [hA1m.leadingCoeff, Polynomial.leadingCoeff_mul, hGm.leadingCoeff, one_mul] at h; exact h.symm
    have hA2'm : A2'.Monic := by
      have h := congrArg Polynomial.leadingCoeff hA2'
      rw [hA2m.leadingCoeff, Polynomial.leadingCoeff_mul, hGm.leadingCoeff, one_mul] at h; exact h.symm
    have hA1'd : A1'.natDegree ≤ Bcap := le_trans (Polynomial.natDegree_le_of_dvd ⟨G, by rw [hA1']; ring⟩ hA1m.ne_zero) (by
      have := congrArg Polynomial.natDegree hA1; rw [hM1d, Polynomial.natDegree_mul hP1m.ne_zero hA1m.ne_zero] at this; omega)
    have hA2'd : A2'.natDegree ≤ Bcap := le_trans (Polynomial.natDegree_le_of_dvd ⟨G, by rw [hA2']; ring⟩ hA2m.ne_zero) (by
      have := congrArg Polynomial.natDegree hA2; rw [hM2d, Polynomial.natDegree_mul hP2m.ne_zero hA2m.ne_zero] at this; omega)
    have hcpr : IsCoprime A1' A2' := by
      refine ⟨Polynomial.C g.leadingCoeff⁻¹ * EuclideanDomain.gcdA A1 A2,
        Polynomial.C g.leadingCoeff⁻¹ * EuclideanDomain.gcdB A1 A2, mul_left_cancel₀ hGm.ne_zero ?_⟩
      calc G * (Polynomial.C g.leadingCoeff⁻¹ * EuclideanDomain.gcdA A1 A2 * A1' +
              Polynomial.C g.leadingCoeff⁻¹ * EuclideanDomain.gcdB A1 A2 * A2')
          = Polynomial.C g.leadingCoeff⁻¹ * (A1 * EuclideanDomain.gcdA A1 A2 + A2 * EuclideanDomain.gcdB A1 A2) := by
            rw [hA1', hA2']; ring
        _ = Polynomial.C g.leadingCoeff⁻¹ * g := by rw [← EuclideanDomain.gcd_eq_gcd_ab A1 A2]
        _ = G * 1 := by dsimp only [G]; ring
    have hfib_mem : F₁ ∈ regime2FiberK v₁ v₂ d Bcap G A1' A2' := Finset.mem_filter.mpr
      ⟨Finset.mem_univ F₁, P₁, P₂, by rw [hA1, hA1']; ring, by rw [hA2, hA2']; ring,
        hP1m, hP1pr.irreducible, hd1, hP2m, hP2pr.irreducible, hd2⟩
    let G0 : Polynomial.degreeLT K (Δ.natDegree + 1) := ⟨G, hGmem⟩
    let M1 : MonicDegK K A1'.natDegree := ⟨A1', hA1'm, rfl⟩
    let M2 : MonicDegK K A2'.natDegree := ⟨A2', hA2'm, rfl⟩
    have h4 : (1 : ℝ) ≤ ind F₁ G0 A1'.natDegree A2'.natDegree := by
      dsimp only [ind]
      let : Fintype (MonicDegK K A1'.natDegree) := fintypeMonicDegK K _
      let : Fintype (MonicDegK K A2'.natDegree) := fintypeMonicDegK K _
      have h5 : (1 : ℝ) ≤ ∑ A2m : MonicDegK K A2'.natDegree,
          if IsCoprime M1.1 A2m.1 ∧ F₁ ∈ regime2FiberK v₁ v₂ d Bcap G0.1 M1.1 A2m.1 then (1 : ℝ) else 0 := by
        have hterm : (1 : ℝ) ≤ if IsCoprime M1.1 M2.1 ∧ F₁ ∈ regime2FiberK v₁ v₂ d Bcap G0.1 M1.1 M2.1 then (1 : ℝ) else 0 := by
          dsimp only [G0, M1, M2]; rw [ite_eq_left ⟨hcpr, hfib_mem⟩]
        exact hterm.trans (Finset.single_le_sum (f := fun A2m : MonicDegK K A2'.natDegree =>
          if IsCoprime M1.1 A2m.1 ∧ F₁ ∈ regime2FiberK v₁ v₂ d Bcap G0.1 M1.1 A2m.1 then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ M2))
      exact h5.trans (Finset.single_le_sum (f := fun A1m : MonicDegK K A1'.natDegree =>
        ∑ A2m : MonicDegK K A2'.natDegree,
          if IsCoprime A1m.1 A2m.1 ∧ F₁ ∈ regime2FiberK v₁ v₂ d Bcap G0.1 A1m.1 A2m.1 then (1 : ℝ) else 0)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)) (Finset.mem_univ M1))
    have h3 : (1 : ℝ) ≤ ∑ b2 ∈ Finset.range (Bcap + 1), ind F₁ G0 A1'.natDegree b2 :=
      h4.trans (Finset.single_le_sum (fun b2 _ => hind_nn F₁ G0 A1'.natDegree b2) (Finset.mem_range.mpr (by omega)))
    have h2 : (1 : ℝ) ≤ ∑ b1 ∈ Finset.range (Bcap + 1), ∑ b2 ∈ Finset.range (Bcap + 1), ind F₁ G0 b1 b2 :=
      h3.trans (Finset.single_le_sum (fun b1 _ => Finset.sum_nonneg (fun b2 _ => hind_nn F₁ G0 b1 b2)) (Finset.mem_range.mpr (by omega)))
    exact h2.trans (Finset.single_le_sum
      (fun G _ => Finset.sum_nonneg (fun b1 _ => Finset.sum_nonneg (fun b2 _ => hind_nn F₁ G b1 b2)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ G0, hGm, hGΔ⟩))
  calc (Bad.card : ℝ) = ∑ _F₁ ∈ Bad, (1 : ℝ) := by simp
    _ ≤ ∑ F₁ ∈ Bad, ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1), ind F₁ G a₁ a₂ :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ F₁ : MonicDegK K d, ∑ G ∈ DivΔ, ∑ a₁ ∈ Finset.range (Bcap + 1), ∑ a₂ ∈ Finset.range (Bcap + 1), ind F₁ G a₁ a₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun F₁ _ _ =>
          Finset.sum_nonneg (fun G _ => Finset.sum_nonneg (fun a₁ _ => Finset.sum_nonneg (fun a₂ _ => hind_nn F₁ G a₁ a₂))))
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun G _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a₁ _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun a₂ _ => ?_)
        dsimp only [ind]
        let : Fintype (MonicDegK K a₁) := fintypeMonicDegK K a₁
        let : Fintype (MonicDegK K a₂) := fintypeMonicDegK K a₂
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun A1' _ => ?_)
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun A2' _ => ?_)
        by_cases hc : IsCoprime A1'.1 A2'.1
        · simp only [hc, true_and, ↓reduceIte]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          congr 2; ext F₁; simp
        · simp [hc]

/-- **Regime-2 simultaneous large-prime density bound over every finite char-2 field `K`**. -/
theorem regime2_density_bound_K {v₁ v₂ : K[X]} (hne : v₁ ≠ v₂)
    {d Bcap : ℕ} (hv1 : v₁.natDegree < d) (hv2 : v₂.natDegree < d) (hcap : 2 * Bcap + 8 ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    let Δ := v₁ + v₂
    let CΔ : ℝ := 256 * Real.exp 3 * (qK K : ℝ) ^ (Δ.natDegree + 1) * (qK K : ℝ) ^ Δ.natDegree * eulerFacSqK Δ
    (((Finset.univ : Finset (MonicDegK K d)).filter (fun F₁ =>
        (∃ P₁ ∈ irredSuppK (F₁.1 + v₁), d - Bcap ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ irredSuppK (F₁.1 + v₂), d - Bcap ≤ P₂.natDegree))).card : ℝ) / (qK K : ℝ) ^ d ≤
      CΔ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2 := by
  let : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  let : Fintype (Polynomial.degreeLT K ((v₁ + v₂).natDegree + 1)) := fintypeDegreeLTK K _
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  intro Δ CΔ
  set DivΔ := (Finset.univ : Finset (Polynomial.degreeLT K (Δ.natDegree + 1))).filter (fun G => G.1.Monic ∧ G.1 ∣ Δ)
  have hcover := regime2_bad_cover_K hne hv1 hv2 (Bcap := Bcap)
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
  have hDiv_card : (DivΔ.card : ℝ) ≤ (qK K : ℝ) ^ (Δ.natDegree + 1) := by
    have hle : DivΔ.card ≤ (Finset.univ : Finset (Polynomial.degreeLT K (Δ.natDegree + 1))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_univ, card_degreeLTK] at hle; exact_mod_cast hle
  have hinner_a : ∀ G ∈ DivΔ, ∀ a₁ ∈ Finset.range (Bcap + 1), ∀ a₂ ∈ Finset.range (Bcap + 1),
      (letI : Fintype (MonicDegK K a₁) := fintypeMonicDegK K a₁
       letI : Fintype (MonicDegK K a₂) := fintypeMonicDegK K a₂
       ∑ A1' : MonicDegK K a₁, ∑ A2' : MonicDegK K a₂,
         if IsCoprime A1'.1 A2'.1 then ((regime2FiberK v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
      (qK K : ℝ) ^ d * ((qK K : ℝ) ^ Δ.natDegree * 256 * Real.exp 3 * eulerFacSqK Δ /
        (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2) := by
    intro G hG a₁ ha₁ a₂ ha₂
    let : Fintype (MonicDegK K a₁) := fintypeMonicDegK K a₁
    let : Fintype (MonicDegK K a₂) := fintypeMonicDegK K a₂
    have ha1le : a₁ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)
    have ha2le : a₂ ≤ Bcap := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)
    have hGm := Finset.mem_filter.mp hG
    set K0 := (qK K : ℝ) ^ (d - a₁ - a₂) * (qK K : ℝ) ^ Δ.natDegree * 256 * eulerFacSqK Δ /
      (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2
    have hK0nn : 0 ≤ K0 := by have _ := eulerFacSqK_nonneg Δ; positivity
    have hsum2 : (∑ A1' : MonicDegK K a₁, ∑ A2' : MonicDegK K a₂,
        if IsCoprime A1'.1 A2'.1 then ((regime2FiberK v₁ v₂ d Bcap G.1 A1'.1 A2'.1).card : ℝ) else 0) ≤
        K0 * (∑ A1' : MonicDegK K a₁, eulerFacSqK A1'.1) * (∑ A2' : MonicDegK K a₂, eulerFacSqK A2'.1) := by
      have hrew : K0 * (∑ A1' : MonicDegK K a₁, eulerFacSqK A1'.1) * (∑ A2' : MonicDegK K a₂, eulerFacSqK A2'.1) =
          ∑ A1' : MonicDegK K a₁, ∑ A2' : MonicDegK K a₂, K0 * eulerFacSqK A1'.1 * eulerFacSqK A2'.1 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [hrew]; refine Finset.sum_le_sum (fun A1' _ => Finset.sum_le_sum (fun A2' _ => ?_))
      by_cases hc : IsCoprime A1'.1 A2'.1
      · rw [ite_eq_left hc]
        exact (regime2_fiber_bound_K hne hv1 hv2 hcap hGm.2.1 hGm.2.2 ha1le ha2le A1' A2' hc).trans_eq (by dsimp only [K0]; ring)
      · rw [ite_eq_right hc]; have _ := eulerFacSqK_nonneg A1'.1; have _ := eulerFacSqK_nonneg A2'.1; positivity
    have hE1 : (∑ A1' : MonicDegK K a₁, eulerFacSqK A1'.1) ≤ (qK K : ℝ) ^ a₁ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le_K (K := K) a₁; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ a₁)] at h
    have hE2 : (∑ A2' : MonicDegK K a₂, eulerFacSqK A2'.1) ≤ (qK K : ℝ) ^ a₂ * Real.exp (3 / 2) := by
      have h := sum_euler_factor_le_K (K := K) a₂; rwa [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ a₂)] at h
    have hqeq : (qK K : ℝ) ^ (d - a₁ - a₂) * (qK K : ℝ) ^ a₁ * (qK K : ℝ) ^ a₂ = (qK K : ℝ) ^ d := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hexp3 : Real.exp (3 / 2) * Real.exp (3 / 2) = Real.exp 3 := by rw [← Real.exp_add]; congr 1; norm_num
    calc _ ≤ K0 * ((qK K : ℝ) ^ a₁ * Real.exp (3 / 2)) * ((qK K : ℝ) ^ a₂ * Real.exp (3 / 2)) :=
          hsum2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hE1 hK0nn) hE2
            (Finset.sum_nonneg (fun _ _ => eulerFacSqK_nonneg _)) (by positivity))
      _ = _ := by dsimp only [K0]; rw [← hexp3, ← hqeq]; ring
  calc _ ≤ ∑ _G ∈ DivΔ, ∑ _a₁ ∈ Finset.range (Bcap + 1), ∑ _a₂ ∈ Finset.range (Bcap + 1),
          (qK K : ℝ) ^ d * ((qK K : ℝ) ^ Δ.natDegree * 256 * Real.exp 3 * eulerFacSqK Δ /
            (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2) :=
        hcover.trans (Finset.sum_le_sum (fun G hG => Finset.sum_le_sum (fun a₁ ha₁ =>
          Finset.sum_le_sum (fun a₂ ha₂ => hinner_a G hG a₁ ha₁ a₂ ha₂))))
    _ = (DivΔ.card : ℝ) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((qK K : ℝ) ^ d * ((qK K : ℝ) ^ Δ.natDegree * 256 * Real.exp 3 * eulerFacSqK Δ /
            (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ (qK K : ℝ) ^ (Δ.natDegree + 1) * ((Bcap + 1 : ℕ) : ℝ) ^ 2 *
          ((qK K : ℝ) ^ d * ((qK K : ℝ) ^ Δ.natDegree * 256 * Real.exp 3 * eulerFacSqK Δ /
            (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDiv_card (sq_nonneg _))
          (by have _ := eulerFacSqK_nonneg Δ; positivity)
    _ = CΔ * ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 + 1 : ℕ) : ℝ) ^ 2 * (qK K : ℝ) ^ d := by
        dsimp only [CΔ]; ring

end Char2Chowla.Part27b2B
