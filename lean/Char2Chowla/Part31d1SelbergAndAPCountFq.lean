import Char2Chowla.Part31c1DilatedStep1Fq
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Copyright (c) 2026 CappuChira. MIT License.
-- Zero-q^k-loss bad-set densities and cross-GCD pair bounds for dilated conductors over K[X].

namespace Char2Chowla.Part31d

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
open Char2Chowla.Part27b2CS
open Char2Chowla.Part27b2D
open Char2Chowla.Part29a
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open Char2Chowla.Part29d
open Char2Chowla.Part31a
open Char2Chowla.Part31b
open Char2Chowla.Part31c1
open scoped Classical

section DilatedBadDensities

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Arithmetic-Progression Divisibility Counting Over `MonicDegK` & `degreeLT` -/

omit [Fintype K] [CharP K 2] in
private theorem modByMonic_mem_degreeLTK_31d {M : K[X]} (hMm : M.Monic) (p : K[X]) :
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
private theorem dvd_sub_modByMonic_31d (M p : K[X]) : M ∣ p - p %ₘ M :=
  ⟨p /ₘ M, by linear_combination (Polynomial.modByMonic_add_div p M).symm⟩

omit [CharP K 2] in
/-- Exact count of `M ∈ MonicDegK K d` with `Q ∣ c' * M + w'` when `IsCoprime Q c'` and `deg Q ≤ d`. -/
theorem card_monicDegK_ap_dvd_eq {d : ℕ} {c' w' Q : K[X]}
    (hQm : Q.Monic) (hQcop : IsCoprime Q c') (hQd : Q.natDegree ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => Q ∣ c' * M.1 + w')).card =
      qK K ^ (d - Q.natDegree) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  let _ : Fintype (Polynomial.degreeLT K (d - Q.natDegree)) := fintypeDegreeLTK K (d - Q.natDegree)
  obtain ⟨v, u, hbez⟩ := hQcop
  -- `v * Q + u * c' = 1`, so `c' * M + w' ≡ 0 (mod Q) ↔ M ≡ -u * w' (mod Q)`
  set r0 := (-(u * w') - Polynomial.X ^ d) %ₘ Q
  have hr0_lt : r0 ∈ Polynomial.degreeLT K Q.natDegree := modByMonic_mem_degreeLTK_31d hQm _
  have hr0_deg_lt : r0.degree < (d : WithBot ℕ) :=
    lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hr0_lt) (WithBot.coe_le_coe.mpr hQd)
  have hiff : ∀ M : MonicDegK K d,
      (Q ∣ c' * M.1 + w') ↔ Q ∣ (M.1 - Polynomial.X ^ d) - r0 := fun M => by
    have huc : Q ∣ u * c' - 1 := ⟨-v, by linear_combination hbez⟩
    have hr0_sub : Q ∣ (-(u * w') - Polynomial.X ^ d) - r0 := dvd_sub_modByMonic_31d Q _
    constructor
    · intro hd
      have h1 : Q ∣ M.1 + u * w' := by
        rw [show M.1 + u * w' = u * (c' * M.1 + w') - (u * c' - 1) * M.1 by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left huc _)
      rw [show (M.1 - Polynomial.X ^ d) - r0 = (M.1 + u * w') + ((-(u * w') - Polynomial.X ^ d) - r0) by ring]
      exact dvd_add h1 hr0_sub
    · intro hd
      have h1 : Q ∣ M.1 + u * w' := by
        rw [show M.1 + u * w' = ((M.1 - Polynomial.X ^ d) - r0) - ((-(u * w') - Polynomial.X ^ d) - r0) by ring]
        exact dvd_sub hd hr0_sub
      rw [show c' * M.1 + w' = c' * (M.1 + u * w') - (u * c' - 1) * w' by ring]
      exact dvd_sub (dvd_mul_of_dvd_right h1 c') (dvd_mul_of_dvd_left huc _)
  rw [← card_degreeLTK (K := K) (d - Q.natDegree), ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun S _ => ⟨Polynomial.X ^ d + r0 + Q * S.1, ?_, ?_⟩)
    (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr (by
      change Q ∣ (Polynomial.X ^ d + r0 + Q * S.1 - Polynomial.X ^ d) - r0
      rw [show Polynomial.X ^ d + r0 + Q * S.1 - Polynomial.X ^ d - r0 = Q * S.1 by ring]
      exact dvd_mul_right Q S.1)⟩)
    (fun S₁ _ S₂ _ heq => by
      have hval : Polynomial.X ^ d + r0 + Q * S₁.1 = Polynomial.X ^ d + r0 + Q * S₂.1 := congrArg Subtype.val heq
      exact Subtype.ext (mul_left_cancel₀ hQm.ne_zero (add_left_cancel hval)))
    (fun M hM => by
      have hd := (hiff M).mp (Finset.mem_filter.mp hM).2
      obtain ⟨S, hS⟩ := hd
      have hM_sub_lt : (M.1 - Polynomial.X ^ d).degree < (d : WithBot ℕ) := by
        have hMd : M.1.degree = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
        have hlt := Polynomial.degree_sub_lt_left (p := M.1) (q := Polynomial.X ^ d)
          (by rw [hMd, Polynomial.degree_X_pow])
          M.2.1.ne_zero (by rw [M.2.1.leadingCoeff, (Polynomial.monic_X_pow d).leadingCoeff])
        rwa [hMd] at hlt
      have hQS_lt : (Q * S).degree < (d : WithBot ℕ) := by
        rw [← hS]; exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hM_sub_lt hr0_deg_lt)
      have hSm : S ∈ Polynomial.degreeLT K (d - Q.natDegree) := by
        by_cases hS0 : S = 0
        · rw [hS0]; exact Polynomial.mem_degreeLT.mpr (by simp)
        · have hlt : (Q * S).natDegree < d := by
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero hQm.ne_zero hS0)] at hQS_lt
            exact WithBot.coe_lt_coe.mp hQS_lt
          rw [Polynomial.natDegree_mul hQm.ne_zero hS0] at hlt
          exact mem_degreeLTK_of_natDegree_lt (by omega)
      refine ⟨⟨S, hSm⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only; linear_combination -hS)
  · have hQS_lt : (r0 + Q * S.1).degree < (Polynomial.X ^ d : K[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hr0_deg_lt ?_)
      by_cases hS0 : S.1 = 0
      · rw [hS0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
      · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hQm.ne_zero hS0),
          Polynomial.natDegree_mul hQm.ne_zero hS0]
        have hltS := natDegree_lt_of_mem_degreeLTK S.2 hS0; exact_mod_cast (by omega : Q.natDegree + S.1.natDegree < d)
    rw [add_assoc]; exact (Polynomial.monic_X_pow d).add_of_left hQS_lt
  · have hQS_lt : (r0 + Q * S.1).degree < (Polynomial.X ^ d : K[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hr0_deg_lt ?_)
      by_cases hS0 : S.1 = 0
      · rw [hS0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
      · rw [Polynomial.degree_eq_natDegree (mul_ne_zero hQm.ne_zero hS0),
          Polynomial.natDegree_mul hQm.ne_zero hS0]
        have hltS := natDegree_lt_of_mem_degreeLTK S.2 hS0; exact_mod_cast (by omega : Q.natDegree + S.1.natDegree < d)
    rw [add_assoc, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hQS_lt),
      Polynomial.natDegree_X_pow]

omit [CharP K 2] in
/-- For `deg Q > d` and `IsCoprime Q c'`, at most `1` polynomial `M ∈ MonicDegK K d` satisfies `Q ∣ c' * M + w'`. -/
theorem card_monicDegK_ap_dvd_le_one {d : ℕ} {c' w' Q : K[X]}
    (hQm : Q.Monic) (hQcop : IsCoprime Q c') (hQd : d < Q.natDegree) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => Q ∣ c' * M.1 + w')).card ≤ 1 := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  refine Finset.card_le_one.mpr (fun M₁ hM₁ M₂ hM₂ => ?_)
  have hd1 := (Finset.mem_filter.mp hM₁).2
  have hd2 := (Finset.mem_filter.mp hM₂).2
  have hQdiff : Q ∣ c' * (M₁.1 - M₂.1) := by
    rw [show c' * (M₁.1 - M₂.1) = (c' * M₁.1 + w') - (c' * M₂.1 + w') by ring]; exact dvd_sub hd1 hd2
  have hQM : Q ∣ M₁.1 - M₂.1 := hQcop.dvd_of_dvd_mul_left hQdiff
  have hdeg_lt : (M₁.1 - M₂.1).degree < (Q.natDegree : WithBot ℕ) := by
    have hM1d : M₁.1.degree = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree M₁.2.1.ne_zero, M₁.2.2]
    have hM2d : M₂.1.degree = (d : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree M₂.2.1.ne_zero, M₂.2.2]
    have hlt := Polynomial.degree_sub_lt_left (p := M₁.1) (q := M₂.1) (by rw [hM1d, hM2d])
      M₁.2.1.ne_zero (by rw [M₁.2.1.leadingCoeff, M₂.2.1.leadingCoeff])
    rw [hM1d] at hlt
    exact lt_trans hlt (WithBot.coe_lt_coe.mpr hQd)
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hQm (Polynomial.mem_degreeLT.mpr hdeg_lt) hQM))

omit [CharP K 2] in
/-- Exact count of `F ∈ degreeLT K D` with `Q ∣ c' * F + w'` when `IsCoprime Q c'` and `deg Q ≤ D`. -/
theorem card_degreeLTK_ap_dvd_eq {D : ℕ} {c' w' Q : K[X]}
    (hQm : Q.Monic) (hQcop : IsCoprime Q c') (hQD : Q.natDegree ≤ D) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => Q ∣ c' * F.1 + w')).card =
      qK K ^ (D - Q.natDegree) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  let _ : Fintype (Polynomial.degreeLT K (D - Q.natDegree)) := fintypeDegreeLTK K (D - Q.natDegree)
  obtain ⟨v, u, hbez⟩ := hQcop
  set r0 := (-(u * w')) %ₘ Q
  have hr0_lt : r0 ∈ Polynomial.degreeLT K Q.natDegree := modByMonic_mem_degreeLTK_31d hQm _
  have hr0_D : r0 ∈ Polynomial.degreeLT K D :=
    Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hr0_lt) (WithBot.coe_le_coe.mpr hQD))
  have hiff : ∀ F : Polynomial.degreeLT K D, (Q ∣ c' * F.1 + w') ↔ Q ∣ F.1 - r0 := fun F => by
    have huc : Q ∣ u * c' - 1 := ⟨-v, by linear_combination hbez⟩
    have hr0_sub : Q ∣ -(u * w') - r0 := dvd_sub_modByMonic_31d Q _
    constructor
    · intro hd
      have h1 : Q ∣ F.1 + u * w' := by
        rw [show F.1 + u * w' = u * (c' * F.1 + w') - (u * c' - 1) * F.1 by ring]
        exact dvd_sub (dvd_mul_of_dvd_right hd u) (dvd_mul_of_dvd_left huc _)
      rw [show F.1 - r0 = (F.1 + u * w') + (-(u * w') - r0) by ring]; exact dvd_add h1 hr0_sub
    · intro hd
      have h1 : Q ∣ F.1 + u * w' := by
        rw [show F.1 + u * w' = (F.1 - r0) - (-(u * w') - r0) by ring]; exact dvd_sub hd hr0_sub
      rw [show c' * F.1 + w' = c' * (F.1 + u * w') - (u * c' - 1) * w' by ring]
      exact dvd_sub (dvd_mul_of_dvd_right h1 c') (dvd_mul_of_dvd_left huc _)
  rw [← card_degreeLTK (K := K) (D - Q.natDegree), ← Finset.card_univ]
  symm
  refine Finset.card_bij
    (fun S _ => ⟨r0 + Q * S.1, Submodule.add_mem _ hr0_D (by
      by_cases hS0 : S.1 = 0
      · rw [hS0, mul_zero]; exact Polynomial.mem_degreeLT.mpr (by simp)
      · exact mem_degreeLTK_of_natDegree_lt (by
          rw [Polynomial.natDegree_mul hQm.ne_zero hS0]
          have := natDegree_lt_of_mem_degreeLTK S.2 hS0; omega))⟩)
    (fun S _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr (by
      change Q ∣ r0 + Q * S.1 - r0; rw [add_sub_cancel_left]; exact dvd_mul_right Q S.1)⟩)
    (fun S₁ _ S₂ _ heq => Subtype.ext (mul_left_cancel₀ hQm.ne_zero (add_left_cancel (congrArg Subtype.val heq))))
    (fun F hF => by
      obtain ⟨S, hS⟩ := (hiff F).mp (Finset.mem_filter.mp hF).2
      have hQS_D : Q * S ∈ Polynomial.degreeLT K D := by rw [← hS]; exact Submodule.sub_mem _ F.2 hr0_D
      have hSm : S ∈ Polynomial.degreeLT K (D - Q.natDegree) := by
        by_cases hS0 : S = 0
        · rw [hS0]; exact Polynomial.mem_degreeLT.mpr (by simp)
        · have hlt := natDegree_lt_of_mem_degreeLTK hQS_D (mul_ne_zero hQm.ne_zero hS0)
          rw [Polynomial.natDegree_mul hQm.ne_zero hS0] at hlt
          exact mem_degreeLTK_of_natDegree_lt (by omega)
      refine ⟨⟨S, hSm⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only; linear_combination -hS)

omit [CharP K 2] in
/-- For `D ≤ deg Q` and `IsCoprime Q c'`, at most `1` polynomial `F ∈ degreeLT K D` satisfies `Q ∣ c' * F + w'`. -/
theorem card_degreeLTK_ap_dvd_le_one {D : ℕ} {c' w' Q : K[X]}
    (hQm : Q.Monic) (hQcop : IsCoprime Q c') (hQD : D ≤ Q.natDegree) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => Q ∣ c' * F.1 + w')).card ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  refine Finset.card_le_one.mpr (fun F₁ hF₁ F₂ hF₂ => ?_)
  have hd1 := (Finset.mem_filter.mp hF₁).2
  have hd2 := (Finset.mem_filter.mp hF₂).2
  have hQdiff : Q ∣ c' * (F₁.1 - F₂.1) := by
    rw [show c' * (F₁.1 - F₂.1) = (c' * F₁.1 + w') - (c' * F₂.1 + w') by ring]; exact dvd_sub hd1 hd2
  have hQF : Q ∣ F₁.1 - F₂.1 := hQcop.dvd_of_dvd_mul_left hQdiff
  have hmem : F₁.1 - F₂.1 ∈ Polynomial.degreeLT K Q.natDegree :=
    Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp (Submodule.sub_mem _ F₁.2 F₂.2))
      (WithBot.coe_le_coe.mpr hQD))
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hQm hmem hQF))

/-! ## §2. 1-Linear Selberg Sieve & Euler-Product Bound for Top-Band Primes `deg P > m` -/

noncomputable def sieve1PrimesK (K : Type*) [Field K] [Fintype K] (z : ℕ) (B : K[X]) : Finset K[X] :=
  (smoothPrimesK K z).filter (fun P => ¬ (P ∣ B))

noncomputable def sieve1SupportsK (K : Type*) [Field K] [Fintype K] (z : ℕ) (B : K[X]) : Finset (Finset K[X]) :=
  (sieve1PrimesK K z B).powerset.filter (fun S => (∑ P ∈ S, P.natDegree) ≤ z)

noncomputable def selberg1GK (S : Finset K[X]) : ℝ :=
  ∏ P ∈ S, ((qK K : ℝ) ^ P.natDegree)⁻¹

noncomputable def selberg1HK (S : Finset K[X]) : ℝ :=
  ∏ P ∈ S, ((qK K : ℝ) ^ P.natDegree - 1)

private theorem selberg1GK_pos (S : Finset K[X]) : 0 < selberg1GK (K := K) S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  exact Finset.prod_pos (fun _ _ => by positivity)

private theorem selberg1HK_pos {z : ℕ} {B : K[X]} {S : Finset K[X]}
    (hS : S ⊆ sieve1PrimesK K z B) : 0 < selberg1HK (K := K) S := by
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  refine Finset.prod_pos (fun P hP => ?_)
  have hIrr := (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (hS hP)).1).2.1
  have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  have h2 : (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
    calc (2 : ℝ) ≤ (qK K : ℝ) ^ 1 := by simpa using h2q
      _ ≤ (qK K : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) h1
  linarith

private theorem selberg1GK_union_eq (S₁ S₂ : Finset K[X]) :
    selberg1GK (K := K) (S₁ ∪ S₂) =
      selberg1GK (K := K) S₁ * selberg1GK (K := K) S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selberg1HK (K := K) E := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h1 : selberg1GK (K := K) (S₁ ∪ S₂) * selberg1GK (K := K) (S₁ ∩ S₂) =
      selberg1GK (K := K) S₁ * selberg1GK (K := K) S₂ := Finset.prod_union_inter
  have hinv : (selberg1GK (K := K) (S₁ ∩ S₂))⁻¹ = ∑ E ∈ (S₁ ∩ S₂).powerset, selberg1HK (K := K) E := by
    unfold selberg1GK selberg1HK
    rw [← Finset.prod_one_add (S₁ ∩ S₂), ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun P _ => by rw [inv_inv]; ring)
  rw [← hinv, ← h1, mul_inv_cancel_right₀ (selberg1GK_pos (K := K) _).ne']

private theorem selberg1_mobius_inv_K (z : ℕ) (B : K[X]) (y : Finset K[X] → ℝ) :
    let U := sieve1SupportsK K z B
    let lam : Finset K[X] → ℝ := fun S =>
      (selberg1GK (K := K) S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
    ∀ E₀ ∈ U, (∑ S ∈ U.filter (fun S => E₀ ⊆ S), lam S * selberg1GK (K := K) S) = y E₀ := by
  intro U lam E₀ hE₀
  have hrew : ∀ S ∈ U.filter (fun S => E₀ ⊆ S),
      lam S * selberg1GK (K := K) S = ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E := fun S _ => by
    dsimp only [lam]; rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (selberg1GK_pos (K := K) S).ne', one_mul]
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
      (∑ S ∈ U.filter (fun S => E₀ ⊆ S ∧ S ⊆ E), (-1 : ℝ) ^ (E.card - S.card)) = if E = E₀ then 1 else 0 := fun E hE => by
    have hEU := (Finset.mem_filter.mp hE).1; have hE₀E := (Finset.mem_filter.mp hE).2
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
        have := Finset.card_le_card hE₀E; omega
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

private theorem selberg1_optimal_form_K (z : ℕ) (B : K[X]) :
    let U := sieve1SupportsK K z B
    let J := ∑ E ∈ U, (selberg1HK (K := K) E)⁻¹
    0 < J ∧ ∃ lam : Finset K[X] → ℝ, lam ∅ = 1 ∧
      (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selberg1GK (K := K) (S₁ ∪ S₂)) = J⁻¹ := by
  intro U J
  have hEmpty : (∅ : Finset K[X]) ∈ U := by simp [U, sieve1SupportsK]
  have hHpos : ∀ E ∈ U, 0 < selberg1HK (K := K) E := fun _ hE =>
    selberg1HK_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  have hJpos : 0 < J := by
    have h1 := Finset.single_le_sum (fun E hE => inv_nonneg.mpr (hHpos E hE).le) hEmpty
    have h0 : (selberg1HK (K := K) ∅)⁻¹ = 1 := by simp [selberg1HK]
    linarith
  let y : Finset K[X] → ℝ := fun E => (-1 : ℝ) ^ E.card / (selberg1HK (K := K) E * J)
  let lam : Finset K[X] → ℝ := fun S =>
    (selberg1GK (K := K) S)⁻¹ * ∑ E ∈ U.filter (fun E => S ⊆ E), (-1 : ℝ) ^ (E.card - S.card) * y E
  have hmob := selberg1_mobius_inv_K (K := K) z B y
  refine ⟨hJpos, lam, ?_, ?_⟩
  · dsimp only [lam, y]
    rw [show selberg1GK (K := K) ∅ = 1 from rfl, inv_one, one_mul,
      show U.filter (fun E => ∅ ⊆ E) = U by ext E; simp]
    have hterm : ∀ E ∈ U, (-1 : ℝ) ^ (E.card - (∅ : Finset K[X]).card) *
        ((-1 : ℝ) ^ E.card / (selberg1HK (K := K) E * J)) = (selberg1HK (K := K) E)⁻¹ / J := fun E _ => by
      simp only [Finset.card_empty, Nat.sub_zero]
      have hsq : (-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc _ = ((-1 : ℝ) ^ E.card * (-1 : ℝ) ^ E.card) / (selberg1HK (K := K) E * J) := by ring
        _ = (selberg1HK (K := K) E)⁻¹ / J := by rw [hsq]; field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self hJpos.ne']
  · have hdiag : (∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selberg1GK (K := K) (S₁ ∪ S₂)) =
        ∑ E ∈ U, selberg1HK (K := K) E * (∑ S ∈ U.filter (fun S => E ⊆ S), lam S * selberg1GK (K := K) S) ^ 2 := by
      simp_rw [selberg1GK_union_eq]
      have hpt : ∀ S₁ ∈ U, ∀ S₂ ∈ U,
          lam S₁ * lam S₂ * (selberg1GK (K := K) S₁ * selberg1GK (K := K) S₂ * ∑ E ∈ (S₁ ∩ S₂).powerset, selberg1HK (K := K) E) =
          ∑ E ∈ U, if E ⊆ S₁ ∧ E ⊆ S₂ then selberg1HK (K := K) E * (lam S₁ * selberg1GK (K := K) S₁) * (lam S₂ * selberg1GK (K := K) S₂) else 0 := by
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
              if E ⊆ S₁ ∧ E ⊆ S₂ then selberg1HK (K := K) E * (lam S₁ * selberg1GK (K := K) S₁) * (lam S₂ * selberg1GK (K := K) S₂) else 0 :=
            Finset.sum_congr rfl (fun S₁ hS₁ => Finset.sum_congr rfl (fun S₂ hS₂ => hpt S₁ hS₁ S₂ hS₂))
        _ = ∑ E ∈ U, ∑ S₁ ∈ U, ∑ S₂ ∈ U,
              if E ⊆ S₁ ∧ E ⊆ S₂ then selberg1HK (K := K) E * (lam S₁ * selberg1GK (K := K) S₁) * (lam S₂ * selberg1GK (K := K) S₂) else 0 := by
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
    have hterm : ∀ E ∈ U, selberg1HK (K := K) E * y E ^ 2 = (selberg1HK (K := K) E)⁻¹ / J ^ 2 := fun E hE => by
      dsimp only [y]
      have hsq : ((-1 : ℝ) ^ E.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, hsq, mul_pow]; field_simp [(hHpos E hE).ne', hJpos.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sq, div_mul_eq_div_div, div_self hJpos.ne', one_div]

/-- Lower bound on `J₁ = ∑_{E ∈ U} (h₁ E)⁻¹` via unique coprime factorization of monic polynomials of degree `≤ z`. -/
private theorem selberg1_J_lower_bound (z : ℕ) {B : K[X]} (hBm : B.Monic) :
    ((z + 1 : ℕ) : ℝ) ≤
      (∏ P ∈ irredSuppK B, (1 - ((qK K : ℝ) ^ P.natDegree)⁻¹)⁻¹) *
        ∑ E ∈ sieve1SupportsK K z B, (selberg1HK (K := K) E)⁻¹ := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  set U := sieve1SupportsK K z B
  set M_all := monicDegLeFinsetK K z
  set M_cop := M_all.filter (fun F => IsCoprime F B)
  set M_bad := M_all.filter (fun F => irredSuppK F ⊆ irredSuppK B)
  -- Step 1: `z + 1 = ∑_{F ∈ M_all} q^{-deg F}`
  have hsum_all : ∑ F ∈ M_all, ((qK K : ℝ) ^ F.natDegree)⁻¹ = ((z + 1 : ℕ) : ℝ) := by
    unfold M_all monicDegLeFinsetK
    rw [Finset.sum_biUnion]
    · calc ∑ d ∈ Finset.range (z + 1),
              ∑ F ∈ (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d; (Finset.univ : Finset (MonicDegK K d)).image Subtype.val),
                ((qK K : ℝ) ^ F.natDegree)⁻¹
            = ∑ d ∈ Finset.range (z + 1), (1 : ℝ) := Finset.sum_congr rfl (fun d _ => by
              let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
              rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
              have hc : ∀ M : MonicDegK K d, ((qK K : ℝ) ^ M.1.natDegree)⁻¹ = ((qK K : ℝ) ^ d)⁻¹ := fun M => by rw [M.2.2]
              simp_rw [hc, Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow]
              exact mul_inv_cancel₀ (by positivity))
        _ = ((z + 1 : ℕ) : ℝ) := by simp
    · intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro F h1 h2
      obtain ⟨M₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨M₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (by rw [← M₁.2.2, ← heq, M₂.2.2])
  -- Step 2: `∑_{F ∈ M_all} q^{-deg F} ≤ (∑_{F ∈ M_bad} q^{-deg F}) * (∑_{F ∈ M_cop} q^{-deg F})`
  have hfactor : ∑ F ∈ M_all, ((qK K : ℝ) ^ F.natDegree)⁻¹ ≤
      (∑ F ∈ M_bad, ((qK K : ℝ) ^ F.natDegree)⁻¹) * (∑ F ∈ M_cop, ((qK K : ℝ) ^ F.natDegree)⁻¹) := by
    rw [Finset.sum_mul_sum]
    have hmap : ∀ F ∈ M_all, ∃ p ∈ M_bad ×ˢ M_cop, p.1 * p.2 = F := fun F hF => by
      obtain ⟨hFm, hFd⟩ := (mem_monicDegLeFinsetK).mp hF
      set Fbad := ∏ P ∈ (irredSuppK F).filter (fun P => P ∈ irredSuppK B), P ^ multK F P
      set Fgood := ∏ P ∈ (irredSuppK F).filter (fun P => P ∉ irredSuppK B), P ^ multK F P
      have hprod : Fbad * Fgood = F := by
        dsimp only [Fbad, Fgood]
        rw [Finset.prod_filter_mul_prod_filter_not, ← monic_eq_prod_irredSuppK hFm]
      have hbm : Fbad.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)
      have hgm : Fgood.Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1).pow _)
      have hbd : Fbad.natDegree ≤ z := (Polynomial.natDegree_le_of_dvd ⟨Fgood, hprod.symm⟩ hFm.ne_zero).trans hFd
      have hgd : Fgood.natDegree ≤ z := (Polynomial.natDegree_le_of_dvd ⟨Fbad, by rw [mul_comm]; exact hprod.symm⟩ hFm.ne_zero).trans hFd
      have hbad_sub : irredSuppK Fbad ⊆ irredSuppK B := fun P hP => by
        have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
        have hPd : P ∣ Fbad := ((mem_irredSuppK_iff hbm.ne_zero).mp hP).2.2
        have aux : ∀ s : Finset K[X], P ∣ ∏ Q ∈ s, Q ^ multK F Q → ∃ Q ∈ s, P ∣ Q := fun s => by
          induction s using Finset.induction_on with
          | empty => intro h; exact absurd h hPpr.not_dvd_one
          | insert Q s hQs ih =>
            intro h; rw [Finset.prod_insert hQs] at h
            rcases hPpr.dvd_or_dvd h with h1 | h2
            · exact ⟨Q, Finset.mem_insert_self Q s, hPpr.dvd_of_dvd_pow h1⟩
            · obtain ⟨R, hR, hPR⟩ := ih h2; exact ⟨R, Finset.mem_insert_of_mem hR, hPR⟩
        obtain ⟨Q, hQ, hPQ⟩ := aux _ hPd
        have hQf := Finset.mem_filter.mp hQ
        rw [monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1) hPpr (prime_of_mem_irredSuppK hQf.1) hPQ]
        exact hQf.2
      have hgood_cop : IsCoprime Fgood B := by
        refine IsCoprime.prod_left (fun P hP => IsCoprime.pow_left ?_)
        have hPf := Finset.mem_filter.mp hP
        exact (irreducible_of_mem_irredSuppK hPf.1).coprime_iff_not_dvd.mpr (fun hd =>
          hPf.2 ((mem_irredSuppK_iff hBm.ne_zero).mpr ⟨monic_of_mem_irredSuppK hPf.1, irreducible_of_mem_irredSuppK hPf.1, hd⟩))
      exact ⟨(Fbad, Fgood), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(mem_monicDegLeFinsetK).mpr ⟨hbm, hbd⟩, hbad_sub⟩,
        Finset.mem_filter.mpr ⟨(mem_monicDegLeFinsetK).mpr ⟨hgm, hgd⟩, hgood_cop⟩⟩, hprod⟩
    choose f hf using hmap
    have hinj : ∀ (F₁ : K[X]) (h1 : F₁ ∈ M_all) (F₂ : K[X]) (h2 : F₂ ∈ M_all), f F₁ h1 = f F₂ h2 → F₁ = F₂ := fun F₁ h1 F₂ h2 heq => by
      rw [← (hf F₁ h1).2, ← (hf F₂ h2).2, heq]
    calc ∑ F ∈ M_all, ((qK K : ℝ) ^ F.natDegree)⁻¹
        = ∑ F ∈ M_all.attach, ((qK K : ℝ) ^ (f F.1 F.2).1.natDegree)⁻¹ * ((qK K : ℝ) ^ (f F.1 F.2).2.natDegree)⁻¹ := by
          rw [← Finset.sum_attach]; refine Finset.sum_congr rfl (fun F _ => ?_)
          have h1 := (hf F.1 F.2).1
          have hm1 := ((mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1).1
          have hm2 := ((mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).1).1
          have hdeg : F.1.natDegree = (f F.1 F.2).1.natDegree + (f F.1 F.2).2.natDegree := by
            conv_lhs => rw [← (hf F.1 F.2).2]
            exact Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero
          rw [hdeg, pow_add, mul_inv]
      _ = ∑ p ∈ M_all.attach.image (fun F => f F.1 F.2), ((qK K : ℝ) ^ p.1.natDegree)⁻¹ * ((qK K : ℝ) ^ p.2.natDegree)⁻¹ := by
          rw [Finset.sum_image (fun F₁ _ F₂ _ heq => Subtype.ext (hinj F₁.1 F₁.2 F₂.1 F₂.2 heq))]
      _ ≤ ∑ p ∈ M_bad ×ˢ M_cop, ((qK K : ℝ) ^ p.1.natDegree)⁻¹ * ((qK K : ℝ) ^ p.2.natDegree)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
            obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hp; exact (hf F.1 F.2).1) (fun _ _ _ => by positivity)
      _ = ∑ i ∈ M_bad, ∑ j ∈ M_cop, ((qK K : ℝ) ^ i.natDegree)⁻¹ * ((qK K : ℝ) ^ j.natDegree)⁻¹ :=
          Finset.sum_product _ _ _
  -- Step 3: `∑_{F ∈ M_bad} q^{-deg F} ≤ ∏_{P ∈ irredSuppK B} (1 - q^{-deg P})⁻¹`
  have hbad_le : ∑ F ∈ M_bad, ((qK K : ℝ) ^ F.natDegree)⁻¹ ≤
      ∏ P ∈ irredSuppK B, (1 - ((qK K : ℝ) ^ P.natDegree)⁻¹)⁻¹ := by
    let g_exp : K[X] → (K[X] → ℕ) := fun F P => multK F P
    set Box : Finset (K[X] → ℕ) := Fintype.piFinset (fun P : irredSuppK B => Finset.range (z + 1)) |>.image
      (fun e P => if hP : P ∈ irredSuppK B then e ⟨P, hP⟩ else 0)
    have hprod_ge : ∏ P ∈ irredSuppK B, ∑ e ∈ Finset.range (z + 1), (((qK K : ℝ) ^ P.natDegree)⁻¹) ^ e ≤
        ∏ P ∈ irredSuppK B, (1 - ((qK K : ℝ) ^ P.natDegree)⁻¹)⁻¹ := by
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun P hP => ?_)
      have hlt1 : ((qK K : ℝ) ^ P.natDegree)⁻¹ < 1 := by
        have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP)
        have h2 : (1 : ℝ) < (qK K : ℝ) ^ P.natDegree := by
          have : (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
            calc (2 : ℝ) ≤ (qK K : ℝ) ^ 1 := by simpa using h2q
              _ ≤ (qK K : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) h1
          linarith
        exact inv_lt_one_of_one_lt₀ h2
      rw [geom_sum_eq hlt1.ne, show ((((qK K : ℝ) ^ P.natDegree)⁻¹) ^ (z + 1) - 1) / (((qK K : ℝ) ^ P.natDegree)⁻¹ - 1) =
        (1 - (((qK K : ℝ) ^ P.natDegree)⁻¹) ^ (z + 1)) / (1 - ((qK K : ℝ) ^ P.natDegree)⁻¹) by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]]
      rw [inv_eq_one_div (1 - ((qK K : ℝ) ^ P.natDegree)⁻¹)]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (inv_nonneg.mpr (pow_nonneg hqpos.le P.natDegree)) (z + 1)]) (by linarith)
    refine le_trans ?_ hprod_ge
    rw [Finset.prod_sum]
    calc ∑ F ∈ M_bad, ((qK K : ℝ) ^ F.natDegree)⁻¹
        = ∑ F ∈ M_bad, ∏ P ∈ (irredSuppK B).attach, (((qK K : ℝ) ^ P.1.natDegree)⁻¹) ^ (multK F P.1) := by
          refine Finset.sum_congr rfl (fun F hF => ?_)
          obtain ⟨hFm, _⟩ := (mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp hF).1
          have hsub := (Finset.mem_filter.mp hF).2
          have hFdeg : F.natDegree = ∑ P ∈ irredSuppK B, multK F P * P.natDegree := by
            have hprod : F = ∏ P ∈ irredSuppK B, P ^ multK F P := by
              conv_lhs => rw [monic_eq_prod_irredSuppK hFm]
              exact Finset.prod_subset hsub (fun P _ hPn => by
                have h0 : multK F P = 0 := by
                  by_contra hne; exact hPn (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
                rw [h0, pow_zero])
            conv_lhs => rw [hprod]
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (monic_of_mem_irredSuppK hP).pow _)]
            exact Finset.sum_congr rfl (fun P hP => (monic_of_mem_irredSuppK hP).natDegree_pow _)
          simp_rw [← inv_pow]
          rw [hFdeg, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_attach (irredSuppK B) (fun P => (qK K : ℝ)⁻¹ ^ (multK F P * P.natDegree))]
          refine Finset.prod_congr rfl (fun P _ => by rw [← pow_mul, mul_comm])
      _ ≤ ∑ e ∈ (irredSuppK B).pi (fun _ => Finset.range (z + 1)),
            ∏ P ∈ (irredSuppK B).attach, (((qK K : ℝ) ^ P.1.natDegree)⁻¹) ^ (e P.1 P.2) := by
          have hinj : Set.InjOn (fun F (P : K[X]) (_ : P ∈ irredSuppK B) => multK F P) (M_bad : Set K[X]) := by
            intro F₁ hF₁ F₂ hF₂ heq
            have h1m := ((mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp hF₁).1).1
            have h2m := ((mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp hF₂).1).1
            have h1s := (Finset.mem_filter.mp hF₁).2
            have h2s := (Finset.mem_filter.mp hF₂).2
            have hF1eq : F₁ = ∏ P ∈ irredSuppK B, P ^ multK F₁ P := by
              conv_lhs => rw [monic_eq_prod_irredSuppK h1m]
              exact Finset.prod_subset h1s (fun P _ hPn => by
                have h0 : multK F₁ P = 0 := by by_contra hne; exact hPn (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
                rw [h0, pow_zero])
            have hF2eq : F₂ = ∏ P ∈ irredSuppK B, P ^ multK F₂ P := by
              conv_lhs => rw [monic_eq_prod_irredSuppK h2m]
              exact Finset.prod_subset h2s (fun P _ hPn => by
                have h0 : multK F₂ P = 0 := by by_contra hne; exact hPn (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hne)))
                rw [h0, pow_zero])
            rw [hF1eq, hF2eq]; refine Finset.prod_congr rfl (fun P hP => by
              have h := congrFun (congrFun heq P) hP; dsimp only at h; rw [h])
          rw [← Finset.sum_image (f := fun e : ∀ P ∈ irredSuppK B, ℕ =>
                ∏ P ∈ (irredSuppK B).attach, (((qK K : ℝ) ^ P.1.natDegree)⁻¹) ^ (e P.1 P.2))
            (g := fun F (P : K[X]) (_ : P ∈ irredSuppK B) => multK F P) (fun a ha b hb h => hinj ha hb h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => by positivity)
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp he
          rw [Finset.mem_pi]; intro P hP
          obtain ⟨hFm, hFd⟩ := (mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp hF).1
          have hPmon := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
          have hdeg := Polynomial.natDegree_le_of_dvd ((pow_dvd_iff_multK_le hPmon hPpr hFm.ne_zero (multK F P)).mpr le_rfl) hFm.ne_zero
          rw [hPmon.natDegree_pow] at hdeg
          have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hPpr.irreducible
          have hmul : multK F P ≤ multK F P * P.natDegree := Nat.le_mul_of_pos_right _ (by omega)
          exact Finset.mem_range.mpr (by omega)
  -- Step 4: `∑_{F ∈ M_cop} q^{-deg F} ≤ ∑_{E ∈ U} (selberg1HK E)⁻¹`
  have hcop_le : ∑ F ∈ M_cop, ((qK K : ℝ) ^ F.natDegree)⁻¹ ≤ ∑ E ∈ U, (selberg1HK (K := K) E)⁻¹ := by
    have hmap : ∀ F ∈ M_cop, irredSuppK F ∈ U := fun F hF => by
      obtain ⟨hFm, hFd⟩ := (mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp hF).1
      have hcop := (Finset.mem_filter.mp hF).2
      have hdvd_prod : (∏ P ∈ irredSuppK F, P) ∣ F :=
        (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
          (fun _ hP => prime_of_mem_irredSuppK hP) F).mpr
          (fun _ hP => ((mem_irredSuppK_iff hFm.ne_zero).mp hP).2.2)
      have hsum_le : (∑ P ∈ irredSuppK F, P.natDegree) ≤ z := by
        have hle := Polynomial.natDegree_le_of_dvd hdvd_prod hFm.ne_zero
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hle; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun P hP => ?_), hsum_le⟩
      have hPm := monic_of_mem_irredSuppK hP; have hIrr := irreducible_of_mem_irredSuppK hP
      have hPdF := ((mem_irredSuppK_iff hFm.ne_zero).mp hP).2.2
      have hPle : P.natDegree ≤ z := (Polynomial.natDegree_le_of_dvd hPdF hFm.ne_zero).trans hFd
      refine Finset.mem_filter.mpr ⟨mem_smoothPrimesK_iff.mpr ⟨hPm, hIrr, hPle⟩, fun hPB => ?_⟩
      exact hIrr.not_isUnit (hcop.isUnit_of_dvd' hPdF hPB)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_le_sum (fun E hE => ?_)
    have hEsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1
    -- For fixed `E ∈ U`, every `F` with `irredSuppK F = E` has exponents `e_P ∈ [1, z]`
    have hprod_le : ∏ P ∈ E, ∑ e ∈ Finset.Icc 1 z, (((qK K : ℝ) ^ P.natDegree)⁻¹) ^ e ≤ (selberg1HK (K := K) E)⁻¹ := by
      unfold selberg1HK; rw [← Finset.prod_inv_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun P hP => ?_)
      have hIrr := (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (hEsub hP)).1).2.1
      have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
      have hqP : (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
        calc (2 : ℝ) ≤ (qK K : ℝ) ^ 1 := by simpa using h2q
          _ ≤ (qK K : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) h1
      set x := ((qK K : ℝ) ^ P.natDegree)⁻¹
      have hxpos : 0 < x := by positivity
      have hxlt1 : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have hshift : ∑ e ∈ Finset.Icc 1 z, x ^ e = x * ∑ j ∈ Finset.range z, x ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e _ => e - 1)
          (fun e he => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp he; omega))
          (fun e1 h1 e2 h2 heq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun e he => by have := Finset.mem_Icc.mp he; rw [← pow_succ', Nat.sub_add_cancel this.1])
      rw [hshift, geom_sum_eq hxlt1.ne]
      have hrew : x * ((x ^ z - 1) / (x - 1)) = (1 - x ^ z) / ((qK K : ℝ) ^ P.natDegree - 1) := by
        have hqP_ne : (qK K : ℝ) ^ P.natDegree ≠ 0 := by positivity
        have hx1 : 1 - x ≠ 0 := by linarith
        have hq1 : (qK K : ℝ) ^ P.natDegree - 1 ≠ 0 := by linarith
        rw [← neg_div_neg_eq (x ^ z - 1), neg_sub, neg_sub, mul_div_assoc', div_eq_div_iff hx1 hq1]
        have hxq : x * (qK K : ℝ) ^ P.natDegree = 1 := inv_mul_cancel₀ hqP_ne
        calc x * (1 - x ^ z) * ((qK K : ℝ) ^ P.natDegree - 1)
            = (1 - x ^ z) * (x * (qK K : ℝ) ^ P.natDegree - x) := by ring
          _ = (1 - x ^ z) * (1 - x) := by rw [hxq]
      rw [hrew, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hxpos.le z]) (by linarith)
    refine le_trans ?_ hprod_le
    rw [Finset.prod_sum]
    set Fib := M_cop.filter (fun F => irredSuppK F = E)
    calc ∑ F ∈ Fib, ((qK K : ℝ) ^ F.natDegree)⁻¹
        = ∑ F ∈ Fib, ∏ P ∈ E.attach, (((qK K : ℝ) ^ P.1.natDegree)⁻¹) ^ (multK F P.1) := by
          refine Finset.sum_congr rfl (fun F hF => ?_)
          have hFm := ((mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1).1
          have hEq := (Finset.mem_filter.mp hF).2
          have hFdeg : F.natDegree = ∑ P ∈ E, multK F P * P.natDegree := by
            conv_lhs => rw [monic_eq_prod_irredSuppK hFm, hEq]
            rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (hEsub hP)).1).1.pow _)]
            exact Finset.sum_congr rfl (fun P hP => (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (hEsub hP)).1).1.natDegree_pow _)
          simp_rw [← inv_pow]
          rw [hFdeg, ← Finset.prod_pow_eq_pow_sum,
            ← Finset.prod_attach E (fun P => (qK K : ℝ)⁻¹ ^ (multK F P * P.natDegree))]
          refine Finset.prod_congr rfl (fun P _ => by rw [← pow_mul, mul_comm])
      _ ≤ ∑ e ∈ E.pi (fun _ => Finset.Icc 1 z), ∏ P ∈ E.attach, (((qK K : ℝ) ^ P.1.natDegree)⁻¹) ^ (e P.1 P.2) := by
          have hinj : Set.InjOn (fun F (P : K[X]) (_ : P ∈ E) => multK F P) (Fib : Set K[X]) := fun F₁ h1 F₂ h2 heq => by
            have h1m := ((mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1).1
            have h2m := ((mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).1
            rw [monic_eq_prod_irredSuppK h1m, monic_eq_prod_irredSuppK h2m,
              (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
            exact Finset.prod_congr rfl (fun P hP => by
              have h := congrFun (congrFun heq P) hP; dsimp only at h; rw [h])
          rw [← Finset.sum_image (f := fun e : ∀ P ∈ E, ℕ =>
                ∏ P ∈ E.attach, (((qK K : ℝ) ^ P.1.natDegree)⁻¹) ^ (e P.1 P.2))
            (g := fun F (P : K[X]) (_ : P ∈ E) => multK F P) (fun a ha b hb h => hinj ha hb h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) (fun _ _ _ => by positivity)
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp he
          rw [Finset.mem_pi]; intro P hP
          obtain ⟨hFm, hFd⟩ := (mem_monicDegLeFinsetK).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1
          have hPF : P ∈ irredSuppK F := (Finset.mem_filter.mp hF).2.symm ▸ hP
          have hpos := multK_pos_of_mem_irredSuppK hPF
          have hPmon := monic_of_mem_irredSuppK hPF; have hPpr := prime_of_mem_irredSuppK hPF
          have hdeg := Polynomial.natDegree_le_of_dvd ((pow_dvd_iff_multK_le hPmon hPpr hFm.ne_zero (multK F P)).mpr le_rfl) hFm.ne_zero
          rw [hPmon.natDegree_pow] at hdeg
          have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hPpr.irreducible
          have hmul : multK F P ≤ multK F P * P.natDegree := Nat.le_mul_of_pos_right _ (by omega)
          exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩
  have h1 : ((z + 1 : ℕ) : ℝ) ≤ (∑ F ∈ M_bad, ((qK K : ℝ) ^ F.natDegree)⁻¹) * (∑ F ∈ M_cop, ((qK K : ℝ) ^ F.natDegree)⁻¹) := by
    rw [← hsum_all]; exact hfactor
  have hbad_nn : 0 ≤ ∑ F ∈ M_bad, ((qK K : ℝ) ^ F.natDegree)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hcop_nn : 0 ≤ ∑ F ∈ M_cop, ((qK K : ℝ) ^ F.natDegree)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hprod_nn : 0 ≤ ∏ P ∈ irredSuppK B, (1 - ((qK K : ℝ) ^ P.natDegree)⁻¹)⁻¹ :=
    Finset.prod_nonneg (fun P hP => by
      have h1' : 1 ≤ P.natDegree := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP)
      have h2' : (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
        calc (2 : ℝ) ≤ (qK K : ℝ) ^ 1 := by simpa using h2q
          _ ≤ (qK K : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by linarith) h1'
      have : ((qK K : ℝ) ^ P.natDegree)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2'
      exact inv_nonneg.mpr (by linarith))
  exact h1.trans (mul_le_mul hbad_le hcop_le hcop_nn hprod_nn)

/-- Elementary uniform Euler product bound: `∏_{P ∣ B} (1 - q^{-deg P})⁻¹ ≤ 81 * (k + 1)^2` for `deg B ≤ k`. -/
theorem euler_prod_inv_le_sq {B : K[X]} {k : ℕ} (hBm : B.Monic) (hBk : B.natDegree ≤ k) :
    (∏ P ∈ irredSuppK B, (1 - ((qK K : ℝ) ^ P.natDegree)⁻¹)⁻¹) ≤ 81 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have h2q : (2 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast two_le_qK (K := K)
  set r := Nat.log 2 (k + 1) + 1
  have hr1 : 1 ≤ r := by dsimp only [r]; omega
  have hr_le : r ≤ k + 1 := by
    have h1 : Nat.log 2 (k + 1) ≤ k := by
      have hlt : Nat.log 2 (k + 1) < k + 1 := Nat.log_lt_self 2 (by omega)
      omega
    dsimp only [r]; omega
  have h2r_gt : k + 1 < 2 ^ r := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (k + 1)
  have hstep1 : ∏ P ∈ irredSuppK B, (1 - ((qK K : ℝ) ^ P.natDegree)⁻¹)⁻¹ ≤
      Real.exp (∑ P ∈ irredSuppK B, 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun P hP => by
      have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP)
      have h2 : (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree :=
        (show (2 : ℝ) ≤ (qK K : ℝ) ^ 1 by simpa using h2q).trans (pow_le_pow_right₀ (by linarith) h1)
      have : ((qK K : ℝ) ^ P.natDegree)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
      exact inv_nonneg.mpr (by linarith)) (fun P hP => by
      have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP)
      have h2 : (2 : ℝ) ≤ (qK K : ℝ) ^ P.natDegree :=
        (show (2 : ℝ) ≤ (qK K : ℝ) ^ 1 by simpa using h2q).trans (pow_le_pow_right₀ (by linarith) h1)
      set x := ((qK K : ℝ) ^ P.natDegree)⁻¹
      have hx0 : 0 ≤ x := by positivity
      have hx2 : x ≤ 1 / 2 := by dsimp only [x]; rw [one_div]; exact inv_anti₀ (by norm_num) h2
      have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_comm₀ (by linarith) (by linarith)]
        have : (1 - x) * (1 + 2 * x) = 1 + x * (1 - 2 * x) := by ring
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        nlinarith
      exact hinv.trans (by linarith [Real.add_one_le_exp (2 * x)]))
  -- Split `irredSuppK B` into `deg P ≤ r` and `deg P > r`
  have hsplit : ∑ P ∈ irredSuppK B, 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹ =
      (∑ P ∈ (irredSuppK B).filter (fun P => P.natDegree ≤ r), 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹) +
      (∑ P ∈ (irredSuppK B).filter (fun P => ¬ P.natDegree ≤ r), 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hsmall : (∑ P ∈ (irredSuppK B).filter (fun P => P.natDegree ≤ r), 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹) ≤
      2 * (1 + Real.log (r : ℝ)) := by
    have hsub : (irredSuppK B).filter (fun P => P.natDegree ≤ r) ⊆ (Finset.Icc 1 r).biUnion (fun d => monicIrredFinsetK K d) := by
      intro P hP; obtain ⟨hPm, hle⟩ := Finset.mem_filter.mp hP
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_Icc.mpr ⟨Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hPm), hle⟩,
        mem_monicIrredFinsetK_iff.mpr ⟨monic_of_mem_irredSuppK hPm, irreducible_of_mem_irredSuppK hPm, rfl⟩⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun P : K[X] => 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹)
      hsub (fun _ _ _ => by positivity)
    rw [Finset.sum_biUnion] at h1
    · refine h1.trans ?_
      have hharm : ∀ m : ℕ, 1 ≤ m → (∑ d ∈ Finset.Icc 1 m, (1 : ℝ) / (d : ℝ)) ≤ 1 + Real.log (m : ℝ) := by
        intro m; induction m with
        | zero => omega
        | succ m ih =>
          intro _
          by_cases hm0 : m = 0
          · subst hm0; simp
          · have hm1 : 1 ≤ m := by omega
            have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hih := ih hm1
            have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
            have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
              have hle := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
              rw [Real.log_div hmpos.ne' hm1pos.ne'] at hle
              have hsub_eq : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = - (1 / ((m + 1 : ℕ) : ℝ)) := by
                push_cast; field_simp [hm1pos.ne']; ring
              linarith
            linarith
      calc ∑ d ∈ Finset.Icc 1 r, ∑ P ∈ monicIrredFinsetK K d, 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹
          ≤ ∑ d ∈ Finset.Icc 1 r, 2 * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum (fun d hd => by
            have hd1 := (Finset.mem_Icc.mp hd).1
            have hcongr : ∑ P ∈ monicIrredFinsetK K d, 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹ =
                (Iq K d : ℝ) * (2 * ((qK K : ℝ) ^ d)⁻¹) := by
              rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]),
                Finset.sum_const, nsmul_eq_mul]; rfl
            rw [hcongr]
            have hIq : (d : ℝ) * (Iq K d : ℝ) ≤ (qK K : ℝ) ^ d := by exact_mod_cast Iq_upper_bound (K := K) hd1
            have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
            have hIq' : (Iq K d : ℝ) * ((qK K : ℝ) ^ d)⁻¹ ≤ 1 / (d : ℝ) := by
              rw [le_div_iff₀ hdpos, mul_comm, ← mul_assoc, mul_inv_le_iff₀ (by positivity)]
              simpa [one_mul] using hIq
            linarith)
        _ = 2 * ∑ d ∈ Finset.Icc 1 r, (1 : ℝ) / (d : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (1 + Real.log (r : ℝ)) := mul_le_mul_of_nonneg_left (hharm r hr1) (by norm_num)
    · intro d₁ _ d₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro P h1 h2
      exact hne ((mem_monicIrredFinsetK_iff.mp h1).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp h2).2.2)
  have hlarge : (∑ P ∈ (irredSuppK B).filter (fun P => ¬ P.natDegree ≤ r), 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹) ≤ 2 := by
    have hcard : ((irredSuppK B).filter (fun P => ¬ P.natDegree ≤ r)).card ≤ k := by
      have h1 : (irredSuppK B).card ≤ B.natDegree := by
        have hdvd := (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
          (fun _ hP => prime_of_mem_irredSuppK hP) B).mpr (fun _ hP => ((mem_irredSuppK_iff hBm.ne_zero).mp hP).2.2)
        have hdeg := Polynomial.natDegree_le_of_dvd hdvd hBm.ne_zero
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hdeg
        calc (irredSuppK B).card = ∑ _P ∈ irredSuppK B, 1 := by simp
          _ ≤ ∑ P ∈ irredSuppK B, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
          _ ≤ B.natDegree := hdeg
      exact (Finset.card_filter_le _ _).trans (h1.trans hBk)
    calc _ ≤ ∑ _P ∈ (irredSuppK B).filter (fun P => ¬ P.natDegree ≤ r), (2 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun P hP => by
            have hgt : r < P.natDegree := by have := (Finset.mem_filter.mp hP).2; omega
            have hqp : ((k + 1 : ℕ) : ℝ) ≤ (qK K : ℝ) ^ P.natDegree := by
              have h1 : k + 1 ≤ 2 ^ P.natDegree := le_trans (le_of_lt h2r_gt) (Nat.pow_le_pow_right (by norm_num) (le_of_lt hgt))
              have h2 : (2 : ℝ) ^ P.natDegree ≤ (qK K : ℝ) ^ P.natDegree := pow_le_pow_left₀ (by norm_num) h2q P.natDegree
              exact (by exact_mod_cast h1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ P.natDegree).trans h2
            rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hqp) (by norm_num))
      _ = (((irredSuppK B).filter (fun P => ¬ P.natDegree ≤ r)).card : ℝ) * (2 / ((k + 1 : ℕ) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k + 1 : ℕ) : ℝ) * (2 / ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (hcard.trans (Nat.le_succ k))) (by positivity)
      _ = 2 := by field_simp
  refine hstep1.trans ?_
  rw [hsplit]
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hexp4 : Real.exp 4 ≤ 81 := by
    have h1 : Real.exp 1 ≤ 3 := le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    calc Real.exp 4 = Real.exp ((4 : ℕ) * 1) := by norm_num
      _ = (Real.exp 1) ^ 4 := Real.exp_nat_mul 1 4
      _ ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
      _ = 81 := by norm_num
  calc Real.exp ((∑ P ∈ (irredSuppK B).filter (fun P => P.natDegree ≤ r), 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹) +
          (∑ P ∈ (irredSuppK B).filter (fun P => ¬ P.natDegree ≤ r), 2 * ((qK K : ℝ) ^ P.natDegree)⁻¹))
      ≤ Real.exp (4 + 2 * Real.log (r : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp 4 * (r : ℝ) ^ 2 := by
        rw [Real.exp_add, show (2 : ℝ) * Real.log (r : ℝ) = ((2 : ℕ) : ℝ) * Real.log (r : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hrpos]
    _ ≤ 81 * ((k + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul hexp4 (pow_le_pow_left₀ hrpos.le (by exact_mod_cast hr_le) 2) (sq_nonneg _) (by norm_num)

/-- 1-Linear Selberg Sieve for irreducibility of `c' * M + w'` (`M ∈ MonicDegK K d`, `IsCoprime c' w'`). -/
theorem selberg_irred_ap_density_le {d k : ℕ} {c' w' : K[X]}
    (hc'm : c'.Monic) (hc'k : c'.natDegree ≤ k) (_hcop : IsCoprime c' w')
    (hw' : w'.natDegree < c'.natDegree + d) (hd2 : 2 ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => Irreducible (c' * M.1 + w'))).card : ℝ) /
      (qK K : ℝ) ^ d ≤ 81 * ((k + 1 : ℕ) : ℝ) ^ 2 / ((d / 2 + 1 : ℕ) : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set z := d / 2
  set U := sieve1SupportsK K z c'
  obtain ⟨hJpos, lam, hlam0, hopt⟩ := selberg1_optimal_form_K (K := K) z c'
  have hU_props : ∀ S ∈ U, (∀ P ∈ S, P.Monic ∧ Prime P ∧ ¬ (P ∣ c')) ∧ (∑ P ∈ S, P.natDegree) ≤ z := fun S hS => by
    obtain ⟨hSp, hSdeg⟩ := Finset.mem_filter.mp hS
    refine ⟨fun P hP => ?_, hSdeg⟩
    have hm := Finset.mem_filter.mp (Finset.mem_powerset.mp hSp hP)
    have hs := mem_smoothPrimesK_iff.mp hm.1
    exact ⟨hs.1, UniqueFactorizationMonoid.irreducible_iff_prime.mp hs.2.1, hm.2⟩
  -- For any irreducible `c' * M + w'` (degree `c'.natDegree + d > z`), no `P ∈ sieve1PrimesK K z c'` divides it!
  have hsurv : ∀ M : MonicDegK K d, Irreducible (c' * M.1 + w') →
      ∀ S ∈ U, ((∏ P ∈ S, P) ∣ c' * M.1 + w') → S = ∅ := fun M hIrr S hS hdvd => by
    by_contra hne
    obtain ⟨P, hPS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hPpr := (hU_props S hS).1 P hPS
    have hPdeg : P.natDegree ≤ z := (mem_smoothPrimesK_iff.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hPS)).1).2.2
    have hPdM : P ∣ c' * M.1 + w' := dvd_trans (Finset.dvd_prod_of_mem _ hPS) hdvd
    have hFM_mon : (c' * M.1 + w').Monic ∧ (c' * M.1 + w').natDegree = c'.natDegree + d := by
      have hcm := hc'm.mul M.2.1
      have hcd : (c' * M.1).natDegree = c'.natDegree + d := by rw [Polynomial.natDegree_mul hc'm.ne_zero M.2.1.ne_zero, M.2.2]
      have hlt : w'.degree < (c' * M.1).degree := by
        rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw')
      exact ⟨hcm.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hcd]; exact hw'), hcd]⟩
    have hEq := monic_prime_dvd_prime_eq hPpr.1 hFM_mon.1 hPpr.2.1
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr) hPdM
    rw [hEq, hFM_mon.2] at hPdeg; omega
  -- Selberg upper bound: `1_{irred} ≤ (∑_{S ∈ U, ∏ S ∣ F} lam S)^2`
  have hpt : ∀ M : MonicDegK K d,
      (if Irreducible (c' * M.1 + w') then (1 : ℝ) else 0) ≤
        (∑ S ∈ U, if (∏ P ∈ S, P) ∣ c' * M.1 + w' then lam S else 0) ^ 2 := fun M => by
    by_cases hIrr : Irreducible (c' * M.1 + w')
    · rw [ite_eq_left hIrr]
      have hsum1 : (∑ S ∈ U, if (∏ P ∈ S, P) ∣ c' * M.1 + w' then lam S else 0) = 1 := by
        rw [Finset.sum_eq_single (∅ : Finset K[X])]
        · simp [hlam0]
        · intro S hSU hne; rw [ite_eq_right (fun hd => hne (hsurv M hIrr S hSU hd))]
        · intro hnot; exact absurd (by simp [U, sieve1SupportsK] : (∅ : Finset K[X]) ∈ U) hnot
      rw [hsum1, one_pow]
    · rw [ite_eq_right hIrr]; exact sq_nonneg _
  have hsum_le : (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => Irreducible (c' * M.1 + w'))).card : ℝ) ≤
      (qK K : ℝ) ^ d * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selberg1GK (K := K) (S₁ ∪ S₂) := by
    calc (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => Irreducible (c' * M.1 + w'))).card : ℝ)
        = ∑ M : MonicDegK K d, if Irreducible (c' * M.1 + w') then (1 : ℝ) else 0 := by simp [Finset.sum_boole]
      _ ≤ ∑ M : MonicDegK K d, (∑ S ∈ U, if (∏ P ∈ S, P) ∣ c' * M.1 + w' then lam S else 0) ^ 2 :=
          Finset.sum_le_sum (fun M _ => hpt M)
      _ = ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ *
            (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (∏ P ∈ S₁ ∪ S₂, P) ∣ c' * M.1 + w')).card : ℝ) := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hUnion_iff : ∀ M : MonicDegK K d,
              ((∏ P ∈ S₁, P) ∣ c' * M.1 + w' ∧ (∏ P ∈ S₂, P) ∣ c' * M.1 + w') ↔
                (∏ P ∈ S₁ ∪ S₂, P) ∣ c' * M.1 + w' := fun M => by
            have h1 := prod_monic_primes_dvd_iff_K (S := S₁) (fun P hP => ((hU_props S₁ hS₁).1 P hP).1)
              (fun P hP => ((hU_props S₁ hS₁).1 P hP).2.1) (c' * M.1 + w')
            have h2 := prod_monic_primes_dvd_iff_K (S := S₂) (fun P hP => ((hU_props S₂ hS₂).1 P hP).1)
              (fun P hP => ((hU_props S₂ hS₂).1 P hP).2.1) (c' * M.1 + w')
            have hU12 : ∀ P ∈ S₁ ∪ S₂, P.Monic ∧ Prime P := fun P hP => by
              rcases Finset.mem_union.mp hP with h | h
              · exact ⟨((hU_props S₁ hS₁).1 P h).1, ((hU_props S₁ hS₁).1 P h).2.1⟩
              · exact ⟨((hU_props S₂ hS₂).1 P h).1, ((hU_props S₂ hS₂).1 P h).2.1⟩
            have h12 := prod_monic_primes_dvd_iff_K (S := S₁ ∪ S₂) (fun P hP => (hU12 P hP).1)
              (fun P hP => (hU12 P hP).2) (c' * M.1 + w')
            rw [h1, h2, h12]; simp only [Finset.mem_union]; constructor
            · rintro ⟨ha, hb⟩ P (h | h); exact ha P h; exact hb P h
            · intro h; exact ⟨fun P hP => h P (Or.inl hP), fun P hP => h P (Or.inr hP)⟩
          calc ∑ M : MonicDegK K d, (if (∏ P ∈ S₁, P) ∣ c' * M.1 + w' then lam S₁ else 0) *
                (if (∏ P ∈ S₂, P) ∣ c' * M.1 + w' then lam S₂ else 0)
              = ∑ M : MonicDegK K d, if (∏ P ∈ S₁ ∪ S₂, P) ∣ c' * M.1 + w' then lam S₁ * lam S₂ else 0 := by
                refine Finset.sum_congr rfl (fun M _ => ?_)
                by_cases h1 : (∏ P ∈ S₁, P) ∣ c' * M.1 + w' <;> by_cases h2 : (∏ P ∈ S₂, P) ∣ c' * M.1 + w'
                · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ((hUnion_iff M).mp ⟨h1, h2⟩)]
                · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 ((hUnion_iff M).mpr h).2)]
                · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 ((hUnion_iff M).mpr h).1)]
                · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 ((hUnion_iff M).mpr h).1)]
            _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = (qK K : ℝ) ^ d * ∑ S₁ ∈ U, ∑ S₂ ∈ U, lam S₁ * lam S₂ * selberg1GK (K := K) (S₁ ∪ S₂) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₁ hS₁ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun S₂ hS₂ => ?_)
          have hQm : (∏ P ∈ S₁ ∪ S₂, P).Monic := Polynomial.monic_prod_of_monic _ _ (fun P hP => by
            rcases Finset.mem_union.mp hP with h | h
            · exact ((hU_props S₁ hS₁).1 P h).1
            · exact ((hU_props S₂ hS₂).1 P h).1)
          have hQcop : IsCoprime (∏ P ∈ S₁ ∪ S₂, P) c' := IsCoprime.prod_left (fun P hP => by
            rcases Finset.mem_union.mp hP with h | h
            · exact ((hU_props S₁ hS₁).1 P h).2.1.irreducible.coprime_iff_not_dvd.mpr ((hU_props S₁ hS₁).1 P h).2.2
            · exact ((hU_props S₂ hS₂).1 P h).2.1.irreducible.coprime_iff_not_dvd.mpr ((hU_props S₂ hS₂).1 P h).2.2)
          have hQdeg : (∏ P ∈ S₁ ∪ S₂, P).natDegree = ∑ P ∈ S₁ ∪ S₂, P.natDegree :=
            Polynomial.natDegree_prod_of_monic _ _ (fun P hP => by
              rcases Finset.mem_union.mp hP with h | h
              · exact ((hU_props S₁ hS₁).1 P h).1
              · exact ((hU_props S₂ hS₂).1 P h).1)
          have hQle : (∏ P ∈ S₁ ∪ S₂, P).natDegree ≤ d := by
            rw [hQdeg]; have h1 := (hU_props S₁ hS₁).2; have h2 := (hU_props S₂ hS₂).2
            have hu : (∑ P ∈ S₁ ∪ S₂, P.natDegree) ≤ (∑ P ∈ S₁, P.natDegree) + ∑ P ∈ S₂, P.natDegree :=
              (Nat.le_add_right _ _).trans_eq Finset.sum_union_inter
            omega
          rw [card_monicDegK_ap_dvd_eq hQm hQcop hQle, Nat.cast_pow]
          have hgk : selberg1GK (K := K) (S₁ ∪ S₂) = ((qK K : ℝ) ^ (∏ P ∈ S₁ ∪ S₂, P).natDegree)⁻¹ := by
            unfold selberg1GK; rw [hQdeg, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
          rw [hgk]
          have hpow : (qK K : ℝ) ^ (d - (∏ P ∈ S₁ ∪ S₂, P).natDegree) =
              (qK K : ℝ) ^ d * ((qK K : ℝ) ^ (∏ P ∈ S₁ ∪ S₂, P).natDegree)⁻¹ := by
            rw [← mul_inv_cancel_right₀ (by positivity : (qK K : ℝ) ^ (∏ P ∈ S₁ ∪ S₂, P).natDegree ≠ 0)
              ((qK K : ℝ) ^ (d - (∏ P ∈ S₁ ∪ S₂, P).natDegree)), ← pow_add, Nat.sub_add_cancel hQle]
          rw [hpow]; ring
  rw [hopt] at hsum_le
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
  refine hsum_le.trans ?_
  rw [mul_comm ((qK K : ℝ) ^ d)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hJlo := selberg1_J_lower_bound (K := K) z hc'm
  have heul := euler_prod_inv_le_sq (K := K) hc'm hc'k
  have h1 : ((z + 1 : ℕ) : ℝ) ≤ (81 * ((k + 1 : ℕ) : ℝ) ^ 2) * (∑ E ∈ U, (selberg1HK (K := K) E)⁻¹) :=
    hJlo.trans (mul_le_mul_of_nonneg_right heul hJpos.le)
  rw [inv_le_iff_one_le_mul₀ hJpos, div_mul_eq_mul_div, one_le_div (by positivity)]
  exact h1

/-- **Top-band `deg P > d` density bound (ZERO `q^k` loss!)**: `≤ 324 * (k + 1)^3 / d`. -/
theorem card_monicDegK_ap_prime_gt_d_le {d k : ℕ} {c' w' : K[X]}
    (hc'm : c'.Monic) (hc'k : c'.natDegree ≤ k) (hcop : IsCoprime c' w')
    (hw' : w'.natDegree < c'.natDegree + d) (h2kd : 2 * k + 4 ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), d < P.natDegree)).card : ℝ) /
      (qK K : ℝ) ^ d ≤ 324 * ((k + 1 : ℕ) : ℝ) ^ 3 / (d : ℝ) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set Bad := (Finset.univ : Finset (MonicDegK K d)).filter
    (fun M => ∃ P ∈ irredSuppK (c' * M.1 + w'), d < P.natDegree)
  by_cases hdeg0 : c'.natDegree = 0
  · have hemp : Bad = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro M hM
      obtain ⟨P, hP, hPgt⟩ := (Finset.mem_filter.mp hM).2
      have hcm := hc'm.mul M.2.1
      have hcd : (c' * M.1).natDegree = d := by rw [Polynomial.natDegree_mul hc'm.ne_zero M.2.1.ne_zero, hdeg0, M.2.2, zero_add]
      have hlt : w'.degree < (c' * M.1).degree := by
        rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]
        have hw'd : w'.natDegree < d := by omega
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw'd)
      have hF0 : c' * M.1 + w' ≠ 0 := (hcm.add_of_left hlt).ne_zero
      have hFd : (c' * M.1 + w').natDegree = d := by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hcd]
      have hPle := Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hF0).mp hP).2.2 hF0
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  -- Nonempty cofactor degrees `w ∈ Finset.range c'.natDegree`
  have hFM_props : ∀ M : MonicDegK K d, (c' * M.1 + w').Monic ∧ (c' * M.1 + w').natDegree = c'.natDegree + d := fun M => by
    have hcm := hc'm.mul M.2.1
    have hcd : (c' * M.1).natDegree = c'.natDegree + d := by rw [Polynomial.natDegree_mul hc'm.ne_zero M.2.1.ne_zero, M.2.2]
    have hlt : w'.degree < (c' * M.1).degree := by
      rw [Polynomial.degree_eq_natDegree hcm.ne_zero, hcd]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hw')
    exact ⟨hcm.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hcd]; exact hw'), hcd]⟩
  set CofSet := (Finset.range c'.natDegree).biUnion (fun w =>
    letI : Fintype (MonicDegK K w) := fintypeMonicDegK K w
    ((Finset.univ : Finset (MonicDegK K w)).image Subtype.val).filter (fun W => IsCoprime W c'))
  have hcov : Bad ⊆ CofSet.biUnion (fun W =>
      (Finset.univ : Finset (MonicDegK K d)).filter (fun M => W ∣ c' * M.1 + w' ∧ Irreducible ((c' * M.1 + w') /ₘ W))) := by
    intro M hM
    obtain ⟨P, hP, hPgt⟩ := (Finset.mem_filter.mp hM).2
    have hFm := hFM_props M
    have hPm := monic_of_mem_irredSuppK hP; have hIrr := irreducible_of_mem_irredSuppK hP
    have hPdF := ((mem_irredSuppK_iff hFm.1.ne_zero).mp hP).2.2
    set W := (c' * M.1 + w') /ₘ P
    have hmul : P * W = c' * M.1 + w' := by
      have h := Polynomial.modByMonic_add_div (c' * M.1 + w') P
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hPdF, zero_add] at h
    have hW0 : W ≠ 0 := fun h0 => hFm.1.ne_zero (by rw [← hmul, h0, mul_zero])
    have hWm : W.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hmul
      rwa [Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul, hFm.1.leadingCoeff] at hlc
    have hWd : W.natDegree < c'.natDegree := by
      have hdeg := congrArg Polynomial.natDegree hmul
      rw [Polynomial.natDegree_mul hPm.ne_zero hW0, hFm.2] at hdeg; omega
    have hWcop : IsCoprime W c' := by
      have hcopF : IsCoprime (c' * M.1 + w') c' := by
        rw [add_comm]; exact hcop.symm.add_mul_left_left M.1
      rw [← hmul] at hcopF; exact hcopF.of_mul_left_right
    have hWmem : W ∈ CofSet := by
      refine Finset.mem_biUnion.mpr ⟨W.natDegree, Finset.mem_range.mpr hWd, ?_⟩
      let _ : Fintype (MonicDegK K W.natDegree) := fintypeMonicDegK K W.natDegree
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨⟨W, hWm, rfl⟩, Finset.mem_univ _, rfl⟩, hWcop⟩
    have hdivW : (c' * M.1 + w') /ₘ W = P := by
      have h := Polynomial.modByMonic_add_div (c' * M.1 + w') W
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hWm).mpr ⟨P, by rw [← hmul, mul_comm]⟩, zero_add] at h
      exact mul_left_cancel₀ hWm.ne_zero (by rw [h, ← hmul, mul_comm])
    exact Finset.mem_biUnion.mpr ⟨W, hWmem, Finset.mem_filter.mpr ⟨Finset.mem_univ M, ⟨P, by rw [← hmul, mul_comm]⟩, by rwa [hdivW]⟩⟩
  -- For each `W ∈ CofSet` (`deg W = w < c'.natDegree`), count matching `M ∈ MonicDegK K d` via `selberg_irred_ap_density_le`
  have hW_bound : ∀ W ∈ CofSet,
      (((Finset.univ : Finset (MonicDegK K d)).filter
          (fun M => W ∣ c' * M.1 + w' ∧ Irreducible ((c' * M.1 + w') /ₘ W))).card : ℝ) ≤
        (qK K : ℝ) ^ (d - W.natDegree) * (324 * ((k + 1 : ℕ) : ℝ) ^ 2 / (d : ℝ)) := fun W hW => by
    obtain ⟨w, hw_lt, hWf⟩ := Finset.mem_biUnion.mp hW
    obtain ⟨hWim, hWcop⟩ := Finset.mem_filter.mp hWf
    obtain ⟨Wsub, _, rfl⟩ := Finset.mem_image.mp hWim
    have hWm := Wsub.2.1; have hWd := Wsub.2.2
    have hwd : w < c'.natDegree := Finset.mem_range.mp hw_lt
    have hdw2 : 2 ≤ d - w := by omega
    have ⟨vW, uW, hbez⟩ := hWcop
    set rW := (-(uW * w')) %ₘ Wsub.1
    have hrW_lt : rW ∈ Polynomial.degreeLT K w := hWd ▸ modByMonic_mem_degreeLTK_31d hWm _
    have hW_dvd_rw : Wsub.1 ∣ c' * rW + w' := by
      have huc : Wsub.1 ∣ uW * c' - 1 := ⟨-vW, by linear_combination hbez⟩
      have hrsub : Wsub.1 ∣ -(uW * w') - rW := dvd_sub_modByMonic_31d Wsub.1 _
      have h1 : Wsub.1 ∣ rW + uW * w' := by
        rw [show rW + uW * w' = -(-(uW * w') - rW) by ring]; exact dvd_neg.mpr hrsub
      rw [show c' * rW + w' = c' * (rW + uW * w') - (uW * c' - 1) * w' by ring]
      exact dvd_sub (dvd_mul_of_dvd_right h1 c') (dvd_mul_of_dvd_left huc _)
    set wW := (c' * rW + w') /ₘ Wsub.1
    have hwW_eq : Wsub.1 * wW = c' * rW + w' := by
      have h := Polynomial.modByMonic_add_div (c' * rW + w') Wsub.1
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hWm).mpr hW_dvd_rw, zero_add] at h
    have hcop_W : IsCoprime c' wW := by
      have h1 : IsCoprime c' (Wsub.1 * wW) := by
        rw [hwW_eq]
        obtain ⟨uc, vc, hcv⟩ := hcop
        exact ⟨uc - vc * rW, vc, by linear_combination hcv⟩
      exact h1.of_mul_right_right
    have hwW_deg : wW.natDegree < c'.natDegree + (d - w) := by
      by_cases h0 : wW = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · have hdeg := congrArg Polynomial.natDegree hwW_eq
        rw [Polynomial.natDegree_mul hWm.ne_zero h0, hWd] at hdeg
        have hrhs_lt : (c' * rW + w').natDegree < c'.natDegree + d := by
          refine (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ?_ hw')
          by_cases hr0 : rW = 0
          · rw [hr0, mul_zero, Polynomial.natDegree_zero]; omega
          · exact Polynomial.natDegree_mul_le.trans_lt (by have := natDegree_lt_of_mem_degreeLTK hrW_lt hr0; omega)
        omega
    have hdiv_monic : ∀ M : MonicDegK K d, (M.1 /ₘ Wsub.1).Monic ∧ (M.1 /ₘ Wsub.1).natDegree = d - w := fun M => by
      have hdiv := Polynomial.modByMonic_add_div M.1 Wsub.1
      have hrem_lt : (M.1 %ₘ Wsub.1).degree < M.1.degree := by
        rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
        have hwd' : w < d := by omega
        have hrem_deg : (M.1 %ₘ Wsub.1).degree < (Wsub.1.natDegree : WithBot ℕ) :=
          Polynomial.mem_degreeLT.mp (modByMonic_mem_degreeLTK_31d hWm M.1)
        rw [hWd] at hrem_deg
        exact lt_trans hrem_deg (WithBot.coe_lt_coe.mpr hwd')
      have hprod_eq : Wsub.1 * (M.1 /ₘ Wsub.1) = M.1 - M.1 %ₘ Wsub.1 := by linear_combination hdiv
      have hsub_mon : (M.1 - M.1 %ₘ Wsub.1).Monic := by
        rw [sub_eq_add_neg]; exact M.2.1.add_of_left (by rwa [Polynomial.degree_neg])
      have hsub_deg : (M.1 - M.1 %ₘ Wsub.1).natDegree = d := by
        rw [sub_eq_add_neg, Polynomial.natDegree_eq_of_degree_eq
          (Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_neg])), M.2.2]
      have hq0 : M.1 /ₘ Wsub.1 ≠ 0 := fun h0 => hsub_mon.ne_zero (by rw [← hprod_eq, h0, mul_zero])
      refine ⟨?_, ?_⟩
      · have hlc := congrArg Polynomial.leadingCoeff hprod_eq
        rwa [Polynomial.leadingCoeff_mul, hWm.leadingCoeff, one_mul, hsub_mon.leadingCoeff] at hlc
      · have hdg := congrArg Polynomial.natDegree hprod_eq
        rw [Polynomial.natDegree_mul hWm.ne_zero hq0, hWd, hsub_deg] at hdg; omega
    have hrem_eq : ∀ M : MonicDegK K d, Wsub.1 ∣ c' * M.1 + w' → M.1 %ₘ Wsub.1 = rW := fun M hWM => by
      have h1 : Wsub.1 ∣ c' * (M.1 %ₘ Wsub.1) + w' := by
        have hdiv := Polynomial.modByMonic_add_div M.1 Wsub.1
        rw [show c' * (M.1 %ₘ Wsub.1) + w' = (c' * M.1 + w') - Wsub.1 * (c' * (M.1 /ₘ Wsub.1)) by
          linear_combination c' * hdiv]
        exact dvd_sub hWM (dvd_mul_right _ _)
      have hdiff : Wsub.1 ∣ c' * (M.1 %ₘ Wsub.1 - rW) := by
        rw [show c' * (M.1 %ₘ Wsub.1 - rW) = (c' * (M.1 %ₘ Wsub.1) + w') - (c' * rW + w') by ring]
        exact dvd_sub h1 hW_dvd_rw
      have hWsub : Wsub.1 ∣ M.1 %ₘ Wsub.1 - rW := hWcop.dvd_of_dvd_mul_left hdiff
      have hmem : M.1 %ₘ Wsub.1 - rW ∈ Polynomial.degreeLT K Wsub.1.natDegree := by
        have hrW_lt' : rW ∈ Polynomial.degreeLT K Wsub.1.natDegree := by rwa [hWd]
        exact Submodule.sub_mem _ (modByMonic_mem_degreeLTK_31d hWm M.1) hrW_lt'
      exact sub_eq_zero.mp (eq_zero_of_dvd_of_mem_degreeLTK hWm hmem hWsub)
    let _ : Fintype (MonicDegK K (d - w)) := fintypeMonicDegK K (d - w)
    have hcard_le_H : ((Finset.univ : Finset (MonicDegK K d)).filter
          (fun M => Wsub.1 ∣ c' * M.1 + w' ∧ Irreducible ((c' * M.1 + w') /ₘ Wsub.1))).card ≤
        ((Finset.univ : Finset (MonicDegK K (d - w))).filter (fun H => Irreducible (c' * H.1 + wW))).card := by
      refine Finset.card_le_card_of_injOn (fun M => ⟨M.1 /ₘ Wsub.1, (hdiv_monic M).1, (hdiv_monic M).2⟩) ?_ ?_
      · intro M hM
        obtain ⟨hWM, hIrr⟩ := (Finset.mem_filter.mp hM).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hMeq : M.1 = rW + Wsub.1 * (M.1 /ₘ Wsub.1) := by
          have h := Polynomial.modByMonic_add_div M.1 Wsub.1; rw [hrem_eq M hWM] at h; exact h.symm
        have hF_eq : c' * M.1 + w' = Wsub.1 * (c' * (M.1 /ₘ Wsub.1) + wW) := by
          calc c' * M.1 + w' = c' * (rW + Wsub.1 * (M.1 /ₘ Wsub.1)) + w' := by conv_lhs => rw [hMeq]
            _ = (c' * rW + w') + Wsub.1 * (c' * (M.1 /ₘ Wsub.1)) := by ring
            _ = Wsub.1 * wW + Wsub.1 * (c' * (M.1 /ₘ Wsub.1)) := by rw [hwW_eq]
            _ = _ := by ring
        have hdiv_eq : (c' * M.1 + w') /ₘ Wsub.1 = c' * (M.1 /ₘ Wsub.1) + wW := by
          have h := Polynomial.modByMonic_add_div (c' * M.1 + w') Wsub.1
          rw [(Polynomial.modByMonic_eq_zero_iff_dvd hWm).mpr hWM, zero_add] at h
          exact mul_left_cancel₀ hWm.ne_zero (h.trans hF_eq)
        dsimp only; rw [← hdiv_eq]; exact hIrr
      · intro M₁ hM₁ M₂ hM₂ heq
        have hq : M₁.1 /ₘ Wsub.1 = M₂.1 /ₘ Wsub.1 := congrArg Subtype.val heq
        have hr1 := hrem_eq M₁ (Finset.mem_filter.mp hM₁).2.1
        have hr2 := hrem_eq M₂ (Finset.mem_filter.mp hM₂).2.1
        have h1 := Polynomial.modByMonic_add_div M₁.1 Wsub.1
        have h2 := Polynomial.modByMonic_add_div M₂.1 Wsub.1
        rw [hr1] at h1; rw [hr2] at h2
        exact Subtype.ext (by rw [← h1, ← h2, hq])
    have hsel := selberg_irred_ap_density_le (K := K) (d := d - w) (k := k) hc'm hc'k hcop_W hwW_deg hdw2
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ (d - w))] at hsel
    have hden_le : 81 * ((k + 1 : ℕ) : ℝ) ^ 2 / (((d - w) / 2 + 1 : ℕ) : ℝ) ≤ 324 * ((k + 1 : ℕ) : ℝ) ^ 2 / (d : ℝ) := by
      have h4 : d ≤ 4 * ((d - w) / 2 + 1) := by omega
      rw [div_le_div_iff₀ (by positivity) hdpos]
      have h4R : (d : ℝ) ≤ 4 * (((d - w) / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast h4
      have hsq_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    rw [hWd]
    calc (((Finset.univ : Finset (MonicDegK K d)).filter
            (fun M => Wsub.1 ∣ c' * M.1 + w' ∧ Irreducible ((c' * M.1 + w') /ₘ Wsub.1))).card : ℝ)
        ≤ (((Finset.univ : Finset (MonicDegK K (d - w))).filter (fun H => Irreducible (c' * H.1 + wW))).card : ℝ) := by
          exact_mod_cast hcard_le_H
      _ ≤ 81 * ((k + 1 : ℕ) : ℝ) ^ 2 / (((d - w) / 2 + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ (d - w) := hsel
      _ ≤ (324 * ((k + 1 : ℕ) : ℝ) ^ 2 / (d : ℝ)) * (qK K : ℝ) ^ (d - w) :=
          mul_le_mul_of_nonneg_right hden_le (by positivity)
      _ = (qK K : ℝ) ^ (d - w) * (324 * ((k + 1 : ℕ) : ℝ) ^ 2 / (d : ℝ)) := mul_comm _ _
  have hsum_cof : ∑ W ∈ CofSet, (qK K : ℝ) ^ (d - W.natDegree) ≤ ((k + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ d := by
    unfold CofSet
    rw [Finset.sum_biUnion]
    · calc ∑ w ∈ Finset.range c'.natDegree,
              ∑ W ∈ (letI : Fintype (MonicDegK K w) := fintypeMonicDegK K w;
                ((Finset.univ : Finset (MonicDegK K w)).image Subtype.val).filter (fun W => IsCoprime W c')),
                (qK K : ℝ) ^ (d - W.natDegree)
          ≤ ∑ w ∈ Finset.range c'.natDegree, (qK K : ℝ) ^ d := Finset.sum_le_sum (fun w hw => by
              let _ : Fintype (MonicDegK K w) := fintypeMonicDegK K w
              have hwd : w < c'.natDegree := Finset.mem_range.mp hw
              calc _ ≤ ∑ W ∈ (Finset.univ : Finset (MonicDegK K w)).image Subtype.val, (qK K : ℝ) ^ (d - W.natDegree) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
                _ = ∑ W : MonicDegK K w, (qK K : ℝ) ^ (d - W.1.natDegree) :=
                    Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)
                _ = (qK K : ℝ) ^ w * (qK K : ℝ) ^ (d - w) := by
                    have hc : ∀ W : MonicDegK K w, (qK K : ℝ) ^ (d - W.1.natDegree) = (qK K : ℝ) ^ (d - w) := fun W => by rw [W.2.2]
                    simp_rw [hc, Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul, Nat.cast_pow]
                _ = (qK K : ℝ) ^ d := by rw [← pow_add, Nat.add_sub_of_le (by omega)])
        _ = (c'.natDegree : ℝ) * (qK K : ℝ) ^ d := by simp
        _ ≤ ((k + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (hc'k.trans (Nat.le_succ k))) (by positivity)
    · intro w₁ _ w₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro W h1 h2
      obtain ⟨M₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
      obtain ⟨M₂, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
      exact hne (by rw [← M₁.2.2, ← heq, M₂.2.2])
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
  have h1 : (Bad.card : ℝ) ≤ ∑ W ∈ CofSet,
      (((Finset.univ : Finset (MonicDegK K d)).filter
          (fun M => W ∣ c' * M.1 + w' ∧ Irreducible ((c' * M.1 + w') /ₘ W))).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc (Bad.card : ℝ)
      ≤ ∑ W ∈ CofSet, (qK K : ℝ) ^ (d - W.natDegree) * (324 * ((k + 1 : ℕ) : ℝ) ^ 2 / (d : ℝ)) :=
        h1.trans (Finset.sum_le_sum hW_bound)
    _ = (∑ W ∈ CofSet, (qK K : ℝ) ^ (d - W.natDegree)) * (324 * ((k + 1 : ℕ) : ℝ) ^ 2 / (d : ℝ)) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (((k + 1 : ℕ) : ℝ) * (qK K : ℝ) ^ d) * (324 * ((k + 1 : ℕ) : ℝ) ^ 2 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right hsum_cof (by positivity)
    _ = 324 * ((k + 1 : ℕ) : ℝ) ^ 3 / (d : ℝ) * (qK K : ℝ) ^ d := by ring


end DilatedBadDensities

end Char2Chowla.Part31d
