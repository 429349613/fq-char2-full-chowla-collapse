import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part8WittHenselMod8
import Char2Chowla.Part10StickelbergerResultantBridge
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part13StickelbergerMod8Unconditional

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Matrix

namespace Char2Chowla.Part15a

/-!
# Part 15a: Explicit mod-8 Hensel split and the infinity-place factor over `ℤ[X]`

This module carries out **Step 1** and the algebraic half of **Step 2** of the Witt--Hensel
Frobenius-split quadratic collapse, purely over `ℤ[X]` with two `divByMonic` / `modByMonic`
divisions (no `ℤ₂` Witt vectors, no infinite Hensel iteration).

For a monic `F̃₀` of degree `m` and a monic `F̃₁` of degree `d₁ < m`, set
`F̃ := F̃₀² + X F̃₁²` and `G := F̃₀ F̃₀' + X F̃₁ F̃₁'`.  Then `F̃' = F̃₁² + 2 G`, and the
*explicit* Hensel factor `F̃' ≡ A · B (mod 8)` is

* `B₁ := G /ₘ F̃₁²`, `A₁ := G %ₘ F̃₁²`,
* `B₂ := (-A₁ B₁) /ₘ F̃₁²`, `A₂ := (-A₁ B₁) %ₘ F̃₁²`,
* `A := F̃₁² + 2 A₁ + 4 A₂` (monic of degree `2 d₁`), `B := 1 + 2 B₁ + 4 B₂`.

The key identity is the exact integer-polynomial identity
`A · B - F̃' = 8 (A₁ B₂ + A₂ B₁ + 2 A₂ B₂)`,
from which `signedDisc F̃ ≡ (-1)^m · polyRes F̃ A · polyRes F̃ B (mod 8)` follows by
`Part10.polyRes_modEq_of_modEq` and `Part10.polyRes_mul_right`.
-/

/-! ## 1. The explicit mod-8 Hensel data -/

/-- The Frobenius-split integer lift `F̃₀² + X F̃₁²`. -/
noncomputable def frobLift (F₀ F₁ : ℤ[X]) : ℤ[X] := F₀ ^ 2 + Polynomial.X * F₁ ^ 2

/-- `G := F̃₀ F̃₀' + X F̃₁ F̃₁'`, so that `F̃' = F̃₁² + 2 G`. -/
noncomputable def frobG (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  F₀ * derivative F₀ + Polynomial.X * F₁ * derivative F₁

/-- First Hensel quotient `B₁ := G /ₘ F̃₁²`. -/
noncomputable def henselB1 (F₀ F₁ : ℤ[X]) : ℤ[X] := frobG F₀ F₁ /ₘ F₁ ^ 2

/-- First Hensel remainder `A₁ := G %ₘ F̃₁²`. -/
noncomputable def henselA1 (F₀ F₁ : ℤ[X]) : ℤ[X] := frobG F₀ F₁ %ₘ F₁ ^ 2

/-- Second Hensel quotient `B₂ := (-A₁ B₁) /ₘ F̃₁²`. -/
noncomputable def henselB2 (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  (-(henselA1 F₀ F₁ * henselB1 F₀ F₁)) /ₘ F₁ ^ 2

/-- Second Hensel remainder `A₂ := (-A₁ B₁) %ₘ F̃₁²`. -/
noncomputable def henselA2 (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  (-(henselA1 F₀ F₁ * henselB1 F₀ F₁)) %ₘ F₁ ^ 2

/-- The monic Hensel factor `A := F̃₁² + 2 A₁ + 4 A₂` of degree `2 d₁`. -/
noncomputable def henselA (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  F₁ ^ 2 + 2 * henselA1 F₀ F₁ + 4 * henselA2 F₀ F₁

/-- The infinity-place Hensel factor `B := 1 + 2 B₁ + 4 B₂`. -/
noncomputable def henselB (F₀ F₁ : ℤ[X]) : ℤ[X] :=
  1 + 2 * henselB1 F₀ F₁ + 4 * henselB2 F₀ F₁

/-! ## 2. The exact integer-polynomial split identity -/

/-- `F̃' = F̃₁² + 2 G`. -/
theorem derivative_frobLift (F₀ F₁ : ℤ[X]) :
    derivative (frobLift F₀ F₁) = F₁ ^ 2 + 2 * frobG F₀ F₁ := by
  unfold frobLift frobG
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X]
  simp only [Nat.cast_ofNat, map_ofNat, one_mul]
  ring

theorem frobG_decomp (F₀ F₁ : ℤ[X]) :
    henselA1 F₀ F₁ + F₁ ^ 2 * henselB1 F₀ F₁ = frobG F₀ F₁ := by
  unfold henselA1 henselB1
  exact modByMonic_add_div (frobG F₀ F₁) (F₁ ^ 2)

theorem henselA2_decomp (F₀ F₁ : ℤ[X]) :
    henselA2 F₀ F₁ + F₁ ^ 2 * henselB2 F₀ F₁ =
      -(henselA1 F₀ F₁ * henselB1 F₀ F₁) := by
  unfold henselA2 henselB2
  exact modByMonic_add_div _ _

/-- **The exact Hensel split identity.**  `A · B - F̃' = 8 (A₁ B₂ + A₂ B₁ + 2 A₂ B₂)`. -/
theorem henselA_mul_henselB (F₀ F₁ : ℤ[X]) :
    henselA F₀ F₁ * henselB F₀ F₁ - derivative (frobLift F₀ F₁) =
      8 * (henselA1 F₀ F₁ * henselB2 F₀ F₁ + henselA2 F₀ F₁ * henselB1 F₀ F₁ +
        2 * henselA2 F₀ F₁ * henselB2 F₀ F₁) := by
  rw [derivative_frobLift]
  have h1 : frobG F₀ F₁ - henselA1 F₀ F₁ - F₁ ^ 2 * henselB1 F₀ F₁ = 0 := by
    linear_combination -(frobG_decomp F₀ F₁)
  have h2 : F₁ ^ 2 * henselB2 F₀ F₁ + henselA1 F₀ F₁ * henselB1 F₀ F₁ +
      henselA2 F₀ F₁ = 0 := by
    linear_combination henselA2_decomp F₀ F₁
  unfold henselA henselB
  linear_combination -2 * h1 + 4 * h2

/-- The Hensel split holds modulo `8`: `A · B ≡ F̃' (mod 8)`. -/
theorem henselA_mul_henselB_mod8 (F₀ F₁ : ℤ[X]) :
    (henselA F₀ F₁ * henselB F₀ F₁).map (Int.castRingHom (ZMod 8)) =
      (derivative (frobLift F₀ F₁)).map (Int.castRingHom (ZMod 8)) := by
  have h := henselA_mul_henselB F₀ F₁
  have hmap := congrArg (Polynomial.map (Int.castRingHom (ZMod 8))) h
  simp only [Polynomial.map_sub, Polynomial.map_mul] at hmap
  have h8 : Polynomial.map (Int.castRingHom (ZMod 8)) (8 : ℤ[X]) = 0 := by
    have e1 : (8 : ℤ[X]) = C 8 := by simp
    rw [e1, Polynomial.map_C]
    have e2 : Int.castRingHom (ZMod 8) 8 = 0 := by
      change ((8 : ℤ) : ZMod 8) = 0
      rw [Int.cast_ofNat]
      exact CharP.cast_eq_zero (ZMod 8) 8
    rw [e2, map_zero]
  rw [h8, zero_mul, sub_eq_zero] at hmap
  rw [Polynomial.map_mul]
  exact hmap

/-! ## 3. Degree and monicity of the Hensel factors -/

private lemma degree_lt_of_natDegree_lt {p q : ℤ[X]} (h : p.natDegree < q.natDegree) :
    p.degree < q.degree := by
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at h
    omega
  rw [degree_eq_natDegree hq0]
  exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h)

private lemma degree_two_mul_le {p : ℤ[X]} : (2 * p).degree ≤ p.degree := by
  have h : (2 : ℤ[X]) * p = p + p := by ring
  rw [h]
  exact le_trans (degree_add_le _ _) (le_of_eq (max_self _))

private lemma degree_four_mul_le {p : ℤ[X]} : (4 * p).degree ≤ p.degree := by
  have h : (4 : ℤ[X]) * p = (p + p) + (p + p) := by ring
  rw [h]
  exact le_trans (degree_add_le _ _)
    (max_le (le_trans (degree_add_le _ _) (le_of_eq (max_self _)))
      (le_trans (degree_add_le _ _) (le_of_eq (max_self _))))

private lemma natDegree_two_mul_le {p : ℤ[X]} : (2 * p).natDegree ≤ p.natDegree := by
  have h : (2 : ℤ[X]) * p = p + p := by ring
  rw [h]
  exact le_trans (natDegree_add_le _ _) (le_of_eq (max_self _))

private lemma natDegree_four_mul_le {p : ℤ[X]} : (4 * p).natDegree ≤ p.natDegree := by
  have h : (4 : ℤ[X]) * p = (p + p) + (p + p) := by ring
  rw [h]
  exact le_trans (natDegree_add_le _ _)
    (max_le (le_trans (natDegree_add_le _ _) (le_of_eq (max_self _)))
      (le_trans (natDegree_add_le _ _) (le_of_eq (max_self _))))

private lemma natDegree_X_mul_sq_lt {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic)
    (hd : F₁.natDegree < F₀.natDegree) :
    (Polynomial.X * F₁ ^ 2).natDegree < (F₀ ^ 2).natDegree := by
  have h1 : (Polynomial.X * F₁ ^ 2).natDegree = 1 + 2 * F₁.natDegree := by
    rw [natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hF₁.ne_zero), natDegree_X,
      natDegree_pow]
  have h2 : (F₀ ^ 2).natDegree = 2 * F₀.natDegree := natDegree_pow F₀ 2
  omega

theorem frobLift_monic {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd : F₁.natDegree < F₀.natDegree) : (frobLift F₀ F₁).Monic := by
  unfold frobLift
  exact (hF₀.pow 2).add_of_left
    (degree_lt_of_natDegree_lt (natDegree_X_mul_sq_lt hF₁ hd))

theorem frobLift_natDegree {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic)
    (hd : F₁.natDegree < F₀.natDegree) :
    (frobLift F₀ F₁).natDegree = 2 * F₀.natDegree := by
  unfold frobLift
  rw [natDegree_add_eq_left_of_natDegree_lt (natDegree_X_mul_sq_lt hF₁ hd), natDegree_pow]

theorem henselA1_natDegree_lt {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    (henselA1 F₀ F₁).natDegree < (F₁ ^ 2).natDegree := by
  unfold henselA1
  refine natDegree_modByMonic_lt _ (hF₁.pow 2) ?_
  intro h
  have := congrArg Polynomial.natDegree h
  rw [natDegree_pow, natDegree_one] at this
  omega

theorem henselA2_natDegree_lt {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    (henselA2 F₀ F₁).natDegree < (F₁ ^ 2).natDegree := by
  unfold henselA2
  refine natDegree_modByMonic_lt _ (hF₁.pow 2) ?_
  intro h
  have := congrArg Polynomial.natDegree h
  rw [natDegree_pow, natDegree_one] at this
  omega

theorem henselA_monic {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    (henselA F₀ F₁).Monic := by
  unfold henselA
  have h1 : (2 * henselA1 F₀ F₁).degree < (F₁ ^ 2).degree :=
    lt_of_le_of_lt degree_two_mul_le
      (degree_lt_of_natDegree_lt (henselA1_natDegree_lt hF₁ hd₁))
  have h2 : (4 * henselA2 F₀ F₁).degree < (F₁ ^ 2 + 2 * henselA1 F₀ F₁).degree := by
    rw [degree_add_eq_left_of_degree_lt h1]
    exact lt_of_le_of_lt degree_four_mul_le
      (degree_lt_of_natDegree_lt (henselA2_natDegree_lt hF₁ hd₁))
  exact ((hF₁.pow 2).add_of_left h1).add_of_left h2

theorem henselA_natDegree {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) :
    (henselA F₀ F₁).natDegree = 2 * F₁.natDegree := by
  unfold henselA
  have h1 : (2 * henselA1 F₀ F₁).natDegree < (F₁ ^ 2).natDegree :=
    lt_of_le_of_lt natDegree_two_mul_le (henselA1_natDegree_lt hF₁ hd₁)
  have h2 : (4 * henselA2 F₀ F₁).natDegree < (F₁ ^ 2 + 2 * henselA1 F₀ F₁).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt h1]
    exact lt_of_le_of_lt natDegree_four_mul_le (henselA2_natDegree_lt hF₁ hd₁)
  rw [natDegree_add_eq_left_of_natDegree_lt h2, natDegree_add_eq_left_of_natDegree_lt h1,
    natDegree_pow]

/-! ## 4. The signed master identity modulo `8` -/

/-- The resultant of the derivative splits modulo `8`. -/
theorem polyRes_derivative_frobLift_mod8 (F₀ F₁ : ℤ[X]) :
    ((Part10.polyRes (frobLift F₀ F₁) (derivative (frobLift F₀ F₁)) : ℤ) : ZMod 8) =
      ((Part10.polyRes (frobLift F₀ F₁) (henselA F₀ F₁) : ℤ) : ZMod 8) *
        ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) := by
  rw [Part10.polyRes_modEq_of_modEq _ _ _ 8 (henselA_mul_henselB_mod8 F₀ F₁).symm]
  rw [Part10.polyRes_mul_right]
  simp only [Int.cast_mul]

/-- For `m ≥ 1`, `(-1)^{(2m)(2m-1)/2} = (-1)^m`. -/
private lemma neg_one_pow_two_mul (m : ℕ) :
    (-1 : ℤ) ^ ((2 * m) * (2 * m - 1) / 2) = (-1 : ℤ) ^ m := by
  rcases m with _ | m
  · simp
  · have h : (2 * (m + 1)) * (2 * (m + 1) - 1) / 2 = (2 * (m + 1) - 1) * (m + 1) := by
      have : (2 * (m + 1)) * (2 * (m + 1) - 1) = 2 * ((2 * (m + 1) - 1) * (m + 1)) := by ring
      omega
    rw [h, pow_mul]
    have hodd : Odd (2 * (m + 1) - 1) := ⟨m, by omega⟩
    rw [hodd.neg_one_pow]

/-- **The signed master identity modulo `8`** (Step 1 of the collapse):
`signedDisc F̃ ≡ (-1)^m · polyRes F̃ A · polyRes F̃ B (mod 8)`. -/
theorem signedDisc_mod8_hensel_split {F₀ F₁ : ℤ[X]} (hF₁ : F₁.Monic)
    (hd : F₁.natDegree < F₀.natDegree) :
    ((Part10.signedDisc (frobLift F₀ F₁) : ℤ) : ZMod 8) =
      (-1 : ZMod 8) ^ F₀.natDegree *
        ((Part10.polyRes (frobLift F₀ F₁) (henselA F₀ F₁) : ℤ) : ZMod 8) *
        ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) := by
  unfold Part10.signedDisc
  rw [frobLift_natDegree hF₁ hd, neg_one_pow_two_mul]
  have hcast : (((-1 : ℤ) ^ F₀.natDegree *
      Part10.polyRes (frobLift F₀ F₁) (derivative (frobLift F₀ F₁)) : ℤ) : ZMod 8) =
      (-1 : ZMod 8) ^ F₀.natDegree *
        ((Part10.polyRes (frobLift F₀ F₁) (derivative (frobLift F₀ F₁)) : ℤ) : ZMod 8) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hcast, polyRes_derivative_frobLift_mod8]
  ring

/-! ## 5. Top-coefficient bookkeeping -/

private lemma coeff_mul_top {R : Type*} [CommRing R] {p q : R[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    have hne' : x.1 ≠ a ∨ x.2 ≠ b := by
      by_contra h
      have h1 : x.1 = a := by by_contra h1; exact h (Or.inl h1)
      have h2 : x.2 = b := by by_contra h2; exact h (Or.inr h2)
      exact hne (Prod.ext h1 h2)
    by_cases h1 : a < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : b < x.2 := by omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro h
    exfalso
    exact h (Finset.mem_antidiagonal.mpr rfl)

private lemma coeff_mul_top_map {p q : ℤ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) (f : ℤ →+* ZMod 2) :
    (p.map f * q.map f).coeff (a + b) = (p.map f).coeff a * (q.map f).coeff b :=
  coeff_mul_top (p := p.map f) (q := q.map f) (a := a) (b := b)
    (le_trans (natDegree_map_le (f := f) (p := p)) hp)
    (le_trans (natDegree_map_le (f := f) (p := q)) hq)

private lemma derivative_ne_zero_of_monic {p : ℤ[X]} (hp : p.Monic) (hn : 1 ≤ p.natDegree) :
    derivative p ≠ 0 := by
  intro h0
  have h := leadingCoeff_derivative p
  rw [h0, leadingCoeff_zero, hp.leadingCoeff, one_mul] at h
  omega

private lemma natDegree_map_monic {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S]
    (f : R →+* S) {p : R[X]} (hp : p.Monic) : (p.map f).natDegree = p.natDegree := by
  apply le_antisymm natDegree_map_le
  apply le_natDegree_of_ne_zero
  rw [coeff_map, coeff_natDegree, hp.leadingCoeff, map_one]
  exact one_ne_zero

private lemma map_ofNat_zmod2 (n : ℕ) :
    (n : ℤ[X]).map (Int.castRingHom (ZMod 2)) = 0 ↔ (n : ZMod 2) = 0 := by
  have e : (n : ℤ[X]) = C (n : ℤ) := by simp
  rw [e, Polynomial.map_C, Polynomial.C_eq_zero]
  simp only [Int.coe_castRingHom, Int.cast_natCast]

/-- `deg (F₀ F₀') = 2 m - 1` and its top coefficient is `m`. -/
theorem frobG_natDegree {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree) :
    (frobG F₀ F₁).natDegree = 2 * F₀.natDegree - 1 := by
  unfold frobG
  have hF₀' : derivative F₀ ≠ 0 := derivative_ne_zero_of_monic hF₀ (by omega)
  have hF₁' : derivative F₁ ≠ 0 := derivative_ne_zero_of_monic hF₁ hd₁
  have h1 : (F₀ * derivative F₀).natDegree = 2 * F₀.natDegree - 1 := by
    rw [natDegree_mul hF₀.ne_zero hF₀', natDegree_derivative]
    omega
  have h2 : (Polynomial.X * F₁ * derivative F₁).natDegree < (F₀ * derivative F₀).natDegree := by
    rw [h1]
    have e : (Polynomial.X * F₁ * derivative F₁).natDegree =
        1 + F₁.natDegree + (F₁.natDegree - 1) := by
      rw [natDegree_mul (mul_ne_zero Polynomial.X_ne_zero hF₁.ne_zero) hF₁',
        natDegree_mul Polynomial.X_ne_zero hF₁.ne_zero, natDegree_X, natDegree_derivative]
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]

theorem frobG_coeff_top {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree) :
    (frobG F₀ F₁).coeff (2 * F₀.natDegree - 1) = (F₀.natDegree : ℤ) := by
  unfold frobG
  rw [coeff_add]
  have hA : (F₀ * derivative F₀).coeff (2 * F₀.natDegree - 1) = (F₀.natDegree : ℤ) := by
    have h := coeff_mul_top (p := F₀) (q := derivative F₀) (a := F₀.natDegree)
      (b := F₀.natDegree - 1) le_rfl (by rw [natDegree_derivative])
    have hab : F₀.natDegree + (F₀.natDegree - 1) = 2 * F₀.natDegree - 1 := by omega
    rw [hab] at h
    rw [h]
    have c1 : F₀.coeff F₀.natDegree = 1 := by
      rw [coeff_natDegree]; exact hF₀.leadingCoeff
    have c2 : (derivative F₀).coeff (F₀.natDegree - 1) = (F₀.natDegree : ℤ) := by
      have hd' : (derivative F₀).natDegree = F₀.natDegree - 1 := natDegree_derivative F₀
      rw [← hd', coeff_natDegree, leadingCoeff_derivative, hF₀.leadingCoeff, one_mul]
    rw [c1, c2, one_mul]
  have hB : (Polynomial.X * F₁ * derivative F₁).coeff (2 * F₀.natDegree - 1) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have hF₁' : derivative F₁ ≠ 0 := derivative_ne_zero_of_monic hF₁ hd₁
    rw [natDegree_mul (mul_ne_zero Polynomial.X_ne_zero hF₁.ne_zero) hF₁',
      natDegree_mul Polynomial.X_ne_zero hF₁.ne_zero, natDegree_X, natDegree_derivative]
    omega
  rw [hA, hB, add_zero]

theorem henselB1_natDegree_le {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree) :
    (henselB1 F₀ F₁).natDegree ≤ 2 * (F₀.natDegree - F₁.natDegree) - 1 := by
  have hG : (frobG F₀ F₁).natDegree = 2 * F₀.natDegree - 1 := frobG_natDegree hF₀ hF₁ hd₁ hd
  have hA₁ : (henselA1 F₀ F₁).natDegree < 2 * F₁.natDegree := by
    have h := henselA1_natDegree_lt (F₀ := F₀) hF₁ hd₁
    rwa [natDegree_pow] at h
  have hdec : henselA1 F₀ F₁ + F₁ ^ 2 * henselB1 F₀ F₁ = frobG F₀ F₁ := frobG_decomp F₀ F₁
  by_contra hlt
  have hlt' : 2 * (F₀.natDegree - F₁.natDegree) - 1 < (henselB1 F₀ F₁).natDegree :=
    Nat.lt_of_not_ge hlt
  have hB₁ : (F₁ ^ 2 * henselB1 F₀ F₁).natDegree =
      2 * F₁.natDegree + (henselB1 F₀ F₁).natDegree := by
    have hne : henselB1 F₀ F₁ ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hlt'
      omega
    rw [natDegree_mul (pow_ne_zero 2 hF₁.ne_zero) hne, natDegree_pow]
  have hlt2 : (henselA1 F₀ F₁).natDegree < (F₁ ^ 2 * henselB1 F₀ F₁).natDegree := by omega
  have hsum : (henselA1 F₀ F₁ + F₁ ^ 2 * henselB1 F₀ F₁).natDegree =
      (F₁ ^ 2 * henselB1 F₀ F₁).natDegree :=
    natDegree_add_eq_right_of_natDegree_lt hlt2
  rw [hdec] at hsum
  omega

theorem henselB1_coeff_top {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree) :
    (henselB1 F₀ F₁).coeff (2 * (F₀.natDegree - F₁.natDegree) - 1) = (F₀.natDegree : ℤ) := by
  have hdec : henselA1 F₀ F₁ + F₁ ^ 2 * henselB1 F₀ F₁ = frobG F₀ F₁ := frobG_decomp F₀ F₁
  have hA₁ : (henselA1 F₀ F₁).natDegree < 2 * F₁.natDegree := by
    have h := henselA1_natDegree_lt (F₀ := F₀) hF₁ hd₁
    rwa [natDegree_pow] at h
  have hB₁ : (henselB1 F₀ F₁).natDegree ≤ 2 * (F₀.natDegree - F₁.natDegree) - 1 :=
    henselB1_natDegree_le hF₀ hF₁ hd₁ hd
  have hcoeff := congrArg (fun P : ℤ[X] => P.coeff (2 * F₀.natDegree - 1)) hdec
  simp only [coeff_add] at hcoeff
  have hA0 : (henselA1 F₀ F₁).coeff (2 * F₀.natDegree - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  have hmul : (F₁ ^ 2 * henselB1 F₀ F₁).coeff (2 * F₀.natDegree - 1) =
      (F₁ ^ 2).coeff (2 * F₁.natDegree) *
        (henselB1 F₀ F₁).coeff (2 * (F₀.natDegree - F₁.natDegree) - 1) := by
    have h := coeff_mul_top (p := F₁ ^ 2) (q := henselB1 F₀ F₁) (a := 2 * F₁.natDegree)
      (b := 2 * (F₀.natDegree - F₁.natDegree) - 1) (by rw [natDegree_pow]) hB₁
    have hab : 2 * F₁.natDegree + (2 * (F₀.natDegree - F₁.natDegree) - 1) =
        2 * F₀.natDegree - 1 := by omega
    rwa [hab] at h
  have hF₁sq : (F₁ ^ 2).coeff (2 * F₁.natDegree) = 1 := by
    have h := (hF₁.pow 2).coeff_natDegree
    rwa [natDegree_pow] at h
  rw [hA0, zero_add, hmul, hF₁sq, one_mul] at hcoeff
  rw [hcoeff]
  exact frobG_coeff_top hF₀ hF₁ hd₁ hd

/-! ## 6. The infinity-place phase modulo `4` -/

theorem companionMat_eq (F : ℤ[X]) :
    Part10.companionMat F = Part11.companionMat F := by
  ext i j
  simp only [Part10.companionMat, Part10.companionMatAux, Part11.companionMat, Matrix.of_apply]
  by_cases h1 : i.1 = j.1 + 1
  · have h2 : j.1 ≠ F.natDegree - 1 := by have := i.2; omega
    simp only [h1, ↓reduceIte]
    simp only [h2, ↓reduceIte]
    ring
  · by_cases h2 : j.1 = F.natDegree - 1
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      ring
    · simp only [h1, ↓reduceIte]
      simp only [h2, ↓reduceIte]
      ring

theorem trace_aeval_companionMat {F : ℤ[X]} (hF : F.Monic) (h1 : 1 ≤ F.natDegree) (P : ℤ[X]) :
    Matrix.trace (Polynomial.aeval (Part10.companionMat F) P) =
      ((derivative F * P) %ₘ F).coeff (F.natDegree - 1) := by
  rw [companionMat_eq]
  exact Part11.euler_trace_formula_companion hF h1

private lemma aeval_henselB {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (B₁ B₂ : ℤ[X]) :
    Polynomial.aeval M (1 + 2 * B₁ + 4 * B₂) =
      1 + (2 : ℤ) • Polynomial.aeval M B₁ + (4 : ℤ) • Polynomial.aeval M B₂ := by
  have e2 : (2 : ℤ[X]) * B₁ = B₁ + B₁ := two_mul B₁
  have e4 : (4 : ℤ[X]) * B₂ = (B₂ + B₂) + (B₂ + B₂) := by ring
  rw [e2, e4]
  simp only [map_add, map_one]
  set Y := Polynomial.aeval M B₂
  have e4' : (4 : ℤ) • Y = (Y + Y) + (Y + Y) := by
    rw [← two_smul ℤ (Y + Y), ← two_smul ℤ Y, ← mul_smul]
    norm_num
  rw [← two_smul ℤ (Polynomial.aeval M B₁), e4']

/-- The determinant expansion of `polyRes F B` modulo `4`. -/
theorem polyRes_henselB_mod4 (F₀ F₁ : ℤ[X]) :
    ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 4) =
      1 + 2 * ((Matrix.trace (Polynomial.aeval (Part10.companionMat (frobLift F₀ F₁))
          (henselB1 F₀ F₁)) : ℤ) : ZMod 4) := by
  set F := frobLift F₀ F₁
  set M := Part10.companionMat F
  set X := Polynomial.aeval M (henselB1 F₀ F₁)
  set Y := Polynomial.aeval M (henselB2 F₀ F₁)
  have hpoly : Part10.polyRes F (henselB F₀ F₁) = (1 + (2 : ℤ) • X + (4 : ℤ) • Y).det := by
    unfold Part10.polyRes
    have hb : henselB F₀ F₁ = 1 + 2 * henselB1 F₀ F₁ + 4 * henselB2 F₀ F₁ := rfl
    rw [hb, aeval_henselB]
  have h8 := Part8.det_one_add_two_X_add_four_Y_mod8 F.natDegree X Y
  have hmod : (1 + (2 : ℤ) • X + (4 : ℤ) • Y).det ≡
      1 + 2 * Matrix.trace X + 4 * (Matrix.trace Y + Part8.e2Mat X) [ZMOD 8] :=
    (ZMod.intCast_eq_intCast_iff _ _ 8).mp h8
  have hmod4 : (1 + (2 : ℤ) • X + (4 : ℤ) • Y).det ≡ 1 + 2 * Matrix.trace X [ZMOD 4] := by
    refine (hmod.of_dvd (by decide : (4 : ℤ) ∣ 8)).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-(Matrix.trace Y + Part8.e2Mat X), by ring⟩
  rw [hpoly, (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hmod4]
  push_cast
  ring

/-- The trace of `aeval M B₁` is `m` modulo `2`: this is the signed infinity-place phase. -/
theorem trace_henselB1_mod2 {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree) :
    ((Matrix.trace (Polynomial.aeval (Part10.companionMat (frobLift F₀ F₁))
        (henselB1 F₀ F₁)) : ℤ) : ZMod 2) = ((F₀.natDegree : ℤ) : ZMod 2) := by
  set m := F₀.natDegree
  set d₁ := F₁.natDegree
  set F := frobLift F₀ F₁
  have hF : F.Monic := frobLift_monic hF₀ hF₁ hd
  have hFdeg : F.natDegree = 2 * m := frobLift_natDegree hF₁ hd
  have htr := trace_aeval_companionMat hF (by omega) (henselB1 F₀ F₁)
  rw [htr, hFdeg]
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hmap : ((((derivative F * henselB1 F₀ F₁) %ₘ F).coeff (2 * m - 1) : ℤ) : ZMod 2) =
      ((derivative F * henselB1 F₀ F₁).map φ %ₘ F.map φ).coeff (2 * m - 1) := by
    rw [← Polynomial.map_modByMonic φ hF, coeff_map]
    rfl
  have hdF : (derivative F).map φ = (F₁ ^ 2).map φ := by
    rw [derivative_frobLift, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    have h2 : (2 : ℤ[X]).map φ = 0 := (map_ofNat_zmod2 2).mpr (by decide)
    rw [h2, zero_mul, add_zero]
  have hB₁deg : (henselB1 F₀ F₁).natDegree ≤ 2 * (m - d₁) - 1 :=
    henselB1_natDegree_le hF₀ hF₁ hd₁ hd
  have hB₁map : ((henselB1 F₀ F₁).map φ).natDegree ≤ 2 * (m - d₁) - 1 :=
    le_trans natDegree_map_le hB₁deg
  have hF₁sqmap : ((F₁ ^ 2).map φ).natDegree ≤ 2 * d₁ := by
    calc ((F₁ ^ 2).map φ).natDegree ≤ (F₁ ^ 2).natDegree := natDegree_map_le
      _ = 2 * d₁ := natDegree_pow F₁ 2
  have hFmap : (F.map φ).natDegree = 2 * m := by
    rw [natDegree_map_monic φ hF, hFdeg]
  have hprod : ((derivative F * henselB1 F₀ F₁).map φ).natDegree < (F.map φ).natDegree := by
    have hmul : ((derivative F * henselB1 F₀ F₁).map φ).natDegree ≤
        2 * d₁ + (2 * (m - d₁) - 1) := by
      rw [Polynomial.map_mul, hdF]
      exact le_trans natDegree_mul_le (Nat.add_le_add hF₁sqmap hB₁map)
    omega
  have hmod_self : ((derivative F * henselB1 F₀ F₁).map φ %ₘ F.map φ) =
      (derivative F * henselB1 F₀ F₁).map φ :=
    Part11.modByMonic_eq_self_of_natDegree_lt (hF.map φ) hprod
  have hcoeff : ((derivative F * henselB1 F₀ F₁).map φ).coeff (2 * m - 1) =
      ((F₁ ^ 2).map φ).coeff (2 * d₁) *
        ((henselB1 F₀ F₁).map φ).coeff (2 * (m - d₁) - 1) := by
    rw [Polynomial.map_mul, hdF]
    have hab : 2 * m - 1 = 2 * d₁ + (2 * (m - d₁) - 1) := by omega
    rw [hab]
    exact coeff_mul_top_map (p := F₁ ^ 2) (q := henselB1 F₀ F₁)
      (a := 2 * d₁) (b := 2 * (m - d₁) - 1) (by rw [natDegree_pow]) hB₁deg φ
  have hF₁sq1 : ((F₁ ^ 2).map φ).coeff (2 * d₁) = 1 := by
    have hm : ((F₁ ^ 2).map φ).Monic := (hF₁.pow 2).map φ
    have hd' : ((F₁ ^ 2).map φ).natDegree = 2 * d₁ := by
      rw [natDegree_map_monic φ (hF₁.pow 2), natDegree_pow]
    have h := hm.coeff_natDegree
    rwa [hd'] at h
  have hB₁top : ((henselB1 F₀ F₁).map φ).coeff (2 * (m - d₁) - 1) = ((m : ℤ) : ZMod 2) := by
    rw [coeff_map, henselB1_coeff_top hF₀ hF₁ hd₁ hd]
    rfl
  rw [hmap, hmod_self, hcoeff, hF₁sq1, hB₁top, one_mul]

/-- **The infinity-place phase modulo `4`** (Step 2, eq. (inf-signed)):
`polyRes F̃ B ≡ 1 + 2 m (mod 4)`, uniformly in the coset data `(F̃₀, F̃₁)`. -/
theorem infinity_place_phase_mod4 {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree) :
    ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 4) =
      ((1 + 2 * (F₀.natDegree : ℤ) : ℤ) : ZMod 4) := by
  rw [polyRes_henselB_mod4 F₀ F₁]
  set T := Matrix.trace (Polynomial.aeval (Part10.companionMat (frobLift F₀ F₁))
    (henselB1 F₀ F₁))
  have h2 : ((T : ℤ) : ZMod 2) = ((F₀.natDegree : ℤ) : ZMod 2) :=
    trace_henselB1_mod2 hF₀ hF₁ hd₁ hd
  have hm : T ≡ (F₀.natDegree : ℤ) [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp h2
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hm
  have ht' : (F₀.natDegree : ℤ) - T = 2 * t := by
    rw [ht]
  have h4 : (1 : ℤ) + 2 * T ≡ 1 + 2 * (F₀.natDegree : ℤ) [ZMOD 4] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨t, ?_⟩
    have e : (4 : ℤ) * t = ↑4 * t := by norm_num
    rw [e]
    linear_combination 2 * ht'
  have hlhs : 1 + 2 * ((T : ℤ) : ZMod 4) = (((1 : ℤ) + 2 * T : ℤ) : ZMod 4) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
  rw [hlhs, (ZMod.intCast_eq_intCast_iff _ _ 4).mpr h4]

/-! ## 7. Oddness of the infinity-place resultant -/

theorem polyRes_henselB_odd (F₀ F₁ : ℤ[X]) :
    Odd (Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁)) := by
  have hb : (henselB F₀ F₁).map (Int.castRingHom (ZMod 2)) =
      (1 : ℤ[X]).map (Int.castRingHom (ZMod 2)) := by
    unfold henselB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one]
    have h2 : (2 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = 0 :=
      (map_ofNat_zmod2 2).mpr (by decide)
    have h4 : (4 : ℤ[X]).map (Int.castRingHom (ZMod 2)) = 0 :=
      (map_ofNat_zmod2 4).mpr (by decide)
    rw [h2, h4, zero_mul, zero_mul, add_zero, add_zero]
  have h := Part10.polyRes_modEq_of_modEq (frobLift F₀ F₁) (henselB F₀ F₁) 1 2 hb
  rw [Part10.polyRes_one_right, Int.cast_one] at h
  have hm : Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) ≡ 1 [ZMOD 2] :=
    (ZMod.intCast_eq_intCast_iff _ _ 2).mp h
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hm
  exact ⟨-t, by omega⟩

/-! ## 8. Bridge to `Part13.signedDisc` -/

/-- `Part13.signedDisc` (defined through `Polynomial.resultant`) agrees with
`Part10.signedDisc` (defined through `Part10.polyRes`) on monic polynomials of positive degree. -/
theorem signedDisc13_eq_signedDisc10 {F : ℤ[X]} (hF : F.Monic) (hn : 1 ≤ F.natDegree) :
    Part13.signedDisc F = Part10.signedDisc F := by
  unfold Part13.signedDisc Part13.signedDiscAux Part10.signedDisc
  rw [ite_eq_right (by omega)]
  rw [Part10.polyRes_eq_resultant hF (derivative F)]

/-- **The signed master identity modulo `8`, in the `Part13` normalization** used by
`Part13.stickelberger_moebius_from_signedDisc_mod8`. -/
theorem signedDisc13_mod8_hensel_split {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd : F₁.natDegree < F₀.natDegree) :
    ((Part13.signedDisc (frobLift F₀ F₁) : ℤ) : ZMod 8) =
      (-1 : ZMod 8) ^ F₀.natDegree *
        ((Part10.polyRes (frobLift F₀ F₁) (henselA F₀ F₁) : ℤ) : ZMod 8) *
        ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) := by
  rw [signedDisc13_eq_signedDisc10 (frobLift_monic hF₀ hF₁ hd) (by
    rw [frobLift_natDegree hF₁ hd]; omega)]
  exact signedDisc_mod8_hensel_split hF₁ hd

/-! ## 9. Companion-matrix band induction -/

private lemma companionMatAux_mul_apply {R : Type*} [CommRing R] (F : R[X]) (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Part10.companionMatAux F n * A) i j =
      (if 0 < i.1 then A ⟨i.1 - 1, by have := i.2; omega⟩ j else 0) +
        (-F.coeff i.1) * A ⟨n - 1, by have := i.2; omega⟩ j := by
  rw [Matrix.mul_apply]
  have hsplit : ∀ k : Fin n, Part10.companionMatAux F n i k * A k j =
      (if i.1 = k.1 + 1 then A k j else 0) +
        (if k.1 = n - 1 then (-F.coeff i.1) * A k j else 0) := by
    intro k
    rw [Part10.companionMatAux_apply]
    by_cases h1 : i.1 = k.1 + 1
    · have h2 : k.1 ≠ n - 1 := by have := i.2; omega
      have e1 : (if i.1 = k.1 + 1 then (1 : R) else if k.1 = n - 1 then -F.coeff i.1 else 0) =
          1 := by simp [h1]
      have e2 : (if i.1 = k.1 + 1 then A k j else 0) = A k j := by simp [h1]
      have e3 : (if k.1 = n - 1 then (-F.coeff i.1) * A k j else 0) = 0 := by
        simp only [h2, ↓reduceIte]
      rw [e1, e2, e3, one_mul, add_zero]
    · by_cases h2 : k.1 = n - 1
      · have a1 : (if i.1 = k.1 + 1 then (1 : R) else if k.1 = n - 1 then -F.coeff i.1 else 0) =
            (if k.1 = n - 1 then -F.coeff i.1 else 0) := by simp only [h1, ↓reduceIte]
        have e1 : (if i.1 = k.1 + 1 then (1 : R) else if k.1 = n - 1 then -F.coeff i.1 else 0) =
            -F.coeff i.1 := a1.trans (by simp [h2])
        have e2 : (if i.1 = k.1 + 1 then A k j else 0) = 0 := by simp only [h1, ↓reduceIte]
        have e3 : (if k.1 = n - 1 then (-F.coeff i.1) * A k j else 0) =
            (-F.coeff i.1) * A k j := by simp [h2]
        rw [e1, e2, e3, zero_add]
      · have a1 : (if i.1 = k.1 + 1 then (1 : R) else if k.1 = n - 1 then -F.coeff i.1 else 0) =
            (if k.1 = n - 1 then -F.coeff i.1 else 0) := by simp only [h1, ↓reduceIte]
        have e1 : (if i.1 = k.1 + 1 then (1 : R) else if k.1 = n - 1 then -F.coeff i.1 else 0) =
            0 := a1.trans (by simp only [h2, ↓reduceIte])
        have e2 : (if i.1 = k.1 + 1 then A k j else 0) = 0 := by simp only [h1, ↓reduceIte]
        have e3 : (if k.1 = n - 1 then (-F.coeff i.1) * A k j else 0) = 0 := by
          simp only [h2, ↓reduceIte]
        rw [e1, e2, e3, zero_mul, add_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceIte]
      have hrew : (∑ k : Fin n, if i.1 = k.1 + 1 then A k j else 0) =
          ∑ k : Fin n, if (⟨i.1 - 1, by have := i.2; omega⟩ : Fin n) = k then A k j else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : (i.1 = k.1 + 1) ↔ ((⟨i.1 - 1, by have := i.2; omega⟩ : Fin n) = k) := by
          constructor
          · intro h
            apply Fin.ext
            change i.1 - 1 = k.1
            omega
          · intro h
            have hv := congrArg Fin.val h
            change i.1 - 1 = k.1 at hv
            omega
        simp only [hk]
      rw [hrew, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : i.1 ≠ k.1 + 1 := by have := k.2; omega
      rw [ite_eq_right hne]
  · have hrew : (∑ k : Fin n, if k.1 = n - 1 then (-F.coeff i.1) * A k j else 0) =
        ∑ k : Fin n, if (⟨n - 1, by have := i.2; omega⟩ : Fin n) = k then
          (-F.coeff i.1) * A k j else 0 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : (k.1 = n - 1) ↔ ((⟨n - 1, by have := i.2; omega⟩ : Fin n) = k) := by
        constructor
        · intro h
          apply Fin.ext
          change n - 1 = k.1
          omega
        · intro h
          have hv := congrArg Fin.val h
          change n - 1 = k.1 at hv
          omega
      simp only [hk]
    rw [hrew, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- **Band lemma 1.**  As long as `j + t` stays inside the matrix, `M_F ^ t` is the pure
shift: `(M_F ^ t) i j = 1` iff `i = j + t`, and `0` otherwise.  In particular the entry is
independent of `F`. -/
theorem companionMatAux_pow_of_lt {R : Type*} [CommRing R] (F : R[X]) (n : ℕ) :
    ∀ (t : ℕ) (i j : Fin n), j.1 + t < n →
      (Part10.companionMatAux F n ^ t) i j = if i.1 = j.1 + t then 1 else 0 := by
  intro t
  induction t with
  | zero =>
    intro i j _
    rw [pow_zero, Matrix.one_apply]
    have hk : (i = j) ↔ (i.1 = j.1 + 0) := by
      constructor
      · intro h; have := congrArg Fin.val h; omega
      · intro h; exact Fin.ext (by omega)
    simp only [hk]
  | succ t ih =>
    intro i j hj
    rw [pow_succ']
    rw [companionMatAux_mul_apply]
    have h2 : (Part10.companionMatAux F n ^ t) ⟨n - 1, by have := i.2; omega⟩ j = 0 := by
      rw [ih _ _ (by omega)]
      have hne : n - 1 ≠ j.1 + t := by omega
      rw [ite_eq_right hne]
    rw [h2, mul_zero, add_zero]
    by_cases h0 : 0 < i.1
    · simp only [h0, ↓reduceIte]
      rw [ih ⟨i.1 - 1, by have := i.2; omega⟩ j (by omega)]
      have hk : (i.1 - 1 = j.1 + t) ↔ (i.1 = j.1 + (t + 1)) := by omega
      simp only [hk]
    · simp only [h0, ↓reduceIte]
      have hne : i.1 ≠ j.1 + (t + 1) := by omega
      rw [ite_eq_right hne]

/-- **Band lemma 2.**  If `F` and `G` agree in their top `L + 1` coefficients, then the
entries of `M_F ^ t` and `M_G ^ t` agree on the band `t + j ≤ L + i`. -/
theorem companionMatAux_pow_entry_eq_of_top_coeff_eq {R : Type*} [CommRing R] (F G : R[X])
    (n L : ℕ) (h : ∀ s, n - L ≤ s → F.coeff s = G.coeff s) :
    ∀ (t : ℕ) (i j : Fin n), t + j.1 ≤ L + i.1 →
      (Part10.companionMatAux F n ^ t) i j = (Part10.companionMatAux G n ^ t) i j := by
  intro t
  induction t with
  | zero => intro i j _; simp
  | succ t ih =>
    intro i j hij
    rw [pow_succ', pow_succ', companionMatAux_mul_apply, companionMatAux_mul_apply]
    have h1 : (if 0 < i.1 then (Part10.companionMatAux F n ^ t) ⟨i.1 - 1, by have := i.2; omega⟩ j
        else 0) =
        (if 0 < i.1 then (Part10.companionMatAux G n ^ t) ⟨i.1 - 1, by have := i.2; omega⟩ j
        else 0) := by
      by_cases h0 : 0 < i.1
      · simp only [h0, ↓reduceIte]
        exact ih _ _ (by change t + j.1 ≤ L + (i.1 - 1); omega)
      · simp only [h0, ↓reduceIte]
    rw [h1]
    congr 1
    by_cases hlt : j.1 + t < n - 1
    · have hA : (Part10.companionMatAux F n ^ t) ⟨n - 1, by have := i.2; omega⟩ j = 0 := by
        rw [companionMatAux_pow_of_lt F n t _ _ (by omega)]
        have hne : n - 1 ≠ j.1 + t := by omega
        rw [ite_eq_right hne]
      have hB : (Part10.companionMatAux G n ^ t) ⟨n - 1, by have := i.2; omega⟩ j = 0 := by
        rw [companionMatAux_pow_of_lt G n t _ _ (by omega)]
        have hne : n - 1 ≠ j.1 + t := by omega
        rw [ite_eq_right hne]
      rw [hA, hB, mul_zero, mul_zero]
    · have hcoeff : F.coeff i.1 = G.coeff i.1 := h i.1 (by omega)
      rw [hcoeff]
      congr 1
      exact ih ⟨n - 1, by have := i.2; omega⟩ j
        (by change t + j.1 ≤ L + (n - 1); have := i.2; omega)

/-- Entrywise form of band lemma 2, for `aeval M B` with `B.natDegree ≤ r`. -/
theorem aeval_companionMatAux_entry_eq_of_top_coeff_eq {R : Type*} [CommRing R] (F G : R[X])
    (n L r : ℕ) (h : ∀ s, n - L ≤ s → F.coeff s = G.coeff s) (B : R[X]) (hB : B.natDegree ≤ r)
    (i j : Fin n) (hij : r + j.1 ≤ L + i.1) :
    (Polynomial.aeval (Part10.companionMatAux F n) B) i j =
      (Polynomial.aeval (Part10.companionMatAux G n) B) i j := by
  rw [Polynomial.aeval_eq_sum_range' (by omega : B.natDegree < r + 1),
    Polynomial.aeval_eq_sum_range' (by omega : B.natDegree < r + 1)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [companionMatAux_pow_entry_eq_of_top_coeff_eq F G n L h t i j (by omega)]

/-- The band-zero lemma: `(aeval M_F B) i j = 0` as soon as `j + r < i`. -/
theorem aeval_companionMatAux_eq_zero_of_gt {R : Type*} [CommRing R] (F : R[X]) (n r : ℕ)
    (B : R[X]) (hB : B.natDegree ≤ r) (i j : Fin n) (hij : j.1 + r < i.1) :
    (Polynomial.aeval (Part10.companionMatAux F n) B) i j = 0 := by
  rw [Polynomial.aeval_eq_sum_range' (by omega : B.natDegree < r + 1)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [Finset.mem_range] at ht
  rw [companionMatAux_pow_of_lt F n t i j (by omega)]
  have hne : i.1 ≠ j.1 + t := by omega
  rw [ite_eq_right hne, mul_zero]

/-- Trace form of band lemma 2. -/
theorem trace_aeval_companionMatAux_eq_of_top_coeff_eq {R : Type*} [CommRing R] (F G : R[X])
    (n L r : ℕ) (h : ∀ s, n - L ≤ s → F.coeff s = G.coeff s) (B : R[X]) (hB : B.natDegree ≤ r)
    (hr : r ≤ L) :
    Matrix.trace (Polynomial.aeval (Part10.companionMatAux F n) B) =
      Matrix.trace (Polynomial.aeval (Part10.companionMatAux G n) B) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact aeval_companionMatAux_entry_eq_of_top_coeff_eq F G n L r h B hB i i (by omega)

/-- A `2 × 2` principal minor, written out. -/
private lemma det_submatrix_pair {R : Type*} [CommRing R] {d : ℕ} (X : Matrix (Fin d) (Fin d) R)
    (s : Finset (Fin d)) (e : Fin 2 ≃ s) :
    (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)).det =
      X (e 0).1 (e 0).1 * X (e 1).1 (e 1).1 - X (e 0).1 (e 1).1 * X (e 1).1 (e 0).1 := by
  rw [← Matrix.det_submatrix_equiv_self e
    (X.submatrix (Subtype.val : s → Fin d) (Subtype.val : s → Fin d)), Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply]

private lemma companionMatAux_map (F : ℤ[X]) (n : ℕ) :
    (Part10.companionMatAux F n).map (Int.castRingHom (ZMod 2)) =
      Part10.companionMatAux (F.map (Int.castRingHom (ZMod 2))) n := by
  ext i j
  simp only [Matrix.map_apply, Part10.companionMatAux_apply, coeff_map, Int.coe_castRingHom]
  split_ifs <;> simp

/-- Entrywise form of band lemma 2, reduced modulo `2`. -/
theorem aeval_companionMatAux_entry_cast_eq_of_top_coeff_eq (F G : ℤ[X]) (n L r : ℕ)
    (h : ∀ s, n - L ≤ s → ((F.coeff s : ℤ) : ZMod 2) = ((G.coeff s : ℤ) : ZMod 2))
    (B : ℤ[X]) (hB : B.natDegree ≤ r) (i j : Fin n) (hij : r + j.1 ≤ L + i.1) :
    ((Polynomial.aeval (Part10.companionMatAux F n) B) i j : ZMod 2) =
      ((Polynomial.aeval (Part10.companionMatAux G n) B) i j : ZMod 2) := by
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have h' : ∀ s, n - L ≤ s → (F.map φ).coeff s = (G.map φ).coeff s := by
    intro s hs
    simp only [coeff_map]
    exact h s hs
  have mF : (Polynomial.aeval (Part10.companionMatAux F n) B).map φ =
      Polynomial.aeval (Part10.companionMatAux (F.map φ) n) (B.map φ) := by
    rw [Part10.map_aeval_matrix, companionMatAux_map]
  have mG : (Polynomial.aeval (Part10.companionMatAux G n) B).map φ =
      Polynomial.aeval (Part10.companionMatAux (G.map φ) n) (B.map φ) := by
    rw [Part10.map_aeval_matrix, companionMatAux_map]
  have e1 : ((Polynomial.aeval (Part10.companionMatAux F n) B) i j : ZMod 2) =
      (Polynomial.aeval (Part10.companionMatAux (F.map φ) n) (B.map φ)) i j := by
    have a : ((Polynomial.aeval (Part10.companionMatAux F n) B) i j : ZMod 2) =
        ((Polynomial.aeval (Part10.companionMatAux F n) B).map φ) i j := by
      simp [Matrix.map_apply, φ]
    rw [a, mF]
  have e2 : ((Polynomial.aeval (Part10.companionMatAux G n) B) i j : ZMod 2) =
      (Polynomial.aeval (Part10.companionMatAux (G.map φ) n) (B.map φ)) i j := by
    have a : ((Polynomial.aeval (Part10.companionMatAux G n) B) i j : ZMod 2) =
        ((Polynomial.aeval (Part10.companionMatAux G n) B).map φ) i j := by
      simp [Matrix.map_apply, φ]
    rw [a, mG]
  rw [e1, e2]
  exact aeval_companionMatAux_entry_eq_of_top_coeff_eq (F.map φ) (G.map φ) n L r h'
    (B.map φ) (le_trans natDegree_map_le hB) i j hij

/-- **`e₂`-form of band lemma 2, modulo `2`.**  If `F` and `G` agree modulo `2` in their top
`L + 1` coefficients and `2 r ≤ L`, then `e₂(aeval M_F B) ≡ e₂(aeval M_G B) (mod 2)`. -/
theorem e2Mat_aeval_companionMatAux_cast_eq (F G : ℤ[X]) (n L r : ℕ)
    (h : ∀ s, n - L ≤ s → ((F.coeff s : ℤ) : ZMod 2) = ((G.coeff s : ℤ) : ZMod 2))
    (B : ℤ[X]) (hB : B.natDegree ≤ r) (hr : r ≤ L) (h2r : 2 * r ≤ L) :
    ((Part8.e2Mat (Polynomial.aeval (Part10.companionMatAux F n) B) : ℤ) : ZMod 2) =
      ((Part8.e2Mat (Polynomial.aeval (Part10.companionMatAux G n) B) : ℤ) : ZMod 2) := by
  set X := Polynomial.aeval (Part10.companionMatAux F n) B
  set Y := Polynomial.aeval (Part10.companionMatAux G n) B
  unfold Part8.e2Mat
  rw [Int.cast_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_powersetCard] at hs
  have hcard : Fintype.card s = Fintype.card (Fin 2) := by
    rw [Fintype.card_coe, hs.2, Fintype.card_fin]
  let e : Fin 2 ≃ s := Fintype.equivOfCardEq hcard.symm
  rw [det_submatrix_pair X s e, det_submatrix_pair Y s e]
  simp only [Int.cast_sub, Int.cast_mul]
  set a : Fin n := (e 0).1
  set b : Fin n := (e 1).1
  have hab : a ≠ b := fun he => by
    have := e.injective (Subtype.ext he)
    exact absurd this (by decide)
  have hdiag : ∀ p : Fin n, ((X p p : ℤ) : ZMod 2) = ((Y p p : ℤ) : ZMod 2) := fun p =>
    aeval_companionMatAux_entry_cast_eq_of_top_coeff_eq F G n L r h B hB p p (by omega)
  have hprod : ((X a b : ℤ) : ZMod 2) * ((X b a : ℤ) : ZMod 2) =
      ((Y a b : ℤ) : ZMod 2) * ((Y b a : ℤ) : ZMod 2) := by
    rcases lt_or_gt_of_ne (fun he : a.1 = b.1 => hab (Fin.ext he)) with hlt | hgt
    · by_cases hq : b.1 ≤ a.1 + r
      · have h1 : ((X a b : ℤ) : ZMod 2) = ((Y a b : ℤ) : ZMod 2) :=
          aeval_companionMatAux_entry_cast_eq_of_top_coeff_eq F G n L r h B hB a b (by omega)
        have h2 : ((X b a : ℤ) : ZMod 2) = ((Y b a : ℤ) : ZMod 2) :=
          aeval_companionMatAux_entry_cast_eq_of_top_coeff_eq F G n L r h B hB b a (by omega)
        rw [h1, h2]
      · have h1 : X b a = 0 := aeval_companionMatAux_eq_zero_of_gt F n r B hB b a (by omega)
        have h2 : Y b a = 0 := aeval_companionMatAux_eq_zero_of_gt G n r B hB b a (by omega)
        simp [h1, h2]
    · by_cases hq : a.1 ≤ b.1 + r
      · have h1 : ((X b a : ℤ) : ZMod 2) = ((Y b a : ℤ) : ZMod 2) :=
          aeval_companionMatAux_entry_cast_eq_of_top_coeff_eq F G n L r h B hB b a (by omega)
        have h2 : ((X a b : ℤ) : ZMod 2) = ((Y a b : ℤ) : ZMod 2) :=
          aeval_companionMatAux_entry_cast_eq_of_top_coeff_eq F G n L r h B hB a b (by omega)
        rw [h1, h2]
      · have h1 : X a b = 0 := aeval_companionMatAux_eq_zero_of_gt F n r B hB a b (by omega)
        have h2 : Y a b = 0 := aeval_companionMatAux_eq_zero_of_gt G n r B hB a b (by omega)
        simp [h1, h2]
  rw [hdiag a, hdiag b, hprod]

/-! ## 10. The `h`-shifted coset data -/

private lemma eq_zero_of_mul_natDegree_lt {D P Q : ℤ[X]} (hD : D ≠ 0)
    (h : D * P = Q) (hQ : Q.natDegree < D.natDegree) : P = 0 := by
  by_contra hP
  have h1 := natDegree_mul hD hP
  rw [h] at h1
  omega

/-- `deg B₂ ≤ 2k - 2`. -/
theorem henselB2_natDegree_le {F₀ F₁ : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree) :
    (henselB2 F₀ F₁).natDegree ≤ 2 * (F₀.natDegree - F₁.natDegree) - 2 := by
  set m := F₀.natDegree
  set d₁ := F₁.natDegree
  have hA₁ : (henselA1 F₀ F₁).natDegree < 2 * d₁ := by
    have h := henselA1_natDegree_lt (F₀ := F₀) hF₁ hd₁
    rwa [natDegree_pow] at h
  have hA₂ : (henselA2 F₀ F₁).natDegree < 2 * d₁ := by
    have h := henselA2_natDegree_lt (F₀ := F₀) hF₁ hd₁
    rwa [natDegree_pow] at h
  have hB₁ : (henselB1 F₀ F₁).natDegree ≤ 2 * (m - d₁) - 1 :=
    henselB1_natDegree_le hF₀ hF₁ hd₁ hd
  have hdec := henselA2_decomp F₀ F₁
  have hprod : (henselA1 F₀ F₁ * henselB1 F₀ F₁).natDegree ≤ 2 * m - 2 := by
    have := natDegree_mul_le (p := henselA1 F₀ F₁) (q := henselB1 F₀ F₁)
    omega
  by_contra hlt
  have hlt' : 2 * (m - d₁) - 2 < (henselB2 F₀ F₁).natDegree := Nat.lt_of_not_ge hlt
  have hne : henselB2 F₀ F₁ ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hlt'
    omega
  have hB₂ : (F₁ ^ 2 * henselB2 F₀ F₁).natDegree = 2 * d₁ + (henselB2 F₀ F₁).natDegree := by
    rw [natDegree_mul (pow_ne_zero 2 hF₁.ne_zero) hne, natDegree_pow]
  have hlt2 : (henselA2 F₀ F₁).natDegree < (F₁ ^ 2 * henselB2 F₀ F₁).natDegree := by omega
  have hsum : (henselA2 F₀ F₁ + F₁ ^ 2 * henselB2 F₀ F₁).natDegree =
      (F₁ ^ 2 * henselB2 F₀ F₁).natDegree := natDegree_add_eq_right_of_natDegree_lt hlt2
  rw [hdec] at hsum
  have hneg : (-(henselA1 F₀ F₁ * henselB1 F₀ F₁)).natDegree =
      (henselA1 F₀ F₁ * henselB1 F₀ F₁).natDegree := natDegree_neg _
  omega

/-- The difference `frobG (F₀ + h) F₁ - frobG F₀ F₁` in closed form. -/
theorem frobG_shift (F₀ F₁ h : ℤ[X]) :
    frobG (F₀ + h) F₁ - frobG F₀ F₁ =
      F₀ * derivative h + h * derivative F₀ + h * derivative h := by
  unfold frobG
  rw [derivative_add]
  ring

/-- `deg (frobG (F₀ + h) F₁ - frobG F₀ F₁) < 2 d₁`. -/
theorem frobG_shift_natDegree_lt {F₀ F₁ h : ℤ[X]}
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree)
    (hm : F₀.natDegree + h.natDegree ≤ 2 * F₁.natDegree) :
    (frobG (F₀ + h) F₁ - frobG F₀ F₁).natDegree < 2 * F₁.natDegree := by
  rw [frobG_shift]
  have key : (F₀ * derivative h + h * derivative F₀ + h * derivative h).natDegree + 1 ≤
      F₀.natDegree + h.natDegree := by
    by_cases h0 : h.natDegree = 0
    · rw [derivative_of_natDegree_zero h0]
      simp only [mul_zero, zero_add, add_zero]
      have := natDegree_mul_le (p := h) (q := derivative F₀)
      rw [natDegree_derivative] at this
      omega
    · have hpos : 1 ≤ h.natDegree := by omega
      have h1 : (F₀ * derivative h).natDegree + 1 ≤ F₀.natDegree + h.natDegree := by
        have := natDegree_mul_le (p := F₀) (q := derivative h)
        rw [natDegree_derivative] at this
        omega
      have h2 : (h * derivative F₀).natDegree + 1 ≤ F₀.natDegree + h.natDegree := by
        have := natDegree_mul_le (p := h) (q := derivative F₀)
        rw [natDegree_derivative] at this
        omega
      have h3 : (h * derivative h).natDegree + 1 ≤ F₀.natDegree + h.natDegree := by
        have := natDegree_mul_le (p := h) (q := derivative h)
        rw [natDegree_derivative] at this
        omega
      have e1 := natDegree_add_le (F₀ * derivative h + h * derivative F₀) (h * derivative h)
      have e2 := natDegree_add_le (F₀ * derivative h) (h * derivative F₀)
      omega
  omega

/-- **The Hensel data is shift-invariant in its first quotient.**  Since
`deg δG < 2 d₁ = deg F̃₁²`, the first division is unchanged: `B₁_h = B₁`, and the first
remainder absorbs the whole perturbation, `A₁_h = A₁ + δG`. -/
theorem hensel_shift {F₀ F₁ h : ℤ[X]} (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hd : F₁.natDegree < F₀.natDegree)
    (hm : F₀.natDegree + h.natDegree ≤ 2 * F₁.natDegree) :
    henselB1 (F₀ + h) F₁ = henselB1 F₀ F₁ ∧
      henselA1 (F₀ + h) F₁ = henselA1 F₀ F₁ + (frobG (F₀ + h) F₁ - frobG F₀ F₁) := by
  have hδ : (frobG (F₀ + h) F₁ - frobG F₀ F₁).natDegree < 2 * F₁.natDegree :=
    frobG_shift_natDegree_lt hd₁ hd hm
  have hd1 := frobG_decomp F₀ F₁
  have hd2 := frobG_decomp (F₀ + h) F₁
  have hA₁ : (henselA1 F₀ F₁).natDegree < 2 * F₁.natDegree := by
    have := henselA1_natDegree_lt (F₀ := F₀) hF₁ hd₁
    rwa [natDegree_pow] at this
  have hA₁h : (henselA1 (F₀ + h) F₁).natDegree < 2 * F₁.natDegree := by
    have := henselA1_natDegree_lt (F₀ := F₀ + h) hF₁ hd₁
    rwa [natDegree_pow] at this
  have hδeq : frobG (F₀ + h) F₁ - frobG F₀ F₁ =
      (henselA1 (F₀ + h) F₁ - henselA1 F₀ F₁) +
        F₁ ^ 2 * (henselB1 (F₀ + h) F₁ - henselB1 F₀ F₁) := by
    rw [← hd1, ← hd2]
    ring
  have hQ : (frobG (F₀ + h) F₁ - frobG F₀ F₁ -
      (henselA1 (F₀ + h) F₁ - henselA1 F₀ F₁)).natDegree < (F₁ ^ 2).natDegree := by
    rw [natDegree_pow]
    have e1 := natDegree_sub_le (frobG (F₀ + h) F₁ - frobG F₀ F₁)
      (henselA1 (F₀ + h) F₁ - henselA1 F₀ F₁)
    have e2 := natDegree_sub_le (henselA1 (F₀ + h) F₁) (henselA1 F₀ F₁)
    omega
  have hkey : F₁ ^ 2 * (henselB1 (F₀ + h) F₁ - henselB1 F₀ F₁) =
      frobG (F₀ + h) F₁ - frobG F₀ F₁ -
        (henselA1 (F₀ + h) F₁ - henselA1 F₀ F₁) := by
    rw [hδeq]
    ring
  have hz : henselB1 (F₀ + h) F₁ - henselB1 F₀ F₁ = 0 :=
    eq_zero_of_mul_natDegree_lt (pow_ne_zero 2 hF₁.ne_zero) hkey hQ
  have hB : henselB1 (F₀ + h) F₁ = henselB1 F₀ F₁ := sub_eq_zero.mp hz
  refine ⟨hB, ?_⟩
  rw [hB] at hδeq
  have hδeq' : frobG (F₀ + h) F₁ - frobG F₀ F₁ =
      henselA1 (F₀ + h) F₁ - henselA1 F₀ F₁ := by linear_combination hδeq
  linear_combination -hδeq'

/-- The second Hensel quotient changes by a polynomial of degree at most `2k - 2`. -/
theorem henselB2_shift_natDegree_le {F₀ F₁ h : ℤ[X]} (hF₀ : F₀.Monic) (hF₁ : F₁.Monic)
    (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree)
    (hm : F₀.natDegree + h.natDegree ≤ 2 * F₁.natDegree) :
    (henselB2 (F₀ + h) F₁ - henselB2 F₀ F₁).natDegree + 2 ≤
      2 * (F₀.natDegree - F₁.natDegree) := by
  obtain ⟨hB₁, hA₁⟩ := hensel_shift hF₁ hd₁ hd hm
  have hδ : (frobG (F₀ + h) F₁ - frobG F₀ F₁).natDegree < 2 * F₁.natDegree :=
    frobG_shift_natDegree_lt hd₁ hd hm
  have hd1 := henselA2_decomp F₀ F₁
  have hd2 := henselA2_decomp (F₀ + h) F₁
  rw [hA₁, hB₁] at hd2
  have hkey : F₁ ^ 2 * (henselB2 (F₀ + h) F₁ - henselB2 F₀ F₁) =
      (henselA2 F₀ F₁ - henselA2 (F₀ + h) F₁) -
        (frobG (F₀ + h) F₁ - frobG F₀ F₁) * henselB1 F₀ F₁ := by
    linear_combination hd2 - hd1
  have hA₂ : (henselA2 F₀ F₁).natDegree < 2 * F₁.natDegree := by
    have := henselA2_natDegree_lt (F₀ := F₀) hF₁ hd₁
    rwa [natDegree_pow] at this
  have hA₂h : (henselA2 (F₀ + h) F₁).natDegree < 2 * F₁.natDegree := by
    have := henselA2_natDegree_lt (F₀ := F₀ + h) hF₁ hd₁
    rwa [natDegree_pow] at this
  have hB₁deg : (henselB1 F₀ F₁).natDegree ≤ 2 * (F₀.natDegree - F₁.natDegree) - 1 :=
    henselB1_natDegree_le hF₀ hF₁ hd₁ hd
  have hdeg : (F₁ ^ 2 * (henselB2 (F₀ + h) F₁ - henselB2 F₀ F₁)).natDegree ≤
      2 * F₀.natDegree - 2 := by
    rw [hkey]
    have e1 := natDegree_sub_le (henselA2 F₀ F₁ - henselA2 (F₀ + h) F₁)
      ((frobG (F₀ + h) F₁ - frobG F₀ F₁) * henselB1 F₀ F₁)
    have e2 := natDegree_sub_le (henselA2 F₀ F₁) (henselA2 (F₀ + h) F₁)
    have e3 := natDegree_mul_le (p := frobG (F₀ + h) F₁ - frobG F₀ F₁)
      (q := henselB1 F₀ F₁)
    omega
  by_cases hz : henselB2 (F₀ + h) F₁ - henselB2 F₀ F₁ = 0
  · rw [hz, natDegree_zero]
    omega
  · have e4 := natDegree_mul (pow_ne_zero 2 hF₁.ne_zero) hz
    rw [natDegree_pow] at e4
    omega

/-! ## 11. Top-coefficient agreement of `F̃` and `F̃_h` -/

private lemma sq_add_char2 (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
  calc (p + q) ^ 2 = p ^ 2 + 2 * (p * q) + q ^ 2 := by ring
    _ = p ^ 2 + q ^ 2 := by rw [h2]; ring

theorem frobLift_shift_eq (F₀ F₁ h : ℤ[X]) :
    frobLift (F₀ + h) F₁ - frobLift F₀ F₁ = 2 * F₀ * h + h ^ 2 := by
  unfold frobLift
  ring

/-- `F̃_h` and `F̃` agree in every coefficient of degree `> 2 d₁`. -/
theorem frobLift_shift_coeff_eq {F₀ F₁ h : ℤ[X]} (hd : F₁.natDegree < F₀.natDegree)
    (hm : F₀.natDegree + h.natDegree ≤ 2 * F₁.natDegree) :
    ∀ s, 2 * F₁.natDegree + 1 ≤ s →
      (frobLift (F₀ + h) F₁).coeff s = (frobLift F₀ F₁).coeff s := by
  intro s hs
  have hzero : (frobLift (F₀ + h) F₁ - frobLift F₀ F₁).coeff s = 0 := by
    rw [frobLift_shift_eq]
    apply coeff_eq_zero_of_natDegree_lt
    have e1 := natDegree_mul_le (p := 2 * F₀) (q := h)
    have e2 := natDegree_two_mul_le (p := F₀)
    have e3 : (h ^ 2).natDegree = 2 * h.natDegree := natDegree_pow h 2
    have e4 := natDegree_add_le (2 * F₀ * h) (h ^ 2)
    omega
  rw [← sub_eq_zero, ← coeff_sub, hzero]

/-- Modulo `2`, `F̃_h` and `F̃` agree in every coefficient of degree `> 2 deg h`. -/
theorem frobLift_shift_coeff_map_eq {F₀ F₁ h : ℤ[X]} :
    ∀ s, 2 * h.natDegree + 1 ≤ s →
      ((frobLift (F₀ + h) F₁).map (Int.castRingHom (ZMod 2))).coeff s =
        ((frobLift F₀ F₁).map (Int.castRingHom (ZMod 2))).coeff s := by
  intro s hs
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  have hdiff : (frobLift (F₀ + h) F₁).map φ - (frobLift F₀ F₁).map φ = (h.map φ) ^ 2 := by
    unfold frobLift
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
    rw [sq_add_char2]
    ring
  have hzero : ((frobLift (F₀ + h) F₁).map φ - (frobLift F₀ F₁).map φ).coeff s = 0 := by
    rw [hdiff]
    apply coeff_eq_zero_of_natDegree_lt
    have e1 : ((h.map φ) ^ 2).natDegree = 2 * (h.map φ).natDegree := natDegree_pow _ 2
    have e2 := natDegree_map_le (f := φ) (p := h)
    omega
  rw [← sub_eq_zero, ← coeff_sub, hzero]

/-! ## 12. The mod-8 infinity-place cancellation -/

/-- The mod-8 determinant expansion of `polyRes F̃ B`. -/
theorem polyRes_henselB_mod8 (F₀ F₁ : ℤ[X]) :
    ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) =
      ((1 + 2 * Matrix.trace (Polynomial.aeval (Part10.companionMat (frobLift F₀ F₁))
            (henselB1 F₀ F₁))
        + 4 * (Matrix.trace (Polynomial.aeval (Part10.companionMat (frobLift F₀ F₁))
              (henselB2 F₀ F₁))
          + Part8.e2Mat (Polynomial.aeval (Part10.companionMat (frobLift F₀ F₁))
              (henselB1 F₀ F₁))) : ℤ) : ZMod 8) := by
  set F := frobLift F₀ F₁
  set M := Part10.companionMat F
  set X := Polynomial.aeval M (henselB1 F₀ F₁)
  set Y := Polynomial.aeval M (henselB2 F₀ F₁)
  have hpoly : Part10.polyRes F (henselB F₀ F₁) = (1 + (2 : ℤ) • X + (4 : ℤ) • Y).det := by
    unfold Part10.polyRes
    have hb : henselB F₀ F₁ = 1 + 2 * henselB1 F₀ F₁ + 4 * henselB2 F₀ F₁ := rfl
    rw [hb, aeval_henselB]
  rw [hpoly, Part8.det_one_add_two_X_add_four_Y_mod8 F.natDegree X Y]

/-- **The infinity-place resultant cancels modulo `8`.**  For `F̃ = F̃₀² + X F̃₁²` and its
`h`-translate `F̃_h = (F̃₀ + h)² + X F̃₁²`, in the regime `deg F̃₀ + deg h ≤ 2 deg F̃₁`,
`polyRes F̃_h B_h ≡ polyRes F̃ B (mod 8)`. -/
theorem infinity_place_resultant_mod8_cancel {F₀ F₁ h : ℤ[X]} (hF₀ : F₀.Monic)
    (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) (hd : F₁.natDegree < F₀.natDegree)
    (hm : F₀.natDegree + h.natDegree ≤ 2 * F₁.natDegree) :
    ((Part10.polyRes (frobLift (F₀ + h) F₁) (henselB (F₀ + h) F₁) : ℤ) : ZMod 8) =
      ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) := by
  set F := frobLift F₀ F₁
  set Fh := frobLift (F₀ + h) F₁
  have hhd : h.natDegree < F₀.natDegree := by omega
  have hFhdeg0 : (F₀ + h).natDegree = F₀.natDegree := natDegree_add_eq_left_of_natDegree_lt hhd
  have hFhMonic0 : (F₀ + h).Monic := hF₀.add_of_left (degree_lt_of_natDegree_lt hhd)
  have hFhmonic : Fh.Monic := frobLift_monic hFhMonic0 hF₁ (by omega)
  have hFdeg : F.natDegree = 2 * F₀.natDegree := frobLift_natDegree hF₁ hd
  have hFhdeg : Fh.natDegree = 2 * F₀.natDegree := by
    rw [frobLift_natDegree hF₁ (by omega), hFhdeg0]
  have hdegEq : Fh.natDegree = F.natDegree := by omega
  obtain ⟨hB₁, hA₁⟩ := hensel_shift hF₁ hd₁ hd hm
  have hB₁deg : (henselB1 F₀ F₁).natDegree ≤ 2 * (F₀.natDegree - F₁.natDegree) - 1 :=
    henselB1_natDegree_le hF₀ hF₁ hd₁ hd
  have hB₂deg : (henselB2 F₀ F₁).natDegree ≤ 2 * (F₀.natDegree - F₁.natDegree) - 1 := by
    have := henselB2_natDegree_le hF₀ hF₁ hd₁ hd
    omega
  set δB₂ := henselB2 (F₀ + h) F₁ - henselB2 F₀ F₁
  have hδB₂deg : δB₂.natDegree ≤ 2 * (F₀.natDegree - F₁.natDegree) - 2 := by
    have h1 : δB₂.natDegree + 2 ≤ 2 * (F₀.natDegree - F₁.natDegree) :=
      henselB2_shift_natDegree_le hF₀ hF₁ hd₁ hd hm
    omega
  have hcoeff : ∀ s, F.natDegree - (2 * (F₀.natDegree - F₁.natDegree) - 1) ≤ s →
      Fh.coeff s = F.coeff s := by
    intro s hs
    have : 2 * F₁.natDegree + 1 ≤ s := by omega
    exact frobLift_shift_coeff_eq hd hm s this
  have hMFh : Matrix.trace (Polynomial.aeval (Part10.companionMat Fh) (henselB1 F₀ F₁)) =
      Matrix.trace (Polynomial.aeval (Part10.companionMatAux Fh F.natDegree) (henselB1 F₀ F₁)) := by
    unfold Part10.companionMat
    rw [hdegEq]
  have hMF : Matrix.trace (Polynomial.aeval (Part10.companionMat F) (henselB1 F₀ F₁)) =
      Matrix.trace (Polynomial.aeval (Part10.companionMatAux F F.natDegree) (henselB1 F₀ F₁)) :=
    rfl
  have htr1 : Matrix.trace (Polynomial.aeval (Part10.companionMat Fh) (henselB1 F₀ F₁)) =
      Matrix.trace (Polynomial.aeval (Part10.companionMat F) (henselB1 F₀ F₁)) := by
    rw [hMFh, hMF]
    exact trace_aeval_companionMatAux_eq_of_top_coeff_eq Fh F F.natDegree
      (2 * (F₀.natDegree - F₁.natDegree) - 1) (2 * (F₀.natDegree - F₁.natDegree) - 1)
      hcoeff (henselB1 F₀ F₁) hB₁deg (le_refl _)
  have htr2 : Matrix.trace (Polynomial.aeval (Part10.companionMat Fh) (henselB2 F₀ F₁)) =
      Matrix.trace (Polynomial.aeval (Part10.companionMat F) (henselB2 F₀ F₁)) := by
    have e1 : Matrix.trace (Polynomial.aeval (Part10.companionMat Fh) (henselB2 F₀ F₁)) =
        Matrix.trace (Polynomial.aeval (Part10.companionMatAux Fh F.natDegree) (henselB2 F₀ F₁)) := by
      unfold Part10.companionMat
      rw [hdegEq]
    have e2 : Matrix.trace (Polynomial.aeval (Part10.companionMat F) (henselB2 F₀ F₁)) =
        Matrix.trace (Polynomial.aeval (Part10.companionMatAux F F.natDegree) (henselB2 F₀ F₁)) :=
      rfl
    rw [e1, e2]
    exact trace_aeval_companionMatAux_eq_of_top_coeff_eq Fh F F.natDegree
      (2 * (F₀.natDegree - F₁.natDegree) - 1) (2 * (F₀.natDegree - F₁.natDegree) - 1)
      hcoeff (henselB2 F₀ F₁) hB₂deg (le_refl _)
  have hcoeff2 : ∀ s, F.natDegree - (4 * (F₀.natDegree - F₁.natDegree) - 1) ≤ s →
      ((Fh.coeff s : ℤ) : ZMod 2) = ((F.coeff s : ℤ) : ZMod 2) := by
    intro s hs
    have : 2 * h.natDegree + 1 ≤ s := by omega
    have e := frobLift_shift_coeff_map_eq (F₀ := F₀) (F₁ := F₁) (h := h) s this
    simpa only [coeff_map, Int.coe_castRingHom] using e
  have he2 : ((Part8.e2Mat (Polynomial.aeval (Part10.companionMat Fh) (henselB1 F₀ F₁)) : ℤ) :
      ZMod 2) =
      ((Part8.e2Mat (Polynomial.aeval (Part10.companionMat F) (henselB1 F₀ F₁)) : ℤ) :
        ZMod 2) := by
    have e1 : Part8.e2Mat (Polynomial.aeval (Part10.companionMat Fh) (henselB1 F₀ F₁)) =
        Part8.e2Mat (Polynomial.aeval (Part10.companionMatAux Fh F.natDegree) (henselB1 F₀ F₁)) := by
      unfold Part10.companionMat
      rw [hdegEq]
    have e2 : Part8.e2Mat (Polynomial.aeval (Part10.companionMat F) (henselB1 F₀ F₁)) =
        Part8.e2Mat (Polynomial.aeval (Part10.companionMatAux F F.natDegree) (henselB1 F₀ F₁)) :=
      rfl
    rw [e1, e2]
    exact e2Mat_aeval_companionMatAux_cast_eq Fh F F.natDegree
      (4 * (F₀.natDegree - F₁.natDegree) - 1) (2 * (F₀.natDegree - F₁.natDegree) - 1)
      hcoeff2 (henselB1 F₀ F₁) hB₁deg (by omega) (by omega)
  have htr3 : ((Matrix.trace (Polynomial.aeval (Part10.companionMat Fh) δB₂) : ℤ) : ZMod 2) =
      0 := by
    have htr := trace_aeval_companionMat hFhmonic (by omega) δB₂
    rw [htr]
    let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
    have hmap : ((((derivative Fh * δB₂) %ₘ Fh).coeff (Fh.natDegree - 1) : ℤ) : ZMod 2) =
        ((derivative Fh * δB₂).map φ %ₘ Fh.map φ).coeff (Fh.natDegree - 1) := by
      rw [← Polynomial.map_modByMonic φ hFhmonic, coeff_map]
      rfl
    have hdF : (derivative Fh).map φ = (F₁ ^ 2).map φ := by
      rw [derivative_frobLift, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
      have h2 : (2 : ℤ[X]).map φ = 0 := (map_ofNat_zmod2 2).mpr (by decide)
      rw [h2, zero_mul, add_zero]
    have hF₁sqmap : ((F₁ ^ 2).map φ).natDegree ≤ 2 * F₁.natDegree := by
      calc ((F₁ ^ 2).map φ).natDegree ≤ (F₁ ^ 2).natDegree := natDegree_map_le
        _ = 2 * F₁.natDegree := natDegree_pow F₁ 2
    have hδmap : (δB₂.map φ).natDegree ≤ 2 * (F₀.natDegree - F₁.natDegree) - 2 :=
      le_trans natDegree_map_le hδB₂deg
    have hFhmap : (Fh.map φ).natDegree = Fh.natDegree := natDegree_map_monic φ hFhmonic
    have hmuldeg : ((derivative Fh * δB₂).map φ).natDegree ≤
        2 * F₁.natDegree + (2 * (F₀.natDegree - F₁.natDegree) - 2) := by
      rw [Polynomial.map_mul, hdF]
      exact le_trans natDegree_mul_le (Nat.add_le_add hF₁sqmap hδmap)
    have hprod : ((derivative Fh * δB₂).map φ).natDegree < (Fh.map φ).natDegree := by
      rw [hFhmap, hFhdeg]
      omega
    have hmod_self : ((derivative Fh * δB₂).map φ %ₘ Fh.map φ) = (derivative Fh * δB₂).map φ :=
      Part11.modByMonic_eq_self_of_natDegree_lt (hFhmonic.map φ) hprod
    rw [hmap, hmod_self]
    apply coeff_eq_zero_of_natDegree_lt
    rw [hFhdeg]
    omega
  have htr4 : ((Matrix.trace
      (Polynomial.aeval (Part10.companionMat Fh) (henselB2 (F₀ + h) F₁)) : ℤ) : ZMod 2) =
      ((Matrix.trace (Polynomial.aeval (Part10.companionMat F) (henselB2 F₀ F₁)) : ℤ) :
        ZMod 2) := by
    have hadd : Polynomial.aeval (Part10.companionMat Fh) (henselB2 (F₀ + h) F₁) =
        Polynomial.aeval (Part10.companionMat Fh) (henselB2 F₀ F₁) +
          Polynomial.aeval (Part10.companionMat Fh) δB₂ := by
      have e : henselB2 (F₀ + h) F₁ = henselB2 F₀ F₁ + δB₂ := by simp [δB₂]
      rw [e, map_add]
    rw [hadd, Matrix.trace_add, Int.cast_add, htr2, htr3, add_zero]
  rw [polyRes_henselB_mod8 (F₀ + h) F₁, polyRes_henselB_mod8 F₀ F₁]
  refine (ZMod.intCast_eq_intCast_iff _ _ 8).mpr ?_
  rw [Int.modEq_iff_dvd]
  obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp htr4)
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ 2).mp he2)
  refine ⟨u + v, ?_⟩
  rw [hB₁, htr1]
  linear_combination 4 * hu + 4 * hv

/-! ## 13. The finite-place product formula -/

private lemma odd_sq_eq_one_zmod8 {x : ℤ} (hx : Odd x) : ((x : ℤ) : ZMod 8) ^ 2 = 1 := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨u, hu⟩ : ∃ u : ℤ, t * (t + 1) = 2 * u := by
    obtain ⟨u, hu⟩ := Int.even_mul_succ_self t
    exact ⟨u, by linarith⟩
  have h : (2 * t + 1) ^ 2 = 8 * u + 1 := by linear_combination 4 * hu
  have h' : ((2 * t + 1 : ℤ) : ZMod 8) ^ 2 = ((8 * u + 1 : ℤ) : ZMod 8) := by
    rw [← Int.cast_pow, h]
  rw [h']
  push_cast
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8, zero_mul, zero_add]

/-- **The finite-place product formula.**  In the coprime regime,
`μ(F_Q) · μ(F_Q + h₀²)` is `+1` exactly when the two finite-place resultants
`polyRes A F̃` and `polyRes A_h F̃_h` multiply to `1` modulo `8`. -/
theorem coset_signedDisc_prod_eq_finite_place_mod8
    {F₀ F₁ h : ℤ[X]} {m : ℕ} {F₁q R Q h₀ : (ZMod 2)[X]}
    (hF₀ : F₀.Monic) (hF₁ : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree)
    (hd : F₁.natDegree < F₀.natDegree)
    (hm : F₀.natDegree + h.natDegree ≤ 2 * F₁.natDegree)
    (hmap₁ : (frobLift F₀ F₁).map (Int.castRingHom (ZMod 2)) =
      Part7.cosetPolyMonic m F₁q R Q)
    (hmap₂ : (frobLift (F₀ + h) F₁).map (Int.castRingHom (ZMod 2)) =
      Part7.cosetPolyMonic m F₁q R Q + h₀ ^ 2)
    (hR : IsCoprime R F₁q) (hR' : IsCoprime (R + h₀) F₁q) :
    Part7.muZMod2 (Part7.cosetPolyMonic m F₁q R Q) *
      Part7.muZMod2 (Part7.cosetPolyMonic m F₁q R Q + h₀ ^ 2) =
      if ((Part10.polyRes (henselA F₀ F₁) (frobLift F₀ F₁) : ℤ) : ZMod 8) *
          ((Part10.polyRes (henselA (F₀ + h) F₁) (frobLift (F₀ + h) F₁) : ℤ) : ZMod 8) = 1
      then 1 else -1 := by
  set F := frobLift F₀ F₁
  set Fh := frobLift (F₀ + h) F₁
  have hhd : h.natDegree < F₀.natDegree := by omega
  have hFhdeg0 : (F₀ + h).natDegree = F₀.natDegree := natDegree_add_eq_left_of_natDegree_lt hhd
  have hFhMonic0 : (F₀ + h).Monic := hF₀.add_of_left (degree_lt_of_natDegree_lt hhd)
  have hFmonic : F.Monic := frobLift_monic hF₀ hF₁ hd
  have hFhmonic : Fh.Monic := frobLift_monic hFhMonic0 hF₁ (by omega)
  have hFdeg : F.natDegree = 2 * F₀.natDegree := frobLift_natDegree hF₁ hd
  have hFhdeg : Fh.natDegree = 2 * F₀.natDegree := by
    rw [frobLift_natDegree hF₁ (by omega), hFhdeg0]
  have hcs : Part7.cosetPolyMonic m F₁q R Q =
      Part7.cosetPoly F₁q R (Polynomial.X ^ (m - F₁q.natDegree) + Q) := rfl
  obtain ⟨hsq₁, hsq₂, _⟩ := Part7.coset_mobius_product_pm_one F₁q R h₀
    (Polynomial.X ^ (m - F₁q.natDegree) + Q) hR hR'
  have hsqF : Squarefree (F.map (Int.castRingHom (ZMod 2))) := by
    rw [hmap₁, hcs]; exact hsq₁
  have hsqFh : Squarefree (Fh.map (Int.castRingHom (ZMod 2))) := by
    rw [hmap₂, hcs]; exact hsq₂
  have hmu₁ : Part7.muZMod2 (F.map (Int.castRingHom (ZMod 2))) =
      if (Part13.signedDisc F : ZMod 8) = 1 then (1 : ℤ) else -1 := by
    have e := Part13.stickelberger_moebius_from_signedDisc_mod8 F hFmonic hsqF
    rw [hFdeg, show (-1 : ℤ) ^ (2 * F₀.natDegree) = 1 by rw [pow_mul]; norm_num, mul_one] at e
    exact e.symm
  have hmu₂ : Part7.muZMod2 (Fh.map (Int.castRingHom (ZMod 2))) =
      if (Part13.signedDisc Fh : ZMod 8) = 1 then (1 : ℤ) else -1 := by
    have e := Part13.stickelberger_moebius_from_signedDisc_mod8 Fh hFhmonic hsqFh
    rw [hFhdeg, show (-1 : ℤ) ^ (2 * F₀.natDegree) = 1 by rw [pow_mul]; norm_num, mul_one] at e
    exact e.symm
  have hm1 : Part7.muZMod2 (Part7.cosetPolyMonic m F₁q R Q) =
      if (Part13.signedDisc F : ZMod 8) = 1 then (1 : ℤ) else -1 := by
    rw [← hmap₁]; exact hmu₁
  have hm2 : Part7.muZMod2 (Part7.cosetPolyMonic m F₁q R Q + h₀ ^ 2) =
      if (Part13.signedDisc Fh : ZMod 8) = 1 then (1 : ℤ) else -1 := by
    rw [← hmap₂]; exact hmu₂
  have hs1 := signedDisc13_mod8_hensel_split hF₀ hF₁ hd
  have hs2 := signedDisc13_mod8_hensel_split hFhMonic0 hF₁ (by omega)
  have hcancel := infinity_place_resultant_mod8_cancel hF₀ hF₁ hd₁ hd hm
  have hswap1 : Part10.polyRes F (henselA F₀ F₁) = Part10.polyRes (henselA F₀ F₁) F :=
    (Part10.polyRes_swap_even_deg (henselA_monic hF₁ hd₁) hFmonic
      (by rw [henselA_natDegree hF₁ hd₁]; exact ⟨F₁.natDegree, by ring⟩)).symm
  have hswap2 : Part10.polyRes Fh (henselA (F₀ + h) F₁) =
      Part10.polyRes (henselA (F₀ + h) F₁) Fh :=
    (Part10.polyRes_swap_even_deg (henselA_monic hF₁ hd₁) hFhmonic
      (by rw [henselA_natDegree hF₁ hd₁]; exact ⟨F₁.natDegree, by ring⟩)).symm
  have hq : ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) ^ 2 = 1 :=
    odd_sq_eq_one_zmod8 (polyRes_henselB_odd F₀ F₁)
  have hpow : (-1 : ZMod 8) ^ F₀.natDegree * (-1 : ZMod 8) ^ F₀.natDegree = 1 := by
    rw [← pow_add, show F₀.natDegree + F₀.natDegree = 2 * F₀.natDegree by ring, pow_mul]
    norm_num
  have hprod : ((Part13.signedDisc F : ℤ) : ZMod 8) * ((Part13.signedDisc Fh : ℤ) : ZMod 8) =
      ((Part10.polyRes (henselA F₀ F₁) F : ℤ) : ZMod 8) *
        ((Part10.polyRes (henselA (F₀ + h) F₁) Fh : ℤ) : ZMod 8) := by
    rw [hs1, hs2, hcancel, hFhdeg0]
    have hring : (-1 : ZMod 8) ^ F₀.natDegree *
        ((Part10.polyRes (frobLift F₀ F₁) (henselA F₀ F₁) : ℤ) : ZMod 8) *
        ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) *
        ((-1 : ZMod 8) ^ F₀.natDegree *
          ((Part10.polyRes (frobLift (F₀ + h) F₁) (henselA (F₀ + h) F₁) : ℤ) : ZMod 8) *
          ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8)) =
        ((-1 : ZMod 8) ^ F₀.natDegree * (-1 : ZMod 8) ^ F₀.natDegree) *
        (((Part10.polyRes (frobLift F₀ F₁) (henselA F₀ F₁) : ℤ) : ZMod 8) *
          ((Part10.polyRes (frobLift (F₀ + h) F₁) (henselA (F₀ + h) F₁) : ℤ) : ZMod 8)) *
        (((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) *
          ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8)) := by ring
    have hq2 : ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) *
        ((Part10.polyRes (frobLift F₀ F₁) (henselB F₀ F₁) : ℤ) : ZMod 8) = 1 := by
      linear_combination hq
    rw [hring, hpow, hq2, one_mul, mul_one, hswap1, hswap2]
  have hswan1 := Part13.stickelberger_swan_mod8_unconditional F hFmonic hsqF
  have hswan2 := Part13.stickelberger_swan_mod8_unconditional Fh hFhmonic hsqFh
  have h15₁ : (Part13.signedDisc F : ZMod 8) = 1 ∨ (Part13.signedDisc F : ZMod 8) = 5 := by
    rw [hswan1]
    by_cases h : Part13.dalenInv (F.map (Int.castRingHom (ZMod 2))) = 0
    · left; rw [ite_eq_left h]
    · right; rw [ite_eq_right h]
  have h15₂ : (Part13.signedDisc Fh : ZMod 8) = 1 ∨ (Part13.signedDisc Fh : ZMod 8) = 5 := by
    rw [hswan2]
    by_cases h : Part13.dalenInv (Fh.map (Int.castRingHom (ZMod 2))) = 0
    · left; rw [ite_eq_left h]
    · right; rw [ite_eq_right h]
  rw [hm1, hm2, ← hprod]
  rcases h15₁ with e1 | e1 <;> rcases h15₂ with e2 | e2 <;> rw [e1, e2] <;> decide
end Char2Chowla.Part15a
