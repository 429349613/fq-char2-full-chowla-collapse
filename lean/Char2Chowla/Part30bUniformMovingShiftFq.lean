/-
Released under the MIT license.
Depends on upstream `CappuChira/fq-char2-full-chowla-collapse` (MIT license).
-/
import Char2Chowla.Part30aGlobalWalshU2Fq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 30b: Uniform Moving-Shift Exponent-2 Fibrewise `L¹`, Walsh `L^∞`, Quadratic ANF Sarnak & Binary Goldbach Möbius over Every `𝔽_{2^r}[X]`

Eliminates ALL shift-tuple (`h`) dependence from the exponent-2 constants in `Part29d`–`Part30a`,
for **every** finite characteristic-2 field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = 2^r`),
**every** `L ≥ 1`, and **every** moving injective shift tuple `h : Fin L → K[X]` satisfying
`∀ j, (h j).natDegree < n`:

1. **Large bad-shift prime avoidance** (§1–§2): moves primes `P ∣ badShiftPolyK h` (Step 1) and
   `P ∣ tdualBadShiftPolyK h` (Step 2) of degree `> j₁` (resp. `> j₂`) into the bad row/column
   sets `E₁, E₀` with shift-independent density `≤ (L³ + L⁴) · m · q^{-j}`, so the absorbed
   modulus `R` contains **zero** `badShiftPolyK` / `tdualBadShiftPolyK` factor.
2. **Per-fibre leading-coefficient / degree-drop handling** (§3–§4):
   - Step 1 Even (`n = 2m`): uses `Part29b.sum_monicDegK_eq_sum_top_const_subBoxK` and
     `Part30a.subBoxTwistedSumK_tdual_avg_le` (`isTdiv = true`) with per-fibre `c_v = lc(F₁ + v)`
     and base `F₀_base + u`, removing all `shiftMaxDegK h` constraints.
   - Step 2 Odd (`n = 2m + 1`): uses per-conductor `c_{side,u} = lc(condPolyK)` inside
     `TDualFibreSplitDataK` and base `F₁_base + v`, removing both `shiftMaxDegK h` and
     leading-coefficient splitting (`leading_coeff_units_l2_cs_le`).
3. **Shift-independent large-`m` parameter package & quadrant assembly** (§5–§6), yielding:
   - `thm_exp2_uniform_moving_shift_quad_anf_fibreL1_Fq` / `sarnak_Fq`
   - `thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq` / `linfty_Fq`
   - `cor_exp2_binary_goldbach_mobius_fibreL1_Fq` / `cor_exp2_binary_goldbach_mobius_Fq`
   - Explicit `ZMod 2` and `GaloisField 2 r` (`r ≥ 1`) corollaries.

Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Char2Chowla.Part30b

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS
open Char2Chowla.Part27b2D
open Char2Chowla.Part29a
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open Char2Chowla.Part29d
open Char2Chowla.Part30a
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Moving-Shift Degree Splitting, Monicization & Large Bad-Shift Prime Avoidance -/

/-- Exact degree bounds for Frobenius splitting `p = split0K p ^ 2 + X * split1K p ^ 2`:
if `p.natDegree < 2 * m` (`1 ≤ m`), then `(split0K p).natDegree < m` and `(split1K p).natDegree < m`. -/
theorem splitK_natDegree_lt_of_even {m : ℕ} (hm : 1 ≤ m) {p : K[X]} (hp : p.natDegree < 2 * m) :
    (split0K p).natDegree < m ∧ (split1K p).natDegree < m := by
  set u := split0K p; set v := split1K p
  have hsp : p = u ^ 2 + Polynomial.X * v ^ 2 := frobenius_split_exists_K p
  by_cases hu : u = 0
  · refine ⟨by rw [hu, Polynomial.natDegree_zero]; omega, ?_⟩
    by_cases hv : v = 0
    · rw [hv, Polynomial.natDegree_zero]; omega
    · rw [hu, zero_pow (by decide), zero_add] at hsp
      have hd : p.natDegree = 2 * v.natDegree + 1 := by
        rw [hsp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      omega
  · by_cases hv : v = 0
    · refine ⟨?_, by rw [hv, Polynomial.natDegree_zero]; omega⟩
      rw [hv, zero_pow (by decide), mul_zero, add_zero] at hsp
      have hd : p.natDegree = 2 * u.natDegree := by
        rw [hsp, Polynomial.natDegree_pow]
      omega
    · have hd0 : (u ^ 2).natDegree = 2 * u.natDegree := Polynomial.natDegree_pow u 2
      have hd1 : (Polynomial.X * v ^ 2).natDegree = 2 * v.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      have hdeg_p : p.natDegree = max (2 * u.natDegree) (2 * v.natDegree + 1) := by
        rw [hsp]
        by_cases hlt : 2 * u.natDegree < 2 * v.natDegree + 1
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hd1, max_eq_right (by omega)]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd0, max_eq_left (by omega)]
      omega

/-- Exact degree bounds for Frobenius splitting in odd degree `2 * m + 1` (`1 ≤ m`):
if `p.natDegree < 2 * m + 1`, then `(split0K p).natDegree ≤ m` and `(split1K p).natDegree < m`. -/
theorem splitK_natDegree_of_odd {m : ℕ} (hm : 1 ≤ m) {p : K[X]} (hp : p.natDegree < 2 * m + 1) :
    (split0K p).natDegree ≤ m ∧ (split1K p).natDegree < m := by
  set u := split0K p; set v := split1K p
  have hsp : p = u ^ 2 + Polynomial.X * v ^ 2 := frobenius_split_exists_K p
  by_cases hu : u = 0
  · refine ⟨by rw [hu, Polynomial.natDegree_zero]; omega, ?_⟩
    by_cases hv : v = 0
    · rw [hv, Polynomial.natDegree_zero]; omega
    · rw [hu, zero_pow (by decide), zero_add] at hsp
      have hd : p.natDegree = 2 * v.natDegree + 1 := by
        rw [hsp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      omega
  · by_cases hv : v = 0
    · refine ⟨?_, by rw [hv, Polynomial.natDegree_zero]; omega⟩
      rw [hv, zero_pow (by decide), mul_zero, add_zero] at hsp
      have hd : p.natDegree = 2 * u.natDegree := by
        rw [hsp, Polynomial.natDegree_pow]
      omega
    · have hd0 : (u ^ 2).natDegree = 2 * u.natDegree := Polynomial.natDegree_pow u 2
      have hd1 : (Polynomial.X * v ^ 2).natDegree = 2 * v.natDegree + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hv),
          Polynomial.natDegree_X, Polynomial.natDegree_pow]; omega
      have hdeg_p : p.natDegree = max (2 * u.natDegree) (2 * v.natDegree + 1) := by
        rw [hsp]
        by_cases hlt : 2 * u.natDegree < 2 * v.natDegree + 1
        · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by omega), hd1, max_eq_right (by omega)]
        · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hd0, max_eq_left (by omega)]
      omega

omit [Fintype K] [CharP K 2] in
theorem monicizePolyK_natDegree {p : K[X]} (hp : p ≠ 0) :
    (monicizePolyK p).natDegree = p.natDegree := by
  unfold monicizePolyK
  exact Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp))

omit [Fintype K] [CharP K 2] in
theorem monicizePolyK_dvd_iff {p P : K[X]} (hp : p ≠ 0) :
    P ∣ monicizePolyK p ↔ P ∣ p := by
  have hu : IsUnit (Polynomial.C p.leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)))
  unfold monicizePolyK; exact hu.dvd_mul_left

omit [Fintype K] [CharP K 2] in
theorem irredSuppK_monicizePolyK {p : K[X]} (hp : p ≠ 0) :
    irredSuppK (monicizePolyK p) = irredSuppK p :=
  irredSuppK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)) p

omit [Fintype K] [CharP K 2] in
theorem sqfullPartK_monicizePolyK {p : K[X]} (hp : p ≠ 0) :
    sqfullPartK (monicizePolyK p) = sqfullPartK p :=
  sqfullPartK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)) p

omit [Fintype K] [CharP K 2] in
theorem j0SmoothSqfK_monicizePolyK (j₀ : ℕ) {p : K[X]} (hp : p ≠ 0) :
    j0SmoothSqfK j₀ (monicizePolyK p) = j0SmoothSqfK j₀ p :=
  j0SmoothSqfK_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp)) j₀ p

omit [Fintype K] [CharP K 2] in
private theorem card_irredSuppK_le_natDegree_of_monic {B : K[X]} (hBm : B.Monic) :
    (irredSuppK B).card ≤ B.natDegree := by
  have hprod : (∏ P ∈ irredSuppK B, P) ∣ B :=
    (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
      (fun _ hP => prime_of_mem_irredSuppK hP) B).mpr
      (fun P hP => ((mem_irredSuppK_iff hBm.ne_zero).mp hP).2.2)
  have hdeg := Polynomial.natDegree_le_of_dvd hprod hBm.ne_zero
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hdeg
  calc (irredSuppK B).card = ∑ _P ∈ irredSuppK B, 1 := by simp
    _ ≤ ∑ P ∈ irredSuppK B, P.natDegree :=
        Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
    _ ≤ B.natDegree := hdeg

/-- Degree upper bound `(badShiftPolyK h).natDegree ≤ (L² + L³) * m` whenever all split parts have
degree `≤ m`. -/
theorem badShiftPolyK_natDegree_le_of_deg_le {L m : ℕ} {h : Fin L → K[X]}
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m) :
    (badShiftPolyK h).natDegree ≤ (L ^ 2 + L ^ 3) * m := by
  have hmon1 : ∀ p ∈ (fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2),
      (Polynomial.C (p.1 + p.2).leadingCoeff⁻¹ * (p.1 + p.2)).Monic := fun p hp =>
    monicizePolyK_monic (fun h0 => (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  have hmon2 : ∀ v ∈ fibreShiftsK h, ∀ p ∈ (uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2),
      (Polynomial.C (p.1 + p.2).leadingCoeff⁻¹ * (p.1 + p.2)).Monic := fun _ _ p hp =>
    monicizePolyK_monic (fun h0 => (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  have hv_deg : ∀ v ∈ fibreShiftsK h, v.natDegree ≤ m := fun v hv => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2
  have hu_deg : ∀ v, ∀ u ∈ uShiftsAtK h v, u.natDegree ≤ m := fun v u hu => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1
  unfold badShiftPolyK
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (∏ p ∈ (fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2),
      Polynomial.C (p.1 + p.2).leadingCoeff⁻¹ * (p.1 + p.2)).natDegree ≤ L ^ 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon1]
    calc _ ≤ ∑ _p ∈ (fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2), m :=
          Finset.sum_le_sum (fun p hp => by
            have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_add_le _ _).trans (max_le (hv_deg _ hpm.1) (hv_deg _ hpm.2))))
      _ = ((fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2)).card * m := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (fibreShiftsK h ×ˢ fibreShiftsK h).card * m :=
          Nat.mul_le_mul_right m (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ L ^ 2 * m := by
          rw [Finset.card_product, sq]
          exact Nat.mul_le_mul_right m (Nat.mul_le_mul (fibreShiftsK_card_le h) (fibreShiftsK_card_le h))
  have h2 : (∏ v ∈ fibreShiftsK h,
      ∏ p ∈ (uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2),
        Polynomial.C (p.1 + p.2).leadingCoeff⁻¹ * (p.1 + p.2)).natDegree ≤ L ^ 3 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun v hv => Polynomial.monic_prod_of_monic _ _ (hmon2 v hv))]
    calc _ ≤ ∑ _v ∈ fibreShiftsK h, L ^ 2 * m := Finset.sum_le_sum (fun v hv => by
          rw [Polynomial.natDegree_prod_of_monic _ _ (hmon2 v hv)]
          calc _ ≤ ∑ _p ∈ (uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2), m :=
                Finset.sum_le_sum (fun p hp => by
                  have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                  exact (Polynomial.natDegree_C_mul_le _ _).trans
                    ((Polynomial.natDegree_add_le _ _).trans (max_le (hu_deg v _ hpm.1) (hu_deg v _ hpm.2))))
            _ = ((uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2)).card * m := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (uShiftsAtK h v ×ˢ uShiftsAtK h v).card * m :=
                Nat.mul_le_mul_right m (Finset.card_le_card (Finset.filter_subset _ _))
            _ ≤ L ^ 2 * m := by
                rw [Finset.card_product, sq]
                exact Nat.mul_le_mul_right m (Nat.mul_le_mul (uShiftsAtK_card_le h v) (uShiftsAtK_card_le h v)))
      _ = (fibreShiftsK h).card * (L ^ 2 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * (L ^ 2 * m) := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
      _ = L ^ 3 * m := by ring
  calc _ ≤ L ^ 2 * m + L ^ 3 * m := add_le_add h1 h2
    _ = (L ^ 2 + L ^ 3) * m := by ring

/-- Degree upper bound `(tdualBadShiftPolyK h).natDegree ≤ (L² + L³) * m` whenever all split parts
have degree `≤ m`. -/
theorem tdualBadShiftPolyK_natDegree_le_of_deg_le {L m : ℕ} {h : Fin L → K[X]}
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m) :
    (tdualBadShiftPolyK h).natDegree ≤ (L ^ 2 + L ^ 3) * m := by
  have hmon1 : ∀ p ∈ (uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2),
      (monicizePolyK (p.1 + p.2)).Monic := fun p hp =>
    monicizePolyK_monic (fun h0 => (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  have hmon2 : ∀ u ∈ uShiftsK h, ∀ p ∈ (vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2),
      (monicizePolyK (p.1 + p.2)).Monic := fun _ _ p hp =>
    monicizePolyK_monic (fun h0 => (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  have hu_deg : ∀ u ∈ uShiftsK h, u.natDegree ≤ m := fun u hu => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1
  have hv_deg : ∀ u, ∀ v ∈ vShiftsAtK h u, v.natDegree ≤ m := fun u v hv => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2
  unfold tdualBadShiftPolyK
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (∏ p ∈ (uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2),
      monicizePolyK (p.1 + p.2)).natDegree ≤ L ^ 2 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon1]
    calc _ ≤ ∑ _p ∈ (uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2), m :=
          Finset.sum_le_sum (fun p hp => by
            have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            exact (Polynomial.natDegree_C_mul_le _ _).trans
              ((Polynomial.natDegree_add_le _ _).trans (max_le (hu_deg _ hpm.1) (hu_deg _ hpm.2))))
      _ = ((uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2)).card * m := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (uShiftsK h ×ˢ uShiftsK h).card * m :=
          Nat.mul_le_mul_right m (Finset.card_le_card (Finset.filter_subset _ _))
      _ ≤ L ^ 2 * m := by
          rw [Finset.card_product, sq]
          exact Nat.mul_le_mul_right m (Nat.mul_le_mul (uShiftsK_card_le h) (uShiftsK_card_le h))
  have h2 : (∏ u ∈ uShiftsK h,
      ∏ p ∈ (vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2),
        monicizePolyK (p.1 + p.2)).natDegree ≤ L ^ 3 * m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun u hu => Polynomial.monic_prod_of_monic _ _ (hmon2 u hu))]
    calc _ ≤ ∑ _u ∈ uShiftsK h, L ^ 2 * m := Finset.sum_le_sum (fun u hu => by
          rw [Polynomial.natDegree_prod_of_monic _ _ (hmon2 u hu)]
          calc _ ≤ ∑ _p ∈ (vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2), m :=
                Finset.sum_le_sum (fun p hp => by
                  have hpm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                  exact (Polynomial.natDegree_C_mul_le _ _).trans
                    ((Polynomial.natDegree_add_le _ _).trans (max_le (hv_deg u _ hpm.1) (hv_deg u _ hpm.2))))
            _ = ((vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2)).card * m := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (vShiftsAtK h u ×ˢ vShiftsAtK h u).card * m :=
                Nat.mul_le_mul_right m (Finset.card_le_card (Finset.filter_subset _ _))
            _ ≤ L ^ 2 * m := by
                rw [Finset.card_product, sq]
                exact Nat.mul_le_mul_right m (Nat.mul_le_mul (vShiftsAtK_card_le h u) (vShiftsAtK_card_le h u)))
      _ = (uShiftsK h).card * (L ^ 2 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * (L ^ 2 * m) := Nat.mul_le_mul_right _ (uShiftsK_card_le h)
      _ = L ^ 3 * m := by ring
  calc _ ≤ L ^ 2 * m + L ^ 3 * m := add_le_add h1 h2
    _ = (L ^ 2 + L ^ 3) * m := by ring

/-- Step-1 large bad-shift prime collision predicate: some `F₁ + v` is divisible by a prime
`P ∣ badShiftPolyK h` of degree `> j₁`. -/
def HasLargeBadShiftPrimeStep1K {L : ℕ} (h : Fin L → K[X]) (j₁ : ℕ) (F₁ : K[X]) : Prop :=
  ∃ v ∈ fibreShiftsK h, ∃ P ∈ irredSuppK (F₁ + v), j₁ < P.natDegree ∧ P ∣ badShiftPolyK h

/-- Step-2 large bad-shift prime collision predicate: some `F₀ + u` is divisible by a prime
`P ∣ tdualBadShiftPolyK h` of degree `> j₂`. -/
def HasLargeBadShiftPrimeStep2K {L : ℕ} (h : Fin L → K[X]) (j₂ : ℕ) (F₀ : K[X]) : Prop :=
  ∃ u ∈ uShiftsK h, ∃ P ∈ irredSuppK (F₀ + u), j₂ < P.natDegree ∧ P ∣ tdualBadShiftPolyK h

/-- Exact shift-uniform density bound for large divisors of a monic polynomial `B` on `MonicDegK K d`. -/
theorem density_exists_large_dvd_monic {d j₀ : ℕ} {U : Finset K[X]} {B : K[X]}
    (hBm : B.Monic) (hUdeg : ∀ v ∈ U, v.natDegree < d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card : ℝ) /
      (qK K : ℝ) ^ d ≤
      (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set S_P := (irredSuppK B).filter (fun P => j₀ < P.natDegree ∧ P.natDegree ≤ d)
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B) ⊆
      U.biUnion (fun v => S_P.biUnion (fun P =>
        (Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v))) := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨v, hv, P, hPm, hPj, hPB⟩ := hM
    have hMvd : (M.1 + v).natDegree = d := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hUdeg v hv), M.2.2]
    have hMv_ne : M.1 + v ≠ 0 := by
      have hd1 : 1 ≤ d := by have := hUdeg v hv; omega
      intro h0; rw [h0, Polynomial.natDegree_zero] at hMvd; omega
    have hP_dvd : P ∣ M.1 + v := ((mem_irredSuppK_iff hMv_ne).mp hPm).2.2
    have hPd_le : P.natDegree ≤ d := hMvd ▸ Polynomial.natDegree_le_of_dvd hP_dvd hMv_ne
    have hP_in_B : P ∈ irredSuppK B := (mem_irredSuppK_iff hBm.ne_zero).mpr
      ⟨monic_of_mem_irredSuppK hPm, irreducible_of_mem_irredSuppK hPm, hPB⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr
      ⟨P, Finset.mem_filter.mpr ⟨hP_in_B, hPj, hPd_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hP_dvd⟩⟩⟩
  have hcard_one : ∀ v ∈ U, ∀ P ∈ S_P,
      (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ) / (qK K : ℝ) ^ d ≤
        (qK K : ℝ) ^ (-(j₀ : ℤ)) := fun v hv P hP => by
    have hPf := Finset.mem_filter.mp hP
    have hPm := monic_of_mem_irredSuppK hPf.1
    set e := monicDegShiftEquivK (hUdeg v hv)
    have hbij : ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card =
        (dvdFinsetK K d P).card := by
      refine Finset.card_bij (fun M _ => e M)
        (fun M hM => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hM).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun M hM => ⟨e.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
          exact heq.symm ▸ (Finset.mem_filter.mp hM).2⟩, e.apply_symm_apply M⟩)
    rw [hbij, card_monicDegK_dvd d hPm, ite_eq_left hPf.2.2]
    have hdiv : ((qK K ^ (d - P.natDegree) : ℕ) : ℝ) / (qK K : ℝ) ^ d = (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
      push_cast; rw [_root_.zpow_neg, zpow_natCast]
      have hqd : (qK K : ℝ) ^ d = (qK K : ℝ) ^ (d - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
        rw [← pow_add, Nat.sub_add_cancel hPf.2.2]
      rw [hqd]; field_simp [hqpos.ne']
    rw [hdiv, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPf.2.1))
  have hnat : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card ≤
      ∑ v ∈ U, ∑ P ∈ S_P, ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card :=
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
  have hSP_card : S_P.card ≤ B.natDegree :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_irredSuppK_le_natDegree_of_monic hBm)
  calc _ ≤ ((∑ v ∈ U, ∑ P ∈ S_P,
            (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ))) / (qK K : ℝ) ^ d := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ v ∈ U, ∑ P ∈ S_P,
          (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ) / (qK K : ℝ) ^ d := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_div _ _ _)
    _ ≤ ∑ _v ∈ U, ∑ _P ∈ S_P, (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
        Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun P hP => hcard_one v hv P hP))
    _ = (U.card : ℝ) * (S_P.card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hSP_card) (Nat.cast_nonneg _)) (by positivity)

/-- Exact shift-uniform density bound for large divisors of a monic polynomial `B` on `degreeLT K D`. -/
theorem density_exists_large_dvd_degreeLT {D j₀ : ℕ} {U : Finset K[X]} {B : K[X]}
    (hBm : B.Monic) (hUdeg : ∀ v ∈ U, v.natDegree < D) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => ∃ v ∈ U, ∃ P ∈ irredSuppK (F.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set S_P := (irredSuppK B).filter (fun P => j₀ < P.natDegree ∧ P.natDegree ≤ D)
  have hcov : (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => ∃ v ∈ U, ∃ P ∈ irredSuppK (F.1 + v), j₀ < P.natDegree ∧ P ∣ B) ⊆
      U.biUnion (fun v => S_P.biUnion (fun P =>
        (Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v))) := by
    intro F hF
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hF
    obtain ⟨v, hv, P, hPm, hPj, hPB⟩ := hF
    have hFv_ne : F.1 + v ≠ 0 := by
      intro h0; rw [h0] at hPm; simp [irredSuppK] at hPm
    have hFv_mem : F.1 + v ∈ Polynomial.degreeLT K D :=
      Submodule.add_mem _ F.2 (mem_degreeLTK_of_natDegree_lt (hUdeg v hv))
    have hP_dvd : P ∣ F.1 + v := ((mem_irredSuppK_iff hFv_ne).mp hPm).2.2
    have hPd_le : P.natDegree ≤ D :=
      (Polynomial.natDegree_le_of_dvd hP_dvd hFv_ne).trans (le_of_lt (natDegree_lt_of_mem_degreeLTK hFv_mem hFv_ne))
    have hP_in_B : P ∈ irredSuppK B := (mem_irredSuppK_iff hBm.ne_zero).mpr
      ⟨monic_of_mem_irredSuppK hPm, irreducible_of_mem_irredSuppK hPm, hPB⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr
      ⟨P, Finset.mem_filter.mpr ⟨hP_in_B, hPj, hPd_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hP_dvd⟩⟩⟩
  have hcard_one : ∀ v ∈ U, ∀ P ∈ S_P,
      (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v)).card : ℝ) / (qK K : ℝ) ^ D ≤
        (qK K : ℝ) ^ (-(j₀ : ℤ)) := fun v _ P hP => by
    have hPf := Finset.mem_filter.mp hP
    have hPm := monic_of_mem_irredSuppK hPf.1
    rw [card_degreeLTK_dvd_shift hPm hPf.2.2 v]
    have hdiv : ((qK K ^ (D - P.natDegree) : ℕ) : ℝ) / (qK K : ℝ) ^ D = (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
      push_cast; rw [_root_.zpow_neg, zpow_natCast]
      have hqd : (qK K : ℝ) ^ D = (qK K : ℝ) ^ (D - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
        rw [← pow_add, Nat.sub_add_cancel hPf.2.2]
      rw [hqd]; field_simp [hqpos.ne']
    rw [hdiv, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPf.2.1))
  have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => ∃ v ∈ U, ∃ P ∈ irredSuppK (F.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card ≤
      ∑ v ∈ U, ∑ P ∈ S_P, ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v)).card :=
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
  have hSP_card : S_P.card ≤ B.natDegree :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_irredSuppK_le_natDegree_of_monic hBm)
  calc _ ≤ ((∑ v ∈ U, ∑ P ∈ S_P,
            (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v)).card : ℝ))) / (qK K : ℝ) ^ D := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ v ∈ U, ∑ P ∈ S_P,
          (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P ∣ F.1 + v)).card : ℝ) / (qK K : ℝ) ^ D := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_div _ _ _)
    _ ≤ ∑ _v ∈ U, ∑ _P ∈ S_P, (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
        Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun P hP => hcard_one v hv P hP))
    _ = (U.card : ℝ) * (S_P.card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hSP_card) (Nat.cast_nonneg _)) (by positivity)

/-! ## §2. Shift-Uniform Bad Row & Column Predicates and Exact Density Bounds -/

/-- Shift-by-shift bad predicate on `degreeLT K D` (degree drop OR bad sqfull/smooth/prime bands
for `F + v`), requiring ONLY `v.natDegree < D`. -/
def isBadShiftsDegLTK (U : Finset K[X]) (D κ₀ j₀ hstar D₀ aTop bTop aMid bMid : ℕ) (F : K[X]) : Prop :=
  ∃ v ∈ U,
    (F + v = 0 ∨ (F + v).natDegree < D - κ₀) ∨
    (hstar < (sqfullPartK (F + v)).natDegree ∨
     D₀ < (j0SmoothSqfK j₀ (F + v)).natDegree ∨
     (∃ P ∈ irredSuppK (F + v), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop) ∨
     (∃ P ∈ irredSuppK (F + v), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid))

/-- Exact density bound for `isBadShiftsDegLTK` via translation bijection `F ↦ F + v` on `degreeLT K D`,
valid for **all** shifts `v ∈ U` with `v.natDegree < D` (no `v.natDegree < D - κ₀` needed!). -/
theorem density_isBadShiftsDegLTK {D κ₀ j₀ hstar D₀ aTop bTop aMid bMid : ℕ}
    {U : Finset K[X]} (hκ : κ₀ < D) (hUdeg : ∀ v ∈ U, v.natDegree < D)
    (haTop : 1 ≤ aTop) (haMid : 1 ≤ aMid) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
    (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
        (fun F => isBadShiftsDegLTK U D κ₀ j₀ hstar D₀ aTop bTop aMid bMid F.1)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (U.card : ℝ) *
        ((qK K : ℝ) ^ (-(κ₀ : ℤ)) +
         (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K D) := fintypeDegreeLTK K D
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  let P0 : K[X] → Prop := fun G =>
    (G = 0 ∨ G.natDegree < D - κ₀) ∨
    isBadPolyBandsK ({0} : Finset K[X]) j₀ hstar D₀ aTop bTop aMid bMid G
  have hP0_iff : ∀ G : K[X],
      ((G = 0 ∨ G.natDegree < D - κ₀) ∨
       (hstar < (sqfullPartK G).natDegree ∨ D₀ < (j0SmoothSqfK j₀ G).natDegree ∨
        (∃ P ∈ irredSuppK G, aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop) ∨
        (∃ P ∈ irredSuppK G, aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid))) ↔ P0 G := fun G => by
    simp [P0, isBadPolyBandsK]
  have hbase : (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card : ℝ) /
      (qK K : ℝ) ^ D ≤
      (qK K : ℝ) ^ (-(κ₀ : ℤ)) +
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
      ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
      ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ) := by
    have h0 := density_degDrop_or_isBadPolyBandsK_degreeLT (K := K) (D := D) (κ₀ := κ₀)
      (j₀ := j₀) (hstar := hstar) (D₀ := D₀) (aTop := aTop) (bTop := bTop) (aMid := aMid) (bMid := bMid)
      (U := ({0} : Finset K[X])) (le_of_lt hκ)
      (fun v hv => by rw [Finset.mem_singleton.mp hv, Polynomial.natDegree_zero]; omega)
      haTop haMid hα0
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h0
    linarith
  have hshift_card : ∀ v ∈ U,
      ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P0 (F.1 + v))).card =
        ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card := fun v hv => by
    let v_el : Polynomial.degreeLT K D := ⟨v, mem_degreeLTK_of_natDegree_lt (hUdeg v hv)⟩
    refine Finset.card_bij (fun F _ => F + v_el)
      (fun F hF => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2⟩)
      (fun F₁ _ F₂ _ h => add_right_cancel h)
      (fun G hG => ⟨G + v_el, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change P0 ((G.1 + v) + v)
        rw [add_assoc, add_self_polyK, add_zero]
        exact (Finset.mem_filter.mp hG).2⟩, Subtype.ext (by
        change (G.1 + v) + v = G.1; rw [add_assoc, add_self_polyK, add_zero])⟩)
  have hcov : (Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => isBadShiftsDegLTK U D κ₀ j₀ hstar D₀ aTop bTop aMid bMid F.1) ⊆
      U.biUnion (fun v => (Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P0 (F.1 + v))) := by
    intro F hF
    obtain ⟨v, hv, hbad⟩ := (Finset.mem_filter.mp hF).2
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ F, (hP0_iff _).mp hbad⟩⟩
  have hcard_le : ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter
      (fun F => isBadShiftsDegLTK U D κ₀ j₀ hstar D₀ aTop bTop aMid bMid F.1)).card ≤
      U.card * ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card := by
    calc _ ≤ ∑ v ∈ U, ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun F => P0 (F.1 + v))).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ = ∑ _v ∈ U, ((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card :=
          Finset.sum_congr rfl hshift_card
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  calc _ ≤ ((U.card : ℝ) * (((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card : ℝ)) /
            (qK K : ℝ) ^ D := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard_le
    _ = (U.card : ℝ) * ((((Finset.univ : Finset (Polynomial.degreeLT K D)).filter (fun G => P0 G.1)).card : ℝ) /
          (qK K : ℝ) ^ D) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg _)

/-- Shift-uniform bad row predicate for odd `n = 2m + 1` on `MonicDegK K m`. -/
def isBadRowOddUnifK {L : ℕ} (h : Fin L → K[X]) (m j₁ K_gap hstar D₀ : ℕ) (F₁ : K[X]) : Prop :=
  isBadRowOddK h m j₁ K_gap hstar D₀ F₁ ∨ HasLargeBadShiftPrimeStep1K h j₁ F₁

/-- Shift-uniform bad row predicate for even `n = 2m` on `Polynomial.degreeLT K m`. -/
def isBadRowEvenUnifK {L : ℕ} (h : Fin L → K[X]) (m κ₀ j₁ K_gap hstar D₀ : ℕ) (F₁ : K[X]) : Prop :=
  isBadShiftsDegLTK (fibreShiftsK h) m κ₀ j₁ hstar D₀
    (m - (2 * κ₀ + K_gap)) m ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) F₁ ∨
  HasLargeBadShiftPrimeStep1K h j₁ F₁

/-- Shift-uniform bad column predicate for even `n = 2m` on `MonicDegK K m`. -/
def isBadColEvenUnifK {L : ℕ} (h : Fin L → K[X]) (m j₂ K_gap hstar D₀ : ℕ) (F₀ : K[X]) : Prop :=
  isBadColEvenK h m j₂ K_gap hstar D₀ F₀ ∨ HasLargeBadShiftPrimeStep2K h j₂ F₀

/-- Shift-uniform bad column predicate for odd `n = 2m + 1` on `Polynomial.degreeLT K (m + 1)`. -/
def isBadColOddUnifK {L : ℕ} (h : Fin L → K[X]) (m κ₀ j₂ K_gap hstar D₀ : ℕ) (F₀ : K[X]) : Prop :=
  isBadShiftsDegLTK (uShiftsK h) (m + 1) κ₀ j₂ hstar D₀
    (m - (2 * κ₀ + K_gap)) (m + 1) ((m - (2 * κ₀ + K_gap)) / 2) ((m + 1) / 2) F₀ ∨
  HasLargeBadShiftPrimeStep2K h j₂ F₀

private theorem filter_or_card_le_30b {α : Type*} [DecidableEq α] (s : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q] :
    (s.filter (fun x => P x ∨ Q x)).card ≤ (s.filter P).card + (s.filter Q).card := by
  have hsub : s.filter (fun x => P x ∨ Q x) ⊆ s.filter P ∪ s.filter Q := by
    intro x hx
    obtain ⟨hxs, hp | hq⟩ := Finset.mem_filter.mp hx
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxs, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxs, hq⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-! ## §3. Step 1 Shift-Uniform CRT Splits & Good-Row `O(1 / m^3)` Bounds -/

omit [Fintype K] [CharP K 2] in
private theorem list_prod_monic_30b {Bs : List K[X]} (hBs : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih => exact (hBs B List.mem_cons_self).mul (ih (fun Q hQ => hBs Q (List.mem_cons_of_mem B hQ)))

omit [Fintype K] [CharP K 2] in
private theorem list_prod_isCoprime_30b {Bs : List K[X]} {M : K[X]}
    (hBs : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih =>
    rw [List.prod_cons]
    exact (hBs B List.mem_cons_self).mul_left (ih (fun Q hQ => hBs Q (List.mem_cons_of_mem B hQ)))

private theorem abs_finset_prod_le_one_int_30b {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

omit [Fintype K] [CharP K 2] in
private theorem prime_dvd_finset_prod_30b {ι : Type*} {s : Finset ι} {f : ι → K[X]} {P : K[X]}
    (hP : Prime P) (hdvd : P ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, P ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hP.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hP.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hPi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hPi⟩

private theorem sum_biUnion_nat_le_30b {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

omit [Fintype K] [CharP K 2] in
private theorem modByMonic_eq_of_dvd_sub_30b {P a b : K[X]} (hPm : P.Monic) (hdvd : P ∣ a - b) :
    a %ₘ P = b %ₘ P := by
  rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hPm]
  exact hdvd

private theorem chiProdK_mul_30b (Mof : K[X] → K[X]) (Uof : K[X] → Finset K[X])
    {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK Mof Uof (A * B) x = chiProdK Mof Uof A x * chiProdK Mof Uof B x := by
  unfold chiProdK
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSuppK hPA; have hPm := monic_of_mem_irredSuppK hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPr hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos hPm hPr hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (mul_ne_zero hA hB),
      mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨hPm, hPirr, h1⟩
      · exact Or.inr ⟨hPm, hPirr, h2⟩
    · rintro (⟨hPm, hPirr, h1⟩ | ⟨hPm, hPirr, h2⟩)
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

private theorem chiProdK_list_prod_30b (Mof : K[X] → K[X]) (Uof : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK Mof Uof Bs.prod x = (Bs.map (fun B => chiProdK Mof Uof B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK]
    have h1 : irredSuppK (1 : K[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_30b (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_30b (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_mul_30b Mof Uof hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

private theorem chiProdK_tdual_mul_30b (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK_tdual compγ compIsTdiv compCaff compM compU (A * B) x =
      chiProdK_tdual compγ compIsTdiv compCaff compM compU A x *
      chiProdK_tdual compγ compIsTdiv compCaff compM compU B x := by
  unfold chiProdK_tdual
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSuppK hPA; have hPm := monic_of_mem_irredSuppK hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPr hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos hPm hPr hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (mul_ne_zero hA hB),
      mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨hPm, hPirr, h1⟩
      · exact Or.inr ⟨hPm, hPirr, h2⟩
    · rintro (⟨hPm, hPirr, h1⟩ | ⟨hPm, hPirr, h2⟩)
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

private theorem chiProdK_tdual_list_prod_30b (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK_tdual compγ compIsTdiv compCaff compM compU Bs.prod x =
      (Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK_tdual]
    have h1 : irredSuppK (1 : K[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_30b (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_30b (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_tdual_mul_30b _ _ _ _ _ hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

/-! ### §3a. Step 1 Odd (`n = 2m + 1`): Shift-Uniform CRT Split Without `badShiftPolyK ∣ R` -/

/-- Shift-uniform admissible split for Step 1 Odd: replaces global `badShiftPolyK h ∣ R` by the
fibre-local condition `P ∈ irredSuppK (sqfreePartK (F₁ + v)) → P ∣ badShiftPolyK h → P ∣ R`. -/
structure UnifStep1OddSplitK {L : ℕ} (h : Fin L → K[X]) (F₁ : K[X]) (m_box j₀ : ℕ) where
  R : K[X]
  Bs : List K[X]
  Qstar : K[X]
  hRm : R.Monic
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (F₁ + v)),
    P ∣ badShiftPolyK h → P ∣ R
  hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v) ∣ R
  hBs_mon : ∀ B ∈ Bs, B.Monic
  hBs_pw : Bs.Pairwise IsCoprime
  hBsR : ∀ B ∈ Bs, IsCoprime B R
  hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar
  hBs_deg : ∀ B ∈ Bs, B.natDegree + j₀ ≤ m_box
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQR : IsCoprime Qstar R
  hQdeg_ge : (m_box + 1) / 2 ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < m_box
  hQdeg1 : 1 ≤ Qstar.natDegree
  hQ_large : ∀ P ∈ irredSuppK Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ irredSuppK B, j₀ < P.natDegree
  hcover : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (F₁ + v)),
    P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
    ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))

/-- Abstract numeric VdC RHS for `UnifStep1OddSplitK`. -/
noncomputable def unifStep1OddVdCRhsK {L : ℕ} {h : Fin L → K[X]} {F₁ : K[X]} {m_box j₀ : ℕ}
    (S : UnifStep1OddSplitK h F₁ m_box j₀) : ℝ :=
  let t := S.Bs.length
  let k := 3 * t + 1
  let ω := (irredSuppK S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ irredSuppK (S.Bs[r.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))
  let diagT := (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (qK K : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

private noncomputable def unifMultiFibreRK {L : ℕ} (h : Fin L → K[X]) (F₁ R : K[X])
    (x : K[X] × K[X]) : ℤ :=
  ∏ v ∈ fibreShiftsK h,
    (∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁ + v) u x) *
    (∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P ∣ R),
      chiMultiPK (F₁ + v) (uShiftsAtK h v) P x)

private theorem abs_unifMultiFibreRK_le_one {L : ℕ} (h : Fin L → K[X]) (F₁ R : K[X])
    (x : K[X] × K[X]) : |unifMultiFibreRK h F₁ R x| ≤ 1 := by
  unfold unifMultiFibreRK
  refine abs_finset_prod_le_one_int_30b (fibreShiftsK h) _ (fun v _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiMultiPK_le_one _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem unifMultiFibreRK_periodic {L : ℕ} {h : Fin L → K[X]} {F₁ R : K[X]}
    (hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v) ∣ R)
    (x δ : K[X] × K[X]) (h1 : R ∣ δ.1) (h2 : R ∣ δ.2) :
    unifMultiFibreRK h F₁ R (x + δ) = unifMultiFibreRK h F₁ R x := by
  have hsub1 : (x + δ).1 - x.1 = δ.1 := add_sub_cancel_left x.1 δ.1
  have hsub2 : (x + δ).2 - x.2 = δ.2 := add_sub_cancel_left x.2 δ.2
  unfold unifMultiFibreRK; refine Finset.prod_congr rfl (fun v hv => congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl (fun u _ => chiSingleHcanK_periodic (hsqfR v hv) x δ h1 h2)
  · refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPR := (Finset.mem_filter.mp hP).2
    have hPmon := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    rw [chiMultiPK_modByMonic _ _ hPmon, chiMultiPK_modByMonic _ _ hPmon x]
    exact congrArg (chiMultiPK (F₁ + v) (uShiftsAtK h v) P) (Prod.ext
      (modByMonic_eq_of_dvd_sub_30b hPmon (hsub1.symm ▸ dvd_trans hPR h1))
      (modByMonic_eq_of_dvd_sub_30b hPmon (hsub2.symm ▸ dvd_trans hPR h2)))

/-- Shift-uniform Step-1 Odd phase-twisted sub-box VdC bound via `Part30a.prop_multifibre_vdc_twisted_Fq`. -/
theorem odd_unif_twisted_avg_le_vdc {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hm : 1 ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m)
    {F₁ : MonicDegK K m}
    (S : UnifStep1OddSplitK h F₁.1 (m + 1) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤ unifStep1OddVdCRhsK S := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hM_pos : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := (hdeg i).2
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hd : (F₁.1 + split1K (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]
    exact ⟨F₁.2.1.add_of_left hlt, by omega, hd⟩
  set α := (m + 1 + 1) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
  have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R := (list_prod_isCoprime_30b S.hBsR).mul_left S.hQR
  have hPnb_of_mem : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ badShiftPolyK h) := by
    intro P hP hd
    obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
    have hPpr := prime_of_mem_irredSuppK hP
    have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
    exact hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd (S.hbadR v hv P hPmem hd))
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPolyK h) → ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h,
      P ∣ F₁.1 + v₁ → P ∣ F₁.1 + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
      calc v₁ + v₂ = (F₁.1 + F₁.1) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
        _ = _ := by ring
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hne))
  let vOf : K[X] → K[X] := fun P =>
    if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁.1 + v))
    then Classical.choose hex else 0
  let Mof : K[X] → K[X] := fun P => F₁.1 + vOf P
  let Uof : K[X] → Finset K[X] := fun P => uShiftsAtK h (vOf P)
  have hdisj : ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h, v₁ ≠ v₂ →
      Disjoint ((irredSuppK (sqfreePartK (F₁.1 + v₁))).filter (fun P => ¬ (P ∣ S.R)))
               ((irredSuppK (sqfreePartK (F₁.1 + v₂))).filter (fun P => ¬ (P ∣ S.R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hP1 := Finset.mem_filter.mp h1; have hP2 := Finset.mem_filter.mp h2
    have hPpr := prime_of_mem_irredSuppK hP1.1; have hPmon := monic_of_mem_irredSuppK hP1.1
    have hd1 : P ∣ F₁.1 + v₁ := (dvd_iff_multK_pos hPmon hPpr (hM_pos v₁ hv₁).1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP1.1).1)
    have hd2 : P ∣ F₁.1 + v₂ := (dvd_iff_multK_pos hPmon hPpr (hM_pos v₂ hv₂).1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP2.1).1)
    exact hne (hv_uniq P (fun hdb => hP1.2 (S.hbadR v₁ hv₁ P hP1.1 hdb)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShiftsK h).biUnion (fun v =>
      (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => ¬ (P ∣ S.R))) =
      irredSuppK (S.Bs.prod * S.Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hdvd : P ∣ S.Bs.prod * S.Qstar := by
        rcases S.hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
    · intro hP; obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShiftsK h, ∀ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter
      (fun P => ¬ (P ∣ S.R)), vOf P = v := by
    intro v hv P hP; have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁.1 + w)) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    rw [show vOf P = Classical.choose hex by dsimp only [vOf]; rw [dite_eq_left hex]]
    have hPpr := prime_of_mem_irredSuppK hm.1; have hPmon := monic_of_mem_irredSuppK hm.1
    exact hv_uniq P (fun hdb => hm.2 (S.hbadR v hv P hm.1 hdb)) (Classical.choose hex) hspec.1 v hv
      ((dvd_iff_multK_pos hPmon hPpr (hM_pos _ hspec.1).1.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hspec.2).1))
      ((dvd_iff_multK_pos hPmon hPpr (hM_pos v hv).1.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hm.1).1))
  have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
      P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ (Uof P).Nonempty ∧ (Uof P).card ≤ L ∧
      (∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) := by
    intro P hP
    have hex := S.hsub P hP
    have hspec : vOf P ∈ fibreShiftsK h ∧ P ∈ irredSuppK (sqfreePartK (F₁.1 + vOf P)) := by
      dsimp only [vOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
    have hM0 := (hM_pos (vOf P) hspec.1).1.ne_zero
    have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
    refine ⟨(dvd_iff_multK_pos hPmon hPpr hM0).mpr (multK_pos_of_mem_irredSuppK hmem.1),
      fun hsq => by
        have hm1 : multK (Mof P) P = 1 := hmem.2
        have hm2 : 2 ≤ multK (Mof P) P := (pow_dvd_iff_multK_le hPmon hPpr hM0 2).mp hsq
        omega,
      Finset.card_pos.mp (uShiftsAtK_card_pos hspec.1), uShiftsAtK_card_le h (vOf P),
      fun u₁ hu₁ u₂ hu₂ hne hd =>
        hPnb_of_mem P hP (dvd_trans hd (dvd_badShiftPolyK_of_ne_uShift hspec.1 hu₁ hu₂ hne))⟩
  let ε : ℤ := ∏ v ∈ fibreShiftsK h, ∏ _u ∈ uShiftsAtK h v, oddInfSignK K m
  have hε1 : |ε| = 1 := by
    unfold ε; rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun v _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun _ _ => abs_oddInfSignK m))
  have hpt : ∀ x ∈ subBoxK α β 0,
      (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) =
        ε * unifMultiFibreRK h F₁.1 S.R x *
          (∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x) * chiProdK Mof Uof S.Qstar x := by
    intro x hx
    have hfx_mem : frobNormMapK x ∈ Polynomial.degreeLT K (m + 1) := by
      have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at hm'
    have hsingle : ∀ v ∈ fibreShiftsK h, ∀ u ∈ uShiftsAtK h v,
        muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2) =
          oddInfSignK K m * chiSingleHcanK (F₁.1 + v) u x *
            ∏ P ∈ irredSuppK (sqfreePartK (F₁.1 + v)), chiMultiPK (F₁.1 + v) {u} P x := by
      intro v hv u hu
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      have hud : (split0K (h i)).natDegree ≤ m := (hdeg i).1
      have hle_m : (frobNormMapK x + split0K (h i)).natDegree ≤ m := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ hud)
        by_cases h0 : frobNormMapK x = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have := natDegree_lt_of_mem_degreeLTK hfx_mem h0; omega
      exact single_crt_split_of_sign_K (hM_pos v hv).1 _ _ (fun W hcop hW =>
        muK_frob_single_odd hm hle_m (hM_pos v hv).1 (hM_pos v hv).2.2 hcop hW)
    rw [prod_muK_eq_prod_fibres hinj]
    have hfib_eq : ∀ v ∈ fibreShiftsK h,
        (∏ u ∈ uShiftsAtK h v, muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2)) =
        (∏ _u ∈ uShiftsAtK h v, oddInfSignK K m) *
        ((∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁.1 + v) u x) *
         (∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P ∣ S.R),
            chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x)) *
        (∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => ¬ (P ∣ S.R)),
            chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x) := fun v hv => by
      rw [Finset.prod_congr rfl (fun u hu => hsingle v hv u hu), Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_comm,
        Finset.prod_congr rfl (fun P _ => prod_chiMultiPK_singleton (F₁.1 + v)
          (Finset.card_pos.mp (uShiftsAtK_card_pos hv)) P x),
        ← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (F₁.1 + v))) (fun P => P ∣ S.R)]
      simp only [mul_assoc]
    have hnonR : (∏ v ∈ fibreShiftsK h,
        ∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => ¬ (P ∣ S.R)),
          chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x) =
        (∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x) * chiProdK Mof Uof S.Qstar x := by
      have h1 : (∏ v ∈ fibreShiftsK h,
          ∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => ¬ (P ∣ S.R)),
            chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x) =
          chiProdK Mof Uof (S.Bs.prod * S.Qstar) x := by
        unfold chiProdK; rw [← hunion, Finset.prod_biUnion hdisj]
        exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
          dsimp only [Mof, Uof]; rw [hv_eq v hv P hP]))
      rw [h1, chiProdK_mul_30b Mof Uof hBpm.ne_zero S.hQmon.ne_zero
        (list_prod_isCoprime_30b S.hBsQ), chiProdK_list_prod_30b Mof Uof x S.hBs_mon S.hBs_pw]
      have hlist : (S.Bs.map (fun B => chiProdK Mof Uof B x)).prod =
          ∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x := by
        rw [← List.prod_ofFn]
        congr 1
        exact List.ext_getElem (by simp) (fun i _ _ => by simp)
      rw [hlist]
    rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR]
    have hε_def : (∏ v ∈ fibreShiftsK h, ∏ _u ∈ uShiftsAtK h v, oddInfSignK K m) = ε := rfl
    have hR_def : (∏ v ∈ fibreShiftsK h,
        ((∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁.1 + v) u x) *
         (∏ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P ∣ S.R),
            chiMultiPK (F₁.1 + v) (uShiftsAtK h v) P x))) = unifMultiFibreRK h F₁.1 S.R x := rfl
    rw [hε_def, hR_def]; ring
  let data : FibreSplitDataK K := {
    α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
    fR := unifMultiFibreRK h F₁.1 S.R, compM := Mof, compU := Uof,
    hRm := S.hRm, hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := abs_unifMultiFibreRK_le_one h F₁.1 S.R,
    hfR_inv := fun x t₁ t₂ => unifMultiFibreRK_periodic S.hsqfR x (S.R * t₁, S.R * t₂) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩,
    hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
    hQmon := S.hQmon, hQsqf := S.hQsqf,
    hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
    hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
    hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
    hQ_good := fun P hP => by
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
      exact ⟨h1, h2, S.hQ_large P hP, h3, h4, h5⟩,
    hB_U := fun r P hP => by
      have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩
      exact (hloc P hPmem).2.2.2.1 }
  let Ψ : (K[X] × K[X]) → ZMod 2 := fun x => Φ (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2)
  have hΨ : ANFDegreeLeK 2 Ψ := by
    have h1 := quad_step1_pullback_anf2 hΦ (1 : K) F₁.1
    simpa only [map_one, one_mul] using h1
  have hsum_eq : oddPhaseFibreSumK h m Φ F₁.1 = ε * subBoxTwistedSumK data Ψ := by
    have hbij : oddPhaseFibreSumK h m Φ F₁.1 =
        ∑ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) * signZ2 (Ψ x) := by
      unfold oddPhaseFibreSumK
      refine Finset.sum_bij (fun F₀ _ => splitPairK F₀.1)
        (fun F₀ _ => (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr
          (by rw [hαβ, frobNormMapK_splitPairK]; exact F₀.2))
        (fun a _ b _ heq => Subtype.ext (by rw [← frobNormMapK_splitPairK a.1, ← frobNormMapK_splitPairK b.1, heq]))
        (fun x hx => ⟨⟨frobNormMapK x, by have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this⟩,
          Finset.mem_univ _, splitPairK_frobNormMapK x⟩)
        (fun F₀ _ => by dsimp only [Ψ]; rw [frobNormMapK_splitPairK])
    rw [hbij]; unfold subBoxTwistedSumK; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [hpt x hx]; dsimp only [data]; ring
  have hvdc := prop_multifibre_vdc_twisted_Fq data hΨ
  have hmBox : data.mBox = m + 1 := hαβ
  have hpow_le : ((|subBoxTwistedSumK data Ψ| : ℝ) / (qK K : ℝ) ^ (m + 1)) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
    simpa [hmBox] using hvdc
  have hroot : (|subBoxTwistedSumK data Ψ| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
    have hle := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
    exact hle
  rw [hsum_eq, Int.cast_mul, abs_mul, show |(ε : ℝ)| = 1 by exact_mod_cast hε1, one_mul]
  refine hroot.trans_eq ?_
  unfold unifStep1OddVdCRhsK FibreSplitDataK.E_ind FibreSplitDataK.diagTerm FibreSplitDataK.divTerm
    FibreSplitDataK.stabTerm FibreSplitDataK.walshTerm FibreSplitDataK.maxBinInv
    FibreSplitDataK.omegaStar FibreSplitDataK.kSteps
  simp only [hmBox]; rfl

/-- Numeric arbitrary-power bound on `unifStep1OddVdCRhsK`. -/
theorem unifStep1OddVdCRhsK_le_of_params_pow {L t_max M_cnt A E_A m mBox j₀ K_gap : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {F₁ : K[X]}
    (S : UnifStep1OddSplitK h F₁ mBox j₀)
    (ht : S.Bs.length ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ M_cnt * m)
    (hωm : (irredSuppK S.Qstar).card ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    unifStep1OddVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set t := S.Bs.length; set k := 3 * t + 1; set r := mBox - S.Qstar.natDegree
  have hE_ind : (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    have hsum_le : (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ i : Fin t, ∑ _P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := S.hB_large _ (List.getElem_mem i.2) P hP
              rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin t, (irredSuppK (S.Bs[i.1])).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [k, t]; omega)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  have hmaxB_nn : (0 : ℝ) ≤ (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := by
    have aux : ∀ s : Finset (Fin t), (0 : ℝ) ≤ s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    exact aux Finset.univ
  have hmaxB_le : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd := S.hBs_deg _ (List.getElem_mem a.2)
        have hsub : (-(↑mBox - ↑(S.Bs[a.1]).natDegree : ℤ)) =
            -((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ) := by omega
        rw [hsub]
        have h1 : (qK K : ℝ) ^ (-((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑mBox - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by have := S.hQdeg_lt; dsimp only [r]; omega
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (t := t)
    (ω := (irredSuppK S.Qstar).card) (r := r) (Rdeg := S.R.natDegree)
    hL hM hm1 ht hE hωm (by have := S.hRdeg; omega)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _))))
    hmaxB_nn hE_ind hmaxB_le hj0 hRterm
  have hEq : unifStep1OddVdCRhsK S =
      ((2 : ℝ) ^ (k - 3) * (L : ℝ) *
        (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ (irredSuppK S.Qstar).card * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ k : ℕ) : ℝ)) := by unfold unifStep1OddVdCRhsK; dsimp only [t, k]; simp only [hQsub]
  have hE' : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    omega
  have hbr : ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ r ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      ((irredSuppK S.Qstar).card * j₀ ≤ mBox ∧ 48 ≤ mBox ∧ mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hbranch with h1 | ⟨h48, hr6, hW16, hq16⟩
    · exact Or.inl h1
    · exact Or.inr ⟨(card_irredSuppK_mul_le_natDegree S.hQmon S.hQ_large).trans (le_of_lt S.hQdeg_lt),
        h48, hr6, hW16, hq16⟩
  have hw := vdc_walsh_root_le_const_div_pow (K := K) (t_max := t_max) (L_eff := L)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (K_gap := K_gap)
    (t := t) (ω := (irredSuppK S.Qstar).card) (r := r) hL hm1 ht hE' hbr
  rw [hEq]
  calc _ ≤ vdcTailConst t_max L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max L / (m : ℝ) ^ A :=
        hsplit.trans (add_le_add le_rfl hw)
    _ = vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by unfold vdcPowConst; ring

/-- **Step 1 Odd Shift-Uniform Good-Row `O(1 / m^A)` Bound** (zero `badShiftPolyK` in `R`!). -/
theorem good_row_odd_unif_twisted_avg_le_pow {L A E_A m j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm48 : 48 ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : K_gap ≤ m + 1)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : L * hstar + L * D₀ ≤ (m + 1) / 6)
    (hpack_fit : (2 * L + 1) * j₁ ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : MonicDegK K m}
    (hgood : ¬ isBadRowOddUnifK h m j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadRowOddUnifK at hgood; push Not at hgood
  obtain ⟨hgood0, hnobad⟩ := hgood
  unfold isBadRowOddK isBadPolyBandsK at hgood0; push Not at hgood0
  unfold HasLargeBadShiftPrimeStep1K at hnobad; push Not at hnobad
  have hM_mon : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := (hdeg i).2
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar := fun v hv => (hgood0 v hv).1
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (F₁.1 + v)).natDegree ≤ D₀ := fun v hv => (hgood0 v hv).2.1
  set S_lp := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => j₁ < P.natDegree))
  set U_sm := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P.natDegree ≤ j₁))
  set R := (∏ v ∈ fibreShiftsK h, sqfullPartK (F₁.1 + v)) * (∏ P ∈ U_sm, P)
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ U_sm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_pr : ∀ P ∈ U_sm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hRmon : R.Monic :=
    (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)).mul
      (Polynomial.monic_prod_of_monic _ _ hU_mon)
  have hRdeg : R.natDegree ≤ L * hstar + L * D₀ := by
    have h1 : (∏ v ∈ fibreShiftsK h, sqfullPartK (F₁.1 + v)).natDegree ≤ L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _v ∈ fibreShiftsK h, hstar := Finset.sum_le_sum hsqf
        _ = (fibreShiftsK h).card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    have h2 : (∏ P ∈ U_sm, P).natDegree ≤ L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ hU_mon]
      calc ∑ P ∈ U_sm, P.natDegree
          ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P.natDegree ≤ j₁), P.natDegree :=
            sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
        _ ≤ ∑ _v ∈ fibreShiftsK h, D₀ := Finset.sum_le_sum (fun v hv => by
            have hdeg_sm : (j0SmoothSqfK j₁ (F₁.1 + v)).natDegree =
                ∑ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
              unfold j0SmoothSqfK
              exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
            rw [← hdeg_sm]; exact hsm v hv)
        _ = (fibreShiftsK h).card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * D₀ := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    exact Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
  have hcop_PR : ∀ P ∈ S_lp, IsCoprime P R := fun P hP => by
    obtain ⟨v₁, hv₁, hPm⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPsf, hPgt⟩ := Finset.mem_filter.mp hPm
    have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    rcases hPpr.dvd_or_dvd hd with hsq | hsm'
    · obtain ⟨v₂, hv₂, hPw⟩ := prime_dvd_finset_prod_30b hPpr hsq
      have hPw2 : P ^ 2 ∣ F₁.1 + v₂ := by
        unfold sqfullPartK at hPw
        obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hPw
        have hQf := Finset.mem_filter.mp hQm
        have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
          hPpr (prime_of_mem_irredSuppK hQf.1) (hPpr.dvd_of_dvd_pow hPQ)
        subst heq; exact (pow_dvd_iff_multK_le hPmon hPpr (hM_mon v₂ hv₂).1.ne_zero 2).mpr hQf.2
      by_cases hveq : v₁ = v₂
      · subst hveq
        have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
        have hm2 := (pow_dvd_iff_multK_le hPmon hPpr (hM_mon v₁ hv₁).1.ne_zero 2).mp hPw2
        omega
      · have hd1 : P ∣ F₁.1 + v₁ := ((mem_irredSuppK_iff (hM_mon v₁ hv₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
        have hd2 : P ∣ F₁.1 + v₂ := dvd_trans ⟨P, sq P⟩ hPw2
        have hsum : v₁ + v₂ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
          calc v₁ + v₂ = (F₁.1 + F₁.1) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
            _ = _ := by ring
        have hPb : P ∣ badShiftPolyK h := dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hveq)
        exact hnobad v₁ hv₁ P (mem_irredSuppK_sqfreePartK.mp hPsf).1 hPgt hPb
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hsm'
      have hQdeg : Q.natDegree ≤ j₁ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [← (hM_mon v hv).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hM_mon v hv).1.ne_zero).mp hPsf).2.2 (hM_mon v hv).1.ne_zero
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m + 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood0 v hv).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m + 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m + 2) / 2) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood0 v hv).2.2.2 P hPsf h1; omega
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := by
    calc (∑ P ∈ S_lp, P.natDegree)
        ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (F₁.1 + v))).filter (fun P => j₁ < P.natDegree), P.natDegree :=
          sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
      _ ≤ ∑ _v ∈ fibreShiftsK h, m := Finset.sum_le_sum (fun v hv => by
          set Ssf := irredSuppK (sqfreePartK (F₁.1 + v))
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK (F₁.1 + v)).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK, Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ (F₁.1 + v).natDegree :=
                Polynomial.natDegree_le_of_dvd ⟨sqfullPartK (F₁.1 + v), monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v hv).1⟩
                  (hM_mon v hv).1.ne_zero
            _ = m := (hM_mon v hv).2)
      _ = (fibreShiftsK h).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * m := Nat.mul_le_mul_right m (fibreShiftsK_card_le h)
  have hS_sum_ge : (m + 1 + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
    set Ssf := irredSuppK (sqfreePartK (F₁.1 + v₀))
    set S₁ := Ssf.filter (fun P => j₁ < P.natDegree)
    have htot : m = (sqfullPartK (F₁.1 + v₀)).natDegree + ∑ P ∈ Ssf, P.natDegree := by
      have h1 := monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v₀ hv₀).1
      have h2 : (F₁.1 + v₀).natDegree = (sqfreePartK (F₁.1 + v₀)).natDegree + (sqfullPartK (F₁.1 + v₀)).natDegree := by
        conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
      have h3 : (sqfreePartK (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
        rw [sqfreePartK_eq_prod_irredSuppK]
        exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
      rw [(hM_mon v₀ hv₀).2] at h2; omega
    have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) ≤ D₀ := by
      have hdeg_sm : (j0SmoothSqfK j₁ (F₁.1 + v₀)).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
        unfold j0SmoothSqfK
        exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [← hdeg_sm]; exact hsm v₀ hv₀
    have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₁) := fun P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega⟩)
    have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) := by
      have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
      have h2 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₁)) (f := Polynomial.natDegree)
      omega
    have hS1_le : ∑ P ∈ S₁, P.natDegree ≤ ∑ P ∈ S_lp, P.natDegree :=
      Finset.sum_le_sum_of_subset (fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩)
    have := hsqf v₀ hv₀
    have hLh : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
    have hLD : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
    omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m + 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ m + 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let Ps := (S_lp \ T).toList
  let Bs := greedyBinPackK (m + 1 - j₁) Ps
  let Qstar := ∏ P ∈ T, P
  have hPsmem : ∀ P ∈ Ps, P ∈ S_lp \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  let S : UnifStep1OddSplitK h F₁.1 (m + 1) j₁ := {
    R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRmon, hRdeg := by omega,
    hbadR := fun v hv P hP hPb => by
      have hle : P.natDegree ≤ j₁ := by
        by_contra hgt; push Not at hgt
        exact hnobad v hv P (mem_irredSuppK_sqfreePartK.mp hP).1 hgt hPb
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, hle⟩⟩)) _,
    hsqfR := fun v hv => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hv) _,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hcop_PR P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hS_mon Q (hTsub hQ)) (hPs_pr P hP) (hS_pr Q (hTsub hQ)) hd)))),
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) B hB
      omega,
    hQmon := hQmon,
    hQsqf := squarefree_of_monic_prod_primes_K T (fun P hP => hS_mon P (hTsub hP)) (fun P hP => hS_pr P (hTsub hP)),
    hQR := IsCoprime.prod_left (fun P hP => hcop_PR P (hTsub hP)),
    hQdeg_ge := by rw [hQdeg]; exact hTge,
    hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2,
    hcover := fun v hv P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · have hPl : P ∈ S_lp := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega⟩⟩
        by_cases hPT : P ∈ T
        · right; right; exact Finset.dvd_prod_of_mem _ hPT
        · right; left; rw [greedyBinPackK_prod]
          exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩)),
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hBpm : Bs.prod.Monic := list_prod_monic_30b (greedyBinPackK_monic hPs_mon)
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      have hPl : P ∈ S_lp := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPackK_prod] at hB
          have aux : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨W, hW, hPW⟩ := ih h2; exact ⟨W, List.mem_cons_of_mem Q hW, hPW⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [monic_prime_dvd_prime_eq hPmon (hPs_mon Q hQps) hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hQ
          rw [monic_prime_dvd_prime_eq hPmon (hS_mon Q (hTsub hQT)) hPpr (hS_pr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have : m - (m + 1) = 0 := by omega
      rw [this, zero_add]; exact hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    change (irredSuppK Qstar).card ≤ L * m; rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRterm : (qK K : ℝ) ^ (-(((m + 1) - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by change (m + 1) / 16 ≤ m + 1 - 2 * R.natDegree; omega))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ (m + 1) - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ m + 1 ∧ (m + 1) / 6 - 1 ≤ (m + 1) - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by change (irredSuppK Qstar).card ≤ 2; rw [hQirred]; exact hTc,
        by change K_gap ≤ (m + 1) - Qstar.natDegree; rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by change (m + 1) / 6 - 1 ≤ (m + 1) - Qstar.natDegree; rw [hQdeg]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16⟩
  exact (odd_unif_twisted_avg_le_vdc hinj (by omega) hdeg S hΦ).trans
    (unifStep1OddVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)

/-! ### §3b. Step 1 Even (`n = 2m`): Per-Fibre `c_v` via `TDualFibreSplitDataK` (`isTdiv = true`) -/

/-- Additive map `x ↦ (X * frobNormMapK x) ^ 2` for Step-1 even sub-box pullback. -/
private noncomputable def step1EvenFrobSqHom : (K[X] × K[X]) →+ K[X] where
  toFun x := (Polynomial.X * frobNormMapK x) ^ 2
  map_zero' := by simp [frobNormMapK_zero]
  map_add' x y := by rw [frobNormMapK_add, mul_add, CharTwo.add_sq]

omit [Fintype K] in
private theorem quad_step1_even_pullback_anf2 {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ)
    (F₀_base F₁ : K[X]) :
    ANFDegreeLeK 2 (fun x : K[X] × K[X] =>
      Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)) := by
  have hcomp := anf_comp_addHom (step1EvenFrobSqHom (K := K))
    (anf_comp_add_const ((hasANFDegLeTwoK_iff_anfDegreeLeK Φ).mp hΦ) (F₀_base ^ 2 + Polynomial.X * F₁ ^ 2))
  have heq : (fun x : K[X] × K[X] =>
      Φ (step1EvenFrobSqHom x + (F₀_base ^ 2 + Polynomial.X * F₁ ^ 2))) =
      (fun x : K[X] × K[X] =>
        Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)) := by
    funext x; congr 1
    dsimp only [step1EvenFrobSqHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [CharTwo.add_sq]; ring
  rwa [← heq]

/-- Shift-uniform admissible split for Step 1 Even (`n = 2m`): uses per-fibre `monicizePolyK (F₁ + v)`
and forces `X ∣ R` (so it plugs directly into `Part30a.subBoxTwistedSumK_tdual_avg_le` with `isTdiv = true`),
with **zero** `badShiftPolyK` absorbed into `R`. -/
structure UnifStep1EvenSplitK {L : ℕ} (h : Fin L → K[X]) (F₁ : K[X]) (m_box j₀ : ℕ) where
  R : K[X]
  Bs : List K[X]
  Qstar : K[X]
  hRm : R.Monic
  hXR : Polynomial.X ∣ R
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v))),
    P ∣ badShiftPolyK h → P ∣ R
  hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v)) ∣ R
  hBs_mon : ∀ B ∈ Bs, B.Monic
  hBs_pw : Bs.Pairwise IsCoprime
  hBsR : ∀ B ∈ Bs, IsCoprime B R
  hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar
  hBs_deg : ∀ B ∈ Bs, B.natDegree + j₀ ≤ m_box
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQR : IsCoprime Qstar R
  hQdeg_ge : (m_box + 1) / 2 ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < m_box
  hQdeg1 : 1 ≤ Qstar.natDegree
  hQ_large : ∀ P ∈ irredSuppK Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ irredSuppK B, j₀ < P.natDegree
  hcover : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v))),
    P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
    ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))

/-- Abstract numeric VdC RHS for `UnifStep1EvenSplitK`. -/
noncomputable def unifStep1EvenVdCRhsK {L : ℕ} {h : Fin L → K[X]} {F₁ : K[X]} {m_box j₀ : ℕ}
    (S : UnifStep1EvenSplitK h F₁ m_box j₀) : ℝ :=
  let t := S.Bs.length
  let k := 3 * t + 1
  let ω := (irredSuppK S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ irredSuppK (S.Bs[r.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))
  let diagT := (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (qK K : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

private noncomputable def step1EvenMultiFibreRK {L : ℕ} (h : Fin L → K[X]) (F₁ F₀_base R : K[X])
    (x : K[X] × K[X]) : ℤ :=
  ∏ v ∈ fibreShiftsK h,
    let c := (F₁ + v).leadingCoeff
    let M := monicizePolyK (F₁ + v)
    let γ := sqrtK c⁻¹
    let c_aff := tdualCaffK c F₀_base true
    (∏ u ∈ uShiftsAtK h v,
      chiSingleHcanK M (tdualShiftK c true u) (tdualAffineK γ true c_aff x)) *
    (∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R),
      chiMultiPK_tdual γ true c_aff M ((uShiftsAtK h v).image (tdualShiftK c true)) P x)

private theorem abs_step1EvenMultiFibreRK_le_one {L : ℕ} (h : Fin L → K[X]) (F₁ F₀_base R : K[X])
    (x : K[X] × K[X]) : |step1EvenMultiFibreRK h F₁ F₀_base R x| ≤ 1 := by
  unfold step1EvenMultiFibreRK; dsimp only
  refine abs_finset_prod_le_one_int_30b (fibreShiftsK h) _ (fun v _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem step1EvenMultiFibreRK_inv {L : ℕ} {h : Fin L → K[X]} {F₁ F₀_base R : K[X]}
    (hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    step1EvenMultiFibreRK h F₁ F₀_base R (x.1 + R * t₁, x.2 + R * t₂) =
      step1EvenMultiFibreRK h F₁ F₀_base R x := by
  unfold step1EvenMultiFibreRK; dsimp only
  refine Finset.prod_congr rfl (fun v hv => congrArg₂ (· * ·)
    (Finset.prod_congr rfl (fun u _ => by
      rw [tdualAffineK_add_smul]
      exact chiSingleHcanK_periodic (hsqfR v hv) _ (_, _) (dvd_mul_right R _) (dvd_mul_right R _)))
    (Finset.prod_congr rfl (fun P hP => by
      have hPR : P ∣ R := (Finset.mem_filter.mp hP).2
      have hPmon : P.Monic := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
      unfold chiMultiPK_tdual
      exact comp_tdualAffineK_inv_of_periodic_of_dvd hPmon hPR _ _ _ _
        (fun y => chiMultiPK_modByMonic _ _ hPmon y) x t₁ t₂)))

/-- Single-factor CRT split for Step 1 Even on `F₀(x) = F₀_base + X * frobNormMapK x`, allowing
distinct leading coefficients `c_v = lc(F₁ + v)` and degree drops `κ_v ≤ κ₀`, with `u.natDegree < m`. -/
private theorem step1_even_single_crt_K {m κ₀ : ℕ} (_hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    {F₀_base G u : K[X]} (hF0m : F₀_base.Monic) (hF0d : F₀_base.natDegree = m)
    (hGne : G ≠ 0) (hGge : m - κ₀ ≤ G.natDegree) (hGlt : G.natDegree < m)
    (hud : u.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀)) :
    let c := G.leadingCoeff
    let M := monicizePolyK G
    let y := tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₀_base true) x
    let w := tdualShiftK c true u
    muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2) =
      evenInfSignK (F₀_base + u) G * chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set c := G.leadingCoeff
  set M := monicizePolyK G
  set y := tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₀_base true) x
  set w := tdualShiftK c true u
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hGne
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hcinv2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hcinv
  have hMm : M.Monic := monicizePolyK_monic hGne
  have hMd : M.natDegree = G.natDegree := monicizePolyK_natDegree hGne
  have hG_eq : G = Polynomial.C c * M := by
    dsimp only [M]; unfold monicizePolyK
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hF0u_lt : u.degree < F₀_base.degree := by
    rw [Polynomial.degree_eq_natDegree hF0m.ne_zero, hF0d]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hud)
  have hF0um : (F₀_base + u).Monic := hF0m.add_of_left hF0u_lt
  have hF0ud : (F₀_base + u).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hF0d]; exact hud), hF0d]
  set δ := Polynomial.X * frobNormMapK x
  have hδ_deg : δ.natDegree ≤ m - 2 * κ₀ := by
    by_cases h0 : frobNormMapK x = 0
    · dsimp only [δ]; rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · dsimp only [δ]; rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hpb : frobNormMapK y + w = Polynomial.C c⁻¹ * ((F₀_base + u) + δ) := by
    have h1 := frobNormMapK_tdualAffineK_add_shift c F₀_base u true x
    rw [ite_eq_left rfl] at h1
    dsimp only [y, w, δ]; rw [h1]; ring
  have hmu_eq : muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2) =
      muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) := by
    rw [← muK_C_mul hcinv2 ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2)]
    congr 1; rw [hpb, mul_pow, Polynomial.C_pow]
    dsimp only [M, δ, c]; unfold monicizePolyK
    rw [mul_pow]; ring
  rw [hmu_eq]
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    have hcop' : IsCoprime ((F₀_base + u) + δ) M := by
      have hsc : (F₀_base + u) + δ = Polynomial.C c * (frobNormMapK y + w) := by
        rw [hpb, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
    rw [← hmu_eq, show F₀_base + Polynomial.X * frobNormMapK x + u = (F₀_base + u) + δ by dsimp only [δ]; ring]
    rw [hpb] at hW ⊢
    exact muK_frob_single_even hF0um hF0ud hc hMm hMd hG_eq (by omega) (by omega) hcop' hW)

/-- **Step 1 Even Shift-Uniform Phase-Twisted Sub-Box VdC Bound**:
uses `sum_monicDegK_eq_sum_top_const_subBoxK` and `Part30a.subBoxTwistedSumK_tdual_avg_le` (`isTdiv = true`). -/
theorem even_unif_twisted_avg_le_vdc {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m κ₀ j₀ : ℕ} (hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m)
    {F₁ : Polynomial.degreeLT K m}
    (hF1_good : ∀ v ∈ fibreShiftsK h, F₁.1 + v ≠ 0 ∧ m - κ₀ ≤ (F₁.1 + v).natDegree)
    (S : UnifStep1EvenSplitK h F₁.1 (m - 2 * κ₀) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤ unifStep1EvenVdCRhsK S := by
  let _ : Fintype (MonicDegK K (2 * κ₀ - 1)) := fintypeMonicDegK K (2 * κ₀ - 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  let m_box := m - 2 * κ₀
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hF1v_lt : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).natDegree < m := fun v hv => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact natDegree_lt_of_mem_degreeLTK
      (Submodule.add_mem _ F₁.2 (mem_degreeLTK_of_natDegree_lt (hdeg j).2)) (hF1_good _ hv).1
  have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
  have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R := (list_prod_isCoprime_30b S.hBsR).mul_left S.hQR
  have hPnb_of_mem : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ badShiftPolyK h) := by
    intro P hP hd
    obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
    have hPpr := prime_of_mem_irredSuppK hP
    have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
    exact hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd (S.hbadR v hv P hPmem hd))
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPolyK h) → ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h,
      P ∣ F₁.1 + v₁ → P ∣ F₁.1 + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
      calc v₁ + v₂ = (F₁.1 + F₁.1) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
        _ = _ := by ring
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hne))
  let vOf : K[X] → K[X] := fun P =>
    if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))
    then Classical.choose hex else 0
  have hdisj : ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h, v₁ ≠ v₂ →
      Disjoint ((irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v₁)))).filter (fun P => ¬ (P ∣ S.R)))
               ((irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v₂)))).filter (fun P => ¬ (P ∣ S.R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hP1 := Finset.mem_filter.mp h1; have hP2 := Finset.mem_filter.mp h2
    have hPpr := prime_of_mem_irredSuppK hP1.1; have hPmon := monic_of_mem_irredSuppK hP1.1
    have hM1 := monicizePolyK_monic (hF1_good v₁ hv₁).1
    have hM2 := monicizePolyK_monic (hF1_good v₂ hv₂).1
    have hd1 : P ∣ F₁.1 + v₁ := (monicizePolyK_dvd_iff (hF1_good v₁ hv₁).1).mp
      ((dvd_iff_multK_pos hPmon hPpr hM1.ne_zero).mpr (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP1.1).1))
    have hd2 : P ∣ F₁.1 + v₂ := (monicizePolyK_dvd_iff (hF1_good v₂ hv₂).1).mp
      ((dvd_iff_multK_pos hPmon hPpr hM2.ne_zero).mpr (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP2.1).1))
    exact hne (hv_uniq P (fun hdb => hP1.2 (S.hbadR v₁ hv₁ P hP1.1 hdb)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShiftsK h).biUnion (fun v =>
      (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => ¬ (P ∣ S.R))) =
      irredSuppK (S.Bs.prod * S.Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hdvd : P ∣ S.Bs.prod * S.Qstar := by
        rcases S.hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
    · intro hP; obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShiftsK h, ∀ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter
      (fun P => ¬ (P ∣ S.R)), vOf P = v := by
    intro v hv P hP; have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + w))) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    rw [show vOf P = Classical.choose hex by dsimp only [vOf]; rw [dite_eq_left hex]]
    have hPpr := prime_of_mem_irredSuppK hm.1; have hPmon := monic_of_mem_irredSuppK hm.1
    exact hv_uniq P (fun hdb => hm.2 (S.hbadR v hv P hm.1 hdb)) (Classical.choose hex) hspec.1 v hv
      ((monicizePolyK_dvd_iff (hF1_good _ hspec.1).1).mp
        ((dvd_iff_multK_pos hPmon hPpr (monicizePolyK_monic (hF1_good _ hspec.1).1).ne_zero).mpr
          (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hspec.2).1)))
      ((monicizePolyK_dvd_iff (hF1_good v hv).1).mp
        ((dvd_iff_multK_pos hPmon hPpr (monicizePolyK_monic (hF1_good v hv).1).ne_zero).mpr
          (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hm.1).1)))
  have hpart := sum_monicDegK_eq_sum_top_const_subBoxK hκ1 h2κ
    (fun F₀ => (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
      signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2)))
  have hevenR : (evenPhaseFibreSumK h m Φ F₁.1 : ℝ) =
      ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K,
        ((∑ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
          signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) : ℤ) : ℝ) := by
    unfold evenPhaseFibreSumK; rw [hpart, Int.cast_sum]
    exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
  rw [hevenR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc _ ≤ ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K,
          |((∑ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
              Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
            signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
              Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) : ℤ) : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _top : MonicDegK K (2 * κ₀ - 1), ∑ _a₀ : K, unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box := by
        refine Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => ?_))
        set F₀_base := top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀
        have hm_pos : 0 < m := by omega
        have hF0b_mon : F₀_base.Monic ∧ F₀_base.natDegree = m := by
          have hmT : (top.1 * Polynomial.X ^ (m_box + 1)).Monic := top.2.1.mul (Polynomial.monic_X_pow _)
          have hdT : (top.1 * Polynomial.X ^ (m_box + 1)).natDegree = m := by
            rw [Polynomial.natDegree_mul top.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
              Polynomial.natDegree_X_pow, top.2.2]; dsimp only [m_box]; omega
          have hlt : (Polynomial.C a₀).degree < (top.1 * Polynomial.X ^ (m_box + 1)).degree := by
            rw [Polynomial.degree_eq_natDegree hmT.ne_zero, hdT]
            exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hm_pos)
          exact ⟨hmT.add_of_left hlt,
            by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
                (by rw [Polynomial.natDegree_C, hdT]; exact hm_pos), hdT]⟩
        let compγ : K[X] → K := fun P => sqrtK (F₁.1 + vOf P).leadingCoeff⁻¹
        let compIsTdiv : K[X] → Bool := fun _ => true
        let compCaff : K[X] → K[X] × K[X] := fun P => tdualCaffK (F₁.1 + vOf P).leadingCoeff F₀_base true
        let compM : K[X] → K[X] := fun P => monicizePolyK (F₁.1 + vOf P)
        let compU : K[X] → Finset K[X] := fun P => (uShiftsAtK h (vOf P)).image (tdualShiftK (F₁.1 + vOf P).leadingCoeff true)
        have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
            compγ P ≠ 0 ∧ P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
            (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁ + w₂)) := by
          intro P hP
          have hex := S.hsub P hP
          have hspec : vOf P ∈ fibreShiftsK h ∧ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + vOf P))) := by
            dsimp only [vOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
          have hne := (hF1_good (vOf P) hspec.1).1
          have hc : (F₁.1 + vOf P).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
          have hcinv : (F₁.1 + vOf P).leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hc
          have hMm := monicizePolyK_monic hne
          have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
          have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
          refine ⟨fun h0 => hcinv ((sqrtK_eq_zero_iff _).mp h0),
            (dvd_iff_multK_pos hPmon hPpr hMm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1),
            fun hsq => by
              have hm1 : multK (compM P) P = 1 := hmem.2
              have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPmon hPpr hMm.ne_zero 2).mp hsq
              omega,
            Finset.Nonempty.image (Finset.card_pos.mp (uShiftsAtK_card_pos hspec.1)) _,
            Finset.card_image_le.trans (uShiftsAtK_card_le h (vOf P)),
            fun w₁ hw₁ w₂ hw₂ hne' hd => ?_⟩
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
          have hune : u₁ ≠ u₂ := fun h' => hne' (by rw [h'])
          simp only [tdualShiftK, ↓reduceIte] at hd
          rw [← mul_add] at hd
          have hdu : P ∣ u₁ + u₂ := (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hd
          exact hPnb_of_mem P hP (dvd_trans hdu (dvd_badShiftPolyK_of_ne_uShift hspec.1 hu₁ hu₂ hune))
        let ε : ℤ := ∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, evenInfSignK (F₀_base + u) (F₁.1 + v)
        have hε1 : |ε| = 1 := by
          unfold ε; rw [Finset.abs_prod]
          exact Finset.prod_eq_one (fun v _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun u _ => abs_evenInfSignK _ _))
        have hpt : ∀ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) =
              ε * (step1EvenMultiFibreRK h F₁.1 F₀_base S.R x *
                (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
                chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) := by
          intro x hx
          have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀) := by
            have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
          rw [prod_muK_eq_prod_fibres hinj]
          have hfib_eq : ∀ v ∈ fibreShiftsK h,
              (∏ u ∈ uShiftsAtK h v, muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2)) =
              (∏ u ∈ uShiftsAtK h v, evenInfSignK (F₀_base + u) (F₁.1 + v)) *
              ((∏ u ∈ uShiftsAtK h v,
                  chiSingleHcanK (monicizePolyK (F₁.1 + v)) (tdualShiftK (F₁.1 + v).leadingCoeff true u)
                    (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x)) *
               (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => P ∣ S.R),
                  chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                    (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x)) *
              (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => ¬ (P ∣ S.R)),
                  chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                    (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x) := by
            intro v hv
            have hne := (hF1_good v hv).1
            have hc : (F₁.1 + v).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
            have hsingle : ∀ u ∈ uShiftsAtK h v,
                muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2) =
                evenInfSignK (F₀_base + u) (F₁.1 + v) *
                  chiSingleHcanK (monicizePolyK (F₁.1 + v)) (tdualShiftK (F₁.1 + v).leadingCoeff true u)
                    (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x) *
                  ∏ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v))),
                    chiMultiPK (monicizePolyK (F₁.1 + v)) {tdualShiftK (F₁.1 + v).leadingCoeff true u} P
                      (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x) := by
              intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
              exact step1_even_single_crt_K hκ1 h2κ hF0b_mon.1 hF0b_mon.2 hne
                (hF1_good v hv).2 (hF1v_lt v hv) (hdeg j).1 hfx
            have hinj_sh : Function.Injective (tdualShiftK (F₁.1 + v).leadingCoeff true) := fun a b hab => by
              simp only [tdualShiftK, ↓reduceIte] at hab
              exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hab
            have hmerge : ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v))),
                (∏ u ∈ uShiftsAtK h v,
                  chiMultiPK (monicizePolyK (F₁.1 + v)) {tdualShiftK (F₁.1 + v).leadingCoeff true u} P
                    (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x)) =
                chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                  (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x := fun P _ => by
              unfold chiMultiPK_tdual
              rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (Finset.card_pos.mp (uShiftsAtK_card_pos hv)) _),
                Finset.prod_image (fun a _ b _ hab => hinj_sh hab)]
            rw [Finset.prod_congr rfl hsingle, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              Finset.prod_comm, Finset.prod_congr rfl hmerge,
              ← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))) (fun P => P ∣ S.R)]
            simp only [mul_assoc]
          have hnonR : (∏ v ∈ fibreShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                  (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x) =
              (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
              chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x := by
            have h1 : (∏ v ∈ fibreShiftsK h,
                ∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => ¬ (P ∣ S.R)),
                  chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                    (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x) =
                chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs.prod * S.Qstar) x := by
              unfold chiProdK_tdual; rw [← hunion, Finset.prod_biUnion hdisj]
              exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
                dsimp only [compγ, compIsTdiv, compCaff, compM, compU]; rw [hv_eq v hv P hP]))
            rw [h1, chiProdK_tdual_mul_30b _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
              (list_prod_isCoprime_30b S.hBsQ), chiProdK_tdual_list_prod_30b _ _ _ _ _ x S.hBs_mon S.hBs_pw]
            have hlist : (S.Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod =
                ∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x := by
              rw [← List.prod_ofFn]; congr 1
              exact List.ext_getElem (by simp) (fun i _ _ => by simp)
            rw [hlist]
          rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR]
          have hε_def : (∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, evenInfSignK (F₀_base + u) (F₁.1 + v)) = ε := rfl
          have hR_def : (∏ v ∈ fibreShiftsK h,
              ((∏ u ∈ uShiftsAtK h v,
                  chiSingleHcanK (monicizePolyK (F₁.1 + v)) (tdualShiftK (F₁.1 + v).leadingCoeff true u)
                    (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x)) *
               (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => P ∣ S.R),
                  chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                    (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x))) =
              step1EvenMultiFibreRK h F₁.1 F₀_base S.R x := rfl
          rw [hε_def, hR_def]; ring
        let data : TDualFibreSplitDataK K := {
          α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
          R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
          fR := step1EvenMultiFibreRK h F₁.1 F₀_base S.R,
          compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff, compM := compM, compU := compU,
          hRm := S.hRm, hXR := S.hXR,
          hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
          hfR_abs := abs_step1EvenMultiFibreRK_le_one h F₁.1 F₀_base S.R,
          hfR_inv := step1EvenMultiFibreRK_inv S.hsqfR,
          hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
          hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
          hcopRB := fun r => (S.hBsR _ (List.getElem_mem r.2)).symm,
          hQmon := S.hQmon, hQsqf := S.hQsqf,
          hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
          hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
          hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
          hQ_γ := fun P hP => by
            have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
            exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
              ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩)).1,
          hB_γ := fun r P hP => by
            have hBr := List.getElem_mem r.2
            have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
              (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
            exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
              ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩)).1,
          hQ_good := fun P hP => by
            have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
            obtain ⟨_, h1, h2, h3, h4, h5⟩ := hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
              ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩)
            exact ⟨h1, h2, S.hQ_large P hP, h3, h4, h5⟩,
          hB_U := fun r P hP => by
            have hBr := List.getElem_mem r.2
            have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
              (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
            exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
              ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩)).2.2.2.2.1 }
        let Ψ : (K[X] × K[X]) → ZMod 2 := fun x =>
          Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)
        have hΨ := quad_step1_even_pullback_anf2 hΦ F₀_base F₁.1
        have hsum_abs : |∑ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
            signZ2 (Ψ x)| = |subBoxTwistedSumK_tdual data Ψ| := by
          have hsum_eq : (∑ x ∈ subBoxK α β 0,
              (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
              signZ2 (Ψ x)) = ε * subBoxTwistedSumK_tdual data Ψ := by
            unfold subBoxTwistedSumK_tdual; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [hpt x hx]; dsimp only [data]; ring
          rw [hsum_eq, abs_mul, hε1, one_mul]
        have havg := subBoxTwistedSumK_tdual_avg_le data hΨ
        have hmBox : data.mBox = m_box := hαβ
        rw [← Int.cast_abs, hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
        rw [← Int.cast_abs] at havg
        have havg' : ((|subBoxTwistedSumK_tdual data Ψ| : ℤ) : ℝ) / (qK K : ℝ) ^ m_box ≤
            (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
              (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by simpa [hmBox] using havg
        refine havg'.trans_eq ?_
        unfold unifStep1EvenVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
          TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
          TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
        simp only [hmBox]; rfl
    _ = unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_monicDegK]
        change ((qK K ^ (2 * κ₀ - 1) : ℕ) : ℝ) * ((qK K : ℝ) * (unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box)) = _
        push_cast
        have hpow : (qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box = (qK K : ℝ) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * κ₀), ← pow_add,
            show 2 * κ₀ + m_box = m by dsimp only [m_box]; omega]
        calc (qK K : ℝ) ^ (2 * κ₀ - 1) * ((qK K : ℝ) * (unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box))
            = unifStep1EvenVdCRhsK S * ((qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box) := by ring
          _ = unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m := by rw [hpow]

/-- Numeric arbitrary-power bound on `unifStep1EvenVdCRhsK`. -/
theorem unifStep1EvenVdCRhsK_le_of_params_pow {L t_max M_cnt A E_A m mBox j₀ K_gap : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {F₁ : K[X]}
    (S : UnifStep1EvenSplitK h F₁ mBox j₀)
    (ht : S.Bs.length ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ M_cnt * m)
    (hωm : (irredSuppK S.Qstar).card ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    unifStep1EvenVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set t := S.Bs.length; set k := 3 * t + 1; set r := mBox - S.Qstar.natDegree
  have hE_ind : (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    have hsum_le : (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ i : Fin t, ∑ _P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := S.hB_large _ (List.getElem_mem i.2) P hP
              rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin t, (irredSuppK (S.Bs[i.1])).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [k, t]; omega)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  have hmaxB_nn : (0 : ℝ) ≤ (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := by
    have aux : ∀ s : Finset (Fin t), (0 : ℝ) ≤ s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    exact aux Finset.univ
  have hmaxB_le : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd := S.hBs_deg _ (List.getElem_mem a.2)
        have hsub : (-(↑mBox - ↑(S.Bs[a.1]).natDegree : ℤ)) =
            -((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ) := by omega
        rw [hsub]
        have h1 : (qK K : ℝ) ^ (-((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑mBox - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by have := S.hQdeg_lt; dsimp only [r]; omega
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (t := t)
    (ω := (irredSuppK S.Qstar).card) (r := r) (Rdeg := S.R.natDegree)
    hL hM hm1 ht hE hωm (by have := S.hRdeg; omega)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _))))
    hmaxB_nn hE_ind hmaxB_le hj0 hRterm
  have hEq : unifStep1EvenVdCRhsK S =
      ((2 : ℝ) ^ (k - 3) * (L : ℝ) *
        (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ (irredSuppK S.Qstar).card * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ k : ℕ) : ℝ)) := by unfold unifStep1EvenVdCRhsK; dsimp only [t, k]; simp only [hQsub]
  have hE' : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    omega
  have hbr : ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ r ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      ((irredSuppK S.Qstar).card * j₀ ≤ mBox ∧ 48 ≤ mBox ∧ mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hbranch with h1 | ⟨h48, hr6, hW16, hq16⟩
    · exact Or.inl h1
    · exact Or.inr ⟨(card_irredSuppK_mul_le_natDegree S.hQmon S.hQ_large).trans (le_of_lt S.hQdeg_lt),
        h48, hr6, hW16, hq16⟩
  have hw := vdc_walsh_root_le_const_div_pow (K := K) (t_max := t_max) (L_eff := L)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (K_gap := K_gap)
    (t := t) (ω := (irredSuppK S.Qstar).card) (r := r) hL hm1 ht hE' hbr
  rw [hEq]
  calc _ ≤ vdcTailConst t_max L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max L / (m : ℝ) ^ A :=
        hsplit.trans (add_le_add le_rfl hw)
    _ = vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by unfold vdcPowConst; ring

/-- **Step 1 Even Shift-Uniform Good-Row `O(1 / m^A)` Bound** (zero `badShiftPolyK`, moving shifts!). -/
theorem good_row_even_unif_twisted_avg_le_pow {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hj1_1 : 1 ≤ j₁) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : 1 + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadRowEvenUnifK h m κ₀ j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadRowEvenUnifK at hgood; push Not at hgood
  obtain ⟨hgood0, hnobad⟩ := hgood
  unfold isBadShiftsDegLTK at hgood0; push Not at hgood0
  unfold HasLargeBadShiftPrimeStep1K at hnobad; push Not at hnobad
  have hF1_good : ∀ v ∈ fibreShiftsK h, F₁.1 + v ≠ 0 ∧ m - κ₀ ≤ (F₁.1 + v).natDegree :=
    fun v hv => ⟨(hgood0 v hv).1.1, (hgood0 v hv).1.2⟩
  have hF1v_lt : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).natDegree < m := fun v hv => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact natDegree_lt_of_mem_degreeLTK
      (Submodule.add_mem _ F₁.2 (mem_degreeLTK_of_natDegree_lt (hdeg j).2)) (hF1_good _ hv).1
  have hM_props : ∀ v ∈ fibreShiftsK h,
      (monicizePolyK (F₁.1 + v)).Monic ∧
      m - κ₀ ≤ (monicizePolyK (F₁.1 + v)).natDegree ∧
      (monicizePolyK (F₁.1 + v)).natDegree ≤ m := fun v hv =>
    ⟨monicizePolyK_monic (hF1_good v hv).1,
     by rw [monicizePolyK_natDegree (hF1_good v hv).1]; exact (hF1_good v hv).2,
     by rw [monicizePolyK_natDegree (hF1_good v hv).1]; exact le_of_lt (hF1v_lt v hv)⟩
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (monicizePolyK (F₁.1 + v))).natDegree ≤ hstar :=
    fun v hv => by rw [sqfullPartK_monicizePolyK (hF1_good v hv).1]; exact (hgood0 v hv).2.1
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (monicizePolyK (F₁.1 + v))).natDegree ≤ D₀ :=
    fun v hv => by rw [j0SmoothSqfK_monicizePolyK j₁ (hF1_good v hv).1]; exact (hgood0 v hv).2.2.1
  set mBox := m - 2 * κ₀
  set S_lp := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => j₁ < P.natDegree))
  set U_sm := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => P.natDegree ≤ j₁))
  set R := Polynomial.X * (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁.1 + v))) * (∏ P ∈ U_sm, P)
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ U_sm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_pr : ∀ P ∈ U_sm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hRmon : R.Monic :=
    (Polynomial.monic_X.mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ hU_mon)
  have hRdeg : R.natDegree ≤ 1 + L * hstar + L * D₀ := by
    have h1 : (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁.1 + v))).natDegree ≤ L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _v ∈ fibreShiftsK h, hstar := Finset.sum_le_sum hsqf
        _ = (fibreShiftsK h).card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    have h2 : (∏ P ∈ U_sm, P).natDegree ≤ L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ hU_mon]
      calc ∑ P ∈ U_sm, P.natDegree
          ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter
              (fun P => P.natDegree ≤ j₁), P.natDegree :=
            sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
        _ ≤ ∑ _v ∈ fibreShiftsK h, D₀ := Finset.sum_le_sum (fun v hv => by
            have hdeg_sm : (j0SmoothSqfK j₁ (monicizePolyK (F₁.1 + v))).natDegree =
                ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
              unfold j0SmoothSqfK
              exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
            rw [← hdeg_sm]; exact hsm v hv)
        _ = (fibreShiftsK h).card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * D₀ := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    calc R.natDegree ≤ (Polynomial.X * ∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁.1 + v))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Polynomial.natDegree_mul_le
      _ ≤ Polynomial.X.natDegree + (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁.1 + v))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ 1 + L * hstar + L * D₀ := by rw [Polynomial.natDegree_X]; omega
  have hcop_PR : ∀ P ∈ S_lp, IsCoprime P R := fun P hP => by
    obtain ⟨v₁, hv₁, hPm⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPsf, hPgt⟩ := Finset.mem_filter.mp hPm
    have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    rcases hPpr.dvd_or_dvd hd with h1 | hsm'
    · rcases hPpr.dvd_or_dvd h1 with hX | hsq
      · have hPX : P = Polynomial.X :=
          monic_prime_dvd_prime_eq hPmon Polynomial.monic_X hPpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X) hX
        rw [hPX, Polynomial.natDegree_X] at hPgt; omega
      · obtain ⟨v₂, hv₂, hPw⟩ := prime_dvd_finset_prod_30b hPpr hsq
        have hM2 := monicizePolyK_monic (hF1_good v₂ hv₂).1
        have hPw2 : P ^ 2 ∣ monicizePolyK (F₁.1 + v₂) := by
          unfold sqfullPartK at hPw
          obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hPw
          have hQf := Finset.mem_filter.mp hQm
          have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
            hPpr (prime_of_mem_irredSuppK hQf.1) (hPpr.dvd_of_dvd_pow hPQ)
          subst heq; exact (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mpr hQf.2
        by_cases hveq : v₁ = v₂
        · subst hveq
          have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
          have hm2 := (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mp hPw2
          omega
        · have hd1 : P ∣ F₁.1 + v₁ := (monicizePolyK_dvd_iff (hF1_good v₁ hv₁).1).mp
            ((mem_irredSuppK_iff (monicizePolyK_monic (hF1_good v₁ hv₁).1).ne_zero).mp
              (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
          have hd2 : P ∣ F₁.1 + v₂ := (monicizePolyK_dvd_iff (hF1_good v₂ hv₂).1).mp (dvd_trans ⟨P, sq P⟩ hPw2)
          have hsum : v₁ + v₂ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
            calc v₁ + v₂ = (F₁.1 + F₁.1) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
              _ = _ := by ring
          have hPb : P ∣ badShiftPolyK h := dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hveq)
          have hPin : P ∈ irredSuppK (F₁.1 + v₁) := by
            rw [← irredSuppK_monicizePolyK (hF1_good v₁ hv₁).1]; exact (mem_irredSuppK_sqfreePartK.mp hPsf).1
          exact hnobad v₁ hv₁ P hPin hPgt hPb
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hsm'
      have hQdeg : Q.natDegree ≤ j₁ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact (Polynomial.natDegree_le_of_dvd
      ((mem_irredSuppK_iff (hM_props v hv).1.ne_zero).mp hPsf).2.2 (hM_props v hv).1.ne_zero).trans (hM_props v hv).2.2
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
      rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood0 v hv).2.2.2.1 P hPsf (by dsimp only [mBox] at h1; omega); omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
        rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]
        exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood0 v hv).2.2.2.2 P hPsf (by dsimp only [mBox] at h1; omega)
      dsimp only [mBox] at h2; omega
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := by
    calc (∑ P ∈ S_lp, P.natDegree)
        ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter
            (fun P => j₁ < P.natDegree), P.natDegree := sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
      _ ≤ ∑ _v ∈ fibreShiftsK h, m := Finset.sum_le_sum (fun v hv => by
          set M := monicizePolyK (F₁.1 + v); set Ssf := irredSuppK (sqfreePartK M)
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK M).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK, Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ M.natDegree := Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK M, monic_eq_sqfreePartK_mul_sqfullPartK (hM_props v hv).1⟩ (hM_props v hv).1.ne_zero
            _ ≤ m := (hM_props v hv).2.2)
      _ = (fibreShiftsK h).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * m := Nat.mul_le_mul_right m (fibreShiftsK_card_le h)
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
    set M := monicizePolyK (F₁.1 + v₀)
    set Ssf := irredSuppK (sqfreePartK M)
    set S₁ := Ssf.filter (fun P => j₁ < P.natDegree)
    have htot : M.natDegree = (sqfullPartK M).natDegree + ∑ P ∈ Ssf, P.natDegree := by
      have h1 : M = sqfreePartK M * sqfullPartK M := monic_eq_sqfreePartK_mul_sqfullPartK (hM_props v₀ hv₀).1
      have h2 : M.natDegree = (sqfreePartK M).natDegree + (sqfullPartK M).natDegree := by
        conv_lhs => rw [h1]
        exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
      have h3 : (sqfreePartK M).natDegree = ∑ P ∈ Ssf, P.natDegree := by
        rw [sqfreePartK_eq_prod_irredSuppK]
        exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
      omega
    have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) ≤ D₀ := by
      have hdeg_sm : (j0SmoothSqfK j₁ M).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
        unfold j0SmoothSqfK
        exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [← hdeg_sm]; exact hsm v₀ hv₀
    have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₁) := fun P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega⟩)
    have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) := by
      have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
      have h2 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₁)) (f := Polynomial.natDegree)
      omega
    have hS1_le : ∑ P ∈ S₁, P.natDegree ≤ ∑ P ∈ S_lp, P.natDegree :=
      Finset.sum_le_sum_of_subset (fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩)
    have hsqM : (sqfullPartK M).natDegree ≤ hstar := hsqf v₀ hv₀
    have hMd : m - κ₀ ≤ M.natDegree := (hM_props v₀ hv₀).2.1
    have hLh : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
    have hLD : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
    dsimp only [mBox] at hR_sum ⊢; omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by dsimp only [mBox]; omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by dsimp only [mBox]; omega) hS_deg_le hS_no_top
  let Ps := (S_lp \ T).toList
  let Bs := greedyBinPackK (mBox - j₁) Ps
  let Qstar := ∏ P ∈ T, P
  have hPsmem : ∀ P ∈ Ps, P ∈ S_lp \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  let S : UnifStep1EvenSplitK h F₁.1 mBox j₁ := {
    R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRmon, hXR := dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    hRdeg := by dsimp only [mBox]; omega,
    hbadR := fun v hv P hP hPb => by
      have hPin : P ∈ irredSuppK (F₁.1 + v) := by
        rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]; exact (mem_irredSuppK_sqfreePartK.mp hP).1
      have hle : P.natDegree ≤ j₁ := by
        by_contra hgt; push Not at hgt; exact hnobad v hv P hPin hgt hPb
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, hle⟩⟩)) _,
    hsqfR := fun v hv => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hv) _) _,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hcop_PR P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hS_mon Q (hTsub hQ)) (hPs_pr P hP) (hS_pr Q (hTsub hQ)) hd)))),
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) B hB
      dsimp only [mBox] at hle ⊢; omega,
    hQmon := hQmon,
    hQsqf := squarefree_of_monic_prod_primes_K T (fun P hP => hS_mon P (hTsub hP)) (fun P hP => hS_pr P (hTsub hP)),
    hQR := IsCoprime.prod_left (fun P hP => hcop_PR P (hTsub hP)),
    hQdeg_ge := by rw [hQdeg]; exact hTge,
    hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2,
    hcover := fun v hv P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · have hPl : P ∈ S_lp := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega⟩⟩
        by_cases hPT : P ∈ T
        · right; right; exact Finset.dvd_prod_of_mem _ hPT
        · right; left; rw [greedyBinPackK_prod]
          exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩)),
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hBpm : Bs.prod.Monic := list_prod_monic_30b (greedyBinPackK_monic hPs_mon)
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      have hPl : P ∈ S_lp := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPackK_prod] at hB
          have aux : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨W, hW, hPW⟩ := ih h2; exact ⟨W, List.mem_cons_of_mem Q hW, hPW⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [monic_prime_dvd_prime_eq hPmon (hPs_mon Q hQps) hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hQ
          rw [monic_prime_dvd_prime_eq hPmon (hS_mon Q (hTsub hQT)) hPpr (hS_pr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by dsimp only [mBox]; omega) hS_mon hS_sum_le hTge (by
      have hsub : m - mBox + j₁ = 2 * κ₀ + j₁ := by dsimp only [mBox]; omega
      rw [hsub]; exact hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    change (irredSuppK Qstar).card ≤ L * m; rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by change (m - 2 * κ₀) / 16 ≤ mBox - 2 * R.natDegree; dsimp only [mBox]; omega))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by change (irredSuppK Qstar).card ≤ 2; rw [hQirred]; exact hTc,
        by change K_gap ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by dsimp only [mBox]; omega, by change mBox / 6 - 1 ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16⟩
  exact (even_unif_twisted_avg_le_vdc hinj hκ1 (by omega) hdeg hF1_good S hΦ).trans
    (unifStep1EvenVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)

/-! ## §4. Step 2 Shift-Uniform T-Dual CRT Split & Gram `L²` `O(1 / m^4)` Bounds -/

/-- Shift-uniform T-dual admissible split for a pair `(F₀, F₀')`:
- handles per-conductor leading coefficients `c = (condPolyK F₀ F₀' side u).leadingCoeff` via `monicizePolyK`,
- replaces global `tdualBadShiftPolyK h ∣ R` by the local condition `P ∣ tdualBadShiftPolyK h → P ∣ R`,
  so `R` carries **zero** `tdualBadShiftPolyK` factor! -/
structure UnifTDualSplitK {L : ℕ} (h : Fin L → K[X]) (F₀ F₀' : K[X]) (m_box j₀ : ℕ) where
  R : K[X]
  Bs : List K[X]
  Qstar : K[X]
  hRm : R.Monic
  hXR : Polynomial.X ∣ R
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : ∀ side : Bool, ∀ u ∈ uShiftsK h,
    ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' side u))),
      P ∣ tdualBadShiftPolyK h → P ∣ R
  hcrossR : crossGcdPolyK h F₀ F₀' ∣ R
  hsqfR : ∀ side : Bool, ∀ u ∈ uShiftsK h,
    sqfullPartK (monicizePolyK (condPolyK F₀ F₀' side u)) ∣ R
  hBs_mon : ∀ B ∈ Bs, B.Monic
  hBs_pw : Bs.Pairwise IsCoprime
  hBsR : ∀ B ∈ Bs, IsCoprime B R
  hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar
  hBs_deg : ∀ B ∈ Bs, B.natDegree + j₀ ≤ m_box
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQR : IsCoprime Qstar R
  hQdeg_ge : (m_box + 1) / 2 ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < m_box
  hQdeg1 : 1 ≤ Qstar.natDegree
  hQ_large : ∀ P ∈ irredSuppK Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ irredSuppK B, j₀ < P.natDegree
  hcover : ∀ side : Bool, ∀ u ∈ uShiftsK h,
    ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' side u))),
      P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
    ∃ side : Bool, ∃ u ∈ uShiftsK h,
      P ∈ irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' side u)))

/-- Abstract numeric VdC RHS for `UnifTDualSplitK`. -/
noncomputable def unifTDualVdCRhsK {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' : K[X]} {m_box j₀ : ℕ}
    (S : UnifTDualSplitK h F₀ F₀' m_box j₀) : ℝ :=
  let t := S.Bs.length
  let k := 3 * t + 1
  let ω := (irredSuppK S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ irredSuppK (S.Bs[r.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))
  let diagT := (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (qK K : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

theorem unifTDualVdCRhsK_nonneg {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' : K[X]} {m_box j₀ : ℕ}
    (S : UnifTDualSplitK h F₀ F₀' m_box j₀) : 0 ≤ unifTDualVdCRhsK S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  unfold unifTDualVdCRhsK
  refine Real.rpow_nonneg (add_nonneg ?_ (Real.sqrt_nonneg _)) _
  exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _)))

/-- Numeric arbitrary-power bound on `unifTDualVdCRhsK`. -/
theorem unifTDualVdCRhsK_le_of_params_pow {L t_max M_cnt A E_A m mBox j₀ K_gap : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {F₀ F₀' : K[X]}
    (S : UnifTDualSplitK h F₀ F₀' mBox j₀)
    (ht : S.Bs.length ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ M_cnt * m)
    (hωm : (irredSuppK S.Qstar).card ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    unifTDualVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set t := S.Bs.length; set k := 3 * t + 1; set r := mBox - S.Qstar.natDegree
  have hE_ind : (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    have hsum_le : (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ i : Fin t, ∑ _P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := S.hB_large _ (List.getElem_mem i.2) P hP
              rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin t, (irredSuppK (S.Bs[i.1])).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [k, t]; omega)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  have hmaxB_nn : (0 : ℝ) ≤ (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := by
    have aux : ∀ s : Finset (Fin t), (0 : ℝ) ≤ s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    exact aux Finset.univ
  have hmaxB_le : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd := S.hBs_deg _ (List.getElem_mem a.2)
        have hsub : (-(↑mBox - ↑(S.Bs[a.1]).natDegree : ℤ)) =
            -((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ) := by omega
        rw [hsub]
        have h1 : (qK K : ℝ) ^ (-((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑mBox - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by have := S.hQdeg_lt; dsimp only [r]; omega
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (t := t)
    (ω := (irredSuppK S.Qstar).card) (r := r) (Rdeg := S.R.natDegree)
    hL hM hm1 ht hE hωm (by have := S.hRdeg; omega)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _))))
    hmaxB_nn hE_ind hmaxB_le hj0 hRterm
  have hEq : unifTDualVdCRhsK S =
      ((2 : ℝ) ^ (k - 3) * (L : ℝ) *
        (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ (irredSuppK S.Qstar).card * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ k : ℕ) : ℝ)) := by unfold unifTDualVdCRhsK; dsimp only [t, k]; simp only [hQsub]
  have hE' : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    omega
  have hbr : ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ r ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      ((irredSuppK S.Qstar).card * j₀ ≤ mBox ∧ 48 ≤ mBox ∧ mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hbranch with h1 | ⟨h48, hr6, hW16, hq16⟩
    · exact Or.inl h1
    · exact Or.inr ⟨(card_irredSuppK_mul_le_natDegree S.hQmon S.hQ_large).trans (le_of_lt S.hQdeg_lt),
        h48, hr6, hW16, hq16⟩
  have hw := vdc_walsh_root_le_const_div_pow (K := K) (t_max := t_max) (L_eff := L)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (K_gap := K_gap)
    (t := t) (ω := (irredSuppK S.Qstar).card) (r := r) hL hm1 ht hE' hbr
  rw [hEq]
  calc _ ≤ vdcTailConst t_max L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max L / (m : ℝ) ^ A :=
        hsplit.trans (add_le_add le_rfl hw)
    _ = vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by unfold vdcPowConst; ring

private noncomputable def unifTDualMultiFibreRK {L : ℕ} (h : Fin L → K[X])
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) : ℤ :=
  ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
    let G := condPolyK F₀ F₀' su.1 su.2
    let c := G.leadingCoeff
    let γ := sqrtK c⁻¹
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let c_aff := tdualCaffK c F₁_base isTdiv
    (∏ v ∈ vShiftsAtK h su.2,
      chiSingleHcanK M (tdualShiftK c isTdiv v) (tdualAffineK γ isTdiv c_aff x)) *
    (∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R),
      chiMultiPK_tdual γ isTdiv c_aff M (tdualUShiftsK c isTdiv h su.2) P x)

private theorem abs_unifTDualMultiFibreRK_le_one {L : ℕ} (h : Fin L → K[X])
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) :
    |unifTDualMultiFibreRK h F₀ F₀' F₁_base R x| ≤ 1 := by
  unfold unifTDualMultiFibreRK; dsimp only
  refine abs_finset_prod_le_one_int_30b _ _ (fun _ _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem unifTDualMultiFibreRK_inv {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' F₁_base R : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hsqfR : ∀ side : Bool, ∀ u ∈ uShiftsK h, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' side u)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    unifTDualMultiFibreRK h F₀ F₀' F₁_base R (x.1 + R * t₁, x.2 + R * t₂) =
      unifTDualMultiFibreRK h F₀ F₀' F₁_base R x := by
  unfold unifTDualMultiFibreRK; dsimp only
  refine Finset.prod_congr rfl (fun su hsu => ?_)
  have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
  have hne := hG0 su.1 su.2 hu
  have hc : (condPolyK F₀ F₀' su.1 su.2).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hsqf : sqfullPartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)) ∣ R :=
    dvd_trans (sqfullPartK_tdualModK_dvd hc hne) (hsqfR su.1 su.2 hu)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun v _ => ?_)) (Finset.prod_congr rfl (fun P hP => ?_))
  · rw [tdualAffineK_add_smul]
    exact chiSingleHcanK_periodic hsqf _ (_, _) (dvd_mul_right R _) (dvd_mul_right R _)
  · have hPR : P ∣ R := (Finset.mem_filter.mp hP).2
    have hPmon : P.Monic := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    unfold chiMultiPK_tdual
    exact comp_tdualAffineK_inv_of_periodic_of_dvd hPmon hPR _ _ _ _
      (fun y => chiMultiPK_modByMonic _ _ hPmon y) x t₁ t₂

private theorem muK_tdual_pullback_eq_30b {c : K} (hc : c ≠ 0) (G F₁_base v : K[X]) (x : K[X] × K[X])
    (hnoX : Polynomial.X ∣ G → ¬ (Polynomial.X ∣ F₁_base + v)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK (G ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) =
      - muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  by_cases hXG : Polynomial.X ∣ G
  · have hisT : decide (Polynomial.X ∣ G) = true := decide_eq_true hXG
    have hnoX' : ¬ (Polynomial.X ∣ (F₁_base + Polynomial.X * frobNormMapK x) + v) := by
      rw [show (F₁_base + Polynomial.X * frobNormMapK x) + v = (F₁_base + v) + Polynomial.X * frobNormMapK x by ring,
        dvd_X_add_X_mul_iff]
      exact hnoX hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v true x
    simp only [hisT]
    rw [muK_tdual_star_dvd_K hXG hcinv, ite_eq_right hnoX']
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * (G /ₘ Polynomial.X) := by unfold tdualModK; exact ite_eq_left hXG
    have harg : (Polynomial.C c⁻¹ * (F₁_base + Polynomial.X * frobNormMapK x) + Polynomial.C c⁻¹ * v) ^ 2 +
        Polynomial.X * (Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₁_base true) x) + tdualShiftK c true v) ^ 2 +
          Polynomial.X * (tdualModK c G) ^ 2 := by rw [hpb, ite_eq_left rfl, hM_eq]; ring
    rw [harg]
  · have hisF : decide (Polynomial.X ∣ G) = false := decide_eq_false hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v false x
    simp only [hisF]
    rw [muK_tdual_sharp_K hXG hcinv]
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * G := by unfold tdualModK; exact ite_eq_right hXG
    have harg : (Polynomial.C c⁻¹ * Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) +
          Polynomial.C c⁻¹ * Polynomial.X * v) ^ 2 + Polynomial.X * (Polynomial.C c⁻¹ * G) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c F₁_base false) x) + tdualShiftK c false v) ^ 2 +
          Polynomial.X * (tdualModK c G) ^ 2 := by rw [hpb, ite_eq_right Bool.false_ne_true, hM_eq]; ring
    rw [harg]

private theorem tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv_30b {L : ℕ} {h : Fin L → K[X]}
    {F₀ F₀' F₁_base : K[X]} {α β : ℕ} (Ψ : (K[X] × K[X]) → ZMod 2)
    (hnoX : ¬ NoXDivAtBaseK h F₀ F₀' F₁_base) :
    (∑ x ∈ subBoxK α β 0,
      (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
      signZ2 (Ψ x)) = 0 := by
  unfold NoXDivAtBaseK at hnoX; push Not at hnoX
  obtain ⟨side, u, _, hXG, v, hv, hXv⟩ := hnoX
  obtain ⟨j, hjf, hjv⟩ := Finset.mem_image.mp hv
  have hju : split0K (h j) = u := (Finset.mem_filter.mp hjf).2
  have hsplit_j : h j = u ^ 2 + Polynomial.X * v ^ 2 := by rw [← hju, ← hjv]; exact frobenius_split_exists_K (h j)
  have hmu_zero_of : ∀ (G₀ F₁ : K[X]), Polynomial.X ∣ G₀ + u → Polynomial.X ∣ F₁ + v →
      muK (G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j) = 0 := fun G₀ F₁ hG hF => by
    have hrew : G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j = (G₀ + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2 := by
      rw [hsplit_j, CharTwo.add_sq, CharTwo.add_sq]; ring
    rw [hrew, muK_tdual_star_dvd_K hG one_ne_zero, ite_eq_left hF]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hX_f1v : Polynomial.X ∣ (F₁_base + Polynomial.X * frobNormMapK x) + v := by
    rw [show (F₁_base + Polynomial.X * frobNormMapK x) + v = (F₁_base + v) + Polynomial.X * frobNormMapK x by ring,
      dvd_X_add_X_mul_iff]; exact hXv
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hXG
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀ _ hXG hX_f1v), zero_mul, zero_mul]
  · simp only [↓reduceIte] at hXG
    have hz : (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀' _ hXG hX_f1v)
    rw [hz, mul_zero, zero_mul]

/-- **Per-conductor, shift-uniform T-dual phase-twisted sub-box VdC average bound**:
handles arbitrary distinct nonzero leading coefficients `c_{side,u} = (condPolyK F₀ F₀' side u).leadingCoeff`
directly via `Part30a.subBoxTwistedSumK_tdual_avg_le`, with zero `tdualBadShiftPolyK` in `R`! -/
theorem tdual_unif_subBox_twisted_avg_le_vdc {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {F₀ F₀' F₁_base : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    {m_box j₀ : ℕ}
    (S : UnifTDualSplitK h F₀ F₀' m_box j₀)
    (εof : Bool → K[X] → K[X] → ℤ) (hε_abs : ∀ side u v, |εof side u v| = 1)
    (hsingle : NoXDivAtBaseK h F₀ F₀' F₁_base →
      ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ v ∈ vShiftsAtK h u,
          let G := condPolyK F₀ F₀' side u
          let c := G.leadingCoeff
          let isTdiv := decide (Polynomial.X ∣ G)
          let M := tdualModK c G
          let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
          let w := tdualShiftK c isTdiv v
          muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
            εof side u v * chiSingleHcanK M w y *
              ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    (|((∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x) : ℤ) : ℝ)|) ≤
      unifTDualVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  by_cases hnoX : NoXDivAtBaseK h F₀ F₀' F₁_base
  · have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
    have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R := (list_prod_isCoprime_30b S.hBsR).mul_left S.hQR
    have hPneX_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), P ≠ Polynomial.X := fun P hP =>
      ne_X_of_mem_irredSuppK_of_X_dvd_coprime S.hXR hcop_all.symm (hBpm.mul S.hQmon) hP
    have hPnr_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ S.R) := fun P hP hPR =>
      (prime_of_mem_irredSuppK hP).not_isUnit
        (hcop_all.isUnit_of_dvd' ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2 hPR)
    have hPnb_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ tdualBadShiftPolyK h) := fun P hP hdb => by
      obtain ⟨side, u, hu, hPmem⟩ := S.hsub P hP
      exact hPnr_all P hP (S.hbadR side u hu P hPmem hdb)
    have hsub_su : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))) := by
      intro P hP
      have hPX := hPneX_all P hP
      obtain ⟨side, u, hu, hPmem⟩ := S.hsub P hP
      have hc : (condPolyK F₀ F₀' side u).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG0 side u hu)
      refine ⟨(side, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
      exact (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 side u hu) hPX).mpr hPmem
    let suOf : K[X] → Bool × K[X] := fun P =>
      if hex : ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))
      then Classical.choose hex else (false, 0)
    let cOf : K[X] → K := fun P => (condPolyK F₀ F₀' (suOf P).1 (suOf P).2).leadingCoeff
    let compγ : K[X] → K := fun P => sqrtK (cOf P)⁻¹
    let compIsTdiv : K[X] → Bool := fun P => decide (Polynomial.X ∣ condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compCaff : K[X] → K[X] × K[X] := fun P => tdualCaffK (cOf P) F₁_base (compIsTdiv P)
    let compM : K[X] → K[X] := fun P => tdualModK (cOf P) (condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compU : K[X] → Finset K[X] := fun P => tdualUShiftsK (cOf P) (compIsTdiv P) h (suOf P).2
    have hPdvd_cond : ∀ (side : Bool) (u : K[X]), u ∈ uShiftsK h → ∀ P,
        P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' side u).leadingCoeff (condPolyK F₀ F₀' side u))) →
        P ∣ condPolyK F₀ F₀' side u := by
      intro side u hu P hP
      have hne := hG0 side u hu
      have hc : (condPolyK F₀ F₀' side u).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      have hMm := tdualModK_monic hc rfl
      have hP1 : P ∣ tdualModK (condPolyK F₀ F₀' side u).leadingCoeff (condPolyK F₀ F₀' side u) :=
        ((mem_irredSuppK_iff hMm.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
      have hP2 : P ∣ Polynomial.C (condPolyK F₀ F₀' side u).leadingCoeff⁻¹ * condPolyK F₀ F₀' side u := by
        rw [C_inv_mul_eq_tdualModK]; exact dvd_mul_of_dvd_right hP1 _
      exact (isCoprime_C_of_ne_zero (inv_ne_zero hc)).symm.dvd_of_dvd_mul_left hP2
    have hcond_uniq : ∀ (P : K[X]) (s₁ s₂ : Bool) (u₁ u₂ : K[X]),
        u₁ ∈ uShiftsK h → u₂ ∈ uShiftsK h → ¬ (P ∣ S.R) →
        P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' s₁ u₁).leadingCoeff (condPolyK F₀ F₀' s₁ u₁))) →
        P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' s₂ u₂).leadingCoeff (condPolyK F₀ F₀' s₂ u₂))) →
        s₁ = s₂ ∧ u₁ = u₂ := by
      intro P s₁ s₂ u₁ u₂ hu₁ hu₂ hPnr h1 h2
      have hd1 := hPdvd_cond s₁ u₁ hu₁ P h1
      have hd2 := hPdvd_cond s₂ u₂ hu₂ P h2
      have hPX : P ≠ Polynomial.X := fun hX => hPnr (hX ▸ S.hXR)
      have hc1 : (condPolyK F₀ F₀' s₁ u₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG0 s₁ u₁ hu₁)
      have hP1m : P ∈ irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' s₁ u₁))) :=
        (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc1 (hG0 s₁ u₁ hu₁) hPX).mp h1
      by_cases hs : s₁ = s₂
      · subst hs; refine ⟨rfl, ?_⟩
        by_contra hne
        have hsum : u₁ + u₂ = condPolyK F₀ F₀' s₁ u₁ + condPolyK F₀ F₀' s₁ u₂ := by
          unfold condPolyK
          calc u₁ + u₂ = ((if s₁ then F₀' else F₀) + (if s₁ then F₀' else F₀)) + (u₁ + u₂) := by
                rw [add_self_polyK, zero_add]
            _ = _ := by ring
        have hPb : P ∣ tdualBadShiftPolyK h :=
          dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_tdualBadShiftPolyK_of_ne_uShift hu₁ hu₂ hne)
        exact hPnr (S.hbadR s₁ u₁ hu₁ P hP1m hPb)
      · exfalso
        cases s₁ <;> cases s₂
        · exact hs rfl
        · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₁ hu₂ (Or.inl (hG0 false u₁ hu₁)) hd1 hd2) S.hcrossR)
        · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₂ hu₁ (Or.inl (hG0 false u₂ hu₂)) hd2 hd1) S.hcrossR)
        · exact hs rfl
    have hdisj : ∀ su₁ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ su₂ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, su₁ ≠ su₂ →
        Disjoint ((irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su₁.1 su₁.2).leadingCoeff
            (condPolyK F₀ F₀' su₁.1 su₁.2)))).filter (fun P => ¬ (P ∣ S.R)))
          ((irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su₂.1 su₂.2).leadingCoeff
            (condPolyK F₀ F₀' su₂.1 su₂.2)))).filter (fun P => ¬ (P ∣ S.R))) := by
      intro su₁ hsu₁ su₂ hsu₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
      have ⟨hs, hu⟩ := hcond_uniq P su₁.1 su₂.1 su₁.2 su₂.2
        (Finset.mem_product.mp hsu₁).2 (Finset.mem_product.mp hsu₂).2
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      exact hne (Prod.ext hs hu)
    have hunion : ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).biUnion (fun su =>
        (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff
          (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R))) =
        irredSuppK (S.Bs.prod * S.Qstar) := by
      ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨⟨side, u⟩, hsu, hPmem, hPnr⟩
        have hu : u ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
        have hPX : P ≠ Polynomial.X := fun h => hPnr (h ▸ S.hXR)
        have hc : (condPolyK F₀ F₀' side u).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG0 side u hu)
        have hPcg := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 side u hu) hPX).mp hPmem
        have hdvd : P ∣ S.Bs.prod * S.Qstar := by
          rcases S.hcover side u hu P hPcg with hR' | hB' | hQ'
          · exact absurd hR' hPnr
          · exact dvd_mul_of_dvd_left hB' _
          · exact dvd_mul_of_dvd_right hQ' _
        exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
      · intro hP; obtain ⟨su, hsu, hPmem⟩ := hsub_su P hP; exact ⟨su, hsu, hPmem, hPnr_all P hP⟩
    have hsu_eq : ∀ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff
          (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)), suOf P = su := by
      intro su hsu P hP; have hm := Finset.mem_filter.mp hP
      have hex : ∃ w ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' w.1 w.2).leadingCoeff
            (condPolyK F₀ F₀' w.1 w.2))) := ⟨su, hsu, hm.1⟩
      have hspec := Classical.choose_spec hex
      rw [show suOf P = Classical.choose hex by dsimp only [suOf]; rw [dite_eq_left hex]]
      have ⟨hs, hu⟩ := hcond_uniq P (Classical.choose hex).1 su.1 (Classical.choose hex).2 su.2
        (Finset.mem_product.mp hspec.1).2 (Finset.mem_product.mp hsu).2 hm.2 hspec.2 hm.1
      exact Prod.ext hs hu
    have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        compγ P ≠ 0 ∧ P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
        (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁ + w₂)) := by
      intro P hP
      have hex := hsub_su P hP
      have hspec : suOf P ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h ∧
          P ∈ irredSuppK (sqfreePartK (compM P)) := by
        dsimp only [suOf, compM, cOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have hu := (Finset.mem_product.mp hspec.1).2
      have hne := hG0 (suOf P).1 (suOf P).2 hu
      have hc : cOf P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      have hcinv : (cOf P)⁻¹ ≠ 0 := inv_ne_zero hc
      have hMm := tdualModK_monic hc rfl
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hPX := hPneX_all P hP
      have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
      refine ⟨fun h0 => hcinv ((sqrtK_eq_zero_iff _).mp h0),
        (dvd_iff_multK_pos hPmon hPpr hMm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1),
        fun hsq => by
          have hm1 : multK (compM P) P = 1 := hmem.2
          have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPmon hPpr hMm.ne_zero 2).mp hsq
          omega,
        Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _,
        Finset.card_image_le.trans (vShiftsAtK_card_le h _),
        fun w₁ hw₁ w₂ hw₂ hne' hd => ?_⟩
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hvne : v₁ ≠ v₂ := fun heq => hne' (by rw [heq])
      have hd_v : P ∣ v₁ + v₂ := by
        cases htd : compIsTdiv P
        · simp only [htd, tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hd
          rw [show Polynomial.C (cOf P)⁻¹ * Polynomial.X * v₁ + Polynomial.C (cOf P)⁻¹ * Polynomial.X * v₂ =
              (Polynomial.C (cOf P)⁻¹ * Polynomial.X) * (v₁ + v₂) by ring] at hd
          have hcopCX : IsCoprime (Polynomial.C (cOf P)⁻¹ * Polynomial.X) P :=
            (isCoprime_C_of_ne_zero hcinv).mul_left (isCoprime_X_of_monic_irred_ne_X hPmon hPpr.irreducible hPX)
          exact hcopCX.symm.dvd_of_dvd_mul_left hd
        · simp only [htd, tdualShiftK, ↓reduceIte] at hd
          rw [← mul_add] at hd
          exact (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hd
      exact hPnb_all P hP (dvd_trans hd_v (dvd_tdualBadShiftPolyK_of_ne_vShift hu hv₁ hv₂ hvne))
    let ε : ℤ := ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
      ∏ v ∈ vShiftsAtK h su.2, (- εof su.1 su.2 v)
    have hε1 : |ε| = 1 := by
      unfold ε; rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun su _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun v _ => by rw [abs_neg, hε_abs]))
    have hpt : ∀ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x) =
        ε * (unifTDualMultiFibreRK h F₀ F₀' F₁_base S.R x *
          (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x * signZ2 (Ψ x)) := by
      intro x hx
      have hcore :
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) =
          ε * (unifTDualMultiFibreRK h F₀ F₀' F₁_base S.R x *
            (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) := by
        rw [prod_muK_eq_prod_uShifts hinj, prod_muK_eq_prod_uShifts hinj]
        have hpair_prod :
            (∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u,
              muK ((F₀ + u) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) *
            (∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u,
              muK ((F₀' + u) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) =
            ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, ∏ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 +
                Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) := by
          rw [Finset.prod_product, Fintype.prod_bool, mul_comm]; rfl
        rw [hpair_prod]
        have hfib_eq : ∀ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
            (∏ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 +
                Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) =
            (∏ v ∈ vShiftsAtK h su.2, (- εof su.1 su.2 v)) *
            ((∏ v ∈ vShiftsAtK h su.2,
                chiSingleHcanK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) *
             (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => P ∣ S.R),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x)) *
            (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) := by
          intro su hsu; have hu := (Finset.mem_product.mp hsu).2
          have hc : (condPolyK F₀ F₀' su.1 su.2).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG0 su.1 su.2 hu)
          have hinj_sh : ∀ isTdiv, Function.Injective (tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff isTdiv) := fun isTdiv a b hab => by
            cases isTdiv
            · simp only [tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hab
              exact mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) Polynomial.X_ne_zero) hab
            · simp only [tdualShiftK, ↓reduceIte] at hab
              exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hab
          have hv_eq : ∀ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) =
              (- εof su.1 su.2 v) *
                chiSingleHcanK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) *
                ∏ P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))),
                  chiMultiPK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                    {tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                    (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                      (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) := fun v hv => by
            rw [muK_tdual_pullback_eq_30b hc (condPolyK F₀ F₀' su.1 su.2) F₁_base v x
              (fun hXG => hnoX su.1 su.2 hu hXG v hv),
              hsingle hnoX x hx su.1 su.2 hu v hv]; simp only [neg_mul]
          have hmerge : ∀ P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))),
              (∏ v ∈ vShiftsAtK h su.2,
                chiMultiPK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  {tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                  (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) =
              chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x := fun P _ => by
            unfold chiMultiPK_tdual tdualUShiftsK
            rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _),
              Finset.prod_image (fun a _ b _ hab => hinj_sh _ hab)]
          rw [Finset.prod_congr rfl hv_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_comm, Finset.prod_congr rfl hmerge,
            ← Finset.prod_filter_mul_prod_filter_not
                (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))) (fun P => P ∣ S.R)]
          simp only [mul_assoc]
        have hnonR_eq :
            (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
            (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x := by
          have h1 : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs.prod * S.Qstar) x := by
            unfold chiProdK_tdual; rw [← hunion, Finset.prod_biUnion hdisj]
            exact Finset.prod_congr rfl (fun su hsu => Finset.prod_congr rfl (fun P hP => by
              dsimp only [compγ, compIsTdiv, compCaff, compM, compU, cOf]; rw [hsu_eq su hsu P hP]))
          rw [h1, chiProdK_tdual_mul_30b _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
            (list_prod_isCoprime_30b S.hBsQ), chiProdK_tdual_list_prod_30b _ _ _ _ _ x S.hBs_mon S.hBs_pw]
          have hlist : (S.Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod =
              ∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x := by
            rw [← List.prod_ofFn]; congr 1
            exact List.ext_getElem (by simp) (fun i _ _ => by simp)
          rw [hlist]
        rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR_eq]
        have hε_def : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, ∏ v ∈ vShiftsAtK h su.2, -εof su.1 su.2 v) = ε := rfl
        have hR_def : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
            ((∏ v ∈ vShiftsAtK h su.2,
                chiSingleHcanK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) *
             (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => P ∣ S.R),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x))) =
            unifTDualMultiFibreRK h F₀ F₀' F₁_base S.R x := rfl
        rw [hε_def, hR_def]; ring
      rw [hcore]; ring
    let data : TDualFibreSplitDataK K := {
      α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
      R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
      fR := unifTDualMultiFibreRK h F₀ F₀' F₁_base S.R,
      compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff, compM := compM, compU := compU,
      hRm := S.hRm, hXR := S.hXR,
      hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
      hfR_abs := abs_unifTDualMultiFibreRK_le_one h F₀ F₀' F₁_base S.R,
      hfR_inv := unifTDualMultiFibreRK_inv hG0 S.hsqfR,
      hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
      hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
      hcopRB := fun r => (S.hBsR _ (List.getElem_mem r.2)).symm,
      hQmon := S.hQmon, hQsqf := S.hQsqf,
      hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
      hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
      hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
      hQ_γ := fun P hP => by
        have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
        exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩)).1,
      hB_γ := fun r P hP => by
        have hBr := List.getElem_mem r.2
        have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
          (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
        exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩)).1,
      hQ_good := fun P hP => by
        have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
        obtain ⟨_, h1, h2, h3, h4, h5⟩ := hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩)
        exact ⟨h1, h2, S.hQ_large P hP, h3, h4, h5⟩,
      hB_U := fun r P hP => by
        have hBr := List.getElem_mem r.2
        have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
          (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
        exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩)).2.2.2.2.1 }
    have hsum_abs : |∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x)| = |subBoxTwistedSumK_tdual data Ψ| := by
      have hsum_eq : (∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          signZ2 (Ψ x)) = ε * subBoxTwistedSumK_tdual data Ψ := by
        unfold subBoxTwistedSumK_tdual; rw [Finset.mul_sum]; exact Finset.sum_congr rfl hpt
      rw [hsum_eq, abs_mul, hε1, one_mul]
    have havg := subBoxTwistedSumK_tdual_avg_le data hΨ
    have hmBox : data.mBox = m_box := hαβ
    rw [← Int.cast_abs, hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
    rw [← Int.cast_abs] at havg
    have havg' : ((|subBoxTwistedSumK_tdual data Ψ| : ℤ) : ℝ) / (qK K : ℝ) ^ m_box ≤
        (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
          (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by simpa [hmBox] using havg
    refine havg'.trans_eq ?_
    unfold unifTDualVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
      TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
      TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
    simp only [hmBox]; rfl
  · rw [tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv_30b Ψ hnoX, Int.cast_zero, abs_zero]
    exact mul_nonneg (unifTDualVdCRhsK_nonneg S) (by positivity)

/-- Single-factor CRT split for Step 2 Even (`deg G = m`, `v.natDegree < m`). -/
private theorem even_single_crt_tdual_30b {m : ℕ} (hm : 2 ≤ m) (a₀ : K)
    {G v : K[X]} (hGm : G.Monic) (hGd : G.natDegree = m) (hvd : v.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1)) :
    let c := G.leadingCoeff
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c (Polynomial.C a₀) isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      oddInfSignK K M.natDegree * chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  have hc1 : G.leadingCoeff = 1 := hGm.leadingCoeff
  simp only [hc1]
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK 1 G
  set y := tdualAffineK (sqrtK (1 : K)⁻¹) isTdiv (tdualCaffK 1 (Polynomial.C a₀) isTdiv) x
  set w := tdualShiftK 1 isTdiv v
  have hMm : M.Monic := tdualModK_monic one_ne_zero hc1
  have hMd : M.natDegree = if Polynomial.X ∣ G then m - 1 else m := by rw [tdualModK_natDegree one_ne_zero hc1, hGd]
  have hMpos : 1 ≤ M.natDegree := by rw [hMd]; split_ifs <;> omega
  have hF1v_deg : (Polynomial.C a₀ + Polynomial.X * frobNormMapK x + v).natDegree ≤ m - 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hdeg_le : (frobNormMapK y + w).natDegree ≤ M.natDegree := by
    rw [frobNormMapK_tdualAffineK_add_shift, inv_one, map_one, one_mul, one_mul, hMd]
    by_cases hXG : Polynomial.X ∣ G
    · have hTd : isTdiv = true := decide_eq_true hXG
      simp only [hTd, hXG, ↓reduceIte]; exact hF1v_deg
    · have hTd : isTdiv = false := decide_eq_false hXG
      simp only [hTd, hXG, Bool.false_eq_true, ↓reduceIte]
      exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW =>
    muK_frob_single_odd hMpos hdeg_le hMm rfl hcop hW)

/-- **Moving-shift Single-factor CRT split for Step 2 Odd**: puts `v` (`v.natDegree < m`) into the
base `F₁_base + v` (which remains monic of degree `m`), so **no** `v.natDegree ≤ m - 2 * κ₀` is needed! -/
private theorem odd_single_crt_tdual_unif_K {m κ₀ : ℕ} (_hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    {F₁_base G v : K[X]} (hF1m : F₁_base.Monic) (hF1d : F₁_base.natDegree = m)
    (hGne : G ≠ 0) (hGge : m + 1 - κ₀ ≤ G.natDegree) (hGle : G.natDegree ≤ m)
    (hvd : v.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀)) :
    let c := G.leadingCoeff
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      (if Polynomial.X ∣ G then evenInfSignK (F₁_base + v) (Polynomial.C c * M)
       else evenInfSignK (Polynomial.X * (F₁_base + v)) (Polynomial.C c * M)) *
        chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set m_box := m - 2 * κ₀
  set c := G.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hGne
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK c G
  set y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
  set w := tdualShiftK c isTdiv v
  have hMm : M.Monic := tdualModK_monic hc rfl
  have hMd : M.natDegree = if Polynomial.X ∣ G then G.natDegree - 1 else G.natDegree := tdualModK_natDegree hc rfl
  have hF1v_lt : v.degree < F₁_base.degree := by
    rw [Polynomial.degree_eq_natDegree hF1m.ne_zero, hF1d]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
  have hF1vm : (F₁_base + v).Monic := hF1m.add_of_left hF1v_lt
  have hF1vd : (F₁_base + v).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hF1d]; exact hvd), hF1d]
  have hXfx_deg : (Polynomial.X * frobNormMapK x).natDegree ≤ m_box := by
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hcinv2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc)
  have hcc2 : Polynomial.C (c⁻¹ ^ 2) * (Polynomial.C c) ^ 2 = 1 := by
    rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one]
  have hcc1 : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v isTdiv x
    by_cases hXG : Polynomial.X ∣ G
    · have hisT : isTdiv = true := decide_eq_true hXG
      have hMd' : M.natDegree = G.natDegree - 1 := by rw [hMd, ite_eq_left hXG]
      set δ := Polynomial.X * frobNormMapK x
      have hF0_eq : Polynomial.C c⁻¹ * ((F₁_base + v) + δ) = frobNormMapK y + w := by
        rw [hpb, hisT, ite_eq_left rfl]; dsimp only [δ]; ring
      have hcop' : IsCoprime ((F₁_base + v) + δ) M := by
        have hsc : (F₁_base + v) + δ = Polynomial.C c * (frobNormMapK y + w) := by
          rw [← hF0_eq, ← mul_assoc, hcc1, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
      have hmu_eq : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK (((F₁_base + v) + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [← muK_C_mul hcinv2 (((F₁_base + v) + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2)]
        congr 1; rw [← hF0_eq, mul_pow, mul_pow, Polynomial.C_pow]
        rw [Polynomial.C_pow] at hcc2; linear_combination -(Polynomial.X * M ^ 2) * hcc2
      rw [hmu_eq, ite_eq_left hXG]; rw [← hF0_eq] at hW ⊢
      exact muK_frob_single_even hF1vm hF1vd hc hMm hMd' rfl (by omega)
        (by dsimp only [m_box] at hXfx_deg; omega) hcop' hW
    · have hisF : isTdiv = false := decide_eq_false hXG
      have hMd' : M.natDegree = G.natDegree := by rw [hMd, ite_eq_right hXG]
      set F_base_sh := Polynomial.X * (F₁_base + v)
      set δ := Polynomial.X * (Polynomial.X * frobNormMapK x)
      have hFb_sh_mon : F_base_sh.Monic := Polynomial.monic_X.mul hF1vm
      have hFb_sh_deg : F_base_sh.natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hF1vm.ne_zero, Polynomial.natDegree_X, hF1vd]; omega
      have hδ_sh_deg : δ.natDegree ≤ m_box + 1 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
      have hF0_eq : Polynomial.C c⁻¹ * (F_base_sh + δ) = frobNormMapK y + w := by
        rw [hpb, hisF, ite_eq_right Bool.false_ne_true]; dsimp only [F_base_sh, δ]; ring
      have hcop' : IsCoprime (F_base_sh + δ) M := by
        have hsc : F_base_sh + δ = Polynomial.C c * (frobNormMapK y + w) := by
          rw [← hF0_eq, ← mul_assoc, hcc1, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
      have hmu_eq : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK ((F_base_sh + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [← muK_C_mul hcinv2 ((F_base_sh + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2)]
        congr 1; rw [← hF0_eq, mul_pow, mul_pow, Polynomial.C_pow]
        rw [Polynomial.C_pow] at hcc2; linear_combination -(Polynomial.X * M ^ 2) * hcc2
      rw [hmu_eq, ite_eq_right hXG]; rw [← hF0_eq] at hW ⊢
      exact muK_frob_single_even hFb_sh_mon hFb_sh_deg hc hMm hMd' rfl (by omega)
        (by dsimp only [m_box] at hδ_sh_deg; omega) hcop' hW)

/-- Builder for `UnifTDualSplitK`: constructs the shift-uniform T-dual split `(R, Bs, Qstar)`
with **zero** `tdualBadShiftPolyK` absorbed into `R`, whenever `¬ HasLargeBadShiftPrimeStep2K`
holds for both `F₀` and `F₀'`. -/
private theorem build_unifTDualSplit_and_bound {L E₂ m d_min mBox j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hL : 1 ≤ L) (hm48 : 48 ≤ mBox) (hmBox_le : mBox ≤ m)
    (hK1 : 1 ≤ K_gap) (_hj2_1 : 1 ≤ j₂) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ mBox)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ mBox / 6)
    (hd_min_ge : 1 + L ^ 2 * D_cr + hstar + D₀ + (mBox + 1) / 2 ≤ d_min)
    (hpack_fit : (4 * L + 1) * (m - mBox + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {F₀ F₀' : K[X]}
    (hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      condPolyK F₀ F₀' side u ≠ 0 ∧ d_min ≤ (condPolyK F₀ F₀' side u).natDegree ∧
      (condPolyK F₀ F₀' side u).natDegree ≤ m)
    (hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h, (sqfullPartK (condPolyK F₀ F₀' side u)).natDegree ≤ hstar)
    (hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h, (j0SmoothSqfK j₂ (condPolyK F₀ F₀' side u)).natDegree ≤ D₀)
    (hnotop : ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ P ∈ irredSuppK (condPolyK F₀ F₀' side u),
      ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m))
    (hnomid : ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ P ∈ irredSuppK (condPolyK F₀ F₀' side u),
      ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2))
    (hnobad0 : ¬ HasLargeBadShiftPrimeStep2K h j₂ F₀)
    (hnobad1 : ¬ HasLargeBadShiftPrimeStep2K h j₂ F₀')
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀ F₀') :
    ∃ S : UnifTDualSplitK h F₀ F₀' mBox j₂,
      unifTDualVdCRhsK S ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold HasLargeBadShiftPrimeStep2K at hnobad0 hnobad1; push Not at hnobad0 hnobad1
  have hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0 := fun side u hu => (hG_props side u hu).1
  have hcross_deg : (crossGcdPolyK h F₀ F₀').natDegree ≤ L ^ 2 * D_cr :=
    crossGcdPolyK_natDegree_le_of_not_bad (fun u hu => ⟨hG_ne false u hu, hG_ne true u hu⟩) hcross
  set Base := Polynomial.X * crossGcdPolyK h F₀ F₀'
  have hBase_mon : Base.Monic := Polynomial.monic_X.mul (crossGcdPolyK_monic h F₀ F₀')
  have hBase_deg : Base.natDegree ≤ 1 + L ^ 2 * D_cr :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
  set SU := (Finset.univ : Finset Bool) ×ˢ uShiftsK h
  have hSU_card : SU.card ≤ 2 * L := by
    dsimp only [SU]; rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (uShiftsK_card_le h)
  set S_lp := SU.biUnion (fun su =>
    (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
      (fun P => j₂ < P.natDegree ∧ ¬ (P ∣ Base)))
  set U_sm := SU.biUnion (fun su =>
    (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
      (fun P => P.natDegree ≤ j₂))
  set R := Base * (∏ su ∈ SU, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))) * (∏ P ∈ U_sm, P)
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ U_sm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_pr : ∀ P ∈ U_sm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hRmon : R.Monic :=
    (hBase_mon.mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ hU_mon)
  have hRdeg : R.natDegree ≤ 1 + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ := by
    have h1 : (∏ su ∈ SU, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))).natDegree ≤ 2 * L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _su ∈ SU, hstar := Finset.sum_le_sum (fun su hsu => by
            have hu := (Finset.mem_product.mp hsu).2
            rw [sqfullPartK_monicizePolyK (hG_ne su.1 su.2 hu)]; exact hsqf su.1 su.2 hu)
        _ = SU.card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * L * hstar := Nat.mul_le_mul_right _ hSU_card
    have h2 : (∏ P ∈ U_sm, P).natDegree ≤ 2 * L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ hU_mon]
      calc ∑ P ∈ U_sm, P.natDegree
          ≤ ∑ su ∈ SU, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
              (fun P => P.natDegree ≤ j₂), P.natDegree := sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
        _ ≤ ∑ _su ∈ SU, D₀ := Finset.sum_le_sum (fun su hsu => by
            have hu := (Finset.mem_product.mp hsu).2
            have hdeg_sm : (j0SmoothSqfK j₂ (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))).natDegree =
                ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
                  (fun P => P.natDegree ≤ j₂), P.natDegree := by
              unfold j0SmoothSqfK
              exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
            rw [← hdeg_sm, j0SmoothSqfK_monicizePolyK j₂ (hG_ne su.1 su.2 hu)]; exact hsm su.1 su.2 hu)
        _ = SU.card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * L * D₀ := Nat.mul_le_mul_right _ hSU_card
    calc R.natDegree ≤ (Base * ∏ su ∈ SU, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Polynomial.natDegree_mul_le
      _ ≤ Base.natDegree + (∏ su ∈ SU, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ _ := by omega
  have hnobad_side : ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ P ∈ irredSuppK (condPolyK F₀ F₀' side u),
      j₂ < P.natDegree → ¬ (P ∣ tdualBadShiftPolyK h) := fun side u hu P hP hgt => by
    cases side
    · exact hnobad0 u hu P hP hgt
    · exact hnobad1 u hu P hP hgt
  have hcop_PR : ∀ P ∈ S_lp, IsCoprime P R := fun P hP => by
    obtain ⟨su₁, hsu₁, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu₁ := (Finset.mem_product.mp hsu₁).2
    obtain ⟨hPsf, hPgt, hPnb⟩ := Finset.mem_filter.mp hPm
    have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    rcases hPpr.dvd_or_dvd hd with h1 | hsm'
    · rcases hPpr.dvd_or_dvd h1 with hbase | hsq
      · exact hPnb hbase
      · obtain ⟨su₂, hsu₂, hPw⟩ := prime_dvd_finset_prod_30b hPpr hsq
        have hu₂ := (Finset.mem_product.mp hsu₂).2
        have hM2 := monicizePolyK_monic (hG_ne su₂.1 su₂.2 hu₂)
        have hPw2 : P ^ 2 ∣ monicizePolyK (condPolyK F₀ F₀' su₂.1 su₂.2) := by
          unfold sqfullPartK at hPw
          obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hPw
          have hQf := Finset.mem_filter.mp hQm
          have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
            hPpr (prime_of_mem_irredSuppK hQf.1) (hPpr.dvd_of_dvd_pow hPQ)
          subst heq; exact (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mpr hQf.2
        have hd1 : P ∣ condPolyK F₀ F₀' su₁.1 su₁.2 := (monicizePolyK_dvd_iff (hG_ne su₁.1 su₁.2 hu₁)).mp
          ((mem_irredSuppK_iff (monicizePolyK_monic (hG_ne su₁.1 su₁.2 hu₁)).ne_zero).mp
            (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
        have hd2 : P ∣ condPolyK F₀ F₀' su₂.1 su₂.2 :=
          (monicizePolyK_dvd_iff (hG_ne su₂.1 su₂.2 hu₂)).mp (dvd_trans ⟨P, sq P⟩ hPw2)
        by_cases hseq : su₁.1 = su₂.1
        · by_cases hueq : su₁.2 = su₂.2
          · have hsu_eq : su₁ = su₂ := Prod.ext hseq hueq; subst hsu_eq
            have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
            have hm2 := (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mp hPw2
            omega
          · have hsum : su₁.2 + su₂.2 = condPolyK F₀ F₀' su₁.1 su₁.2 + condPolyK F₀ F₀' su₁.1 su₂.2 := by
              unfold condPolyK
              calc su₁.2 + su₂.2 = ((if su₁.1 then F₀' else F₀) + (if su₁.1 then F₀' else F₀)) + (su₁.2 + su₂.2) := by
                    rw [add_self_polyK, zero_add]
                _ = _ := by ring
            have hPb : P ∣ tdualBadShiftPolyK h :=
              dvd_trans (hsum ▸ dvd_add hd1 (hseq ▸ hd2)) (dvd_tdualBadShiftPolyK_of_ne_uShift hu₁ hu₂ hueq)
            have hPin : P ∈ irredSuppK (condPolyK F₀ F₀' su₁.1 su₁.2) := by
              rw [← irredSuppK_monicizePolyK (hG_ne su₁.1 su₁.2 hu₁)]; exact (mem_irredSuppK_sqfreePartK.mp hPsf).1
            exact hnobad_side su₁.1 su₁.2 hu₁ P hPin hPgt hPb
        · cases hs1 : su₁.1 <;> cases hs2 : su₂.1
          · exact hseq (hs1.trans hs2.symm)
          · rw [hs1] at hd1; rw [hs2] at hd2
            exact hPnb (dvd_mul_of_dvd_right (dvd_crossGcdPolyK hu₁ hu₂ (Or.inl (hG_ne false su₁.2 hu₁)) hd1 hd2) _)
          · rw [hs1] at hd1; rw [hs2] at hd2
            exact hPnb (dvd_mul_of_dvd_right (dvd_crossGcdPolyK hu₂ hu₁ (Or.inl (hG_ne false su₂.2 hu₂)) hd2 hd1) _)
          · exact hseq (hs1.trans hs2.symm)
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hsm'
      have hQdeg : Q.natDegree ≤ j₂ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have hMm := monicizePolyK_monic (hG_ne su.1 su.2 hu)
    refine (Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hMm.ne_zero).mp hPsf).2.2 hMm.ne_zero).trans ?_
    rw [monicizePolyK_natDegree (hG_ne su.1 su.2 hu)]; exact (hG_props su.1 su.2 hu).2.2
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP h1 => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu := (Finset.mem_product.mp hsu).2
    have hPsf : P ∈ irredSuppK (condPolyK F₀ F₀' su.1 su.2) := by
      rw [← irredSuppK_monicizePolyK (hG_ne su.1 su.2 hu)]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact hnotop su.1 su.2 hu P hPsf h1
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) := fun P hP h1 => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu := (Finset.mem_product.mp hsu).2
    have hPsf : P ∈ irredSuppK (condPolyK F₀ F₀' su.1 su.2) := by
      rw [← irredSuppK_monicizePolyK (hG_ne su.1 su.2 hu)]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact hnomid su.1 su.2 hu P hPsf h1
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m := by
    calc (∑ P ∈ S_lp, P.natDegree)
        ≤ ∑ su ∈ SU, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
            (fun P => j₂ < P.natDegree ∧ ¬ (P ∣ Base)), P.natDegree := sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
      _ ≤ ∑ _su ∈ SU, m := Finset.sum_le_sum (fun su hsu => by
          have hu := (Finset.mem_product.mp hsu).2
          set M := monicizePolyK (condPolyK F₀ F₀' su.1 su.2); set Ssf := irredSuppK (sqfreePartK M)
          have hMm := monicizePolyK_monic (hG_ne su.1 su.2 hu)
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK M).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK, Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ M.natDegree := Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK M, monic_eq_sqfreePartK_mul_sqfullPartK hMm⟩ hMm.ne_zero
            _ ≤ m := by rw [monicizePolyK_natDegree (hG_ne su.1 su.2 hu)]; exact (hG_props su.1 su.2 hu).2.2)
      _ = SU.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * L * m := Nat.mul_le_mul_right m hSU_card
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (uShiftsK_card_pos hL h)
    set M := monicizePolyK (condPolyK F₀ F₀' false u₀)
    have hMm := monicizePolyK_monic (hG_ne false u₀ hu₀)
    set Ssf := irredSuppK (sqfreePartK M)
    set S₁ := Ssf.filter (fun P => j₂ < P.natDegree ∧ ¬ (P ∣ Base))
    have htot : M.natDegree = (sqfullPartK M).natDegree + ∑ P ∈ Ssf, P.natDegree := by
      have h1 : M = sqfreePartK M * sqfullPartK M := monic_eq_sqfreePartK_mul_sqfullPartK hMm
      have h2 : M.natDegree = (sqfreePartK M).natDegree + (sqfullPartK M).natDegree := by
        conv_lhs => rw [h1]
        exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
      have h3 : (sqfreePartK M).natDegree = ∑ P ∈ Ssf, P.natDegree := by
        rw [sqfreePartK_eq_prod_irredSuppK]
        exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
      omega
    have hbase_le : (∑ P ∈ Ssf.filter (fun P => P ∣ Base), P.natDegree) ≤ Base.natDegree := by
      have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
        (S := Ssf.filter (fun P => P ∣ Base))
        (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
        (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1) Base).mpr
        (fun _ hP => (Finset.mem_filter.mp hP).2)) hBase_mon.ne_zero
      rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
    have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₂), P.natDegree) ≤ D₀ := by
      have hdeg_sm : (j0SmoothSqfK j₂ M).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₂), P.natDegree := by
        unfold j0SmoothSqfK
        exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [← hdeg_sm, j0SmoothSqfK_monicizePolyK j₂ (hG_ne false u₀ hu₀)]; exact hsm false u₀ hu₀
    have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₂) ∪ Ssf.filter (fun P => P ∣ Base) := fun P hP => by
      by_cases h1 : P.natDegree ≤ j₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
      · by_cases h2 : P ∣ Base
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
    have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₂), P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P ∣ Base), P.natDegree) := by
      have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
      have h2 := Finset.sum_union_inter (s₁ := S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₂))
        (s₂ := Ssf.filter (fun P => P ∣ Base)) (f := Polynomial.natDegree)
      have h3 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₂)) (f := Polynomial.natDegree)
      omega
    have hS1_le : ∑ P ∈ S₁, P.natDegree ≤ ∑ P ∈ S_lp, P.natDegree :=
      Finset.sum_le_sum_of_subset (fun P hP => Finset.mem_biUnion.mpr ⟨(false, u₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu₀⟩, hP⟩)
    have hsqM : (sqfullPartK M).natDegree ≤ hstar := by
      rw [sqfullPartK_monicizePolyK (hG_ne false u₀ hu₀)]; exact hsqf false u₀ hu₀
    have hMd : d_min ≤ M.natDegree := by
      rw [monicizePolyK_natDegree (hG_ne false u₀ hu₀)]; exact (hG_props false u₀ hu₀).2.1
    omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ mBox :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let Ps := (S_lp \ T).toList
  let Bs := greedyBinPackK (mBox - j₂) Ps
  let Qstar := ∏ P ∈ T, P
  have hPsmem : ∀ P ∈ Ps, P ∈ S_lp \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  let S : UnifTDualSplitK h F₀ F₀' mBox j₂ := {
    R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRmon,
    hXR := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
    hRdeg := by omega,
    hbadR := fun side u hu P hP hPb => by
      have hPin : P ∈ irredSuppK (condPolyK F₀ F₀' side u) := by
        rw [← irredSuppK_monicizePolyK (hG_ne side u hu)]; exact (mem_irredSuppK_sqfreePartK.mp hP).1
      have hle : P.natDegree ≤ j₂ := by
        by_contra hgt; push Not at hgt; exact hnobad_side side u hu P hPin hgt hPb
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_biUnion.mpr ⟨(side, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.mpr ⟨hP, hle⟩⟩)) _,
    hcrossR := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
    hsqfR := fun side u hu => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (f := fun su : Bool × K[X] => sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))
        (a := (side, u)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩)) _) _,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hcop_PR P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hS_mon Q (hTsub hQ)) (hPs_pr P hP) (hS_pr Q (hTsub hQ)) hd)))),
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) B hB
      omega,
    hQmon := hQmon,
    hQsqf := squarefree_of_monic_prod_primes_K T (fun P hP => hS_mon P (hTsub hP)) (fun P hP => hS_pr P (hTsub hP)),
    hQR := IsCoprime.prod_left (fun P hP => hcop_PR P (hTsub hP)),
    hQdeg_ge := by rw [hQdeg]; exact hTge,
    hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2.1,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2.1,
    hcover := fun side u hu P hP => by
      by_cases h1 : P.natDegree ≤ j₂
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨(side, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · by_cases h2 : P ∣ Base
        · left; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
        · have hPl : P ∈ S_lp := Finset.mem_biUnion.mpr
            ⟨(side, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.mpr ⟨hP, by omega, h2⟩⟩
          by_cases hPT : P ∈ T
          · right; right; exact Finset.dvd_prod_of_mem _ hPT
          · right; left; rw [greedyBinPackK_prod]
            exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩)),
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hBpm : Bs.prod.Monic := list_prod_monic_30b (greedyBinPackK_monic hPs_mon)
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      have hPl : P ∈ S_lp := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPackK_prod] at hB
          have aux : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨W, hW, hPW⟩ := ih h2; exact ⟨W, List.mem_cons_of_mem Q hW, hPW⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [monic_prime_dvd_prime_eq hPmon (hPs_mon Q hQps) hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hQ
          rw [monic_prime_dvd_prime_eq hPmon (hS_mon Q (hTsub hQT)) hPpr (hS_pr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨su.1, su.2, (Finset.mem_product.mp hsu).2, (Finset.mem_filter.mp hPm).1⟩ }
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := mBox) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by omega) hS_mon hS_sum_le hTge
      (by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (mBox - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ 2 * L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hωm : (irredSuppK S.Qstar).card ≤ 2 * L * m := by
    change (irredSuppK Qstar).card ≤ 2 * L * m; rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by change mBox / 16 ≤ mBox - 2 * R.natDegree; omega))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by change (irredSuppK Qstar).card ≤ 2; rw [hQirred]; exact hTc,
        by change K_gap ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨hm48, by change mBox / 6 - 1 ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega,
        by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16, hqmb16⟩
  exact ⟨S, unifTDualVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
    (m := m) (K_gap := K_gap) hL (by omega) (by omega) S ht_le
    (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
    hsumB hωm hqj2 hRterm hbr⟩

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_mul_signZ2_le_one_30b {L : ℕ} (f : Fin L → K[X]) (a : ZMod 2) :
    |(∏ i : Fin L, muK (f i)) * signZ2 a| ≤ 1 := by
  rw [abs_mul, abs_signZ2, mul_one]
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (f a)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f a)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact hgen Finset.univ

/-- **Shift-uniform Even-degree Gram `L²` bound (`O(1 / m^4)`)** for ANY `HasANFDegLeTwoK Φ` and
ANY injective moving tuple `h` with `deg(split0K(h j)) < m, deg(split1K(h j)) < m`. -/
theorem gram_l2_unif_twisted_even_le_pow {L E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hj2_1 : 1 ≤ j₂)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
    let S₀ : Finset (MonicDegK K m) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColEvenUnifK h m j₂ K_gap hstar D₀ F₀.1)
    let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hexp := gram_l2_expand_eq S₁ (S₀ \ E₀) M
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  rw [hexp, hS₁card, hS₀card]
  have hinner_eq : ∀ p : MonicDegK K m × MonicDegK K m,
      (∑ F₁ ∈ S₁, (M F₁ p.1 : ℝ) * (M F₁ p.2 : ℝ)) = (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) := fun p => by
    unfold gramInnerTwistedEvenK M; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    have hmul : ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) *
        ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
          signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) =
        (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
      rw [signZ2_add]; ring
    exact_mod_cast hmul
  rw [← Finset.sum_product']
  simp_rw [hinner_eq]
  set P_all := (S₀ \ E₀) ×ˢ (S₀ \ E₀)
  set Pbad := P_all.filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  set Pgood := P_all.filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  rw [← Finset.sum_filter_add_sum_filter_not P_all
    (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1), add_div]
  have hbad_le : (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) ≤ (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have h1 : |gramInnerTwistedEvenK h m Φ p.1.1 p.2.1| ≤ (qK K : ℤ) ^ m := by
              unfold gramInnerTwistedEvenK
              calc _ ≤ ∑ _F₁ : Polynomial.degreeLT K m, (1 : ℤ) :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
                      have ha := abs_prod_muK_mul_signZ2_le_one_30b (fun j => p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
                      have hb := abs_prod_muK_mul_signZ2_le_one_30b (fun j => p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
                      rw [show (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)) =
                          ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) *
                          ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                            signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) by rw [signZ2_add]; ring, abs_mul]
                      nlinarith [abs_nonneg ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))),
                        abs_nonneg ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)))]))
                _ = (qK K : ℤ) ^ m := by simp [card_degreeLTK]
            exact (le_abs_self _).trans (by exact_mod_cast h1))
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)).trans
        (card_badCrossGcd_even_le (fun j => (hdeg j).1))
    have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ hqDcr
        rw [_root_.zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
      calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
        _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
  have hgood_le : (∑ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      have hg1 : ¬ isBadColEvenUnifK h m j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColEvenUnifK h m j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      unfold isBadColEvenUnifK at hg1 hg2; push Not at hg1 hg2
      obtain ⟨hg1a, hnb1⟩ := hg1; obtain ⟨hg2a, hnb2⟩ := hg2
      unfold isBadColEvenK isBadPolyBandsK at hg1a hg2a; push Not at hg1a hg2a
      have hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
          (condPolyK p.1.1 p.2.1 side u).Monic ∧ (condPolyK p.1.1 p.2.1 side u).natDegree = m := by
        intro side u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        cases side
        · have hp' := add_leadingCoeff_and_natDegree_eq (F₀ := p.1.1) (u := split0K (h j)) (by rw [p.1.2.2]; exact (hdeg j).1)
          exact ⟨by change (p.1.1 + split0K (h j)).leadingCoeff = 1; rw [hp'.1, p.1.2.1.leadingCoeff],
            by change (p.1.1 + split0K (h j)).natDegree = m; rw [hp'.2, p.1.2.2]⟩
        · have hp' := add_leadingCoeff_and_natDegree_eq (F₀ := p.2.1) (u := split0K (h j)) (by rw [p.2.2.2]; exact (hdeg j).1)
          exact ⟨by change (p.2.1 + split0K (h j)).leadingCoeff = 1; rw [hp'.1, p.2.2.1.leadingCoeff],
            by change (p.2.1 + split0K (h j)).natDegree = m; rw [hp'.2, p.2.2.2]⟩
      obtain ⟨S, hS_le⟩ := build_unifTDualSplit_and_bound (E₂ := E₂) (m := m) (d_min := m) (mBox := m - 1)
        (j₂ := j₂) (K_gap := K_gap) (D_cr := D_cr) (hstar := hstar) (D₀ := D₀)
        hL (by omega) (by omega) hK1 hj2_1 hjK hKm hE hR_sum
        (by have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
            have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega); omega)
        (by have hsub : m - (m - 1) = 1 := (by omega); rw [hsub]; exact hpack_fit)
        hqj2 hqK hW16 hqmb16
        (fun side u hu => ⟨(hG_mon side u hu).1.ne_zero, le_of_eq (hG_mon side u hu).2.symm, le_of_eq (hG_mon side u hu).2⟩)
        (fun side u hu => by cases side; exact (hg1a u hu).1; exact (hg2a u hu).1)
        (fun side u hu => by cases side; exact (hg1a u hu).2.1; exact (hg2a u hu).2.1)
        (fun side u hu P hP ⟨h1, h2⟩ => by
          cases side
          · have := (hg1a u hu).2.2.1 P hP h1; omega
          · have := (hg2a u hu).2.2.1 P hP h1; omega)
        (fun side u hu P hP ⟨h1, h2⟩ => by
          have h2' : P.natDegree ≤ m / 2 := by omega
          cases side
          · have := (hg1a u hu).2.2.2 P hP h1; omega
          · have := (hg2a u hu).2.2.2 P hP h1; omega)
        hnb1 hnb2 hncr
      have havg : |(gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)| / (qK K : ℝ) ^ m ≤ unifTDualVdCRhsK S := by
        set α := (m - 1 + 1) / 2; set β := (m - 1) / 2
        have hαβ : α + β = m - 1 := by dsimp only [α, β]; omega
        have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
        have hpart := sum_degreeLT_eq_sum_const_subBoxK (by omega : 1 ≤ m)
          (fun F₁ => (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
        have hgramR : (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) =
            ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
              (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2) +
                      Φ (p.2.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
          unfold gramInnerTwistedEvenK; rw [hpart, Int.cast_sum]
        rw [hgramR, div_le_iff₀ (by positivity)]
        calc _ ≤ ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
                (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2) +
                        Φ (p.2.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a₀ : K, unifTDualVdCRhsK S * (qK K : ℝ) ^ (m - 1) := Finset.sum_le_sum (fun a₀ _ => by
              refine tdual_unif_subBox_twisted_avg_le_vdc hinj (fun side u hu => (hG_mon side u hu).1.ne_zero) S
                (fun side u _ => oddInfSignK K (tdualModK (condPolyK p.1.1 p.2.1 side u).leadingCoeff
                  (condPolyK p.1.1 p.2.1 side u)).natDegree)
                (fun side u _ => abs_oddInfSignK _) (fun _ x hx side u hu v hv => ?_)
                (quad_step2_pair_pullback_anf2 hΦ p.1.1 p.2.1 (Polynomial.C a₀))
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
              have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1) := by
                have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
              exact even_single_crt_tdual_30b (by omega) a₀ (hG_mon side u hu).1 (hG_mon side u hu).2 (hdeg j).2 hfx)
          _ = unifTDualVdCRhsK S * (qK K : ℝ) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              change (qK K : ℝ) * (unifTDualVdCRhsK S * (qK K : ℝ) ^ (m - 1)) = _
              have hpow : (qK K : ℝ) * (qK K : ℝ) ^ (m - 1) = (qK K : ℝ) ^ m := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              rw [← hpow]; ring
      have hbd := havg.trans hS_le
      rw [div_le_iff₀ (by positivity)] at hbd
      exact (le_abs_self _).trans hbd
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ m) ^ 2 := by
      have h1 : Pgood.card ≤ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).card := Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_monicDegK, ← sq] at h1; exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) := div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2) * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := add_le_add hbad_le hgood_le
    _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by ring

/-- **Shift-uniform Odd-degree Gram `L²` bound (`O(1 / m^4)`)** for ANY `HasANFDegLeTwoK Φ` and
ANY injective moving tuple `h` with `deg(split0K(h j)) ≤ m, deg(split1K(h j)) < m`:
NO `leading_coeff_units_l2_cs_le` split needed because `tdual_unif_subBox_twisted_avg_le_vdc` handles
per-conductor leading coefficients directly! -/
theorem gram_l2_unif_twisted_odd_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hj2_1 : 1 ≤ j₂) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let S₁ : Finset (MonicDegK K m) := Finset.univ
    let S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  let _ : Fintype (MonicDegK K (2 * κ₀ - 1)) := fintypeMonicDegK K (2 * κ₀ - 1)
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hexp := gram_l2_expand_eq S₁ (S₀ \ E₀) M
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  rw [hexp, hS₁card, hS₀card]
  have hinner_eq : ∀ p : Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1),
      (∑ F₁ ∈ S₁, (M F₁ p.1 : ℝ) * (M F₁ p.2 : ℝ)) = (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ) := fun p => by
    unfold gramInnerTwistedOddK M; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    have hmul : ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) *
        ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
          signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) =
        (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
      rw [signZ2_add]; ring
    exact_mod_cast hmul
  rw [← Finset.sum_product']
  simp_rw [hinner_eq]
  set P_all := (S₀ \ E₀) ×ˢ (S₀ \ E₀)
  set Pbad := P_all.filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  set Pgood := P_all.filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  rw [← Finset.sum_filter_add_sum_filter_not P_all
    (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1), add_div]
  have hbad_le : (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) ≤ (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have h1 : |gramInnerTwistedOddK h m Φ p.1.1 p.2.1| ≤ (qK K : ℤ) ^ m := by
              unfold gramInnerTwistedOddK
              calc _ ≤ ∑ _F₁ : MonicDegK K m, (1 : ℤ) :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
                      have ha := abs_prod_muK_mul_signZ2_le_one_30b (fun j => p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
                      have hb := abs_prod_muK_mul_signZ2_le_one_30b (fun j => p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
                      rw [show (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)) =
                          ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) *
                          ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                            signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) by rw [signZ2_add]; ring, abs_mul]
                      nlinarith [abs_nonneg ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))),
                        abs_nonneg ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)))]))
                _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
            exact (le_abs_self _).trans (by exact_mod_cast h1))
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
        (fun p => (¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1) ∧
          (¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1) ∧
          HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := fun p hp => by
      obtain ⟨hpmem, hcr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hb => (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩),
        fun hb => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩), hcr⟩
    have hne_of_good : ∀ F₀ : Polynomial.degreeLT K (m + 1),
        ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ F₀.1 → ∀ a : Fin L, F₀.1 + split0K (h a) ≠ 0 := by
      intro F₀ hg a; unfold isBadColOddUnifK isBadShiftsDegLTK at hg; push Not at hg
      exact (hg.1 (split0K (h a)) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)).1.1
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
      have hnat : Pbad.card ≤ ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
          (fun p => ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1 ∧
            ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1 ∧
            HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card :=
        Finset.card_le_card hPsub
      have hcardR : (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
          (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
            (fun p => ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1 ∧
              ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1 ∧
              HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      have hcr := card_badCrossGcd_odd_of_pred_le (D_cr := D_cr) (fun j => (hdeg j).1)
        (fun F₀ => ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ F₀) hne_of_good
      refine hcardR.trans ?_
      convert hcr using 3
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ hqDcr
        rw [_root_.zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
      calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
        _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
  have hgood_le : (∑ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      have hg1 : ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      unfold isBadColOddUnifK at hg1 hg2; push Not at hg1 hg2
      obtain ⟨hg1a, hnb1⟩ := hg1; obtain ⟨hg2a, hnb2⟩ := hg2
      unfold isBadShiftsDegLTK at hg1a hg2a; push Not at hg1a hg2a
      have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
          condPolyK p.1.1 p.2.1 side u ≠ 0 ∧ m + 1 - κ₀ ≤ (condPolyK p.1.1 p.2.1 side u).natDegree ∧
          (condPolyK p.1.1 p.2.1 side u).natDegree ≤ m := by
        intro side u hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        have hu_mem : split0K (h j) ∈ Polynomial.degreeLT K (m + 1) :=
          mem_degreeLTK_of_natDegree_lt (by have := (hdeg j).1; omega)
        cases side
        · have h1 := (hg1a _ hu).1
          have hmem : p.1.1 + split0K (h j) ∈ Polynomial.degreeLT K (m + 1) := Submodule.add_mem _ p.1.2 hu_mem
          have hlt := natDegree_lt_of_mem_degreeLTK hmem h1.1
          simp only [condPolyK, Bool.false_eq_true, ↓reduceIte]; exact ⟨h1.1, h1.2, by omega⟩
        · have h2 := (hg2a _ hu).1
          have hmem : p.2.1 + split0K (h j) ∈ Polynomial.degreeLT K (m + 1) := Submodule.add_mem _ p.2.2 hu_mem
          have hlt := natDegree_lt_of_mem_degreeLTK hmem h2.1
          simp only [condPolyK, ↓reduceIte]; exact ⟨h2.1, h2.2, by omega⟩
      set mBox := m - 2 * κ₀
      obtain ⟨S, hS_le⟩ := build_unifTDualSplit_and_bound (E₂ := E₂) (m := m) (d_min := m + 1 - κ₀) (mBox := mBox)
        (j₂ := j₂) (K_gap := K_gap) (D_cr := D_cr) (hstar := hstar) (D₀ := D₀)
        hL (by dsimp only [mBox]; omega) (by dsimp only [mBox]; omega) hK1 hj2_1 hjK (by dsimp only [mBox]; omega)
        hE hR_sum
        (by have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
            have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega); dsimp only [mBox]; omega)
        (by have hsub : m - mBox = 2 * κ₀ := (by dsimp only [mBox]; omega); rw [hsub]; exact hpack_fit)
        hqj2 hqK hW16 hqmb16 hG_props
        (fun side u hu => by cases side; exact (hg1a u hu).2.1; exact (hg2a u hu).2.1)
        (fun side u hu => by cases side; exact (hg1a u hu).2.2.1; exact (hg2a u hu).2.2.1)
        (fun side u hu P hP ⟨h1, h2⟩ => by
          have h1' : m - (2 * κ₀ + K_gap) ≤ P.natDegree := by dsimp only [mBox] at h1; omega
          cases side
          · have := (hg1a u hu).2.2.2.1 P hP h1'; omega
          · have := (hg2a u hu).2.2.2.1 P hP h1'; omega)
        (fun side u hu P hP ⟨h1, h2⟩ => by
          have h1' : (m - (2 * κ₀ + K_gap)) / 2 ≤ P.natDegree := by dsimp only [mBox] at h1; omega
          have h2' : P.natDegree ≤ (m + 1) / 2 := by dsimp only [mBox] at h2; omega
          cases side
          · have := (hg1a u hu).2.2.2.2 P hP h1'; omega
          · have := (hg2a u hu).2.2.2.2 P hP h1'; omega)
        hnb1 hnb2 hncr
      have havg : |(gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)| / (qK K : ℝ) ^ m ≤ unifTDualVdCRhsK S := by
        set α := (mBox + 1) / 2; set β := mBox / 2
        have hαβ : α + β = mBox := by dsimp only [α, β]; omega
        have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
        have hpart := sum_monicDegK_eq_sum_top_const_subBoxK hκ1 (by omega : 2 * κ₀ < m)
          (fun F₁ => (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
        have hgramR : (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ) =
            ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
              (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                      Φ (p.2.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
          unfold gramInnerTwistedOddK; rw [hpart, Int.cast_sum]
          exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
        rw [hgramR, div_le_iff₀ (by positivity)]
        calc _ ≤ ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
                (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                        Φ (p.2.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ _top : MonicDegK K (2 * κ₀ - 1), ∑ _a₀ : K, unifTDualVdCRhsK S * (qK K : ℝ) ^ mBox :=
              Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => by
                set F₁_base := top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀
                have hm_pos : 0 < m := by omega
                have hF1b_mon : F₁_base.Monic ∧ F₁_base.natDegree = m := by
                  have hmT : (top.1 * Polynomial.X ^ (mBox + 1)).Monic := top.2.1.mul (Polynomial.monic_X_pow _)
                  have hdT : (top.1 * Polynomial.X ^ (mBox + 1)).natDegree = m := by
                    rw [Polynomial.natDegree_mul top.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
                      Polynomial.natDegree_X_pow, top.2.2]; dsimp only [mBox]; omega
                  have hlt : (Polynomial.C a₀).degree < (top.1 * Polynomial.X ^ (mBox + 1)).degree := by
                    rw [Polynomial.degree_eq_natDegree hmT.ne_zero, hdT]
                    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hm_pos)
                  exact ⟨hmT.add_of_left hlt,
                    by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
                        (by rw [Polynomial.natDegree_C, hdT]; exact hm_pos), hdT]⟩
                refine tdual_unif_subBox_twisted_avg_le_vdc hinj (fun side u hu => (hG_props side u hu).1) S
                  (fun side u v =>
                    let G := condPolyK p.1.1 p.2.1 side u
                    let c := G.leadingCoeff
                    let M := tdualModK c G
                    if Polynomial.X ∣ G then evenInfSignK (F₁_base + v) (Polynomial.C c * M)
                    else evenInfSignK (Polynomial.X * (F₁_base + v)) (Polynomial.C c * M))
                  (fun side u v => by dsimp only; split_ifs <;> exact abs_evenInfSignK _ _)
                  (fun _ x hx side u hu v hv => ?_)
                  (quad_step2_pair_pullback_anf2 hΦ p.1.1 p.2.1 F₁_base)
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
                have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀) := by
                  have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
                exact odd_single_crt_tdual_unif_K hκ1 (by omega) hF1b_mon.1 hF1b_mon.2
                  (hG_props side u hu).1 (hG_props side u hu).2.1 (hG_props side u hu).2.2 (hdeg j).2 hfx))
          _ = unifTDualVdCRhsK S * (qK K : ℝ) ^ m := by
              simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [card_monicDegK]
              change ((qK K ^ (2 * κ₀ - 1) : ℕ) : ℝ) * ((qK K : ℝ) * (unifTDualVdCRhsK S * (qK K : ℝ) ^ mBox)) = _
              push_cast
              have hpow : (qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ mBox = (qK K : ℝ) ^ m := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * κ₀), ← pow_add,
                  show 2 * κ₀ + mBox = m by dsimp only [mBox]; omega]
              calc (qK K : ℝ) ^ (2 * κ₀ - 1) * ((qK K : ℝ) * (unifTDualVdCRhsK S * (qK K : ℝ) ^ mBox))
                  = unifTDualVdCRhsK S * ((qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ mBox) := by ring
                _ = unifTDualVdCRhsK S * (qK K : ℝ) ^ m := by rw [hpow]
      have hbd := havg.trans hS_le
      rw [div_le_iff₀ (by positivity)] at hbd
      exact (le_abs_self _).trans hbd
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ (m + 1)) ^ 2 := by
      have h1 : Pgood.card ≤ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).card :=
        Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_degreeLTK, ← sq] at h1; exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2) * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := add_le_add hbad_le hgood_le
    _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by ring

/-! ## §5. Shift-Independent Large-`m` Parameters, Bad-Set Densities & Quadrant Assembly -/

private theorem one_le_log_of_three_le_30b {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hexp : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at this

private theorem log_le_four_rpow_quarter_30b {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
  rw [Real.log_rpow hx] at h1; linarith

private theorem exists_pow_le_exp_linear_30b (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (m : ℝ) ^ a ≤ Real.exp (c * (m : ℝ)) := by
  set M₀ : ℕ := max 1 (Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)))
  refine ⟨M₀, le_max_left _ _, fun m hm => ?_⟩
  have hexp : (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) (a + 1)
  have hm_ge : (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm_ge' : ((a + 1).factorial : ℝ) ≤ c ^ (a + 1) * (m : ℝ) := by
    rwa [div_le_iff₀ (pow_pos hc (a + 1)), mul_comm] at hm_ge
  have hle : (m : ℝ) ^ a ≤ (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((a + 1).factorial : ℝ)), mul_pow, pow_succ]
    calc (m : ℝ) ^ a * ((a + 1).factorial : ℝ)
        ≤ (m : ℝ) ^ a * (c ^ (a + 1) * (m : ℝ)) := mul_le_mul_of_nonneg_left hm_ge' (by positivity)
      _ = c ^ (a + 1) * ((m : ℝ) ^ a * (m : ℝ)) := by ring
  exact hle.trans hexp

private theorem ceil_E_log_inv_le_30b {E m : ℕ} (hm : 1 ≤ m) :
    let j := Nat.ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    (qK K : ℝ) ^ (-(j : ℤ)) ≤ (m : ℝ) ^ (-(E : ℤ)) := by
  intro j
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
  refine inv_anti₀ (pow_pos hm_pos E) ?_
  have hce : (E : ℝ) * Real.log (m : ℝ) ≤ (j : ℝ) * Real.log (qK K : ℝ) := by
    have := Nat.le_ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    rwa [div_le_iff₀ hlogq] at this
  rw [← Real.exp_log (pow_pos hm_pos E), ← Real.exp_log (pow_pos hqpos j), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr hce

/-- **Shift-independent** large-`m` parameter package depending ONLY on `(K, L, m)` (zero `h` dependence!). -/
structure UnifExp2LargeMParams (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (L m : ℕ) where
  κ₀ : ℕ
  j₁ : ℕ
  j₂ : ℕ
  hstar : ℕ
  D₀1 : ℕ
  D₀2 : ℕ
  hκ1 : 1 ≤ κ₀
  hj1_1 : 1 ≤ j₁
  hj2_1 : 1 ≤ j₂
  hm49 : 49 ≤ m
  hm_box48 : 48 + 2 * κ₀ ≤ m
  h2κ_le : 2 * κ₀ ≤ m / 2
  hK1_le : 2 * (2 * κ₀ + j₁) + 2 ≤ m
  hK2_le : 2 * (2 * κ₀ + j₂) + 2 ≤ m
  hR1 : 1 + L * hstar + L * D₀1 ≤ (m - 2 * κ₀) / 6
  hR2 : 1 + L ^ 2 * κ₀ + 2 * L * hstar + 2 * L * D₀2 ≤ (m - 2 * κ₀) / 6
  hpack1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m
  hpack2 : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m
  hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4
  hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))
  hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))
  hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2
  hrk1 : (qK K : ℝ) ^ (-(1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ))) * (D₀1 : ℝ)) *
    Real.exp ((j₁ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ))) * (j₁ : ℝ))) ≤
    1 / (m : ℝ)
  hrk2 : (qK K : ℝ) ^ (-(1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ))) * (D₀2 : ℝ)) *
    Real.exp ((j₂ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ))) * (j₂ : ℝ))) ≤
    1 / (m : ℝ)
  hW16_1 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁
  hW16_2 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂
  hqmb16_1 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤
    (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))
  hqmb16_2 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤
    (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))
  hκ_log : (κ₀ : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)
  hj1_log : (j₁ : ℝ) ≤ ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)
  hj2_log : (j₂ : ℝ) ≤ ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)

/-- **Shift-independent asymptotic parameter existence**:
`M₀(K, L) ≥ 100` depends ONLY on `(K, L)`, completely independent of `h`! -/
theorem exists_unif_exp2_large_m_params {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → Nonempty (UnifExp2LargeMParams K L m) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  set E₁ := vdcExpThreshold (2 * L) 3
  set E₂ := vdcExpThreshold (4 * L) 4
  have hE1_pos : 1 ≤ E₁ := by unfold E₁ vdcExpThreshold; omega
  have hE2_pos : 1 ≤ E₂ := by unfold E₂ vdcExpThreshold; omega
  have hE1_le_E2 : E₁ ≤ E₂ := by
    unfold E₁ E₂ vdcExpThreshold
    have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨Mrk1, _, hrk1_spec⟩ := exists_rankin_regime0_threshold_K K E₁ L hE1_pos hL
  obtain ⟨Mrk2, _, hrk2_spec⟩ := exists_rankin_regime0_threshold_K K E₂ (2 * L) hE2_pos (by omega)
  obtain ⟨Mexp, _, hexp_spec⟩ := exists_pow_le_exp_linear_30b E₂ (c := Real.log (qK K : ℝ) / 36) (by positivity)
  set Clog : ℝ := 4 * ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1)
  set Ch : ℝ := 4 * (4 / Real.log (qK K : ℝ) + 2)
  set K_lin : ℝ := (48 * ((4 * L + 1 : ℕ) : ℝ) + 48 * ((L ^ 2 : ℕ) : ℝ) + 48 * ((2 * L : ℕ) : ℝ)) *
    (3 * Clog + Ch)
  set M_W : ℕ := Nat.ceil (((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16)
  set M_sq : ℕ := Nat.ceil (K_lin ^ 2)
  set M₀ : ℕ := max 248 (max Mrk1 (max Mrk2 (max Mexp (max M_W M_sq))))
  refine ⟨M₀, by omega, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by omega)
  have hlog_q4 : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_30b hm_pos
  set κ₀ := Nat.ceil (4 * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set j₁ := Nat.ceil ((E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set j₂ := Nat.ceil ((E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1)
  set D₀1 := (m - 2 * κ₀) / (12 * L)
  set D₀2 := (m - 2 * κ₀) / (12 * (2 * L))
  have hκ1 : 1 ≤ κ₀ := Nat.ceil_pos.mpr (by positivity)
  have hj1_1 : 1 ≤ j₁ := Nat.ceil_pos.mpr (by positivity)
  have hj2_1 : 1 ≤ j₂ := Nat.ceil_pos.mpr (by positivity)
  have hκ_log : (κ₀ : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (κ₀ : ℝ) ≤ 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) = (4 / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj1_log : (j₁ : ℝ) ≤ ((E₁ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (j₁ : ℝ) ≤ (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₁ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj2_log : (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (j₂ : ℝ) ≤ (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₂ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hκ_le_j2 : κ₀ ≤ j₂ := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 ≤ E₂ by unfold E₂ vdcExpThreshold; omega)) (by positivity)) hlogq.le)
  have hj1_le_j2 : j₁ ≤ j₂ := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hE1_le_E2) (by positivity)) hlogq.le)
  have hj2_m14 : (j₂ : ℝ) ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by
    calc (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := hj2_log
      _ ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_q4 (by positivity)
      _ = Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Clog]; ring
  have hst_m14 : (hstar : ℝ) ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) ≤ Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : Real.log (m : ℝ) / Real.log (qK K : ℝ) ≤ (4 / Real.log (qK K : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlogq]; linarith
    have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    dsimp only [hstar, Ch]; push_cast; nlinarith
  have hKlin_root : K_lin ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : K_lin ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show M_sq ≤ m by omega))
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq (by dsimp only [K_lin, Clog, Ch]; positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hm34 : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1)).trans_eq (Real.rpow_one _)
  have hbig_bound : 48 * ((((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) +
      ((L ^ 2 * κ₀ : ℕ) : ℝ) + ((2 * L * hstar : ℕ) : ℝ)) ≤ (m : ℝ) := by
    have h2κj : ((2 * κ₀ + j₂ : ℕ) : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hκ_r : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      have hCh_nn : 0 ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Ch]; positivity
      push_cast; linarith
    have hκ_r : (κ₀ : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      have hCh_nn : 0 ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Ch]; positivity
      have hCl_nn : 0 ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Clog]; positivity
      linarith
    have hst_r : (hstar : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hCl_nn : 0 ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Clog]; positivity
      linarith
    have hA : (((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) ≤
        ((4 * L + 1 : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h2κj (Nat.cast_nonneg _)
    have hB : ((L ^ 2 * κ₀ : ℕ) : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hκ_r (Nat.cast_nonneg _)
    have hC : ((2 * L * hstar : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hst_r (Nat.cast_nonneg _)
    have hsum3 : 48 * ((((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) + ((L ^ 2 * κ₀ : ℕ) : ℝ) +
        ((2 * L * hstar : ℕ) : ℝ)) ≤ K_lin * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h3 := add_le_add (add_le_add hA hB) hC
      have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 48)
      refine h4.trans_eq ?_; dsimp only [K_lin]; ring
    exact hsum3.trans ((mul_le_mul_of_nonneg_right hKlin_root (by positivity)).trans hm34)
  have hbig_nat : 48 * ((4 * L + 1) * (2 * κ₀ + j₂) + L ^ 2 * κ₀ + 2 * L * hstar) ≤ m := by
    exact_mod_cast (by push_cast at hbig_bound ⊢; exact hbig_bound :
      ((48 * ((4 * L + 1) * (2 * κ₀ + j₂) + L ^ 2 * κ₀ + 2 * L * hstar) : ℕ) : ℝ) ≤ (m : ℝ))
  have h2κj2_48 : 48 * (2 * κ₀ + j₂) ≤ m := by
    have : 2 * κ₀ + j₂ ≤ (4 * L + 1) * (2 * κ₀ + j₂) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hmb_ge : m / 2 ≤ m - 2 * κ₀ := by omega
  have hD01_le : 12 * (L * D₀1) ≤ m - 2 * κ₀ := by rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * L)
  have hD02_le : 12 * (2 * L * D₀2) ≤ m - 2 * κ₀ := by rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * (2 * L))
  have hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4 := by
    have h1 := ceil_E_log_inv_le_30b (K := K) (E := 4) (m := m) (by omega)
    rwa [show ((4 : ℕ) : ℤ) = 4 from rfl, _root_.zpow_neg, zpow_ofNat, ← one_div] at h1
  have hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) := ceil_E_log_inv_le_30b (K := K) (E := E₁) (m := m) (by omega)
  have hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := ceil_E_log_inv_le_30b (K := K) (E := E₂) (m := m) (by omega)
  have hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [neg_div, Real.rpow_neg hqpos.le, one_div]; refine inv_anti₀ (pow_pos hm_pos 2) ?_
    have hce : Real.log (m : ℝ) ≤ (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) * Real.log (qK K : ℝ) := by
      have := Nat.le_ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)); rwa [div_le_iff₀ hlogq] at this
    rw [← Real.exp_log (pow_pos hm_pos 2), Real.log_pow, Real.rpow_def_of_pos hqpos]
    refine Real.exp_le_exp.mpr ?_; dsimp only [hstar]; push_cast; nlinarith
  have hMW_le : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (show (M_W : ℝ) ≤ (m : ℝ) by exact_mod_cast (show M_W ≤ m by omega))
  have hW16_2 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ := by
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E₂ := le_self_pow₀ hm1 (by omega)
    have h3 : (m : ℝ) ^ E₂ ≤ (qK K : ℝ) ^ j₂ := by
      have hinv := hqj2; rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast] at hinv
      exact (inv_le_inv₀ (pow_pos hqpos j₂) (pow_pos hm_pos E₂)).mp hinv
    exact hMW_le.trans (h2.trans h3)
  have hW16_1 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ := by
    have h0 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)) 16
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E₁ := le_self_pow₀ hm1 (by omega)
    have h3 : (m : ℝ) ^ E₁ ≤ (qK K : ℝ) ^ j₁ := by
      have hinv := hqj1; rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast] at hinv
      exact (inv_le_inv₀ (pow_pos hqpos j₁) (pow_pos hm_pos E₁)).mp hinv
    exact h0.trans (hMW_le.trans (h2.trans h3))
  have hqmb16_2 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos E₂) ?_
    have he := hexp_spec m (by omega)
    have hR : (m : ℝ) / 36 ≤ (((m - 2 * κ₀) / 16 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 36)]
      exact_mod_cast (by omega : m ≤ ((m - 2 * κ₀) / 16) * 36)
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos hqpos _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      have hrew : Real.log (qK K : ℝ) / 36 * (m : ℝ) = ((m : ℝ) / 36) * Real.log (qK K : ℝ) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hR hlogq.le)
  have hqmb16_1 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) := by
    refine hqmb16_2.trans ?_
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hm_pos E₁) (pow_le_pow_right₀ hm1 hE1_le_E2)
  have hpack1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m := by
    have h1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ (4 * L + 1) * (2 * κ₀ + j₂) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hR1 : 1 + L * hstar + L * D₀1 ≤ (m - 2 * κ₀) / 6 := by
    have hLh : L * hstar ≤ 2 * L * hstar := Nat.mul_le_mul_right hstar (by omega); omega
  have hR2 : 1 + L ^ 2 * κ₀ + 2 * L * hstar + 2 * L * D₀2 ≤ (m - 2 * κ₀) / 6 := by omega
  exact ⟨{
    κ₀ := κ₀, j₁ := j₁, j₂ := j₂, hstar := hstar, D₀1 := D₀1, D₀2 := D₀2,
    hκ1 := hκ1, hj1_1 := hj1_1, hj2_1 := hj2_1,
    hm49 := by omega, hm_box48 := by omega, h2κ_le := by omega,
    hK1_le := by omega, hK2_le := by omega,
    hR1 := hR1, hR2 := hR2, hpack1 := hpack1, hpack2 := by omega,
    hqκ := hqκ, hqj1 := hqj1, hqj2 := hqj2, hqhst := hqhst,
    hrk1 := hrk1_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hrk2 := hrk2_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hW16_1 := hW16_1, hW16_2 := hW16_2,
    hqmb16_1 := hqmb16_1, hqmb16_2 := hqmb16_2,
    hκ_log := hκ_log, hj1_log := hj1_log, hj2_log := hj2_log }⟩

/-- Shift-independent bad-set density constant depending ONLY on `(K, L)`. -/
private noncomputable def unifBadDensityConstK (K : Type*) [Field K] [Fintype K] [CharP K 2] (L : ℕ) : ℝ :=
  let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  let Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) + (L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)

private theorem unifBadDensityConstK_pos {L : ℕ} (hL : 1 ≤ L) : 0 < unifBadDensityConstK K L := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  unfold unifBadDensityConstK; dsimp only; positivity

/-- Shift-independent `O_{K,L}((log m) / m)` density bounds for all four uniform bad sets. -/
private theorem unif_exp2_bad_densities_even_le {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : UnifExp2LargeMParams K L m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let Cδ := unifBadDensityConstK K L
    ((((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenUnifK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (by nlinarith)).trans h1m_le
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))).trans h1m_le
  have hm_mul_inv : ∀ E : ℕ, 2 ≤ E → (m : ℝ) * (m : ℝ) ^ (-(E : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := fun E hE => by
    rw [_root_.zpow_neg, zpow_natCast]
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ E := pow_le_pow_right₀ hm1R hE
    have h1 : (m : ℝ) * ((m : ℝ) ^ E)⁻¹ ≤ (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hm_pos 2) hpow) hm_pos.le
    have h2 : (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have hE1_ge2 : 2 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
  have hE2_ge2 : 2 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) :=
      add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log; dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  have hdeg_le : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m :=
    fun j => ⟨le_of_lt (hdeg j).1, le_of_lt (hdeg j).2⟩
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  constructor
  · -- Even Row
    have hsplit : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
            (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
              (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card +
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
          (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadShiftsDegLTK (K := K) (D := m) (κ₀ := P.κ₀) (j₀ := P.j₁)
        (hstar := P.hstar) (D₀ := P.D₀1) (aTop := m - (2 * P.κ₀ + P.j₁)) (bTop := m)
        (aMid := (m - (2 * P.κ₀ + P.j₁)) / 2) (bMid := (m + 1) / 2) (U := fibreShiftsK h)
        (by omega) (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
        (by omega) (by omega) hα1_pos
      have htop_eq : (m + 1 - (m - (2 * P.κ₀ + P.j₁)) : ℕ) = 2 * P.κ₀ + P.j₁ + 1 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (2 * P.κ₀ + P.j₁ + 1) (m - (2 * P.κ₀ + P.j₁)) (by push_cast; linarith) (by omega) (by omega)
      have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2) ((m - (2 * P.κ₀ + P.j₁)) / 2)
        (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
            have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hκt := P.hqκ.trans h1m4_le
      have hrkt := P.hrk1.trans h1m_le
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * (Real.log (m : ℝ) / (m : ℝ) + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hκt, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ = _ := by ring
    have hpart2 : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_degreeLT (K := K) (D := m) (j₀ := P.j₁)
        (U := fibreShiftsK h) (B := badShiftPolyK h) (badShiftPolyK_monic h)
        (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      have hBle : ((badShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast badShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((fibreShiftsK h).card : ℝ) * ((badShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj1 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F => ∃ v ∈ fibreShiftsK h, ∃ P' ∈ irredSuppK (F.1 + v), P.j₁ < P'.natDegree ∧ P' ∣ badShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE1_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, unifBadDensityConstK, Csqf, Cband]; ring))
  · -- Even Col
    have hsplit : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenUnifK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => isBadColEvenUnifK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card ≤
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card +
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadPolyBandsK_monic (K := K) (d := m) (j₀ := P.j₂) (hstar := P.hstar) (D₀ := P.D₀2)
        (aTop := m - 1 - P.j₂) (bTop := m) (aMid := (m - 1 - P.j₂) / 2) (bMid := m / 2)
        (U := evenShiftsK h)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1)
        (by omega) (by omega) hα2_pos
      have htop_eq : (m + 1 - (m - 1 - P.j₂) : ℕ) = P.j₂ + 2 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (P.j₂ + 2) (m - 1 - P.j₂)
        (by push_cast; linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
      have hmid := hband_div (m / 2 + 1 - (m - 1 - P.j₂) / 2) ((m - 1 - P.j₂) / 2)
        (by have : (m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
            have hR : ((m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hrkt := P.hrk2.trans h1m_le
      have hUle : ((evenShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast evenShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * (0 + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ ≤ (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
            have hnn : 0 ≤ (L : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by positivity
            have h_eq : (L : ℝ) * (0 + Csqf * Real.log (m : ℝ) / (m : ℝ) +
                Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
                5 * Cband * Real.log (m : ℝ) / (m : ℝ)) + (L : ℝ) * Real.log (m : ℝ) / (m : ℝ) =
                (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by ring
            linarith
    have hpart2 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_monic (K := K) (d := m) (j₀ := P.j₂)
        (U := uShiftsK h) (B := tdualBadShiftPolyK h) (tdualBadShiftPolyK_monic h)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1)
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      have hBle : ((tdualBadShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast tdualBadShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((uShiftsK h).card : ℝ) * ((tdualBadShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₂ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj2 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card =
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun M => ∃ v ∈ uShiftsK h, ∃ P' ∈ irredSuppK (M.1 + v), P.j₂ < P'.natDegree ∧ P' ∣ tdualBadShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE2_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, unifBadDensityConstK, Csqf, Cband]; ring))

private theorem unif_exp2_bad_densities_odd_le {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : UnifExp2LargeMParams K L m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let Cδ := unifBadDensityConstK K L
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ (m + 1) ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (by nlinarith)).trans h1m_le
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))).trans h1m_le
  have hm_mul_inv : ∀ E : ℕ, 2 ≤ E → (m : ℝ) * (m : ℝ) ^ (-(E : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := fun E hE => by
    rw [_root_.zpow_neg, zpow_natCast]
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ E := pow_le_pow_right₀ hm1R hE
    have h1 : (m : ℝ) * ((m : ℝ) ^ E)⁻¹ ≤ (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hm_pos 2) hpow) hm_pos.le
    have h2 : (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have hE1_ge2 : 2 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
  have hE2_ge2 : 2 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) :=
      add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log; dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  have hdeg_le : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m :=
    fun j => ⟨(hdeg j).1, le_of_lt (hdeg j).2⟩
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  constructor
  · -- Odd Row
    have hsplit : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card ≤
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card +
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadPolyBandsK_monic (K := K) (d := m) (j₀ := P.j₁) (hstar := P.hstar) (D₀ := P.D₀1)
        (aTop := (m + 1) - P.j₁) (bTop := m) (aMid := ((m + 1) - P.j₁) / 2) (bMid := (m + 2) / 2)
        (U := fibreShiftsK h)
        (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
        (by omega) (by omega) hα1_pos
      have htop_eq : (m + 1 - ((m + 1) - P.j₁) : ℕ) = P.j₁ := by omega
      rw [htop_eq] at hd
      have htop := hband_div P.j₁ ((m + 1) - P.j₁)
        (by linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
      have hmid := hband_div ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2) (((m + 1) - P.j₁) / 2)
        (by have : ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
            have hR : (((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hrkt := P.hrk1.trans h1m_le
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * (0 + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ ≤ (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
            have hnn : 0 ≤ (L : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by positivity
            have h_eq : (L : ℝ) * (0 + Csqf * Real.log (m : ℝ) / (m : ℝ) +
                Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
                5 * Cband * Real.log (m : ℝ) / (m : ℝ)) + (L : ℝ) * Real.log (m : ℝ) / (m : ℝ) =
                (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by ring
            linarith
    have hpart2 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_monic (K := K) (d := m) (j₀ := P.j₁)
        (U := fibreShiftsK h) (B := badShiftPolyK h) (badShiftPolyK_monic h)
        (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      have hBle : ((badShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast badShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((fibreShiftsK h).card : ℝ) * ((badShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj1 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card =
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun M => ∃ v ∈ fibreShiftsK h, ∃ P' ∈ irredSuppK (M.1 + v), P.j₁ < P'.natDegree ∧ P' ∣ badShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE1_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, unifBadDensityConstK, Csqf, Cband]; ring))
  · -- Odd Col
    have hsplit : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
            (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) +
        (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
              (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card +
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
          (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        (L : ℝ) * (1 + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadShiftsDegLTK (K := K) (D := m + 1) (κ₀ := P.κ₀) (j₀ := P.j₂)
        (hstar := P.hstar) (D₀ := P.D₀2) (aTop := m - (2 * P.κ₀ + P.j₂)) (bTop := m + 1)
        (aMid := (m - (2 * P.κ₀ + P.j₂)) / 2) (bMid := (m + 1) / 2) (U := uShiftsK h)
        (by omega) (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; have := (hdeg j).1; omega)
        (by omega) (by omega) hα2_pos
      have htop_eq : ((m + 1) + 1 - (m - (2 * P.κ₀ + P.j₂)) : ℕ) = 2 * P.κ₀ + P.j₂ + 2 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (2 * P.κ₀ + P.j₂ + 2) (m - (2 * P.κ₀ + P.j₂)) (by push_cast; linarith) (by omega) (by omega)
      have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2) ((m - (2 * P.κ₀ + P.j₂)) / 2)
        (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
            have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hκt := P.hqκ.trans h1m4_le
      have hrkt := P.hrk2.trans h1m_le
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * (Real.log (m : ℝ) / (m : ℝ) + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hκt, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ = _ := by ring
    have hpart2 : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_degreeLT (K := K) (D := m + 1) (j₀ := P.j₂)
        (U := uShiftsK h) (B := tdualBadShiftPolyK h) (tdualBadShiftPolyK_monic h)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; have := (hdeg j).1; omega)
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      have hBle : ((tdualBadShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast tdualBadShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((uShiftsK h).card : ℝ) * ((tdualBadShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₂ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj2 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F => ∃ v ∈ uShiftsK h, ∃ P' ∈ irredSuppK (F.1 + v), P.j₂ < P'.natDegree ∧ P' ∣ tdualBadShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE2_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, unifBadDensityConstK, Csqf, Cband]; ring))

/-- Shift-uniform even-degree (`n = 2m`) quadrant assembly for large `m`, uniform over ALL
injective `h` with `∀ j, (h j).natDegree < 2 * m` and ALL `HasANFDegLeTwoK Φ`. -/
theorem thm_exp2_unif_quad_anf_even_large_m_Fq {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < 2 * m) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        evenFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_unif_exp2_large_m_params (K := K) hL
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := unifBadDensityConstK K L
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := unifBadDensityConstK_pos hL
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm h hh hdeg_h Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by omega)
  have hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m :=
    fun j => splitK_natDegree_lt_of_even (by omega) (hdeg_h j)
  set S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
  set S₀ : Finset (MonicDegK K m) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColEvenUnifK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hlhs_eq : evenFullSpacePhaseFibreL1K h m Φ =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold evenFullSpacePhaseFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_mul_signZ2_le_one_30b _ _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m ≤ C₁ / (m : ℝ) ^ 3 := fun F₁ hF₁ => by
      have hg : ¬ isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
        (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
        unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
      rw [heq]
      exact good_row_even_unif_twisted_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
        P.hκ1 P.hj1_1 P.hm_box48 hdeg P.hj1_1 le_rfl (by have := P.hK1_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
        P.hR1 P.hpack1 P.hqj1 P.hqj1 P.hW16_1 P.hqmb16_1 hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0⟩ := unif_exp2_bad_densities_even_le hL P hdeg
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hqmb16' : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) := by
    refine le_trans ?_ P.hqmb16_2
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by have := P.hκ1; omega)))
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_unif_twisted_even_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hm49 P.hj2_1 hdeg P.hj2_1 le_rfl
      (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      (P.hR2.trans (Nat.div_le_div_right (by have := P.hκ1; omega)))
      ((Nat.mul_le_mul_left (4 * L + 1) (by have := P.hκ1; omega)).trans P.hpack2)
      P.hqj2 P.hqj2 P.hqκ P.hW16_2 hqmb16' hΦ
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-- Shift-uniform odd-degree (`n = 2m + 1`) quadrant assembly for large `m`, uniform over ALL
injective `h` with `∀ j, (h j).natDegree < 2 * m + 1` and ALL `HasANFDegLeTwoK Φ`. -/
theorem thm_exp2_unif_quad_anf_odd_large_m_Fq {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < 2 * m + 1) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        oddFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_unif_exp2_large_m_params (K := K) hL
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := unifBadDensityConstK K L
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := unifBadDensityConstK_pos hL
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm h hh hdeg_h Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30b (by omega)
  have hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m :=
    fun j => splitK_natDegree_of_odd (by omega) (hdeg_h j)
  set S₁ : Finset (MonicDegK K m) := Finset.univ
  set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
  have hlhs_eq : oddFullSpacePhaseFibreL1K h m Φ =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold oddFullSpacePhaseFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1))]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_mul_signZ2_le_one_30b _ _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1) ≤ C₁ / (m : ℝ) ^ 3 :=
      fun F₁ hF₁ => by
        have hg : ¬ isBadRowOddUnifK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
          (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
          unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
        rw [heq]
        have hqmb16' : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) := by
          refine le_trans ?_ P.hqmb16_1
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by omega)))
        exact good_row_odd_unif_twisted_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
          (by have := P.hm49; omega) hdeg P.hj1_1 le_rfl (by have := P.hK1_le; omega)
          (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
          (le_trans (by omega : L * P.hstar + L * P.D₀1 ≤ 1 + L * P.hstar + L * P.D₀1)
            (P.hR1.trans (Nat.div_le_div_right (by omega))))
          ((Nat.mul_le_mul_left (2 * L + 1) (Nat.le_add_left P.j₁ (2 * P.κ₀))).trans P.hpack1)
          P.hqj1 P.hqj1 P.hW16_1 hqmb16' hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1)) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0⟩ := unif_exp2_bad_densities_odd_le hL P hdeg
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_unif_twisted_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hj2_1 P.hm_box48 hdeg
      P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2 hΦ
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-! ## §6. Headline Uniform Moving-Shift Exponent-2 Theorems & Binary Goldbach Möbius Corollaries -/

/-- **HEADLINE THEOREM (Uniform Moving-Shift Quadratic ANF Fibrewise `L¹` Exponent-2 Bound)**:
For every finite char-2 field `K` and `L ≥ 1`, there exists `C = C(K, L) > 0` **completely independent
of `h` and `Φ`** such that for all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree < n`,
and all quadratic-ANF `Φ : K[X] → ZMod 2` (`HasANFDegLeTwoK Φ`):
`fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_uniform_moving_shift_quad_anf_fibreL1_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨Me, hMe, Ce, hCe_pos, hCe⟩ := thm_exp2_unif_quad_anf_even_large_m_Fq (K := K) hL
  obtain ⟨Mo, hMo, Co, hCo_pos, hCo⟩ := thm_exp2_unif_quad_anf_odd_large_m_Fq (K := K) hL
  set M₀ := max Me Mo
  set N₀ := 2 * M₀ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := 9 * (Ce + Co) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun n hn h hh hdeg Φ hΦ => ?_⟩
  by_cases hn_small : n < N₀
  · have hle1 : fullSpacePhaseFibreL1K K h n Φ ≤ 1 := by
      unfold fullSpacePhaseFibreL1K; split_ifs
      · exact evenFullSpacePhaseFibreL1K_le_one h (n / 2) Φ
      · exact oddFullSpacePhaseFibreL1K_le_one h (n / 2) Φ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hn_small
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h1_le : 1 ≤ C_fin * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      have hsq_n : (n : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le 2
      have hsq_l : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
      dsimp only [C_fin]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
      exact mul_le_mul hsq_n hsq_l (sq_nonneg _) (sq_nonneg _)
    have hCf_le : C_fin ≤ C := by dsimp only [C]; linarith
    exact hle1.trans (h1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCf_le (sq_nonneg _)) (sq_nonneg _)))
  · push Not at hn_small
    set m := n / 2
    have hm_ge_Me : Me ≤ m := by omega
    have hm_ge_Mo : Mo ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ n))
    have hratio : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hn_pos 2)]
      have h1 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlogm_nn hlog_le 2
      have h2 : (n : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
        have hn3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
        nlinarith
      calc (Real.log (m : ℝ)) ^ 2 * (n : ℝ) ^ 2
          ≤ (Real.log (n : ℝ)) ^ 2 * (9 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = 9 * (Real.log (n : ℝ)) ^ 2 * (m : ℝ) ^ 2 := by ring
    have hstep : fullSpacePhaseFibreL1K K h n Φ ≤ (Ce + Co) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
      unfold fullSpacePhaseFibreL1K; split_ifs with hev
      · have h2m : 2 * m = n := by obtain ⟨k, hk⟩ := hev; dsimp only [m]; omega
        exact (hCe m hm_ge_Me h hh (fun j => by rw [h2m]; exact hdeg j) Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · have h2m1 : 2 * m + 1 = n := by
          rw [Nat.not_even_iff_odd] at hev; obtain ⟨k, hk⟩ := hev; dsimp only [m]; omega
        exact (hCo m hm_ge_Mo h hh (fun j => by rw [h2m1]; exact hdeg j) Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc fullSpacePhaseFibreL1K K h n Φ
        ≤ (Ce + Co) * (9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = 9 * (Ce + Co) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity])
            (sq_nonneg _)) (sq_nonneg _)

/-- **HEADLINE THEOREM (Uniform Moving-Shift Quadratic ANF Sarnak Disjointness at Exponent 2)**:
Uniform over all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree < n`, and
all `Φ : K[X] → ZMod 2` with `HasANFDegLeTwoK Φ`. -/
theorem thm_exp2_uniform_moving_shift_quad_anf_sarnak_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        |fullSpacePhaseCorrK K h n Φ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_quad_anf_fibreL1_Fq (K := K) hL
  exact ⟨C, hCpos, fun n hn h hh hdeg Φ hΦ =>
    (abs_fullSpacePhaseCorrK_le_fullSpacePhaseFibreL1K h n Φ).trans (hC n hn h hh hdeg Φ hΦ)⟩

/-- **HEADLINE THEOREM (Uniform Moving-Shift Exponent-2 Walsh Fibrewise `L¹`)**:
For every finite char-2 field `K` and `L ≥ 1`, there exists `C = C(K, L) > 0` **completely independent
of `h` and `γ`** such that for all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree < n`,
and all additive characters `γ : K[X] →+ ZMod 2`:
`fullSpaceWalshFibreL1K K h n γ ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : K[X] →+ ZMod 2),
        fullSpaceWalshFibreL1K K h n γ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_quad_anf_fibreL1_Fq (K := K) hL
  exact ⟨C, hCpos, fun n hn h hh hdeg γ => hC n hn h hh hdeg γ (hasANFDegLeTwoK_of_addMonoidHom γ)⟩

/-- **HEADLINE THEOREM (Uniform Moving-Shift Exponent-2 Walsh `L^∞`)**:
For every finite char-2 field `K` and `L ≥ 1`, there exists `C = C(K, L) > 0` **completely independent
of `h` and `γ`** such that for all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree < n`,
and all additive characters `γ : K[X] →+ ZMod 2`:
`|fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_uniform_moving_shift_walsh_linfty_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : K[X] →+ ZMod 2),
        |fullSpaceWalshCorrK K h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_quad_anf_sarnak_Fq (K := K) hL
  exact ⟨C, hCpos, fun n hn h hh hdeg γ => hC n hn h hh hdeg γ (hasANFDegLeTwoK_of_addMonoidHom γ)⟩

/-- **COROLLARY (Uniform Binary Goldbach Möbius Fibrewise `L¹` at Exponent 2)**:
With `h_N = ![0, N]`, for every finite char-2 field `K` there exists `C = C(K) > 0` such that
for all `n ≥ 2` and all `N : K[X]` with `N ≠ 0` and `N.natDegree < n`:
`fullSpaceWalshFibreL1K K ![0, N] n 0 ≤ C * (Real.log n)^2 / n^2`. -/
theorem cor_exp2_binary_goldbach_mobius_fibreL1_Fq :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : K[X]), N ≠ 0 → N.natDegree < n →
        fullSpaceWalshFibreL1K K ![0, N] n 0 ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq (K := K) (L := 2) (by decide)
  refine ⟨C, hCpos, fun n hn N hN0 hNdeg => hC n hn ![0, N] ?_ ?_ 0⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij : (0 : K[X]) = N).symm hN0
    · exact absurd (by simpa using hij : N = 0) hN0
    · rfl
  · intro j; fin_cases j
    · simp; omega
    · simpa using hNdeg

/-- **COROLLARY (Uniform Binary Goldbach Möbius Correlation at Exponent 2)**:
For every finite char-2 field `K`, there exists `C = C(K) > 0` **uniform over all `n ≥ 2` and all
`0 ≠ N ∈ K[X]` with `N.natDegree < n`** such that:
`|(1 / q^n) * ∑_{F ∈ MonicDegK K n} μ_K(F) * μ_K(N - F)| ≤ C * (Real.log n)^2 / n^2`. -/
theorem cor_exp2_binary_goldbach_mobius_Fq :
    letI : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : K[X]), N ≠ 0 → N.natDegree < n →
        |(1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (muK F.1 * muK (N - F.1) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := K) (L := 2) (by decide)
  refine ⟨C, hCpos, fun n hn N hN0 hNdeg => ?_⟩
  have hinj : Function.Injective (![0, N] : Fin 2 → K[X]) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij : (0 : K[X]) = N).symm hN0
    · exact absurd (by simpa using hij : N = 0) hN0
    · rfl
  have hdeg : ∀ j : Fin 2, ((![0, N] : Fin 2 → K[X]) j).natDegree < n := fun j => by
    fin_cases j
    · simp; omega
    · simpa using hNdeg
  have hbound := hC n hn ![0, N] hinj hdeg 0
  have heq : (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (muK F.1 * muK (N - F.1) : ℝ) =
      fullSpaceWalshCorrK K ![0, N] n 0 := by
    unfold fullSpaceWalshCorrK fullSpacePhaseCorrK
    congr 1; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    have hsub : N - F.1 = F.1 + N := by
      have hneg : -F.1 = F.1 := (eq_neg_of_add_eq_zero_left (add_self_polyK F.1)).symm
      rw [sub_eq_add_neg, hneg, add_comm]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero, AddMonoidHom.zero_apply, signZ2_zero, mul_one, hsub, Int.cast_mul]
  rwa [heq]

/-- **COROLLARY (Uniform Walsh-Twisted Binary Goldbach Möbius at Exponent 2)**:
Uniform over all `n ≥ 2`, all `0 ≠ N` with `N.natDegree < n`, and all `γ : K[X] →+ ZMod 2`. -/
theorem cor_exp2_binary_goldbach_mobius_walsh_Fq :
    letI : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : K[X]), N ≠ 0 → N.natDegree < n →
      ∀ (γ : K[X] →+ ZMod 2),
        |(1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n,
            ((muK F.1 * muK (N - F.1) * signZ2 (γ F.1) : ℤ) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := K) (L := 2) (by decide)
  refine ⟨C, hCpos, fun n hn N hN0 hNdeg γ => ?_⟩
  have hinj : Function.Injective (![0, N] : Fin 2 → K[X]) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij : (0 : K[X]) = N).symm hN0
    · exact absurd (by simpa using hij : N = 0) hN0
    · rfl
  have hdeg : ∀ j : Fin 2, ((![0, N] : Fin 2 → K[X]) j).natDegree < n := fun j => by
    fin_cases j
    · simp; omega
    · simpa using hNdeg
  have hbound := hC n hn ![0, N] hinj hdeg γ
  have heq : (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, ((muK F.1 * muK (N - F.1) * signZ2 (γ F.1) : ℤ) : ℝ) =
      fullSpaceWalshCorrK K ![0, N] n γ := by
    unfold fullSpaceWalshCorrK fullSpacePhaseCorrK
    congr 1; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    have hsub : N - F.1 = F.1 + N := by
      have hneg : -F.1 = F.1 := (eq_neg_of_add_eq_zero_left (add_self_polyK F.1)).symm
      rw [sub_eq_add_neg, hneg, add_comm]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero, hsub]
  rwa [heq]

end GeneralChar2Field

/-! ## §7. Explicit `ZMod 2` (`𝔽₂`) & `GaloisField 2 r` (`𝔽_{2^r}`, `r ≥ 1`) Instantiations -/

section ConcreteFields

theorem cor_exp2_uniform_moving_shift_walsh_fibreL1_ZMod2 {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → (ZMod 2)[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : (ZMod 2)[X] →+ ZMod 2),
        fullSpaceWalshFibreL1K (ZMod 2) h n γ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq (K := ZMod 2) hL

theorem cor_exp2_uniform_moving_shift_walsh_linfty_ZMod2 {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → (ZMod 2)[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : (ZMod 2)[X] →+ ZMod 2),
        |fullSpaceWalshCorrK (ZMod 2) h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := ZMod 2) hL

theorem cor_exp2_uniform_moving_shift_walsh_fibreL1_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → (GaloisField 2 r)[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : (GaloisField 2 r)[X] →+ ZMod 2),
        fullSpaceWalshFibreL1K (GaloisField 2 r) h n γ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_uniform_moving_shift_walsh_fibreL1_Fq (K := GaloisField 2 r) hL

theorem cor_exp2_uniform_moving_shift_walsh_linfty_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → (GaloisField 2 r)[X]), Function.Injective h → (∀ j, (h j).natDegree < n) →
      ∀ (γ : (GaloisField 2 r)[X] →+ ZMod 2),
        |fullSpaceWalshCorrK (GaloisField 2 r) h n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_uniform_moving_shift_walsh_linfty_Fq (K := GaloisField 2 r) hL

theorem cor_exp2_binary_goldbach_mobius_ZMod2 :
    letI : ∀ n, Fintype (MonicDegK (ZMod 2) n) := fun n => fintypeMonicDegK (ZMod 2) n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : (ZMod 2)[X]), N ≠ 0 → N.natDegree < n →
        |(1 / (qK (ZMod 2) : ℝ) ^ n) * ∑ F : MonicDegK (ZMod 2) n, (muK F.1 * muK (N - F.1) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  cor_exp2_binary_goldbach_mobius_Fq (K := ZMod 2)

theorem cor_exp2_binary_goldbach_mobius_GaloisField (r : ℕ) (hr : 1 ≤ r) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    letI : ∀ n, Fintype (MonicDegK (GaloisField 2 r) n) := fun n => fintypeMonicDegK (GaloisField 2 r) n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : (GaloisField 2 r)[X]), N ≠ 0 → N.natDegree < n →
        |(1 / (qK (GaloisField 2 r) : ℝ) ^ n) *
            ∑ F : MonicDegK (GaloisField 2 r) n, (muK F.1 * muK (N - F.1) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact cor_exp2_binary_goldbach_mobius_Fq (K := GaloisField 2 r)

end ConcreteFields

end Char2Chowla.Part30b
