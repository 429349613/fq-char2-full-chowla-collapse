/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part2DoubleFrobenius
import Char2Chowla.Part4FullSpaceL1
import Char2Chowla.Part5Char2PolyBridge
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part12DoubleFrobeniusAndCRTPlancherel
import Char2Chowla.Part14SmoothFactorAndFourRegionAssembly
import Char2Chowla.Part16EndToEndFullSpaceChowla
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 17d: Region III, Region IV and the unconditional full-space Theorem 1.1

This module closes, over `(ZMod 2)[X]` and against the shared 22-module `.olean` cache
(Parts 1-14, 15a-15d, 16, 17a, 17b), the following pieces of the Fruit 1 architecture:

* the exact shared bridge proposition `DoubleFrobCRTFactorizationProp`, identical to the one
  consumed by Wave 96-A (`Part17c`);
* the **affine Frobenius parametrization** `box_frobenius_split_equiv` of the monic degree-`m`
  box by `degreeLT (m + 1) / 2 × degreeLT (m / 2)`;
* the **orthogonal-complement degree test** `orth_complement_degreeLT` for the
  `resInf (·, M₁)` pairing;
* the **unconditional Region III real bound** `region_III_real_bound`.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Char2Chowla.Part17d

open Polynomial Finset

/-! ## 0. The exact shared bridge interface -/

/-- **The shared Double-Frobenius CRT factorization bridge.**

For `F₁` in Region IV this proposition records the existence of the global multiplicative
factorization of the Frobenius box integrand into a squarefull-part factor `chiH` (constant on
cosets modulo `H = sqfullPart F₁`) and the local prime factors `chiP P` (constant modulo `P`),
together with the local `L^∞` and `L¹` bounds on the 2D Walsh transform of each local factor at
a prime not dividing the shift `h₀`. -/
def DoubleFrobCRTFactorizationProp (m : ℕ) (h₀ F₁ : (ZMod 2)[X]) : Prop :=
  ∃ (chiH : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (chiP : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ),
    (∀ A B, chiH A B = chiH (A %ₘ Char2Chowla.Part17a.sqfullPart F₁)
      (B %ₘ Char2Chowla.Part17a.sqfullPart F₁)) ∧
    (∀ A B, |chiH A B| ≤ 1) ∧
    (∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
      (∀ A B, chiP P A B = chiP P (A %ₘ P) (B %ₘ P)) ∧
      (∀ A B, |chiP P A B| ≤ 1)) ∧
    (∀ F₀ : Char2Chowla.Part16.MonicDeg m,
      (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
        Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
        chiH (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) *
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
            chiP P (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1)) ∧
    (∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁), ¬ (P ∣ h₀) →
      ∀ (hP : P.Monic) (hIrr : Irreducible P),
        letI : Fact (Irreducible P) := ⟨hIrr⟩
        letI : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
        letI : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
        let W : AdjoinRoot P × AdjoinRoot P → ℤ := fun p =>
          ∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
            ∑ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
              chiP P a.1 b.1 * Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
                (p.1 * AdjoinRoot.mk P a.1 + p.2 * AdjoinRoot.mk P b.1))
        (∀ u v, |W (u, v)| ≤ 4 * (Fintype.card (AdjoinRoot P) : ℤ)) ∧
        ((∑ p : AdjoinRoot P × AdjoinRoot P,
          (|W p| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
            (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (2 / 3 : ℝ)))

/-! ## 1. The affine Frobenius parametrization of the monic box -/

/-- Coefficients of a `Finset` sum of polynomials. -/
theorem coeff_sum_poly {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  let phi : (ZMod 2)[X] →+ ZMod 2 :=
    { toFun := fun p => p.coeff n
      map_zero' := by simp
      map_add' := fun p q => by simp }
  exact map_sum phi f s

/-- `(split0 F).coeff j = F.coeff (2 * j)`. -/
theorem coeff_split0_eq (F : (ZMod 2)[X]) (j : ℕ) :
    (Char2Chowla.Part5.split0 F).coeff j = F.coeff (2 * j) := by
  unfold Char2Chowla.Part5.split0
  rw [coeff_sum_poly]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [Finset.sum_eq_zero]
    · symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]

/-- `(split1 F).coeff j = F.coeff (2 * j + 1)`. -/
theorem coeff_split1_eq (F : (ZMod 2)[X]) (j : ℕ) :
    (Char2Chowla.Part5.split1 F).coeff j = F.coeff (2 * j + 1) := by
  unfold Char2Chowla.Part5.split1
  rw [coeff_sum_poly]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hj : j ≤ F.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_range]
      omega
  · rw [Finset.sum_eq_zero]
    · symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]

/-- `2 = 0` in `(ZMod 2)[X]`. -/
theorem two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  have h : ((2 : ℕ) : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_eq_natCast, CharP.cast_eq_zero (ZMod 2) 2, map_zero]
  simpa using h

/-- In characteristic `2` a polynomial is its own additive inverse. -/
theorem add_self_eq_zero_poly (p : (ZMod 2)[X]) : p + p = 0 := by
  rw [← two_mul, two_eq_zero_poly, zero_mul]

/-- A polynomial in `degreeLT n` has vanishing coefficient at every index at least `n`. -/
theorem coeff_eq_zero_of_mem_degreeLT {p : (ZMod 2)[X]} {n j : ℕ}
    (hp : p ∈ Polynomial.degreeLT (ZMod 2) n) (hj : n ≤ j) : p.coeff j = 0 :=
  Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hp) (WithBot.coe_le_coe.mpr hj))

/-- The `A`-shift of the affine Frobenius parametrization: `X ^ (m / 2)` for even `m` and `0`
for odd `m`. -/
noncomputable def aShift (m : ℕ) : (ZMod 2)[X] :=
  if Even m then Polynomial.X ^ (m / 2) else 0

/-- The `B`-shift of the affine Frobenius parametrization: `X ^ ((m - 1) / 2)` for odd `m` and
`0` for even `m`. -/
noncomputable def bShift (m : ℕ) : (ZMod 2)[X] :=
  if Odd m then Polynomial.X ^ ((m - 1) / 2) else 0

/-- The two shifts satisfy the leading-term identity `A0 ^ 2 + X * B0 ^ 2 = X ^ m`. -/
theorem aShift_sq_add_bShift_sq (m : ℕ) :
    (aShift m) ^ 2 + Polynomial.X * (bShift m) ^ 2 = Polynomial.X ^ m := by
  rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hE : Even m := ⟨s, hs⟩
    have hO : ¬ Odd m := Nat.not_odd_iff_even.mpr hE
    have ha : aShift m = Polynomial.X ^ (m / 2) := by simp [aShift, hE]
    have hb : bShift m = 0 := by simp [bShift, hO]
    rw [ha, hb, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, ← pow_mul]
    congr 1
    omega
  · have hO : Odd m := ⟨s, hs⟩
    have hE : ¬ Even m := Nat.not_even_iff_odd.mpr hO
    have ha : aShift m = 0 := by simp [aShift, hE]
    have hb : bShift m = Polynomial.X ^ ((m - 1) / 2) := by simp [bShift, hO]
    rw [ha, hb, zero_pow (by decide : 2 ≠ 0), zero_add, sq, ← pow_add, mul_comm, ← pow_succ]
    congr 1
    omega

/-- The Frobenius box polynomial `X ^ m + a ^ 2 + X * b ^ 2` in the shifted coordinates. -/
theorem frobBox_eq (m : ℕ) (a b : (ZMod 2)[X]) :
    Polynomial.X ^ m + (a ^ 2 + Polynomial.X * b ^ 2) =
      (a + aShift m) ^ 2 + Polynomial.X * (b + bShift m) ^ 2 := by
  have h1 : (a + aShift m) ^ 2 = a ^ 2 + (aShift m) ^ 2 := CharTwo.add_sq a (aShift m)
  have h2 : (b + bShift m) ^ 2 = b ^ 2 + (bShift m) ^ 2 := CharTwo.add_sq b (bShift m)
  have h3 : (aShift m) ^ 2 + Polynomial.X * (bShift m) ^ 2 = Polynomial.X ^ m :=
    aShift_sq_add_bShift_sq m
  calc Polynomial.X ^ m + (a ^ 2 + Polynomial.X * b ^ 2)
      = a ^ 2 + Polynomial.X * b ^ 2 +
          ((aShift m) ^ 2 + Polynomial.X * (bShift m) ^ 2) := by rw [h3]; ring
    _ = (a ^ 2 + (aShift m) ^ 2) + Polynomial.X * (b ^ 2 + (bShift m) ^ 2) := by ring
    _ = (a + aShift m) ^ 2 + Polynomial.X * (b + bShift m) ^ 2 := by rw [h1, h2]

/-- `split0 F0 + aShift m` lies in `degreeLT ((m + 1) / 2)`. -/
theorem frobA_mem (m : ℕ) (F₀ : Char2Chowla.Part16.MonicDeg m) :
    Char2Chowla.Part5.split0 F₀.1 + aShift m ∈
      Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [Polynomial.coeff_add, coeff_split0_eq]
  have htop : F₀.1.coeff m = 1 := by
    have hA : F₀.1.coeff F₀.1.natDegree = 1 := F₀.2.1.leadingCoeff
    rwa [F₀.2.2] at hA
  rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hE : Even m := ⟨s, hs⟩
    have ha : aShift m = Polynomial.X ^ (m / 2) := by simp [aShift, hE]
    rw [ha, Polynomial.coeff_X_pow]
    by_cases hjm : m < 2 * j
    · have hne : j ≠ m / 2 := by omega
      have h0 : F₀.1.coeff (2 * j) = 0 := by
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        rw [F₀.2.2]
        omega
      simp only [h0, hne, ↓reduceIte, add_zero]
    · have hj2 : 2 * j = m := by omega
      have hjeq : j = m / 2 := by omega
      rw [hj2, htop, hjeq]
      simp only [↓reduceIte]
      decide
  · have hE : ¬ Even m := Nat.not_even_iff_odd.mpr ⟨s, hs⟩
    have ha : aShift m = 0 := by simp [aShift, hE]
    rw [ha, Polynomial.coeff_zero, add_zero]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [F₀.2.2]
    omega

/-- `split1 F0 + bShift m` lies in `degreeLT (m / 2)`. -/
theorem frobB_mem (m : ℕ) (F₀ : Char2Chowla.Part16.MonicDeg m) :
    Char2Chowla.Part5.split1 F₀.1 + bShift m ∈
      Polynomial.degreeLT (ZMod 2) (m / 2) := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro j hj
  rw [Polynomial.coeff_add, coeff_split1_eq]
  have htop : F₀.1.coeff m = 1 := by
    have hA : F₀.1.coeff F₀.1.natDegree = 1 := F₀.2.1.leadingCoeff
    rwa [F₀.2.2] at hA
  rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hO : ¬ Odd m := Nat.not_odd_iff_even.mpr ⟨s, hs⟩
    have hb : bShift m = 0 := by simp [bShift, hO]
    rw [hb, Polynomial.coeff_zero, add_zero]
    refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    rw [F₀.2.2]
    omega
  · have hO : Odd m := ⟨s, hs⟩
    have hb : bShift m = Polynomial.X ^ ((m - 1) / 2) := by simp [bShift, hO]
    rw [hb, Polynomial.coeff_X_pow]
    by_cases hjm : m < 2 * j + 1
    · have hne : j ≠ (m - 1) / 2 := by
        intro h
        have hq := Nat.div_mul_le_self (m - 1) 2
        rw [mul_comm] at hq
        have h1 : 2 * j ≤ m - 1 := by rw [h]; exact hq
        omega
      have h0 : F₀.1.coeff (2 * j + 1) = 0 := by
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        rw [F₀.2.2]
        omega
      simp only [h0, hne, ↓reduceIte, add_zero]
    · have hj2 : 2 * j + 1 = m := by omega
      have hjeq : j = (m - 1) / 2 := by
        have h3 : j ≤ (m - 1) / 2 := by
          rw [Nat.le_div_iff_mul_le (by norm_num)]
          omega
        have h4 : (m - 1) / 2 ≤ j := Nat.div_le_of_le_mul (by omega : m - 1 ≤ 2 * j)
        omega
      rw [hj2, htop, hjeq]
      simp only [↓reduceIte]
      decide

/-- The Frobenius box polynomial `X ^ m + a ^ 2 + X * b ^ 2` is monic of degree `m`. -/
theorem frobBox_monic_deg (m : ℕ) (hm : 1 ≤ m)
    (a : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2))
    (b : Polynomial.degreeLT (ZMod 2) (m / 2)) :
    (Polynomial.X ^ m + (a.1 ^ 2 + Polynomial.X * b.1 ^ 2)).Monic ∧
      (Polynomial.X ^ m + (a.1 ^ 2 + Polynomial.X * b.1 ^ 2)).natDegree = m := by
  have hA2 : (a.1 ^ 2).natDegree < m := by
    by_cases h0 : a.1 = 0
    · rw [h0, sq, mul_zero, Polynomial.natDegree_zero]
      omega
    · have hlt : a.1.natDegree < (m + 1) / 2 := by
        have hd : a.1.degree < (((m + 1) / 2 : ℕ) : WithBot ℕ) :=
          Polynomial.mem_degreeLT.mp a.2
        rw [Polynomial.degree_eq_natDegree h0] at hd
        exact WithBot.coe_lt_coe.mp hd
      rw [Polynomial.natDegree_pow]
      omega
  have hB2 : (Polynomial.X * b.1 ^ 2).natDegree < m := by
    by_cases h0 : b.1 = 0
    · rw [h0, sq, mul_zero, mul_zero, Polynomial.natDegree_zero]
      omega
    · have hlt : b.1.natDegree < m / 2 := by
        have hd : b.1.degree < ((m / 2 : ℕ) : WithBot ℕ) :=
          Polynomial.mem_degreeLT.mp b.2
        rw [Polynomial.degree_eq_natDegree h0] at hd
        exact WithBot.coe_lt_coe.mp hd
      have hle : (Polynomial.X * b.1 ^ 2).natDegree ≤ 1 + 2 * b.1.natDegree := by
        calc (Polynomial.X * b.1 ^ 2).natDegree
            ≤ Polynomial.X.natDegree + (b.1 ^ 2).natDegree := Polynomial.natDegree_mul_le
          _ = 1 + 2 * b.1.natDegree := by
              rw [Polynomial.natDegree_X, Polynomial.natDegree_pow]
      omega
  have hsum : (a.1 ^ 2 + Polynomial.X * b.1 ^ 2).natDegree < m := by
    have := Polynomial.natDegree_add_le (a.1 ^ 2) (Polynomial.X * b.1 ^ 2)
    omega
  have hXdeg : (Polynomial.X ^ m : (ZMod 2)[X]).natDegree = m := Polynomial.natDegree_X_pow m
  have hFdeg : (Polynomial.X ^ m + (a.1 ^ 2 + Polynomial.X * b.1 ^ 2)).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hXdeg]; exact hsum), hXdeg]
  refine ⟨?_, hFdeg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hFdeg, Polynomial.coeff_add]
  have h1 : (Polynomial.X ^ m : (ZMod 2)[X]).coeff m = 1 := Polynomial.coeff_X_pow_self m
  have h2 : (a.1 ^ 2 + Polynomial.X * b.1 ^ 2).coeff m = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hsum
  rw [h1, h2]
  decide

/-- **The affine Frobenius parametrization of the monic box.**  The monic degree-`m`
polynomials over `F2` are in bijection with `degreeLT ((m + 1) / 2) x degreeLT (m / 2)` via
`F0 |-> (split0 F0 + aShift m, split1 F0 + bShift m)`, with inverse
`(a, b) |-> X ^ m + a ^ 2 + X * b ^ 2`. -/
noncomputable def boxFrobeniusSplitEquiv (m : ℕ) (hm : 1 ≤ m) :
    Char2Chowla.Part16.MonicDeg m ≃
      Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) × Polynomial.degreeLT (ZMod 2) (m / 2) where
  toFun F₀ := (⟨Char2Chowla.Part5.split0 F₀.1 + aShift m, frobA_mem m F₀⟩,
               ⟨Char2Chowla.Part5.split1 F₀.1 + bShift m, frobB_mem m F₀⟩)
  invFun p := ⟨Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2),
    frobBox_monic_deg m hm p.1 p.2⟩
  left_inv F₀ := by
    apply Subtype.ext
    change Polynomial.X ^ m +
      ((Char2Chowla.Part5.split0 F₀.1 + aShift m) ^ 2 +
        Polynomial.X * (Char2Chowla.Part5.split1 F₀.1 + bShift m) ^ 2) = F₀.1
    have hsplit : F₀.1 = (Char2Chowla.Part5.split0 F₀.1) ^ 2 +
        Polynomial.X * (Char2Chowla.Part5.split1 F₀.1) ^ 2 :=
      Char2Chowla.Part5.frobenius_split_exists F₀.1
    have hsq1 : (Char2Chowla.Part5.split0 F₀.1 + aShift m) ^ 2 =
        (Char2Chowla.Part5.split0 F₀.1) ^ 2 + (aShift m) ^ 2 :=
      CharTwo.add_sq _ _
    have hsq2 : (Char2Chowla.Part5.split1 F₀.1 + bShift m) ^ 2 =
        (Char2Chowla.Part5.split1 F₀.1) ^ 2 + (bShift m) ^ 2 :=
      CharTwo.add_sq _ _
    calc Polynomial.X ^ m +
            ((Char2Chowla.Part5.split0 F₀.1 + aShift m) ^ 2 +
              Polynomial.X * (Char2Chowla.Part5.split1 F₀.1 + bShift m) ^ 2)
        = Polynomial.X ^ m + ((Char2Chowla.Part5.split0 F₀.1) ^ 2 + (aShift m) ^ 2 +
            (Polynomial.X * (Char2Chowla.Part5.split1 F₀.1) ^ 2 +
              Polynomial.X * (bShift m) ^ 2)) := by
          rw [hsq1, hsq2]
          ring
      _ = ((Char2Chowla.Part5.split0 F₀.1) ^ 2 +
            Polynomial.X * (Char2Chowla.Part5.split1 F₀.1) ^ 2) +
            (Polynomial.X ^ m + ((aShift m) ^ 2 + Polynomial.X * (bShift m) ^ 2)) := by ring
      _ = ((Char2Chowla.Part5.split0 F₀.1) ^ 2 +
            Polynomial.X * (Char2Chowla.Part5.split1 F₀.1) ^ 2) +
            (Polynomial.X ^ m + Polynomial.X ^ m) := by rw [aShift_sq_add_bShift_sq m]
      _ = (Char2Chowla.Part5.split0 F₀.1) ^ 2 +
            Polynomial.X * (Char2Chowla.Part5.split1 F₀.1) ^ 2 := by
          rw [add_self_eq_zero_poly, add_zero]
      _ = F₀.1 := hsplit.symm
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      show Char2Chowla.Part5.split0
          (Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)) + aShift m = p.1.1
      obtain ⟨hA, _⟩ := Char2Chowla.Part5.frobenius_split_unique
        (F := Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2))
        (A := p.1.1 + aShift m) (B := p.2.1 + bShift m)
        (A' := Char2Chowla.Part5.split0
          (Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        (B' := Char2Chowla.Part5.split1
          (Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        ((frobBox_eq m p.1.1 p.2.1).symm.trans
          (Char2Chowla.Part5.frobenius_split_exists _))
      rw [← hA, add_assoc, add_self_eq_zero_poly, add_zero]
    · apply Subtype.ext
      show Char2Chowla.Part5.split1
          (Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)) + bShift m = p.2.1
      obtain ⟨_, hB⟩ := Char2Chowla.Part5.frobenius_split_unique
        (F := Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2))
        (A := p.1.1 + aShift m) (B := p.2.1 + bShift m)
        (A' := Char2Chowla.Part5.split0
          (Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        (B' := Char2Chowla.Part5.split1
          (Polynomial.X ^ m + (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        ((frobBox_eq m p.1.1 p.2.1).symm.trans
          (Char2Chowla.Part5.frobenius_split_exists _))
      rw [← hB, add_assoc, add_self_eq_zero_poly, add_zero]

/-- **Reindexing a monic-box sum by the affine Frobenius coordinates.** -/
theorem sum_monicDeg_eq_sum_frobBox {α : Type*} [AddCommMonoid α] (m : ℕ) (hm : 1 ≤ m)
    (φ : (ZMod 2)[X] → (ZMod 2)[X] → α) :
    (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        φ (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1)) =
      ∑ a : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2),
        ∑ b : Polynomial.degreeLT (ZMod 2) (m / 2),
          φ (a.1 + aShift m) (b.1 + bShift m) := by
  have hfun : ∀ F₀ : Char2Chowla.Part16.MonicDeg m,
      φ (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) =
        φ (Char2Chowla.Part5.split0 F₀.1 + aShift m + aShift m)
          (Char2Chowla.Part5.split1 F₀.1 + bShift m + bShift m) := by
    intro F₀
    rw [add_assoc, add_assoc, add_self_eq_zero_poly, add_self_eq_zero_poly,
      add_zero, add_zero]
  calc (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          φ (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1))
      = ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          φ (Char2Chowla.Part5.split0 F₀.1 + aShift m + aShift m)
            (Char2Chowla.Part5.split1 F₀.1 + bShift m + bShift m) :=
        Finset.sum_congr rfl (fun F₀ _ => hfun F₀)
    _ = ∑ p : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) ×
          Polynomial.degreeLT (ZMod 2) (m / 2),
          φ (p.1.1 + aShift m) (p.2.1 + bShift m) :=
        Fintype.sum_equiv (boxFrobeniusSplitEquiv m hm)
          (f := fun F₀ : Char2Chowla.Part16.MonicDeg m =>
            φ (Char2Chowla.Part5.split0 F₀.1 + aShift m + aShift m)
              (Char2Chowla.Part5.split1 F₀.1 + bShift m + bShift m))
          (g := fun p : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2) ×
            Polynomial.degreeLT (ZMod 2) (m / 2) => φ (p.1.1 + aShift m) (p.2.1 + bShift m))
          (fun _ => by rfl)
    _ = ∑ a : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2),
          ∑ b : Polynomial.degreeLT (ZMod 2) (m / 2),
            φ (a.1 + aShift m) (b.1 + bShift m) := Fintype.sum_prod_type _

/-- The Frobenius box integrand expressed in the `(A, B)` coordinates. -/
noncomputable def boxTermAB (h₀ F₁ A B : (ZMod 2)[X]) : ℝ :=
  ((Char2Chowla.Part5.muZMod2 ((A ^ 2 + Polynomial.X * B ^ 2) ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2
        ((A ^ 2 + Polynomial.X * B ^ 2) ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) : ℝ)

/-- The box integrand only depends on the Frobenius halves of `F0`. -/
theorem boxTerm_eq_boxTermAB (m : ℕ) (h₀ : (ZMod 2)[X])
    (F₀ : Char2Chowla.Part16.MonicDeg m) (F₁ : Polynomial.degreeLT (ZMod 2) m) :
    Char2Chowla.Part16.boxTerm m h₀ F₀ F₁ =
      boxTermAB h₀ F₁.1 (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) := by
  unfold Char2Chowla.Part16.boxTerm boxTermAB
  have hsq : F₀.1 ^ 2 = ((Char2Chowla.Part5.split0 F₀.1) ^ 2 +
      Polynomial.X * (Char2Chowla.Part5.split1 F₀.1) ^ 2) ^ 2 :=
    congrArg (fun q : (ZMod 2)[X] => q ^ 2)
      (Char2Chowla.Part5.frobenius_split_exists F₀.1)
  rw [hsq]

/-- **Reindexing the Region IV fibre sum by the affine Frobenius coordinates.** -/
theorem sum_boxTerm_eq_sum_frobBox (m : ℕ) (hm : 1 ≤ m) (h₀ : (ZMod 2)[X])
    (F₁ : Polynomial.degreeLT (ZMod 2) m) :
    (∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁) =
      ∑ a : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2),
        ∑ b : Polynomial.degreeLT (ZMod 2) (m / 2),
          boxTermAB h₀ F₁.1 (a.1 + aShift m) (b.1 + bShift m) := by
  calc (∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁)
      = ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          boxTermAB h₀ F₁.1 (Char2Chowla.Part5.split0 F₀.1) (Char2Chowla.Part5.split1 F₀.1) :=
        Finset.sum_congr rfl (fun F₀ _ => boxTerm_eq_boxTermAB m h₀ F₀ F₁)
    _ = ∑ a : Polynomial.degreeLT (ZMod 2) ((m + 1) / 2),
          ∑ b : Polynomial.degreeLT (ZMod 2) (m / 2),
            boxTermAB h₀ F₁.1 (a.1 + aShift m) (b.1 + bShift m) :=
        sum_monicDeg_eq_sum_frobBox m hm (boxTermAB h₀ F₁.1)

/-! ## 2. The orthogonal-complement degree test for the `resInf` pairing -/

/-- **The orthogonal-complement degree test.**  For a monic `M₁` of positive degree, a polynomial
`H` of degree `≤ mA ≤ deg H + deg M₁`, and any `v`, the residue functional
`x ↦ resInf (v * (H * x), M₁)` vanishes on all of `degreeLT (mA - deg H)` exactly when
`(v * H) %ₘ M₁` has degree `< deg H + deg M₁ - mA`. -/
theorem orth_complement_degreeLT {H M₁ v : (ZMod 2)[X]} (hM : M₁.Monic)
    (h1 : 1 ≤ M₁.natDegree) {mA : ℕ}
    (hh : H.natDegree ≤ mA) (hm : mA ≤ H.natDegree + M₁.natDegree) :
    (∀ x ∈ Polynomial.degreeLT (ZMod 2) (mA - H.natDegree),
      Char2Chowla.Part11.resInf (v * (H * x)) M₁ = 0) ↔
    (v * H) %ₘ M₁ ∈ Polynomial.degreeLT (ZMod 2) (H.natDegree + M₁.natDegree - mA) := by
  set r : (ZMod 2)[X] := (v * H) %ₘ M₁
  have hrmem : r ∈ Polynomial.degreeLT (ZMod 2) M₁.natDegree := by
    rw [Polynomial.mem_degreeLT]
    have hd : r.natDegree < M₁.natDegree :=
      Polynomial.natDegree_modByMonic_lt (v * H) hM
        (Char2Chowla.Part11.ne_one_of_one_le_natDegree h1)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hd)
  have hred : ∀ x : (ZMod 2)[X],
      Char2Chowla.Part11.resInf (v * (H * x)) M₁ = Char2Chowla.Part11.resInf (r * x) M₁ := by
    intro x
    have hbez : v * H - r = M₁ * ((v * H) /ₘ M₁) := by
      have h := Polynomial.modByMonic_add_div (v * H) M₁
      calc v * H - r = (r + M₁ * ((v * H) /ₘ M₁)) - r := by rw [h]
        _ = M₁ * ((v * H) /ₘ M₁) := by ring
    have hdvd : M₁ ∣ v * (H * x) - r * x := by
      have hsub : v * (H * x) - r * x = (v * H - r) * x := by ring
      rw [hsub, hbez]
      exact dvd_mul_of_dvd_left (dvd_mul_right M₁ _) x
    exact Char2Chowla.Part17b.resInf_eq_of_dvd_sub hM h1 hdvd
  constructor
  · intro hx
    by_contra hnot
    have hr0 : r ≠ 0 := by
      intro h0
      apply hnot
      rw [Polynomial.mem_degreeLT, h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    have hrdeg : r.natDegree < M₁.natDegree := by
      have hd : r.degree < (M₁.natDegree : WithBot ℕ) := Polynomial.mem_degreeLT.mp hrmem
      rw [Polynomial.degree_eq_natDegree hr0] at hd
      exact WithBot.coe_lt_coe.mp hd
    have hge : H.natDegree + M₁.natDegree - mA ≤ r.natDegree := by
      by_contra hlt
      apply hnot
      rw [Polynomial.mem_degreeLT]
      rw [← Polynomial.natDegree_lt_iff_degree_lt hr0]
      omega
    set j : ℕ := M₁.natDegree - 1 - r.natDegree
    have hjlt : j < mA - H.natDegree := by
      have hkey : (j : ℤ) + (H.natDegree : ℤ) < (mA : ℤ) := by
        have hjZ : (j : ℤ) = (M₁.natDegree : ℤ) - 1 - (r.natDegree : ℤ) := by
          dsimp only [j]
          omega
        have hgeZ : (H.natDegree : ℤ) + (M₁.natDegree : ℤ) - (mA : ℤ) ≤ (r.natDegree : ℤ) := by
          have hcast : ((H.natDegree + M₁.natDegree - mA : ℕ) : ℤ) =
              (H.natDegree : ℤ) + (M₁.natDegree : ℤ) - (mA : ℤ) := by omega
          have hle : ((H.natDegree + M₁.natDegree - mA : ℕ) : ℤ) ≤ (r.natDegree : ℤ) := by
            exact_mod_cast hge
          omega
        have hmZ : (mA : ℤ) ≤ (H.natDegree : ℤ) + (M₁.natDegree : ℤ) := by exact_mod_cast hm
        have h1Z : (1 : ℤ) ≤ (M₁.natDegree : ℤ) := by exact_mod_cast h1
        omega
      have hhZ : (H.natDegree : ℤ) ≤ (mA : ℤ) := by exact_mod_cast hh
      omega
    have hjmem : (Polynomial.X ^ j : (ZMod 2)[X]) ∈
        Polynomial.degreeLT (ZMod 2) (mA - H.natDegree) := by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact WithBot.coe_lt_coe.mpr hjlt
    have hzero := hx (Polynomial.X ^ j) hjmem
    rw [hred, Char2Chowla.Part11.resInf_eq_coeff h1] at hzero
    have hdeg : (r * Polynomial.X ^ j).natDegree < M₁.natDegree := by
      rw [Polynomial.natDegree_mul hr0 (pow_ne_zero j Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
      omega
    rw [Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hM hdeg] at hzero
    have hidx : M₁.natDegree - 1 = (M₁.natDegree - 1 - j) + j := by omega
    have hidx2 : M₁.natDegree - 1 - j = r.natDegree := by omega
    rw [hidx, Polynomial.coeff_mul_X_pow, hidx2, Polynomial.coeff_natDegree] at hzero
    have hlc : r.leadingCoeff = 1 := (Char2Chowla.Part17a.monic_of_ne_zero hr0).leadingCoeff
    rw [hlc] at hzero
    exact absurd hzero (by decide)
  · intro hr x hx
    rw [hred, Char2Chowla.Part11.resInf_eq_coeff h1]
    have hsd : H.natDegree + M₁.natDegree - mA + (mA - H.natDegree) = M₁.natDegree := by omega
    by_cases hr0 : r = 0
    · rw [hr0, zero_mul, Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hM
        (by rw [Polynomial.natDegree_zero]; omega), Polynomial.coeff_zero]
    · by_cases hx0 : x = 0
      · rw [hx0, mul_zero, Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hM
          (by rw [Polynomial.natDegree_zero]; omega), Polynomial.coeff_zero]
      · have hrdeg : r.natDegree < H.natDegree + M₁.natDegree - mA := by
          have hd : r.degree < ((H.natDegree + M₁.natDegree - mA : ℕ) : WithBot ℕ) :=
            Polynomial.mem_degreeLT.mp hr
          rw [Polynomial.degree_eq_natDegree hr0] at hd
          exact WithBot.coe_lt_coe.mp hd
        have hxdeg : x.natDegree < mA - H.natDegree := by
          have hd : x.degree < ((mA - H.natDegree : ℕ) : WithBot ℕ) :=
            Polynomial.mem_degreeLT.mp hx
          rw [Polynomial.degree_eq_natDegree hx0] at hd
          exact WithBot.coe_lt_coe.mp hd
        have hmul : (r * x).natDegree = r.natDegree + x.natDegree :=
          Polynomial.natDegree_mul hr0 hx0
        have hlt : (r * x).natDegree < M₁.natDegree := by omega
        rw [Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hM hlt]
        refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
        omega

/-! ## 3. The unconditional Region III real bound -/

/-- The dyadic geometric sum `∑_{k=1}^n 2 ^ (-k)` equals `1 - 2 ^ (-n)`. -/
theorem sum_Icc_rpow_neg_two (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ (-(k : ℝ))) = 1 - (2 : ℝ) ^ (-(n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.rpow_neg_one]
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      have hstep : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(n : ℝ)) / 2 := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg_one, div_eq_mul_inv]
      rw [hstep]
      ring

/-- `∑_{k=1}^K 2 ^ (-k) ≤ 1`. -/
theorem sum_Icc_rpow_neg_two_le_one (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ))) ≤ 1 := by
  rw [sum_Icc_rpow_neg_two]
  have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(K : ℝ)) := by positivity
  linarith

/-- **Region III real bound.**  The normalized contribution of the stratum
`1 ≤ k ≤ K`, `deg H ≤ hstar` and `deg D_sm^all(F₁) > m / 2 - k` is at most
`e ^ e * y * exp (-α (m / 2 - K) + e * exp (α y))`. -/
theorem region_III_real_bound (h₀ : (ZMod 2)[X]) (m K hstar y : ℕ) (hy : 2 ≤ y)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : K ≤ m) :
    (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
              (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
              m / 2 - (m - F₁.1.natDegree) <
                (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ Real.exp (Real.exp 1) * (y : ℝ) *
          Real.exp (-α * ((m / 2 - K : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := by
  classical
  set S₃ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
        m / 2 - (m - F₁.1.natDegree) <
          (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree)
  set T : ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun k =>
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      F₁.1 ≠ 0 ∧ F₁.1.natDegree = m - k ∧
        m / 2 - k < (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree)
  have hsub : S₃ ⊆ (Finset.Icc 1 K).biUnion T := by
    intro F₁ hF₁
    obtain ⟨h0, hk1, hk2, _, hsm⟩ := (Finset.mem_filter.mp hF₁).2
    refine Finset.mem_biUnion.mpr ⟨m - F₁.1.natDegree, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, by omega, hsm⟩
  have hTcard : ∀ k ∈ Finset.Icc 1 K,
      (T k).card ≤ Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) := by
    intro k hk
    obtain ⟨_, hkK⟩ := Finset.mem_Icc.mp hk
    have hmono : Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - k) ≤
        Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) := by
      show (Char2Chowla.Part17a.smoothTailSet (m - k) y (m / 2 - k)).card ≤
        (Char2Chowla.Part17a.smoothTailSet (m - k) y (m / 2 - K)).card
      have hsub : m / 2 - K ≤ m / 2 - k := Nat.sub_le_sub_left hkK (m / 2)
      refine Finset.card_le_card ?_
      intro F hF
      obtain ⟨hu, hL⟩ := Finset.mem_filter.mp hF
      exact Finset.mem_filter.mpr ⟨hu, lt_of_le_of_lt hsub hL⟩
    have hcond : ∀ F₁ ∈ T k, F₁.1 ≠ 0 ∧ F₁.1.natDegree = m - k := by
      intro F₁ hF₁
      obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hF₁).2
      exact ⟨h1, h2⟩
    have hbij : (T k).card =
        (Char2Chowla.Part17a.smoothTailSet (m - k) y (m / 2 - k)).card := by
      refine Finset.card_bij
        (fun F₁ hF₁ => (⟨F₁.1, Char2Chowla.Part17a.monic_of_ne_zero (hcond F₁ hF₁).1,
          (hcond F₁ hF₁).2⟩ : Char2Chowla.Part16.MonicDeg (m - k))) ?_ ?_ ?_
      · intro F₁ hF₁
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        obtain ⟨_, _, hL⟩ := (Finset.mem_filter.mp hF₁).2
        exact hL
      · intro F₁ hF₁ F₁' hF₁' heq
        exact Subtype.ext
          (congrArg (fun q : Char2Chowla.Part16.MonicDeg (m - k) => q.1) heq)
      · intro G hG
        obtain ⟨_, hL⟩ := Finset.mem_filter.mp hG
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hmlt : G.1.natDegree < m := by
          rw [G.2.2]
          have h2 : 1 ≤ m := le_trans hk1 (le_trans hkK hK)
          have h1 : m - k ≤ m - 1 := Nat.sub_le_sub_left hk1 m
          omega
        refine ⟨⟨G.1, Polynomial.mem_degreeLT.mpr
          (lt_of_le_of_lt Polynomial.degree_le_natDegree
            (WithBot.coe_lt_coe.mpr hmlt))⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.2.1.ne_zero, G.2.2, hL⟩
        · exact Subtype.ext rfl
    exact le_trans (le_of_eq hbij) hmono
  have hcard1 : S₃.card ≤ ∑ k ∈ Finset.Icc 1 K,
      Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) := by
    calc S₃.card ≤ ((Finset.Icc 1 K).biUnion T).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (T k).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) :=
          Finset.sum_le_sum hTcard
  have hcard : (S₃.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K,
      (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ) := by
    exact_mod_cast hcard1
  have hterm : ∀ F₀ : Char2Chowla.Part16.MonicDeg m,
      (∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤ (S₃.card : ℝ) := by
    intro F₀
    calc (∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ _F₁ ∈ S₃, (1 : ℝ) :=
          Finset.sum_le_sum fun F₁ _ => Char2Chowla.Part17a.abs_boxTerm_le_one m h₀ F₀ F₁
      _ = (S₃.card : ℝ) := by simp
  have hsum : (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
      (2 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 K,
        (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ) := by
    calc (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (S₃.card : ℝ) :=
          Finset.sum_le_sum fun F₀ _ => hterm F₀
      _ = (2 : ℝ) ^ m * (S₃.card : ℝ) := by
          simp [Char2Chowla.Part16.card_monic_deg_zmod2]
      _ ≤ (2 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 K,
            (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
  set E : ℝ := Real.exp (Real.exp 1) * (y : ℝ) *
    Real.exp (-α * ((m / 2 - K : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
  have hEnn : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hrank : ∀ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ (-(k : ℝ)) *
        ((Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ) / (2 : ℝ) ^ (m - k)) ≤
      (2 : ℝ) ^ (-(k : ℝ)) * E := by
    intro k _
    have h := Char2Chowla.Part17a.rankin_smooth_squarefree_tail_zmod2
      (d := m - k) (L := m / 2 - K) hy hα0 hα1
    have h2 : (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ) /
        (2 : ℝ) ^ (m - k) ≤ E := le_trans h.1 h.2.2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpt : ∀ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ (-(k : ℝ)) *
        ((Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ) / (2 : ℝ) ^ (m - k)) =
      (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m *
        (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ)) := by
    intro k hk
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hkm : k ≤ m := le_trans hkK hK
    set c : ℝ := (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have h1 : (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) = (2 : ℝ) ^ m := by
      rw [← pow_add, Nat.add_sub_of_le hkm]
    have h2 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add, two_mul]
    calc ((2 : ℝ) ^ k)⁻¹ * (c / (2 : ℝ) ^ (m - k))
        = c / ((2 : ℝ) ^ k * (2 : ℝ) ^ (m - k)) := by ring
      _ = c / (2 : ℝ) ^ m := by rw [h1]
      _ = (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * c) := by
          rw [← h2]
          have hne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
          field_simp [hne]
  calc (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 K,
            (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m *
          (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ)) *
          ((Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K) : ℝ) / (2 : ℝ) ^ (m - k)) :=
        Finset.sum_congr rfl (fun k hk => (hpt k hk).symm)
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ)) * E := Finset.sum_le_sum hrank
    _ = (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ))) * E := by rw [← Finset.sum_mul]
    _ ≤ 1 * E := mul_le_mul_of_nonneg_right (sum_Icc_rpow_neg_two_le_one K) hEnn
    _ = E := one_mul E


/-! ## 4. The `resInf` character, its orthogonality and 2D Fourier inversion -/

/-- The `±1`-valued character `N |-> (-1) ^ resInf (N, M)` on `(ZMod 2)[X]`. -/
noncomputable def resChar (M : (ZMod 2)[X]) (N : (ZMod 2)[X]) : ℤ :=
  Char2Chowla.Part2.signZ2 (Char2Chowla.Part11.resInf N M)

theorem resChar_add (M : (ZMod 2)[X]) (N₁ N₂ : (ZMod 2)[X]) :
    resChar M (N₁ + N₂) = resChar M N₁ * resChar M N₂ := by
  unfold resChar
  rw [Char2Chowla.Part11.resInf_add, Char2Chowla.Part2.signZ2_add]

theorem resChar_mul_self (M : (ZMod 2)[X]) (N : (ZMod 2)[X]) :
    resChar M N * resChar M N = 1 :=
  Char2Chowla.Part2.signZ2_mul_self _

theorem resChar_eq_one_of_dvd {M N : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (h : M ∣ N) : resChar M N = 1 := by
  unfold resChar
  rw [Char2Chowla.Part17b.resInf_eq_zero_of_dvd hM h1 h, Char2Chowla.Part2.signZ2_zero]

theorem resChar_eq_neg_one_of_ne_zero {M N : (ZMod 2)[X]}
    (h : Char2Chowla.Part11.resInf N M ≠ 0) : resChar M N = -1 := by
  unfold resChar
  have h1 : Char2Chowla.Part11.resInf N M = 1 := by
    rcases Char2Chowla.Part17b.zmod2_dichotomy (Char2Chowla.Part11.resInf N M) with hz | ho
    · exact absurd hz h
    · exact ho
  rw [h1, Char2Chowla.Part2.signZ2_one]

/-- In characteristic `2`, `a + b = 0` iff `a = b`. -/
theorem add_eq_zero_iff_eq_poly {a b : (ZMod 2)[X]} : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = a + 0 := (add_zero a).symm
      _ = a + (b + b) := by rw [add_self_eq_zero_poly]
      _ = (a + b) + b := by rw [add_assoc]
      _ = 0 + b := by rw [h]
      _ = b := zero_add b
  · rintro rfl
    exact add_self_eq_zero_poly a

/-- A multiple of a monic polynomial that lies in `degreeLT (deg M)` is zero. -/
theorem eq_zero_of_dvd_of_mem_degreeLT {M p : (ZMod 2)[X]}
    (hM : M.Monic) (hp : p ∈ Polynomial.degreeLT (ZMod 2) M.natDegree) (h : M ∣ p) : p = 0 := by
  by_contra hne
  obtain ⟨q, hq⟩ := h
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hne hq
  have hdeg : p.natDegree < M.natDegree := by
    have hd : p.degree < (M.natDegree : WithBot ℕ) := Polynomial.mem_degreeLT.mp hp
    rw [Polynomial.degree_eq_natDegree hne] at hd
    exact WithBot.coe_lt_coe.mp hd
  rw [hq, Polynomial.natDegree_mul hM.ne_zero hq0] at hdeg
  omega

/-- **Non-degeneracy of the residue pairing on `degreeLT (deg M)`.**  Every nonzero
`r` in `degreeLT (deg M)` pairs nontrivially with a monomial. -/
theorem exists_resInf_ne_zero {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    {r : (ZMod 2)[X]} (hr : r ∈ Polynomial.degreeLT (ZMod 2) M.natDegree) (hr0 : r ≠ 0) :
    ∃ x ∈ Polynomial.degreeLT (ZMod 2) M.natDegree,
      Char2Chowla.Part11.resInf (r * x) M ≠ 0 := by
  have hrdeg : r.natDegree < M.natDegree := by
    have hd : r.degree < (M.natDegree : WithBot ℕ) := Polynomial.mem_degreeLT.mp hr
    rw [Polynomial.degree_eq_natDegree hr0] at hd
    exact WithBot.coe_lt_coe.mp hd
  set j : ℕ := M.natDegree - 1 - r.natDegree
  have hjlt : j < M.natDegree :=
    lt_of_le_of_lt (Nat.sub_le (M.natDegree - 1) r.natDegree) (by omega)
  refine ⟨Polynomial.X ^ j, ?_, ?_⟩
  · rw [Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr hjlt
  · rw [Char2Chowla.Part11.resInf_eq_coeff h1]
    have hdeg : (r * Polynomial.X ^ j).natDegree < M.natDegree := by
      rw [Polynomial.natDegree_mul hr0 (pow_ne_zero j Polynomial.X_ne_zero),
        Polynomial.natDegree_X_pow]
      omega
    rw [Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hM hdeg]
    have hidx : M.natDegree - 1 = r.natDegree + j := by omega
    rw [hidx, Polynomial.coeff_mul_X_pow, Polynomial.coeff_natDegree]
    have hlc : r.leadingCoeff = 1 := (Char2Chowla.Part17a.monic_of_ne_zero hr0).leadingCoeff
    rw [hlc]
    decide

/-- **Character orthogonality for the residue pairing.** -/
theorem sum_resChar_mul_eq {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (c : (ZMod 2)[X]) :
    (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree, resChar M (v.1 * c)) =
      if c %ₘ M = 0 then (2 : ℤ) ^ M.natDegree else 0 := by
  split_ifs with hc
  · have hdvd : M ∣ c := (Polynomial.modByMonic_eq_zero_iff_dvd hM).mp hc
    have h1' : ∀ v : Polynomial.degreeLT (ZMod 2) M.natDegree, resChar M (v.1 * c) = 1 := by
      intro v
      exact resChar_eq_one_of_dvd hM h1 (dvd_mul_of_dvd_right hdvd v.1)
    simp_rw [h1']
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast (Char2Chowla.Part16.card_degreeLT_zmod2 M.natDegree)
  · set r : (ZMod 2)[X] := c %ₘ M
    have hrmem : r ∈ Polynomial.degreeLT (ZMod 2) M.natDegree := by
      rw [Polynomial.mem_degreeLT]
      have hd : r.natDegree < M.natDegree :=
        Polynomial.natDegree_modByMonic_lt c hM
          (Char2Chowla.Part11.ne_one_of_one_le_natDegree h1)
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hd)
    obtain ⟨x₀, hx₀mem, hx₀ne⟩ := exists_resInf_ne_zero hM h1 hrmem hc
    set x₀' : Polynomial.degreeLT (ZMod 2) M.natDegree := ⟨x₀, hx₀mem⟩
    have hres : Char2Chowla.Part11.resInf (c * x₀) M =
        Char2Chowla.Part11.resInf (r * x₀) M := by
      have hbez : c - r = M * (c /ₘ M) := by
        have h := Polynomial.modByMonic_add_div c M
        calc c - r = (r + M * (c /ₘ M)) - r := by rw [h]
          _ = M * (c /ₘ M) := by ring
      have hdvd : M ∣ c * x₀ - r * x₀ := by
        have hsub : c * x₀ - r * x₀ = (c - r) * x₀ := by ring
        rw [hsub, hbez]
        exact dvd_mul_of_dvd_left (dvd_mul_right M _) x₀
      exact Char2Chowla.Part17b.resInf_eq_of_dvd_sub hM h1 hdvd
    have hcneg : resChar M (c * x₀) = -1 :=
      resChar_eq_neg_one_of_ne_zero (by rw [hres]; exact hx₀ne)
    set S : ℤ := ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree, resChar M (v.1 * c)
    have hshift : (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
        resChar M (v.1 * c + c * x₀)) = S :=
      Fintype.sum_equiv (Equiv.addRight x₀')
        (f := fun v : Polynomial.degreeLT (ZMod 2) M.natDegree =>
          resChar M (v.1 * c + c * x₀))
        (g := fun v : Polynomial.degreeLT (ZMod 2) M.natDegree => resChar M (v.1 * c))
        (fun v => by
          have hcoe : ((v + x₀' : Polynomial.degreeLT (ZMod 2) M.natDegree) : (ZMod 2)[X]) =
              v.1 + x₀ := by
            simp [x₀']
          show resChar M (v.1 * c + c * x₀) =
            resChar M (((v + x₀' : Polynomial.degreeLT (ZMod 2) M.natDegree) : (ZMod 2)[X]) * c)
          rw [hcoe, add_mul, mul_comm x₀ c])
    have hS : S = -S := by
      calc S = ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
              resChar M (v.1 * c + c * x₀) := hshift.symm
        _ = ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
              resChar M (v.1 * c) * (-1) :=
            Finset.sum_congr rfl (fun v _ => by rw [resChar_add, hcneg])
        _ = -S := by rw [← Finset.sum_mul]; ring
    change S = 0
    omega

/-- A double sum of a product factors. -/
theorem sum_sum_mul_mul {ι₁ ι₂ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (c : ℤ) (f : ι₁ → ℤ) (g : ι₂ → ℤ) :
    (∑ x ∈ s₁, ∑ y ∈ s₂, c * f x * g y) = c * (∑ x ∈ s₁, f x) * (∑ y ∈ s₂, g y) := by
  have h1 : ∀ x, (∑ y ∈ s₂, c * f x * g y) = (c * f x) * ∑ y ∈ s₂, g y := by
    intro x
    rw [Finset.mul_sum]
  simp_rw [h1]
  rw [← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]

/-- The `resInf` character sum over `degreeLT (deg M)` against `c + d`. -/
theorem sum_resChar_add_eq {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (c d : Polynomial.degreeLT (ZMod 2) M.natDegree) :
    (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree, resChar M (v.1 * (c.1 + d.1))) =
      if c = d then (2 : ℤ) ^ M.natDegree else 0 := by
  rw [sum_resChar_mul_eq hM h1 (c.1 + d.1)]
  by_cases hcd : c = d
  · subst hcd
    have h0 : (c.1 + c.1) %ₘ M = 0 := by
      rw [add_self_eq_zero_poly, Polynomial.zero_modByMonic]
    simp only [h0, ↓reduceIte]
  · have h0 : (c.1 + d.1) %ₘ M ≠ 0 := by
      intro hz
      apply hcd
      have hdvd : M ∣ c.1 + d.1 := (Polynomial.modByMonic_eq_zero_iff_dvd hM).mp hz
      have hmem : c.1 + d.1 ∈ Polynomial.degreeLT (ZMod 2) M.natDegree := add_mem c.2 d.2
      have hz0 : c.1 + d.1 = 0 := eq_zero_of_dvd_of_mem_degreeLT hM hmem hdvd
      exact Subtype.ext (add_eq_zero_iff_eq_poly.mp hz0)
    simp only [hcd, h0, ↓reduceIte]

/-- **Two-dimensional Fourier inversion for the residue pairing.**  For any
`G : (ZMod 2)[X] -> (ZMod 2)[X] -> Z` and `A, B` in `degreeLT (deg M)`,
`sum_{v,w} sum_{a,b} G a b * psi(v (a + A)) * psi(w (b + B)) = 2 ^ (2 deg M) * G A B`. -/
theorem resChar_fourier_inversion {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (A B : Polynomial.degreeLT (ZMod 2) M.natDegree) :
    (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
        G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1))) =
      (2 : ℤ) ^ (2 * M.natDegree) * G A.1 B.1 := by
  have hcomm : (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
          G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1))) =
      ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
          G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1)) := by
    calc (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
              G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1)))
        = ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
              G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1)) := by
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
          exact Finset.sum_comm
      _ = ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
              G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1)) := by
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_comm)
      _ = ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
              G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1)) :=
          Finset.sum_comm
      _ = ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
              G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1)) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun v _ => ?_))
          exact Finset.sum_comm
      _ = ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
            ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
              G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1)) := by
          refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  rw [hcomm]
  have hinner : ∀ (a b : Polynomial.degreeLT (ZMod 2) M.natDegree),
      (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
          G a.1 b.1 * resChar M (v.1 * (a.1 + A.1)) * resChar M (w.1 * (b.1 + B.1))) =
      G a.1 b.1 * (if a = A then (2 : ℤ) ^ M.natDegree else 0) *
        (if b = B then (2 : ℤ) ^ M.natDegree else 0) := by
    intro a b
    rw [sum_sum_mul_mul, sum_resChar_add_eq hM h1 a A, sum_resChar_add_eq hM h1 b B]
  simp_rw [hinner]
  have hcollapse : (∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
        ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
          G a.1 b.1 * (if a = A then (2 : ℤ) ^ M.natDegree else 0) *
            (if b = B then (2 : ℤ) ^ M.natDegree else 0)) =
      (2 : ℤ) ^ (2 * M.natDegree) * G A.1 B.1 := by
    have h1' : ∀ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree,
          G a.1 b.1 * (if a = A then (2 : ℤ) ^ M.natDegree else 0) *
            (if b = B then (2 : ℤ) ^ M.natDegree else 0)) =
        if a = A then G a.1 B.1 * (2 : ℤ) ^ M.natDegree * (2 : ℤ) ^ M.natDegree else 0 := by
      intro a
      by_cases ha : a = A
      · subst ha
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single B]
        · simp
        · intro b _ hb
          simp [hb]
        · intro hnot
          exact absurd (Finset.mem_univ B) hnot
      · simp [ha]
    simp_rw [h1']
    rw [Finset.sum_eq_single A]
    · simp only [↓reduceIte]
      calc G A.1 B.1 * (2 : ℤ) ^ M.natDegree * (2 : ℤ) ^ M.natDegree
          = G A.1 B.1 * ((2 : ℤ) ^ M.natDegree * (2 : ℤ) ^ M.natDegree) := by ring
        _ = G A.1 B.1 * (2 : ℤ) ^ (2 * M.natDegree) := by rw [← pow_add, two_mul]
        _ = (2 : ℤ) ^ (2 * M.natDegree) * G A.1 B.1 := by ring
    · intro a _ ha
      simp [ha]
    · intro hnot
      exact absurd (Finset.mem_univ A) hnot
  exact hcollapse

end Char2Chowla.Part17d
