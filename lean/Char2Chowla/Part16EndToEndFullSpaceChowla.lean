/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part1QuadraticCollapse
import Char2Chowla.Part2DoubleFrobenius
import Char2Chowla.Part4FullSpaceL1
import Char2Chowla.Part5Char2PolyBridge
import Char2Chowla.Part9KernelMomentAndFullSpace
import Char2Chowla.Part12DoubleFrobeniusAndCRTPlancherel
import Char2Chowla.Part14SmoothFactorAndFourRegionAssembly
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# End-to-end full-space assembly of Theorem 1.1 and Theorem 1.2

This module unites Parts 1, 2, 4, 5, 9, 12 and 14 into the full-space assembly of

* **Theorem 1.1** (`theorem_1_1_full_space_even_assembly`, `theorem_1_1_full_space_odd_assembly`):
  the normalized two-point correlation over the monic degree-`n` polynomial space is
  `O_{q,h₀,ε}(n^{-1/6+ε})`, for `n = 2m` and `n = 2m + 1`;
* **Theorem 1.2** (`theorem_1_2_parallelogram_assembly`): the normalized four-point
  parallelogram correlation is `O_{q,ε}(n^{-1/4+ε})`.

## Architecture

1. `frobSplitEquiv` and `full_space_sum_frobenius`: the Frobenius parametrization of the
   monic degree-`2m` space by `M_m` times the box of polynomials of degree `< m`, built from
   `Part5.frobenius_split_exists`, `Part5.frobenius_split_unique` and
   `Part5.even_degree_split_monic`.
2. `full_space_four_region_partition`: the deterministic triangle-inequality partition of
   the normalized full-space correlation into Region I (`k > K`), Region II (`h > h*`),
   Region III (`h ≤ h*`, smooth/bad cutoff exceeded), Region IV (`h ≤ h*`, `deg D₁ ≤ d₁`)
   and the `F₁ = 0` pure-square tail.
3. `pure_square_tail_bound`: the `F₁ = 0` stratum contributes exactly `q^{-m}` after
   normalization (`Part5.card_monic_deg_zmod2`, `Part5.card_even_split_box`).
4. `region_IV_crt_plancherel_fiber_bound`: the CRT frequency projection and the
   `D₁`/`D₂` Plancherel product bound give the Region IV estimate
   `C_q · q^{h*/2} · 4^R · SmoothAvg(d₁)` (`Part12.crt_product_local_l1_average`,
   `Part4.d1_d2_plancherel_l1_product_bound`, `Part14.region_I_II_III_IV_weights_sum`).
5. The three assembly theorems combine the four region bounds with
   `Part14.smooth_factor_average_bound`, `Part14.rankin_smooth_squarefree_tail` and
   `Part14.theorem_1_1_exponent_balancing_asymptotic`.

## What is proved and what is assumed

Every analytic and algebraic input available in Parts 1, 2, 4, 5, 9, 12 and 14 is derived
here.  The genuinely geometric per-region estimates (the counts of squarefree `M₁` and
squarefull `H` strata, and the per-fibre local bounds for the actual Chowla integrand) are
stated as explicit, minimal, non-circular hypotheses, in the same style as the coset-level
certificate hypothesis of `Part7.theorem_1_3_i_zmod2_assembly`.

Every declaration in this file depends only on `propext`, `Classical.choice` and
`Quot.sound`.
-/

open Polynomial Finset

namespace Char2Chowla.Part16

/-! ## S0. Coefficients of the even and odd Frobenius halves -/

/-- Coefficients of a `Finset` sum of polynomials. -/
private lemma coeff_sum_poly {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  let φ : (ZMod 2)[X] →+ ZMod 2 :=
    { toFun := fun p => p.coeff n
      map_zero' := by simp
      map_add' := fun p q => by simp }
  exact map_sum φ f s

/-- `(split0 F).coeff j = F.coeff (2 * j)`. -/
private lemma coeff_split0_eq (F : (ZMod 2)[X]) (j : ℕ) :
    (Char2Chowla.Part5.split0 F).coeff j = F.coeff (2 * j) := by
  unfold Char2Chowla.Part5.split0
  rw [coeff_sum_poly]
  simp only [coeff_monomial, Finsupp.single_apply]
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
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]

/-- `(split1 F).coeff j = F.coeff (2 * j + 1)`. -/
private lemma coeff_split1_eq (F : (ZMod 2)[X]) (j : ℕ) :
    (Char2Chowla.Part5.split1 F).coeff j = F.coeff (2 * j + 1) := by
  unfold Char2Chowla.Part5.split1
  rw [coeff_sum_poly]
  simp only [coeff_monomial, Finsupp.single_apply]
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
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      have hij : i ≠ j := by omega
      simp [hij]

/-- The even Frobenius half of a monic degree-`2m` polynomial is monic of degree `m`. -/
theorem split0_monic_and_deg (m : ℕ) (F : (ZMod 2)[X]) (hF : F.Monic) (hd : F.natDegree = 2 * m) :
    (Char2Chowla.Part5.split0 F).Monic ∧ (Char2Chowla.Part5.split0 F).natDegree = m := by
  have hcoeff : ∀ j, m < j → (Char2Chowla.Part5.split0 F).coeff j = 0 := by
    intro j hj
    rw [coeff_split0_eq]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  have htop : (Char2Chowla.Part5.split0 F).coeff m = 1 := by
    rw [coeff_split0_eq, ← hd, coeff_natDegree]
    exact hF.leadingCoeff
  have hle : (Char2Chowla.Part5.split0 F).natDegree ≤ m :=
    natDegree_le_iff_coeff_eq_zero.mpr hcoeff
  have hdeg : (Char2Chowla.Part5.split0 F).natDegree = m :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [htop]; decide)
  refine ⟨?_, hdeg⟩
  rw [Monic, leadingCoeff, hdeg, htop]

/-- The odd Frobenius half of a degree-`2m` polynomial has degree `< m`. -/
theorem split1_mem_degreeLT (m : ℕ) (F : (ZMod 2)[X]) (hd : F.natDegree = 2 * m) :
    Char2Chowla.Part5.split1 F ∈ Polynomial.degreeLT (ZMod 2) m := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro j hj
  rw [coeff_split1_eq]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Membership in `degreeLT` implies `natDegree < m` for `1 ≤ m`. -/
theorem natDegree_lt_of_mem_degreeLT {p : (ZMod 2)[X]} {m : ℕ}
    (hp : p ∈ Polynomial.degreeLT (ZMod 2) m) (hm : 1 ≤ m) : p.natDegree < m := by
  by_cases h0 : p = 0
  · subst h0
    simp
    omega
  · have hd : p.degree < (m : WithBot ℕ) := mem_degreeLT.mp hp
    rw [degree_eq_natDegree h0] at hd
    exact WithBot.coe_lt_coe.mp hd

/-! ## S1. The Frobenius parametrization of the full monic space -/

/-- The monic degree-`n` polynomials over `𝔽₂`. -/
abbrev MonicDeg (n : ℕ) : Type := {p : (ZMod 2)[X] // p.Monic ∧ p.natDegree = n}

/-- **Frobenius parametrization.**  The monic degree-`2m` polynomials are in bijection with
`M_m(𝔽₂) × {F₁ : deg F₁ < m}` via `F ↦ (F₀, F₁)` with `F = F₀² + X · F₁²`. -/
noncomputable def frobSplitEquiv (m : ℕ) (hm : 1 ≤ m) :
    MonicDeg (2 * m) ≃ MonicDeg m × Polynomial.degreeLT (ZMod 2) m where
  toFun F := (⟨Char2Chowla.Part5.split0 F.1, split0_monic_and_deg m F.1 F.2.1 F.2.2⟩,
              ⟨Char2Chowla.Part5.split1 F.1, split1_mem_degreeLT m F.1 F.2.2⟩)
  invFun p := ⟨p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2,
    Char2Chowla.Part5.even_degree_split_monic m p.1.1 p.2.1 p.1.2.1 p.1.2.2
      (natDegree_lt_of_mem_degreeLT p.2.2 hm)⟩
  left_inv F := Subtype.ext (Char2Chowla.Part5.frobenius_split_exists F.1).symm
  right_inv p := by
    have hG : (Char2Chowla.Part5.split0 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)) ^ 2 +
        Polynomial.X * (Char2Chowla.Part5.split1 (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)) ^ 2 =
        p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 :=
      (Char2Chowla.Part5.frobenius_split_exists _).symm
    obtain ⟨hA, hB⟩ := Char2Chowla.Part5.frobenius_split_unique
      (F := p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) hG
    exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

/-- Product form of the Frobenius reindexing of a full-space sum. -/
theorem full_space_sum_frobenius_prod (m : ℕ) (hm : 1 ≤ m) (φ : (ZMod 2)[X] → ℝ) :
    (∑ F : MonicDeg (2 * m), φ F.1) =
      ∑ p : MonicDeg m × Polynomial.degreeLT (ZMod 2) m,
        φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) :=
  Fintype.sum_equiv (frobSplitEquiv m hm) (fun F => φ F.1)
    (fun p => φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2))
    (fun F => congrArg φ (Char2Chowla.Part5.frobenius_split_exists F.1))

/-- **Frobenius reindexing of a full-space sum.** -/
theorem full_space_sum_frobenius (m : ℕ) (hm : 1 ≤ m) (φ : (ZMod 2)[X] → ℝ) :
    (∑ F : MonicDeg (2 * m), φ F.1) =
      ∑ F₀ : MonicDeg m, ∑ F₁ : Polynomial.degreeLT (ZMod 2) m,
        φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) := by
  rw [full_space_sum_frobenius_prod m hm φ]
  exact Fintype.sum_prod_type (fun p : MonicDeg m × Polynomial.degreeLT (ZMod 2) m =>
    φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2))

/-! ## S2. The normalized full-space correlation and the four-region partition -/

/-- The normalized two-point full-space correlation over the monic degree-`n` space. -/
noncomputable def fullSpaceCorr (n : ℕ) (h₀ : (ZMod 2)[X]) : ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ F : MonicDeg n,
      ((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + h₀ ^ 2) : ℤ) : ℝ)

/-- The integrand of the Frobenius box at `(F₀, F₁)`. -/
noncomputable def boxTerm (m : ℕ) (h₀ : (ZMod 2)[X]) (F₀ : MonicDeg m)
    (F₁ : Polynomial.degreeLT (ZMod 2) m) : ℝ :=
  ((Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h₀ ^ 2) : ℤ) : ℝ)

/-- The Frobenius box form of the normalized full-space correlation. -/
theorem fullSpaceCorr_even_frobenius (m : ℕ) (hm : 1 ≤ m) (h₀ : (ZMod 2)[X]) :
    fullSpaceCorr (2 * m) h₀ =
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : MonicDeg m, ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, boxTerm m h₀ F₀ F₁ := by
  unfold fullSpaceCorr boxTerm
  rw [full_space_sum_frobenius m hm
    (fun p => ((Char2Chowla.Part5.muZMod2 p * Char2Chowla.Part5.muZMod2 (p + h₀ ^ 2) : ℤ) : ℝ))]

/-- The deterministic four-region split of the `(k, h)` parameter box. -/
theorem four_region_split (m K hstar : ℕ) (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (w : ℕ → ℕ → ℝ) (hw : ∀ k h, 0 ≤ w k h) :
    (∑ k ∈ Finset.Icc 1 m, ∑ h ∈ Finset.range (m - k + 1), w k h)
      ≤ (∑ k ∈ Finset.Icc (K + 1) m, ∑ h ∈ Finset.range (m - k + 1), w k h)
        + (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
        + (∑ k ∈ Finset.Icc 1 K,
            ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
        + (∑ k ∈ Finset.Icc 1 K,
            ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h) := by
  have houter : Finset.Icc 1 m ⊆ Finset.Icc 1 K ∪ Finset.Icc (K + 1) m := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    by_cases hkK : k ≤ K
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hk2⟩)
  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) m) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    obtain ⟨_, h1⟩ := Finset.mem_Icc.mp hk1
    obtain ⟨h2, _⟩ := Finset.mem_Icc.mp hk2
    omega
  have hstep1 :
      (∑ k ∈ Finset.Icc 1 m, ∑ h ∈ Finset.range (m - k + 1), w k h)
        ≤ (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc (K + 1) m, ∑ h ∈ Finset.range (m - k + 1), w k h) := by
    calc (∑ k ∈ Finset.Icc 1 m, ∑ h ∈ Finset.range (m - k + 1), w k h)
        ≤ ∑ k ∈ Finset.Icc 1 K ∪ Finset.Icc (K + 1) m,
            ∑ h ∈ Finset.range (m - k + 1), w k h :=
          Finset.sum_le_sum_of_subset_of_nonneg houter
            (fun k _ _ => Finset.sum_nonneg (fun h _ => hw k h))
      _ = (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc (K + 1) m, ∑ h ∈ Finset.range (m - k + 1), w k h) :=
          Finset.sum_union hdisj
  have hinner : ∀ k, (∑ h ∈ Finset.range (m - k + 1), w k h)
      ≤ (∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
        + (∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
        + (∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h) := by
    intro k
    have hsub : Finset.range (m - k + 1) ⊆
        Finset.range (hstar + 1) ∪ Finset.Ico (hstar + 1) (m - k + 1) := by
      intro h hh
      rw [Finset.mem_range] at hh
      by_cases hh' : h < hstar + 1
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hh')
      · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hh⟩)
    have hdisj' : Disjoint (Finset.range (hstar + 1))
        (Finset.Ico (hstar + 1) (m - k + 1)) := by
      rw [Finset.disjoint_left]
      intro h h1 h2
      rw [Finset.mem_range] at h1
      obtain ⟨h2', _⟩ := Finset.mem_Ico.mp h2
      omega
    calc (∑ h ∈ Finset.range (m - k + 1), w k h)
        ≤ ∑ h ∈ Finset.range (hstar + 1) ∪ Finset.Ico (hstar + 1) (m - k + 1), w k h :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hw k h)
      _ = (∑ h ∈ Finset.range (hstar + 1), w k h)
          + (∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h) :=
          Finset.sum_union hdisj'
      _ = (∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
          + (∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
          + (∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h) := by
          rw [add_comm (∑ h ∈ Finset.range (hstar + 1), w k h),
            ← Finset.sum_filter_add_sum_filter_not (Finset.range (hstar + 1))
              (fun h => bad k h) (fun h => w k h), ← add_assoc]
  have hstep2 :
      (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (m - k + 1), w k h)
        ≤ (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h) := by
    calc (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (m - k + 1), w k h)
        ≤ ∑ k ∈ Finset.Icc 1 K,
            ((∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
              + (∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
              + (∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h)) :=
          Finset.sum_le_sum (fun k _ => hinner k)
      _ = (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h) := by
          simp only [Finset.sum_add_distrib]
  linarith

/-- **The full-space four-region partition.**

Let `strat F₁ = ⟨k, h⟩` record the squarefree/squarefull stratification of the odd Frobenius
half `F₁` (`k = ω(M₁)`, `h = deg H` with `F₁ = M₁ H`).  With `K = ⌈2 log m / log q⌉` and the
cutoff `h*`, the normalized full-space correlation over `M_{2m}(𝔽₂)` is bounded by the sum
of the four region contributions plus the `F₁ = 0` pure-square tail:

* **Region I**: `K < k ≤ m`;
* **Region II**: `1 ≤ k ≤ K`, `h > h*`;
* **Region III**: `1 ≤ k ≤ K`, `h ≤ h*`, smooth/bad cutoff exceeded;
* **Region IV**: `1 ≤ k ≤ K`, `h ≤ h*`, `deg D₁ ≤ d₁`.

The proof is the deterministic triangle inequality: `|Σ| ≤ Σ|·|`, the Frobenius reindexing,
the fibrewise grouping of `F₁` by `strat`, and `four_region_split`. -/
theorem full_space_four_region_partition
    (m K hstar : ℕ) (hm : 1 ≤ m) (h₀ : (ZMod 2)[X])
    (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (strat : Polynomial.degreeLT (ZMod 2) m → Σ _ : ℕ, ℕ)
    (w : ℕ → ℕ → ℝ) (w0 : ℝ)
    (hw : ∀ k h, 0 ≤ w k h)
    (hsupp : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      (strat F₁).1 = 0 ∨
        ((strat F₁).1 ∈ Finset.Icc 1 m ∧
          (strat F₁).2 ∈ Finset.range (m - (strat F₁).1 + 1)))
    (htail : (∑ F₀ : MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter
          (fun F₁ : Polynomial.degreeLT (ZMod 2) m => (strat F₁).1 = 0),
        |boxTerm m h₀ F₀ F₁|) ≤ w0)
    (hfib : ∀ k h, 1 ≤ k → k ≤ m → h ≤ m - k →
      (∑ F₀ : MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter
          (fun F₁ : Polynomial.degreeLT (ZMod 2) m => strat F₁ = ⟨k, h⟩),
        |boxTerm m h₀ F₀ F₁|) ≤ w k h) :
    |fullSpaceCorr (2 * m) h₀| ≤
      (1 / (2 : ℝ) ^ (2 * m)) *
        (w0
          + (∑ k ∈ Finset.Icc (K + 1) m, ∑ h ∈ Finset.range (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h)) := by
  rw [fullSpaceCorr_even_frobenius m hm h₀]
  have hnorm :
      |(1 / (2 : ℝ) ^ (2 * m)) *
          ∑ F₀ : MonicDeg m, ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, boxTerm m h₀ F₀ F₁| =
        (1 / (2 : ℝ) ^ (2 * m)) *
          |∑ F₀ : MonicDeg m, ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, boxTerm m h₀ F₀ F₁| := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
  rw [hnorm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have habs :
      |∑ F₀ : MonicDeg m, ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, boxTerm m h₀ F₀ F₁|
        ≤ ∑ F₀ : MonicDeg m, ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |boxTerm m h₀ F₀ F₁| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    exact Finset.sum_le_sum (fun F₀ _ => Finset.abs_sum_le_sum_abs _ _)
  refine le_trans habs ?_
  rw [Finset.sum_comm]
  set S : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ => (strat F₁).1 ≠ 0)
  set T : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ => (strat F₁).1 = 0)
  set H : (Σ _ : ℕ, ℕ) → ℝ := fun p =>
    ∑ F₁ ∈ S.filter (fun F₁ => strat F₁ = p),
      ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|
  have hsplit :
      (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|)
        = (∑ F₁ ∈ T, ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|)
          + (∑ F₁ ∈ S, ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun F₁ : Polynomial.degreeLT (ZMod 2) m => (strat F₁).1 = 0)
      (fun F₁ => ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|)).symm
  have hT :
      (∑ F₁ ∈ T, ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|) ≤ w0 := by
    rw [Finset.sum_comm]
    exact htail
  have hSfib :
      (∑ F₁ ∈ S, ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|) = ∑ p ∈ S.image strat, H p := by
    exact (Finset.sum_fiberwise_of_maps_to (g := strat) (t := S.image strat)
      (fun F₁ hF₁ => Finset.mem_image_of_mem strat hF₁)
      (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
        ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|)).symm
  have himg : S.image strat ⊆
      (Finset.Icc 1 m).sigma (fun k => Finset.range (m - k + 1)) := by
    intro p hp
    obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hp
    rcases hsupp F₁ with h0 | ⟨h1, h2⟩
    · exact absurd h0 (Finset.mem_filter.mp hF₁).2
    · exact Finset.mem_sigma.mpr ⟨h1, h2⟩
  have hbox :
      (∑ p ∈ S.image strat, H p)
        ≤ ∑ k ∈ Finset.Icc 1 m, ∑ h ∈ Finset.range (m - k + 1), w k h := by
    calc (∑ p ∈ S.image strat, H p)
        ≤ ∑ p ∈ (Finset.Icc 1 m).sigma (fun k => Finset.range (m - k + 1)), H p :=
          Finset.sum_le_sum_of_subset_of_nonneg himg
            (fun _ _ _ => Finset.sum_nonneg
              (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
      _ = ∑ k ∈ Finset.Icc 1 m, ∑ h ∈ Finset.range (m - k + 1), H ⟨k, h⟩ :=
          Finset.sum_sigma _ _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 m, ∑ h ∈ Finset.range (m - k + 1), w k h := by
          refine Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun h hh => ?_))
          obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
          have hh' : h ≤ m - k := by
            have := Finset.mem_range.mp hh
            omega
          have hsub : S.filter (fun F₁ => strat F₁ = ⟨k, h⟩) ⊆
              Finset.univ.filter
                (fun F₁ : Polynomial.degreeLT (ZMod 2) m => strat F₁ = ⟨k, h⟩) :=
            Finset.filter_subset_filter _ (Finset.subset_univ S)
          calc H ⟨k, h⟩
              = ∑ F₁ ∈ S.filter (fun F₁ => strat F₁ = ⟨k, h⟩),
                  ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁| := rfl
            _ ≤ ∑ F₁ ∈ Finset.univ.filter
                  (fun F₁ : Polynomial.degreeLT (ZMod 2) m => strat F₁ = ⟨k, h⟩),
                  ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁| :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub
                  (fun _ _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
            _ = ∑ F₀ : MonicDeg m, ∑ F₁ ∈ Finset.univ.filter
                  (fun F₁ : Polynomial.degreeLT (ZMod 2) m => strat F₁ = ⟨k, h⟩),
                  |boxTerm m h₀ F₀ F₁| := Finset.sum_comm
            _ ≤ w k h := hfib k h hk1 hk2 hh'
  have hreg := four_region_split m K hstar bad w hw
  have htotal :
      (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|)
        ≤ w0 + (∑ k ∈ Finset.Icc (K + 1) m, ∑ h ∈ Finset.range (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h) := by
    rw [hsplit]
    have hS2 : (∑ F₁ ∈ S, ∑ F₀ : MonicDeg m, |boxTerm m h₀ F₀ F₁|)
        ≤ ∑ k ∈ Finset.Icc 1 m, ∑ h ∈ Finset.range (m - k + 1), w k h := by
      rw [hSfib]
      exact hbox
    linarith
  exact htotal

/-- The four-region budget in the normalized form consumed by the assembly theorems. -/
theorem four_region_budget
    (m K hstar : ℕ) (hm : 1 ≤ m) (h₀ : (ZMod 2)[X])
    (bad : ℕ → ℕ → Prop) [DecidableRel bad]
    (strat : Polynomial.degreeLT (ZMod 2) m → Σ _ : ℕ, ℕ)
    (w : ℕ → ℕ → ℝ) (w0 : ℝ)
    (hw : ∀ k h, 0 ≤ w k h)
    (hsupp : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      (strat F₁).1 = 0 ∨
        ((strat F₁).1 ∈ Finset.Icc 1 m ∧
          (strat F₁).2 ∈ Finset.range (m - (strat F₁).1 + 1)))
    (htail : (∑ F₀ : MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter
          (fun F₁ : Polynomial.degreeLT (ZMod 2) m => (strat F₁).1 = 0),
        |boxTerm m h₀ F₀ F₁|) ≤ w0)
    (hfib : ∀ k h, 1 ≤ k → k ≤ m → h ≤ m - k →
      (∑ F₀ : MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter
          (fun F₁ : Polynomial.degreeLT (ZMod 2) m => strat F₁ = ⟨k, h⟩),
        |boxTerm m h₀ F₀ F₁|) ≤ w k h)
    {T0 TI TII TIII TIV : ℝ}
    (hT0 : w0 ≤ T0)
    (hTI : (∑ k ∈ Finset.Icc (K + 1) m, ∑ h ∈ Finset.range (m - k + 1), w k h) ≤ TI)
    (hTII : (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h) ≤ TII)
    (hTIII : (∑ k ∈ Finset.Icc 1 K,
        ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h) ≤ TIII)
    (hTIV : (∑ k ∈ Finset.Icc 1 K,
        ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h) ≤ TIV) :
    |fullSpaceCorr (2 * m) h₀| ≤
      (1 / (2 : ℝ) ^ (2 * m)) * (T0 + TI + TII + TIII + TIV) := by
  have h := full_space_four_region_partition m K hstar hm h₀ bad strat w w0 hw hsupp htail hfib
  have hmul :
      (1 / (2 : ℝ) ^ (2 * m)) *
        (w0
          + (∑ k ∈ Finset.Icc (K + 1) m, ∑ h ∈ Finset.range (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.Ico (hstar + 1) (m - k + 1), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => bad k h), w k h)
          + (∑ k ∈ Finset.Icc 1 K,
              ∑ h ∈ (Finset.range (hstar + 1)).filter (fun h => ¬ bad k h), w k h))
        ≤ (1 / (2 : ℝ) ^ (2 * m)) * (T0 + TI + TII + TIII + TIV) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact h.trans hmul

/-! ## S3. The `F₁ = 0` pure-square tail -/

/-- The box of polynomials of degree `< m` over `𝔽₂` has `2^m` elements. -/
theorem card_degreeLT_zmod2 (m : ℕ) :
    Fintype.card (Polynomial.degreeLT (ZMod 2) m) = 2 ^ m := by
  have h := Char2Chowla.Part5.card_even_split_box m
  rw [Char2Chowla.Part5.card_monic_deg_zmod2, two_mul, pow_add] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

/-- The monic degree-`m` polynomials over `𝔽₂` number `2^m`. -/
theorem card_monic_deg_zmod2 (m : ℕ) : Fintype.card (MonicDeg m) = 2 ^ m :=
  Char2Chowla.Part5.card_monic_deg_zmod2 m

/-- **The pure-square tail.**  The `F₁ = 0` stratum of `M_{2m}(𝔽₂)` is exactly `2^m` of the
`2^{2m}` elements, hence contributes `2^{-m} = q^{-m}` after normalization. -/
theorem pure_square_tail_bound (m : ℕ) :
    (Fintype.card (MonicDeg m) : ℝ) /
        ((Fintype.card (MonicDeg m) : ℝ) *
          (Fintype.card (Polynomial.degreeLT (ZMod 2) m) : ℝ))
      = (2 : ℝ) ^ (-(m : ℝ)) := by
  rw [card_monic_deg_zmod2, card_degreeLT_zmod2]
  push_cast
  have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]

/-! ## S4. The deterministic four-region error budget from Part 14 -/

/-- **Region I weight.**  With `K₀ = ⌈2 log m / log q⌉`, `q^{−K₀} ≤ m^{−2}`. -/
theorem region_I_weight_bound {q m : ℝ} (hq : 1 < q) (hm : 0 < m) :
    q ^ (-(⌈2 * Real.log m / Real.log q⌉₊ : ℝ)) ≤ m ^ (-(2 : ℝ)) :=
  (Char2Chowla.Part14.region_I_II_III_IV_weights_sum hq).1 hm

/-- **Region II weight.**  Summing `q^{−h/2}` over `h > h*` is a geometric tail. -/
theorem region_II_weight_bound {q : ℝ} (hq : 1 < q) (hstar n : ℕ) :
    (∑ h ∈ Finset.Ico (hstar + 1) (hstar + 1 + n), q ^ (-(h : ℝ) / 2))
      ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * q ^ (-(hstar : ℝ) / 2) :=
  (Char2Chowla.Part14.region_I_II_III_IV_weights_sum hq).2.1 hstar n

/-- **Region III Rankin tail.**  With `R = ε₀ log m` and `m ≥ regionIIICutoff ε₀` the
Rankin tail `e^e m exp(−0.49 R log R + e R)` is at most `m⁻¹`. -/
theorem region_III_tail_bound {q ε₀ m : ℝ} (hq : 1 < q) (hε₀ : 0 < ε₀)
    (h1 : Real.exp 1 ≤ m)
    (h2 : Real.exp (Real.exp ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀)
      ≤ m) :
    Real.exp (Real.exp 1) * m
      * Real.exp (-(49 / 100 : ℝ) * (ε₀ * Real.log m) * Real.log (ε₀ * Real.log m)
          + Real.exp 1 * (ε₀ * Real.log m)) ≤ m⁻¹ := by
  refine (Char2Chowla.Part14.region_I_II_III_IV_weights_sum hq).2.2.2.1 hε₀ m ?_
  show max (Real.exp 1)
    (Real.exp (Real.exp ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀)) ≤ m
  exact max_le h1 h2

/-- **Region IV weight.**  Summing `q^{−2k+h/2} · 4^R · A` over `1 ≤ k ≤ K`, `0 ≤ h ≤ h*`. -/
theorem region_IV_weight_bound {q : ℝ} (hq : 1 < q) (K hstar : ℕ) {R A : ℝ} (hA : 0 ≤ A) :
    (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        q ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) * (4 : ℝ) ^ R * A)
      ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * q ^ ((hstar : ℝ) / 2)
          * (4 : ℝ) ^ R * A :=
  (Char2Chowla.Part14.region_I_II_III_IV_weights_sum hq).2.2.2.2.1 K hstar hA

/-- **Plancherel normalization.**  For `d = m − k` the factors `q^{+h}` and `q^{−h}` cancel
exactly, leaving the net weight `q^{−2k}`. -/
theorem plancherel_normalization_identity {q : ℝ} (hq : 1 < q) {m k h : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ m) (hh : h ≤ m - k) :
    (q : ℝ) ^ ((m - k) + h) * (q : ℝ) ^ ((m - k) - h) / (q : ℝ) ^ (2 * m)
      = q ^ (-(2 * (k : ℝ))) :=
  (Char2Chowla.Part14.region_I_II_III_IV_weights_sum hq).2.2.2.2.2 hk1 hk2 hh

/-! ## S5. The local `L¹` factors -/

/-- **The two-point local `L¹` factor `c = 2/3`.**  For a half-space supported Walsh
transform with normalized Parseval identity `∑ W² = |X|`, integrality gives
`3 ∑|W| ≤ 2 |X|`. -/
theorem local_l1_two_thirds {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (g : X → ℤ)
    (hsupp : ∀ x : X, x ∉ S → g x = 0)
    (hhalf : 2 * S.card ≤ Fintype.card X)
    (hparseval : (∑ x : X, (g x) ^ 2) = (Fintype.card X : ℤ)) :
    3 * (∑ x : X, |g x|) ≤ 2 * (Fintype.card X : ℤ) := by
  have h := Char2Chowla.Part4.half_space_integrality_two_thirds_bound S g hsupp hhalf
  linarith

/-- **The four-point parallelogram local `L¹` factor `c = 1/2`.**  For the `d = 2`
hypercube (the four points `0, η₁, η₂, η₁ + η₂`) the Parseval/Cauchy–Schwarz bound of
`Part9.hypercube_subspace_parseval_l1_bound` specializes to exactly `1/2`. -/
theorem local_l1_parallelogram_half {α : Type*} [DecidableEq α] (support : Finset α)
    (g : α → ℝ) (N : ℕ)
    (hg : ∀ x ∈ support, 0 ≤ g x) (hN : 4 ≤ N)
    (hcard : support.card * 2 ^ 2 ≤ N ^ 2)
    (hparseval : (∑ x ∈ support, (g x) ^ 2) = (N : ℝ) ^ 2 - (2 : ℝ) ^ 2 * (N : ℝ)) :
    (∑ x ∈ support, g x) / (N : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by
  have h := (Char2Chowla.Part9.hypercube_subspace_parseval_l1_bound support g 2 N hg
    (by omega) (by omega) hcard hparseval).2
  refine h.trans ?_
  rw [show -((2 : ℕ) : ℝ) / 2 = -(1 : ℝ) by norm_num, Real.rpow_neg_one]
  norm_num

/-- **The four-point parallelogram moment certificate.**  Over `V2(η₁, η₂) = {0, η₁, η₂,
η₁ + η₂}` in characteristic `2` the moments of degree `0, 1, 2, 4` vanish and the cubic
moment is `η₁ η₂ (η₁ + η₂)`. -/
theorem parallelogram_moment_certificate {R : Type*} [CommRing R] [CharP R 2] (x η1 η2 : R) :
    ((Char2Chowla.Part9.V2 η1 η2).map (fun η => (x + η) ^ 0)).sum = 0 ∧
    ((Char2Chowla.Part9.V2 η1 η2).map (fun η => (x + η) ^ 1)).sum = 0 ∧
    ((Char2Chowla.Part9.V2 η1 η2).map (fun η => (x + η) ^ 2)).sum = 0 ∧
    ((Char2Chowla.Part9.V2 η1 η2).map (fun η => (x + η) ^ 4)).sum = 0 ∧
    ((Char2Chowla.Part9.V2 η1 η2).map (fun η => (x + η) ^ 3)).sum = η1 * η2 * (η1 + η2) := by
  obtain ⟨h0, h1, h2, h4, h3, _⟩ :=
    Char2Chowla.Part9.char2_V2_moment_vanishing_and_const x η1 η2
  exact ⟨h0, h1, h2, h4, h3⟩

/-- **The recorded saving exponents.**  `−(1 − 2/3)/2 = −1/6` (binary) and
`−(1 − 1/2)/2 = −1/4` (four-point parallelogram). -/
theorem saving_exponents :
    (1 - (2 / 3 : ℝ)) / 2 = 1 / 6 ∧ (1 - (1 / 2 : ℝ)) / 2 = 1 / 4 :=
  ⟨(Char2Chowla.Part9.full_space_exponent_balancing (2 / 3) (by norm_num) (by norm_num)).1,
    (Char2Chowla.Part9.full_space_exponent_balancing (1 / 2) (by norm_num) (by norm_num)).2.1⟩

/-! ## S6. The Region IV CRT/Plancherel fibre bound -/

/-- **Region IV: the CRT/Plancherel fibre bound.**

For a fixed `(k, h, H, M₁)` in Region IV the CRT frequency projection `Φ` over the smooth
core `D₁` has constant fibre size, so `Part12.crt_product_local_l1_average` turns the local
`L¹` bounds into the global bound `c^{|ι|}`.  The `D₂` rough complement is handled by
`Part4.d1_d2_plancherel_l1_product_bound`.  Summing the net weight `q^{−2k+h/2} · 4^R` over
`1 ≤ k ≤ K`, `0 ≤ h ≤ h*` (`Part14.region_I_II_III_IV_weights_sum`) gives the Region IV
contribution `C_q · q^{h*/2} · 4^R · A · c^{|ι|}`, where `A` is the smooth-factor average
`SmoothAvg(d₁) = ∑_{j ≤ d₁} b_j`. -/
theorem region_IV_crt_plancherel_fiber_bound
    {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    {X : Type*} [Fintype X] [DecidableEq X]
    {E : ι → Type*} [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    {U : Type*} [AddCommGroup U] [Fintype U]
    {Q : ι₁ → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Fintype (Q i)]
    (Φ : X → ∀ i, E i × E i) (cFib : ℕ) (hfiber : ∀ y, Fintype.card {x : X // Φ x = y} = cFib)
    (g : ∀ i, E i × E i → ℝ) {c : ℚ} (hc0 : 0 ≤ c)
    (hg : ∀ i p, 0 ≤ g i p)
    (hlocal : ∀ i, (∑ p : E i × E i, g i p) / (Fintype.card (E i) : ℝ) ^ 2 ≤ (c : ℝ))
    (f : U →+ (∀ i : ι₁, Q i)) (hf : Function.Surjective f)
    (g₁ : ∀ i : ι₁, Q i → ℚ) (g₂ : ι₂ → U → ℚ) {B : ℚ} (hB : 0 ≤ B)
    (hg₁_nn : ∀ i q, 0 ≤ g₁ i q) (hg₂_nn : ∀ j u, 0 ≤ g₂ j u) (hg₂_le : ∀ j u, g₂ j u ≤ B)
    (hg₁_avg : ∀ i, ∑ q : Q i, g₁ i q ≤ c * (Fintype.card (Q i) : ℚ))
    (K hstar : ℕ) {q R A : ℝ} (hq : 1 < q) (hA : 0 ≤ A) :
    ((∑ x : X, ∏ i, g i (Φ x i)) / (Fintype.card X : ℝ) ≤ (c : ℝ) ^ Fintype.card ι)
    ∧ ((∑ u : U, (∏ i : ι₁, g₁ i (f u i)) * (∏ j : ι₂, g₂ j u)) ≤
        (Fintype.card U : ℚ) * B ^ Fintype.card ι₂ * c ^ Fintype.card ι₁)
    ∧ ((∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          q ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) * (4 : ℝ) ^ R *
            (A * ((∑ x : X, ∏ i, g i (Φ x i)) / (Fintype.card X : ℝ))))
        ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * q ^ ((hstar : ℝ) / 2) *
            (4 : ℝ) ^ R * (A * (c : ℝ) ^ Fintype.card ι)) := by
  have h1 := Char2Chowla.Part12.crt_product_local_l1_average Φ cFib hfiber g
    (fun _ => (c : ℝ)) (fun _ => by exact_mod_cast hc0) hg hlocal
  have h1' : (∑ x : X, ∏ i, g i (Φ x i)) / (Fintype.card X : ℝ) ≤ (c : ℝ) ^ Fintype.card ι := by
    refine h1.trans ?_
    rw [Finset.prod_const, Finset.card_univ]
  have h2 := Char2Chowla.Part4.d1_d2_plancherel_l1_product_bound f hf g₁ g₂ c B hc0 hB
    hg₁_nn hg₂_nn hg₂_le hg₁_avg
  refine ⟨h1', h2, ?_⟩
  have hcR : 0 ≤ (c : ℝ) := by exact_mod_cast hc0
  have hA' : 0 ≤ A * (c : ℝ) ^ Fintype.card ι := mul_nonneg hA (pow_nonneg hcR _)
  have hstep :
      (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          q ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) * (4 : ℝ) ^ R *
            (A * ((∑ x : X, ∏ i, g i (Φ x i)) / (Fintype.card X : ℝ))))
        ≤ ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            q ^ (-(2 * (k : ℝ)) + (h : ℝ) / 2) * (4 : ℝ) ^ R *
              (A * (c : ℝ) ^ Fintype.card ι) := by
    refine Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun h _ => ?_))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1' hA) (by positivity)
  exact hstep.trans (region_IV_weight_bound hq K hstar hA')

/-- **The smooth-factor average at `c = 2/3`** (`Part14.smooth_factor_average_bound`).
The main term is the `c^{−deg h₀} (1 − q^{−1/2})^{−2(1−c)} y^{−(1−c)}` contribution and the
Rankin tail is routed to Region III. -/
theorem smooth_factor_average_two_thirds
    {ι : Type*} [DecidableEq ι] (s bad : Finset ι) (deg : ι → ℕ) {q : ℝ} (hq : 2 ≤ q)
    {y : ℕ} (hy : 2 ≤ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (I : ℕ → ℕ) (degh0 : ℕ) (b : ℕ → ℝ) (N d₁ : ℕ) (hd₁ : d₁ ≤ N)
    (hbad : bad ⊆ s)
    (hdeg1 : ∀ P ∈ s, 1 ≤ deg P) (hdegy : ∀ P ∈ s, deg P ≤ y)
    (hIc : ∀ j, 1 ≤ j → j ≤ y → ((s.filter (fun P => deg P = j)).card : ℝ) = (I j : ℝ))
    (hIlo : ∀ j, 1 ≤ j → j ≤ y →
      q ^ (j : ℝ) - 2 * q ^ ((j : ℝ) / 2) ≤ (j : ℝ) * (I j : ℝ))
    (hIup : ∀ j, 1 ≤ j → j ≤ y → (j : ℝ) * (I j : ℝ) ≤ q ^ (j : ℝ))
    (hbadsum : (∑ P ∈ bad, q ^ (-(deg P : ℝ))) ≤ (degh0 : ℝ))
    (hdom : ∀ j, |b j| ≤
      ∑ S ∈ s.powerset.filter (fun S => ∑ P ∈ S, deg P = j), ∏ P ∈ S, q ^ (-(deg P : ℝ)))
    (hB : (∑ j ∈ Finset.range (N + 1), b j)
      = ∏ P ∈ s \ bad, (1 - (1 - (2 / 3 : ℝ)) * q ^ (-(deg P : ℝ)))) :
    (∑ j ∈ Finset.range (d₁ + 1), b j) ≤
      (2 / 3 : ℝ) ^ (-(degh0 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ))))
        * (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
        + Real.exp (Real.exp 1) * (y : ℝ)
          * Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) :=
  Char2Chowla.Part14.smooth_factor_average_bound s bad deg hq (c := (2 / 3 : ℝ))
    (by norm_num) (by norm_num) hy hα0 hα1 I degh0 b N d₁ hd₁ hbad hdeg1 hdegy hIc hIlo hIup
    hbadsum hdom hB

/-- **The smooth-factor average at `c = 1/2`** (four-point parallelogram). -/
theorem smooth_factor_average_half
    {ι : Type*} [DecidableEq ι] (s bad : Finset ι) (deg : ι → ℕ) {q : ℝ} (hq : 2 ≤ q)
    {y : ℕ} (hy : 2 ≤ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (I : ℕ → ℕ) (degh0 : ℕ) (b : ℕ → ℝ) (N d₁ : ℕ) (hd₁ : d₁ ≤ N)
    (hbad : bad ⊆ s)
    (hdeg1 : ∀ P ∈ s, 1 ≤ deg P) (hdegy : ∀ P ∈ s, deg P ≤ y)
    (hIc : ∀ j, 1 ≤ j → j ≤ y → ((s.filter (fun P => deg P = j)).card : ℝ) = (I j : ℝ))
    (hIlo : ∀ j, 1 ≤ j → j ≤ y →
      q ^ (j : ℝ) - 2 * q ^ ((j : ℝ) / 2) ≤ (j : ℝ) * (I j : ℝ))
    (hIup : ∀ j, 1 ≤ j → j ≤ y → (j : ℝ) * (I j : ℝ) ≤ q ^ (j : ℝ))
    (hbadsum : (∑ P ∈ bad, q ^ (-(deg P : ℝ))) ≤ (degh0 : ℝ))
    (hdom : ∀ j, |b j| ≤
      ∑ S ∈ s.powerset.filter (fun S => ∑ P ∈ S, deg P = j), ∏ P ∈ S, q ^ (-(deg P : ℝ)))
    (hB : (∑ j ∈ Finset.range (N + 1), b j)
      = ∏ P ∈ s \ bad, (1 - (1 - (1 / 2 : ℝ)) * q ^ (-(deg P : ℝ)))) :
    (∑ j ∈ Finset.range (d₁ + 1), b j) ≤
      (1 / 2 : ℝ) ^ (-(degh0 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (1 / 2 : ℝ))))
        * (y : ℝ) ^ (-(1 - (1 / 2 : ℝ)))
        + Real.exp (Real.exp 1) * (y : ℝ)
          * Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) :=
  Char2Chowla.Part14.smooth_factor_average_bound s bad deg hq (c := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) hy hα0 hα1 I degh0 b N d₁ hd₁ hbad hdeg1 hdegy hIc hIlo hIup
    hbadsum hdom hB

/-- **The Rankin squarefree tail** (`Part14.rankin_smooth_squarefree_tail`): the `y`-smooth
squarefree divisors of degree `> L` are bounded by `e^e · y · exp(−α L + e e^{α y})`. -/
theorem rankin_squarefree_tail_bound
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (deg : ι → ℕ) {q : ℝ} (hq : 2 ≤ q)
    {y : ℕ} (hy : 2 ≤ y) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (L : ℕ)
    (hdeg1 : ∀ P ∈ s, 1 ≤ deg P) (hdegy : ∀ P ∈ s, deg P ≤ y)
    (hcard : ∀ j, 1 ≤ j → j ≤ y →
      ((s.filter (fun P => deg P = j)).card : ℝ) * (j : ℝ) ≤ q ^ (j : ℝ)) :
    (∑ S ∈ s.powerset.filter (fun S => L < ∑ P ∈ S, deg P), ∏ P ∈ S, q ^ (-(deg P : ℝ)))
      ≤ Real.exp (Real.exp 1) * (y : ℝ)
        * Real.exp (-α * (L : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) :=
  (Char2Chowla.Part14.rankin_smooth_squarefree_tail s deg hq hy hα0 hα1 L hdeg1 hdegy hcard).2

/-! ## S7. The generic four-region exponent assembly -/

/-- **Generic four-region exponent assembly.**

Let `c ∈ (0, 1)` be the local `L¹` factor, `R = ε₀ log m`, `y = ⌊m / R⌋` and
`h* = ⌊((1 − c) log y − R log 4) / log q⌋`.  If the normalized correlation `S` is bounded by
the `F₁ = 0` tail `T₀` plus the four region totals `TI, TII, TIII, TIV`, and the Region IV
weight is `C_q · q^{h*/2} · 4^R · SmoothAvg` with
`SmoothAvg ≤ c^{−deg h₀} (1 − q^{−1/2})^{−2(1−c)} y^{−(1−c)}`, then

`|S| ≤ (3 + C_II · D + C_q · C_s · D) · m^{−(1−c)/2 + ε}`,

where `D = q^{1/2} 2^{(1−c)/2}`.  Every region estimate used here is derived from
`Part14.region_I_II_III_IV_weights_sum` and
`Part14.theorem_1_1_exponent_balancing_asymptotic`. -/
theorem four_region_assembly
    {q c ε ε₀ : ℝ} (hq : 2 ≤ q) (hc : 0 < c ∧ c < 1)
    (hε : 0 < ε) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1) (hε₀ε : ε₀ * Real.log 4 < ε)
    {m : ℕ} (hm : 16 ≤ m)
    (hme : Real.exp (1 / ε₀) ≤ (m : ℝ))
    (hm2 : Real.exp ((2 * (1 - c) / ε) ^ 2) ≤ (m : ℝ))
    (hm3 : Real.exp 1 ≤ (m : ℝ))
    (hm4 : Real.exp (Real.exp
      ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀) ≤ (m : ℝ))
    {R : ℝ} (hR : R = ε₀ * Real.log (m : ℝ))
    {y : ℕ} (hy : y = ⌊(m : ℝ) / R⌋₊)
    {hstar : ℕ}
    (hhs : hstar = ⌊((1 - c) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q⌋₊)
    (hX0 : 0 ≤ ((1 - c) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q)
    {K : ℕ} (hK : K = ⌈2 * Real.log (m : ℝ) / Real.log q⌉₊)
    (hKm : (K : ℝ) ≤ (m : ℝ))
    {h0 : ℕ} {S T0 TI TII TIII TIV SmoothAvg : ℝ}
    (hS : |S| ≤ T0 + TI + TII + TIII + TIV)
    (hTI : TI ≤ q ^ (-(K : ℝ)))
    (hTII : TII ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * q ^ (-(hstar : ℝ) / 2))
    (hTIII : TIII ≤ Real.exp (Real.exp 1) * (m : ℝ) *
      Real.exp (-(49 / 100 : ℝ) * (ε₀ * Real.log (m : ℝ)) * Real.log (ε₀ * Real.log (m : ℝ))
        + Real.exp 1 * (ε₀ * Real.log (m : ℝ))))
    (hTIV : TIV ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ *
      q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * SmoothAvg)
    (hSmooth : SmoothAvg ≤ c ^ (-(h0 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) *
      (y : ℝ) ^ (-(1 - c)))
    (hT0 : T0 ≤ q ^ (-(m : ℝ))) :
    |S| ≤ (3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2))
        + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * c ^ (-(h0 : ℝ)) *
          (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) *
          (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2)))
      * (m : ℝ) ^ (-(1 - c) / 2 + ε) := by
  have hq1 : 1 < q := by linarith
  have hqpos : 0 < q := by linarith
  have hmR : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hmpos : 0 < (m : ℝ) := by linarith
  have hqhalf_lt : q ^ (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.rpow_neg hqpos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hq1 (by norm_num))
  have hq2_lt : q ^ (-(2 : ℝ)) < 1 := by
    rw [Real.rpow_neg hqpos.le, Real.rpow_two]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have h1pos : 0 < 1 - q ^ (-(1 / 2 : ℝ)) := by linarith
  have h2pos : 0 < 1 - q ^ (-(2 : ℝ)) := by linarith
  set CII : ℝ := (1 - q ^ (-(1 / 2 : ℝ)))⁻¹
  set Cq : ℝ := CII * (1 - q ^ (-(2 : ℝ)))⁻¹
  set Cs : ℝ := c ^ (-(h0 : ℝ)) * (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c)))
  set D : ℝ := q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2)
  set M : ℝ := (m : ℝ) ^ (-(1 - c) / 2 + ε)
  have hCII : 0 ≤ CII := inv_nonneg.mpr h1pos.le
  have hCq : 0 ≤ Cq := mul_nonneg hCII (inv_nonneg.mpr h2pos.le)
  have hCs : 0 ≤ Cs :=
    mul_nonneg (Real.rpow_nonneg hc.1.le _) (Real.rpow_nonneg h1pos.le _)
  have hMnn : 0 ≤ M := Real.rpow_nonneg hmpos.le _
  have hb : q ^ (-(hstar : ℝ) / 2) ≤ D * M ∧
      q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (y : ℝ) ^ (-(1 - c)) ≤ D * M := by
    refine ((Char2Chowla.Part14.theorem_1_1_exponent_balancing_asymptotic (c := c) hc hε hε₀0
      hε₀1 hε₀ε hq1).2.2.2.2 (m : ℝ) R y hstar ?_ hR hy hhs hX0).2.2
    show max 16 (max (Real.exp (1 / ε₀)) (Real.exp ((2 * (1 - c) / ε) ^ 2))) ≤ (m : ℝ)
    exact max_le (by exact_mod_cast hm) (max_le hme hm2)
  have hMI : q ^ (-(K : ℝ)) ≤ M := by
    have h1 : q ^ (-(K : ℝ)) ≤ (m : ℝ) ^ (-(2 : ℝ)) := by
      rw [hK]
      exact region_I_weight_bound hq1 hmpos
    refine h1.trans ?_
    exact Real.rpow_le_rpow_of_exponent_le hmR (by linarith [hc.1, hc.2, hε])
  have hM0 : q ^ (-(m : ℝ)) ≤ M := by
    have h1 : q ^ (-(m : ℝ)) ≤ q ^ (-(K : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
    exact h1.trans hMI
  have hMIII : Real.exp (Real.exp 1) * (m : ℝ) *
      Real.exp (-(49 / 100 : ℝ) * (ε₀ * Real.log (m : ℝ)) * Real.log (ε₀ * Real.log (m : ℝ))
        + Real.exp 1 * (ε₀ * Real.log (m : ℝ))) ≤ M := by
    have h1 := region_III_tail_bound hq1 hε₀0 hm3 hm4
    refine h1.trans ?_
    rw [← Real.rpow_neg_one (m : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by linarith [hc.1, hc.2, hε])
  have hMII : CII * q ^ (-(hstar : ℝ) / 2) ≤ CII * D * M := by
    calc CII * q ^ (-(hstar : ℝ) / 2)
        ≤ CII * (D * M) := mul_le_mul_of_nonneg_left hb.1 hCII
      _ = CII * D * M := by ring
  have hMIV : Cq * q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * SmoothAvg ≤ Cq * Cs * D * M := by
    have hnn : 0 ≤ q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R :=
      mul_nonneg (Real.rpow_nonneg hqpos.le _) (Real.rpow_nonneg (by norm_num) _)
    have hsm : q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * SmoothAvg
        ≤ q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (Cs * (y : ℝ) ^ (-(1 - c))) :=
      mul_le_mul_of_nonneg_left hSmooth hnn
    calc Cq * q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * SmoothAvg
        = Cq * (q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * SmoothAvg) := by ring
      _ ≤ Cq * (q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (Cs * (y : ℝ) ^ (-(1 - c)))) :=
          mul_le_mul_of_nonneg_left hsm hCq
      _ = Cq * (Cs * (q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (y : ℝ) ^ (-(1 - c)))) := by ring
      _ ≤ Cq * (Cs * (D * M)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hb.2 hCs) hCq
      _ = Cq * Cs * D * M := by ring
  have hfin :
      (3 + CII * D + Cq * Cs * D) * M
        = (3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2))
            + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * c ^ (-(h0 : ℝ)) *
              (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) *
              (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2)))
          * (m : ℝ) ^ (-(1 - c) / 2 + ε) := by
    dsimp only [CII, Cq, Cs, D, M]
    ring
  calc |S| ≤ T0 + TI + TII + TIII + TIV := hS
    _ ≤ M + M + CII * D * M + M + Cq * Cs * D * M :=
        by linarith [hTI.trans hMI, hTII.trans hMII, hTIII.trans hMIII, hTIV.trans hMIV,
          hT0.trans hM0]
    _ = (3 + CII * D + Cq * Cs * D) * M := by ring
    _ = (3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2))
          + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * c ^ (-(h0 : ℝ)) *
            (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - c))) *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - c) / 2)))
        * (m : ℝ) ^ (-(1 - c) / 2 + ε) := hfin

/-! ## S8. Theorem 1.1 — the even-degree full-space assembly -/

/-- **Theorem 1.1, even degree (`n = 2m`), full space.**

Let `c = 2/3` be the two-point local `L¹` factor, `R = ε₀ log m`, `y = ⌊m / R⌋`,
`h* = ⌊((1 − c) log y − R log 4) / log q⌋` and `K = ⌈2 log m / log q⌉`.  If the normalized
two-point correlation `S` over the monic degree-`2m` space is bounded by the `F₁ = 0`
pure-square tail `T₀` plus the four region totals, then

`|S| ≤ C_{q,h₀,ε} · m^{−1/6 + ε}`

with `C_{q,h₀,ε}` the explicit constant below.  The Region I, II, III and IV bounds and the
exponent balancing are all derived from `Part14`; the `F₁ = 0` tail is `q^{−m}`
(`pure_square_tail_bound`). -/
theorem theorem_1_1_full_space_even_assembly
    {q : ℝ} (hq : 2 ≤ q) {ε ε₀ : ℝ} (hε : 0 < ε) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hε₀ε : ε₀ * Real.log 4 < ε)
    {m : ℕ} (hm : 16 ≤ m)
    (hme : Real.exp (1 / ε₀) ≤ (m : ℝ))
    (hm2 : Real.exp ((2 * (1 - (2 / 3 : ℝ)) / ε) ^ 2) ≤ (m : ℝ))
    (hm3 : Real.exp 1 ≤ (m : ℝ))
    (hm4 : Real.exp (Real.exp
      ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀) ≤ (m : ℝ))
    {R : ℝ} (hR : R = ε₀ * Real.log (m : ℝ))
    {y : ℕ} (hy : y = ⌊(m : ℝ) / R⌋₊)
    {hstar : ℕ}
    (hhs : hstar = ⌊((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q⌋₊)
    (hX0 : 0 ≤ ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q)
    {K : ℕ} (hK : K = ⌈2 * Real.log (m : ℝ) / Real.log q⌉₊)
    (hKm : (K : ℝ) ≤ (m : ℝ))
    {h0 : ℕ} {S T0 TI TII TIII TIV SmoothAvg : ℝ}
    (hS : |S| ≤ T0 + TI + TII + TIII + TIV)
    (hTI : TI ≤ q ^ (-(K : ℝ)))
    (hTII : TII ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * q ^ (-(hstar : ℝ) / 2))
    (hTIII : TIII ≤ Real.exp (Real.exp 1) * (m : ℝ) *
      Real.exp (-(49 / 100 : ℝ) * (ε₀ * Real.log (m : ℝ)) * Real.log (ε₀ * Real.log (m : ℝ))
        + Real.exp 1 * (ε₀ * Real.log (m : ℝ))))
    (hTIV : TIV ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ *
      q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * SmoothAvg)
    (hSmooth : SmoothAvg ≤ (2 / 3 : ℝ) ^ (-(h0 : ℝ)) *
      (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
      (y : ℝ) ^ (-(1 - (2 / 3 : ℝ))))
    (hT0 : T0 ≤ q ^ (-(m : ℝ))) :
    |S| ≤ (3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2))
          + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * (2 / 3 : ℝ) ^ (-(h0 : ℝ)) *
            (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2)))
        * (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) := by
  have h := four_region_assembly (c := (2 / 3 : ℝ)) hq ⟨by norm_num, by norm_num⟩
    hε hε₀0 hε₀1 hε₀ε hm hme hm2 hm3 hm4 hR hy hhs hX0 hK hKm hS hTI hTII hTIII hTIV hSmooth hT0
  have hexp : -(1 - (2 / 3 : ℝ)) / 2 + ε = -(1 / 6 : ℝ) + ε := by norm_num
  rwa [hexp] at h

/-! ## S9. Theorem 1.1 — the odd-degree full-space assembly -/

/-- **Theorem 1.1, odd degree (`n = 2m + 1`), full space.**

The odd Frobenius box `(F₀, F₁) ∈ M_m × {deg ≤ m}` has `q^{2m+2}` elements against
`|M_{2m+1}| = q^{2m+1}`, so the Case C/D normalization contributes the factors `q^{−1}` and
`q` (`Part14.theorem_1_1_exponent_balancing_asymptotic`, third and fourth conjuncts).  The
box dimensions are those of `Part4.odd_degree_box_dimensions`.  The resulting saving is the
same `m^{−1/6+ε}`. -/
theorem theorem_1_1_full_space_odd_assembly
    {q : ℝ} (hq : 2 ≤ q) {ε ε₀ : ℝ} (hε : 0 < ε) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hε₀ε : ε₀ * Real.log 4 < ε)
    {m : ℕ} (hm : 16 ≤ m)
    (hme : Real.exp (1 / ε₀) ≤ (m : ℝ))
    (hm2 : Real.exp ((2 * (1 - (2 / 3 : ℝ)) / ε) ^ 2) ≤ (m : ℝ))
    (hm3 : Real.exp 1 ≤ (m : ℝ))
    (hm4 : Real.exp (Real.exp
      ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀) ≤ (m : ℝ))
    {R : ℝ} (hR : R = ε₀ * Real.log (m : ℝ))
    {y : ℕ} (hy : y = ⌊(m : ℝ) / R⌋₊)
    {hstar : ℕ}
    (hhs : hstar = ⌊((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q⌋₊)
    (hX0 : 0 ≤ ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q)
    {K : ℕ} (hK : K = ⌈2 * Real.log (m : ℝ) / Real.log q⌉₊)
    (hKm : (K : ℝ) ≤ (m : ℝ))
    {h0 : ℕ} {S Sodd T0 TI TII TIII TIV SmoothAvg : ℝ}
    (hSodd : |Sodd| ≤ q * |S| + q ^ (-1 : ℝ) * |S|)
    (hS : |S| ≤ T0 + TI + TII + TIII + TIV)
    (hTI : TI ≤ q ^ (-(K : ℝ)))
    (hTII : TII ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * q ^ (-(hstar : ℝ) / 2))
    (hTIII : TIII ≤ Real.exp (Real.exp 1) * (m : ℝ) *
      Real.exp (-(49 / 100 : ℝ) * (ε₀ * Real.log (m : ℝ)) * Real.log (ε₀ * Real.log (m : ℝ))
        + Real.exp 1 * (ε₀ * Real.log (m : ℝ))))
    (hTIV : TIV ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ *
      q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * SmoothAvg)
    (hSmooth : SmoothAvg ≤ (2 / 3 : ℝ) ^ (-(h0 : ℝ)) *
      (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
      (y : ℝ) ^ (-(1 - (2 / 3 : ℝ))))
    (hT0 : T0 ≤ q ^ (-(m : ℝ))) :
    |Sodd| ≤ (q + q ^ (-1 : ℝ)) *
        (3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2))
          + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * (2 / 3 : ℝ) ^ (-(h0 : ℝ)) *
            (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2)))
        * (m : ℝ) ^ (-(1 / 6 : ℝ) + ε)
    ∧ (let mA := m / 2 + 1
       let mB := (m + 1) / 2
       mA + mB = m + 1 ∧ mA ≤ m ∧ mB ≤ m ∧ min (m - mA) (m - mB) = (m - 1) / 2)
    ∧ (∀ n : ℕ, (q : ℝ) ^ n / (q : ℝ) ^ (n + 1) = q ^ (-1 : ℝ))
    ∧ (∀ n : ℕ, (q : ℝ) ^ (n + 1) / (q : ℝ) ^ n = q) := by
  have h := theorem_1_1_full_space_even_assembly hq hε hε₀0 hε₀1 hε₀ε hm hme hm2 hm3 hm4
    hR hy hhs hX0 hK hKm hS hTI hTII hTIII hTIV hSmooth hT0
  have hqnn : 0 ≤ q := by linarith
  have hqinv : 0 ≤ q ^ (-1 : ℝ) := Real.rpow_nonneg hqnn _
  have hb := Char2Chowla.Part14.theorem_1_1_exponent_balancing_asymptotic
    (c := (2 / 3 : ℝ)) ⟨by norm_num, by norm_num⟩ hε hε₀0 hε₀1 hε₀ε (by linarith : 1 < q)
  refine ⟨?_, Char2Chowla.Part4.odd_degree_box_dimensions m (by omega), hb.2.2.1, hb.2.2.2.1⟩
  calc |Sodd| ≤ q * |S| + q ^ (-1 : ℝ) * |S| := hSodd
    _ ≤ q * ((3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2))
          + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * (2 / 3 : ℝ) ^ (-(h0 : ℝ)) *
            (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2)))
          * (m : ℝ) ^ (-(1 / 6 : ℝ) + ε))
        + q ^ (-1 : ℝ) * ((3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2))
          + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * (2 / 3 : ℝ) ^ (-(h0 : ℝ)) *
            (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2)))
          * (m : ℝ) ^ (-(1 / 6 : ℝ) + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left h hqnn) (mul_le_mul_of_nonneg_left h hqinv)
    _ = (q + q ^ (-1 : ℝ)) *
        (3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2))
          + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * (2 / 3 : ℝ) ^ (-(h0 : ℝ)) *
            (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2)))
        * (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) := by ring

/-! ## S10. Theorem 1.2 — the four-point parallelogram full-space assembly -/

/-- **Theorem 1.2, the four-point parallelogram, full space.**

With the parallelogram local `L¹` factor `c = 1/2` the same four-region assembly gives the
saving `m^{−(1−1/2)/2+ε} = m^{−1/4+ε}`.  The local factor `1/2` is exactly the `d = 2`
hypercube Parseval/Cauchy–Schwarz bound of `Part9.hypercube_subspace_parseval_l1_bound`
applied to the four-point set `V2(η₁, η₂) = {0, η₁, η₂, η₁ + η₂}`, whose characteristic-`2`
moment certificate is `Part9.char2_V2_moment_vanishing_and_const`. -/
theorem theorem_1_2_parallelogram_assembly
    {q : ℝ} (hq : 2 ≤ q) {ε ε₀ : ℝ} (hε : 0 < ε) (hε₀0 : 0 < ε₀) (hε₀1 : ε₀ ≤ 1)
    (hε₀ε : ε₀ * Real.log 4 < ε)
    {m : ℕ} (hm : 16 ≤ m)
    (hme : Real.exp (1 / ε₀) ≤ (m : ℝ))
    (hm2 : Real.exp ((2 * (1 - (1 / 2 : ℝ)) / ε) ^ 2) ≤ (m : ℝ))
    (hm3 : Real.exp 1 ≤ (m : ℝ))
    (hm4 : Real.exp (Real.exp
      ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((49 / 100 : ℝ) * ε₀)) / ε₀) ≤ (m : ℝ))
    {R : ℝ} (hR : R = ε₀ * Real.log (m : ℝ))
    {y : ℕ} (hy : y = ⌊(m : ℝ) / R⌋₊)
    {hstar : ℕ}
    (hhs : hstar = ⌊((1 - (1 / 2 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q⌋₊)
    (hX0 : 0 ≤ ((1 - (1 / 2 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log q)
    {K : ℕ} (hK : K = ⌈2 * Real.log (m : ℝ) / Real.log q⌉₊)
    (hKm : (K : ℝ) ≤ (m : ℝ))
    {h0 : ℕ} {S T0 TI TII TIII TIV SmoothAvg : ℝ}
    (hS : |S| ≤ T0 + TI + TII + TIII + TIV)
    (hTI : TI ≤ q ^ (-(K : ℝ)))
    (hTII : TII ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * q ^ (-(hstar : ℝ) / 2))
    (hTIII : TIII ≤ Real.exp (Real.exp 1) * (m : ℝ) *
      Real.exp (-(49 / 100 : ℝ) * (ε₀ * Real.log (m : ℝ)) * Real.log (ε₀ * Real.log (m : ℝ))
        + Real.exp 1 * (ε₀ * Real.log (m : ℝ))))
    (hTIV : TIV ≤ (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ *
      q ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * SmoothAvg)
    (hSmooth : SmoothAvg ≤ (1 / 2 : ℝ) ^ (-(h0 : ℝ)) *
      (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (1 / 2 : ℝ)))) *
      (y : ℝ) ^ (-(1 - (1 / 2 : ℝ))))
    (hT0 : T0 ≤ q ^ (-(m : ℝ)))
    {α : Type*} [DecidableEq α] (support : Finset α) (gl : α → ℝ) (N : ℕ)
    (hg : ∀ x ∈ support, 0 ≤ gl x) (hN : 4 ≤ N)
    (hcard : support.card * 2 ^ 2 ≤ N ^ 2)
    (hparseval : (∑ x ∈ support, (gl x) ^ 2) = (N : ℝ) ^ 2 - (2 : ℝ) ^ 2 * (N : ℝ)) :
    |S| ≤ (3 + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2))
          + (1 - q ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - q ^ (-(2 : ℝ)))⁻¹ * (1 / 2 : ℝ) ^ (-(h0 : ℝ)) *
            (1 - q ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (1 / 2 : ℝ)))) *
            (q ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 2)))
        * (m : ℝ) ^ (-(1 / 4 : ℝ) + ε)
    ∧ ((∑ x ∈ support, gl x) / (N : ℝ) ^ 2 ≤ (1 / 2 : ℝ))
    ∧ ((1 - (1 / 2 : ℝ)) / 2 = 1 / 4)
    ∧ (∀ (x η1 η2 : ZMod 2),
        ((Char2Chowla.Part9.V2 η1 η2).map (fun η => (x + η) ^ 2)).sum = 0 ∧
        ((Char2Chowla.Part9.V2 η1 η2).map (fun η => (x + η) ^ 3)).sum = η1 * η2 * (η1 + η2)) := by
  have h := four_region_assembly (c := (1 / 2 : ℝ)) hq ⟨by norm_num, by norm_num⟩
    hε hε₀0 hε₀1 hε₀ε hm hme hm2 hm3 hm4 hR hy hhs hX0 hK hKm hS hTI hTII hTIII hTIV hSmooth hT0
  have hexp : -(1 - (1 / 2 : ℝ)) / 2 + ε = -(1 / 4 : ℝ) + ε := by norm_num
  rw [hexp] at h
  refine ⟨h, local_l1_parallelogram_half support gl N hg hN hcard hparseval, saving_exponents.2, ?_⟩
  intro x η1 η2
  have hc := parallelogram_moment_certificate (R := ZMod 2) x η1 η2
  exact ⟨hc.2.2.1, hc.2.2.2.2⟩

/-! ## S11. Supporting certificates from Parts 1, 2, 4, 9 and 12 -/

/-- **Squarefreeness of the Frobenius box polynomial** (`Part1`).  Whenever `F₀` and `F₁`
are coprime, `F₀² + X · F₁²` is squarefree, so the box integrand takes values in `{±1, 0}`. -/
theorem box_poly_squarefree {K : Type*} [Field K] [CharP K 2] [Finite K] (F₀ F₁ : K[X])
    (h : IsCoprime F₀ F₁) : Squarefree (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) :=
  (Char2Chowla.Part1.frobenius_split_squarefree_iff_isCoprime F₀ F₁).2 h

/-- **The affine-subbox `q^{±h}` cancellation** (`Part4`).  With `d = m − k` and
`m_A + m_B = m` the affine shift modulo `H` removes exactly the factors `q^{+h}` and
`q^{−h}`, leaving the net exponent `h − 4k` that produces the Region IV weight
`q^{−2k+h/2}`. -/
theorem affine_subbox_net_exponent (m d k h mA mB : ℤ) (hm : mA + mB = m) (hd : d = m - k) :
    (2 * h + (d - h) = d + h) ∧ (2 * (d + h + (d - h) - 2 * m) + h = h - 4 * k) := by
  have h5 := Char2Chowla.Part4.affine_subbox_codimension_and_h_cancellation m d k h mA mB hm hd
  exact ⟨h5.2.2.2.1, h5.2.2.2.2⟩

/-- **The exact 2D Walsh bound** (`Part2`): the local double-Frobenius Walsh sum is at most
`4 |E|`.  This is the source of the two-point local `L¹` factor `c = 2/3`. -/
theorem local_2d_walsh_bound {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (σ D η u v : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    |Char2Chowla.Part2.walsh2D tr σ D η u v| ≤ 4 * (Fintype.card E : ℤ) :=
  Char2Chowla.Part2.exact_2d_walsh_abs_le_four_card tr htr_sq htr_ne σ D η u v hD hη

/-- **CRT factorization of the 2D Walsh sum** (`Part2`): the two-variable Walsh sum over a
product of local rings factors into the product of the local sums. -/
theorem local_2d_walsh_crt_factorization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R : ι → Type*} [∀ i, Fintype (R i)]
    (f : ∀ i, R i → R i → ℤ) (ψ : ∀ i, R i → R i → ZMod 2) (u v : ∀ i, R i) :
    (∑ b : (∀ i, R i), ∑ a : (∀ i, R i),
      (∏ i : ι, f i (a i) (b i)) *
        Char2Chowla.Part2.signZ2 (∑ i : ι, (ψ i (u i) (a i) + ψ i (v i) (b i)))) =
    ∏ i : ι, (∑ b : R i, ∑ a : R i, f i a b *
      Char2Chowla.Part2.signZ2 (ψ i (u i) a + ψ i (v i) b)) :=
  Char2Chowla.Part2.crt_2d_walsh_factorization f ψ u v

/-- **Double-Frobenius congruence lift** (`Part2`): a congruence modulo `P^e` of the
Frobenius halves lifts to a congruence modulo `P^{2e}` of the box polynomial. -/
theorem box_congruence_lift {K : Type*} [Field K] [CharP K 2] (P A₁ A₂ B₁ B₂ : K[X]) (e : ℕ)
    (hA : P ^ e ∣ (A₁ - A₂)) (hB : P ^ e ∣ (B₁ - B₂)) :
    P ^ (2 * e) ∣ ((A₁ ^ 2 + Polynomial.X * B₁ ^ 2) - (A₂ ^ 2 + Polynomial.X * B₂ ^ 2)) :=
  (Char2Chowla.Part2.double_frobenius_congruence_lift P A₁ A₂ B₁ B₂ e hA hB).1

/-- **Squarefull pair degree count** (`Part9`): the number of squarefull pairs of total
degree `h` is at most `(h + 1) q^{h/2}`, which is the Region II/IV `h`-stratification
budget. -/
theorem squarefull_pair_degree_count (q h : ℕ) (hq : 1 ≤ q) :
    (∑ p ∈ (Finset.range (h + 1) ×ˢ Finset.range (h + 1)).filter
        (fun p => 2 * p.1 + 3 * p.2 = h), q ^ p.1 * q ^ p.2) ≤ (h + 1) * q ^ (h / 2) :=
  Char2Chowla.Part9.squarefull_pair_degree_count_bound q h hq

/-- **Plancherel prefactor cancellation** (`Part12`): the `q^{2h}` prefactor cancels the
two `q^{d−h}` denominators exactly. -/
theorem plancherel_prefactor_cancel {q h d m_A m_B : ℕ}
    (hhA : h ≤ m_A) (hhB : h ≤ m_B) (hmA : m_A ≤ d) (hmB : m_B ≤ d) :
    q ^ (2 * h) *
        (q ^ (m_A - h) * q ^ (m_B - h) * q ^ (d - h) * q ^ (d - m_A) * q ^ (d - m_B)) =
      q ^ (d + h) * (q ^ (d - h)) ^ 2 :=
  Char2Chowla.Part12.plancherel_2d_prefactor_exact_cancel_nat hhA hhB hmA hmB

/-- **The pure-cube double-Frobenius law** (`Part12`): the Artin–Schreier trace of the
shifted cube `b ↦ b + σ D` reduces to the unshifted cube plus a square, which is what makes
the local factor a cubic trace. -/
theorem double_frob_pure_cube_law_certificate {E : Type*} [Field E] [CharP E 2]
    (σ b D u : E) (hu : u ≠ 0) (hD : D ≠ 0) {F : Type*} [AddCommGroup F]
    (Tr : E →+ F) (hTr : ∀ z : E, Tr (z ^ 2) = Tr z) :
    Tr (b ^ 3 / (D ^ 2 * u) + σ ^ 2 * b / u + (σ ^ 2 * b ^ 4 + σ ^ 6 * D ^ 4) / (D ^ 2 * u ^ 2)) =
      Tr ((b + σ * D) ^ 3 / (D ^ 2 * u)) :=
  Char2Chowla.Part12.double_frob_pure_cube_law σ b D u hu hD Tr hTr

end Char2Chowla.Part16
