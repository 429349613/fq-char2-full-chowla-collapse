/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part14SmoothFactorAndFourRegionAssembly
import Char2Chowla.Part16EndToEndFullSpaceChowla
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17dRegionIIIRegionIVAndFullSpaceUnconditional
import Char2Chowla.Part17fGlobalPhaseClosure
import Char2Chowla.Part17gRegionIVAndTheorem11Final
import Mathlib.Analysis.Complex.ExponentialBounds

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 17h: the unconditional end-to-end full-space Theorem 1.1

This module assembles `Part14`, `Part16`, `Part17a`, `Part17d`, `Part17f` and `Part17g` into the
final **unconditional** closure of the even-degree (`n = 2m`) full-space two-point correlation over
`(ZMod 2)[X]`, with **zero extra hypotheses** (no `hcos`, no `CRTFactorization`, no `Sieve`):

* §1 `four_region_full_space_even_decomposition`: the deterministic five-way partition of the
  Frobenius box `|fullSpaceCorr (2m) h₀|` into the `F₁ = 0` pure-square tail and Regions I–IV,
  matching the exact left-hand sides of `Part17a.region_I_real_bound`,
  `Part17a.region_II_real_bound`, `Part17g.region_III_real_bound_cutoff_R` and
  `Part17g.region_IV_real_bound`.  For Region IV the absolute value is deliberately kept
  **outside** the inner `F₀` sum, so the `F₀`-cancellation of `Part17g.region_IV_stratum_bound`
  survives;
* §2 the capped exponent `paramEps0 ε = min (1 / (12 log 4)) (ε / (2 log 4))`, the explicit
  threshold `paramThreshold h₀ ε`, and `param_facts`, which discharges every parameter inequality
  needed below for `m ≥ paramThreshold h₀ ε`;
* §3 `theorem_1_1_full_space_even_zmod2_unconditional` and
  `theorem_1_1_full_space_even_deg_zmod2_unconditional`.

The constant `C` produced in §3 depends only on `h₀.natDegree` and is independent of `m` and `ε`.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

open Polynomial Finset

namespace Char2Chowla.Part17h

/-! ## S0. Elementary numerical facts -/

/-- `1 / 2 < log 2`. -/
theorem half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

/-- `1 < log 4`. -/
theorem one_lt_log_four : 1 < Real.log 4 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  have h2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  linarith

/-! ## S1. The deterministic five-way partition of the Frobenius box -/

/-- `(m − k) − (m + 1) / 2 = m / 2 − k` for `k ≤ m / 2`. -/
theorem sub_half_eq {m k : ℕ} (hk : k ≤ m / 2) :
    (m - k) - (m + 1) / 2 = m / 2 - k := by
  have h : m / 2 + (m + 1) / 2 = m := by omega
  omega

open Classical in
/-- The membership characterization of a Region IV stratum. -/
theorem mem_regionIVStratum {m k h y : ℕ} {F₁ : Polynomial.degreeLT (ZMod 2) m} :
    F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y ↔
      F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = k ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h ∧
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤ (m - k) - (m + 1) / 2 := by
  simp [Char2Chowla.Part17g.regionIVStratum]

open Classical in
/-- **The four-region full-space decomposition.**  The normalized correlation
`|fullSpaceCorr (2m) h₀|` splits into the `F₁ = 0` pure-square tail plus the Region I, II, III
and IV contributions, each matching the exact left-hand side of
`Part17a.region_I_real_bound`, `Part17a.region_II_real_bound`,
`Part17g.region_III_real_bound_cutoff_R` and `Part17g.region_IV_real_bound`.

For Region IV the absolute value is kept **outside** the `F₀` sum, so that the `F₀`-cancellation
proved in `Part17g.region_IV_stratum_bound` survives. -/
theorem four_region_full_space_even_decomposition (h₀ : (ZMod 2)[X]) {m K hstar y : ℕ}
    (hm : 1 ≤ m) (hK : K ≤ m / 2) :
    |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 = 0),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
    + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
    + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
                hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
    + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
                (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
                m / 2 - (m - F₁.1.natDegree) <
                  (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
    + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          ∑ F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y,
            |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| := by
  set S₀ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 = 0)
  set S₁ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K)
  set S₂ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
  set S₃ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
        m / 2 - (m - F₁.1.natDegree) <
          (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree)
  set S₄ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
          m / 2 - (m - F₁.1.natDegree))
  set g : Polynomial.degreeLT (ZMod 2) m → ℝ :=
    fun F₁ => ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
      Char2Chowla.Part16.boxTerm m h₀ F₀ F₁
  have hdeg : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m, F₁.1 ≠ 0 → F₁.1.natDegree < m :=
    fun F₁ h => Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 h
  have hmem₀ : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m, F₁ ∈ S₀ ↔ F₁.1 = 0 := by
    intro F₁; simp [S₀]
  have hmem₁ : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      F₁ ∈ S₁ ↔ F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K := by
    intro F₁; simp [S₁]
  have hmem₂ : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      F₁ ∈ S₂ ↔ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree := by
    intro F₁; simp [S₂]
  have hmem₃ : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      F₁ ∈ S₃ ↔ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
        m / 2 - (m - F₁.1.natDegree) <
          (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree := by
    intro F₁; simp [S₃]
  have hmem₄ : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      F₁ ∈ S₄ ↔ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
          m / 2 - (m - F₁.1.natDegree) := by
    intro F₁; simp [S₄]
  -- the partition
  have hunion : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)) =
      S₀ ∪ (S₁ ∪ (S₂ ∪ (S₃ ∪ S₄))) := by
    ext F₁
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, Finset.mem_union,
      hmem₀ F₁, hmem₁ F₁, hmem₂ F₁, hmem₃ F₁, hmem₄ F₁]
    constructor
    · intro _
      by_cases h0 : F₁.1 = 0
      · exact Or.inl h0
      · right
        have hd := hdeg F₁ h0
        by_cases h1 : F₁.1.natDegree < m - K
        · exact Or.inl ⟨h0, h1⟩
        · right
          by_cases h2 : hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree
          · exact Or.inl ⟨by omega, by omega, h2⟩
          · right
            by_cases h3 : m / 2 - (m - F₁.1.natDegree) <
                (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree
            · exact Or.inl ⟨h0, by omega, by omega, by omega, h3⟩
            · exact Or.inr ⟨h0, by omega, by omega, by omega, by omega⟩
    · intro _; exact Finset.mem_univ F₁
  -- disjointness
  have hd₀ : Disjoint S₀ (S₁ ∪ (S₂ ∪ (S₃ ∪ S₄))) := by
    rw [Finset.disjoint_left]
    intro F₁ hA hB
    rw [hmem₀] at hA
    rw [Finset.mem_union, Finset.mem_union, Finset.mem_union, hmem₁, hmem₂, hmem₃, hmem₄] at hB
    rcases hB with h | h | h | h
    · exact h.1 hA
    · rw [hA] at h
      simp only [natDegree_zero] at h
      omega
    · exact h.1 hA
    · exact h.1 hA
  have hd₁ : Disjoint S₁ (S₂ ∪ (S₃ ∪ S₄)) := by
    rw [Finset.disjoint_left]
    intro F₁ hA hB
    rw [hmem₁] at hA
    rw [Finset.mem_union, Finset.mem_union, hmem₂, hmem₃, hmem₄] at hB
    have hd := hdeg F₁ hA.1
    rcases hB with h | h | h
    · omega
    · omega
    · omega
  have hd₂ : Disjoint S₂ (S₃ ∪ S₄) := by
    rw [Finset.disjoint_left]
    intro F₁ hA hB
    rw [hmem₂] at hA
    rw [Finset.mem_union, hmem₃, hmem₄] at hB
    rcases hB with h | h
    · omega
    · omega
  have hd₃ : Disjoint S₃ S₄ := by
    rw [Finset.disjoint_left]
    intro F₁ hA hB
    rw [hmem₃] at hA
    rw [hmem₄] at hB
    omega
  -- Region IV is the disjoint union of the strata
  have hS₄eq : S₄ = (Finset.Icc 1 K).biUnion (fun k =>
      (Finset.range (hstar + 1)).biUnion (fun h =>
        Char2Chowla.Part17g.regionIVStratum m k h y)) := by
    ext F₁
    constructor
    · intro hF
      obtain ⟨h0, h1, h2, h3, h4⟩ := (hmem₄ F₁).mp hF
      have hd := hdeg F₁ h0
      refine Finset.mem_biUnion.mpr ⟨m - F₁.1.natDegree, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(Char2Chowla.Part17a.sqfullPart F₁.1).natDegree,
        Finset.mem_range.mpr (by omega), ?_⟩
      refine mem_regionIVStratum.mpr ⟨h0, rfl, rfl, ?_⟩
      rw [sub_half_eq (le_trans h2 hK)]
      exact h4
    · intro hF
      obtain ⟨k, hk, hF'⟩ := Finset.mem_biUnion.mp hF
      obtain ⟨h, hh, hF''⟩ := Finset.mem_biUnion.mp hF'
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      obtain ⟨h0, hk', hh', hsm⟩ := mem_regionIVStratum.mp hF''
      have hd := hdeg F₁ h0
      have hh2 : h < hstar + 1 := Finset.mem_range.mp hh
      refine (hmem₄ F₁).mpr ⟨h0, by omega, by omega, by omega, ?_⟩
      rw [hk', ← sub_half_eq (le_trans hk2 hK)]
      exact hsm
  have hdisj_inner : ∀ k, (↑(Finset.range (hstar + 1)) : Set ℕ).PairwiseDisjoint
      (fun h => Char2Chowla.Part17g.regionIVStratum m k h y) := by
    intro k h _ h' _ hne
    refine Finset.disjoint_left.mpr (fun F₁ hA hB => ?_)
    obtain ⟨_, _, hh₁, _⟩ := mem_regionIVStratum.mp hA
    obtain ⟨_, _, hh₂, _⟩ := mem_regionIVStratum.mp hB
    exact hne (hh₁.symm.trans hh₂)
  have hdisj_outer : (↑(Finset.Icc 1 K) : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.range (hstar + 1)).biUnion
        (fun h => Char2Chowla.Part17g.regionIVStratum m k h y)) := by
    intro k _ k' _ hne
    refine Finset.disjoint_left.mpr (fun F₁ hA hB => ?_)
    obtain ⟨h, _, hA'⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨h', _, hB'⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨_, hk₁, _, _⟩ := mem_regionIVStratum.mp hA'
    obtain ⟨_, hk₂, _, _⟩ := mem_regionIVStratum.mp hB'
    exact hne (hk₁.symm.trans hk₂)
  have hsum₄ : (∑ F₁ ∈ S₄, |g F₁|) =
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y, |g F₁| := by
    rw [hS₄eq]
    have h1 : (∑ F₁ ∈ (Finset.Icc 1 K).biUnion (fun k => (Finset.range (hstar + 1)).biUnion
        (fun h => Char2Chowla.Part17g.regionIVStratum m k h y)), |g F₁|) =
        ∑ k ∈ Finset.Icc 1 K, ∑ F₁ ∈ (Finset.range (hstar + 1)).biUnion
          (fun h => Char2Chowla.Part17g.regionIVStratum m k h y), |g F₁| :=
      Finset.sum_biUnion hdisj_outer
    rw [h1]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_biUnion (hdisj_inner k))
  -- the sum splitting
  have hsplit : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, g F₁) =
      ∑ F₁ ∈ S₀, g F₁ + ∑ F₁ ∈ S₁, g F₁ + ∑ F₁ ∈ S₂, g F₁ + ∑ F₁ ∈ S₃, g F₁ +
        ∑ F₁ ∈ S₄, g F₁ := by
    rw [hunion, Finset.sum_union hd₀, Finset.sum_union hd₁, Finset.sum_union hd₂,
      Finset.sum_union hd₃]
    ring
  -- Region I/II/III-style bounds: push `|·|` all the way inside
  have hbnd : ∀ S : Finset (Polynomial.degreeLT (ZMod 2) m),
      |∑ F₁ ∈ S, g F₁| ≤
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| := by
    intro S
    calc |∑ F₁ ∈ S, g F₁|
        ≤ ∑ F₁ ∈ S, |g F₁| := Finset.abs_sum_le_sum_abs g S
      _ ≤ ∑ F₁ ∈ S, ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| :=
          Finset.sum_le_sum (fun F₁ _ => Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            ∑ F₁ ∈ S, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| := Finset.sum_comm
  have habs : |∑ F₁ ∈ S₀, g F₁ + ∑ F₁ ∈ S₁, g F₁ + ∑ F₁ ∈ S₂, g F₁ + ∑ F₁ ∈ S₃, g F₁ +
      ∑ F₁ ∈ S₄, g F₁| ≤
      |∑ F₁ ∈ S₀, g F₁| + |∑ F₁ ∈ S₁, g F₁| + |∑ F₁ ∈ S₂, g F₁| + |∑ F₁ ∈ S₃, g F₁| +
      |∑ F₁ ∈ S₄, g F₁| := by
    linarith [abs_add_le (∑ F₁ ∈ S₀, g F₁ + ∑ F₁ ∈ S₁, g F₁ + ∑ F₁ ∈ S₂, g F₁ +
        ∑ F₁ ∈ S₃, g F₁) (∑ F₁ ∈ S₄, g F₁),
      abs_add_le (∑ F₁ ∈ S₀, g F₁ + ∑ F₁ ∈ S₁, g F₁ + ∑ F₁ ∈ S₂, g F₁) (∑ F₁ ∈ S₃, g F₁),
      abs_add_le (∑ F₁ ∈ S₀, g F₁ + ∑ F₁ ∈ S₁, g F₁) (∑ F₁ ∈ S₂, g F₁),
      abs_add_le (∑ F₁ ∈ S₀, g F₁) (∑ F₁ ∈ S₁, g F₁)]
  have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m) := by positivity
  rw [Char2Chowla.Part16.fullSpaceCorr_even_frobenius m hm h₀]
  rw [abs_mul, abs_of_nonneg hpos]
  have hswap : (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁) =
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, g F₁ := Finset.sum_comm
  rw [hswap, hsplit]
  have hS4 : |∑ F₁ ∈ S₄, g F₁| ≤
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y, |g F₁| := by
    refine (Finset.abs_sum_le_sum_abs g S₄).trans_eq hsum₄
  calc (1 / (2 : ℝ) ^ (2 * m)) *
        |∑ F₁ ∈ S₀, g F₁ + ∑ F₁ ∈ S₁, g F₁ + ∑ F₁ ∈ S₂, g F₁ + ∑ F₁ ∈ S₃, g F₁ +
          ∑ F₁ ∈ S₄, g F₁|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) *
          (|∑ F₁ ∈ S₀, g F₁| + |∑ F₁ ∈ S₁, g F₁| + |∑ F₁ ∈ S₂, g F₁| + |∑ F₁ ∈ S₃, g F₁| +
            |∑ F₁ ∈ S₄, g F₁|) := mul_le_mul_of_nonneg_left habs hpos
    _ ≤ (1 / (2 : ℝ) ^ (2 * m)) *
          ((∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              ∑ F₁ ∈ S₀, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
            + (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              ∑ F₁ ∈ S₁, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
            + (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              ∑ F₁ ∈ S₂, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
            + (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
            + (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
              ∑ F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y, |g F₁|)) :=
        mul_le_mul_of_nonneg_left
          (by linarith [hbnd S₀, hbnd S₁, hbnd S₂, hbnd S₃, hS4]) hpos
    _ = (1 / (2 : ℝ) ^ (2 * m)) *
          (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            ∑ F₁ ∈ S₀, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        + (1 / (2 : ℝ) ^ (2 * m)) *
          (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            ∑ F₁ ∈ S₁, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        + (1 / (2 : ℝ) ^ (2 * m)) *
          (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            ∑ F₁ ∈ S₂, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        + (1 / (2 : ℝ) ^ (2 * m)) *
          (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        + (1 / (2 : ℝ) ^ (2 * m)) *
          (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            ∑ F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y,
              |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
                Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) := by
        dsimp only [S₀, S₁, S₂, S₃, S₄, g]
        ring

/-! ## S2. The capped exponent, the threshold and the asymptotic parameters -/

/-- The capped auxiliary exponent `ε₀ = min (1 / (12 log 4)) (ε / (2 log 4))`.  The first branch
keeps `ε₀ · log 4 ≤ 1 / 12` (so that the Region IV cutoff `h*` stays nonnegative even for huge
`ε`), the second branch keeps `ε₀ · log 4 ≤ ε / 2` (so that `4 ^ (R / 2) ≤ m ^ (ε / 2)`). -/
noncomputable def paramEps0 (ε : ℝ) : ℝ :=
  min (1 / (12 * Real.log 4)) (ε / (2 * Real.log 4))

theorem paramEps0_pos {ε : ℝ} (hε : 0 < ε) : 0 < paramEps0 ε := by
  unfold paramEps0
  have h := one_lt_log_four
  have hpos : 0 < Real.log 4 := by linarith
  refine lt_min ?_ ?_
  · exact div_pos one_pos (by linarith)
  · exact div_pos hε (by linarith)

theorem paramEps0_le_one (ε : ℝ) : paramEps0 ε ≤ 1 := by
  unfold paramEps0
  have h := one_lt_log_four
  refine le_trans (min_le_left _ _) ?_
  rw [div_le_one (by linarith)]
  linarith

theorem paramEps0_mul_log4_le (ε : ℝ) : paramEps0 ε * Real.log 4 ≤ 1 / 12 := by
  unfold paramEps0
  have h := one_lt_log_four
  have hpos : 0 < Real.log 4 := by linarith
  calc min (1 / (12 * Real.log 4)) (ε / (2 * Real.log 4)) * Real.log 4
      ≤ (1 / (12 * Real.log 4)) * Real.log 4 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hpos.le
    _ = 1 / 12 := by field_simp

theorem paramEps0_mul_log4_le_eps (ε : ℝ) : paramEps0 ε * Real.log 4 ≤ ε / 2 := by
  unfold paramEps0
  have h := one_lt_log_four
  have hpos : 0 < Real.log 4 := by linarith
  calc min (1 / (12 * Real.log 4)) (ε / (2 * Real.log 4)) * Real.log 4
      ≤ (ε / (2 * Real.log 4)) * Real.log 4 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
    _ = ε / 2 := by field_simp

/-- The explicit threshold `M₀` beyond which every parameter inequality below holds. -/
noncomputable def paramThreshold (h₀ : (ZMod 2)[X]) (ε : ℝ) : ℕ :=
  max (max (max (max 65536 (4 * h₀.natDegree)) ⌈Real.exp (2 / paramEps0 ε)⌉₊)
      ⌈Real.exp ((2 * (1 - (2 / 3 : ℝ)) / ε) ^ 2)⌉₊)
    ⌈Real.exp (Real.exp ((2 + Real.exp 1 * paramEps0 ε + Real.exp 1) /
      ((49 / 100 : ℝ) * paramEps0 ε)) / paramEps0 ε)⌉₊

theorem le_paramThreshold_65536 (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    65536 ≤ paramThreshold h₀ ε :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem le_paramThreshold_deg (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    4 * h₀.natDegree ≤ paramThreshold h₀ ε :=
  le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem le_paramThreshold_exp (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    ⌈Real.exp (2 / paramEps0 ε)⌉₊ ≤ paramThreshold h₀ ε :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))

theorem le_paramThreshold_exp2 (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    ⌈Real.exp ((2 * (1 - (2 / 3 : ℝ)) / ε) ^ 2)⌉₊ ≤ paramThreshold h₀ ε :=
  le_trans (le_max_right _ _) (le_max_left _ _)

theorem le_paramThreshold_exp3 (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    ⌈Real.exp (Real.exp ((2 + Real.exp 1 * paramEps0 ε + Real.exp 1) /
      ((49 / 100 : ℝ) * paramEps0 ε)) / paramEps0 ε)⌉₊ ≤ paramThreshold h₀ ε :=
  le_max_right _ _

private theorem param_exp_bounds (h₀ : (ZMod 2)[X]) {ε : ℝ} {m : ℕ}
    (hm : paramThreshold h₀ ε ≤ m) :
    65536 ≤ m ∧ 4 * h₀.natDegree ≤ m ∧
      Real.exp (2 / paramEps0 ε) ≤ (m : ℝ) ∧
      Real.exp ((2 * (1 - (2 / 3 : ℝ)) / ε) ^ 2) ≤ (m : ℝ) ∧
      Real.exp (Real.exp ((2 + Real.exp 1 * paramEps0 ε + Real.exp 1) /
        ((49 / 100 : ℝ) * paramEps0 ε)) / paramEps0 ε) ≤ (m : ℝ) := by
  refine ⟨le_trans (le_paramThreshold_65536 h₀ ε) hm,
    le_trans (le_paramThreshold_deg h₀ ε) hm, ?_, ?_, ?_⟩
  · exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_paramThreshold_exp h₀ ε) hm)
  · exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_paramThreshold_exp2 h₀ ε) hm)
  · exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_paramThreshold_exp3 h₀ ε) hm)

/-- **All the asymptotic parameter inequalities.**  With `R = ε₀ log m`, `y = ⌊m / R⌋₊`,
`h* = ⌊((1 − 2/3) log y − R log 4) / log 2⌋₊` and `K = ⌈2 log m / log 2⌉₊`, every hypothesis
needed by the four region bounds holds for `m ≥ paramThreshold h₀ ε`. -/
private theorem param_facts (h₀ : (ZMod 2)[X]) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : paramThreshold h₀ ε ≤ m) {R : ℝ} {y hstar K : ℕ}
    (hR : R = paramEps0 ε * Real.log (m : ℝ))
    (hy : y = ⌊(m : ℝ) / R⌋₊)
    (hhs : hstar = ⌊((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log 2⌋₊)
    (hK : K = ⌈2 * Real.log (m : ℝ) / Real.log 2⌉₊) :
    1 ≤ m ∧ 3 ≤ m ∧ 1 < R ∧ 2 ≤ y ∧ Real.log R ≤ (y : ℝ) ∧
      K ≤ m / 2 ∧ hstar ≤ K ∧ hstar < m ∧ hstar + h₀.natDegree ≤ m / 2 ∧
      2 * K + h₀.natDegree ≤ m ∧ 49 * m ≤ 100 * (m / 2 - K) ∧
      49 * m ≤ 100 * (m - K - hstar) ∧
      0 ≤ ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log 2 ∧
      ((m / (y + 1) : ℕ) : ℝ) ≤ R ∧
      Real.log (m : ℝ) / 2 ≤ Real.log (y : ℝ) ∧ (y : ℝ) ≤ (m : ℝ) ∧ (1 : ℝ) ≤ (m : ℝ) := by
  obtain ⟨hm65536, hmdeg, hmexp, hmexp2, _⟩ := param_exp_bounds h₀ hm
  set ε₀ : ℝ := paramEps0 ε
  have hε₀0 : 0 < ε₀ := paramEps0_pos hε
  have hε₀1 : ε₀ ≤ 1 := paramEps0_le_one ε
  have hlog4 : 1 < Real.log 4 := one_lt_log_four
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlog2pos : 0 < Real.log 2 := by linarith
  have hlog4pos : 0 < Real.log 4 := by linarith
  have hm1 : 1 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmR1
  have hlogmpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hRpos : 0 < R := by rw [hR]; exact mul_pos hε₀0 hlogmpos
  have hR2 : 2 ≤ R := by
    have h1 : 2 / ε₀ ≤ Real.log (m : ℝ) := by
      have h2 := Real.log_le_log (Real.exp_pos _) hmexp
      rwa [Real.log_exp] at h2
    rw [hR]
    have h3 : 2 / ε₀ * ε₀ ≤ Real.log (m : ℝ) * ε₀ := mul_le_mul_of_nonneg_right h1 hε₀0.le
    have h4 : 2 / ε₀ * ε₀ = 2 := div_mul_cancel₀ 2 hε₀0.ne'
    linarith
  have hR1 : 1 < R := by linarith
  have hRle : R ≤ Real.log (m : ℝ) := by
    rw [hR]
    have : ε₀ * Real.log (m : ℝ) ≤ 1 * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right hε₀1 hlogm
    linarith
  set q4 : ℝ := (m : ℝ) ^ (1 / 4 : ℝ)
  have hq4pos : 0 < q4 := Real.rpow_pos_of_pos hmpos _
  have hq4_16 : 16 ≤ q4 := by
    have h1 : (65536 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm65536
    have h2 : (65536 : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
    have h3 : (65536 : ℝ) ^ (1 / 4 : ℝ) = 16 := by
      have : (65536 : ℝ) = (16 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    linarith
  have hq4_sq : q4 ^ 2 = (m : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [q4]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num]
  have hq4_cube : q4 ^ 3 = (m : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp only [q4]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le,
      show (1 / 4 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 4 by norm_num]
  have hm_split : (m : ℝ) = q4 * (m : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp only [q4]
    rw [← Real.rpow_add hmpos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
  have hq34 : 4096 ≤ (m : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← hq4_cube]
    have h1 : (16 : ℝ) ^ 3 ≤ q4 ^ 3 := pow_le_pow_left₀ (by norm_num) hq4_16 3
    have h2 : (16 : ℝ) ^ 3 = 4096 := by norm_num
    linarith
  have hlogm_le : Real.log (m : ℝ) ≤ 4 * q4 := by
    have h1 : Real.log q4 ≤ q4 - 1 := Real.log_le_sub_one_of_pos hq4pos
    have h2 : Real.log q4 = (1 / 4 : ℝ) * Real.log (m : ℝ) := Real.log_rpow hmpos (1 / 4 : ℝ)
    linarith
  have hK_le : (K : ℝ) ≤ 16 * q4 + 1 := by
    have h1 : (K : ℝ) < 2 * Real.log (m : ℝ) / Real.log 2 + 1 := by
      rw [hK]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 * Real.log (m : ℝ) / Real.log 2 ≤ 4 * Real.log (m : ℝ) := by
      rw [div_le_iff₀ hlog2pos]
      have h3 : (4 : ℝ) * Real.log (m : ℝ) * (1 / 2) ≤ 4 * Real.log (m : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (by positivity)
      linarith
    linarith
  have h100K : 100 * K + 100 ≤ m := by
    have h1 : ((100 * K + 100 : ℕ) : ℝ) ≤ (m : ℝ) := by
      push_cast
      have h2 : (100 : ℝ) * (K : ℝ) + 100 ≤ 100 * (16 * q4 + 1) + 100 := by linarith
      have h3 : (100 : ℝ) * (16 * q4 + 1) + 100 ≤ q4 * 4096 := by linarith
      have h4 : q4 * 4096 ≤ (m : ℝ) := by
        rw [hm_split]
        exact mul_le_mul_of_nonneg_left hq34 hq4pos.le
      linarith
    exact_mod_cast h1
  have hKhalf : K ≤ m / 2 := by omega
  have h49a : 49 * m ≤ 100 * (m / 2 - K) := by omega
  have hKdeg : 2 * K + h₀.natDegree ≤ m := by omega
  have h2R : 2 * R ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : 2 * R ≤ 8 * q4 := by linarith
    have h2 : (8 : ℝ) * q4 ≤ q4 ^ 2 := by nlinarith [hq4_16]
    rw [← hq4_sq]
    linarith
  have hm_half : (m : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hmpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  have hm_div : 2 * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) / R := by
    rw [le_div_iff₀ hRpos]
    have h1 : 2 * R * (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right h2R (Real.rpow_nonneg hmpos.le _)
    linarith
  have hsqrt1 : 1 ≤ (m : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hmR1 (by norm_num)
  have hy_ge : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (y : ℝ) := by
    have h1 : (m : ℝ) / R < (y : ℝ) + 1 := by rw [hy]; exact Nat.lt_floor_add_one _
    linarith
  have hy_le_m : (y : ℝ) ≤ (m : ℝ) := by
    have h1 : (y : ℝ) ≤ (m : ℝ) / R := by rw [hy]; exact Nat.floor_le (by positivity)
    have h2 : (m : ℝ) / R ≤ (m : ℝ) := div_le_self hmpos.le (by linarith)
    linarith
  have hy2 : 2 ≤ y := by
    have h1 : (256 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← hq4_sq]
      have h2 : (16 : ℝ) ^ 2 ≤ q4 ^ 2 := pow_le_pow_left₀ (by norm_num) hq4_16 2
      linarith
    have h3 : (2 : ℝ) ≤ (y : ℝ) := by linarith
    exact_mod_cast h3
  have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (by omega : 1 ≤ y)
  have hlogy : Real.log (m : ℝ) / 2 ≤ Real.log (y : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hmpos _) hy_ge
    rw [Real.log_rpow hmpos] at h1
    linarith
  have hlogR_le : Real.log R ≤ (y : ℝ) := by
    have h1 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos hRpos
    linarith
  have hX0 : 0 ≤ ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log 2 := by
    refine div_nonneg ?_ hlog2pos.le
    have h1 : R * Real.log 4 ≤ (1 / 12 : ℝ) * Real.log (m : ℝ) := by
      rw [hR]
      calc paramEps0 ε * Real.log (m : ℝ) * Real.log 4
          = (paramEps0 ε * Real.log 4) * Real.log (m : ℝ) := by ring
        _ ≤ (1 / 12 : ℝ) * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right (paramEps0_mul_log4_le ε) hlogm
    have h2 : (1 / 6 : ℝ) * Real.log (m : ℝ) ≤ (1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) := by
      have h3 : (1 - (2 / 3 : ℝ)) = (1 / 3 : ℝ) := by norm_num
      rw [h3]
      linarith
    linarith
  have hhsK : hstar ≤ K := by
    have h1 : (hstar : ℝ) ≤
        ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log 2 := by
      rw [hhs]; exact Nat.floor_le hX0
    have h2 : ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log 2 ≤
        2 * Real.log (m : ℝ) / Real.log 2 := by
      refine div_le_div_of_nonneg_right ?_ hlog2pos.le
      have h3 : Real.log (y : ℝ) ≤ Real.log (m : ℝ) := Real.log_le_log hypos hy_le_m
      have h4 : 0 ≤ R * Real.log 4 := by positivity
      linarith
    have h3 : 2 * Real.log (m : ℝ) / Real.log 2 ≤ (K : ℝ) := by
      rw [hK]; exact Nat.le_ceil _
    have h4 : (hstar : ℝ) ≤ (K : ℝ) := le_trans h1 (le_trans h2 h3)
    exact_mod_cast h4
  have hhsm : hstar < m := by omega
  have hhsdeg : hstar + h₀.natDegree ≤ m / 2 := by omega
  have h49b : 49 * m ≤ 100 * (m - K - hstar) := by omega
  have hdiv : ((m / (y + 1) : ℕ) : ℝ) ≤ R := by
    have h1 : (m : ℝ) / R < (y : ℝ) + 1 := by rw [hy]; exact Nat.lt_floor_add_one _
    have h2 : (m : ℝ) < R * ((y : ℝ) + 1) := by linarith [(div_lt_iff₀ hRpos).mp h1]
    have h3 : (m : ℝ) / ((y : ℝ) + 1) ≤ R := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h4 : ((m / (y + 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((y + 1 : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_add, Nat.cast_one] at h4
    linarith
  exact ⟨hm1, hm3, hR1, hy2, hlogR_le, hKhalf, hhsK, hhsm, hhsdeg, hKdeg, h49a, h49b, hX0,
    hdiv, hlogy, hy_le_m, hmR1⟩

/-! ## S3. The unconditional full-space Theorem 1.1 -/

/-- `(1 / 2 ^ (2m)) · 2 ^ m = 2 ^ (−m)`. -/
theorem inv_two_pow_mul (m : ℕ) :
    (1 / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
  have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
  calc (1 / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ m
      = (1 / ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) * (2 : ℝ) ^ m := by rw [two_mul, pow_add]
    _ = ((2 : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m := by rw [one_div, mul_inv]
    _ = ((2 : ℝ) ^ m)⁻¹ * (((2 : ℝ) ^ m)⁻¹ * (2 : ℝ) ^ m) := by rw [mul_assoc]
    _ = ((2 : ℝ) ^ m)⁻¹ := by rw [inv_mul_cancel₀ hne, mul_one]
    _ = (2 : ℝ) ^ (-(m : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Theorem 1.1, unconditional, over `(ZMod 2)[X]`.**

For every nonzero `h₀ ∈ (ZMod 2)[X]` and every `ε > 0` there are `C > 0` and `M₀` such that
`|fullSpaceCorr (2m) h₀| ≤ C · m ^ (−1/6 + ε)` for all `m ≥ M₀`.  The constant `C` depends only
on `h₀.natDegree`; no `hcos`, no `CRTFactorization` and no `Sieve` hypothesis is assumed. -/
theorem theorem_1_1_full_space_even_zmod2_unconditional
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤ C * (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) := by
  set ε₀ : ℝ := paramEps0 ε with hε₀
  set C₁ : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ with hC₁
  set D : ℝ := (2 : ℝ) ^ ((1 / 2 : ℝ)) * (2 : ℝ) ^ ((1 - (2 / 3 : ℝ)) / 2) with hD
  set K_IV : ℝ := C₁ * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
    (C₁ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹) with hK_IV
  set K_main : ℝ := (2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) with hK_main
  set C : ℝ := 3 + C₁ ^ 2 * D + K_IV * (K_main * D + 1) with hC
  have hbase : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have hbase2 : 0 < 1 - (2 : ℝ) ^ (-(2 : ℝ)) := by
    have hlt : (2 : ℝ) ^ (-(2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_two]
      norm_num
    linarith
  have hCpos : 0 < C := by
    dsimp only [C, K_IV, K_main, C₁, D]
    positivity
  refine ⟨C, paramThreshold h₀ ε, hCpos, ?_⟩
  intro m hm
  obtain ⟨hm65536, hmdeg, hmexp0, hmexp2, hmexp3⟩ := param_exp_bounds h₀ hm
  set R : ℝ := ε₀ * Real.log (m : ℝ) with hR
  set y : ℕ := ⌊(m : ℝ) / R⌋₊ with hy
  set hstar : ℕ := ⌊((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) /
    Real.log 2⌋₊ with hhs
  set K : ℕ := ⌈2 * Real.log (m : ℝ) / Real.log 2⌉₊ with hK
  set α : ℝ := Real.log R / (y : ℝ) with hα
  set M : ℝ := (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) with hM
  obtain ⟨hm1, hm3, hR1_, hy2_, hlogR_le_, hKhalf_, hhsK_, hhsm_, hhsdeg_, hKdeg_, h49a_,
    h49b_, hX0_, hdiv_, hlogy_, hy_le_m_, hmR1⟩ := param_facts h₀ hε hm rfl rfl rfl rfl
  have hR1 : 1 < R := hR1_
  have hy2 : 2 ≤ y := hy2_
  have hlogR_le : Real.log R ≤ (y : ℝ) := hlogR_le_
  have hKhalf : K ≤ m / 2 := hKhalf_
  have hhsK : hstar ≤ K := hhsK_
  have hhsm : hstar < m := hhsm_
  have hhsdeg : hstar + h₀.natDegree ≤ m / 2 := hhsdeg_
  have hKdeg : 2 * K + h₀.natDegree ≤ m := hKdeg_
  have h49a : 49 * m ≤ 100 * (m / 2 - K) := h49a_
  have h49b : 49 * m ≤ 100 * (m - K - hstar) := h49b_
  have hX0 : 0 ≤ ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log 2 := hX0_
  have hdiv : ((m / (y + 1) : ℕ) : ℝ) ≤ R := hdiv_
  have hlogy : Real.log (m : ℝ) / 2 ≤ Real.log (y : ℝ) := hlogy_
  have hy_le_m : (y : ℝ) ≤ (m : ℝ) := hy_le_m_
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hRpos : 0 < R := by linarith
  have hypos : (0 : ℝ) < (y : ℝ) := by
    have h : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hy2
    linarith
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmR1
  have hlog2pos : 0 < Real.log 2 := by linarith [half_lt_log_two]
  have hα0 : 0 < α := div_pos (Real.log_pos hR1) hypos
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hypos]
    exact hlogR_le
  have hmexp1 : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : (65536 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm65536
    linarith
  -- the exponent balancing of Part 14
  have hbal : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ D * M ∧
      (2 : ℝ) ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R * (y : ℝ) ^ (-(1 - (2 / 3 : ℝ))) ≤ D * M := by
    have hcut : max 16 (max (Real.exp (1 / ε₀)) (Real.exp ((2 * (1 - (2 / 3 : ℝ)) / ε) ^ 2))) ≤
        (m : ℝ) := by
      refine max_le (by exact_mod_cast (by omega : 16 ≤ m)) (max_le ?_ ?_)
      · have h1 : Real.exp (1 / ε₀) ≤ Real.exp (2 / ε₀) :=
          Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by norm_num) (paramEps0_pos hε).le)
        exact h1.trans hmexp0
      · exact hmexp2
    have hb := (Char2Chowla.Part14.theorem_1_1_exponent_balancing_asymptotic
      (c := (2 / 3 : ℝ)) (q := 2) ⟨by norm_num, by norm_num⟩ hε (paramEps0_pos hε)
      (paramEps0_le_one ε) (by linarith [paramEps0_mul_log4_le_eps ε])
      (by norm_num : (1 : ℝ) < 2)).2.2.2.2 (m : ℝ) R y hstar hcut rfl rfl rfl hX0
    have hexp : (-(1 - (2 / 3 : ℝ)) / 2 + ε) = (-(1 / 6 : ℝ) + ε) := by norm_num
    refine ⟨?_, ?_⟩
    · have h1 := hb.2.2.1
      rw [hexp] at h1
      exact h1
    · have h1 := hb.2.2.2
      rw [hexp] at h1
      exact h1
  -- Region 0: the pure-square tail
  have hT0 : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 = 0),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ M := by
    set S₀ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
      Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 = 0) with hS₀
    have hcard : S₀.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      rw [Finset.mem_filter] at ha hb
      exact Subtype.ext (ha.2.trans hb.2.symm)
    have hterm : ∀ F₀ : Char2Chowla.Part16.MonicDeg m,
        (∑ F₁ ∈ S₀, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤ (S₀.card : ℝ) := by
      intro F₀
      calc (∑ F₁ ∈ S₀, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
          ≤ ∑ _F₁ ∈ S₀, (1 : ℝ) :=
            Finset.sum_le_sum (fun F₁ _ => Char2Chowla.Part17a.abs_boxTerm_le_one m h₀ F₀ F₁)
        _ = (S₀.card : ℝ) := by rw [Finset.sum_const (1 : ℝ), nsmul_eq_mul, mul_one]
    have hsum : (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ S₀, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤ (2 : ℝ) ^ m := by
      calc (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            ∑ F₁ ∈ S₀, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
          ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (S₀.card : ℝ) :=
            Finset.sum_le_sum (fun F₀ _ => hterm F₀)
        _ = (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).card • (S₀.card : ℝ) :=
            Finset.sum_const (S₀.card : ℝ)
        _ = (Fintype.card (Char2Chowla.Part16.MonicDeg m) : ℝ) * (S₀.card : ℝ) := by
            rw [Finset.card_univ, nsmul_eq_mul]
        _ = (2 : ℝ) ^ m * (S₀.card : ℝ) := by
            rw [Char2Chowla.Part16.card_monic_deg_zmod2]
            push_cast
            rfl
        _ ≤ (2 : ℝ) ^ m * 1 :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)
        _ = (2 : ℝ) ^ m := mul_one _
    have hkey : (1 / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) :=
      inv_two_pow_mul m
    have h2 : (2 : ℝ) ^ (-(m : ℝ)) ≤ M := by
      have hKm : (K : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_trans hKhalf (Nat.div_le_self m 2)
      have ha : (2 : ℝ) ^ (-(m : ℝ)) ≤ (2 : ℝ) ^ (-(K : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hb : (2 : ℝ) ^ (-(K : ℝ)) ≤ (m : ℝ) ^ (-(2 : ℝ)) := by
        rw [hK]
        exact Char2Chowla.Part16.region_I_weight_bound (q := 2) (m := (m : ℝ)) (by norm_num) hmpos
      have hc : (m : ℝ) ^ (-(2 : ℝ)) ≤ M :=
        Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
      exact ha.trans (hb.trans hc)
    calc (1 / (2 : ℝ) ^ (2 * m)) *
          ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            ∑ F₁ ∈ S₀, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
        ≤ (1 / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (2 : ℝ) ^ (-(m : ℝ)) := hkey
      _ ≤ M := h2
  -- Region I
  have hTI : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ M := by
    have h1 := Char2Chowla.Part17a.region_I_real_bound h₀ (m := m) (K := K) hm1
      (by omega : K ≤ m)
    have h2 : (2 : ℝ) ^ (-(K : ℝ)) ≤ (m : ℝ) ^ (-(2 : ℝ)) := by
      rw [hK]
      exact Char2Chowla.Part16.region_I_weight_bound (q := 2) (m := (m : ℝ)) (by norm_num) hmpos
    have h3 : (m : ℝ) ^ (-(2 : ℝ)) ≤ M :=
      Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
    exact h1.trans (h2.trans h3)
  -- Region II
  have hTII : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
              hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ C₁ ^ 2 * D * M := by
    have h1 := Char2Chowla.Part17a.region_II_real_bound h₀ (m := m) (K := K) (hstar := hstar)
      hhsm
    have hC₁sq : 0 ≤ C₁ ^ 2 := pow_nonneg (inv_nonneg.mpr hbase.le) 2
    have h2 : C₁ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ C₁ ^ 2 * D * M := by
      calc C₁ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2)
          ≤ C₁ ^ 2 * (D * M) := mul_le_mul_of_nonneg_left hbal.1 hC₁sq
        _ = C₁ ^ 2 * D * M := by ring
    exact h1.trans h2
  -- Region III
  have hTIII : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
              (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
              m / 2 - (m - F₁.1.natDegree) <
                (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ M := by
    have h1 := Char2Chowla.Part17g.region_III_real_bound_cutoff_R h₀ m K hstar (R := R) (y := y)
      hm3 hR1 rfl hy2 hlogR_le h49a
    have h2 := Char2Chowla.Part16.region_III_tail_bound (q := 2) (ε₀ := ε₀) (m := (m : ℝ))
      (by norm_num) (paramEps0_pos hε) hmexp1 hmexp3
    have h3 : (m : ℝ)⁻¹ ≤ M := by
      rw [← Real.rpow_neg_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
    refine h1.trans ?_
    have h4 : Real.exp (Real.exp 1) * (m : ℝ) *
        Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) ≤ (m : ℝ)⁻¹ := by
      rw [hR]
      exact h2
    exact h4.trans h3
  -- Region IV
  have hTIV : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ K_IV * (K_main * D + 1) * M := by
    set Main : ℝ := (2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
      (y : ℝ) ^ (-(1 - (2 / 3 : ℝ))) with hMain
    set Tail₀ : ℝ := Real.exp (Real.exp 1) * (y : ℝ) *
      Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
      with hTail₀
    have h1 := Char2Chowla.Part17g.region_IV_real_bound h₀ hh₀ (m := m) (K := K)
      (hstar := hstar) (y := y) hm1 hy2 hKhalf hhsdeg
      (fun F₁ hF₀ _ _ _ _ =>
        Char2Chowla.Part17f.exists_double_frob_crt_factorization hF₀ (by omega)
          (Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₀) (by omega))
      hα0 hα1
    have h1' : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          ∑ F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y,
            |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
        K_IV * ((4 : ℝ) ^ (m / (y + 1)) * (2 : ℝ) ^ ((hstar : ℝ) / 2) *
          (Main + Tail₀)) := by
      refine h1.trans_eq ?_
      dsimp only [K_IV, C₁, Main, Tail₀]
      ring
    have h4 : (4 : ℝ) ^ (m / (y + 1)) ≤ (4 : ℝ) ^ R := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
    have hMainnn : 0 ≤ Main := by
      dsimp only [Main]
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hbase.le _))
        (Real.rpow_nonneg (by positivity) _)
    have hA : (4 : ℝ) ^ (m / (y + 1)) * (2 : ℝ) ^ ((hstar : ℝ) / 2) * Main ≤
        K_main * D * M := by
      have hB : Main = K_main * (y : ℝ) ^ (-(1 - (2 / 3 : ℝ))) := by
        dsimp only [Main, K_main]
      have hKmnn : 0 ≤ K_main := by
        dsimp only [K_main]
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hbase.le _)
      calc (4 : ℝ) ^ (m / (y + 1)) * (2 : ℝ) ^ ((hstar : ℝ) / 2) * Main
          = (4 : ℝ) ^ (m / (y + 1)) * ((2 : ℝ) ^ ((hstar : ℝ) / 2) * Main) := by ring
        _ ≤ (4 : ℝ) ^ R * ((2 : ℝ) ^ ((hstar : ℝ) / 2) * Main) :=
            mul_le_mul_of_nonneg_right h4
              (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hMainnn)
        _ = (4 : ℝ) ^ R * (2 : ℝ) ^ ((hstar : ℝ) / 2) * Main := by ring
        _ = K_main * ((2 : ℝ) ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))) := by rw [hB]; ring
        _ ≤ K_main * (D * M) := mul_le_mul_of_nonneg_left hbal.2 hKmnn
        _ = K_main * D * M := by ring
    have hTail : Tail₀ ≤ (m : ℝ)⁻¹ := by
      dsimp only [Tail₀]
      have hlogRpos : 0 < Real.log R := Real.log_pos hR1
      have hαy : α * (y : ℝ) = Real.log R := div_mul_cancel₀ (Real.log R) hypos.ne'
      have hRy : R * (y : ℝ) ≤ (m : ℝ) := by
        have h1' : (y : ℝ) ≤ (m : ℝ) / R := by rw [hy]; exact Nat.floor_le (by positivity)
        have h2' := (le_div_iff₀ hRpos).mp h1'
        linarith
      have hα_ge : R * Real.log R / (m : ℝ) ≤ α := by
        dsimp only [α]
        rw [div_le_div_iff₀ hmpos hypos]
        have h2' : Real.log R * (R * (y : ℝ)) ≤ Real.log R * (m : ℝ) :=
          mul_le_mul_of_nonneg_left hRy hlogRpos.le
        linarith
      have hX : (49 / 100 : ℝ) * (m : ℝ) ≤ ((m - K - hstar : ℕ) : ℝ) := by
        have hcast : ((49 * m : ℕ) : ℝ) ≤ ((100 * (m - K - hstar) : ℕ) : ℝ) := by
          exact_mod_cast h49b
        push_cast at hcast
        linarith
      have hαX : (49 / 100 : ℝ) * R * Real.log R ≤ α * ((m - K - hstar : ℕ) : ℝ) := by
        have h2' : R * Real.log R / (m : ℝ) * ((m - K - hstar : ℕ) : ℝ) ≤
            α * ((m - K - hstar : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hα_ge (by positivity)
        have h3' : (49 / 100 : ℝ) * R * Real.log R ≤
            R * Real.log R / (m : ℝ) * ((m - K - hstar : ℕ) : ℝ) := by
          have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
          calc (49 / 100 : ℝ) * R * Real.log R
              = (49 / 100 : ℝ) * R * Real.log R * ((m : ℝ) * (m : ℝ)⁻¹) := by
                  rw [mul_inv_cancel₀ hmne, mul_one]
            _ = (R * Real.log R / (m : ℝ)) * ((49 / 100 : ℝ) * (m : ℝ)) := by
                  rw [div_eq_mul_inv]; ring
            _ ≤ (R * Real.log R / (m : ℝ)) * ((m - K - hstar : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_left hX (by positivity)
        exact h3'.trans h2'
      have hexp' : Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) +
            Real.exp 1 * Real.exp (α * (y : ℝ))) ≤
          Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) := by
        rw [hαy, Real.exp_log hRpos]
        exact Real.exp_le_exp.mpr (by linarith)
      have hfin := Char2Chowla.Part16.region_III_tail_bound (q := 2) (ε₀ := ε₀) (m := (m : ℝ))
        (by norm_num) (paramEps0_pos hε) hmexp1 hmexp3
      calc Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
          ≤ Real.exp (Real.exp 1) * (m : ℝ) *
            Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hy_le_m (by positivity)) (by positivity)
        _ ≤ Real.exp (Real.exp 1) * (m : ℝ) *
            Real.exp (-(49 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) :=
            mul_le_mul_of_nonneg_left hexp' (by positivity)
        _ = Real.exp (Real.exp 1) * (m : ℝ) *
            Real.exp (-(49 / 100 : ℝ) * (ε₀ * Real.log (m : ℝ)) *
              Real.log (ε₀ * Real.log (m : ℝ)) + Real.exp 1 * (ε₀ * Real.log (m : ℝ))) := by
            rw [hR]
        _ ≤ (m : ℝ)⁻¹ := hfin
    have hKey : (2 : ℝ) ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R ≤
        (m : ℝ) ^ (1 / 6 : ℝ) * (m : ℝ) ^ (ε / 2) := by
      have ha : (hstar : ℝ) * Real.log 2 ≤
          (1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4 := by
        have h1' : (hstar : ℝ) ≤
            ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log 2 := by
          rw [hhs]; exact Nat.floor_le hX0
        have h2' := mul_le_mul_of_nonneg_right h1' hlog2pos.le
        have h3' : ((1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4) / Real.log 2 *
            Real.log 2 = (1 - (2 / 3 : ℝ)) * Real.log (y : ℝ) - R * Real.log 4 :=
          div_mul_cancel₀ _ hlog2pos.ne'
        linarith
      have hb1 : (2 : ℝ) ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ (R / 2) ≤ (y : ℝ) ^ (1 / 6 : ℝ) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
          Real.rpow_def_of_pos hypos, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith
      have hb2 : (y : ℝ) ^ (1 / 6 : ℝ) ≤ (m : ℝ) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow hypos.le hy_le_m (by norm_num)
      have hc1 : (4 : ℝ) ^ (R / 2) ≤ (m : ℝ) ^ (ε / 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hmpos]
        refine Real.exp_le_exp.mpr ?_
        rw [hR]
        have h1' : Real.log 4 * ((ε₀ * Real.log (m : ℝ)) / 2) =
            (ε₀ * Real.log 4) * Real.log (m : ℝ) / 2 := by ring
        have h2' : Real.log (m : ℝ) * (ε / 2) = ε * Real.log (m : ℝ) / 2 := by ring
        rw [h1', h2']
        have h3' : ε₀ * Real.log 4 * Real.log (m : ℝ) ≤ ε * Real.log (m : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [paramEps0_mul_log4_le_eps ε]) hlogm
        linarith
      have hd : (4 : ℝ) ^ (R / 2) * (4 : ℝ) ^ (R / 2) = (4 : ℝ) ^ R := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4), show R / 2 + R / 2 = R by ring]
      calc (2 : ℝ) ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R
          = ((2 : ℝ) ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ (R / 2)) * (4 : ℝ) ^ (R / 2) := by
              rw [← hd]; ring
        _ ≤ (m : ℝ) ^ (1 / 6 : ℝ) * (m : ℝ) ^ (ε / 2) :=
            mul_le_mul (hb1.trans hb2) hc1 (by positivity) (by positivity)
    have hB : (4 : ℝ) ^ (m / (y + 1)) * (2 : ℝ) ^ ((hstar : ℝ) / 2) * Tail₀ ≤ M := by
      calc (4 : ℝ) ^ (m / (y + 1)) * (2 : ℝ) ^ ((hstar : ℝ) / 2) * Tail₀
          = (4 : ℝ) ^ (m / (y + 1)) * ((2 : ℝ) ^ ((hstar : ℝ) / 2) * Tail₀) := by ring
        _ ≤ (4 : ℝ) ^ (m / (y + 1)) * ((2 : ℝ) ^ ((hstar : ℝ) / 2) * (m : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hTail (Real.rpow_nonneg (by norm_num) _)) (by positivity)
        _ ≤ (4 : ℝ) ^ R * ((2 : ℝ) ^ ((hstar : ℝ) / 2) * (m : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right h4 (by positivity)
        _ = ((2 : ℝ) ^ ((hstar : ℝ) / 2) * (4 : ℝ) ^ R) * (m : ℝ)⁻¹ := by ring
        _ ≤ ((m : ℝ) ^ (1 / 6 : ℝ) * (m : ℝ) ^ (ε / 2)) * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hKey (by positivity)
        _ = (m : ℝ) ^ ((1 / 6 : ℝ) + ε / 2 + (-1 : ℝ)) := by
            rw [← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hmpos, ← Real.rpow_add hmpos]
        _ ≤ M := Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
    refine h1'.trans ?_
    have hKIVnn : 0 ≤ K_IV := by
      dsimp only [K_IV, C₁]
      exact mul_nonneg
        (mul_nonneg (inv_nonneg.mpr hbase.le) (Real.rpow_nonneg (by norm_num) _))
        (mul_nonneg (inv_nonneg.mpr hbase.le) (inv_nonneg.mpr hbase2.le))
    calc K_IV * ((4 : ℝ) ^ (m / (y + 1)) * (2 : ℝ) ^ ((hstar : ℝ) / 2) *
            (Main + Tail₀))
        = K_IV * ((4 : ℝ) ^ (m / (y + 1)) * (2 : ℝ) ^ ((hstar : ℝ) / 2) * Main +
            (4 : ℝ) ^ (m / (y + 1)) * (2 : ℝ) ^ ((hstar : ℝ) / 2) * Tail₀) := by ring
      _ ≤ K_IV * (K_main * D * M + M) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) hKIVnn
      _ = K_IV * (K_main * D + 1) * M := by ring
  -- assemble the five regions
  refine (four_region_full_space_even_decomposition h₀ (m := m) (K := K) (hstar := hstar)
    (y := y) hm1 hKhalf).trans ?_
  have hsum :
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 = 0),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
                hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
              F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
                (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
                m / 2 - (m - F₁.1.natDegree) <
                  (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          ∑ F₁ ∈ Char2Chowla.Part17g.regionIVStratum m k h y,
            |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
      M + M + C₁ ^ 2 * D * M + M + K_IV * (K_main * D + 1) * M :=
    add_le_add (add_le_add (add_le_add (add_le_add hT0 hTI) hTII) hTIII) hTIV
  exact hsum.trans_eq (by dsimp only [C]; ring)

open Classical in
/-- **Theorem 1.1 in the degree variable `n = 2m`.**  The same unconditional bound, rewritten as
`|fullSpaceCorr (2m) h₀| ≤ C · n ^ (−1/6 + ε)` for all `n = 2m ≥ N₀`. -/
theorem theorem_1_1_full_space_even_deg_zmod2_unconditional
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ m : ℕ, N₀ ≤ 2 * m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤
        C * ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε) := by
  obtain ⟨C, M₀, hC, hM⟩ := theorem_1_1_full_space_even_zmod2_unconditional h₀ hh₀ hε
  refine ⟨C * (2 : ℝ) ^ (1 / 6 : ℝ), 2 * M₀, mul_pos hC (by positivity), ?_⟩
  intro m hm
  have hm' : M₀ ≤ m := by omega
  have h1 := hM m hm'
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have h2 : (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) ≤
      (2 : ℝ) ^ (1 / 6 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε) := by
    by_cases hs : (-(1 / 6 : ℝ) + ε) ≤ 0
    · have h3 : (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) =
          (2 : ℝ) ^ (-(-(1 / 6 : ℝ) + ε)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε) := by
        rw [hcast, Real.mul_rpow (by norm_num) hmnn]
        have hne : (2 : ℝ) ^ (-(1 / 6 : ℝ) + ε) ≠ 0 := by positivity
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have h5 : (2 : ℝ) ^ (-(-(1 / 6 : ℝ) + ε)) ≤ (2 : ℝ) ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [h3]
      exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (by positivity) _)
    · have h5 : (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) ≤ ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε) :=
        Real.rpow_le_rpow hmnn (by rw [hcast]; linarith) (by linarith)
      have h6 : 1 ≤ (2 : ℝ) ^ (1 / 6 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      calc (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) ≤ ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε) := h5
        _ = 1 * ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε) := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ (1 / 6 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε) :=
            mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg (by positivity) _)
  calc |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀|
      ≤ C * (m : ℝ) ^ (-(1 / 6 : ℝ) + ε) := h1
    _ ≤ C * ((2 : ℝ) ^ (1 / 6 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left h2 hC.le
    _ = C * (2 : ℝ) ^ (1 / 6 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 6 : ℝ) + ε) := by ring

end Char2Chowla.Part17h
