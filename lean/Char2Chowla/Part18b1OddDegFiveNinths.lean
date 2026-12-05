/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 18b1: the odd-degree local Walsh mean `c = 5/9`

`Part17b` proves the unconditional local bound `E[g_P] ≤ 2/3`.  `Part18b` isolated the
exact moment reduction that any proof of the sharp local mean `c = 5/9` must pass through,
and proved it is *sharp* for the second-moment method.

This module discharges the three **fully elementary** obligations left open by `Part18b`
for the case `Odd P.natDegree`:

* **(O1)** the bridge `∑_{u,v} |W(u,v)| = q · ∑_{b,c} φ(N_b(c), N_b(c+ξ))` between the
  2D Walsh transform of `Part2.exact_2d_walsh_master_identity` and the `(b, c)` root-count
  defect of `prop:exact-walsh-mean`, through the explicit `2`-to-`1` map `(u,v) ↦ (b,c)`;
* **(O2)** the exact pair-parametrization moments `S₂₀ = q(q−1)` and `S₂₁ = (q−1)(q−2)`,
  valid for **every** `f ≥ 1`;
* **(O3)** the elementary odd-`f` fourth-moment bound `S₂₂ ≥ q² − 6q`.

Combining the three with `sum_phi_le_five_ninths_lines` gives the unconditional odd-degree
local bound `E[g_P] ≤ 5/9`, i.e.
`∑_{u,t} |localWalsh P χ u t| ≤ (5/9) · 2 ^ (3 * P.natDegree)`.

Sections §1–§2 reproduce (verbatim, up to the namespace) the verified interface of
`Part18b`; §3–§7 are new.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Char2Chowla.Part18b1

open Finset

/-! ## S1. The `{0,1,3}²` moment identity and the correction table -/

/-- The defect functional `φ(n₁,n₂) = 2 [n₁ = n₂ = 0] + [n₁ + n₂ = 1]`.  In the application
`n₁ = N_b(c)`, `n₂ = N_b(c+ξ)` and `∑_{b,c} φ(n₁,n₂) = 2A + B = q² · E[g_P]`. -/
def phi (n1 n2 : ℤ) : ℤ :=
  (if n1 = 0 ∧ n2 = 0 then 2 else 0) + (if n1 + n2 = 1 then 1 else 0)

/-- The falling factorial `(n)₂ = n (n − 1)`, the number of ordered pairs of distinct roots. -/
def fall2Z (n : ℤ) : ℤ := n * (n - 1)

/-- The `54`-scaled moment polynomial of `prop:exact-walsh-mean`, with the divisions by `6`
and `9` cleared. -/
def phiTilde54 (n1 n2 : ℤ) : ℤ :=
  108 - 54 * (n1 + n2) +
    9 * (fall2Z n1 + fall2Z n2 + fall2Z n1 * n2 + n1 * fall2Z n2) -
    6 * fall2Z n1 * fall2Z n2

/-- The correction `54 φ − φ̃₅₄`.  It vanishes on `{0,1,3}²` and is supported on the two lines
where one of the two root counts equals `2`. -/
def corr54 (n1 n2 : ℤ) : ℤ := 54 * phi n1 n2 - phiTilde54 n1 n2

/-- **The `{0,1,3}²` moment identity.**  For `n₁, n₂ ∈ {0,1,3}`,
`54 φ(n₁,n₂) = 108 − 54(n₁+n₂) + 9((n₁)₂ + (n₂)₂ + (n₁)₂ n₂ + n₁ (n₂)₂) − 6 (n₁)₂ (n₂)₂`. -/
theorem phi54_eq_phiTilde54 {n1 n2 : ℤ}
    (h1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 3) (h2 : n2 = 0 ∨ n2 = 1 ∨ n2 = 3) :
    54 * phi n1 n2 = phiTilde54 n1 n2 := by
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> decide

/-- The correction vanishes on `{0,1,3}²`. -/
theorem corr54_eq_zero {n1 n2 : ℤ}
    (h1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 3) (h2 : n2 = 0 ∨ n2 = 1 ∨ n2 = 3) :
    corr54 n1 n2 = 0 := by
  unfold corr54
  rw [phi54_eq_phiTilde54 h1 h2]
  ring

/-- **The correction table on `{0,1,2,3}²`.** -/
theorem corr54_table {n1 n2 : ℤ}
    (h1 : n1 = 0 ∨ n1 = 1 ∨ n1 = 2 ∨ n1 = 3) (h2 : n2 = 0 ∨ n2 = 1 ∨ n2 = 2 ∨ n2 = 3) :
    corr54 n1 n2 =
      (if n1 = 0 ∧ n2 = 2 then (-18 : ℤ) else 0) +
      (if n1 = 1 ∧ n2 = 2 then (18 : ℤ) else 0) +
      (if n1 = 2 ∧ n2 = 0 then (-18 : ℤ) else 0) +
      (if n1 = 2 ∧ n2 = 1 then (18 : ℤ) else 0) +
      (if n1 = 2 ∧ n2 = 2 then (24 : ℤ) else 0) := by
  rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> decide

/-! ## S2. The exact moment reduction -/

/-- A constant double sum over a finite type. -/
theorem sum_const_int {E : Type*} [Fintype E] (a : ℤ) :
    (∑ _b : E, ∑ _c : E, a) = (Fintype.card E : ℤ) ^ 2 * a := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The exact moment reduction.** -/
theorem sum_phi54_eq_moments {E : Type*} [Fintype E] (N : E → E → ℤ) (σ : E → E) :
    54 * (∑ b : E, ∑ c : E, phi (N b c) (N b (σ c))) =
      108 * (Fintype.card E : ℤ) ^ 2
        - 54 * (∑ b : E, ∑ c : E, N b c)
        - 54 * (∑ b : E, ∑ c : E, N b (σ c))
        + 9 * (∑ b : E, ∑ c : E, fall2Z (N b c))
        + 9 * (∑ b : E, ∑ c : E, fall2Z (N b (σ c)))
        + 9 * (∑ b : E, ∑ c : E, fall2Z (N b c) * N b (σ c))
        + 9 * (∑ b : E, ∑ c : E, N b c * fall2Z (N b (σ c)))
        - 6 * (∑ b : E, ∑ c : E, fall2Z (N b c) * fall2Z (N b (σ c)))
        + (∑ b : E, ∑ c : E, corr54 (N b c) (N b (σ c))) := by
  have hring : ∀ b c : E, 54 * phi (N b c) (N b (σ c)) =
      108 - 54 * N b c - 54 * N b (σ c) + 9 * fall2Z (N b c) + 9 * fall2Z (N b (σ c))
        + 9 * (fall2Z (N b c) * N b (σ c)) + 9 * (N b c * fall2Z (N b (σ c)))
        - 6 * (fall2Z (N b c) * fall2Z (N b (σ c))) + corr54 (N b c) (N b (σ c)) := by
    intro b c
    unfold corr54 phiTilde54
    ring
  calc 54 * (∑ b : E, ∑ c : E, phi (N b c) (N b (σ c)))
      = ∑ b : E, ∑ c : E, 54 * phi (N b c) (N b (σ c)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
    _ = ∑ b : E, ∑ c : E,
          (108 - 54 * N b c - 54 * N b (σ c) + 9 * fall2Z (N b c) + 9 * fall2Z (N b (σ c))
            + 9 * (fall2Z (N b c) * N b (σ c)) + 9 * (N b c * fall2Z (N b (σ c)))
            - 6 * (fall2Z (N b c) * fall2Z (N b (σ c))) + corr54 (N b c) (N b (σ c))) := by
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => hring b c))
    _ = 108 * (Fintype.card E : ℤ) ^ 2
          - 54 * (∑ b : E, ∑ c : E, N b c)
          - 54 * (∑ b : E, ∑ c : E, N b (σ c))
          + 9 * (∑ b : E, ∑ c : E, fall2Z (N b c))
          + 9 * (∑ b : E, ∑ c : E, fall2Z (N b (σ c)))
          + 9 * (∑ b : E, ∑ c : E, fall2Z (N b c) * N b (σ c))
          + 9 * (∑ b : E, ∑ c : E, N b c * fall2Z (N b (σ c)))
          - 6 * (∑ b : E, ∑ c : E, fall2Z (N b c) * fall2Z (N b (σ c)))
          + (∑ b : E, ∑ c : E, corr54 (N b c) (N b (σ c))) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [sum_const_int]
          ring

/-- **The moment reduction when `N ∈ {0,1,3}` everywhere.** -/
theorem sum_phi54_eq_moments_of_013 {E : Type*} [Fintype E]
    (N : E → E → ℤ) (σ : E → E) (hσ : Function.Involutive σ)
    (hN : ∀ b c, N b c = 0 ∨ N b c = 1 ∨ N b c = 3)
    (hsum : ∀ b, ∑ c : E, N b c = Fintype.card E) :
    54 * (∑ b : E, ∑ c : E, phi (N b c) (N b (σ c))) =
      18 * (∑ b : E, ∑ c : E, fall2Z (N b c))
        + 18 * (∑ b : E, ∑ c : E, fall2Z (N b c) * N b (σ c))
        - 6 * (∑ b : E, ∑ c : E, fall2Z (N b c) * fall2Z (N b (σ c))) := by
  have hSig1 : (∑ b : E, ∑ c : E, N b c) = (Fintype.card E : ℤ) ^ 2 := by
    simp_rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hSig2 : (∑ b : E, ∑ c : E, N b (σ c)) = ∑ b : E, ∑ c : E, N b c := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact Fintype.sum_equiv hσ.toPerm (fun c => N b (σ c)) (fun c => N b c) (fun _ => rfl)
  have hS20' : (∑ b : E, ∑ c : E, fall2Z (N b (σ c))) = ∑ b : E, ∑ c : E, fall2Z (N b c) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact Fintype.sum_equiv hσ.toPerm (fun c => fall2Z (N b (σ c))) (fun c => fall2Z (N b c))
      (fun _ => rfl)
  have hS21' : (∑ b : E, ∑ c : E, N b c * fall2Z (N b (σ c))) =
      ∑ b : E, ∑ c : E, fall2Z (N b c) * N b (σ c) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact Fintype.sum_equiv hσ.toPerm (fun c => N b c * fall2Z (N b (σ c)))
      (fun c => fall2Z (N b c) * N b (σ c)) (fun c => by
        change N b c * fall2Z (N b (σ c)) = fall2Z (N b (σ c)) * N b (σ (σ c))
        rw [hσ c]
        ring)
  have hcorr : (∑ b : E, ∑ c : E, corr54 (N b c) (N b (σ c))) = 0 := by
    refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun c _ => ?_))
    exact corr54_eq_zero (hN b c) (hN b (σ c))
  have h := sum_phi54_eq_moments N σ
  simp only [hSig1, hSig2, hS20', hS21', hcorr] at h
  linear_combination h

/-! ## S3. The two line contributions -/

/-- The correction on the line `c = 0` with the generic value `n₂ = N_b(ξ) ∈ {0,1,3}`. -/
theorem corr54_two_left {n : ℤ} (hn : n = 0 ∨ n = 1 ∨ n = 3) :
    corr54 2 n = (if n = 1 then (18 : ℤ) else 0) - (if n = 0 then 18 else 0) := by
  rcases hn with rfl | rfl | rfl <;> decide

/-- The correction on the line `c = ξ` with the generic value `n₁ = N_b(ξ) ∈ {0,1,3}`. -/
theorem corr54_two_right {n : ℤ} (hn : n = 0 ∨ n = 1 ∨ n = 3) :
    corr54 n 2 = (if n = 1 then (18 : ℤ) else 0) - (if n = 0 then 18 else 0) := by
  rcases hn with rfl | rfl | rfl <;> decide

/-- The `b = 0` line (`N_0(0) = 1`) contributes nothing. -/
theorem corr54_one_left {n : ℤ} (hn : n = 0 ∨ n = 1 ∨ n = 3) : corr54 1 n = 0 := by
  rcases hn with rfl | rfl | rfl <;> decide

theorem corr54_one_right {n : ℤ} (hn : n = 0 ∨ n = 1 ∨ n = 3) : corr54 n 1 = 0 := by
  rcases hn with rfl | rfl | rfl <;> decide

/-- The line defect `O_ξ − Z_ξ`, where `O_ξ = #{b ≠ 0 : N_b(ξ) = 1}` and
`Z_ξ = #{b ≠ 0 : N_b(ξ) = 0}`. -/
def lineDefect {E : Type*} [Fintype E] [DecidableEq E] [Zero E] (N : E → E → ℤ) (ξ : E) : ℤ :=
  ∑ b : E, (if b = 0 then (0 : ℤ)
    else (if N b ξ = 1 then 1 else 0) - (if N b ξ = 0 then 1 else 0))

/-- **The exact moment reduction on the full domain.** -/
theorem sum_phi54_eq_moments_lines {E : Type*} [Fintype E] [DecidableEq E] [Field E] [CharP E 2]
    (N : E → E → ℤ) (ξ : E) (hξ : ξ ≠ 0)
    (hN : ∀ b c, c ≠ 0 → N b c = 0 ∨ N b c = 1 ∨ N b c = 3)
    (hN0 : N 0 0 = 1) (hN2 : ∀ b, b ≠ 0 → N b 0 = 2) :
    54 * (∑ b : E, ∑ c : E, phi (N b c) (N b (c + ξ))) =
      108 * (Fintype.card E : ℤ) ^ 2
        - 54 * (∑ b : E, ∑ c : E, N b c)
        - 54 * (∑ b : E, ∑ c : E, N b (c + ξ))
        + 9 * (∑ b : E, ∑ c : E, fall2Z (N b c))
        + 9 * (∑ b : E, ∑ c : E, fall2Z (N b (c + ξ)))
        + 9 * (∑ b : E, ∑ c : E, fall2Z (N b c) * N b (c + ξ))
        + 9 * (∑ b : E, ∑ c : E, N b c * fall2Z (N b (c + ξ)))
        - 6 * (∑ b : E, ∑ c : E, fall2Z (N b c) * fall2Z (N b (c + ξ)))
        + 36 * lineDefect N ξ := by
  have hcorr : (∑ b : E, ∑ c : E, corr54 (N b c) (N b (c + ξ))) = 36 * lineDefect N ξ := by
    have hfib : ∀ b : E, (∑ c : E, corr54 (N b c) (N b (c + ξ))) =
        corr54 (N b 0) (N b ξ) + corr54 (N b ξ) (N b 0) := by
      intro b
      set f : E → ℤ := fun c => corr54 (N b c) (N b (c + ξ))
      have hA : (∑ c : E, f c) = f 0 + ∑ c ∈ Finset.univ.erase (0 : E), f c := by
        rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : E))]
      have hξmem : ξ ∈ Finset.univ.erase (0 : E) :=
        Finset.mem_erase.mpr ⟨hξ, Finset.mem_univ ξ⟩
      have hB : (∑ c ∈ Finset.univ.erase (0 : E), f c) =
          f ξ + ∑ c ∈ (Finset.univ.erase (0 : E)).erase ξ, f c := by
        rw [← Finset.add_sum_erase (Finset.univ.erase (0 : E)) f hξmem]
      have hC : (∑ c ∈ (Finset.univ.erase (0 : E)).erase ξ, f c) = 0 := by
        refine Finset.sum_eq_zero (fun c hc => ?_)
        have hcξ : c ≠ ξ := (Finset.mem_erase.mp hc).1
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        have hc2 : c + ξ ≠ 0 := fun h => hcξ
          ((Char2Chowla.Part17b.add_eq_zero_iff_eq c ξ).mp h)
        exact corr54_eq_zero (hN b c hc0) (hN b (c + ξ) hc2)
      have hf0 : f 0 = corr54 (N b 0) (N b ξ) := by simp [f]
      have hfξ : f ξ = corr54 (N b ξ) (N b 0) := by
        simp [f, CharTwo.add_self_eq_zero]
      rw [hA, hB, hC, add_zero, hf0, hfξ]
    have hpt : ∀ b : E, (∑ c : E, corr54 (N b c) (N b (c + ξ))) =
        36 * (if b = 0 then (0 : ℤ)
          else (if N b ξ = 1 then 1 else 0) - (if N b ξ = 0 then 1 else 0)) := by
      intro b
      rw [hfib b]
      have hgen : N b ξ = 0 ∨ N b ξ = 1 ∨ N b ξ = 3 := hN b ξ hξ
      by_cases hb : b = 0
      · subst hb
        rw [hN0]
        rw [corr54_one_left hgen, corr54_one_right hgen]
        simp
      · rw [hN2 b hb, corr54_two_left hgen, corr54_two_right hgen]
        simp only [hb, ↓reduceIte]
        split_ifs <;> ring
    simp_rw [hpt]
    unfold lineDefect
    rw [Finset.mul_sum]
  have h := sum_phi54_eq_moments N (fun c => c + ξ)
  rw [hcorr] at h
  exact h

/-- **The full-domain sufficiency criterion for `E[g_P] ≤ 5/9`.** -/
theorem sum_phi_le_five_ninths_lines {E : Type*} [Fintype E] [DecidableEq E] [Field E]
    [CharP E 2]
    (N : E → E → ℤ) (ξ : E) (hξ : ξ ≠ 0)
    (hN : ∀ b c, c ≠ 0 → N b c = 0 ∨ N b c = 1 ∨ N b c = 3)
    (hN0 : N 0 0 = 1) (hN2 : ∀ b, b ≠ 0 → N b 0 = 2)
    (hsum : ∀ b, ∑ c : E, N b c = Fintype.card E)
    (hS20 : (∑ b : E, ∑ c : E, fall2Z (N b c)) =
      (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 1))
    (hS21 : (∑ b : E, ∑ c : E, fall2Z (N b c) * N b (c + ξ)) =
      ((Fintype.card E : ℤ) - 1) * ((Fintype.card E : ℤ) - 2))
    (hS22 : (Fintype.card E : ℤ) ^ 2 - 12 * (Fintype.card E : ℤ) + 6 + 6 * lineDefect N ξ ≤
      ∑ b : E, ∑ c : E, fall2Z (N b c) * fall2Z (N b (c + ξ))) :
    9 * (∑ b : E, ∑ c : E, phi (N b c) (N b (c + ξ))) ≤ 5 * (Fintype.card E : ℤ) ^ 2 := by
  have hσ : Function.Involutive (fun c : E => c + ξ) := by
    intro c
    dsimp only
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hσ' : ∀ c : E, c + ξ + ξ = c := hσ
  have hSig1 : (∑ b : E, ∑ c : E, N b c) = (Fintype.card E : ℤ) ^ 2 := by
    simp_rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hSig2 : (∑ b : E, ∑ c : E, N b (c + ξ)) = ∑ b : E, ∑ c : E, N b c := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact Fintype.sum_equiv hσ.toPerm (fun c => N b (c + ξ)) (fun c => N b c) (fun _ => rfl)
  have hS20' : (∑ b : E, ∑ c : E, fall2Z (N b (c + ξ))) = ∑ b : E, ∑ c : E, fall2Z (N b c) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact Fintype.sum_equiv hσ.toPerm (fun c => fall2Z (N b (c + ξ))) (fun c => fall2Z (N b c))
      (fun _ => rfl)
  have hS21' : (∑ b : E, ∑ c : E, N b c * fall2Z (N b (c + ξ))) =
      ∑ b : E, ∑ c : E, fall2Z (N b c) * N b (c + ξ) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact Fintype.sum_equiv hσ.toPerm (fun c => N b c * fall2Z (N b (c + ξ)))
      (fun c => fall2Z (N b c) * N b (c + ξ)) (fun c => by
        change N b c * fall2Z (N b (c + ξ)) = fall2Z (N b (c + ξ)) * N b (c + ξ + ξ)
        rw [hσ' c]
        ring)
  have hmain : 54 * (∑ b : E, ∑ c : E, phi (N b c) (N b (c + ξ))) =
      36 * ((Fintype.card E : ℤ) - 1) ^ 2
        - 6 * (∑ b : E, ∑ c : E, fall2Z (N b c) * fall2Z (N b (c + ξ)))
        + 36 * lineDefect N ξ := by
    have h := sum_phi54_eq_moments_lines N ξ hξ hN hN0 hN2
    simp only [hSig1, hSig2, hS20', hS21', hS20, hS21] at h
    linear_combination h
  have hS22' : 6 * ((Fintype.card E : ℤ) ^ 2 - 12 * (Fintype.card E : ℤ) + 6
      + 6 * lineDefect N ξ) ≤
      6 * (∑ b : E, ∑ c : E, fall2Z (N b c) * fall2Z (N b (c + ξ))) := by linarith
  have hid : 36 * ((Fintype.card E : ℤ) - 1) ^ 2
      - 6 * ((Fintype.card E : ℤ) ^ 2 - 12 * (Fintype.card E : ℤ) + 6
        + 6 * lineDefect N ξ)
      + 36 * lineDefect N ξ = 30 * (Fintype.card E : ℤ) ^ 2 := by ring
  linarith

/-! ## S4. The root count `N_b(c)` and its value set -/

section RootCount

open Polynomial

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical

/-- The fibre finset of the root count `N_b(c) = #{t ∈ E : t³ + b t² = c}`. -/
noncomputable def Nset (b c : E) : Finset E :=
  Finset.univ.filter (fun t : E => t ^ 3 + b * t ^ 2 = c)

/-- The root count `N_b(c) = #{t ∈ E : t³ + b t² = c}` of `prop:exact-walsh-mean`. -/
noncomputable def Nbc (b c : E) : ℤ := ((Nset b c).card : ℤ)

omit [CharP E 2] in
lemma Nbc_def (b c : E) : Nbc b c = ((Nset b c).card : ℤ) := rfl

omit [CharP E 2] in
lemma mem_Nset {b c t : E} : t ∈ Nset b c ↔ t ^ 3 + b * t ^ 2 = c := by
  simp [Nset]

omit [CharP E 2] in
lemma Nbc_nonneg (b c : E) : 0 ≤ Nbc b c := Nat.cast_nonneg _

-- A cubic `t³ + b t² = c` has at most three roots.
omit [CharP E 2] in
lemma card_Nset_le_three (b c : E) : (Nset b c).card ≤ 3 := by
  let f : E[X] := X ^ 3 + C b * X ^ 2 - C c
  have hf_deg : f.natDegree = 3 := by
    have h1 : (X ^ 3 : E[X]).natDegree = 3 := by
      rw [natDegree_X_pow]
    have h2 : (C b * X ^ 2 - C c : E[X]).natDegree < 3 := by
      calc (C b * X ^ 2 - C c : E[X]).natDegree
          ≤ max (C b * X ^ 2 : E[X]).natDegree (C c : E[X]).natDegree := natDegree_sub_le _ _
        _ ≤ max 2 0 := by
            refine max_le_max ?_ (by simp)
            exact (natDegree_C_mul_le b (X ^ 2)).trans (by simp)
        _ < 3 := by decide
    have hf_eq : f = X ^ 3 + (C b * X ^ 2 - C c) := by
      dsimp only [f]; ring
    rw [hf_eq, natDegree_add_eq_left_of_natDegree_lt (by omega), h1]
  have hf_ne : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf_deg
    omega
  have hsub : Nset b c ⊆ f.roots.toFinset := by
    intro t ht
    rw [mem_Nset] at ht
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot]
    simp only [f, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    exact sub_eq_zero.mpr ht
  calc (Nset b c).card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ = 3 := hf_deg

-- In characteristic 2, `a + b = 0` implies `a = b`.
omit [Fintype E] in
lemma eq_of_add_eq_zero {a b : E} (h : a + b = 0) : a = b :=
  (Char2Chowla.Part17b.add_eq_zero_iff_eq a b).mp h

-- **The third root of a cubic `t³ + b t² = c`.**  If `r₁ ≠ r₂` are two distinct roots
-- then `b + r₁ + r₂` is a third root.
omit [Fintype E] in
theorem cubic_third_root {b c r1 r2 : E} (h1 : r1 ^ 3 + b * r1 ^ 2 = c)
    (h2 : r2 ^ 3 + b * r2 ^ 2 = c) (hr : r1 ≠ r2) :
    (b + r1 + r2) ^ 3 + b * (b + r1 + r2) ^ 2 = c := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  set s : E := r1 + r2
  have hs : s ≠ 0 := fun h0 => hr (eq_of_add_eq_zero h0)
  have hrel : r1 ^ 2 + r1 * r2 + r2 ^ 2 + b * s = 0 := by
    have h0 : (r1 ^ 3 + b * r1 ^ 2) + (r2 ^ 3 + b * r2 ^ 2) = 0 := by
      rw [h1, h2, CharTwo.add_self_eq_zero]
    have hcube : (r1 + r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2) = r1 ^ 3 + r2 ^ 3 := by
      calc (r1 + r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2)
          = r1 ^ 3 + r2 ^ 3 + 2 * (r1 ^ 2 * r2 + r1 * r2 ^ 2) := by ring
        _ = r1 ^ 3 + r2 ^ 3 := by rw [h2E, zero_mul, add_zero]
    have hsq : b * (r1 + r2) ^ 2 = b * r1 ^ 2 + b * r2 ^ 2 := by
      rw [CharTwo.add_sq]; ring
    have hfac : (r1 ^ 3 + b * r1 ^ 2) + (r2 ^ 3 + b * r2 ^ 2) =
        s * (r1 ^ 2 + r1 * r2 + r2 ^ 2 + b * s) := by
      calc (r1 ^ 3 + b * r1 ^ 2) + (r2 ^ 3 + b * r2 ^ 2)
          = (r1 + r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2) + b * (r1 + r2) ^ 2 := by
              rw [hcube, hsq]; ring
        _ = s * (r1 ^ 2 + r1 * r2 + r2 ^ 2 + b * s) := by dsimp only [s]; ring
    rw [hfac] at h0
    exact (mul_eq_zero.mp h0).resolve_left hs
  have hprod : r1 * r2 = s * (b + s) := by
    have hsq2 : r1 ^ 2 + r1 * r2 + r2 ^ 2 = s ^ 2 + r1 * r2 := by
      dsimp only [s]; rw [CharTwo.add_sq]; ring
    rw [hsq2] at hrel
    have hrel' : r1 * r2 + (s ^ 2 + b * s) = 0 := by
      calc r1 * r2 + (s ^ 2 + b * s) = s ^ 2 + r1 * r2 + b * s := by ring
        _ = 0 := hrel
    calc r1 * r2 = s ^ 2 + b * s := eq_of_add_eq_zero hrel'
      _ = s * (b + s) := by ring
  have hr1sq : r1 ^ 2 = s * (b + r2) := by
    have hA : r1 * s = r1 ^ 2 + r1 * r2 := by dsimp only [s]; ring
    have hB : r1 + b + s = b + r2 := by
      calc r1 + b + s = b + r2 + (r1 + r1) := by dsimp only [s]; ring
        _ = b + r2 := by rw [CharTwo.add_self_eq_zero, add_zero]
    calc r1 ^ 2 = r1 ^ 2 + (r1 * r2 + r1 * r2) := by
          rw [CharTwo.add_self_eq_zero, add_zero]
      _ = r1 * s + r1 * r2 := by rw [hA]; ring
      _ = r1 * s + s * (b + s) := by rw [hprod]
      _ = s * (r1 + b + s) := by ring
      _ = s * (b + r2) := by rw [hB]
  have hbs : (b + r1) * (b + r2) = (b + s) ^ 2 := by
    calc (b + r1) * (b + r2) = b ^ 2 + b * s + r1 * r2 := by dsimp only [s]; ring
      _ = b ^ 2 + b * s + s * (b + s) := by rw [hprod]
      _ = b ^ 2 + s ^ 2 + 2 * (b * s) := by ring
      _ = b ^ 2 + s ^ 2 := by rw [h2E, zero_mul, add_zero]
      _ = (b + s) ^ 2 := (CharTwo.add_sq b s).symm
  have hc : c = s * (b + s) ^ 2 := by
    calc c = r1 ^ 3 + b * r1 ^ 2 := h1.symm
      _ = (r1 + b) * r1 ^ 2 := by ring
      _ = (r1 + b) * (s * (b + r2)) := by rw [hr1sq]
      _ = s * ((b + r1) * (b + r2)) := by ring
      _ = s * (b + s) ^ 2 := by rw [hbs]
  have hcub : (b + s) ^ 3 + b * (b + s) ^ 2 = s * (b + s) ^ 2 := by
    have hbb : b + s + b = s := by
      calc b + s + b = s + (b + b) := by ring
        _ = s := by rw [CharTwo.add_self_eq_zero, add_zero]
    calc (b + s) ^ 3 + b * (b + s) ^ 2 = (b + s) ^ 2 * (b + s + b) := by ring
      _ = (b + s) ^ 2 * s := by rw [hbb]
      _ = s * (b + s) ^ 2 := by ring
  calc (b + r1 + r2) ^ 3 + b * (b + r1 + r2) ^ 2
      = (b + s) ^ 3 + b * (b + s) ^ 2 := by rw [← add_assoc]
    _ = s * (b + s) ^ 2 := hcub
    _ = c := hc.symm

/-- **The root-count value set.**  For `c ≠ 0` the cubic `t³ + b t² = c` is separable and has
`0`, `1` or `3` roots. -/
theorem Nbc_values {b c : E} (hc : c ≠ 0) : Nbc b c = 0 ∨ Nbc b c = 1 ∨ Nbc b c = 3 := by
  have hle : (Nset b c).card ≤ 3 := card_Nset_le_three b c
  have hne2 : (Nset b c).card ≠ 2 := by
    intro h2
    obtain ⟨r1, hr1m, r2, hr2m, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Nset b c).card)
    have hr1 : r1 ^ 3 + b * r1 ^ 2 = c := mem_Nset.mp hr1m
    have hr2 : r2 ^ 3 + b * r2 ^ 2 = c := mem_Nset.mp hr2m
    have hr3 : (b + r1 + r2) ^ 3 + b * (b + r1 + r2) ^ 2 = c :=
      cubic_third_root hr1 hr2 hne
    set r3 : E := b + r1 + r2
    have hr3m : r3 ∈ Nset b c := mem_Nset.mpr hr3
    have h31 : r3 ≠ r1 := by
      intro h
      have hb : b = r2 := by
        have h0 : b + r2 = 0 := by
          calc b + r2 = b + r2 + (r1 + r1) := by
                rw [CharTwo.add_self_eq_zero, add_zero]
            _ = r3 + r1 := by dsimp only [r3]; ring
            _ = 0 := by rw [h, CharTwo.add_self_eq_zero]
        exact eq_of_add_eq_zero h0
      apply hc
      rw [← hr2, hb]
      calc r2 ^ 3 + r2 * r2 ^ 2 = r2 ^ 3 + r2 ^ 3 := by ring
        _ = 0 := CharTwo.add_self_eq_zero _
    have h32 : r3 ≠ r2 := by
      intro h
      have hb : b = r1 := by
        have h0 : b + r1 = 0 := by
          calc b + r1 = b + r1 + (r2 + r2) := by
                rw [CharTwo.add_self_eq_zero, add_zero]
            _ = r3 + r2 := by dsimp only [r3]; ring
            _ = 0 := by rw [h, CharTwo.add_self_eq_zero]
        exact eq_of_add_eq_zero h0
      apply hc
      rw [← hr1, hb]
      calc r1 ^ 3 + r1 * r1 ^ 2 = r1 ^ 3 + r1 ^ 3 := by ring
        _ = 0 := CharTwo.add_self_eq_zero _
    have hsub : ({r1, r2, r3} : Finset E) ⊆ Nset b c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hr1m
      · exact hr2m
      · exact hr3m
    have hcard : ({r1, r2, r3} : Finset E).card = 3 := by
      have hn1 : r1 ∉ ({r2, r3} : Finset E) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne, h31.symm⟩
      have hn2 : r2 ∉ ({r3} : Finset E) := by
        simp only [Finset.mem_singleton]
        exact h32.symm
      rw [Finset.card_insert_of_notMem hn1, Finset.card_insert_of_notMem hn2,
        Finset.card_singleton]
    have hle' : 3 ≤ (Nset b c).card := by
      calc 3 = ({r1, r2, r3} : Finset E).card := hcard.symm
        _ ≤ (Nset b c).card := Finset.card_le_card hsub
    omega
  have hcases : (Nset b c).card = 0 ∨ (Nset b c).card = 1 ∨ (Nset b c).card = 3 := by omega
  rw [Nbc_def]
  rcases hcases with h | h | h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; exact_mod_cast h

-- `N_0(0) = 1`.
omit [CharP E 2] in
theorem Nbc_zero_zero : Nbc (0 : E) 0 = 1 := by
  rw [Nbc_def]
  have hset : Nset (0 : E) 0 = {0} := by
    ext t
    rw [mem_Nset, Finset.mem_singleton]
    constructor
    · intro h
      have h3 : t ^ 3 = 0 := by simpa using h
      exact eq_zero_of_pow_eq_zero h3
    · rintro rfl
      simp
  rw [hset, Finset.card_singleton]
  norm_num

/-- `N_b(0) = 2` for `b ≠ 0`. -/
theorem Nbc_zero_of_ne_zero {b : E} (hb : b ≠ 0) : Nbc b 0 = 2 := by
  rw [Nbc_def]
  have hset : Nset b 0 = {0, b} := by
    ext t
    rw [mem_Nset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have hfac : t ^ 2 * (t + b) = 0 := by
        calc t ^ 2 * (t + b) = t ^ 3 + b * t ^ 2 := by ring
          _ = 0 := h
      rcases mul_eq_zero.mp hfac with h2 | h1
      · left; exact eq_zero_of_pow_eq_zero h2
      · right; exact eq_of_add_eq_zero h1
    · rintro (h | h)
      · rw [h]; simp
      · rw [h]
        calc b ^ 3 + b * b ^ 2 = b ^ 3 + b ^ 3 := by ring
          _ = 0 := CharTwo.add_self_eq_zero _
  rw [hset, Finset.card_pair hb.symm]
  norm_num

-- The fibre sum `∑_c N_b(c) = q`.
omit [CharP E 2] in
theorem sum_Nbc (b : E) : (∑ c : E, Nbc b c) = Fintype.card E := by
  simp_rw [Nbc_def]
  rw [← Nat.cast_sum]
  congr 1
  have h := Finset.card_eq_sum_card_fiberwise
    (f := fun t : E => t ^ 3 + b * t ^ 2) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ] at h
  exact h.symm

end RootCount

/-! ## S5. The exact pair-parametrization moments `S₂₀` and `S₂₁` -/

section Moments

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical


/-- The ordered pairs of distinct roots of the same equation `t³ + b t² = c`. -/
noncomputable def PairSet (b : E) : Finset (E × E) :=
  Finset.univ.filter (fun p : E × E => p.1 ≠ p.2 ∧
    p.1 ^ 3 + b * p.1 ^ 2 = p.2 ^ 3 + b * p.2 ^ 2)

/-- The triples `(t, t', t'')` with `t ≠ t'`, `F_b(t) = F_b(t')` and `F_b(t'') = F_b(t) + ξ`. -/
noncomputable def TripSet (b ξ : E) : Finset (E × E × E) :=
  Finset.univ.filter (fun q : E × E × E => q.1 ≠ q.2.1 ∧
    q.1 ^ 3 + b * q.1 ^ 2 = q.2.1 ^ 3 + b * q.2.1 ^ 2 ∧
    q.2.2 ^ 3 + b * q.2.2 ^ 2 = q.1 ^ 3 + b * q.1 ^ 2 + ξ)

/-- The parameter set `{(s, u) : s ≠ 0, u ≠ 0, u ≠ s}` of the `(τ, s)` parametrization. -/
noncomputable def USet : Finset (E × E) :=
  Finset.univ.filter (fun p : E × E => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1)

omit [CharP E 2] in
lemma mem_PairSet {b t t' : E} :
    (t, t') ∈ PairSet b ↔ t ≠ t' ∧ t ^ 3 + b * t ^ 2 = t' ^ 3 + b * t' ^ 2 := by
  simp [PairSet]

omit [CharP E 2] in
lemma mem_TripSet {b ξ t t' t'' : E} :
    (t, t', t'') ∈ TripSet b ξ ↔ t ≠ t' ∧
      t ^ 3 + b * t ^ 2 = t' ^ 3 + b * t' ^ 2 ∧
      t'' ^ 3 + b * t'' ^ 2 = t ^ 3 + b * t ^ 2 + ξ := by
  simp [TripSet]

omit [CharP E 2] in
lemma mem_USet {s u : E} : (s, u) ∈ USet ↔ s ≠ 0 ∧ u ≠ 0 ∧ u ≠ s := by
  simp [USet]

omit [Field E] in
omit [CharP E 2] in
lemma sum_card_fst {α : Type*} [Fintype α] (F : E → Finset α) :
    (∑ b : E, (F b).card) =
      (Finset.univ.filter (fun p : E × α => p.2 ∈ F p.1)).card := by
  set T : Finset (E × α) := Finset.univ.filter (fun p : E × α => p.2 ∈ F p.1)
  calc (∑ b : E, (F b).card)
      = ∑ b : E, (T.filter (fun p : E × α => p.1 = b)).card := by
          refine Finset.sum_congr rfl (fun b _ => ?_)
          refine Finset.card_bij (fun (q : α) _ => (b, q)) ?_ ?_ ?_
          · intro q hq
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
          · intro q1 _ q2 _ h
            exact (Prod.mk.inj h).2
          · intro p hp
            rw [Finset.mem_filter] at hp
            obtain ⟨hpT, hpb⟩ := hp
            refine ⟨p.2, ?_, ?_⟩
            · rw [Finset.mem_filter] at hpT
              rw [hpb] at hpT
              exact hpT.2
            · exact Prod.ext hpb.symm rfl
    _ = T.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := T)
            (t := (Finset.univ : Finset E)) (fun _ _ => Finset.mem_univ _)).symm

omit [CharP E 2] in
lemma fall2Z_Nbc (b c : E) :
    fall2Z (Nbc b c) = (((Nset b c).offDiag).card : ℤ) := by
  rw [Nbc_def]
  unfold fall2Z
  rw [Finset.offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast
  ring

omit [Fintype E] in
lemma add_eq_zero_of_eq {a b : E} (h : a = a + b) : b = 0 := by
  have h1 : a + a = a + (a + b) := congrArg (fun x => a + x) h
  have h2 : a + a = 0 := CharTwo.add_self_eq_zero a
  calc b = 0 + b := (zero_add b).symm
    _ = (a + a) + b := by rw [h2]
    _ = a + (a + b) := by ring
    _ = a + a := h1.symm
    _ = 0 := h2

omit [Fintype E] in
lemma pair_root_eq {b τ s : E} (hs : s ≠ 0) (hb : b = s + τ + τ ^ 2 / s) :
    (τ + s) ^ 3 + b * (τ + s) ^ 2 = τ ^ 3 + b * τ ^ 2 := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hbs : b * s = s ^ 2 + τ * s + τ ^ 2 := by
    rw [hb]
    calc (s + τ + τ ^ 2 / s) * s = s ^ 2 + τ * s + (τ ^ 2 / s) * s := by ring
      _ = s ^ 2 + τ * s + τ ^ 2 := by rw [div_mul_cancel₀ _ hs]
  have hkey : (τ + s) ^ 3 + b * (τ + s) ^ 2 + (τ ^ 3 + b * τ ^ 2) = 0 := by
    calc (τ + s) ^ 3 + b * (τ + s) ^ 2 + (τ ^ 3 + b * τ ^ 2)
        = s * (τ ^ 2 + τ * s + s ^ 2 + b * s) +
            2 * (τ ^ 3 + τ ^ 2 * s + τ * s ^ 2 + b * τ ^ 2 + b * τ * s) := by ring
      _ = s * (τ ^ 2 + τ * s + s ^ 2 + b * s) := by rw [h2E, zero_mul, add_zero]
      _ = s * (τ ^ 2 + τ * s + s ^ 2 + (s ^ 2 + τ * s + τ ^ 2)) := by rw [hbs]
      _ = 0 := by
          have hz : τ ^ 2 + τ * s + s ^ 2 + (s ^ 2 + τ * s + τ ^ 2) = 0 := by
            linear_combination (τ ^ 2 + τ * s + s ^ 2) * h2E
          rw [hz, mul_zero]
  exact eq_of_add_eq_zero hkey

omit [Fintype E] in
lemma pair_b_eq {b t t' : E} (hne : t ≠ t')
    (h : t ^ 3 + b * t ^ 2 = t' ^ 3 + b * t' ^ 2) :
    b = (t + t') + t + t ^ 2 / (t + t') := by
  set s : E := t + t'
  have hs : s ≠ 0 := fun h0 => hne (eq_of_add_eq_zero h0)
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have h0 : (t ^ 3 + b * t ^ 2) + (t' ^ 3 + b * t' ^ 2) = 0 := by
    rw [h, CharTwo.add_self_eq_zero]
  have hfac : (t ^ 3 + b * t ^ 2) + (t' ^ 3 + b * t' ^ 2) =
      s * (t ^ 2 + t * t' + t' ^ 2 + b * s) -
        2 * (t ^ 2 * t' + t * t' ^ 2 + b * t * t') := by
    dsimp only [s]; ring
  rw [hfac] at h0
  have hrel : t ^ 2 + t * t' + t' ^ 2 + b * s = 0 := by
    have h1 : s * (t ^ 2 + t * t' + t' ^ 2 + b * s) = 0 := by
      calc s * (t ^ 2 + t * t' + t' ^ 2 + b * s)
          = s * (t ^ 2 + t * t' + t' ^ 2 + b * s) -
              2 * (t ^ 2 * t' + t * t' ^ 2 + b * t * t') := by
              rw [h2E, zero_mul, sub_zero]
        _ = 0 := h0
    exact (mul_eq_zero.mp h1).resolve_left hs
  have hq : t ^ 2 + t * t' + t' ^ 2 = s ^ 2 + t * s + t ^ 2 := by
    dsimp only [s]
    linear_combination -(t ^ 2 + t * t') * h2E
  have hbs : b * s = s ^ 2 + t * s + t ^ 2 := by
    have hrel' : b * s + (s ^ 2 + t * s + t ^ 2) = 0 := by
      calc b * s + (s ^ 2 + t * s + t ^ 2)
          = t ^ 2 + t * t' + t' ^ 2 + b * s := by rw [← hq]; ring
        _ = 0 := hrel
    exact eq_of_add_eq_zero hrel'
  calc b = (b * s) / s := (mul_div_cancel_right₀ b hs).symm
    _ = (s ^ 2 + t * s + t ^ 2) / s := by rw [hbs]
    _ = s + t + t ^ 2 / s := by field_simp [hs]

omit [Fintype E] in
lemma trip_key {b τ s u : E} (hs : s ≠ 0) (hb : b = s + τ + τ ^ 2 / s) :
    (τ + u) ^ 3 + b * (τ + u) ^ 2 + (τ ^ 3 + b * τ ^ 2) =
      u * (u + s) * (u + τ ^ 2 / s) := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hbe : b + τ = s + τ ^ 2 / s := by
    rw [hb]
    calc (s + τ + τ ^ 2 / s) + τ = s + τ ^ 2 / s + (τ + τ) := by ring
      _ = s + τ ^ 2 / s := by rw [CharTwo.add_self_eq_zero, add_zero]
  calc (τ + u) ^ 3 + b * (τ + u) ^ 2 + (τ ^ 3 + b * τ ^ 2)
      = u ^ 3 + (b + τ) * u ^ 2 + τ ^ 2 * u +
          2 * (τ ^ 3 + τ ^ 2 * u + τ * u ^ 2 + b * τ ^ 2 + b * τ * u) := by ring
    _ = u ^ 3 + (b + τ) * u ^ 2 + τ ^ 2 * u := by rw [h2E, zero_mul, add_zero]
    _ = u ^ 3 + (s + τ ^ 2 / s) * u ^ 2 + τ ^ 2 * u := by rw [hbe]
    _ = u * (u + s) * (u + τ ^ 2 / s) := by field_simp [hs]; ring

omit [Fintype E] in
lemma trip_u_ne {b t t' t'' ξ : E} (hne : t ≠ t') (hξ : ξ ≠ 0)
    (h1 : t ^ 3 + b * t ^ 2 = t' ^ 3 + b * t' ^ 2)
    (h2 : t'' ^ 3 + b * t'' ^ 2 = t ^ 3 + b * t ^ 2 + ξ) :
    (t + t'') ≠ 0 ∧ (t + t'') ≠ (t + t') ∧
      t ^ 2 = (t + t') * ξ / ((t + t'') * ((t + t'') + (t + t'))) +
        (t + t') * (t + t'') := by
  set s : E := t + t'
  set u : E := t + t''
  have hs : s ≠ 0 := fun h0 => hne (eq_of_add_eq_zero h0)
  have hb : b = s + t + t ^ 2 / s := pair_b_eq hne h1
  have htu : t + u = t'' := by
    dsimp only [u]
    calc t + (t + t'') = (t + t) + t'' := by ring
      _ = t'' := by rw [CharTwo.add_self_eq_zero, zero_add]
  have hkey : u * (u + s) * (u + t ^ 2 / s) = ξ := by
    have hk : (t + u) ^ 3 + b * (t + u) ^ 2 + (t ^ 3 + b * t ^ 2) =
        u * (u + s) * (u + t ^ 2 / s) := trip_key (u := u) hs hb
    have hξ' : (t + u) ^ 3 + b * (t + u) ^ 2 + (t ^ 3 + b * t ^ 2) = ξ := by
      calc (t + u) ^ 3 + b * (t + u) ^ 2 + (t ^ 3 + b * t ^ 2)
          = t'' ^ 3 + b * t'' ^ 2 + (t ^ 3 + b * t ^ 2) := by rw [htu]
        _ = (t ^ 3 + b * t ^ 2 + ξ) + (t ^ 3 + b * t ^ 2) := by rw [h2]
        _ = ξ + ((t ^ 3 + b * t ^ 2) + (t ^ 3 + b * t ^ 2)) := by ring
        _ = ξ := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hξ'] at hk
    exact hk.symm
  have hmul : u * (u + s) * (s * u + t ^ 2) = s * ξ := by
    have hkk : s * (u * (u + s) * (u + t ^ 2 / s)) = s * ξ := by rw [hkey]
    have hleft : s * (u * (u + s) * (u + t ^ 2 / s)) = u * (u + s) * (s * u + t ^ 2) := by
      calc s * (u * (u + s) * (u + t ^ 2 / s))
          = u * (u + s) * (s * (u + t ^ 2 / s)) := by ring
        _ = u * (u + s) * (s * u + s * (t ^ 2 / s)) := by ring
        _ = u * (u + s) * (s * u + t ^ 2) := by rw [mul_div_cancel₀ _ hs]
    rw [hleft] at hkk
    exact hkk
  have hu0 : u ≠ 0 := by
    intro h0
    have : s * ξ = 0 := by
      calc s * ξ = u * (u + s) * (s * u + t ^ 2) := hmul.symm
        _ = 0 := by rw [h0]; ring
    exact mul_ne_zero hs hξ this
  have hus : u + s ≠ 0 := by
    intro h0
    have : s * ξ = 0 := by
      calc s * ξ = u * (u + s) * (s * u + t ^ 2) := hmul.symm
        _ = 0 := by rw [h0]; ring
    exact mul_ne_zero hs hξ this
  have huu : u * (u + s) ≠ 0 := mul_ne_zero hu0 hus
  have hsol : s * u + t ^ 2 = s * ξ / (u * (u + s)) := by
    rw [eq_div_iff huu]
    linear_combination hmul
  have ht2 : t ^ 2 = s * ξ / (u * (u + s)) + s * u := by
    calc t ^ 2 = (s * u + t ^ 2) + s * u := by
          calc t ^ 2 = t ^ 2 + (s * u + s * u) := by rw [CharTwo.add_self_eq_zero, add_zero]
            _ = (s * u + t ^ 2) + s * u := by ring
      _ = s * ξ / (u * (u + s)) + s * u := by rw [hsol]
  exact ⟨hu0, fun h0 => hus (by rw [h0, CharTwo.add_self_eq_zero]), ht2⟩

/-- **`S₂₀ = q(q−1)`.**  The `(τ, s)` parametrization
`(b, t, t') = (s + τ + τ²/s, τ, τ + s)` is a bijection `E × Eˣ → {(b,t,t') : t ≠ t', F_b t = F_b t'}`. -/
theorem sum_fall2Z_Nbc :
    (∑ b : E, ∑ c : E, fall2Z (Nbc b c)) =
      (Fintype.card E : ℤ) * ((Fintype.card E : ℤ) - 1) := by
  have hpt : ∀ b : E, (∑ c : E, fall2Z (Nbc b c)) = ((PairSet b).card : ℤ) := by
    intro b
    simp_rw [fall2Z_Nbc]
    rw [← Nat.cast_sum]
    congr 1
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun p : E × E => p.1 ^ 3 + b * p.1 ^ 2) (s := PairSet b)
      (t := (Finset.univ : Finset E)) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    congr 1
    refine Finset.ext (fun p => ?_)
    rcases p with ⟨t, t'⟩
    constructor
    · intro h
      obtain ⟨hm1, hm2, hne⟩ := Finset.mem_offDiag.mp h
      rw [mem_Nset] at hm1 hm2
      simp only [Finset.mem_filter]
      rw [mem_PairSet]
      exact ⟨⟨hne, hm1.trans hm2.symm⟩, hm1⟩
    · intro h
      obtain ⟨hp, hc⟩ := Finset.mem_filter.mp h
      rw [Finset.mem_offDiag, mem_Nset, mem_Nset]
      exact ⟨hc, (mem_PairSet.mp hp).2.symm.trans hc, (mem_PairSet.mp hp).1⟩
  have hnat : (∑ b : E, (PairSet b).card) = Fintype.card E * (Fintype.card E - 1) := by
    have hcard : (Finset.univ.filter (fun p : E × E => p.2 ≠ 0)).card =
        (∑ b : E, (PairSet b).card) := by
      let : DecidableEq (E × E) := Classical.decEq (E × E)
      rw [sum_card_fst PairSet]
      refine Finset.card_bij
        (fun (p : E × E) _ => (p.2 + p.1 + p.1 ^ 2 / p.2, (p.1, p.1 + p.2))) ?_ ?_ ?_
      · intro p hp
        obtain ⟨_, hp'⟩ := Finset.mem_filter.mp hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mem_PairSet]
        exact ⟨fun h => hp' (add_eq_zero_of_eq h),
          (pair_root_eq (b := p.2 + p.1 + p.1 ^ 2 / p.2) hp' rfl).symm⟩
      · intro p1 _ p2 _ h
        have h1 : p1.1 = p2.1 := (Prod.mk.inj (Prod.mk.inj h).2).1
        have h2 : p1.1 + p1.2 = p2.1 + p2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
        have hA : p1.1 + (p1.1 + p1.2) = p2.1 + (p2.1 + p2.2) := by rw [h2, h1]
        have hB : p1.1 + (p1.1 + p1.2) = p1.2 := by
          calc p1.1 + (p1.1 + p1.2) = (p1.1 + p1.1) + p1.2 := by ring
            _ = 0 + p1.2 := by rw [CharTwo.add_self_eq_zero]
            _ = p1.2 := zero_add _
        have hC : p2.1 + (p2.1 + p2.2) = p2.2 := by
          calc p2.1 + (p2.1 + p2.2) = (p2.1 + p2.1) + p2.2 := by ring
            _ = 0 + p2.2 := by rw [CharTwo.add_self_eq_zero]
            _ = p2.2 := zero_add _
        rw [hB, hC] at hA
        exact Prod.ext h1 hA
      · intro q hq
        obtain ⟨_, hq'⟩ := Finset.mem_filter.mp hq
        rw [mem_PairSet] at hq'
        obtain ⟨hne, hroot⟩ := hq'
        refine ⟨(q.2.1, q.2.1 + q.2.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun h0 => hne (eq_of_add_eq_zero h0)
        · refine Prod.ext ?_ ?_
          · show q.2.1 + q.2.2 + q.2.1 + q.2.1 ^ 2 / (q.2.1 + q.2.2) = q.1
            exact (pair_b_eq hne hroot).symm
          · refine Prod.ext rfl ?_
            show q.2.1 + (q.2.1 + q.2.2) = q.2.2
            calc q.2.1 + (q.2.1 + q.2.2) = (q.2.1 + q.2.1) + q.2.2 := by ring
              _ = 0 + q.2.2 := by rw [CharTwo.add_self_eq_zero]
              _ = q.2.2 := zero_add _
    have hsrc : (Finset.univ.filter (fun p : E × E => p.2 ≠ 0)).card =
        Fintype.card E * (Fintype.card E - 1) := by
      have hfeq : (Finset.univ.filter (fun p : E × E => p.2 ≠ 0)) =
          (Finset.univ : Finset E) ×ˢ ((Finset.univ : Finset E).erase 0) := by
        ext p
        simp [Finset.mem_product, Finset.mem_erase]
      rw [hfeq, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    rw [← hcard, hsrc]
  simp_rw [hpt]
  rw [← Nat.cast_sum, hnat, Nat.cast_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card E)]
  ring

lemma sum_card_TripSet_eq_USet {ξ : E} (hξ : ξ ≠ 0) :
    (USet : Finset (E × E)).card = (∑ b : E, (TripSet b ξ).card) := by
    let : DecidableEq (E × E) := Classical.decEq (E × E)
    let : DecidableEq (E × E × E) := Classical.decEq (E × E × E)
    rw [sum_card_fst (fun b : E => TripSet b ξ)]
    let τOf : E × E → E := fun p =>
      (Part2.frobEquiv E).symm (p.1 * ξ / (p.2 * (p.2 + p.1)) + p.1 * p.2)
    let bOf : E × E → E := fun p => p.1 + τOf p + (τOf p) ^ 2 / p.1
    refine Finset.card_bij
      (fun (p : E × E) _ => (bOf p, (τOf p, τOf p + p.1, τOf p + p.2))) ?_ ?_ ?_
    · intro p hp
      rw [mem_USet] at hp
      obtain ⟨hs0, hu0, hus⟩ := hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      set τ : E := τOf p
      have hτ2 : τ ^ 2 = p.1 * ξ / (p.2 * (p.2 + p.1)) + p.1 * p.2 :=
        Part2.frobEquiv_symm_sq (E := E) _
      have hsol : p.1 * p.2 + τ ^ 2 = p.1 * ξ / (p.2 * (p.2 + p.1)) := by
        calc p.1 * p.2 + τ ^ 2
            = p.1 * p.2 + (p.1 * ξ / (p.2 * (p.2 + p.1)) + p.1 * p.2) := by rw [hτ2]
          _ = p.1 * ξ / (p.2 * (p.2 + p.1)) + (p.1 * p.2 + p.1 * p.2) := by ring
          _ = p.1 * ξ / (p.2 * (p.2 + p.1)) := by rw [CharTwo.add_self_eq_zero, add_zero]
      have hb : bOf p = p.1 + τ + τ ^ 2 / p.1 := rfl
      have h1 : (τ + p.1) ^ 3 + bOf p * (τ + p.1) ^ 2 = τ ^ 3 + bOf p * τ ^ 2 :=
        pair_root_eq hs0 hb
      have hkey : (τ + p.2) ^ 3 + bOf p * (τ + p.2) ^ 2 + (τ ^ 3 + bOf p * τ ^ 2) =
          p.2 * (p.2 + p.1) * (p.2 + τ ^ 2 / p.1) := trip_key hs0 hb
      have hval : p.2 * (p.2 + p.1) * (p.2 + τ ^ 2 / p.1) = ξ := by
        have huu : p.2 * (p.2 + p.1) ≠ 0 :=
          mul_ne_zero hu0 (fun h => hus (eq_of_add_eq_zero h))
        have hdiv : p.2 + τ ^ 2 / p.1 = ξ / (p.2 * (p.2 + p.1)) := by
          calc p.2 + τ ^ 2 / p.1 = (p.1 * p.2 + τ ^ 2) / p.1 := by
                field_simp [hs0]
            _ = p.1 * ξ / (p.2 * (p.2 + p.1)) / p.1 := by rw [hsol]
            _ = ξ / (p.2 * (p.2 + p.1)) := by
                rw [div_div, mul_comm (p.2 * (p.2 + p.1)) p.1,
                  mul_div_mul_left _ _ hs0]
        rw [hdiv, mul_div_cancel₀ ξ huu]
      rw [mem_TripSet]
      refine ⟨fun h => hs0 (add_eq_zero_of_eq h), h1.symm, ?_⟩
      have hself : (τ ^ 3 + bOf p * τ ^ 2) + (τ ^ 3 + bOf p * τ ^ 2) = 0 :=
        CharTwo.add_self_eq_zero _
      calc (τ + p.2) ^ 3 + bOf p * (τ + p.2) ^ 2
          = (τ + p.2) ^ 3 + bOf p * (τ + p.2) ^ 2 +
              ((τ ^ 3 + bOf p * τ ^ 2) + (τ ^ 3 + bOf p * τ ^ 2)) := by
              rw [hself, add_zero]
        _ = ((τ + p.2) ^ 3 + bOf p * (τ + p.2) ^ 2 + (τ ^ 3 + bOf p * τ ^ 2)) +
              (τ ^ 3 + bOf p * τ ^ 2) := by ring
        _ = ξ + (τ ^ 3 + bOf p * τ ^ 2) := by rw [hkey, hval]
        _ = τ ^ 3 + bOf p * τ ^ 2 + ξ := by ring
    · intro p1 _ p2 _ h
      have hh := Prod.mk.inj h
      have hh2 := Prod.mk.inj hh.2
      have hh3 := Prod.mk.inj hh2.2
      have hτ : τOf p1 = τOf p2 := hh2.1
      have hsu : τOf p1 + p1.1 = τOf p2 + p2.1 := hh3.1
      have huu : τOf p1 + p1.2 = τOf p2 + p2.2 := hh3.2
      have hS : p1.1 = p2.1 := by
        calc p1.1 = (τOf p1 + p1.1) + τOf p1 := by
              calc p1.1 = 0 + p1.1 := (zero_add _).symm
                _ = (τOf p1 + τOf p1) + p1.1 := by rw [CharTwo.add_self_eq_zero]
                _ = (τOf p1 + p1.1) + τOf p1 := by ring
          _ = (τOf p2 + p2.1) + τOf p2 := by rw [hsu, hτ]
          _ = (τOf p2 + τOf p2) + p2.1 := by ring
          _ = 0 + p2.1 := by rw [CharTwo.add_self_eq_zero]
          _ = p2.1 := zero_add _
      have hU : p1.2 = p2.2 := by
        calc p1.2 = (τOf p1 + p1.2) + τOf p1 := by
              calc p1.2 = 0 + p1.2 := (zero_add _).symm
                _ = (τOf p1 + τOf p1) + p1.2 := by rw [CharTwo.add_self_eq_zero]
                _ = (τOf p1 + p1.2) + τOf p1 := by ring
          _ = (τOf p2 + p2.2) + τOf p2 := by rw [huu, hτ]
          _ = (τOf p2 + τOf p2) + p2.2 := by ring
          _ = 0 + p2.2 := by rw [CharTwo.add_self_eq_zero]
          _ = p2.2 := zero_add _
      exact Prod.ext hS hU
    · intro q hq
      obtain ⟨_, hq'⟩ := Finset.mem_filter.mp hq
      rw [mem_TripSet] at hq'
      obtain ⟨hne, h1, h2⟩ := hq'
      set s : E := q.2.1 + q.2.2.1
      set u : E := q.2.1 + q.2.2.2
      obtain ⟨hu0, hus, ht2⟩ := trip_u_ne hne hξ h1 h2
      have hs0 : s ≠ 0 := fun h0 => hne (eq_of_add_eq_zero h0)
      refine ⟨(s, u), ?_, ?_⟩
      · exact mem_USet.mpr ⟨hs0, hu0, hus⟩
      · have hτ : τOf (s, u) = q.2.1 := by
          apply (Part2.frobEquiv E).injective
          change ((Part2.frobEquiv E).symm (s * ξ / (u * (u + s)) + s * u)) ^ 2 = q.2.1 ^ 2
          rw [Part2.frobEquiv_symm_sq (E := E)]
          exact ht2.symm
        have hb : bOf (s, u) = q.1 := by
          dsimp only [bOf]
          rw [hτ]
          have hb1 : q.1 = s + q.2.1 + q.2.1 ^ 2 / s := pair_b_eq hne h1
          exact hb1.symm
        rw [hb, hτ]
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
        · calc q.2.1 + s = q.2.1 + (q.2.1 + q.2.2.1) := by dsimp only [s]
            _ = (q.2.1 + q.2.1) + q.2.2.1 := by ring
            _ = q.2.2.1 := by rw [CharTwo.add_self_eq_zero, zero_add]
        · calc q.2.1 + u = q.2.1 + (q.2.1 + q.2.2.2) := by dsimp only [u]
            _ = (q.2.1 + q.2.1) + q.2.2.2 := by ring
            _ = q.2.2.2 := by rw [CharTwo.add_self_eq_zero, zero_add]

omit [CharP E 2] in
lemma USet_card_eq :
    (USet : Finset (E × E)).card = (Fintype.card E - 1) * (Fintype.card E - 2) := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := Prod.fst) (s := USet) (t := (Finset.univ : Finset E))
    (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  have h1 : ∀ s : E, (USet.filter (fun p : E × E => p.1 = s)).card =
      (if s = 0 then 0 else Fintype.card E - 2) := by
    intro s
    by_cases hs : s = 0
    · subst hs
      have hemp : USet.filter (fun p : E × E => p.1 = 0) = ∅ := by
        ext p
        rcases p with ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hp, h0⟩
        rw [mem_USet] at hp
        exact hp.1 h0
      rw [hemp, Finset.card_empty]
      simp
    · simp only [hs, ↓reduceIte]
      have hbij : (USet.filter (fun p : E × E => p.1 = s)).card =
          (((Finset.univ : Finset E).erase 0).erase s).card := by
        refine Finset.card_bij (fun (p : E × E) _ => p.2) ?_ ?_ ?_
        · intro p hp
          obtain ⟨hpU, hps⟩ := Finset.mem_filter.mp hp
          rw [mem_USet] at hpU
          obtain ⟨_, hu0, hus⟩ := hpU
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => hus (h.trans hps.symm), hu0⟩
        · intro p1 hp1 p2 hp2 h
          obtain ⟨_, h1'⟩ := Finset.mem_filter.mp hp1
          obtain ⟨_, h2'⟩ := Finset.mem_filter.mp hp2
          exact Prod.ext (h1'.trans h2'.symm) h
        · intro u hu
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
          refine ⟨(s, u), ?_, rfl⟩
          simp only [Finset.mem_filter]
          exact ⟨mem_USet.mpr ⟨hs, hu.2, hu.1⟩, trivial⟩
      rw [hbij, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      omega
  simp_rw [h1]
  have h2 : (∑ s : E, (if s = 0 then (0 : ℕ) else Fintype.card E - 2)) =
      (Finset.univ.erase (0 : E)).card * (Fintype.card E - 2) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))]
    simp only [↓reduceIte, zero_add]
    have h3 : (∑ s ∈ Finset.univ.erase (0 : E),
        (if s = 0 then (0 : ℕ) else Fintype.card E - 2)) =
        ∑ _s ∈ Finset.univ.erase (0 : E), (Fintype.card E - 2) := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      simp [(Finset.mem_erase.mp hs).1]
    rw [h3, Finset.sum_const, smul_eq_mul]
  rw [h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

/-- **`S₂₁ = (q−1)(q−2)`.** -/
theorem sum_fall2Z_mul_Nbc {ξ : E} (hξ : ξ ≠ 0) :
    (∑ b : E, ∑ c : E, fall2Z (Nbc b c) * Nbc b (c + ξ)) =
      ((Fintype.card E : ℤ) - 1) * ((Fintype.card E : ℤ) - 2) := by
  have hpt : ∀ b : E, (∑ c : E, fall2Z (Nbc b c) * Nbc b (c + ξ)) =
      ((TripSet b ξ).card : ℤ) := by
    intro b
    have hsum : (∑ c : E, fall2Z (Nbc b c) * Nbc b (c + ξ)) =
        ((∑ c : E, ((Nset b c).offDiag).card * (Nset b (c + ξ)).card : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [fall2Z_Nbc, Nbc_def, Nat.cast_mul]
    rw [hsum]
    congr 1
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun q : E × E × E => q.1 ^ 3 + b * q.1 ^ 2) (s := TripSet b ξ)
      (t := (Finset.univ : Finset E)) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [← Finset.card_product]
    refine Finset.card_bij (fun (q : (E × E) × E) _ => (q.1.1, q.1.2, q.2)) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_product, Finset.mem_offDiag] at hq
      obtain ⟨⟨hm1, hm2, hne⟩, hm3⟩ := hq
      rw [mem_Nset] at hm1 hm2 hm3
      simp only [Finset.mem_filter]
      rw [mem_TripSet]
      have h3' : q.2 ^ 3 + b * q.2 ^ 2 = q.1.1 ^ 3 + b * q.1.1 ^ 2 + ξ := by
        calc q.2 ^ 3 + b * q.2 ^ 2 = c + ξ := hm3
          _ = q.1.1 ^ 3 + b * q.1.1 ^ 2 + ξ := by rw [hm1]
      exact ⟨⟨hne, hm1.trans hm2.symm, h3'⟩, hm1⟩
    · intro q1 _ q2 _ h
      have hh := Prod.mk.inj h
      have hh2 := Prod.mk.inj hh.2
      exact Prod.ext (Prod.ext hh.1 hh2.1) hh2.2
    · intro q hq
      obtain ⟨hqT, hqc⟩ := Finset.mem_filter.mp hq
      rw [mem_TripSet] at hqT
      obtain ⟨hne, h1, h2⟩ := hqT
      refine ⟨((q.1, q.2.1), q.2.2), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_offDiag, mem_Nset, mem_Nset, mem_Nset]
        refine ⟨⟨hqc, h1.symm.trans hqc, hne⟩, ?_⟩
        calc q.2.2 ^ 3 + b * q.2.2 ^ 2 = q.1 ^ 3 + b * q.1 ^ 2 + ξ := h2
          _ = c + ξ := by rw [hqc]
      · rfl
  have hnat : (∑ b : E, (TripSet b ξ).card) =
      (Fintype.card E - 1) * (Fintype.card E - 2) := by
    rw [← sum_card_TripSet_eq_USet hξ, USet_card_eq]
  simp_rw [hpt]
  rw [← Nat.cast_sum, hnat, Nat.cast_mul, Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card E),
    Nat.cast_sub (Fintype.one_lt_card : 2 ≤ Fintype.card E)]
  ring

end Moments

end Char2Chowla.Part18b1

#print axioms Char2Chowla.Part18b1.sum_card_TripSet_eq_USet
#print axioms Char2Chowla.Part18b1.USet_card_eq
#print axioms Char2Chowla.Part18b1.phi54_eq_phiTilde54
#print axioms Char2Chowla.Part18b1.corr54_table
#print axioms Char2Chowla.Part18b1.sum_phi54_eq_moments
#print axioms Char2Chowla.Part18b1.sum_phi54_eq_moments_of_013
#print axioms Char2Chowla.Part18b1.sum_phi54_eq_moments_lines
#print axioms Char2Chowla.Part18b1.sum_phi_le_five_ninths_lines
#print axioms Char2Chowla.Part18b1.cubic_third_root
#print axioms Char2Chowla.Part18b1.Nbc_values
#print axioms Char2Chowla.Part18b1.Nbc_zero_zero
#print axioms Char2Chowla.Part18b1.Nbc_zero_of_ne_zero
#print axioms Char2Chowla.Part18b1.sum_Nbc
#print axioms Char2Chowla.Part18b1.pair_root_eq
#print axioms Char2Chowla.Part18b1.pair_b_eq
#print axioms Char2Chowla.Part18b1.trip_key
#print axioms Char2Chowla.Part18b1.trip_u_ne
#print axioms Char2Chowla.Part18b1.sum_fall2Z_Nbc
#print axioms Char2Chowla.Part18b1.sum_fall2Z_mul_Nbc
