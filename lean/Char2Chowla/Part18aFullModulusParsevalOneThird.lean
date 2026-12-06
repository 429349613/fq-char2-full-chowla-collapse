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
import Char2Chowla.Part17hUnconditionalTheorem11Closure
import Mathlib.Analysis.Complex.ExponentialBounds

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 18a: the full-modulus Parseval upgrade from `-(1/6)` to `-(1/3)`

This module upgrades the unconditional zero-extra-hypothesis full-space even-degree binary Chowla
theorem over `(ZMod 2)[X]` from `-(1/6) + ε` (`Part17h`) to `-(1/3) + ε`.

The mechanism is the **Full-Modulus Parseval** step on the squarefull part `H` of `F₁`:

* §1 `sum_abs_localWalsh_le_cube`: the `L¹` bound `∑_{u,t} |localWalsh H χ u t| ≤ 2 ^ (3 deg H)`
  from the 2D Parseval identity `∑_{u,t} |localWalsh|² = |H|² ∑_{a,b} |χ|²` and Cauchy–Schwarz over
  the `|H|² = 2 ^ (2 deg H)` frequencies.  This replaces the pointwise bound
  `|localWalsh H χ u t| ≤ 2 ^ (2 deg H)` of `Part17g.abs_localWalsh_le_card_sq`;
* §2 `region_IV_fiber_plancherel_bound_fullModulus`: the uniform-fibre CRT sum is extended from the
  modulus `D₁` to the modulus `D₁ * H` (`Part17g.sum_prod_unit_modByMonic_two` applied to
  `insert H D₁`), which saves exactly the factor `2 ^ (H.natDegree)`;
* §3 `region_IV_stratum_bound_fullModulus` and `region_IV_real_bound_fullModulus`: with the
  **shifted Region III/IV cutoff** `L_k - h*` the per-`(k,h)` weight becomes `2 ^ (−2k − h/2)`
  instead of `2 ^ (−2k + h/2)`, so the `h`-sum converges unconditionally and the Region IV bound no
  longer carries the factor `2 ^ (h*/2)`;
* §4 `region_III_real_bound_cutoff_R_full`: the matching Region III Rankin tail with the `36/100`
  constant;
* §5 `four_region_full_space_even_decomposition_full`: the deterministic five-way partition with
  the shifted cutoff;
* §6 `theorem_1_1_full_space_even_zmod2_oneThird` and
  `theorem_1_1_full_space_even_deg_zmod2_oneThird`.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

open Polynomial Finset

namespace Char2Chowla.Part18a

/-! ## S1. 2D Parseval for the residue character and the cube `L¹` bound -/

/-- `p ∈ degreeLT 0` iff `p = 0`. -/
theorem mem_degreeLT_zero_iff {p : (ZMod 2)[X]} :
    p ∈ Polynomial.degreeLT (ZMod 2) 0 ↔ p = 0 := by
  rw [Polynomial.mem_degreeLT]
  constructor
  · intro h
    by_contra hne
    rw [Polynomial.degree_eq_natDegree hne] at h
    exact not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _)) h
  · rintro rfl
    rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe 0

open Classical in
/-- **Orthogonality of the residue character over the full box.**  For `c` of degree `< deg M`,
the sum of `resChar M (v · c)` over `v ∈ degreeLT (deg M)` is `2 ^ (deg M)` when `c = 0` and `0`
otherwise. -/
theorem sum_resChar_full {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (c : Polynomial.degreeLT (ZMod 2) M.natDegree) :
    (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      Char2Chowla.Part17d.resChar M (v.1 * c.1)) =
      if c.1 = 0 then (2 : ℤ) ^ M.natDegree else 0 := by
  have hcomm : (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      Char2Chowla.Part17d.resChar M (v.1 * c.1)) =
      ∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
        Char2Chowla.Part17d.resChar M (c.1 * v.1) :=
    Finset.sum_congr rfl (fun v _ => by rw [mul_comm])
  rw [hcomm, Char2Chowla.Part17g.sum_resChar_subgroup hM h1 (le_refl _) c]
  simp only [Nat.sub_self, mem_degreeLT_zero_iff]

/-- Swapping two outer pairs of sums. -/
theorem sum_swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {M : Type*} [AddCommMonoid M] (f : α → β → γ → δ → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
      = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

open Classical in
/-- **The 2D Parseval identity for the residue character.** -/
theorem sum_walsh2_sq {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (G : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) :
    (∑ v : Polynomial.degreeLT (ZMod 2) M.natDegree,
      ∑ w : Polynomial.degreeLT (ZMod 2) M.natDegree,
        (Char2Chowla.Part17g.walsh2 M G v.1 w.1) ^ 2) =
      (2 : ℤ) ^ (2 * M.natDegree) *
        ∑ a : Polynomial.degreeLT (ZMod 2) M.natDegree,
          ∑ b : Polynomial.degreeLT (ZMod 2) M.natDegree, (G a.1 b.1) ^ 2 := by
  set D := Polynomial.degreeLT (ZMod 2) M.natDegree
  set ψ : (ZMod 2)[X] → ℤ := fun X => Char2Chowla.Part17d.resChar M X
  set F : D → D → D → D → D → D → ℤ := fun v w b a b' a' =>
    (G a.1 b.1 * G a'.1 b'.1) * ψ (v.1 * (a.1 + a'.1)) * ψ (w.1 * (b.1 + b'.1))
  have hsq : ∀ v w : D,
      (Char2Chowla.Part17g.walsh2 M G v.1 w.1) ^ 2 =
        ∑ b : D, ∑ a : D, ∑ b' : D, ∑ a' : D, F v w b a b' a' := by
    intro v w
    have hw : Char2Chowla.Part17g.walsh2 M G v.1 w.1 =
        ∑ b : D, ∑ a : D, G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1) := rfl
    rw [hw, sq]
    have hmul : (∑ b : D, ∑ a : D, G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1)) *
        (∑ b : D, ∑ a : D, G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1)) =
        ∑ b : D, ∑ a : D, ∑ b' : D, ∑ a' : D,
          (G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1)) *
            (G a'.1 b'.1 * ψ (v.1 * a'.1) * ψ (w.1 * b'.1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b' _ => ?_)
      rw [Finset.mul_sum]
    rw [hmul]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ =>
      Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ => ?_))))
    have hψv : ψ (v.1 * a.1) * ψ (v.1 * a'.1) = ψ (v.1 * (a.1 + a'.1)) := by
      dsimp only [ψ]
      rw [← Char2Chowla.Part17d.resChar_add]
      congr 1
      ring
    have hψw : ψ (w.1 * b.1) * ψ (w.1 * b'.1) = ψ (w.1 * (b.1 + b'.1)) := by
      dsimp only [ψ]
      rw [← Char2Chowla.Part17d.resChar_add]
      congr 1
      ring
    dsimp only [F]
    calc (G a.1 b.1 * ψ (v.1 * a.1) * ψ (w.1 * b.1)) *
          (G a'.1 b'.1 * ψ (v.1 * a'.1) * ψ (w.1 * b'.1))
        = (G a.1 b.1 * G a'.1 b'.1) * (ψ (v.1 * a.1) * ψ (v.1 * a'.1)) *
            (ψ (w.1 * b.1) * ψ (w.1 * b'.1)) := by ring
      _ = (G a.1 b.1 * G a'.1 b'.1) * ψ (v.1 * (a.1 + a'.1)) *
            ψ (w.1 * (b.1 + b'.1)) := by rw [hψv, hψw]
  have hswap : (∑ v : D, ∑ w : D, ∑ b : D, ∑ a : D, ∑ b' : D, ∑ a' : D, F v w b a b' a') =
      ∑ b' : D, ∑ a' : D, ∑ b : D, ∑ a : D, ∑ v : D, ∑ w : D, F v w b a b' a' := by
    calc (∑ v : D, ∑ w : D, ∑ b : D, ∑ a : D, ∑ b' : D, ∑ a' : D, F v w b a b' a')
        = ∑ v : D, ∑ w : D, ∑ b' : D, ∑ a' : D, ∑ b : D, ∑ a : D, F v w b a b' a' :=
          Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ =>
            sum_swap4 (fun b a b' a' => F v w b a b' a')))
      _ = ∑ b' : D, ∑ a' : D, ∑ v : D, ∑ w : D, ∑ b : D, ∑ a : D, F v w b a b' a' :=
          sum_swap4 (fun v w b' a' => ∑ b : D, ∑ a : D, F v w b a b' a')
      _ = ∑ b' : D, ∑ a' : D, ∑ b : D, ∑ a : D, ∑ v : D, ∑ w : D, F v w b a b' a' :=
          Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ =>
            sum_swap4 (fun v w b a => F v w b a b' a')))
  have hinner : ∀ b a b' a' : D,
      (∑ v : D, ∑ w : D, F v w b a b' a') =
        (G a.1 b.1 * G a'.1 b'.1) *
          (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) := by
    intro b a b' a'
    set cA : D := ⟨a.1 + a'.1, add_mem a.2 a'.2⟩
    set cB : D := ⟨b.1 + b'.1, add_mem b.2 b'.2⟩
    have hF : ∀ v w : D, F v w b a b' a' =
        (G a.1 b.1 * G a'.1 b'.1) * (ψ (v.1 * cA.1) * ψ (w.1 * cB.1)) := fun v w => by
      dsimp only [F, cA, cB]
      ring
    have h1' : (∑ v : D, ∑ w : D, F v w b a b' a') =
        (G a.1 b.1 * G a'.1 b'.1) *
          ((∑ v : D, ψ (v.1 * cA.1)) * (∑ w : D, ψ (w.1 * cB.1))) := by
      simp_rw [hF]
      have hA' : (∑ v : D, ∑ w : D,
          (G a.1 b.1 * G a'.1 b'.1) * (ψ (v.1 * cA.1) * ψ (w.1 * cB.1))) =
          (G a.1 b.1 * G a'.1 b'.1) *
            ∑ v : D, ∑ w : D, ψ (v.1 * cA.1) * ψ (w.1 * cB.1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.mul_sum]
      rw [hA']
      congr 1
      have hB' : (∑ v : D, ∑ w : D, ψ (v.1 * cA.1) * ψ (w.1 * cB.1)) =
          ∑ v : D, ψ (v.1 * cA.1) * ∑ w : D, ψ (w.1 * cB.1) :=
        Finset.sum_congr rfl (fun v _ =>
          (Finset.mul_sum Finset.univ (fun w : D => ψ (w.1 * cB.1)) (ψ (v.1 * cA.1))).symm)
      rw [hB', ← Finset.sum_mul]
    rw [h1']
    have hA : (∑ v : D, ψ (v.1 * cA.1)) =
        if cA.1 = 0 then (2 : ℤ) ^ M.natDegree else 0 := sum_resChar_full hM h1 cA
    have hB : (∑ w : D, ψ (w.1 * cB.1)) =
        if cB.1 = 0 then (2 : ℤ) ^ M.natDegree else 0 := sum_resChar_full hM h1 cB
    rw [hA, hB]
    dsimp only [cA, cB]
    ring
  have hstep : (∑ v : D, ∑ w : D,
      (Char2Chowla.Part17g.walsh2 M G v.1 w.1) ^ 2) =
      ∑ b' : D, ∑ a' : D, ∑ b : D, ∑ a : D,
        (G a.1 b.1 * G a'.1 b'.1) *
          (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) := by
    simp_rw [hsq]
    rw [hswap]
    refine Finset.sum_congr rfl (fun b' _ => Finset.sum_congr rfl (fun a' _ =>
      Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a _ => hinner b a b' a'))))
  rw [hstep]
  have hkill : ∀ b' a' : D,
      (∑ b : D, ∑ a : D,
        (G a.1 b.1 * G a'.1 b'.1) *
          (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0)) =
      (2 : ℤ) ^ (2 * M.natDegree) * (G a'.1 b'.1) ^ 2 := by
    intro b' a'
    have hinner2 : ∀ b : D,
        (∑ a : D, (G a.1 b.1 * G a'.1 b'.1) *
          (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0)) =
        (2 : ℤ) ^ M.natDegree * (G a'.1 b.1 * G a'.1 b'.1) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) := by
      intro b
      have hpt : ∀ a : D,
          (G a.1 b.1 * G a'.1 b'.1) *
            (if a.1 + a'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) *
            (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) =
          if a = a' then
            (2 : ℤ) ^ M.natDegree * (G a'.1 b.1 * G a'.1 b'.1) *
              (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0)
          else 0 := by
        intro a
        by_cases ha : a = a'
        · subst ha
          have hz : a.1 + a.1 = 0 := (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mpr rfl
          simp only [hz, ↓reduceIte]
          ring
        · have hz : a.1 + a'.1 ≠ 0 := by
            intro h
            exact ha (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h))
          simp only [hz, ha, ↓reduceIte]
          ring
      simp_rw [hpt]
      rw [Finset.sum_ite_eq' Finset.univ a']
      simp
    simp_rw [hinner2]
    have hpt2 : ∀ b : D,
        (2 : ℤ) ^ M.natDegree * (G a'.1 b.1 * G a'.1 b'.1) *
          (if b.1 + b'.1 = 0 then (2 : ℤ) ^ M.natDegree else 0) =
        if b = b' then (2 : ℤ) ^ (2 * M.natDegree) * (G a'.1 b'.1) ^ 2 else 0 := by
      intro b
      by_cases hb : b = b'
      · subst hb
        have hz : b.1 + b.1 = 0 := (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mpr rfl
        simp only [hz, ↓reduceIte]
        ring
      · have hz : b.1 + b'.1 ≠ 0 := by
          intro h
          exact hb (Subtype.ext ((Char2Chowla.Part17d.add_eq_zero_iff_eq_poly).mp h))
        simp only [hz, hb, ↓reduceIte]
        ring
    simp_rw [hpt2]
    rw [Finset.sum_ite_eq' Finset.univ b']
    simp
  simp_rw [hkill]
  have h5 : (∑ b' : D, ∑ a' : D, (2 : ℤ) ^ (2 * M.natDegree) * (G a'.1 b'.1) ^ 2) =
      (2 : ℤ) ^ (2 * M.natDegree) * ∑ a' : D, ∑ b' : D, (G a'.1 b'.1) ^ 2 := by
    have h6 : (∑ b' : D, ∑ a' : D, (2 : ℤ) ^ (2 * M.natDegree) * (G a'.1 b'.1) ^ 2) =
        (2 : ℤ) ^ (2 * M.natDegree) * ∑ b' : D, ∑ a' : D, (G a'.1 b'.1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b' _ => ?_)
      rw [Finset.mul_sum]
    rw [h6, Finset.sum_comm]
  exact h5

open Classical in
/-- `Part17e.localWalsh` is the 2D Fourier transform `Part17g.walsh2` at the prime. -/
theorem localWalsh_eq_walsh2 (P : (ZMod 2)[X])
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (u t : (ZMod 2)[X]) :
    Char2Chowla.Part17e.localWalsh P χ u t = Char2Chowla.Part17g.walsh2 P (χ P) u t := rfl

open Classical in
/-- **The cube `L¹` bound for `localWalsh`.**  If `|χ P a b| ≤ 1` then
`∑_{u,t} |localWalsh P χ u t| ≤ 2 ^ (3 · deg P)`. -/
theorem sum_abs_localWalsh_le_cube {P : (ZMod 2)[X]} (hP : P.Monic) (h1 : 1 ≤ P.natDegree)
    (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (hsup : ∀ A B, |χ P A B| ≤ 1) :
    (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|Char2Chowla.Part17e.localWalsh P χ u.1 t.1| : ℝ)) ≤
      (2 : ℝ) ^ (3 * P.natDegree) := by
  set D := Polynomial.degreeLT (ZMod 2) P.natDegree
  set n := P.natDegree
  have hchi : (∑ a : D, ∑ b : D, (χ P a.1 b.1) ^ 2) ≤ (2 : ℤ) ^ (2 * n) := by
    calc (∑ a : D, ∑ b : D, (χ P a.1 b.1) ^ 2)
        ≤ ∑ _a : D, ∑ _b : D, (1 : ℤ) := by
          refine Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => ?_))
          have hsq : (χ P a.1 b.1) ^ 2 = |χ P a.1 b.1| ^ 2 := (sq_abs _).symm
          rw [hsq]
          have h := hsup a.1 b.1
          nlinarith [abs_nonneg (χ P a.1 b.1)]
      _ = (2 : ℤ) ^ (2 * n) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]
          push_cast
          rw [← pow_add, two_mul]
  have hsq : (∑ u : D, ∑ t : D, (Char2Chowla.Part17e.localWalsh P χ u.1 t.1) ^ 2) ≤
      (2 : ℤ) ^ (4 * n) := by
    have h1' : (∑ u : D, ∑ t : D, (Char2Chowla.Part17e.localWalsh P χ u.1 t.1) ^ 2) =
        (2 : ℤ) ^ (2 * n) * ∑ a : D, ∑ b : D, (χ P a.1 b.1) ^ 2 := by
      simp_rw [localWalsh_eq_walsh2]
      exact sum_walsh2_sq hP h1 (χ P)
    rw [h1']
    have h2' : (2 : ℤ) ^ (2 * n) * (∑ a : D, ∑ b : D, (χ P a.1 b.1) ^ 2) ≤
        (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) :=
      mul_le_mul_of_nonneg_left hchi (by positivity)
    have h3' : (2 : ℤ) ^ (2 * n) * (2 : ℤ) ^ (2 * n) = (2 : ℤ) ^ (4 * n) := by
      rw [← pow_add]
      congr 1
      omega
    exact h2'.trans_eq h3'
  -- Cauchy–Schwarz over the `2 ^ (2n)` frequency pairs
  set S : ℝ := ∑ u : D, ∑ t : D, (|Char2Chowla.Part17e.localWalsh P χ u.1 t.1| : ℝ)
  have hflat : S = ∑ p : D × D,
      (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) :=
    (Fintype.sum_prod_type (fun p : D × D =>
      (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ))).symm
  have hSsq : S ^ 2 ≤ (2 : ℝ) ^ (6 * n) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (D × D))
      (fun p : D × D => (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ))
      (fun _ : D × D => (1 : ℝ))
    have hlhs : (∑ p : D × D,
        (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) * (1 : ℝ)) = S := by
      simp_rw [mul_one]
      exact hflat.symm
    have hrhs1 : (∑ p : D × D,
        (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) ^ 2) ≤ (2 : ℝ) ^ (4 * n) := by
      have hcast : (∑ p : D × D,
          (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) ^ 2) =
          ((∑ u : D, ∑ t : D, (Char2Chowla.Part17e.localWalsh P χ u.1 t.1) ^ 2 : ℤ) : ℝ) := by
        rw [Fintype.sum_prod_type, Int.cast_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [sq_abs]
        exact (Int.cast_pow _ 2).symm
      rw [hcast]
      have hq : ((∑ u : D, ∑ t : D, (Char2Chowla.Part17e.localWalsh P χ u.1 t.1) ^ 2 : ℤ) : ℝ) ≤
          (((2 : ℤ) ^ (4 * n) : ℤ) : ℝ) := by exact_mod_cast hsq
      have hq2 : (((2 : ℤ) ^ (4 * n) : ℤ) : ℝ) = (2 : ℝ) ^ (4 * n) := by push_cast; rfl
      exact hq.trans_eq hq2
    have hrhs2 : (∑ _p : D × D, (1 : ℝ) ^ 2) = (2 : ℝ) ^ (2 * n) := by
      simp only [Finset.sum_const, one_pow, nsmul_eq_mul, mul_one]
      rw [Finset.card_univ, Fintype.card_prod, Char2Chowla.Part16.card_degreeLT_zmod2]
      push_cast
      rw [← pow_add, two_mul]
    rw [hlhs, hrhs2] at hcs
    have h6 : (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ (6 * n) := by
      rw [← pow_add]
      congr 1
      omega
    calc S ^ 2 ≤ (∑ p : D × D,
            (|Char2Chowla.Part17e.localWalsh P χ p.1.1 p.2.1| : ℝ) ^ 2) * (2 : ℝ) ^ (2 * n) := hcs
      _ ≤ (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (2 * n) :=
          mul_le_mul_of_nonneg_right hrhs1 (by positivity)
      _ = (2 : ℝ) ^ (6 * n) := h6
  have hSnn : 0 ≤ S := Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun t _ => abs_nonneg _))
  have hc : 0 ≤ (2 : ℝ) ^ (3 * n) := by positivity
  have h6' : (2 : ℝ) ^ (6 * n) = ((2 : ℝ) ^ (3 * n)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [h6'] at hSsq
  by_contra hlt
  have hlt' : (2 : ℝ) ^ (3 * n) < S := lt_of_not_ge hlt
  have hpos : 0 < S - (2 : ℝ) ^ (3 * n) := by linarith
  have hpos2 : 0 < S + (2 : ℝ) ^ (3 * n) := by linarith
  have hmul : 0 < (S - (2 : ℝ) ^ (3 * n)) * (S + (2 : ℝ) ^ (3 * n)) := mul_pos hpos hpos2
  have hexp : (S - (2 : ℝ) ^ (3 * n)) * (S + (2 : ℝ) ^ (3 * n)) =
      S ^ 2 - ((2 : ℝ) ^ (3 * n)) ^ 2 := by ring
  linarith



/-! ## S2. The full-modulus Region IV fibre Plancherel bound -/

open Classical in
/-- A sum over `degreeLT 0` has a single term. -/
theorem sum_degreeLT_zero_single (f : Polynomial.degreeLT (ZMod 2) 0 → ℤ) :
    (∑ z : Polynomial.degreeLT (ZMod 2) 0, f z) = f ⟨0, Submodule.zero_mem _⟩ := by
  have huniq : ∀ z : Polynomial.degreeLT (ZMod 2) 0, z = ⟨0, Submodule.zero_mem _⟩ :=
    fun z => Subtype.ext (mem_degreeLT_zero_iff.mp z.2)
  have h : (∑ z : Polynomial.degreeLT (ZMod 2) 0, f z) =
      ∑ _z : Polynomial.degreeLT (ZMod 2) 0, f ⟨0, Submodule.zero_mem _⟩ :=
    Finset.sum_congr rfl (fun z _ => congrArg f (huniq z))
  rw [h, Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]
  simp

open Classical in
/-- For the trivial modulus `1`, `|localWalsh 1 χ x y| = |χ 1 0 0|`. -/
theorem abs_localWalsh_one (χ : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ)
    (x y : (ZMod 2)[X]) :
    |Char2Chowla.Part17e.localWalsh 1 χ x y| = |χ 1 0 0| := by
  unfold Char2Chowla.Part17e.localWalsh
  rw [Polynomial.natDegree_one]
  simp_rw [sum_degreeLT_zero_single]
  simp only [mul_zero]
  rw [abs_mul, abs_mul, Char2Chowla.Part17g.abs_resChar_eq_one, mul_one, mul_one]

set_option maxHeartbeats 4000000 in
open Classical in
/-- **The full-modulus Region IV fibre Plancherel bound.**

With the `L¹` bound `sum_abs_localWalsh_le_cube` on the squarefull part `H` and the uniform-fibre
CRT sum extended to the modulus `D₁ · H`, the factor `2 ^ (H.natDegree)` of
`Part17g.region_IV_fiber_plancherel_bound` disappears. -/
theorem region_IV_fiber_plancherel_bound_fullModulus
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {m y : ℕ} (hm : 1 ≤ m) (hy : 1 ≤ y)
    (F₁ : Polynomial.degreeLT (ZMod 2) m) (hF₁0 : F₁.1 ≠ 0)
    (hK : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree + h₀.natDegree ≤ m / 2)
    (hmA : (m + 1) / 2 ≤ F₁.1.natDegree)
    (hD₁H : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree +
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤ F₁.1.natDegree - (m + 1) / 2)
    (hfrob : Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁.1) :
    |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
      (2 : ℝ) ^ (F₁.1.natDegree + h₀.natDegree) *
        (4 : ℝ) ^ (m / (y + 1)) *
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
  set d : ℕ := F₁.1.natDegree
  set H : (ZMod 2)[X] := Char2Chowla.Part17a.sqfullPart F₁.1
  set M : (ZMod 2)[X] := Char2Chowla.Part17a.sqfreePart F₁.1
  set S' : Finset (ZMod 2)[X] := Char2Chowla.Part17a.irredSupp M
  set mA : ℕ := (m + 1) / 2
  set mB : ℕ := m / 2
  set nA : ℕ := d - mA
  set nB : ℕ := d - mB
  have hmAB : mA + mB = m := by omega
  have hd1 : 1 ≤ d := by omega
  have hF₁monic : F₁.1.Monic := Char2Chowla.Part17a.monic_of_ne_zero hF₁0
  have hM0 : M ≠ 0 := Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1
  have hH0 : H ≠ 0 := Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1
  have hHmonic : H.Monic := Char2Chowla.Part17a.monic_of_ne_zero hH0
  have hfacF : F₁.1 = M * H := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
  have hdegF : d = M.natDegree + H.natDegree := by
    change F₁.1.natDegree = M.natDegree + H.natDegree
    rw [hfacF, Polynomial.natDegree_mul hM0 hH0]
  have hdlt : d < m := Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
  have hK' : H.natDegree ≤ m / 2 := by omega
  have hy1 : 0 < y + 1 := by omega
  have hS'eq : S' = (Char2Chowla.Part17a.irredSupp F₁.1).filter
      (fun P => Char2Chowla.Part17a.mult F₁.1 P = 1) := by
    ext P
    simp only [Finset.mem_filter, S', Char2Chowla.Part17a.irredSupp, Multiset.mem_toFinset,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hM0,
      Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hF₁0]
    constructor
    · rintro ⟨hP, hdvdM⟩
      have hm1 : Char2Chowla.Part17a.mult F₁.1 P = 1 :=
        (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mp hdvdM
      exact ⟨⟨hP, (Char2Chowla.Part17a.dvd_iff_mult_pos hP hF₁0).mpr (by omega)⟩, hm1⟩
    · rintro ⟨⟨hP, _⟩, hm1⟩
      exact ⟨hP, (Char2Chowla.Part17a.prime_dvd_sqfreePart_iff hP).mpr hm1⟩
  have hMprod : M = ∏ P ∈ S', P := by
    rw [hS'eq]
    exact Char2Chowla.Part17a.sqfreePart_eq_prod_filter F₁.1
  have hS'prime : ∀ P ∈ S', Prime P := fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS'monic : ∀ P ∈ S', P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hS'prime P hP).ne_zero
  have hS'deg : ∀ P ∈ S', 1 ≤ P.natDegree := fun P hP => by
    have := Irreducible.natDegree_pos (hS'prime P hP).irreducible
    omega
  have hS'cop : ∀ P ∈ S', ∀ Q ∈ S', P ≠ Q → IsCoprime P Q := by
    intro P hP Q hQ hne
    have hP0 : P ≠ 0 := (hS'prime P hP).ne_zero
    have hQ0 : Q ≠ 0 := (hS'prime Q hQ).ne_zero
    have hrel : IsRelPrime P Q := by
      rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hP0]
      intro D hD1 hD2 hDprime
      have heq1 : D = P := Char2Chowla.Part17a.prime_dvd_prime_eq hDprime (hS'prime P hP) hD1
      have heq2 : D = Q := Char2Chowla.Part17a.prime_dvd_prime_eq hDprime (hS'prime Q hQ) hD2
      exact hne (heq1.symm.trans heq2)
    exact hrel.isCoprime
  have hHnotmem : H ∉ S' := by
    intro hmem
    have hPdvd : H ∣ M := by rw [hMprod]; exact Finset.dvd_prod_of_mem (fun Q => Q) hmem
    obtain ⟨c, hc⟩ := hPdvd
    obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
    change a₀ * M + b₀ * H = 1 at hab
    have hdvd1 : H ∣ a₀ * M + b₀ * H := ⟨a₀ * c + b₀, by rw [hc]; ring⟩
    rw [hab] at hdvd1
    have hHunit : IsUnit H := isUnit_of_dvd_one hdvd1
    obtain ⟨u, hu⟩ := hHunit
    have hu1 : (u : (ZMod 2)[X]) = 1 := by
      rw [Char2Chowla.Part17a.subsingleton_units_zmod2_poly.elim u 1]; rfl
    have hH11 : H = 1 := by rw [← hu, hu1]
    have hprime : Prime H := hS'prime H hmem
    rw [hH11] at hprime
    exact hprime.not_isUnit isUnit_one
  obtain ⟨chiH, chiP, hHper, hHsup, hPall, hfacbox, hW⟩ := hfrob
  let chiH' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun _ => chiH
  let φ : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun A B => chiH A B * ∏ P ∈ S', chiP P A B
  have hterm : ∀ (a : Polynomial.degreeLT (ZMod 2) mA) (b : Polynomial.degreeLT (ZMod 2) mB),
      Char2Chowla.Part17d.boxTermAB h₀ F₁.1 (a.1 + Char2Chowla.Part17d.aShift m)
        (b.1 + Char2Chowla.Part17d.bShift m) =
      ((φ (a.1 + Char2Chowla.Part17d.aShift m) (b.1 + Char2Chowla.Part17d.bShift m) : ℤ) : ℝ) := by
    intro a b
    set F₀ : Char2Chowla.Part16.MonicDeg m :=
      (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm).symm (a, b)
    have hF₀ : Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm F₀ = (a, b) :=
      (Char2Chowla.Part17d.boxFrobeniusSplitEquiv m hm).apply_symm_apply (a, b)
    have h1 : Char2Chowla.Part5.split0 F₀.1 + Char2Chowla.Part17d.aShift m = a.1 :=
      congrArg (fun q : Polynomial.degreeLT (ZMod 2) mA ×
        Polynomial.degreeLT (ZMod 2) mB => q.1.1) hF₀
    have h2 : Char2Chowla.Part5.split1 F₀.1 + Char2Chowla.Part17d.bShift m = b.1 :=
      congrArg (fun q : Polynomial.degreeLT (ZMod 2) mA ×
        Polynomial.degreeLT (ZMod 2) mB => q.2.1) hF₀
    have hA : a.1 + Char2Chowla.Part17d.aShift m = Char2Chowla.Part5.split0 F₀.1 := by
      rw [← h1, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    have hB : b.1 + Char2Chowla.Part17d.bShift m = Char2Chowla.Part5.split1 F₀.1 := by
      rw [← h2, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [hA, hB, ← Char2Chowla.Part17d.boxTerm_eq_boxTermAB m h₀ F₀ F₁]
    unfold Char2Chowla.Part16.boxTerm
    have hfac := hfacbox F₀
    dsimp only [φ]
    rw [hfac]
  set T : ℤ := ∑ a : Polynomial.degreeLT (ZMod 2) mA, ∑ b : Polynomial.degreeLT (ZMod 2) mB,
    φ (a.1 + Char2Chowla.Part17d.aShift m) (b.1 + Char2Chowla.Part17d.bShift m)
  have hT : (∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁) =
      (T : ℝ) := by
    rw [Char2Chowla.Part17d.sum_boxTerm_eq_sum_frobBox m hm h₀ F₁]
    dsimp only [T]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))
  have hφper : ∀ A B, φ A B = φ (A %ₘ F₁.1) (B %ₘ F₁.1) := by
    intro A B
    dsimp only [φ]
    have hdvdH : H ∣ F₁.1 := ⟨M, hfacF.trans (mul_comm M H)⟩
    have hH1 : chiH A B = chiH (A %ₘ F₁.1) (B %ₘ F₁.1) := by
      calc chiH A B = chiH (A %ₘ H) (B %ₘ H) := hHper A B
        _ = chiH ((A %ₘ F₁.1) %ₘ H) ((B %ₘ F₁.1) %ₘ H) := by
            have h1 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd hHmonic hdvdH (a := A)
            have h2 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd hHmonic hdvdH (a := B)
            rw [h1, h2]
        _ = chiH (A %ₘ F₁.1) (B %ₘ F₁.1) := (hHper (A %ₘ F₁.1) (B %ₘ F₁.1)).symm
    have hP1 : (∏ P ∈ S', chiP P A B) = ∏ P ∈ S', chiP P (A %ₘ F₁.1) (B %ₘ F₁.1) := by
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have hdvdP : P ∣ F₁.1 := by
        have h1 : P ∣ M := by rw [hMprod]; exact Finset.dvd_prod_of_mem (fun Q => Q) hP
        exact dvd_trans h1 ⟨H, hfacF⟩
      calc chiP P A B = chiP P (A %ₘ P) (B %ₘ P) := (hPall P hP).1 A B
        _ = chiP P ((A %ₘ F₁.1) %ₘ P) ((B %ₘ F₁.1) %ₘ P) := by
            have h1 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS'monic P hP) hdvdP
              (a := A)
            have h2 := Char2Chowla.Part17e.modByMonic_modByMonic_of_dvd (hS'monic P hP) hdvdP
              (a := B)
            rw [h1, h2]
        _ = chiP P (A %ₘ F₁.1) (B %ₘ F₁.1) := ((hPall P hP).1 (A %ₘ F₁.1) (B %ₘ F₁.1)).symm
    rw [hH1, hP1]
  set R : ℤ := ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
    Char2Chowla.Part17g.walsh2 F₁.1 φ v.1 w.1 *
      Char2Chowla.Part17d.resChar F₁.1 (v.1 * Char2Chowla.Part17d.aShift m) *
      Char2Chowla.Part17d.resChar F₁.1 (w.1 * Char2Chowla.Part17d.bShift m)
  have hinvZ : (2 : ℤ) ^ (2 * d) * T = (2 : ℤ) ^ (mA + mB) * R :=
    Char2Chowla.Part17g.two_pow_mul_sum_frobBox_fourier hF₁monic hd1 φ hφper hmA (by omega : mB ≤ d)
      (Char2Chowla.Part17d.aShift m) (Char2Chowla.Part17d.bShift m)
  have hinv : (2 : ℝ) ^ (2 * d) * (T : ℝ) = (2 : ℝ) ^ (mA + mB) * (R : ℝ) := by
    have h := congrArg (Int.cast (R := ℝ)) hinvZ
    push_cast at h
    exact h
  have hwalsh : ∃ e : (ZMod 2)[X] → (ZMod 2)[X],
      (∀ P ∈ S', ∃ Q, (e P * Q) %ₘ P = 1) ∧
      (1 ≤ H.natDegree → ∃ Q, (e H * Q) %ₘ H = 1) ∧
      ∀ v w : (ZMod 2)[X], |Char2Chowla.Part17g.walsh2 F₁.1 φ v w| ≤
        |Char2Chowla.Part17e.localWalsh H chiH' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| *
          ∏ P ∈ S',
            |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := by
    by_cases hH1' : 1 ≤ H.natDegree
    · let χ' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P => if P = H then chiH else chiP P
      have hmonic' : ∀ P ∈ insert H S', P.Monic := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hHmonic
        · exact hS'monic P hP'
      have hdeg' : ∀ P ∈ insert H S', 1 ≤ P.natDegree := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hH1'
        · exact hS'deg P hP'
      have hcop' : ∀ P ∈ insert H S', ∀ Q ∈ insert H S', P ≠ Q → IsCoprime P Q := by
        intro P hP Q hQ hne
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact absurd rfl hne
          · have hQdvdM : Q ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R) hQ'
            obtain ⟨c, hc⟩ := hQdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨b₀, a₀ * c, ?_⟩
            rw [hc] at hab
            linear_combination hab
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · have hPdvdM : P ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R) hP'
            obtain ⟨c, hc⟩ := hPdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨a₀ * c, b₀, ?_⟩
            rw [hc] at hab
            linear_combination hab
          · exact hS'cop P hP' Q hQ' hne
      have hper' : ∀ P ∈ insert H S', ∀ A B, χ' P A B = χ' P (A %ₘ P) (B %ₘ P) := by
        intro P hP A B
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · simp only [χ', ↓reduceIte]; exact hHper A B
        · have hne : P ≠ H := fun h => hHnotmem (h ▸ hP')
          simp only [χ', hne, ↓reduceIte]; exact (hPall P hP').1 A B
      have hprod' : ∏ P ∈ insert H S', P = F₁.1 := by
        rw [Finset.prod_insert hHnotmem, ← hMprod, hfacF, mul_comm]
      have hχ'prod : ∀ A B, ∏ P ∈ insert H S', χ' P A B = φ A B := by
        intro A B
        rw [Finset.prod_insert hHnotmem]
        dsimp only [χ', φ]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have hne : P ≠ H := fun h => hHnotmem (h ▸ hP)
        simp only [hne, ↓reduceIte]
      obtain ⟨e, he, hfac'⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization
        (insert H S') χ' hmonic' hdeg' hcop' hper'
      refine ⟨e, fun P hP => he P (Finset.mem_insert_of_mem hP),
        fun _ => he H (Finset.mem_insert_self H S'), fun v w => ?_⟩
      have hcw : Char2Chowla.Part17g.walsh2 F₁.1 φ v w =
          Char2Chowla.Part17e.crtWalsh (insert H S') χ' v w := by
        unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh
        have hdeg'2 : F₁.1.natDegree = (∏ P ∈ insert H S', P).natDegree :=
          congrArg Polynomial.natDegree hprod'.symm
        rw [hdeg'2, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [hχ'prod a.1 b.1]
        exact (congrArg (fun q : (ZMod 2)[X] =>
          φ a.1 b.1 * Char2Chowla.Part17d.resChar q (v * a.1) *
            Char2Chowla.Part17d.resChar q (w * b.1)) hprod').symm
      rw [hcw, hfac' v w, Finset.prod_insert hHnotmem, abs_mul, Finset.abs_prod]
      have hHfac : |Char2Chowla.Part17e.localWalsh H χ' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| =
          |Char2Chowla.Part17e.localWalsh H chiH' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| := by
        have hχH : χ' H = chiH := by dsimp only [χ']; simp
        unfold Char2Chowla.Part17e.localWalsh
        simp_rw [hχH]
        rfl
      have hS'eq' : (∏ P ∈ S',
          |Char2Chowla.Part17e.localWalsh P χ' ((v * e P) %ₘ P) ((w * e P) %ₘ P)|) =
          ∏ P ∈ S', |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| := by
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have hne : P ≠ H := fun h => hHnotmem (h ▸ hP)
        have hP'' : χ' P = chiP P := funext (fun X => funext (fun Y => by
          dsimp only [χ']
          simp only [hne, ↓reduceIte]))
        unfold Char2Chowla.Part17e.localWalsh
        rw [hP'']
      rw [hHfac, hS'eq']
    · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
      set c₀ : ℤ := chiH 0 0
      have hφ1 : ∀ A B, φ A B = c₀ * ∏ P ∈ S', chiP P A B := by
        intro A B
        dsimp only [φ]
        have hH0' : chiH A B = c₀ := by
          have hHper' : chiH A B = chiH (A %ₘ H) (B %ₘ H) := hHper A B
          rw [hHper', hH11, Polynomial.modByMonic_one, Polynomial.modByMonic_one]
        rw [hH0']
      have hMeq : ∏ P ∈ S', P = F₁.1 := by rw [← hMprod, hfacF, hH11, mul_one]
      obtain ⟨e, he, hfac'⟩ := Char2Chowla.Part17e.crt_product_walsh_factorization S' chiP
        hS'monic hS'deg hS'cop (fun P hP => (hPall P hP).1)
      refine ⟨e, he, fun h => absurd h (by omega), fun v w => ?_⟩
      have hcw : Char2Chowla.Part17g.walsh2 F₁.1 φ v w =
          c₀ * Char2Chowla.Part17e.crtWalsh S' chiP v w := by
        unfold Char2Chowla.Part17g.walsh2 Char2Chowla.Part17e.crtWalsh
        have hMdeg : F₁.1.natDegree = (∏ P ∈ S', P).natDegree :=
          congrArg Polynomial.natDegree hMeq.symm
        rw [hMdeg, Finset.sum_comm]
        have h1 : (∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
            ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              φ a.1 b.1 * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) =
            ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              c₀ * ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                  Char2Chowla.Part17d.resChar F₁.1 (w * b.1) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [hφ1 a.1 b.1]
          ring
        rw [h1]
        have h2 : (∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
            c₀ * ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                Char2Chowla.Part17d.resChar F₁.1 (w * b.1)) =
            c₀ * ∑ a : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
              ∑ b : Polynomial.degreeLT (ZMod 2) (∏ P ∈ S', P).natDegree,
                (∏ P ∈ S', chiP P a.1 b.1) * Char2Chowla.Part17d.resChar F₁.1 (v * a.1) *
                  Char2Chowla.Part17d.resChar F₁.1 (w * b.1) := by
          rw [Finset.mul_sum]
        rw [h2, hMeq]
      rw [hcw, hfac' v w, abs_mul, Finset.abs_prod]
      have hc₀ : |c₀| =
          |Char2Chowla.Part17e.localWalsh H chiH' ((v * e H) %ₘ H) ((w * e H) %ₘ H)| := by
        rw [hH11, abs_localWalsh_one]
      rw [hc₀]
  obtain ⟨e, he, heH, hwalsh⟩ := hwalsh
  let g : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P v w =>
    |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)|
  let gH : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun v w =>
    |Char2Chowla.Part17e.localWalsh H chiH' ((v * e H) %ₘ H) ((w * e H) %ₘ H)|
  set Bad : Finset (ZMod 2)[X] := S'.filter (fun P => P ∣ h₀)
  set D₁ : Finset (ZMod 2)[X] := S'.filter (fun P => ¬ (P ∣ h₀) ∧ P.natDegree ≤ y)
  set D₂ : Finset (ZMod 2)[X] := S'.filter (fun P => ¬ (P ∣ h₀) ∧ ¬ (P.natDegree ≤ y))
  set sumBad : ℕ := ∑ P ∈ Bad, P.natDegree
  set sumD₁ : ℕ := ∑ P ∈ D₁, P.natDegree
  set sumD₂ : ℕ := ∑ P ∈ D₂, P.natDegree
  have hS'split : S' = Bad ∪ (D₁ ∪ D₂) := by
    ext P
    simp only [Bad, D₁, D₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hP
      by_cases hp : P ∣ h₀
      · exact Or.inl ⟨hP, hp⟩
      · by_cases hq : P.natDegree ≤ y
        · exact Or.inr (Or.inl ⟨hP, hp, hq⟩)
        · exact Or.inr (Or.inr ⟨hP, hp, hq⟩)
    · rintro (⟨hP, _⟩ | ⟨hP, _, _⟩ | ⟨hP, _, _⟩) <;> exact hP
  have hdisj1 : Disjoint Bad (D₁ ∪ D₂) := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    simp only [Bad, D₁, D₂, Finset.mem_filter, Finset.mem_union] at hP1 hP2
    rcases hP2 with h2 | h2
    · exact h2.2.1 hP1.2
    · exact h2.2.1 hP1.2
  have hdisj2 : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    simp only [D₁, D₂, Finset.mem_filter] at hP1 hP2
    exact hP2.2.2 hP1.2.2
  have hsumS' : sumBad + sumD₁ + sumD₂ = ∑ P ∈ S', P.natDegree := by
    rw [hS'split, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    dsimp only [sumBad, sumD₁, sumD₂]
    ring
  have hsumM : ∑ P ∈ S', P.natDegree = M.natDegree := by
    have h1 : M.natDegree = (∏ P ∈ S', P).natDegree := congrArg Polynomial.natDegree hMprod
    rw [h1, Polynomial.natDegree_prod_of_monic S' (fun P => P) hS'monic]
  have hpb : ∀ v w : (ZMod 2)[X], ∏ P ∈ S', g P v w ≤
      (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        ∏ P ∈ D₁, g P v w := by
    intro v w
    rw [Char2Chowla.Part17g.prod_split_three S' (fun P => P ∣ h₀) (fun P => P.natDegree ≤ y)
      (fun P => g P v w)]
    have hBad : ∏ P ∈ Bad, g P v w ≤ (2 : ℤ) ^ (2 * sumBad) := by
      calc ∏ P ∈ Bad, g P v w ≤ ∏ P ∈ Bad, (2 : ℤ) ^ (2 * P.natDegree) :=
            Finset.prod_le_prod₀ (fun P _ => abs_nonneg _) (fun P hP => by
              show |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
                (2 : ℤ) ^ (2 * P.natDegree)
              exact Char2Chowla.Part17g.abs_localWalsh_le_card_sq chiP
                ((hPall P (Finset.mem_filter.mp hP).1).2) ((v * e P) %ₘ P) ((w * e P) %ₘ P))
        _ = (2 : ℤ) ^ (∑ P ∈ Bad, 2 * P.natDegree) :=
            Finset.prod_pow_eq_pow_sum Bad (fun P => 2 * P.natDegree) 2
        _ = (2 : ℤ) ^ (2 * sumBad) := by rw [← Finset.mul_sum]
    have hD₂b : ∏ P ∈ D₂, g P v w ≤ (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) := by
      calc ∏ P ∈ D₂, g P v w ≤ ∏ P ∈ D₂, (4 * (2 : ℤ) ^ P.natDegree) :=
            Finset.prod_le_prod₀ (fun P _ => abs_nonneg _) (fun P hP => by
              obtain ⟨hP, hnot, _⟩ := Finset.mem_filter.mp hP
              have hb : Char2Chowla.Part17g.LocalWalshBounds P chiP := hW P hP hnot
              show |Char2Chowla.Part17e.localWalsh P chiP ((v * e P) %ₘ P) ((w * e P) %ₘ P)| ≤
                4 * (2 : ℤ) ^ P.natDegree
              exact Char2Chowla.Part17g.abs_localWalsh_le_four (hS'monic P hP) (hS'deg P hP)
                (hS'prime P hP).irreducible chiP hb ((v * e P) %ₘ P) ((w * e P) %ₘ P))
        _ = (∏ _P ∈ D₂, (4 : ℤ)) * ∏ P ∈ D₂, (2 : ℤ) ^ P.natDegree := Finset.prod_mul_distrib
        _ = (4 : ℤ) ^ D₂.card * (2 : ℤ) ^ sumD₂ := by
            rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum D₂ (fun P => P.natDegree) 2]
    have h12 : (∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w) ≤
        (2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w) :=
      mul_le_mul_of_nonneg_right hBad (Finset.prod_nonneg (fun P _ => abs_nonneg _))
    have h123 : ((∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w)) * (∏ P ∈ D₂, g P v w) ≤
        ((2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w)) *
          ((4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)) :=
      mul_le_mul h12 hD₂b (Finset.prod_nonneg (fun P _ => abs_nonneg _))
        (mul_nonneg (by positivity) (Finset.prod_nonneg (fun P _ => abs_nonneg _)))
    calc ((∏ P ∈ Bad, g P v w) * (∏ P ∈ D₁, g P v w)) * (∏ P ∈ D₂, g P v w)
        ≤ ((2 : ℤ) ^ (2 * sumBad) * (∏ P ∈ D₁, g P v w)) *
            ((4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)) := h123
      _ = (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            ∏ P ∈ D₁, g P v w := by ring
  have hprod_bound : ∀ v w : (ZMod 2)[X], gH v w * ∏ P ∈ S', g P v w ≤
      (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        (gH v w * ∏ P ∈ D₁, g P v w) := by
    intro v w
    have hgnn : 0 ≤ gH v w := abs_nonneg _
    calc gH v w * ∏ P ∈ S', g P v w
        ≤ gH v w * ((2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            ∏ P ∈ D₁, g P v w) := mul_le_mul_of_nonneg_left (hpb v w) hgnn
      _ = (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
            (gH v w * ∏ P ∈ D₁, g P v w) := by ring
  have hδ₁ : (∏ P ∈ D₁, P).natDegree = sumD₁ := by
    rw [Polynomial.natDegree_prod_of_monic D₁ (fun P => P)
      (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)]
  have hδ₁sm : sumD₁ ≤ (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree := by
    have hdvd : ∏ P ∈ D₁, P ∣ Char2Chowla.Part17a.smoothAllPart y F₁.1 := by
      unfold Char2Chowla.Part17a.smoothAllPart
      rw [Char2Chowla.Part17a.prod_primes_dvd_iff D₁
        (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1)]
      intro P hP
      obtain ⟨hP', _, hdeg⟩ := Finset.mem_filter.mp hP
      have hmem : P ∈ (Char2Chowla.Part17a.irredSupp F₁.1).filter
          (fun P => P.natDegree ≤ y) := by
        refine Finset.mem_filter.mpr ⟨?_, hdeg⟩
        rw [hS'eq] at hP'
        exact (Finset.mem_filter.mp hP').1
      exact Finset.dvd_prod_of_mem (fun Q => Q) hmem
    obtain ⟨Q, hQ⟩ := hdvd
    have hsm0 : Char2Chowla.Part17a.smoothAllPart y F₁.1 ≠ 0 := by
      unfold Char2Chowla.Part17a.smoothAllPart
      refine Finset.prod_ne_zero_iff.mpr (fun P hP =>
        (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
    have hD₁monic : (∏ P ∈ D₁, P).Monic :=
      monic_prod_of_monic D₁ (fun P => P) (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hsm0 hQ
    have hdegQ : (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree =
        (∏ P ∈ D₁, P).natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hD₁monic.ne_zero hQ0]
    omega
  have hD₁HdegA : H.natDegree + sumD₁ ≤ nA := by omega
  have hD₁HdegB : H.natDegree + sumD₁ ≤ nB := by omega
  have hδ₁nA : sumD₁ ≤ nA := by omega
  have hδ₁nB : sumD₁ ≤ nB := by omega
  -- the `L¹` bound on the `H`-block
  have hLH : (∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
        |Char2Chowla.Part17e.localWalsh H chiH' u.1 t.1|) ≤ (2 : ℤ) ^ (3 * H.natDegree) := by
    by_cases hH1' : 1 ≤ H.natDegree
    · have h := sum_abs_localWalsh_le_cube hHmonic hH1' (fun _ => chiH) hHsup
      exact_mod_cast h
    · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
      rw [hH11, Polynomial.natDegree_one]
      simp_rw [abs_localWalsh_one, sum_degreeLT_zero_single]
      simpa using hHsup 0 0
  have hfib : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
      gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1) ≤
      (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
        ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
    by_cases hH1' : 1 ≤ H.natDegree
    · have hHne : H ∉ D₁ := fun h => hHnotmem (Finset.mem_filter.mp h).1
      have hinsdeg : (∏ P ∈ insert H D₁, P).natDegree = H.natDegree + sumD₁ := by
        rw [Finset.prod_insert hHne,
          Polynomial.natDegree_mul hH0
            (Finset.prod_ne_zero_iff.mpr (fun P hP =>
              (hS'prime P (Finset.mem_filter.mp hP).1).ne_zero)),
          hδ₁]
      have hmonic'' : ∀ P ∈ insert H D₁, P.Monic := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hHmonic
        · exact hS'monic P (Finset.mem_filter.mp hP').1
      have hdeg'' : ∀ P ∈ insert H D₁, 1 ≤ P.natDegree := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact hH1'
        · exact hS'deg P (Finset.mem_filter.mp hP').1
      have hcop'' : ∀ P ∈ insert H D₁, ∀ Q ∈ insert H D₁, P ≠ Q → IsCoprime P Q := by
        intro P hP Q hQ hne
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · exact absurd rfl hne
          · have hQdvdM : Q ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R)
                (Finset.mem_filter.mp hQ').1
            obtain ⟨c, hc⟩ := hQdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨b₀, a₀ * c, ?_⟩
            rw [hc] at hab
            linear_combination hab
        · rcases Finset.mem_insert.mp hQ with rfl | hQ'
          · have hPdvdM : P ∣ M := by
              rw [hMprod]; exact Finset.dvd_prod_of_mem (fun R => R)
                (Finset.mem_filter.mp hP').1
            obtain ⟨c, hc⟩ := hPdvdM
            obtain ⟨a₀, b₀, hab⟩ := Char2Chowla.Part17a.isCoprime_sqfreePart_sqfullPart F₁.1
            change a₀ * M + b₀ * H = 1 at hab
            refine ⟨a₀ * c, b₀, ?_⟩
            rw [hc] at hab
            linear_combination hab
          · exact hS'cop P (Finset.mem_filter.mp hP').1 Q (Finset.mem_filter.mp hQ').1 hne
      have he'' : ∀ P ∈ insert H D₁, ∃ Q, (e P * Q) %ₘ P = 1 := by
        intro P hP
        rcases Finset.mem_insert.mp hP with rfl | hP'
        · exact heH hH1'
        · exact he P (Finset.mem_filter.mp hP').1
      let χ'' : (ZMod 2)[X] → (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun P =>
        if P = H then chiH else chiP P
      have hχH : χ'' H = chiH := by dsimp only [χ'']; simp
      have hLw : ∀ u t : (ZMod 2)[X],
          |Char2Chowla.Part17e.localWalsh H χ'' u t| =
            |Char2Chowla.Part17e.localWalsh H chiH' u t| := by
        intro u t
        unfold Char2Chowla.Part17e.localWalsh
        simp_rw [hχH]
        rfl
      have hLw' : ∀ P ∈ D₁, ∀ u t : (ZMod 2)[X],
          |Char2Chowla.Part17e.localWalsh P χ'' u t| =
            |Char2Chowla.Part17e.localWalsh P chiP u t| := by
        intro P hP u t
        have hne : P ≠ H := fun h => hHne (h ▸ hP)
        have hP'' : χ'' P = chiP P := funext (fun X => funext (fun Y => by
          dsimp only [χ'']
          simp only [hne, ↓reduceIte]))
        unfold Char2Chowla.Part17e.localWalsh
        simp_rw [hP'']
      have hnA' : (∏ P ∈ insert H D₁, P).natDegree ≤ nA := by
        calc (∏ P ∈ insert H D₁, P).natDegree = H.natDegree + sumD₁ := hinsdeg
          _ ≤ nA := hD₁HdegA
      have hnB' : (∏ P ∈ insert H D₁, P).natDegree ≤ nB := by
        calc (∏ P ∈ insert H D₁, P).natDegree = H.natDegree + sumD₁ := hinsdeg
          _ ≤ nB := hD₁HdegB
      have h := Char2Chowla.Part17g.sum_prod_unit_modByMonic_two (insert H D₁)
        hmonic'' hdeg'' hcop'' e he'' hnA' hnB'
        (fun P u t => |Char2Chowla.Part17e.localWalsh P χ'' u t|)
      rw [hinsdeg] at h
      have hlhs : (∑ v : Polynomial.degreeLT (ZMod 2) nA,
          ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            ∏ P ∈ insert H D₁,
              |Char2Chowla.Part17e.localWalsh P χ'' ((v.1 * e P) %ₘ P) ((w.1 * e P) %ₘ P)|) =
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1 := by
        refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
        rw [Finset.prod_insert hHne]
        have h1 : |Char2Chowla.Part17e.localWalsh H χ'' ((v.1 * e H) %ₘ H) ((w.1 * e H) %ₘ H)| =
            gH v.1 w.1 := hLw _ _
        rw [h1]
        exact congrArg (gH v.1 w.1 * ·)
          (Finset.prod_congr rfl (fun P hP => hLw' P hP _ _))
      have hrhs : (∏ P ∈ insert H D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |Char2Chowla.Part17e.localWalsh P χ'' u.1 t.1|) =
          (∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
              |Char2Chowla.Part17e.localWalsh H chiH' u.1 t.1|) *
          ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
              |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
        rw [Finset.prod_insert hHne]
        have h1 : (∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
              |Char2Chowla.Part17e.localWalsh H χ'' u.1 t.1|) =
            ∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
                |Char2Chowla.Part17e.localWalsh H chiH' u.1 t.1| :=
          Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t _ => hLw u.1 t.1))
        have h2 : (∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
              |Char2Chowla.Part17e.localWalsh P χ'' u.1 t.1|) =
            ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| :=
          Finset.prod_congr rfl (fun P hP => Finset.sum_congr rfl (fun u _ =>
            Finset.sum_congr rfl (fun t _ => hLw' P hP u.1 t.1)))
        rw [h1, h2]
      rw [hlhs, hrhs] at h
      calc (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)
          = (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) *
              ((∑ u : Polynomial.degreeLT (ZMod 2) H.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) H.natDegree,
                  |Char2Chowla.Part17e.localWalsh H chiH' u.1 t.1|) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|) := h
        _ ≤ (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) *
              ((2 : ℤ) ^ (3 * H.natDegree) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hLH (Finset.prod_nonneg (fun P _ =>
                Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun t _ => abs_nonneg _)))))
              (by positivity)
        _ = (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by ring
    · have hH11 : H = 1 := Polynomial.eq_one_of_monic_natDegree_zero hHmonic (by omega)
      have h0 : (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) =
          (2 : ℤ) ^ (nA + nB - 2 * sumD₁) := by
        rw [hH11, Polynomial.natDegree_one]
        simp
      have h3 : (2 : ℤ) ^ (3 * H.natDegree) = 1 := by
        rw [hH11, Polynomial.natDegree_one]
        simp
      have hgH1 : ∀ v w : (ZMod 2)[X], gH v w ≤ 1 := by
        intro v w
        dsimp only [gH]
        rw [hH11, abs_localWalsh_one]
        exact hHsup 0 0
      have hnA' : (∏ P ∈ D₁, P).natDegree ≤ nA := by
        calc (∏ P ∈ D₁, P).natDegree = sumD₁ := hδ₁
          _ ≤ nA := hδ₁nA
      have hnB' : (∏ P ∈ D₁, P).natDegree ≤ nB := by
        calc (∏ P ∈ D₁, P).natDegree = sumD₁ := hδ₁
          _ ≤ nB := hδ₁nB
      have h := Char2Chowla.Part17g.sum_prod_unit_modByMonic_two D₁
        (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
        (fun P hP => hS'deg P (Finset.mem_filter.mp hP).1)
        (fun P hP Q hQ hne => hS'cop P (Finset.mem_filter.mp hP).1 Q (Finset.mem_filter.mp hQ).1 hne)
        e (fun P hP => he P (Finset.mem_filter.mp hP).1) hnA' hnB'
        (fun P u t => |Char2Chowla.Part17e.localWalsh P chiP u t|)
      rw [hδ₁] at h
      calc (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)
          ≤ ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              (1 : ℤ) * ∏ P ∈ D₁, g P v.1 w.1 := by
            refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => ?_))
            exact mul_le_mul_of_nonneg_right (hgH1 v.1 w.1)
              (Finset.prod_nonneg (fun P _ => abs_nonneg _))
        _ = ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
              ∏ P ∈ D₁, |Char2Chowla.Part17e.localWalsh P chiP ((v.1 * e P) %ₘ P)
                ((w.1 * e P) %ₘ P)| := by
            refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => one_mul _))
        _ = (2 : ℤ) ^ (nA + nB - 2 * sumD₁) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := h
        _ = (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
              ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
                ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                  |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by
            rw [h0, h3, mul_one]
  set K : ℤ := ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
    ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
      |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|
  have hK : (K : ℝ) ≤ (2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁) := by
    have h1 : (K : ℝ) ≤ ∏ P ∈ D₁, ((2 / 3 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree)) := by
      have hcast : (K : ℝ) = ∏ P ∈ D₁,
          (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
            ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
              |((Char2Chowla.Part17e.localWalsh P chiP u.1 t.1 : ℤ) : ℝ)|) := by
        dsimp only [K]
        push_cast
        rfl
      rw [hcast]
      have hpt : ∀ P ∈ D₁, (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            |((Char2Chowla.Part17e.localWalsh P chiP u.1 t.1 : ℤ) : ℝ)|) ≤
          (2 / 3 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
        intro P hP
        obtain ⟨hP, hnot, _⟩ := Finset.mem_filter.mp hP
        have hb : Char2Chowla.Part17g.LocalWalshBounds P chiP := hW P hP hnot
        exact Char2Chowla.Part17g.sum_abs_localWalsh_le (hS'monic P hP) (hS'deg P hP)
          (hS'prime P hP).irreducible chiP hb
      refine Finset.prod_le_prod₀
        (fun P _ => Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun t _ => abs_nonneg _)))
        (fun P hP => hpt P hP)
    rw [Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_pow_eq_pow_sum D₁ (fun P => 3 * P.natDegree) 2] at h1
    have h2 : (∑ P ∈ D₁, 3 * P.natDegree) = 3 * sumD₁ := by rw [← Finset.mul_sum]
    rw [h2] at h1
    exact h1
  set W : ℤ := ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
    |Char2Chowla.Part17g.walsh2 F₁.1 φ v.1 w.1|
  have hsumZ : W ≤ (2 : ℤ) ^ (2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) +
      3 * H.natDegree) * (4 : ℤ) ^ (D₂.card) * K := by
    have h1 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
        |Char2Chowla.Part17g.walsh2 F₁.1 φ v.1 w.1|) ≤
        ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          gH v.1 w.1 * ∏ P ∈ S', g P v.1 w.1 := by
      refine Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => hwalsh v.1 w.1))
    have h2 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
        gH v.1 w.1 * ∏ P ∈ S', g P v.1 w.1) ≤
        (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1 := by
      set C : ℤ := (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂)
      have h2' : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          gH v.1 w.1 * ∏ P ∈ S', g P v.1 w.1) ≤
          ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            (C * (gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)) :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun w _ => hprod_bound v.1 w.1))
      have h3 : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          C * (gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)) =
          C * ∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1 := by
        have h3a : (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
            C * (gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1)) =
            ∑ v : Polynomial.degreeLT (ZMod 2) nA,
              C * ∑ w : Polynomial.degreeLT (ZMod 2) nB,
                gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1 :=
          Finset.sum_congr rfl (fun v _ =>
            (Finset.mul_sum Finset.univ (fun w : Polynomial.degreeLT (ZMod 2) nB =>
              gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1) C).symm)
        exact h3a.trans ((Finset.mul_sum Finset.univ
          (fun v : Polynomial.degreeLT (ZMod 2) nA =>
            ∑ w : Polynomial.degreeLT (ZMod 2) nB, gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1) C).symm)
      exact h2'.trans (le_of_eq h3)
    have h3 : (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        (∑ v : Polynomial.degreeLT (ZMod 2) nA, ∑ w : Polynomial.degreeLT (ZMod 2) nB,
          gH v.1 w.1 * ∏ P ∈ D₁, g P v.1 w.1) ≤
        (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
          ((2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) * K) :=
      mul_le_mul_of_nonneg_left hfib (by positivity)
    have h4 : (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
        ((2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) * K) =
        (2 : ℤ) ^ (2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) +
          3 * H.natDegree) * (4 : ℤ) ^ (D₂.card) * K := by
      dsimp only [K]
      have h5 : (2 : ℤ) ^ (2 * sumBad) * (4 : ℤ) ^ (D₂.card) * (2 : ℤ) ^ (sumD₂) *
          ((2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree) *
            ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1|) =
          ((2 : ℤ) ^ (2 * sumBad) * (2 : ℤ) ^ (sumD₂) *
            (2 : ℤ) ^ (nA + nB - 2 * (H.natDegree + sumD₁)) * (2 : ℤ) ^ (3 * H.natDegree)) *
            (4 : ℤ) ^ (D₂.card) *
            ∏ P ∈ D₁, ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
              ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
                |Char2Chowla.Part17e.localWalsh P chiP u.1 t.1| := by ring
      rw [h5, ← pow_add, ← pow_add, ← pow_add]
    exact h1.trans (h2.trans (h3.trans (le_of_eq h4)))
  have hsumR : (W : ℝ) ≤
      (2 : ℝ) ^ (2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) +
        3 * H.natDegree) *
        (4 : ℝ) ^ (D₂.card) * (K : ℝ) := by
    exact_mod_cast hsumZ
  have habsT : |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) / (2 : ℝ) ^ (2 * d) := by
    have h1 : (2 : ℝ) ^ (2 * d) * |(T : ℝ)| = (2 : ℝ) ^ (mA + mB) * |(R : ℝ)| := by
      have h := congrArg (abs : ℝ → ℝ) hinv
      rw [abs_mul, abs_mul] at h
      have hp1 : |(2 : ℝ) ^ (2 * d)| = (2 : ℝ) ^ (2 * d) := abs_of_pos (pow_pos (by norm_num) _)
      have hp2 : |(2 : ℝ) ^ (mA + mB)| = (2 : ℝ) ^ (mA + mB) :=
        abs_of_pos (pow_pos (by norm_num) _)
      rw [hp1, hp2] at h
      exact h
    have h2 : |(R : ℝ)| ≤ (W : ℝ) := by
      have h := Char2Chowla.Part17g.abs_sum_walsh2_phase_le (M := F₁.1) (n₁ := nA) (n₂ := nB) φ
        (Char2Chowla.Part17d.aShift m) (Char2Chowla.Part17d.bShift m)
      dsimp only [R, W]
      rw [← Int.cast_abs]
      exact Int.cast_le.mpr h
    have h3 : (2 : ℝ) ^ (2 * d) * |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) := by
      calc (2 : ℝ) ^ (2 * d) * |(T : ℝ)| = (2 : ℝ) ^ (mA + mB) * |(R : ℝ)| := h1
        _ ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * d) := pow_pos (by norm_num) _
    rw [le_div_iff₀ hpos]
    calc |(T : ℝ)| * (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (2 * d) * |(T : ℝ)| := mul_comm _ _
      _ ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) := h3
  have hfinal : |(T : ℝ)| ≤
      (2 : ℝ) ^ (d + sumBad) * (4 : ℝ) ^ (D₂.card) * (2 / 3 : ℝ) ^ (D₁.card) := by
    set E : ℕ := 2 * sumBad + sumD₂ + (nA + nB - 2 * (H.natDegree + sumD₁)) +
      3 * H.natDegree
    have hE : mA + mB + E + 3 * sumD₁ = 2 * d + (d + sumBad) := by omega
    calc |(T : ℝ)| ≤ (2 : ℝ) ^ (mA + mB) * (W : ℝ) / (2 : ℝ) ^ (2 * d) := habsT
      _ ≤ (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) * (K : ℝ)) /
            (2 : ℝ) ^ (2 * d) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsumR (pow_nonneg (by norm_num) _))
            (pow_nonneg (by norm_num) _)
      _ ≤ (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) *
            ((2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁))) / (2 : ℝ) ^ (2 * d) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hK (mul_nonneg (pow_nonneg (by norm_num) _)
                (pow_nonneg (by norm_num) _)))
              (pow_nonneg (by norm_num) _))
            (pow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (d + sumBad) * (4 : ℝ) ^ (D₂.card) *
            (2 / 3 : ℝ) ^ (D₁.card) := by
          have h5 : (2 : ℝ) ^ (mA + mB) * ((2 : ℝ) ^ E * (4 : ℝ) ^ (D₂.card) *
              ((2 / 3 : ℝ) ^ (D₁.card) * (2 : ℝ) ^ (3 * sumD₁))) / (2 : ℝ) ^ (2 * d) =
              ((2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) / (2 : ℝ) ^ (2 * d)) *
                (4 : ℝ) ^ (D₂.card) * (2 / 3 : ℝ) ^ (D₁.card) := by ring
          rw [h5]
          have h6 : (2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) /
              (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (d + sumBad) := by
            have h2d : (2 : ℝ) ^ (2 * d) ≠ 0 := pow_ne_zero _ (by norm_num)
            have hE' : (2 : ℝ) ^ (mA + mB) * (2 : ℝ) ^ E * (2 : ℝ) ^ (3 * sumD₁) =
                (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (d + sumBad) := by
              rw [← pow_add, ← pow_add, hE, pow_add]
            rw [hE']
            have h6a : (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (d + sumBad) / (2 : ℝ) ^ (2 * d) =
                (2 : ℝ) ^ (d + sumBad) * (2 : ℝ) ^ (2 * d) / (2 : ℝ) ^ (2 * d) := by
              rw [mul_comm ((2 : ℝ) ^ (2 * d)) ((2 : ℝ) ^ (d + sumBad))]
            exact h6a.trans (mul_div_cancel_right₀ _ h2d)
          rw [h6]
  have hsumBad_le : sumBad ≤ h₀.natDegree := by
    set G₀ : (ZMod 2)[X] := ∏ P ∈ Bad, P
    have hG₀monic : G₀.Monic :=
      monic_prod_of_monic Bad (fun P => P) (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)
    have hdvd : G₀ ∣ h₀ := by
      rw [Char2Chowla.Part17a.prod_primes_dvd_iff Bad
        (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1) h₀]
      intro P hP
      exact (Finset.mem_filter.mp hP).2
    obtain ⟨Q, hQ⟩ := hdvd
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hh₀ hQ
    have hdegQ : h₀.natDegree = G₀.natDegree + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul hG₀monic.ne_zero hQ0]
    have hG₀deg : G₀.natDegree = sumBad := by
      rw [Polynomial.natDegree_prod_of_monic Bad (fun P => P)
        (fun P hP => hS'monic P (Finset.mem_filter.mp hP).1)]
    omega
  have hD₂card : D₂.card * (y + 1) ≤ sumD₂ := by
    have h1' : ∀ P ∈ D₂, y + 1 ≤ P.natDegree := fun P hP => by
      obtain ⟨_, _, hlt⟩ := Finset.mem_filter.mp hP
      omega
    calc D₂.card * (y + 1) = D₂.card • (y + 1) := (nsmul_eq_mul D₂.card (y + 1)).symm
      _ = ∑ _P ∈ D₂, (y + 1) := (Finset.sum_const (y + 1)).symm
      _ ≤ ∑ P ∈ D₂, P.natDegree := Finset.sum_le_sum h1'
  have hD₂div : D₂.card ≤ m / (y + 1) := by
    rw [Nat.le_div_iff_mul_le hy1]
    omega
  have hD₁card : D₁.card = Char2Chowla.Part17a.omegaSmoothGood y h₀ M := by
    have hD₁eq : D₁ = (Char2Chowla.Part17a.smoothPrimes y \
        Char2Chowla.Part17a.badPrimes y h₀).filter (fun P => P ∣ M) := by
      ext P
      simp only [D₁, Finset.mem_filter, S', Char2Chowla.Part17a.irredSupp, Multiset.mem_toFinset,
        Char2Chowla.Part17a.mem_smoothPrimes,
        Char2Chowla.Part17a.badPrimes, Finset.mem_sdiff,
        Char2Chowla.Part17a.mem_normalizedFactors_zmod2 hM0]
      constructor
      · rintro ⟨⟨hP, hdvdM⟩, hnot, hdeg⟩
        exact ⟨⟨⟨hP.irreducible, hdeg⟩, fun h => hnot h.2⟩, hdvdM⟩
      · rintro ⟨⟨⟨hirr, hdeg⟩, hnot⟩, hdvdM⟩
        exact ⟨⟨Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mp hirr, hdvdM⟩,
          fun h => hnot ⟨⟨hirr, hdeg⟩, h⟩, hdeg⟩
    unfold Char2Chowla.Part17a.omegaSmoothGood
    rw [hD₁eq]
  rw [hT]
  calc |(T : ℝ)| ≤ (2 : ℝ) ^ (d + sumBad) * (4 : ℝ) ^ (D₂.card) *
        (2 / 3 : ℝ) ^ (D₁.card) := hfinal
    _ ≤ (2 : ℝ) ^ (d + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M) := by
        have hA : (2 : ℝ) ^ (d + sumBad) ≤ (2 : ℝ) ^ (d + h₀.natDegree) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hB : (4 : ℝ) ^ (D₂.card) ≤ (4 : ℝ) ^ (m / (y + 1)) :=
          pow_le_pow_right₀ (by norm_num) hD₂div
        have hC : (2 / 3 : ℝ) ^ (D₁.card) =
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M) := by rw [hD₁card]
        rw [hC]
        exact mul_le_mul (mul_le_mul hA hB (by positivity) (by positivity)) (le_refl _)
          (by positivity) (by positivity)


/-! ## S3. The full-modulus Region IV stratum and real bounds -/

open Classical in
/-- The Region IV stratum with the **shifted** cutoff `L_k − h*`, where `L_k = (m − k) − ⌈m/2⌉`. -/
noncomputable def regionIVStratumFull (m k h hstar y : ℕ) :
    Finset (Polynomial.degreeLT (ZMod 2) m) :=
  Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
    F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = k ∧
      (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h ∧
      (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
        (m - k) - (m + 1) / 2 - hstar)

open Classical in
theorem mem_regionIVStratumFull {m k h hstar y : ℕ}
    {F₁ : Polynomial.degreeLT (ZMod 2) m} :
    F₁ ∈ regionIVStratumFull m k h hstar y ↔
      F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = k ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h ∧
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
          (m - k) - (m + 1) / 2 - hstar := by
  simp [regionIVStratumFull]

/-- The geometric sum `∑_{1 ≤ k ≤ K} 2 ^ (−2k)` is at most `(1 − 2 ^ (−2))⁻¹`. -/
theorem sum_rpow_neg_two (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(2 * (k : ℝ)))) ≤
      (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := by
  set r : ℝ := (2 : ℝ) ^ (-(2 : ℝ))
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
    norm_num
  have hpt : ∀ k : ℕ, (2 : ℝ) ^ (-(2 * (k : ℝ))) = r ^ k := by
    intro k
    dsimp only [r]
    have h1 : -(2 * (k : ℝ)) = (-(2 : ℝ)) * (k : ℝ) := by ring
    rw [h1, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp_rw [hpt]
  have hIcc : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hIcc, ← Finset.sum_Ico_add' (fun k : ℕ => r ^ k) 0 K 1]
  rw [← Finset.range_eq_Ico]
  have hsum : (∑ i ∈ Finset.range K, r ^ (i + 1)) = r * ∑ i ∈ Finset.range K, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pow_add, pow_one, mul_comm]
  rw [hsum]
  calc r * ∑ i ∈ Finset.range K, r ^ i
      ≤ r * (1 - r)⁻¹ :=
        mul_le_mul_of_nonneg_left (Char2Chowla.Part17a.geom_range_sum_le hr0 hr1 K) hr0
    _ ≤ 1 * (1 - r)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
    _ = (1 - r)⁻¹ := one_mul _

/-- The geometric sum `∑_{0 ≤ h ≤ h*} 2 ^ (−h/2)` is at most `(1 − 2 ^ (−1/2))⁻¹`. -/
theorem sum_rpow_neg_half (hstar : ℕ) :
    (∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(h : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hpt : ∀ h : ℕ, (2 : ℝ) ^ (-(h : ℝ) / 2) = r ^ h := by
    intro h
    dsimp only [r]
    have h1 : -(h : ℝ) / 2 = (-(1 / 2 : ℝ)) * (h : ℝ) := by ring
    rw [h1, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simp_rw [hpt]
  exact Char2Chowla.Part17a.geom_range_sum_le hr0 hr1 (hstar + 1)

/-- **The full-modulus Region IV weight sum.**  With the full-modulus Parseval the net weight is
`2 ^ (−2k − h/2)`, so the double sum converges unconditionally. -/
theorem weight_sum_fullModulus (K hstar : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
      (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := by
  have hpt : ∀ k h : ℕ, (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) =
      (2 : ℝ) ^ (-(2 * (k : ℝ))) * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
    intro k h
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  simp_rw [hpt, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hK := sum_rpow_neg_two K
  have hh := sum_rpow_neg_half hstar
  have hpos : 0 ≤ (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := by
    refine inv_nonneg.mpr ?_
    have : (2 : ℝ) ^ (-(2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
      norm_num
    linarith
  calc (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(2 * (k : ℝ)))) *
        ∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(h : ℝ) / 2)
      ≤ (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ *
          ∑ h ∈ Finset.range (hstar + 1), (2 : ℝ) ^ (-(h : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hK (Finset.sum_nonneg (fun h _ => by positivity))
    _ ≤ (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hh hpos
    _ = (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹ := by ring

set_option maxHeartbeats 4000000 in
open Classical in
/-- **The full-modulus Region IV stratum bound.** -/
theorem region_IV_stratum_bound_fullModulus (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0)
    {m k h hstar y : ℕ} (hm : 1 ≤ m) (hy : 2 ≤ y) (hkh : k + h ≤ m)
    (hh0 : h + h₀.natDegree ≤ m / 2) (hmA : (m + 1) / 2 ≤ m - k) (hhs : h ≤ hstar)
    (hks : hstar + k ≤ m / 2)
    (hfrob : ∀ F₁ ∈ regionIVStratumFull m k h hstar y,
      Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁.1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∑ F₁ ∈ regionIVStratumFull m k h hstar y,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
          ((2 : ℝ) ^ (m - k - h) *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) := by
  set S : Finset (Polynomial.degreeLT (ZMod 2) m) := regionIVStratumFull m k h hstar y
  set d₁ : ℕ := m - k - h
  set Sq : Finset (Char2Chowla.Part16.MonicDeg h) :=
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
      (fun H => Char2Chowla.Part17a.IsSquarefull H.1)
  set Sq' : Finset (ZMod 2)[X] := Sq.map ⟨Subtype.val, Subtype.val_injective⟩
  have hfib : ∀ F₁ ∈ S,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
        (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
            (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, hsm⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m :=
      Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    have hd : F₁.1.natDegree = m - k := by omega
    have hD₁H : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree +
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
        F₁.1.natDegree - (m + 1) / 2 := by
      rw [hd, hh]
      calc h + (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree
          ≤ h + ((m - k) - (m + 1) / 2 - hstar) := Nat.add_le_add_left hsm h
        _ ≤ hstar + ((m - k) - (m + 1) / 2 - hstar) := Nat.add_le_add_right hhs _
        _ = (m - k) - (m + 1) / 2 := by omega
    have hb := region_IV_fiber_plancherel_bound_fullModulus h₀ hh₀ hm (by omega : 1 ≤ y) F₁ hF₁0
      (by omega : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree + h₀.natDegree ≤ m / 2)
      (by omega : (m + 1) / 2 ≤ F₁.1.natDegree) hD₁H (hfrob F₁ hF₁)
    rwa [hd] at hb
  have h1 : (∑ F₁ ∈ S,
      |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
      (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
        ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
          (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
    calc (∑ F₁ ∈ S,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ F₁ ∈ S, ((2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
              (Char2Chowla.Part17a.sqfreePart F₁.1))) := Finset.sum_le_sum hfib
      _ = (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
              (Char2Chowla.Part17a.sqfreePart F₁.1)) := by
          rw [Finset.mul_sum]
  have hHsq : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      (Char2Chowla.Part17a.sqfullPart F₁.1).Monic :=
    fun F₁ => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)
  have hMsq : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      (Char2Chowla.Part17a.sqfreePart F₁.1).Monic :=
    fun F₁ => Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
  have hdegF : ∀ F₁ ∈ S, F₁.1.natDegree = m - k := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, _, _⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m :=
      Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    omega
  have hdegM : ∀ F₁ ∈ S,
      (Char2Chowla.Part17a.sqfreePart F₁.1).natDegree = d₁ := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, _⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m :=
      Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
    have hfac := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
    have hmul := congrArg Polynomial.natDegree hfac
    rw [Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
      (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)] at hmul
    have hd := hdegF F₁ hF₁
    omega
  let g : Polynomial.degreeLT (ZMod 2) m → (ZMod 2)[X] × (ZMod 2)[X] :=
    fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1, Char2Chowla.Part17a.sqfreePart F₁.1)
  have hmaps : ∀ F₁ ∈ S, g F₁ ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁ := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk, hh, _⟩ := (Finset.mem_filter.mp hF₁).2
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · refine Finset.mem_map.mpr ⟨⟨Char2Chowla.Part17a.sqfullPart F₁.1, hHsq F₁, hh⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Char2Chowla.Part17a.sqfullPart_isSquarefull F₁.1⟩
    · exact Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hMsq F₁, hdegM F₁ hF₁⟩
  have hinj : ∀ F₁ ∈ S, ∀ G ∈ S, g F₁ = g G → F₁ = G := by
    intro F₁ hF₁ G hG h
    obtain ⟨h1', h2'⟩ := Prod.mk.inj h
    have hF₁0 : F₁.1 ≠ 0 := (Finset.mem_filter.mp hF₁).2.1
    have hG0 : G.1 ≠ 0 := (Finset.mem_filter.mp hG).2.1
    apply Subtype.ext
    calc F₁.1 = Char2Chowla.Part17a.sqfreePart F₁.1 * Char2Chowla.Part17a.sqfullPart F₁.1 :=
          Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0
      _ = Char2Chowla.Part17a.sqfreePart G.1 * Char2Chowla.Part17a.sqfullPart G.1 := by
          rw [h1', h2']
      _ = G.1 := (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hG0).symm
  have h2 : (∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
      (Char2Chowla.Part17a.sqfreePart F₁.1))) ≤
      ∑ p ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2) := by
    have himg : (∑ p ∈ S.image g, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2)) =
        ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
          (Char2Chowla.Part17a.sqfreePart F₁.1)) :=
      (Finset.sum_image (fun F₁ hF₁ G hG h => hinj F₁ hF₁ G hG h)).trans
        (Finset.sum_congr rfl (fun F₁ _ => rfl))
    rw [← himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.mpr (fun F₁ hF₁ => hmaps F₁ hF₁))
      (fun p _ _ => by positivity)
  have h3 : (∑ p ∈ Sq' ×ˢ Char2Chowla.Part17a.monicFinset d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ p.2)) =
      (Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) := by
    rw [Finset.sum_product]
    have hX : (∑ M₁ ∈ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁)) =
        ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) := by
      rw [Char2Chowla.Part17a.monicFinset, Finset.sum_map]
      rfl
    have hY : (∑ x ∈ Sq', ∑ y_1 ∈ Char2Chowla.Part17a.monicFinset d₁,
        (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ (x, y_1).2)) =
        ∑ _x ∈ Sq', ∑ M₁ ∈ Char2Chowla.Part17a.monicFinset d₁,
          (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun M₁ _ => rfl))
    rw [hY, hX, Finset.sum_const, nsmul_eq_mul]
    have hcard : Sq'.card = Sq.card := Finset.card_map _
    rw [hcard]
  have h4 : (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) ≤
      (2 : ℝ) ^ d₁ *
        ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
          (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
          (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
        + Real.exp (Real.exp 1) * (y : ℝ) *
          Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
    have h := Char2Chowla.Part17a.smooth_factor_average_zmod2 hy h₀ hh₀ (c := (2 / 3 : ℝ))
      (by norm_num) (by norm_num) hα0 hα1 d₁
    have hpos : (0 : ℝ) < (2 : ℝ) ^ d₁ := by positivity
    have hne : (2 : ℝ) ^ d₁ ≠ 0 := hpos.ne'
    calc (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1))
        = (∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) *
            ((2 : ℝ) ^ d₁ * (1 / (2 : ℝ) ^ d₁)) := by
          rw [mul_one_div_cancel hne, mul_one]
      _ = (2 : ℝ) ^ d₁ * ((1 / (2 : ℝ) ^ d₁) *
            ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
              (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) := by ring
      _ ≤ (2 : ℝ) ^ d₁ *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * (d₁ : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) :=
          mul_le_mul_of_nonneg_left h (by positivity)
  have h5 : (Sq.card : ℝ) ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2) :=
    Char2Chowla.Part17a.sqfull_monic_card_bound h
  have hpos1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlt1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have h6 : (Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
      (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1) ≤
      ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
        ((2 : ℝ) ^ d₁ *
          ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
          + Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) :=
    mul_le_mul h5 h4 (Finset.sum_nonneg (fun M₁ _ => by positivity))
      (mul_nonneg (inv_nonneg.mpr hpos1.le) (by positivity))
  calc (∑ F₁ ∈ S,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
      ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ∑ F₁ ∈ S, (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀
            (Char2Chowla.Part17a.sqfreePart F₁.1)) := h1
    _ ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((Sq.card : ℝ) * ∑ M₁ : Char2Chowla.Part16.MonicDeg d₁,
            (2 / 3 : ℝ) ^ (Char2Chowla.Part17a.omegaSmoothGood y h₀ M₁.1)) :=
        mul_le_mul_of_nonneg_left (h2.trans (le_of_eq h3)) (by positivity)
    _ ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          (((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
            ((2 : ℝ) ^ d₁ *
              ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
                (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
                (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
              + Real.exp (Real.exp 1) * (y : ℝ) *
                Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))))) :=
        mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
          ((2 : ℝ) ^ (m - k - h) *
            ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
              (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
              (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
            + Real.exp (Real.exp 1) * (y : ℝ) *
              Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) := by
        ring

set_option maxHeartbeats 4000000 in
open Classical in
/-- **The full-modulus Region IV real bound.**  The `2 ^ (h*/2)` factor of
`Part17g.region_IV_real_bound` is gone. -/
theorem region_IV_real_bound_fullModulus (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {m K hstar y : ℕ}
    (hm : 1 ≤ m) (hy : 2 ≤ y) (hK : K ≤ m / 2) (hhstar : hstar + h₀.natDegree ≤ m / 2)
    (hkh : hstar + K ≤ m / 2)
    (hfrob : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      F₁.1 ≠ 0 → 1 ≤ m - F₁.1.natDegree → m - F₁.1.natDegree ≤ K →
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar →
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
          F₁.1.natDegree - (m + 1) / 2 - hstar →
        Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁.1)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ regionIVStratumFull m k h hstar y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹) *
          ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
          + Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
  set Main : ℝ := (2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
    (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
  set Tail₀ : ℝ := Real.exp (Real.exp 1) * (y : ℝ) *
    Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
  set A : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (4 : ℝ) ^ (m / (y + 1)) * (Main + Tail₀)
  have hpos1 : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hlt1 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have hMain : 0 ≤ Main :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hpos1.le _))
      (Real.rpow_nonneg (by positivity) _)
  have hTail : 0 ≤ Tail₀ := by dsimp only [Tail₀]; positivity
  have hAnn : 0 ≤ A :=
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hpos1.le) (by positivity)) (add_nonneg hMain hTail)
  have hstrat : ∀ k ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (hstar + 1),
      (∑ F₁ ∈ regionIVStratumFull m k h hstar y,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
        A * ((2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
          (2 : ℝ) ^ (m - k - h)) := by
    intro k hk h hh
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hh1 : h ≤ hstar := by rw [Finset.mem_range] at hh; omega
    have hfib := region_IV_stratum_bound_fullModulus h₀ hh₀ hm hy (by omega : k + h ≤ m)
      (by omega : h + h₀.natDegree ≤ m / 2) (by omega : (m + 1) / 2 ≤ m - k) hh1
      (by omega : hstar + k ≤ m / 2)
      (fun F₁ hF₁ => by
        obtain ⟨hF₁0, hk', hh', hsm'⟩ := (Finset.mem_filter.mp hF₁).2
        have hlt : F₁.1.natDegree < m :=
          Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₁0
        have ho1 : 1 ≤ m - F₁.1.natDegree := by omega
        have ho2 : m - F₁.1.natDegree ≤ K := by omega
        have ho3 : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar := by omega
        have hd' : F₁.1.natDegree = m - k := by omega
        have ho4 : (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
            F₁.1.natDegree - (m + 1) / 2 - hstar := by
          rw [hd']
          exact hsm'
        exact hfrob F₁ hF₁0 ho1 ho2 ho3 ho4)
      hα0 hα1
    have htail : Real.exp (Real.exp 1) * (y : ℝ) *
        Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) ≤ Tail₀ := by
      dsimp only [Tail₀]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.exp_le_exp.mpr ?_
      have hsub : ((m - K - hstar : ℕ) : ℝ) ≤ ((m - k - h : ℕ) : ℝ) := by
        have h1 : m - K - hstar ≤ m - k - h := by omega
        exact_mod_cast h1
      nlinarith
    calc (∑ F₁ ∈ regionIVStratumFull m k h hstar y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
            ((2 : ℝ) ^ (m - k - h) *
              (Main + Real.exp (Real.exp 1) * (y : ℝ) *
                Real.exp (-α * ((m - k - h : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))))) :=
          hfib
      _ ≤ (2 : ℝ) ^ (m - k + h₀.natDegree) * (4 : ℝ) ^ (m / (y + 1)) *
            ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ ((h : ℝ) / 2)) *
            ((2 : ℝ) ^ (m - k - h) * (Main + Tail₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add_right htail Main)
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m - k - h)))
            (mul_nonneg (mul_nonneg
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (m - k + h₀.natDegree))
              (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (m / (y + 1))))
              (mul_nonneg (inv_nonneg.mpr hpos1.le)
                (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((h : ℝ) / 2))))
      _ = A * ((2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
            (2 : ℝ) ^ (m - k - h)) := by
          dsimp only [A]
          ring
  have hsum : (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
      ∑ F₁ ∈ regionIVStratumFull m k h hstar y,
        |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) ≤
      A * ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ((2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
          (2 : ℝ) ^ (m - k - h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun h hh => hstrat k hk h hh)
  have hwt : ∀ k ∈ Finset.Icc 1 K, ∀ h ∈ Finset.range (hstar + 1),
      (2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
        (2 : ℝ) ^ (m - k - h) =
      (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
        (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
    intro k hk h hh
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hh1 : h ≤ hstar := by rw [Finset.mem_range] at hh; omega
    have hkh' : 2 * k + h ≤ 2 * m := by omega
    have ha : (2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ (m - k - h) =
        (2 : ℝ) ^ (2 * m - 2 * k - h + h₀.natDegree) := by
      rw [← pow_add]
      congr 1
      omega
    have hb : (2 : ℝ) ^ (2 * m - 2 * k - h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) =
        (2 : ℝ) ^ (((2 * m - 2 * k - h + h₀.natDegree : ℕ) : ℝ) + (h : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hc : ((2 * m - 2 * k - h + h₀.natDegree : ℕ) : ℝ) + (h : ℝ) / 2 =
        ((2 * m : ℕ) : ℝ) + (h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
      have hsub : ((2 * m - 2 * k - h + h₀.natDegree : ℕ) : ℝ) =
          ((2 * m : ℕ) : ℝ) - ((2 * k + h : ℕ) : ℝ) + (h₀.natDegree : ℝ) := by
        have h1 : 2 * m - 2 * k - h = 2 * m - (2 * k + h) := by omega
        rw [h1, Nat.cast_add, Nat.cast_sub hkh']
      rw [hsub]
      push_cast
      ring
    have hd : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) + (h₀.natDegree : ℝ) +
        (-(2 * (k : ℝ)) - (h : ℝ) / 2)) =
        (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) *
          (2 : ℝ) ^ ((h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) - (h : ℝ) / 2)) := by
      simp only [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    have he : (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m) := by
      rw [Real.rpow_natCast]
    have hf : (2 : ℝ) ^ ((h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) - (h : ℝ) / 2)) =
        (2 : ℝ) ^ (h₀.natDegree : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc (2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
          (2 : ℝ) ^ (m - k - h)
        = ((2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ (m - k - h)) *
            (2 : ℝ) ^ ((h : ℝ) / 2) := by ring
      _ = (2 : ℝ) ^ (2 * m - 2 * k - h + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) := by
          rw [ha]
      _ = (2 : ℝ) ^ (((2 * m - 2 * k - h + h₀.natDegree : ℕ) : ℝ) + (h : ℝ) / 2) := hb
      _ = (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) + (h₀.natDegree : ℝ) +
            (-(2 * (k : ℝ)) - (h : ℝ) / 2)) := by rw [hc]
      _ = (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) *
            (2 : ℝ) ^ ((h₀.natDegree : ℝ) + (-(2 * (k : ℝ)) - (h : ℝ) / 2)) := hd
      _ = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
            (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by rw [he, hf]; ring
  have hsum2 : (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
      ((2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
        (2 : ℝ) ^ (m - k - h))) =
      (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
    calc (∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            ((2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
              (2 : ℝ) ^ (m - k - h)))
        = ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
              (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2)) :=
          Finset.sum_congr rfl (fun k hk => Finset.sum_congr rfl (fun h hh => hwt k hk h hh))
      _ = (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
            ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
              (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [Finset.mul_sum]
  have hw' := weight_sum_fullModulus K hstar
  have hne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  calc (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          ∑ F₁ ∈ regionIVStratumFull m k h hstar y,
            |∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * (A * ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            ((2 : ℝ) ^ (m - k + h₀.natDegree) * (2 : ℝ) ^ ((h : ℝ) / 2) *
              (2 : ℝ) ^ (m - k - h))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / (2 : ℝ) ^ (2 * m)) * (A * ((2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2))) := by rw [hsum2]
    _ = (1 / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (2 * m) *
          (A * ((2 : ℝ) ^ (h₀.natDegree : ℝ) *
            ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
              (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2))) := by ring
    _ = A * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
            (2 : ℝ) ^ (-(2 * (k : ℝ)) - (h : ℝ) / 2) := by
        rw [one_div_mul_cancel hne, one_mul]
        ring
    _ ≤ A * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹) :=
        mul_le_mul_of_nonneg_left hw'
          (mul_nonneg hAnn (Real.rpow_nonneg (by norm_num) _))
    _ = (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
          (4 : ℝ) ^ (m / (y + 1)) *
          ((1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹) *
          ((2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
            (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
            (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))
          + Real.exp (Real.exp 1) * (y : ℝ) *
            Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))) := by
        dsimp only [A, Main, Tail₀]
        ring


/-! ## S4. Region III with the shifted cutoff and the `36/100` Rankin tail -/

/-- The Region III tail bound with the constant `36/100` (instead of `49/100`). -/
theorem region_III_tail_bound_36 {ε₀ m : ℝ} (hε₀ : 0 < ε₀)
    (h1 : Real.exp 1 ≤ m)
    (h2 : Real.exp (Real.exp ((2 + Real.exp 1 * ε₀ + Real.exp 1) / ((36 / 100 : ℝ) * ε₀)) / ε₀)
      ≤ m) :
    Real.exp (Real.exp 1) * m
      * Real.exp (-(36 / 100 : ℝ) * (ε₀ * Real.log m) * Real.log (ε₀ * Real.log m)
          + Real.exp 1 * (ε₀ * Real.log m)) ≤ m⁻¹ := by
  set T : ℝ := (2 + Real.exp 1 * ε₀ + Real.exp 1) / ((36 / 100 : ℝ) * ε₀)
  have hm2 : 2 ≤ m := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmpos : 0 < m := by linarith
  have hlogm1 : 1 ≤ Real.log m := by
    have h := Real.log_le_log (by positivity) h1
    rwa [Real.log_exp] at h
  have hlog_ge : Real.exp T / ε₀ ≤ Real.log m := by
    have h := Real.log_le_log (by positivity) h2
    rwa [Real.log_exp] at h
  set R : ℝ := ε₀ * Real.log m
  have hR_ge : Real.exp T ≤ R := by
    have h := (div_le_iff₀ hε₀).mp hlog_ge
    linarith
  have hlogR : T ≤ Real.log R := by
    have h := Real.log_le_log (by positivity) hR_ge
    rwa [Real.log_exp] at h
  have hRpos : 0 < R := by
    have : 0 < Real.exp T := by positivity
    linarith
  have hmain : 2 * Real.log m + Real.exp 1 * R + Real.exp 1
      ≤ (36 / 100 : ℝ) * R * Real.log R := by
    have h1' : (36 / 100 : ℝ) * R * T ≤ (36 / 100 : ℝ) * R * Real.log R := by
      have : 0 ≤ (36 / 100 : ℝ) * R := by positivity
      nlinarith
    have h2' : (36 / 100 : ℝ) * R * T = (2 + Real.exp 1 * ε₀ + Real.exp 1) * Real.log m := by
      simp only [T, R]
      field_simp [hε₀.ne']
    have h3' : (2 + Real.exp 1 * ε₀ + Real.exp 1) * Real.log m
        = 2 * Real.log m + Real.exp 1 * R + Real.exp 1 * Real.log m := by
      simp only [R]
      ring
    have h4' : Real.exp 1 ≤ Real.exp 1 * Real.log m := by
      have h4'' := mul_le_mul_of_nonneg_left hlogm1 (Real.exp_pos 1).le
      linarith
    linarith
  have hrew : Real.exp (Real.exp 1) * m
      * Real.exp (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R)
      = Real.exp (Real.exp 1 + Real.log m
          + (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R)) := by
    calc Real.exp (Real.exp 1) * m
          * Real.exp (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R)
        = Real.exp (Real.exp 1) * Real.exp (Real.log m)
            * Real.exp (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) := by
            rw [Real.exp_log hmpos]
      _ = Real.exp (Real.exp 1 + Real.log m
            + (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R)) := by
            rw [← Real.exp_add, ← Real.exp_add]
  rw [hrew]
  have hexp_le : Real.exp 1 + Real.log m
      + (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) ≤ -Real.log m := by linarith
  calc Real.exp (Real.exp 1 + Real.log m
          + (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R))
      ≤ Real.exp (-Real.log m) := Real.exp_le_exp.mpr hexp_le
    _ = m⁻¹ := by rw [Real.exp_neg, Real.exp_log hmpos]

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Region III with the shifted cutoff `L_k − h*`.**  Instantiating the Rankin tail with
`L = m/2 − K − h*` and the `36/100` constant. -/
theorem region_III_real_bound_cutoff_R_full (h₀ : (ZMod 2)[X]) (m K hstar : ℕ) {R : ℝ} {y : ℕ}
    (hm : 3 ≤ m) (hR : 1 < R) (hy : y = ⌊(m : ℝ) / R⌋₊) (hy2 : 2 ≤ y)
    (hlogy : Real.log R ≤ (y : ℝ)) (hK : 36 * m ≤ 100 * (m / 2 - K - hstar)) :
    (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
              (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
              F₁.1.natDegree - (m + 1) / 2 - hstar <
                (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ Real.exp (Real.exp 1) * (m : ℝ) *
          Real.exp (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) := by
  set α : ℝ := Real.log R / (y : ℝ)
  set S₃ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
        F₁.1.natDegree - (m + 1) / 2 - hstar <
          (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree)
  set T : ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun k =>
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      F₁.1 ≠ 0 ∧ F₁.1.natDegree = m - k ∧
        (m - k) - (m + 1) / 2 - hstar < (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree)
  have hKm : K ≤ m := by omega
  have hsub : S₃ ⊆ (Finset.Icc 1 K).biUnion T := by
    intro F₁ hF₁
    obtain ⟨h0, hk1, hk2, _, hsm⟩ := (Finset.mem_filter.mp hF₁).2
    have hlt : F₁.1.natDegree < m :=
      Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 h0
    refine Finset.mem_biUnion.mpr ⟨m - F₁.1.natDegree, Finset.mem_Icc.mpr ⟨hk1, hk2⟩, ?_⟩
    have hk_eq : F₁.1.natDegree = m - (m - F₁.1.natDegree) := by omega
    have hsm' : (m - (m - F₁.1.natDegree)) - (m + 1) / 2 - hstar <
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree := by
      have hk_eq' : m - (m - F₁.1.natDegree) = F₁.1.natDegree := by omega
      rw [hk_eq']
      exact hsm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hk_eq, hsm'⟩
  have hTcard : ∀ k ∈ Finset.Icc 1 K,
      (T k).card ≤ Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) := by
    intro k hk
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    have hmono : Char2Chowla.Part17a.smoothTailCard (m - k) y ((m - k) - (m + 1) / 2 - hstar) ≤
        Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) := by
      show (Char2Chowla.Part17a.smoothTailSet (m - k) y
        ((m - k) - (m + 1) / 2 - hstar)).card ≤
        (Char2Chowla.Part17a.smoothTailSet (m - k) y (m / 2 - K - hstar)).card
      have hsub2 : m / 2 - K - hstar ≤ (m - k) - (m + 1) / 2 - hstar := by omega
      refine Finset.card_le_card ?_
      intro F hF
      obtain ⟨hu, hL⟩ := Finset.mem_filter.mp hF
      exact Finset.mem_filter.mpr ⟨hu, lt_of_le_of_lt hsub2 hL⟩
    have hcond : ∀ F₁ ∈ T k, F₁.1 ≠ 0 ∧ F₁.1.natDegree = m - k := by
      intro F₁ hF₁
      obtain ⟨h1, h2, _⟩ := (Finset.mem_filter.mp hF₁).2
      exact ⟨h1, h2⟩
    have hbij : (T k).card =
        (Char2Chowla.Part17a.smoothTailSet (m - k) y
          ((m - k) - (m + 1) / 2 - hstar)).card := by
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
        have hmlt : G.1.natDegree < m := by
          rw [G.2.2]
          have h2 : 1 ≤ m := le_trans hk1 (le_trans hkK hKm)
          have h1 : m - k ≤ m - 1 := Nat.sub_le_sub_left hk1 m
          omega
        refine ⟨⟨G.1, Polynomial.mem_degreeLT.mpr
          (lt_of_le_of_lt Polynomial.degree_le_natDegree
            (WithBot.coe_lt_coe.mpr hmlt))⟩, ?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.2.1.ne_zero, G.2.2, hL⟩
        · exact Subtype.ext rfl
    exact le_trans (le_of_eq hbij) hmono
  have hcard1 : S₃.card ≤ ∑ k ∈ Finset.Icc 1 K,
      Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) := by
    calc S₃.card ≤ ((Finset.Icc 1 K).biUnion T).card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (T k).card := Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.Icc 1 K,
            Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) :=
          Finset.sum_le_sum hTcard
  have hcard : (S₃.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 K,
      (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ) := by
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
        (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ) := by
    calc (∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|)
        ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (S₃.card : ℝ) :=
          Finset.sum_le_sum (fun F₀ _ => hterm F₀)
      _ = (2 : ℝ) ^ m * (S₃.card : ℝ) := by
          simp [Char2Chowla.Part16.card_monic_deg_zmod2]
      _ ≤ (2 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 K,
            (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
  have hRpos : (0 : ℝ) < R := by linarith
  have hypos : (0 : ℝ) < (y : ℝ) := by
    have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
    linarith
  have hα0 : 0 < α := div_pos (Real.log_pos hR) hypos
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hypos]
    exact hlogy
  set E : ℝ := Real.exp (Real.exp 1) * (y : ℝ) *
    Real.exp (-α * ((m / 2 - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
  have hEnn : 0 ≤ E := by
    dsimp only [E]
    positivity
  have hrank : ∀ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ (-(k : ℝ)) *
        ((Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ) / (2 : ℝ) ^ (m - k)) ≤
      (2 : ℝ) ^ (-(k : ℝ)) * E := by
    intro k _
    have h := Char2Chowla.Part17a.rankin_smooth_squarefree_tail_zmod2
      (d := m - k) (L := m / 2 - K - hstar) hy2 hα0 hα1
    have h2 : (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ) /
        (2 : ℝ) ^ (m - k) ≤ E := le_trans h.1 h.2.2
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpt : ∀ k ∈ Finset.Icc 1 K,
      (2 : ℝ) ^ (-(k : ℝ)) *
        ((Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ) / (2 : ℝ) ^ (m - k)) =
      (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m *
        (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ)) := by
    intro k hk
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hkm : k ≤ m := le_trans hkK hKm
    set c : ℝ := (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ)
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
  have hmain1 : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ E := by
    calc (1 / (2 : ℝ) ^ (2 * m)) *
          ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
        ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * ∑ k ∈ Finset.Icc 1 K,
              (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ∑ k ∈ Finset.Icc 1 K, (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m *
            (Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ = ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ)) *
            ((Char2Chowla.Part17a.smoothTailCard (m - k) y (m / 2 - K - hstar) : ℝ) /
              (2 : ℝ) ^ (m - k)) :=
          Finset.sum_congr rfl (fun k hk => (hpt k hk).symm)
      _ ≤ ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ)) * E := Finset.sum_le_sum hrank
      _ = (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ (-(k : ℝ))) * E := by rw [← Finset.sum_mul]
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right
            (Char2Chowla.Part17d.sum_Icc_rpow_neg_two_le_one K) hEnn
      _ = E := one_mul E
  have hX : (36 / 100 : ℝ) * (m : ℝ) ≤ ((m / 2 - K - hstar : ℕ) : ℝ) := by
    have hcast : ((36 * m : ℕ) : ℝ) ≤ ((100 * (m / 2 - K - hstar) : ℕ) : ℝ) := by
      exact_mod_cast hK
    push_cast at hcast
    linarith
  have hyR : (y : ℝ) ≤ (m : ℝ) / R := by
    rw [hy]
    exact Nat.floor_le (div_nonneg (Nat.cast_nonneg m) hRpos.le)
  have hRy : R * (y : ℝ) ≤ (m : ℝ) := by
    have h := (le_div_iff₀ hRpos).mp hyR
    linarith
  have hαL : (36 / 100 : ℝ) * R * Real.log R ≤ α * ((m / 2 - K - hstar : ℕ) : ℝ) := by
    dsimp only [α]
    have h1 : (36 / 100 : ℝ) * (R * (y : ℝ)) ≤ ((m / 2 - K - hstar : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left hRy (by norm_num)) hX
    have h2 : (36 / 100 : ℝ) * R * Real.log R =
        Real.log R * ((36 / 100 : ℝ) * R) := by ring
    have h3 : Real.log R / (y : ℝ) * ((m / 2 - K - hstar : ℕ) : ℝ) =
        Real.log R * (((m / 2 - K - hstar : ℕ) : ℝ) / (y : ℝ)) := by ring
    rw [h2, h3]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_pos hR).le
    rw [le_div_iff₀ hypos]
    linarith
  have hαy : α * (y : ℝ) = Real.log R := div_mul_cancel₀ (Real.log R) hypos.ne'
  have hexp : Real.exp (-α * ((m / 2 - K - hstar : ℕ) : ℝ) +
        Real.exp 1 * Real.exp (α * (y : ℝ))) ≤
      Real.exp (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) := by
    rw [hαy, Real.exp_log hRpos]
    exact Real.exp_le_exp.mpr (by linarith)
  have hym : (y : ℝ) ≤ (m : ℝ) := by
    have : (y : ℝ) ≤ R * (y : ℝ) := by nlinarith
    linarith
  calc (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
          ∑ F₁ ∈ S₃, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ E := hmain1
    _ = Real.exp (Real.exp 1) * (y : ℝ) *
          Real.exp (-α * ((m / 2 - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) := rfl
    _ ≤ Real.exp (Real.exp 1) * (m : ℝ) *
          Real.exp (-α * ((m / 2 - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ))) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hym (by positivity)) (by positivity)
    _ ≤ Real.exp (Real.exp 1) * (m : ℝ) *
          Real.exp (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)


/-! ## S5. The deterministic five-way partition with the shifted cutoff -/

set_option maxHeartbeats 4000000 in
open Classical in
/-- **The four-region full-space decomposition with the shifted cutoff `L_k − h*`.**

The normalized correlation `|fullSpaceCorr (2m) h₀|` splits into the `F₁ = 0` pure-square tail plus
the Region I, II, III and IV contributions, each matching the exact left-hand side of
`Part17a.region_I_real_bound`, `Part17a.region_II_real_bound`,
`region_III_real_bound_cutoff_R_full` and `region_IV_real_bound_fullModulus`. -/
theorem four_region_full_space_even_decomposition_full
    (h₀ : (ZMod 2)[X]) {m K hstar y : ℕ} (hm : 1 ≤ m) (hK : K ≤ m / 2) :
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
                F₁.1.natDegree - (m + 1) / 2 - hstar <
                  (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
    + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          ∑ F₁ ∈ regionIVStratumFull m k h hstar y,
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
        F₁.1.natDegree - (m + 1) / 2 - hstar <
          (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree)
  set S₄ : Finset (Polynomial.degreeLT (ZMod 2) m) :=
    Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
          F₁.1.natDegree - (m + 1) / 2 - hstar)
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
        F₁.1.natDegree - (m + 1) / 2 - hstar <
          (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree := by
    intro F₁; simp [S₃]
  have hmem₄ : ∀ F₁ : Polynomial.degreeLT (ZMod 2) m,
      F₁ ∈ S₄ ↔ F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
        (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
        (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree ≤
          F₁.1.natDegree - (m + 1) / 2 - hstar := by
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
            by_cases h3 : F₁.1.natDegree - (m + 1) / 2 - hstar <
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
        regionIVStratumFull m k h hstar y)) := by
    ext F₁
    constructor
    · intro hF
      obtain ⟨h0, h1, h2, h3, h4⟩ := (hmem₄ F₁).mp hF
      have hd := hdeg F₁ h0
      refine Finset.mem_biUnion.mpr ⟨m - F₁.1.natDegree, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨(Char2Chowla.Part17a.sqfullPart F₁.1).natDegree,
        Finset.mem_range.mpr (by omega), ?_⟩
      refine mem_regionIVStratumFull.mpr ⟨h0, rfl, rfl, ?_⟩
      have hk : m - (m - F₁.1.natDegree) = F₁.1.natDegree := by omega
      rw [hk]
      exact h4
    · intro hF
      obtain ⟨k, hk, hF'⟩ := Finset.mem_biUnion.mp hF
      obtain ⟨h, hh, hF''⟩ := Finset.mem_biUnion.mp hF'
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      obtain ⟨h0, hk', hh', hsm⟩ := mem_regionIVStratumFull.mp hF''
      have hd := hdeg F₁ h0
      have hh2 : h < hstar + 1 := Finset.mem_range.mp hh
      have hkeq : m - k = F₁.1.natDegree := by omega
      refine (hmem₄ F₁).mpr ⟨h0, by omega, by omega, by omega, ?_⟩
      rw [← hkeq]
      exact hsm
  have hdisj_inner : ∀ k, (↑(Finset.range (hstar + 1)) : Set ℕ).PairwiseDisjoint
      (fun h => regionIVStratumFull m k h hstar y) := by
    intro k h _ h' _ hne
    refine Finset.disjoint_left.mpr (fun F₁ hA hB => ?_)
    obtain ⟨_, _, hh₁, _⟩ := mem_regionIVStratumFull.mp hA
    obtain ⟨_, _, hh₂, _⟩ := mem_regionIVStratumFull.mp hB
    exact hne (hh₁.symm.trans hh₂)
  have hdisj_outer : (↑(Finset.Icc 1 K) : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.range (hstar + 1)).biUnion
        (fun h => regionIVStratumFull m k h hstar y)) := by
    intro k _ k' _ hne
    refine Finset.disjoint_left.mpr (fun F₁ hA hB => ?_)
    obtain ⟨h, _, hA'⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨h', _, hB'⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨_, hk₁, _, _⟩ := mem_regionIVStratumFull.mp hA'
    obtain ⟨_, hk₂, _, _⟩ := mem_regionIVStratumFull.mp hB'
    exact hne (hk₁.symm.trans hk₂)
  have hsum₄ : (∑ F₁ ∈ S₄, |g F₁|) =
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ regionIVStratumFull m k h hstar y, |g F₁| := by
    rw [hS₄eq]
    have h1 : (∑ F₁ ∈ (Finset.Icc 1 K).biUnion (fun k => (Finset.range (hstar + 1)).biUnion
        (fun h => regionIVStratumFull m k h hstar y)), |g F₁|) =
        ∑ k ∈ Finset.Icc 1 K, ∑ F₁ ∈ (Finset.range (hstar + 1)).biUnion
          (fun h => regionIVStratumFull m k h hstar y), |g F₁| :=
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
        ∑ F₁ ∈ regionIVStratumFull m k h hstar y, |g F₁| := by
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
              ∑ F₁ ∈ regionIVStratumFull m k h hstar y, |g F₁|)) :=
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
            ∑ F₁ ∈ regionIVStratumFull m k h hstar y,
              |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
                Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|) := by
        dsimp only [S₀, S₁, S₂, S₃, S₄, g]
        ring


/-! ## S6. The re-optimized linear cutoff `h* = m / 8` and the `-(1/3) + ε` closure -/

/-- The explicit threshold `M₀` for the `-(1/3) + ε` closure. -/
noncomputable def paramThresholdOneThird (h₀ : (ZMod 2)[X]) (ε : ℝ) : ℕ :=
  max (max (max (max 65536 (4 * h₀.natDegree)) ⌈Real.exp (2 / Char2Chowla.Part17h.paramEps0 ε)⌉₊)
      ⌈Real.exp (Real.exp ((2 + Real.exp 1 * Char2Chowla.Part17h.paramEps0 ε + Real.exp 1) /
        ((36 / 100 : ℝ) * Char2Chowla.Part17h.paramEps0 ε)) / Char2Chowla.Part17h.paramEps0 ε)⌉₊)
    ⌈Real.exp (Real.exp ((2 + Real.exp 1 * Char2Chowla.Part17h.paramEps0 ε + Real.exp 1) /
      ((49 / 100 : ℝ) * Char2Chowla.Part17h.paramEps0 ε)) / Char2Chowla.Part17h.paramEps0 ε)⌉₊

theorem le_paramThresholdOneThird_65536 (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    65536 ≤ paramThresholdOneThird h₀ ε :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem le_paramThresholdOneThird_deg (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    4 * h₀.natDegree ≤ paramThresholdOneThird h₀ ε :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

theorem le_paramThresholdOneThird_exp (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    ⌈Real.exp (2 / Char2Chowla.Part17h.paramEps0 ε)⌉₊ ≤ paramThresholdOneThird h₀ ε :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))

theorem le_paramThresholdOneThird_exp36 (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    ⌈Real.exp (Real.exp ((2 + Real.exp 1 * Char2Chowla.Part17h.paramEps0 ε + Real.exp 1) /
      ((36 / 100 : ℝ) * Char2Chowla.Part17h.paramEps0 ε)) / Char2Chowla.Part17h.paramEps0 ε)⌉₊ ≤ paramThresholdOneThird h₀ ε :=
  le_trans (le_max_right _ _) (le_max_left _ _)

theorem le_paramThresholdOneThird_exp49 (h₀ : (ZMod 2)[X]) (ε : ℝ) :
    ⌈Real.exp (Real.exp ((2 + Real.exp 1 * Char2Chowla.Part17h.paramEps0 ε + Real.exp 1) /
      ((49 / 100 : ℝ) * Char2Chowla.Part17h.paramEps0 ε)) / Char2Chowla.Part17h.paramEps0 ε)⌉₊ ≤ paramThresholdOneThird h₀ ε :=
  le_max_right _ _

private theorem param_exp_bounds_oneThird (h₀ : (ZMod 2)[X]) {ε : ℝ} {m : ℕ}
    (hm : paramThresholdOneThird h₀ ε ≤ m) :
    65536 ≤ m ∧ 4 * h₀.natDegree ≤ m ∧
      Real.exp (2 / Char2Chowla.Part17h.paramEps0 ε) ≤ (m : ℝ) ∧
      Real.exp (Real.exp ((2 + Real.exp 1 * Char2Chowla.Part17h.paramEps0 ε + Real.exp 1) /
        ((36 / 100 : ℝ) * Char2Chowla.Part17h.paramEps0 ε)) / Char2Chowla.Part17h.paramEps0 ε) ≤ (m : ℝ) ∧
      Real.exp (Real.exp ((2 + Real.exp 1 * Char2Chowla.Part17h.paramEps0 ε + Real.exp 1) /
        ((49 / 100 : ℝ) * Char2Chowla.Part17h.paramEps0 ε)) / Char2Chowla.Part17h.paramEps0 ε) ≤ (m : ℝ) := by
  refine ⟨le_trans (le_paramThresholdOneThird_65536 h₀ ε) hm,
    le_trans (le_paramThresholdOneThird_deg h₀ ε) hm, ?_, ?_, ?_⟩
  · exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_paramThresholdOneThird_exp h₀ ε) hm)
  · exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_paramThresholdOneThird_exp36 h₀ ε) hm)
  · exact le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (le_paramThresholdOneThird_exp49 h₀ ε) hm)

set_option maxHeartbeats 400000 in
/-- **All the asymptotic parameter inequalities for `h* = m / 8`.** -/
private theorem param_facts_oneThird (h₀ : (ZMod 2)[X]) {ε : ℝ} (hε : 0 < ε) {m : ℕ}
    (hm : paramThresholdOneThird h₀ ε ≤ m) {R : ℝ} {y hstar K : ℕ}
    (hR : R = Char2Chowla.Part17h.paramEps0 ε * Real.log (m : ℝ))
    (hy : y = ⌊(m : ℝ) / R⌋₊)
    (hhs : hstar = m / 8)
    (hK : K = ⌈2 * Real.log (m : ℝ) / Real.log 2⌉₊) :
    1 ≤ m ∧ 3 ≤ m ∧ 1 < R ∧ 2 ≤ y ∧ Real.log R ≤ (y : ℝ) ∧
      K ≤ m / 2 ∧ hstar < m ∧ hstar + h₀.natDegree ≤ m / 2 ∧ hstar + K ≤ m / 2 ∧
      2 * K + h₀.natDegree ≤ m ∧ 49 * m ≤ 100 * (m - K - hstar) ∧
      36 * m ≤ 100 * (m / 2 - K - hstar) ∧ K ≤ hstar ∧
      Real.exp 1 ≤ (m : ℝ) ∧
      Real.exp (Real.exp ((2 + Real.exp 1 * Char2Chowla.Part17h.paramEps0 ε + Real.exp 1) /
        ((36 / 100 : ℝ) * Char2Chowla.Part17h.paramEps0 ε)) / Char2Chowla.Part17h.paramEps0 ε) ≤ (m : ℝ) ∧
      Real.exp (Real.exp ((2 + Real.exp 1 * Char2Chowla.Part17h.paramEps0 ε + Real.exp 1) /
        ((49 / 100 : ℝ) * Char2Chowla.Part17h.paramEps0 ε)) / Char2Chowla.Part17h.paramEps0 ε) ≤ (m : ℝ) ∧
      ((m / (y + 1) : ℕ) : ℝ) ≤ R ∧
      (m : ℝ) / (2 * R) ≤ (y : ℝ) ∧ (y : ℝ) ≤ (m : ℝ) ∧ (1 : ℝ) ≤ (m : ℝ) := by
  obtain ⟨hm65536, hmdeg, hmexp, hmexp36, hmexp49⟩ := param_exp_bounds_oneThird h₀ hm
  set ε₀ : ℝ := Char2Chowla.Part17h.paramEps0 ε
  have hε₀0 : 0 < ε₀ := Char2Chowla.Part17h.paramEps0_pos hε
  have hε₀1 : ε₀ ≤ 1 := Char2Chowla.Part17h.paramEps0_le_one ε
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := Char2Chowla.Part17h.half_lt_log_two
  have hlog2pos : 0 < Real.log 2 := by linarith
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
  have hhsK : K ≤ hstar := by rw [hhs]; omega
  have hKdeg : 2 * K + h₀.natDegree ≤ m := by omega
  have h49b : 49 * m ≤ 100 * (m - K - hstar) := by omega
  have h36 : 36 * m ≤ 100 * (m / 2 - K - hstar) := by omega
  have hhsm : hstar < m := by omega
  have hhsdeg : hstar + h₀.natDegree ≤ m / 2 := by omega
  have hhsK2 : hstar + K ≤ m / 2 := by omega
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
  have hlogR_le : Real.log R ≤ (y : ℝ) := by
    have h1 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos hRpos
    have h2 : R - 1 ≤ (y : ℝ) := by
      have h3 : R ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
        have : 2 * R ≤ (m : ℝ) ^ (1 / 2 : ℝ) := h2R
        linarith
      linarith
    linarith
  have hyR2 : (m : ℝ) / (2 * R) ≤ (y : ℝ) := by
    have h1 : (m : ℝ) / R < (y : ℝ) + 1 := by rw [hy]; exact Nat.lt_floor_add_one _
    have h2 : 2 * R ≤ (m : ℝ) := by
      have h3 : 2 * R ≤ (m : ℝ) ^ (1 / 2 : ℝ) := h2R
      have h4 : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) := by
        have h5 := Real.rpow_le_rpow_of_exponent_le hmR1 (by norm_num : (1 / 2 : ℝ) ≤ (1 : ℝ))
        rwa [Real.rpow_one] at h5
      linarith
    have h3 : (m : ℝ) / (2 * R) + 1 ≤ (m : ℝ) / R := by
      have h4 : (1 : ℝ) ≤ (m : ℝ) / (2 * R) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h5 : (m : ℝ) / (2 * R) + (m : ℝ) / (2 * R) = (m : ℝ) / R := by
        have h6 : (2 : ℝ)⁻¹ * 2 = 1 := inv_mul_cancel₀ (by norm_num)
        calc (m : ℝ) / (2 * R) + (m : ℝ) / (2 * R)
            = (m : ℝ) * ((2 * R : ℝ)⁻¹ * 2) := by ring
          _ = (m : ℝ) * (((2 : ℝ)⁻¹ * R⁻¹) * 2) := by rw [mul_inv]
          _ = (m : ℝ) * (R⁻¹ * ((2 : ℝ)⁻¹ * 2)) := by ring
          _ = (m : ℝ) * R⁻¹ := by rw [h6, mul_one]
          _ = (m : ℝ) / R := by ring
      linarith
    linarith
  have hdiv : ((m / (y + 1) : ℕ) : ℝ) ≤ R := by
    have h1 : (m : ℝ) / R < (y : ℝ) + 1 := by rw [hy]; exact Nat.lt_floor_add_one _
    have h2 : (m : ℝ) < R * ((y : ℝ) + 1) := by linarith [(div_lt_iff₀ hRpos).mp h1]
    have h3 : (m : ℝ) / ((y : ℝ) + 1) ≤ R := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h4 : ((m / (y + 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((y + 1 : ℕ) : ℝ) := Nat.cast_div_le
    rw [Nat.cast_add, Nat.cast_one] at h4
    linarith
  have hmexp1 : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h2 : (65536 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm65536
    linarith
  exact ⟨hm1, hm3, hR1, hy2, hlogR_le, hKhalf, hhsm, hhsdeg, hhsK2, hKdeg, h49b, h36, hhsK,
    hmexp1, hmexp36, hmexp49, hdiv, hyR2, hy_le_m, hmR1⟩

set_option maxHeartbeats 8000000 in
open Classical in
/-- **Theorem 1.1, unconditional, over `(ZMod 2)[X]`, at rate `-(1/3) + ε`.**

For every nonzero `h₀ ∈ (ZMod 2)[X]` and every `ε > 0` there are `C > 0` and `M₀` such that
`|fullSpaceCorr (2m) h₀| ≤ C · m ^ (−1/3 + ε)` for all `m ≥ M₀`.  No `hcos`, no `CRTFactorization`
and no `Sieve` hypothesis is assumed. -/
theorem theorem_1_1_full_space_even_zmod2_oneThird
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤ C * (m : ℝ) ^ (-(1 / 3 : ℝ) + ε) := by
  set ε₀ : ℝ := Char2Chowla.Part17h.paramEps0 ε with hε₀
  set C₁ : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ with hC₁
  set D : ℝ := (2 : ℝ) ^ (1 / 3 : ℝ) * ((3 * ε / 2 : ℝ)) ^ (-(1 / 3 : ℝ)) with hD
  set K_IV : ℝ := C₁ * (2 : ℝ) ^ (h₀.natDegree : ℝ) *
    (C₁ * (1 - (2 : ℝ) ^ (-(2 : ℝ)))⁻¹) with hK_IV
  set K_main : ℝ := (2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
    (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) with hK_main
  set C : ℝ := 3 + C₁ ^ 2 + K_IV * (K_main * D + 1) with hC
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
  have hε₀0 : 0 < ε₀ := Char2Chowla.Part17h.paramEps0_pos hε
  have hCpos : 0 < C := by
    dsimp only [C, K_IV, K_main, D, C₁]
    positivity
  refine ⟨C, paramThresholdOneThird h₀ ε, hCpos, ?_⟩
  intro m hm
  obtain ⟨hm65536, hmdeg, hmexp0, _, _⟩ := param_exp_bounds_oneThird h₀ hm
  set R : ℝ := ε₀ * Real.log (m : ℝ) with hR
  set y : ℕ := ⌊(m : ℝ) / R⌋₊ with hy
  set hstar : ℕ := m / 8 with hhs
  set K : ℕ := ⌈2 * Real.log (m : ℝ) / Real.log 2⌉₊ with hK
  set α : ℝ := Real.log R / (y : ℝ) with hα
  set M : ℝ := (m : ℝ) ^ (-(1 / 3 : ℝ) + ε) with hM
  obtain ⟨hm1, hm3, hR1_, hy2_, hlogR_le_, hKhalf_, hhsm_, hhsdeg_, hhsK2_, hKdeg_, h49b_,
    h36_, hhsK_, hmexp1_, hmexp36_, hmexp49_, hdiv_, hyR2_, hy_le_m_, hmR1⟩ :=
    param_facts_oneThird h₀ hε hm rfl rfl rfl rfl
  have hR1 : 1 < R := hR1_
  have hy2 : 2 ≤ y := hy2_
  have hlogR_le : Real.log R ≤ (y : ℝ) := hlogR_le_
  have hKhalf : K ≤ m / 2 := hKhalf_
  have hhsm : hstar < m := hhsm_
  have hhsdeg : hstar + h₀.natDegree ≤ m / 2 := hhsdeg_
  have hhsK2 : hstar + K ≤ m / 2 := hhsK2_
  have hKdeg : 2 * K + h₀.natDegree ≤ m := hKdeg_
  have h49b : 49 * m ≤ 100 * (m - K - hstar) := h49b_
  have h36 : 36 * m ≤ 100 * (m / 2 - K - hstar) := h36_
  have hhsK : K ≤ hstar := hhsK_
  have hmexp1 : Real.exp 1 ≤ (m : ℝ) := hmexp1_
  have hdiv : ((m / (y + 1) : ℕ) : ℝ) ≤ R := hdiv_
  have hyR2 : (m : ℝ) / (2 * R) ≤ (y : ℝ) := hyR2_
  have hy_le_m : (y : ℝ) ≤ (m : ℝ) := hy_le_m_
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  have hRpos : 0 < R := by linarith
  have hypos : (0 : ℝ) < (y : ℝ) := by
    have h : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hy2
    linarith
  have hlogm : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hmR1
  have hα0 : 0 < α := div_pos (Real.log_pos hR1) hypos
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hypos]
    exact hlogR_le
  have hRle : R ≤ Real.log (m : ℝ) := by
    rw [hR]
    have : ε₀ * Real.log (m : ℝ) ≤ 1 * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right (Char2Chowla.Part17h.paramEps0_le_one ε) hlogm
    linarith
  -- the `4 ^ R` bound
  have h4R : (4 : ℝ) ^ (m / (y + 1)) ≤ (4 : ℝ) ^ R := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiv
  have h4Rm : (4 : ℝ) ^ R ≤ (m : ℝ) ^ (ε / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_def_of_pos hmpos]
    refine Real.exp_le_exp.mpr ?_
    rw [hR]
    have h6 : ε₀ * Real.log 4 ≤ ε / 2 := by
      linarith [Char2Chowla.Part17h.paramEps0_mul_log4_le_eps ε]
    have h3 : ε₀ * Real.log 4 * Real.log (m : ℝ) ≤ ε * Real.log (m : ℝ) / 2 := by
      have h7 : ε₀ * Real.log 4 * Real.log (m : ℝ) ≤ (ε / 2) * Real.log (m : ℝ) :=
        mul_le_mul_of_nonneg_right h6 hlogm
      linarith
    have h4 : Real.log 4 * (ε₀ * Real.log (m : ℝ)) =
        ε₀ * Real.log 4 * Real.log (m : ℝ) := by ring
    have h5 : Real.log (m : ℝ) * (ε / 2) = ε * Real.log (m : ℝ) / 2 := by ring
    rw [h4, h5]
    exact h3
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
      Char2Chowla.Part17h.inv_two_pow_mul m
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
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ C₁ ^ 2 * M := by
    have h1 := Char2Chowla.Part17a.region_II_real_bound h₀ (m := m) (K := K) (hstar := hstar) hhsm
    have hC₁sq : 0 ≤ C₁ ^ 2 := pow_nonneg (inv_nonneg.mpr hbase.le) 2
    have h2 : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ M := by
      have ha : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (K : ℝ) ≤ (hstar : ℝ) := by exact_mod_cast hhsK
        linarith
      have hb : (2 : ℝ) ^ (-(K : ℝ) / 2) ≤ (m : ℝ) ^ (-(1 : ℝ)) := by
        have h1' : (2 : ℝ) ^ (-(K : ℝ) / 2) = ((2 : ℝ) ^ (-(K : ℝ))) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        rw [h1']
        have h2' : (2 : ℝ) ^ (-(K : ℝ)) ≤ (m : ℝ) ^ (-(2 : ℝ)) := by
          rw [hK]
          exact Char2Chowla.Part16.region_I_weight_bound (q := 2) (m := (m : ℝ)) (by norm_num) hmpos
        have h3' : ((2 : ℝ) ^ (-(K : ℝ))) ^ (1 / 2 : ℝ) ≤ ((m : ℝ) ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2' (by norm_num)
        have h4' : ((m : ℝ) ^ (-(2 : ℝ))) ^ (1 / 2 : ℝ) = (m : ℝ) ^ (-(1 : ℝ)) := by
          rw [← Real.rpow_mul hmpos.le]
          congr 1
          ring
        exact h3'.trans_eq h4'
      have hc : (m : ℝ) ^ (-(1 : ℝ)) ≤ M := Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
      exact ha.trans (hb.trans hc)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₁sq)
  -- Region III
  have hTIII : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
        ∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m =>
            F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K ∧
              (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ hstar ∧
              F₁.1.natDegree - (m + 1) / 2 - hstar <
                (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
          |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ M := by
    have h1 := region_III_real_bound_cutoff_R_full h₀ m K hstar (R := R) (y := y)
      hm3 hR1 rfl hy2 hlogR_le h36
    have h2 := region_III_tail_bound_36 (ε₀ := ε₀) (m := (m : ℝ)) hε₀0 hmexp1 hmexp36_
    have h3 : (m : ℝ)⁻¹ ≤ M := by
      rw [← Real.rpow_neg_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
    refine h1.trans ?_
    have h4 : Real.exp (Real.exp 1) * (m : ℝ) *
        Real.exp (-(36 / 100 : ℝ) * R * Real.log R + Real.exp 1 * R) ≤ (m : ℝ)⁻¹ := by
      rw [hR]
      exact h2
    exact h4.trans h3
  -- Region IV
  have hTIV : (1 / (2 : ℝ) ^ (2 * m)) *
      ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
        ∑ F₁ ∈ regionIVStratumFull m k h hstar y,
          |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤ K_IV * (K_main * D + 1) * M := by
    set Main : ℝ := (2 / 3 : ℝ) ^ (-(h₀.natDegree : ℝ)) *
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (-(2 * (1 - (2 / 3 : ℝ)))) *
      (y : ℝ) ^ (-(1 - (2 / 3 : ℝ))) with hMain
    set Tail₀ : ℝ := Real.exp (Real.exp 1) * (y : ℝ) *
      Real.exp (-α * ((m - K - hstar : ℕ) : ℝ) + Real.exp 1 * Real.exp (α * (y : ℝ)))
      with hTail₀
    have h1 := region_IV_real_bound_fullModulus h₀ hh₀ (m := m) (K := K)
      (hstar := hstar) (y := y) hm1 hy2 hKhalf hhsdeg hhsK2
      (fun F₁ hF₀ _ _ _ _ =>
        Char2Chowla.Part17f.exists_double_frob_crt_factorization hF₀ (by omega)
          (Char2Chowla.Part17g.natDegree_lt_of_mem_degreeLT F₁.2 hF₀) (by omega))
      hα0 hα1
    have h1' : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          ∑ F₁ ∈ regionIVStratumFull m k h hstar y,
            |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
        K_IV * ((4 : ℝ) ^ (m / (y + 1)) * (Main + Tail₀)) := by
      refine h1.trans_eq ?_
      dsimp only [K_IV, C₁, Main, Tail₀]
      ring
    have hMainnn : 0 ≤ Main := by
      dsimp only [Main]
      exact mul_nonneg
        (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hbase.le _))
        (Real.rpow_nonneg (by positivity) _)
    have hA : (4 : ℝ) ^ (m / (y + 1)) * Main ≤ K_main * D * M := by
      have hB : Main = K_main * (y : ℝ) ^ (-(1 - (2 / 3 : ℝ))) := by
        dsimp only [Main, K_main]
      have hKmnn : 0 ≤ K_main := by
        dsimp only [K_main]
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hbase.le _)
      have hyn : (y : ℝ) ^ (-(1 - (2 / 3 : ℝ))) ≤
          D * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(1 / 3 : ℝ))) := by
        have hexp : -(1 - (2 / 3 : ℝ)) = -(1 / 3 : ℝ) := by norm_num
        rw [hexp, Real.rpow_neg hypos.le, ← Real.inv_rpow hypos.le]
        have hyinv : (y : ℝ)⁻¹ ≤ 2 * R / (m : ℝ) := by
          have h2 : (m : ℝ) ≤ 2 * R * (y : ℝ) := by
            calc (m : ℝ) ≤ (y : ℝ) * (2 * R) :=
                  (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hyR2
              _ = 2 * R * (y : ℝ) := by ring
          rw [le_div_iff₀ hmpos]
          have h3 : (y : ℝ)⁻¹ * (m : ℝ) ≤ 2 * R := by
            have h4 : (y : ℝ)⁻¹ * (m : ℝ) ≤ (y : ℝ)⁻¹ * (2 * R * (y : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
            have h5 : (y : ℝ)⁻¹ * (2 * R * (y : ℝ)) = 2 * R := by field_simp [hypos.ne']
            linarith
          exact h3
        have hstep1 : ((y : ℝ)⁻¹) ^ (1 / 3 : ℝ) ≤ (2 * R / (m : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hyinv (by norm_num)
        have hstep2 : (2 * R / (m : ℝ)) ^ (1 / 3 : ℝ) =
            (2 * R) ^ (1 / 3 : ℝ) * ((m : ℝ)⁻¹) ^ (1 / 3 : ℝ) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity)]
        have hstep3 : ((m : ℝ)⁻¹) ^ (1 / 3 : ℝ) = (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
          rw [Real.inv_rpow hmpos.le, ← Real.rpow_neg hmpos.le]
        have hstep4 : (2 * R) ^ (1 / 3 : ℝ) = (2 : ℝ) ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ) :=
          Real.mul_rpow (by norm_num) hRpos.le
        have hstep5 : R ^ (1 / 3 : ℝ) ≤ (Real.log (m : ℝ)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hRpos.le hRle (by norm_num)
        have hlogm_pow : Real.log (m : ℝ) ≤ (m : ℝ) ^ (3 * ε / 2) / (3 * ε / 2) := by
          have hδ : 0 < 3 * ε / 2 := by linarith
          have h1' : Real.log ((m : ℝ) ^ (3 * ε / 2)) ≤ (m : ℝ) ^ (3 * ε / 2) - 1 :=
            Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hmpos _)
          rw [Real.log_rpow hmpos] at h1'
          have h2' : (3 * ε / 2) * Real.log (m : ℝ) ≤ (m : ℝ) ^ (3 * ε / 2) := by linarith
          rwa [le_div_iff₀ hδ, mul_comm]
        have hstep6 : (Real.log (m : ℝ)) ^ (1 / 3 : ℝ) ≤
            ((m : ℝ) ^ (3 * ε / 2) / (3 * ε / 2)) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.log_nonneg hmR1) hlogm_pow (by norm_num)
        have hstep7 : ((m : ℝ) ^ (3 * ε / 2) / (3 * ε / 2)) ^ (1 / 3 : ℝ) =
            (m : ℝ) ^ (ε / 2) * ((3 * ε / 2 : ℝ)) ^ (-(1 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hmpos.le]
          congr 1
          · congr 1
            ring
          · rw [Real.inv_rpow (by positivity : 0 ≤ 3 * ε / 2),
              ← Real.rpow_neg (by positivity : 0 ≤ 3 * ε / 2)]
        calc ((y : ℝ)⁻¹) ^ (1 / 3 : ℝ)
            ≤ (2 * R / (m : ℝ)) ^ (1 / 3 : ℝ) := hstep1
          _ = (2 * R) ^ (1 / 3 : ℝ) * ((m : ℝ)⁻¹) ^ (1 / 3 : ℝ) := hstep2
          _ = (2 * R) ^ (1 / 3 : ℝ) * (m : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hstep3]
          _ = (2 : ℝ) ^ (1 / 3 : ℝ) * R ^ (1 / 3 : ℝ) * (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
                rw [hstep4]
          _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * (Real.log (m : ℝ)) ^ (1 / 3 : ℝ) *
                (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact mul_le_mul_of_nonneg_left hstep5 (by positivity)
          _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) *
                ((m : ℝ) ^ (ε / 2) * ((3 * ε / 2 : ℝ)) ^ (-(1 / 3 : ℝ))) *
                (m : ℝ) ^ (-(1 / 3 : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                exact hstep6.trans_eq hstep7
          _ = D * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(1 / 3 : ℝ))) := by
                dsimp only [D]
                ring
      calc (4 : ℝ) ^ (m / (y + 1)) * Main
          = (4 : ℝ) ^ (m / (y + 1)) * (K_main * (y : ℝ) ^ (-(1 - (2 / 3 : ℝ)))) := by rw [hB]
        _ ≤ (m : ℝ) ^ (ε / 2) *
              (K_main * (D * ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(1 / 3 : ℝ))))) := by
              refine mul_le_mul (h4R.trans h4Rm) ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hyn hKmnn
        _ = K_main * D *
              ((m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (ε / 2) * (m : ℝ) ^ (-(1 / 3 : ℝ))) := by ring
        _ = K_main * D * M := by
              dsimp only [M]
              rw [← Real.rpow_add hmpos, ← Real.rpow_add hmpos]
              congr 2
              ring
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
        (by norm_num) hε₀0 hmexp1 hmexp49_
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
    have hB : (4 : ℝ) ^ (m / (y + 1)) * Tail₀ ≤ M := by
      calc (4 : ℝ) ^ (m / (y + 1)) * Tail₀
          ≤ (4 : ℝ) ^ R * ((m : ℝ)⁻¹) :=
            mul_le_mul h4R hTail (by positivity) (by positivity)
        _ ≤ (m : ℝ) ^ (ε / 2) * (m : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right h4Rm (by positivity)
        _ = (m : ℝ) ^ (ε / 2 + (-1 : ℝ)) := by
            rw [← Real.rpow_neg_one (m : ℝ), ← Real.rpow_add hmpos]
        _ ≤ M := Real.rpow_le_rpow_of_exponent_le hmR1 (by linarith)
    refine h1'.trans ?_
    have hKIVnn : 0 ≤ K_IV := by
      dsimp only [K_IV, C₁]
      exact mul_nonneg
        (mul_nonneg (inv_nonneg.mpr hbase.le) (Real.rpow_nonneg (by norm_num) _))
        (mul_nonneg (inv_nonneg.mpr hbase.le) (inv_nonneg.mpr hbase2.le))
    calc K_IV * ((4 : ℝ) ^ (m / (y + 1)) * (Main + Tail₀))
        = K_IV * ((4 : ℝ) ^ (m / (y + 1)) * Main +
            (4 : ℝ) ^ (m / (y + 1)) * Tail₀) := by ring
      _ ≤ K_IV * (K_main * D * M + M) :=
          mul_le_mul_of_nonneg_left (add_le_add hA hB) hKIVnn
      _ = K_IV * (K_main * D + 1) * M := by ring
  -- assemble the five regions
  refine (four_region_full_space_even_decomposition_full h₀ (m := m) (K := K) (hstar := hstar)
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
                F₁.1.natDegree - (m + 1) / 2 - hstar <
                  (Char2Chowla.Part17a.smoothAllPart y F₁.1).natDegree),
            |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      + (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ k ∈ Finset.Icc 1 K, ∑ h ∈ Finset.range (hstar + 1),
          ∑ F₁ ∈ regionIVStratumFull m k h hstar y,
            |∑ F₀ : Char2Chowla.Part16.MonicDeg m,
              Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
      M + M + C₁ ^ 2 * M + M + K_IV * (K_main * D + 1) * M :=
    add_le_add (add_le_add (add_le_add (add_le_add hT0 hTI) hTII) hTIII) hTIV
  exact hsum.trans_eq (by dsimp only [C]; ring)

open Classical in
/-- **Theorem 1.1 in the degree variable `n = 2m`, at rate `-(1/3) + ε`.** -/
theorem theorem_1_1_full_space_even_deg_zmod2_oneThird
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ m : ℕ, N₀ ≤ 2 * m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤
        C * ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε) := by
  obtain ⟨C, M₀, hC, hM⟩ := theorem_1_1_full_space_even_zmod2_oneThird h₀ hh₀ hε
  refine ⟨C * (2 : ℝ) ^ (1 / 3 : ℝ), 2 * M₀, mul_pos hC (by positivity), ?_⟩
  intro m hm
  have hm' : M₀ ≤ m := by omega
  have h1 := hM m hm'
  have hmnn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  have h2 : (m : ℝ) ^ (-(1 / 3 : ℝ) + ε) ≤
      (2 : ℝ) ^ (1 / 3 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε) := by
    by_cases hs : (-(1 / 3 : ℝ) + ε) ≤ 0
    · have h3 : (m : ℝ) ^ (-(1 / 3 : ℝ) + ε) =
          (2 : ℝ) ^ (-(-(1 / 3 : ℝ) + ε)) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε) := by
        rw [hcast, Real.mul_rpow (by norm_num) hmnn]
        have hne : (2 : ℝ) ^ (-(1 / 3 : ℝ) + ε) ≠ 0 := by positivity
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      have h5 : (2 : ℝ) ^ (-(-(1 / 3 : ℝ) + ε)) ≤ (2 : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [h3]
      exact mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg (by positivity) _)
    · have h5 : (m : ℝ) ^ (-(1 / 3 : ℝ) + ε) ≤ ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε) :=
        Real.rpow_le_rpow hmnn (by rw [hcast]; linarith) (by linarith)
      have h6 : 1 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
      calc (m : ℝ) ^ (-(1 / 3 : ℝ) + ε) ≤ ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε) := h5
        _ = 1 * ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε) := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ (1 / 3 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε) :=
            mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg (by positivity) _)
  calc |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀|
      ≤ C * (m : ℝ) ^ (-(1 / 3 : ℝ) + ε) := h1
    _ ≤ C * ((2 : ℝ) ^ (1 / 3 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left h2 hC.le
    _ = C * (2 : ℝ) ^ (1 / 3 : ℝ) * ((2 * m : ℕ) : ℝ) ^ (-(1 / 3 : ℝ) + ε) := by ring

open Classical in
/-- The `-(1/3) + ε` closure in the `2 * m` normalization. -/
theorem theorem_1_1_full_space_even_zmod2_oneThird_two_m
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤
        C * (2 * (m : ℝ)) ^ (-(1 / 3 : ℝ) + ε) := by
  obtain ⟨C, N₀, hC, hM⟩ := theorem_1_1_full_space_even_deg_zmod2_oneThird h₀ hh₀ hε
  refine ⟨C, N₀, hC, ?_⟩
  intro m hm
  have h1 := hM m (by omega)
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rwa [hcast] at h1

end Char2Chowla.Part18a
