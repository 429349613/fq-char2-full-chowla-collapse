/-
Released under the MIT license.
Depends on upstream `CappuChira/fq-char2-full-chowla-collapse` (MIT license).
-/
import Char2Chowla.Part29aTDualLocalAndVdCFq
import Char2Chowla.Part27b2DCompleteChowlaFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 29b: T-Dual Sub-Box Decomposition, Multi-Fibre CRT & Cross-Pair GCD Bounds over `K[X]`

Implements **§2.2(a)–(b)** and **§2.3(a)** of R4 v2 for **every** finite characteristic-2 field `K`
(`{K : Type*} [Field K] [Fintype K] [CharP K 2]`, `q = qK K = 2^r`):
1. Exact T-duality identities for `muK` in Type `♯` (`¬ (X ∣ G)`) and Type `*` (`X ∣ G`),
   leading-coefficient/degree preservation under lower-degree shifts, normalized conductor `tdualModK`,
   and affine pullback identities for `tdualAffineK`.
2. Even-part shift grouping (`uShiftsK`, `vShiftsAtK`, `tdualBadShiftPolyK`), cross-pair GCD modulus
   `crossGcdPolyK`, and `TDualAdmissibleSplitK` / `tdualSplitVdCRhsK`.
3. Multi-fibre T-dual CRT factorization (`tdual_multi_fibre_crt_split_K`) and sub-box VdC bound
   (`tdual_subBox_avg_le_splitVdCRhs_K`) feeding directly into `Part29a.subBoxSumK_tdual_avg_le`.
4. Normalized Gram inner sums `gramInnerEvenK` (`m_box = m - 1`, via `muK_frob_single_odd`) and
   `gramInnerOddK` (`m_box = m - 2 * κmax`, via `muK_frob_single_even`), proving
   `gramInnerEvenK_avg_le_splitVdCRhs_K` and `gramInnerOddK_avg_le_splitVdCRhs_K`.
5. Cross-pair GCD & diagonal 3-line union bound (`HasBadCrossGcdK`, `card_badCrossGcd_even_le`,
   `card_badCrossGcd_odd_le`, `crossGcdPolyK_natDegree_le_of_not_bad`).

Every declaration depends only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Char2Chowla.Part29b

open Polynomial Finset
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
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Exact T-Duality Identities for `muK`, Monicity & `tdualModK` -/

omit [Fintype K] [CharP K 2] in
theorem muK_X : muK (Polynomial.X : K[X]) = -1 :=
  muK_irreducible Polynomial.irreducible_X

omit [Fintype K] [CharP K 2] in
theorem isCoprime_X_of_not_dvd {F : K[X]} (h : ¬ (Polynomial.X ∣ F)) :
    IsCoprime (Polynomial.X : K[X]) F :=
  Polynomial.irreducible_X.coprime_iff_not_dvd.mpr h

omit [Fintype K] [CharP K 2] in
theorem muK_X_mul_of_not_dvd {F : K[X]} (h : ¬ (Polynomial.X ∣ F)) :
    muK (Polynomial.X * F) = - muK F := by
  rw [muK_mul_coprime (isCoprime_X_of_not_dvd h), muK_X, neg_one_mul]

omit [Fintype K] [CharP K 2] in
theorem not_dvd_X_frob_of_not_dvd {G W : K[X]} (h : ¬ (Polynomial.X ∣ G)) :
    ¬ (Polynomial.X ∣ G ^ 2 + Polynomial.X * W ^ 2) := by
  intro hdvd
  have hG2 : Polynomial.X ∣ G ^ 2 := by
    have heq : G ^ 2 = (G ^ 2 + Polynomial.X * W ^ 2) - Polynomial.X * W ^ 2 := by ring
    rw [heq]; exact dvd_sub hdvd (dvd_mul_right _ _)
  have hPrX : Prime (Polynomial.X : K[X]) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X
  exact h (hPrX.dvd_of_dvd_pow hG2)

omit [Fintype K] [CharP K 2] in
/-- **Exact Type `♯` T-duality identity** (`¬ (X ∣ G)`):
`muK (G² + X · (F₁ + w)²) = - muK ((C s · X · F₁ + C s · X · w)² + X · (C s · G)²)`. -/
theorem muK_tdual_sharp_K {G F₁ w : K[X]} (hG : ¬ (Polynomial.X ∣ G)) {s : K} (hs : s ≠ 0) :
    muK (G ^ 2 + Polynomial.X * (F₁ + w) ^ 2) =
      - muK ((Polynomial.C s * Polynomial.X * F₁ + Polynomial.C s * Polynomial.X * w) ^ 2 +
             Polynomial.X * (Polynomial.C s * G) ^ 2) := by
  have halg : (Polynomial.C s * Polynomial.X * F₁ + Polynomial.C s * Polynomial.X * w) ^ 2 +
      Polynomial.X * (Polynomial.C s * G) ^ 2 =
      Polynomial.C (s ^ 2) * (Polynomial.X * (G ^ 2 + Polynomial.X * (F₁ + w) ^ 2)) := by
    rw [map_pow]; ring
  rw [halg, muK_C_mul (pow_ne_zero 2 hs), muK_X_mul_of_not_dvd (not_dvd_X_frob_of_not_dvd hG),
    neg_neg]

omit [Fintype K] [CharP K 2] in
/-- **Exact Type `*` T-duality identity** (`G = X · G₁`):
`muK ((X · G₁)² + X · (F₁ + w)²) = if X ∣ F₁ + w then 0 else - muK ((C s · F₁ + C s · w)² + X · (C s · G₁)²)`. -/
theorem muK_tdual_star_K {G₁ F₁ w : K[X]} {s : K} (hs : s ≠ 0) :
    muK ((Polynomial.X * G₁) ^ 2 + Polynomial.X * (F₁ + w) ^ 2) =
      if Polynomial.X ∣ F₁ + w then 0
      else - muK ((Polynomial.C s * F₁ + Polynomial.C s * w) ^ 2 +
                  Polynomial.X * (Polynomial.C s * G₁) ^ 2) := by
  by_cases hXw : Polynomial.X ∣ F₁ + w
  · rw [ite_eq_left hXw]
    have hX2 : Polynomial.X ^ 2 ∣ (Polynomial.X * G₁) ^ 2 + Polynomial.X * (F₁ + w) ^ 2 := by
      have h1 : Polynomial.X ^ 2 ∣ (Polynomial.X * G₁) ^ 2 := by rw [mul_pow]; exact dvd_mul_right _ _
      have h2 : Polynomial.X ^ 2 ∣ Polynomial.X * (F₁ + w) ^ 2 :=
        dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXw 2) _
      exact dvd_add h1 h2
    have hnsf : ¬ Squarefree ((Polynomial.X * G₁) ^ 2 + Polynomial.X * (F₁ + w) ^ 2) := fun hsf =>
      Polynomial.irreducible_X.not_isUnit (hsf Polynomial.X (by simpa [sq] using hX2))
    exact muK_of_not_squarefree hnsf
  · rw [ite_eq_right hXw]
    have hfac : (Polynomial.X * G₁) ^ 2 + Polynomial.X * (F₁ + w) ^ 2 =
        Polynomial.X * ((F₁ + w) ^ 2 + Polynomial.X * G₁ ^ 2) := by ring
    have halg : (Polynomial.C s * F₁ + Polynomial.C s * w) ^ 2 +
        Polynomial.X * (Polynomial.C s * G₁) ^ 2 =
        Polynomial.C (s ^ 2) * ((F₁ + w) ^ 2 + Polynomial.X * G₁ ^ 2) := by
      rw [map_pow]; ring
    rw [hfac, halg, muK_C_mul (pow_ne_zero 2 hs),
      muK_X_mul_of_not_dvd (not_dvd_X_frob_of_not_dvd hXw)]

omit [Fintype K] [CharP K 2] in
/-- Type `*` T-duality written directly in terms of `G` with `X ∣ G` and `G /ₘ X`. -/
theorem muK_tdual_star_dvd_K {G F₁ w : K[X]} (hG : Polynomial.X ∣ G) {s : K} (hs : s ≠ 0) :
    muK (G ^ 2 + Polynomial.X * (F₁ + w) ^ 2) =
      if Polynomial.X ∣ F₁ + w then 0
      else - muK ((Polynomial.C s * F₁ + Polynomial.C s * w) ^ 2 +
                  Polynomial.X * (Polynomial.C s * (G /ₘ Polynomial.X)) ^ 2) := by
  have hdiv : G = Polynomial.X * (G /ₘ Polynomial.X) := by
    have h := Polynomial.modByMonic_add_div G Polynomial.X
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr hG, zero_add] at h
    exact h.symm
  conv_lhs => rw [hdiv]
  exact muK_tdual_star_K hs

omit [Fintype K] [CharP K 2] in
/-- Lower-degree shift preserves both leading coefficient and `natDegree`. -/
theorem add_leadingCoeff_and_natDegree_eq {F₀ u : K[X]} (h : u.natDegree < F₀.natDegree) :
    (F₀ + u).leadingCoeff = F₀.leadingCoeff ∧ (F₀ + u).natDegree = F₀.natDegree := by
  have hF0 : F₀ ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at h; omega
  have hlt : u.degree < F₀.degree := by
    rw [Polynomial.degree_eq_natDegree hF0]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr h)
  exact ⟨by rw [add_comm]; exact Polynomial.leadingCoeff_add_of_degree_lt hlt,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt h⟩

omit [Fintype K] [CharP K 2] in
/-- Scaling by `C c⁻¹` produces a monic polynomial whenever `G.leadingCoeff = c ≠ 0`. -/
theorem monic_C_inv_mul_of_leadingCoeff {G : K[X]} {c : K} (hc : c ≠ 0)
    (hlc : G.leadingCoeff = c) : (Polynomial.C c⁻¹ * G).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hlc,
    inv_mul_cancel₀ hc]

omit [Fintype K] [CharP K 2] in
/-- If `X ∣ G` and `G.leadingCoeff = c ≠ 0`, then `C c⁻¹ * (G /ₘ X)` is monic of degree `G.natDegree - 1`. -/
theorem monic_C_inv_mul_div_X {G : K[X]} {c : K} (hc : c ≠ 0) (hlc : G.leadingCoeff = c)
    (hXG : Polynomial.X ∣ G) :
    (Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)).Monic ∧
    (Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)).natDegree = G.natDegree - 1 := by
  have hG0 : G ≠ 0 := fun h0 => hc (by rw [← hlc, h0, Polynomial.leadingCoeff_zero])
  have hdiv : Polynomial.X * (G /ₘ Polynomial.X) = G := by
    have h := Polynomial.modByMonic_add_div G Polynomial.X
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr hXG, zero_add] at h
  have hq0 : G /ₘ Polynomial.X ≠ 0 := fun h0 => hG0 (by rw [← hdiv, h0, mul_zero])
  have hqlc : (G /ₘ Polynomial.X).leadingCoeff = c := by
    have h := congrArg Polynomial.leadingCoeff hdiv
    rwa [Polynomial.leadingCoeff_mul, Polynomial.monic_X.leadingCoeff, one_mul, hlc] at h
  have hqdeg : (G /ₘ Polynomial.X).natDegree = G.natDegree - 1 := by
    have h := congrArg Polynomial.natDegree hdiv
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X] at h; omega
  exact ⟨monic_C_inv_mul_of_leadingCoeff hc hqlc,
    by rw [Polynomial.natDegree_C_mul (inv_ne_zero hc), hqdeg]⟩

/-- Normalized T-dual conductor modulus: `C c⁻¹ * (G /ₘ X)` for Type `*` (`X ∣ G`),
and `C c⁻¹ * G` for Type `♯` (`¬ (X ∣ G)`). -/
noncomputable def tdualModK (c : K) (G : K[X]) : K[X] :=
  if Polynomial.X ∣ G then Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)
  else Polynomial.C c⁻¹ * G

omit [Fintype K] [CharP K 2] in
theorem tdualModK_monic {G : K[X]} {c : K} (hc : c ≠ 0) (hlc : G.leadingCoeff = c) :
    (tdualModK c G).Monic := by
  unfold tdualModK; split_ifs with hXG
  · exact (monic_C_inv_mul_div_X hc hlc hXG).1
  · exact monic_C_inv_mul_of_leadingCoeff hc hlc

omit [Fintype K] [CharP K 2] in
theorem tdualModK_natDegree {G : K[X]} {c : K} (hc : c ≠ 0) (hlc : G.leadingCoeff = c) :
    (tdualModK c G).natDegree = if Polynomial.X ∣ G then G.natDegree - 1 else G.natDegree := by
  unfold tdualModK; split_ifs with hXG
  · exact (monic_C_inv_mul_div_X hc hlc hXG).2
  · exact Polynomial.natDegree_C_mul (inv_ne_zero hc)

omit [Fintype K] [CharP K 2] in
theorem C_inv_mul_eq_tdualModK {G : K[X]} (c : K) :
    Polynomial.C c⁻¹ * G = (if Polynomial.X ∣ G then Polynomial.X else 1) * tdualModK c G := by
  unfold tdualModK; split_ifs with hXG
  · have hdiv : Polynomial.X * (G /ₘ Polynomial.X) = G := by
      have h := Polynomial.modByMonic_add_div G Polynomial.X
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).mpr hXG, zero_add] at h
    calc Polynomial.C c⁻¹ * G = Polynomial.C c⁻¹ * (Polynomial.X * (G /ₘ Polynomial.X)) := by rw [hdiv]
      _ = Polynomial.X * (Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)) := by ring
  · simp

omit [Fintype K] [CharP K 2] in
theorem multK_tdualModK_le {G P : K[X]} {c : K} (hc : c ≠ 0) (hG0 : G ≠ 0)
    (hPm : P.Monic) (hPr : Prime P) :
    multK (tdualModK c G) P ≤ multK (Polynomial.C c⁻¹ * G) P := by
  have hCG0 : Polynomial.C c⁻¹ * G ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hG0
  have hM0 : tdualModK c G ≠ 0 := fun h0 => by
    have h := C_inv_mul_eq_tdualModK c (G := G); rw [h0, mul_zero] at h; exact hCG0 h
  have hdvd : tdualModK c G ∣ Polynomial.C c⁻¹ * G :=
    ⟨if Polynomial.X ∣ G then Polynomial.X else 1, by rw [C_inv_mul_eq_tdualModK c, mul_comm]⟩
  exact (pow_dvd_iff_multK_le hPm hPr hCG0 _).mp
    (dvd_trans ((pow_dvd_iff_multK_le hPm hPr hM0 _).mpr le_rfl) hdvd)

omit [Fintype K] [CharP K 2] in
theorem multK_tdualModK_eq_of_ne_X {G P : K[X]} {c : K} (hc : c ≠ 0) (hG0 : G ≠ 0)
    (hPm : P.Monic) (hPr : Prime P) (hPX : P ≠ Polynomial.X) :
    multK (tdualModK c G) P = multK (Polynomial.C c⁻¹ * G) P := by
  have hCG0 : Polynomial.C c⁻¹ * G ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hG0
  have hM0 : tdualModK c G ≠ 0 := fun h0 => by
    have h := C_inv_mul_eq_tdualModK c (G := G); rw [h0, mul_zero] at h; exact hCG0 h
  apply le_antisymm (multK_tdualModK_le hc hG0 hPm hPr)
  have hpow : P ^ multK (Polynomial.C c⁻¹ * G) P ∣
      (if Polynomial.X ∣ G then Polynomial.X else 1) * tdualModK c G := by
    rw [← C_inv_mul_eq_tdualModK c]
    exact (pow_dvd_iff_multK_le hPm hPr hCG0 _).mpr le_rfl
  have hcop : IsCoprime (P ^ multK (Polynomial.C c⁻¹ * G) P)
      (if Polynomial.X ∣ G then Polynomial.X else 1) := by
    split_ifs
    · exact (isCoprime_X_of_monic_irred_ne_X hPm hPr.irreducible hPX).symm.pow_left
    · exact isCoprime_one_right
  exact (pow_dvd_iff_multK_le hPm hPr hM0 _).mp (hcop.dvd_of_dvd_mul_left hpow)

omit [Fintype K] [CharP K 2] in
theorem sqfullPartK_tdualModK_dvd {G : K[X]} {c : K} (hc : c ≠ 0) (hG0 : G ≠ 0) :
    sqfullPartK (tdualModK c G) ∣ sqfullPartK (Polynomial.C c⁻¹ * G) := by
  have hCG0 : Polynomial.C c⁻¹ * G ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hG0
  have hM0 : tdualModK c G ≠ 0 := fun h0 => by
    have h := C_inv_mul_eq_tdualModK c (G := G); rw [h0, mul_zero] at h; exact hCG0 h
  unfold sqfullPartK
  set S₁ := (irredSuppK (tdualModK c G)).filter (fun P => 2 ≤ multK (tdualModK c G) P)
  set S₂ := (irredSuppK (Polynomial.C c⁻¹ * G)).filter (fun P => 2 ≤ multK (Polynomial.C c⁻¹ * G) P)
  have hsub : S₁ ⊆ S₂ := by
    intro P hP
    obtain ⟨hPm, h2⟩ := Finset.mem_filter.mp hP
    have hPmon := monic_of_mem_irredSuppK hPm; have hPpr := prime_of_mem_irredSuppK hPm
    have hle := multK_tdualModK_le hc hG0 hPmon hPpr
    refine Finset.mem_filter.mpr ⟨(mem_irredSuppK_iff hCG0).mpr
      ⟨hPmon, hPpr.irreducible, (dvd_iff_multK_pos hPmon hPpr hCG0).mpr (by omega)⟩, by omega⟩
  calc ∏ P ∈ S₁, P ^ multK (tdualModK c G) P
      ∣ ∏ P ∈ S₁, P ^ multK (Polynomial.C c⁻¹ * G) P :=
        Finset.prod_dvd_prod_of_dvd _ _ (fun P hP => by
          have hPm := (Finset.mem_filter.mp hP).1
          exact pow_dvd_pow P (multK_tdualModK_le hc hG0 (monic_of_mem_irredSuppK hPm)
            (prime_of_mem_irredSuppK hPm)))
    _ ∣ ∏ P ∈ S₂, P ^ multK (Polynomial.C c⁻¹ * G) P :=
        Finset.prod_dvd_prod_of_subset _ _ _ hsub

omit [Fintype K] [CharP K 2] in
theorem mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X {G P : K[X]} {c : K}
    (hc : c ≠ 0) (hG0 : G ≠ 0) (hPX : P ≠ Polynomial.X) :
    P ∈ irredSuppK (sqfreePartK (tdualModK c G)) ↔
      P ∈ irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * G)) := by
  have hCG0 : Polynomial.C c⁻¹ * G ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hG0
  have hM0 : tdualModK c G ≠ 0 := fun h0 => by
    have h := C_inv_mul_eq_tdualModK c (G := G); rw [h0, mul_zero] at h; exact hCG0 h
  rw [mem_irredSuppK_sqfreePartK, mem_irredSuppK_sqfreePartK]
  constructor
  · rintro ⟨hPm, hm1⟩
    have hPmon := monic_of_mem_irredSuppK hPm; have hPpr := prime_of_mem_irredSuppK hPm
    have heq := multK_tdualModK_eq_of_ne_X hc hG0 hPmon hPpr hPX
    exact ⟨(mem_irredSuppK_iff hCG0).mpr
      ⟨hPmon, hPpr.irreducible, (dvd_iff_multK_pos hPmon hPpr hCG0).mpr (by omega)⟩, by omega⟩
  · rintro ⟨hPm, hm1⟩
    have hPmon := monic_of_mem_irredSuppK hPm; have hPpr := prime_of_mem_irredSuppK hPm
    have heq := multK_tdualModK_eq_of_ne_X hc hG0 hPmon hPpr hPX
    exact ⟨(mem_irredSuppK_iff hM0).mpr
      ⟨hPmon, hPpr.irreducible, (dvd_iff_multK_pos hPmon hPpr hM0).mpr (by omega)⟩, by omega⟩

/-- Affine constant offset `c_aff` of the T-dual pullback at base `F₁_base` and leading coeff `c`. -/
noncomputable def tdualCaffK (c : K) (F₁_base : K[X]) (isTdiv : Bool) : K[X] × K[X] :=
  if isTdiv then splitPairK (Polynomial.C c⁻¹ * F₁_base)
  else splitPairK (Polynomial.C c⁻¹ * (Polynomial.X * F₁_base))

/-- Effective T-dual pole shift `w_eff` for odd-part shift `v` and leading coeff `c`. -/
noncomputable def tdualShiftK (c : K) (isTdiv : Bool) (v : K[X]) : K[X] :=
  if isTdiv then Polynomial.C c⁻¹ * v
  else Polynomial.C c⁻¹ * Polynomial.X * v

/-- Exact Frobenius-norm pullback identity on a sub-box `F₁(x) = F₁_base + X * frobNormMapK x`:
`frobNormMapK (tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x) + tdualShiftK c isTdiv v`
equals `C c⁻¹ * (F₁(x) + v)` (Type `*`) or `C c⁻¹ * X * (F₁(x) + v)` (Type `♯`). -/
theorem frobNormMapK_tdualAffineK_add_shift (c : K) (F₁_base v : K[X])
    (isTdiv : Bool) (x : K[X] × K[X]) :
    frobNormMapK (tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x) +
      tdualShiftK c isTdiv v =
      if isTdiv then Polynomial.C c⁻¹ * (F₁_base + Polynomial.X * frobNormMapK x + v)
      else Polynomial.C c⁻¹ * Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) := by
  rw [frobNormMapK_tdualAffineK]
  cases isTdiv
  · simp only [Bool.false_eq_true, ↓reduceIte, tdualNormScaleK, tdualCaffK, tdualShiftK,
      sq_sqrtK, frobNormMapK_splitPairK]
    ring
  · simp only [↓reduceIte, tdualNormScaleK, tdualCaffK, tdualShiftK,
      sq_sqrtK, frobNormMapK_splitPairK]
    ring

/-! ## §2. Even-Part Shift Grouping, `crossGcdPolyK` & `TDualAdmissibleSplitK` -/

/-- Distinct even-part shifts `u = split0K (h j)` for `j : Fin L`. -/
noncomputable def uShiftsK {L : ℕ} (h : Fin L → K[X]) : Finset K[X] :=
  Finset.univ.image (fun j => split0K (h j))

/-- Odd-part shifts `v = split1K (h j)` paired with even-part shift `u`. -/
noncomputable def vShiftsAtK {L : ℕ} (h : Fin L → K[X]) (u : K[X]) : Finset K[X] :=
  (Finset.univ.filter (fun j => split0K (h j) = u)).image (fun j => split1K (h j))

/-- Explicit monicization `C p.leadingCoeff⁻¹ * p`. -/
noncomputable def monicizePolyK (p : K[X]) : K[X] :=
  Polynomial.C p.leadingCoeff⁻¹ * p

omit [Fintype K] [CharP K 2] in
theorem monicizePolyK_monic {p : K[X]} (hp : p ≠ 0) : (monicizePolyK p).Monic := by
  unfold monicizePolyK Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)]

omit [Fintype K] [CharP K 2] in
theorem dvd_monicizePolyK (p : K[X]) : p ∣ monicizePolyK p :=
  ⟨Polynomial.C p.leadingCoeff⁻¹, mul_comm _ _⟩

/-- Monic T-dual bad-shift discriminant: product of monicized nonzero `u₁ + u₂` (`u₁ ≠ u₂ ∈ uShiftsK h`)
and monicized nonzero `v₁ + v₂` (`v₁ ≠ v₂ ∈ vShiftsAtK h u`). -/
noncomputable def tdualBadShiftPolyK {L : ℕ} (h : Fin L → K[X]) : K[X] :=
  (∏ p ∈ (uShiftsK h ×ˢ uShiftsK h).filter (fun p => p.1 ≠ p.2), monicizePolyK (p.1 + p.2)) *
    ∏ u ∈ uShiftsK h,
      ∏ p ∈ (vShiftsAtK h u ×ˢ vShiftsAtK h u).filter (fun p => p.1 ≠ p.2),
        monicizePolyK (p.1 + p.2)

theorem uShiftsK_card_pos {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) :
    1 ≤ (uShiftsK h).card :=
  Finset.card_pos.mpr ⟨split0K (h ⟨0, by omega⟩),
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩

theorem uShiftsK_card_le {L : ℕ} (h : Fin L → K[X]) :
    (uShiftsK h).card ≤ L := by
  unfold uShiftsK
  simpa using (Finset.card_image_le (f := fun j => split0K (h j)) (s := Finset.univ))

theorem vShiftsAtK_card_pos {L : ℕ} {h : Fin L → K[X]} {u : K[X]}
    (hu : u ∈ uShiftsK h) : 1 ≤ (vShiftsAtK h u).card := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
  exact Finset.card_pos.mpr ⟨split1K (h j),
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩⟩

theorem vShiftsAtK_card_le {L : ℕ} (h : Fin L → K[X]) (u : K[X]) :
    (vShiftsAtK h u).card ≤ L := by
  calc (vShiftsAtK h u).card
      ≤ (Finset.univ.filter (fun j : Fin L => split0K (h j) = u)).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = L := by simp

theorem tdualBadShiftPolyK_monic {L : ℕ} (h : Fin L → K[X]) :
    (tdualBadShiftPolyK h).Monic := by
  unfold tdualBadShiftPolyK
  refine (Polynomial.monic_prod_of_monic _ _ (fun p hp => ?_)).mul
    (Polynomial.monic_prod_of_monic _ _ (fun u _ =>
      Polynomial.monic_prod_of_monic _ _ (fun p hp => ?_)))
  · exact monicizePolyK_monic (fun h0 =>
      (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))
  · exact monicizePolyK_monic (fun h0 =>
      (Finset.mem_filter.mp hp).2 (add_eq_zero_iff_eq_polyK.mp h0))

theorem dvd_tdualBadShiftPolyK_of_ne_uShift {L : ℕ} {h : Fin L → K[X]} {u₁ u₂ : K[X]}
    (hu₁ : u₁ ∈ uShiftsK h) (hu₂ : u₂ ∈ uShiftsK h) (hne : u₁ ≠ u₂) :
    u₁ + u₂ ∣ tdualBadShiftPolyK h := by
  unfold tdualBadShiftPolyK
  refine dvd_mul_of_dvd_left (dvd_trans (dvd_monicizePolyK (u₁ + u₂)) ?_) _
  refine Finset.dvd_prod_of_mem (fun p : K[X] × K[X] => monicizePolyK (p.1 + p.2)) (a := (u₁, u₂)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hne⟩

theorem dvd_tdualBadShiftPolyK_of_ne_vShift {L : ℕ} {h : Fin L → K[X]} {u v₁ v₂ : K[X]}
    (hu : u ∈ uShiftsK h) (hv₁ : v₁ ∈ vShiftsAtK h u) (hv₂ : v₂ ∈ vShiftsAtK h u)
    (hne : v₁ ≠ v₂) : v₁ + v₂ ∣ tdualBadShiftPolyK h := by
  unfold tdualBadShiftPolyK
  refine dvd_mul_of_dvd_right (dvd_trans (dvd_trans (dvd_monicizePolyK (v₁ + v₂)) ?_)
    (Finset.dvd_prod_of_mem (fun w =>
      ∏ p ∈ (vShiftsAtK h w ×ˢ vShiftsAtK h w).filter (fun p => p.1 ≠ p.2),
        monicizePolyK (p.1 + p.2)) hu)) _
  refine Finset.dvd_prod_of_mem (fun p : K[X] × K[X] => monicizePolyK (p.1 + p.2)) (a := (v₁, v₂)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩

/-- Grouping `∏ j, muK (F₀² + X F₁² + h j)` by distinct even-part shifts `u ∈ uShiftsK h`. -/
theorem prod_muK_eq_prod_uShifts {L : ℕ} {h : Fin L → K[X]}
    (hinj : Function.Injective h) (F₀ F₁ : K[X]) :
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) =
      ∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u,
        muK ((F₀ + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) := by
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin L)), split0K (h j) ∈ uShiftsK h :=
    fun j _ => Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl (fun u _ => ?_)
  unfold vShiftsAtK
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl (fun j hj => ?_)
    have hu : split0K (h j) = u := (Finset.mem_filter.mp hj).2
    congr 1
    rw [← hu, CharTwo.add_sq, CharTwo.add_sq]
    have hsp := (frobenius_split_exists_K (h j)).symm
    calc F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j
        = F₀ ^ 2 + Polynomial.X * F₁ ^ 2 +
            (split0K (h j) ^ 2 + Polynomial.X * split1K (h j) ^ 2) := by conv_lhs => rw [← hsp]
      _ = _ := by ring
  · intro i hi j hj heq
    dsimp only at heq
    have hu1 : split0K (h i) = u := (Finset.mem_filter.mp hi).2
    have hu2 : split0K (h j) = u := (Finset.mem_filter.mp hj).2
    apply hinj
    rw [frobenius_split_exists_K (h i), frobenius_split_exists_K (h j), hu1, hu2, heq]

/-- Monic GCD of two polynomials in `K[X]` (defaults to `1` if both are zero). -/
noncomputable def monicGcdK (a b : K[X]) : K[X] :=
  let g := EuclideanDomain.gcd a b
  if g = 0 then 1 else Polynomial.C g.leadingCoeff⁻¹ * g

omit [Fintype K] [CharP K 2] in
theorem monicGcdK_monic (a b : K[X]) : (monicGcdK a b).Monic := by
  unfold monicGcdK; dsimp only; split_ifs with h0
  · exact Polynomial.monic_one
  · exact monicizePolyK_monic h0

omit [Fintype K] [CharP K 2] in
theorem monicGcdK_dvd_left {a b : K[X]} (hab : a ≠ 0 ∨ b ≠ 0) : monicGcdK a b ∣ a := by
  have hg0 : EuclideanDomain.gcd a b ≠ 0 := fun h0 => by
    have ⟨ha, hb⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h0
    rcases hab with ha' | hb' <;> [exact ha' ha; exact hb' hb]
  unfold monicGcdK; dsimp only; rw [ite_eq_right hg0]
  have hu : IsUnit (Polynomial.C (EuclideanDomain.gcd a b).leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))
  exact (Associated.dvd_iff_dvd_left ⟨hu.unit, by simp [mul_comm]⟩).mp (EuclideanDomain.gcd_dvd_left a b)

omit [Fintype K] [CharP K 2] in
theorem monicGcdK_dvd_right {a b : K[X]} (hab : a ≠ 0 ∨ b ≠ 0) : monicGcdK a b ∣ b := by
  have hg0 : EuclideanDomain.gcd a b ≠ 0 := fun h0 => by
    have ⟨ha, hb⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h0
    rcases hab with ha' | hb' <;> [exact ha' ha; exact hb' hb]
  unfold monicGcdK; dsimp only; rw [ite_eq_right hg0]
  have hu : IsUnit (Polynomial.C (EuclideanDomain.gcd a b).leadingCoeff⁻¹) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg0)))
  exact (Associated.dvd_iff_dvd_left ⟨hu.unit, by simp [mul_comm]⟩).mp (EuclideanDomain.gcd_dvd_right a b)

omit [Fintype K] [CharP K 2] in
theorem dvd_monicGcdK {a b d : K[X]} (hab : a ≠ 0 ∨ b ≠ 0) (hda : d ∣ a) (hdb : d ∣ b) :
    d ∣ monicGcdK a b := by
  have hg0 : EuclideanDomain.gcd a b ≠ 0 := fun h0 => by
    have ⟨ha, hb⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h0
    rcases hab with ha' | hb' <;> [exact ha' ha; exact hb' hb]
  unfold monicGcdK; dsimp only; rw [ite_eq_right hg0]
  exact dvd_mul_of_dvd_right (EuclideanDomain.dvd_gcd hda hdb) _

/-- Monic cross-pair GCD modulus `D_cross(F₀, F₀') = ∏_{u₁, u₂ ∈ uShiftsK h} monicGcdK (F₀+u₁) (F₀'+u₂)`. -/
noncomputable def crossGcdPolyK {L : ℕ} (h : Fin L → K[X]) (F₀ F₀' : K[X]) : K[X] :=
  ∏ p ∈ uShiftsK h ×ˢ uShiftsK h, monicGcdK (F₀ + p.1) (F₀' + p.2)

theorem crossGcdPolyK_monic {L : ℕ} (h : Fin L → K[X]) (F₀ F₀' : K[X]) :
    (crossGcdPolyK h F₀ F₀').Monic :=
  Polynomial.monic_prod_of_monic _ _ (fun _ _ => monicGcdK_monic _ _)

theorem dvd_crossGcdPolyK {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' u₁ u₂ d : K[X]}
    (hu₁ : u₁ ∈ uShiftsK h) (hu₂ : u₂ ∈ uShiftsK h)
    (hne : F₀ + u₁ ≠ 0 ∨ F₀' + u₂ ≠ 0) (hd1 : d ∣ F₀ + u₁) (hd2 : d ∣ F₀' + u₂) :
    d ∣ crossGcdPolyK h F₀ F₀' := by
  unfold crossGcdPolyK
  refine dvd_trans (dvd_monicGcdK hne hd1 hd2) ?_
  refine Finset.dvd_prod_of_mem (fun p : K[X] × K[X] => monicGcdK (F₀ + p.1) (F₀' + p.2)) (a := (u₁, u₂)) ?_
  exact Finset.mem_product.mpr ⟨hu₁, hu₂⟩

/-- Admissible T-dual coprime partition `(R, Bs, Qstar)` for the pair `(F₀, F₀')` with common
leading coefficient `c ≠ 0` at box dimension `m_box` and smoothness threshold `j₀`. -/
structure TDualAdmissibleSplitK {L : ℕ} (h : Fin L → K[X]) (c : K) (F₀ F₀' : K[X])
    (m_box j₀ : ℕ) where
  R : K[X]
  Bs : List K[X]
  Qstar : K[X]
  hRm : R.Monic
  hXR : Polynomial.X ∣ R
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : tdualBadShiftPolyK h ∣ R
  hcrossR : crossGcdPolyK h F₀ F₀' ∣ R
  hsqfR0 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u)) ∣ R
  hsqfR1 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀' + u)) ∣ R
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
  hcover0 : ∀ u ∈ uShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * (F₀ + u))),
    P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hcover1 : ∀ u ∈ uShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * (F₀' + u))),
    P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
    ∃ u ∈ uShiftsK h,
      P ∈ irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * (F₀ + u))) ∨
      P ∈ irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * (F₀' + u)))

/-- Abstract numeric T-dual VdC RHS associated to a `TDualAdmissibleSplitK`. -/
noncomputable def tdualSplitVdCRhsK {L : ℕ} {h : Fin L → K[X]} {c : K} {F₀ F₀' : K[X]}
    {m_box j₀ : ℕ} (S : TDualAdmissibleSplitK h c F₀ F₀' m_box j₀) : ℝ :=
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

theorem tdualSplitVdCRhsK_nonneg {L : ℕ} {h : Fin L → K[X]} {c : K} {F₀ F₀' : K[X]}
    {m_box j₀ : ℕ} (S : TDualAdmissibleSplitK h c F₀ F₀' m_box j₀) :
    0 ≤ tdualSplitVdCRhsK S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold tdualSplitVdCRhsK
  refine Real.rpow_nonneg (add_nonneg ?_ (Real.sqrt_nonneg _)) _
  exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _)))

/-! ## §3. T-Dual Multi-Fibre CRT Factorization & Sub-Box VdC Bound -/

/-- Effective pole-shift finset `U_eff` for conductor `(side, u)`. -/
noncomputable def tdualUShiftsK {L : ℕ} (c : K) (isTdiv : Bool) (h : Fin L → K[X]) (u : K[X]) :
    Finset K[X] :=
  (vShiftsAtK h u).image (tdualShiftK c isTdiv)

omit [Fintype K] [CharP K 2] in
private theorem tdualShiftK_injective {c : K} (hc : c ≠ 0) (isTdiv : Bool) :
    Function.Injective (tdualShiftK c isTdiv) := by
  intro v₁ v₂ heq
  cases isTdiv
  · simp only [tdualShiftK, Bool.false_eq_true, ↓reduceIte] at heq
    exact mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) Polynomial.X_ne_zero) heq
  · simp only [tdualShiftK, ↓reduceIte] at heq
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) heq

omit [Fintype K] [CharP K 2] in
private theorem list_prod_monic_of_forall_K' {Bs : List K[X]}
    (hBs_mon : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih =>
    exact (hBs_mon B List.mem_cons_self).mul (ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)))

omit [Fintype K] [CharP K 2] in
private theorem list_prod_isCoprime_of_forall_K' {Bs : List K[X]} {M : K[X]}
    (hBsM : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih =>
    exact (hBsM B List.mem_cons_self).mul_left (ih (fun Q hQ => hBsM Q (List.mem_cons_of_mem B hQ)))

private theorem abs_finset_prod_le_one_int_K' {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

private theorem chiProdK_tdual_mul (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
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

private theorem chiProdK_tdual_list_prod (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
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
    have hrestm := list_prod_monic_of_forall_K' (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_of_forall_K' (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_tdual_mul _ _ _ _ _ hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

/-- Non-vanishing condition for Type `*` factors at sub-box base `F₁_base`:
every Type `*` conductor `(side, u)` avoids `X ∣ F₁_base + v` for all `v ∈ vShiftsAtK h u`. -/
def NoXDivAtBaseK {L : ℕ} (h : Fin L → K[X]) (F₀ F₀' F₁_base : K[X]) : Prop :=
  ∀ (side : Bool), ∀ u ∈ uShiftsK h,
    Polynomial.X ∣ ((if side then F₀' else F₀) + u) →
    ∀ v ∈ vShiftsAtK h u, ¬ (Polynomial.X ∣ F₁_base + v)

omit [Fintype K] [CharP K 2] in
theorem dvd_X_add_X_mul_iff (a b : K[X]) :
    Polynomial.X ∣ a + Polynomial.X * b ↔ Polynomial.X ∣ a := by
  constructor
  · intro hd
    have heq : a = (a + Polynomial.X * b) - Polynomial.X * b := by ring
    rw [heq]; exact dvd_sub hd (dvd_mul_right _ _)
  · intro hd; exact dvd_add hd (dvd_mul_right _ _)

/-- Conductor polynomial `G(side, u) = (if side then F₀' else F₀) + u`. -/
noncomputable def condPolyK (F₀ F₀' : K[X]) (side : Bool) (u : K[X]) : K[X] :=
  (if side then F₀' else F₀) + u

/-- Absorbed `R`-factor for T-dual multi-fibre CRT splitting. -/
private noncomputable def tdualMultiFibreRK {L : ℕ} (h : Fin L → K[X]) (c : K)
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) : ℤ :=
  let γ := sqrtK c⁻¹
  ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
    let G := condPolyK F₀ F₀' su.1 su.2
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let c_aff := tdualCaffK c F₁_base isTdiv
    (∏ v ∈ vShiftsAtK h su.2,
      chiSingleHcanK M (tdualShiftK c isTdiv v) (tdualAffineK γ isTdiv c_aff x)) *
    (∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R),
      chiMultiPK_tdual γ isTdiv c_aff M (tdualUShiftsK c isTdiv h su.2) P x)

private theorem abs_tdualMultiFibreRK_le_one {L : ℕ} (h : Fin L → K[X]) (c : K)
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) :
    |tdualMultiFibreRK h c F₀ F₀' F₁_base R x| ≤ 1 := by
  unfold tdualMultiFibreRK; dsimp only
  refine abs_finset_prod_le_one_int_K' _ _ (fun su _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_K' _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_K' _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem tdualMultiFibreRK_inv {L : ℕ} {h : Fin L → K[X]} {c : K} (hc : c ≠ 0)
    {F₀ F₀' F₁_base R : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hsqfR0 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u)) ∣ R)
    (hsqfR1 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀' + u)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    tdualMultiFibreRK h c F₀ F₀' F₁_base R (x.1 + R * t₁, x.2 + R * t₂) =
      tdualMultiFibreRK h c F₀ F₀' F₁_base R x := by
  unfold tdualMultiFibreRK; dsimp only
  refine Finset.prod_congr rfl (fun su hsu => ?_)
  have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
  have hsqf : sqfullPartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)) ∣ R := by
    refine dvd_trans (sqfullPartK_tdualModK_dvd hc (hG0 su.1 su.2 hu)) ?_
    cases su.1
    · exact hsqfR0 su.2 hu
    · exact hsqfR1 su.2 hu
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun v _ => ?_))
    (Finset.prod_congr rfl (fun P hP => ?_))
  · rw [tdualAffineK_add_smul]
    exact chiSingleHcanK_periodic hsqf _ (_, _) (dvd_mul_right R _) (dvd_mul_right R _)
  · have hPR : P ∣ R := (Finset.mem_filter.mp hP).2
    have hPmon : P.Monic := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    unfold chiMultiPK_tdual
    exact comp_tdualAffineK_inv_of_periodic_of_dvd hPmon hPR _ _ _ _
      (fun y => chiMultiPK_modByMonic _ _ hPmon y) x t₁ t₂

/-- Uniqueness of the conductor `(side, u)` dividing a prime `P ∤ R` when `tdualBadShiftPolyK h ∣ R`
and `crossGcdPolyK h F₀ F₀' ∣ R`. -/
private theorem condPolyK_unique_of_not_dvd_R {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' R P : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hbadR : tdualBadShiftPolyK h ∣ R) (hcrossR : crossGcdPolyK h F₀ F₀' ∣ R)
    (hPnr : ¬ (P ∣ R))
    {s₁ s₂ : Bool} {u₁ u₂ : K[X]} (hu₁ : u₁ ∈ uShiftsK h) (hu₂ : u₂ ∈ uShiftsK h)
    (hd1 : P ∣ condPolyK F₀ F₀' s₁ u₁) (hd2 : P ∣ condPolyK F₀ F₀' s₂ u₂) :
    s₁ = s₂ ∧ u₁ = u₂ := by
  by_cases hs : s₁ = s₂
  · subst hs; refine ⟨rfl, ?_⟩
    by_contra hne
    have hsum : u₁ + u₂ = condPolyK F₀ F₀' s₁ u₁ + condPolyK F₀ F₀' s₁ u₂ := by
      unfold condPolyK
      calc u₁ + u₂ = ((if s₁ then F₀' else F₀) + (if s₁ then F₀' else F₀)) + (u₁ + u₂) := by
            rw [add_self_polyK, zero_add]
        _ = _ := by ring
    exact hPnr (dvd_trans (dvd_trans (hsum ▸ dvd_add hd1 hd2)
      (dvd_tdualBadShiftPolyK_of_ne_uShift hu₁ hu₂ hne)) hbadR)
  · exfalso
    cases s₁ <;> cases s₂
    · exact hs rfl
    · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₁ hu₂ (Or.inl (hG0 false u₁ hu₁)) hd1 hd2) hcrossR)
    · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₂ hu₁ (Or.inl (hG0 false u₂ hu₂)) hd2 hd1) hcrossR)
    · exact hs rfl

/-- Single-factor T-dual pullback identity: when Type `*` does not vanish (`X ∣ G → ¬ X ∣ F₁_base + v`),
`muK (G² + X · (F₁_base + X · frobNormMapK x + v)²) = - muK ((frobNormMapK y + w)² + X · M²)`. -/
private theorem muK_tdual_pullback_eq {c : K} (hc : c ≠ 0) (G F₁_base v : K[X]) (x : K[X] × K[X])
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
      rw [show (F₁_base + Polynomial.X * frobNormMapK x) + v =
        (F₁_base + v) + Polynomial.X * frobNormMapK x by ring, dvd_X_add_X_mul_iff]
      exact hnoX hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v true x
    simp only [hisT]
    rw [muK_tdual_star_dvd_K hXG hcinv, ite_eq_right hnoX']
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * (G /ₘ Polynomial.X) := by
      unfold tdualModK; exact ite_eq_left hXG
    have harg : (Polynomial.C c⁻¹ * (F₁_base + Polynomial.X * frobNormMapK x) + Polynomial.C c⁻¹ * v) ^ 2 +
        Polynomial.X * (Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₁_base true) x) +
          tdualShiftK c true v) ^ 2 + Polynomial.X * (tdualModK c G) ^ 2 := by
      rw [hpb, ite_eq_left rfl, hM_eq]; ring
    rw [harg]
  · have hisF : decide (Polynomial.X ∣ G) = false := decide_eq_false hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v false x
    simp only [hisF]
    rw [muK_tdual_sharp_K hXG hcinv]
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * G := by
      unfold tdualModK; exact ite_eq_right hXG
    have harg : (Polynomial.C c⁻¹ * Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) +
          Polynomial.C c⁻¹ * Polynomial.X * v) ^ 2 + Polynomial.X * (Polynomial.C c⁻¹ * G) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c F₁_base false) x) +
          tdualShiftK c false v) ^ 2 + Polynomial.X * (tdualModK c G) ^ 2 := by
      rw [hpb, ite_eq_right Bool.false_ne_true, hM_eq]; ring
    rw [harg]

private theorem tdual_subBox_sum_eq_zero_of_not_noXDiv {L : ℕ} {h : Fin L → K[X]}
    {F₀ F₀' F₁_base : K[X]} {α β : ℕ}
    (hnoX : ¬ NoXDivAtBaseK h F₀ F₀' F₁_base) :
    (∑ x ∈ subBoxK α β 0,
      (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j))) = 0 := by
  unfold NoXDivAtBaseK at hnoX; push Not at hnoX
  obtain ⟨side, u, _, hXG, v, hv, hXv⟩ := hnoX
  obtain ⟨j, hjf, hjv⟩ := Finset.mem_image.mp hv
  have hju : split0K (h j) = u := (Finset.mem_filter.mp hjf).2
  have hsplit_j : h j = u ^ 2 + Polynomial.X * v ^ 2 := by
    rw [← hju, ← hjv]; exact frobenius_split_exists_K (h j)
  have hmu_zero_of : ∀ (G₀ F₁ : K[X]), Polynomial.X ∣ G₀ + u → Polynomial.X ∣ F₁ + v →
      muK (G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j) = 0 := fun G₀ F₁ hG hF => by
    have hrew : G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j = (G₀ + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2 := by
      rw [hsplit_j, CharTwo.add_sq, CharTwo.add_sq]; ring
    rw [hrew, muK_tdual_star_dvd_K hG one_ne_zero, ite_eq_left hF]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hX_f1v : Polynomial.X ∣ (F₁_base + Polynomial.X * frobNormMapK x) + v := by
    have heq : (F₁_base + Polynomial.X * frobNormMapK x) + v =
        (F₁_base + v) + Polynomial.X * frobNormMapK x := by ring
    rw [heq, dvd_X_add_X_mul_iff]; exact hXv
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hXG
    have hz : (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀ _ hXG hX_f1v)
    rw [hz, zero_mul]
  · simp only [↓reduceIte] at hXG
    have hz : (∏ i : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀' _ hXG hX_f1v)
    rw [hz, mul_zero]

/-- **T-dual sub-box VdC average bound**: given `TDualAdmissibleSplitK h c F₀ F₀' m_box j₀` and
a per-factor constant infinity-sign formula on `subBoxK α β 0`, the normalized sub-box Gram sum
over `F₁(x) = F₁_base + X * frobNormMapK x` is bounded by `tdualSplitVdCRhsK S`. -/
theorem tdual_subBox_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {c : K} (hc : c ≠ 0) {F₀ F₀' F₁_base : K[X]}
    (hG_lc : ∀ side : Bool, ∀ u ∈ uShiftsK h, (condPolyK F₀ F₀' side u).leadingCoeff = c)
    {m_box j₀ : ℕ}
    (S : TDualAdmissibleSplitK h c F₀ F₀' m_box j₀)
    (εof : Bool → K[X] → K[X] → ℤ) (hε_abs : ∀ side u v, |εof side u v| = 1)
    (hsingle : NoXDivAtBaseK h F₀ F₀' F₁_base →
      ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ v ∈ vShiftsAtK h u,
          let G := condPolyK F₀ F₀' side u
          let isTdiv := decide (Polynomial.X ∣ G)
          let M := tdualModK c G
          let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
          let w := tdualShiftK c isTdiv v
          muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
            εof side u v * chiSingleHcanK M w y *
              ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y) :
    (|((∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) : ℤ) : ℝ)|) ≤
      tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0 := fun side u hu h0 =>
    hc (by rw [← hG_lc side u hu, h0, Polynomial.leadingCoeff_zero])
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hγ : sqrtK c⁻¹ ≠ 0 := fun h0 => hcinv ((sqrtK_eq_zero_iff c⁻¹).mp h0)
  by_cases hnoX : NoXDivAtBaseK h F₀ F₀' F₁_base
  · have hBpm : S.Bs.prod.Monic := list_prod_monic_of_forall_K' S.hBs_mon
    have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R :=
      (list_prod_isCoprime_of_forall_K' S.hBsR).mul_left S.hQR
    have hPneX_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), P ≠ Polynomial.X := fun P hP =>
      ne_X_of_mem_irredSuppK_of_X_dvd_coprime S.hXR hcop_all.symm (hBpm.mul S.hQmon) hP
    have hPnr_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ S.R) := fun P hP hPR =>
      (prime_of_mem_irredSuppK hP).not_isUnit
        (hcop_all.isUnit_of_dvd' ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2 hPR)
    have hsub_su : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))) := by
      intro P hP
      have hPX := hPneX_all P hP
      obtain ⟨u, hu, h0 | h1⟩ := S.hsub P hP
      · refine ⟨(false, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
        exact (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 false u hu) hPX).mpr h0
      · refine ⟨(true, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
        exact (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 true u hu) hPX).mpr h1
    let suOf : K[X] → Bool × K[X] := fun P =>
      if hex : ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))
      then Classical.choose hex else (false, 0)
    let compγ : K[X] → K := fun _ => sqrtK c⁻¹
    let compIsTdiv : K[X] → Bool := fun P => decide (Polynomial.X ∣ condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compCaff : K[X] → K[X] × K[X] := fun P => tdualCaffK c F₁_base (compIsTdiv P)
    let compM : K[X] → K[X] := fun P => tdualModK c (condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compU : K[X] → Finset K[X] := fun P => tdualUShiftsK c (compIsTdiv P) h (suOf P).2
    have hPdvd_cond : ∀ (side : Bool) (u : K[X]), u ∈ uShiftsK h → ∀ P,
        P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' side u))) →
        P ∣ condPolyK F₀ F₀' side u := by
      intro side u hu P hP
      have hMm := tdualModK_monic hc (hG_lc side u hu)
      have hP1 : P ∣ tdualModK c (condPolyK F₀ F₀' side u) :=
        ((mem_irredSuppK_iff hMm.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
      have hP2 : P ∣ Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u := by
        rw [C_inv_mul_eq_tdualModK c]; exact dvd_mul_of_dvd_right hP1 _
      exact (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hP2
    have hdisj : ∀ su₁ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ su₂ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, su₁ ≠ su₂ →
        Disjoint ((irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su₁.1 su₁.2)))).filter (fun P => ¬ (P ∣ S.R)))
                 ((irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su₂.1 su₂.2)))).filter (fun P => ¬ (P ∣ S.R))) := by
      intro su₁ hsu₁ su₂ hsu₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
      have hu₁ := (Finset.mem_product.mp hsu₁).2; have hu₂ := (Finset.mem_product.mp hsu₂).2
      have ⟨hs, hu⟩ := condPolyK_unique_of_not_dvd_R hG0 S.hbadR S.hcrossR
        (Finset.mem_filter.mp h1).2 hu₁ hu₂
        (hPdvd_cond su₁.1 su₁.2 hu₁ P (Finset.mem_filter.mp h1).1)
        (hPdvd_cond su₂.1 su₂.2 hu₂ P (Finset.mem_filter.mp h2).1)
      exact hne (Prod.ext hs hu)
    have hunion : ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).biUnion (fun su =>
        (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R))) =
        irredSuppK (S.Bs.prod * S.Qstar) := by
      ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨⟨side, u⟩, hsu, hPmem, hPnr⟩
        have hu : u ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
        have hPX : P ≠ Polynomial.X := fun h => hPnr (h ▸ S.hXR)
        have hPcg := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 side u hu) hPX).mp hPmem
        have hcov : P ∣ S.R ∨ P ∣ S.Bs.prod ∨ P ∣ S.Qstar := by
          cases side
          · exact S.hcover0 u hu P hPcg
          · exact S.hcover1 u hu P hPcg
        have hdvd : P ∣ S.Bs.prod * S.Qstar := by
          rcases hcov with hR' | hB' | hQ'
          · exact absurd hR' hPnr
          · exact dvd_mul_of_dvd_left hB' _
          · exact dvd_mul_of_dvd_right hQ' _
        exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
      · intro hP
        obtain ⟨su, hsu, hPmem⟩ := hsub_su P hP
        exact ⟨su, hsu, hPmem, hPnr_all P hP⟩
    have hsu_eq : ∀ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
        suOf P = su := by
      intro su hsu P hP
      have hm := Finset.mem_filter.mp hP
      have hex : ∃ w ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' w.1 w.2))) := ⟨su, hsu, hm.1⟩
      have hspec := Classical.choose_spec hex
      have hch : suOf P = Classical.choose hex := by dsimp only [suOf]; rw [dite_eq_left hex]
      rw [hch]
      have ⟨hs, hu⟩ := condPolyK_unique_of_not_dvd_R hG0 S.hbadR S.hcrossR hm.2
        (Finset.mem_product.mp hspec.1).2 (Finset.mem_product.mp hsu).2
        (hPdvd_cond _ _ (Finset.mem_product.mp hspec.1).2 P hspec.2)
        (hPdvd_cond _ _ (Finset.mem_product.mp hsu).2 P hm.1)
      exact Prod.ext hs hu
    have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
        (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁ + w₂)) := by
      intro P hP
      have hex := hsub_su P hP
      have hspec : suOf P ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h ∧
          P ∈ irredSuppK (sqfreePartK (compM P)) := by
        dsimp only [suOf, compM]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have hu := (Finset.mem_product.mp hspec.1).2
      have hMm := tdualModK_monic hc (hG_lc (suOf P).1 (suOf P).2 hu)
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hPX := hPneX_all P hP; have hPnr := hPnr_all P hP
      have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
      refine ⟨(dvd_iff_multK_pos hPmon hPpr hMm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1),
        fun hsq => by
          have hm1 : multK (compM P) P = 1 := hmem.2
          have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPmon hPpr hMm.ne_zero 2).mp hsq
          omega,
        Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _,
        Finset.card_image_le.trans (vShiftsAtK_card_le h _),
        fun w₁ hw₁ w₂ hw₂ hne hd => ?_⟩
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hvne : v₁ ≠ v₂ := fun heq => hne (by rw [heq])
      have hd_v : P ∣ v₁ + v₂ := by
        cases htd : compIsTdiv P
        · simp only [htd, tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hd
          rw [show Polynomial.C c⁻¹ * Polynomial.X * v₁ + Polynomial.C c⁻¹ * Polynomial.X * v₂ =
              (Polynomial.C c⁻¹ * Polynomial.X) * (v₁ + v₂) by ring] at hd
          have hcopCX : IsCoprime (Polynomial.C c⁻¹ * Polynomial.X) P :=
            (isCoprime_C_of_ne_zero hcinv).mul_left (isCoprime_X_of_monic_irred_ne_X hPmon hPpr.irreducible hPX)
          exact hcopCX.symm.dvd_of_dvd_mul_left hd
        · simp only [htd, tdualShiftK, ↓reduceIte] at hd
          rw [← mul_add] at hd
          exact (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hd
      exact hPnr (dvd_trans (dvd_trans hd_v (dvd_tdualBadShiftPolyK_of_ne_vShift hu hv₁ hv₂ hvne)) S.hbadR)
    let ε : ℤ := ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
      ∏ v ∈ vShiftsAtK h su.2, (- εof su.1 su.2 v)
    have hε1 : |ε| = 1 := by
      unfold ε; rw [Finset.abs_prod]
      refine Finset.prod_eq_one (fun su _ => ?_)
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun v _ => by rw [abs_neg, hε_abs])
    have hpt : ∀ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) =
        ε * (tdualMultiFibreRK h c F₀ F₀' F₁_base S.R x *
          (∏ r : Fin S.Bs.length,
            chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) := by
      intro x hx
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
              chiSingleHcanK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                (tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) *
           (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => P ∣ S.R),
              chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x)) *
          (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
              chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) := by
        intro su hsu
        have hu := (Finset.mem_product.mp hsu).2
        have hv_eq : ∀ v ∈ vShiftsAtK h su.2,
            muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) =
            (- εof su.1 su.2 v) *
              chiSingleHcanK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                (tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) *
              ∏ P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))),
                chiMultiPK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  {tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                  (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) := fun v hv => by
          rw [muK_tdual_pullback_eq hc (condPolyK F₀ F₀' su.1 su.2) F₁_base v x
            (fun hXG => hnoX su.1 su.2 hu hXG v hv),
            hsingle hnoX x hx su.1 su.2 hu v hv]
          simp only [neg_mul]
        have hmerge : ∀ P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))),
            (∏ v ∈ vShiftsAtK h su.2,
              chiMultiPK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                {tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) =
            chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
              (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
              (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
              (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x := fun P _ => by
          unfold chiMultiPK_tdual tdualUShiftsK
          rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _),
            Finset.prod_image (fun a _ b _ hab => tdualShiftK_injective hc _ hab)]
        rw [Finset.prod_congr rfl hv_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_comm, Finset.prod_congr rfl hmerge,
          ← Finset.prod_filter_mul_prod_filter_not
              (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))) (fun P => P ∣ S.R)]
        simp only [mul_assoc]
      have hnonR_eq :
          (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
            ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
              chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
          (∏ r : Fin S.Bs.length,
            chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x := by
        have h1 : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
            ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
              chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
            chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs.prod * S.Qstar) x := by
          unfold chiProdK_tdual
          rw [← hunion, Finset.prod_biUnion hdisj]
          exact Finset.prod_congr rfl (fun su hsu => Finset.prod_congr rfl (fun P hP => by
            dsimp only [compγ, compIsTdiv, compCaff, compM, compU]; rw [hsu_eq su hsu P hP]))
        rw [h1, chiProdK_tdual_mul _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
          (list_prod_isCoprime_of_forall_K' S.hBsQ),
          chiProdK_tdual_list_prod _ _ _ _ _ x S.hBs_mon S.hBs_pw]
        congr 1
        rw [← List.prod_ofFn]; congr 1
        apply List.ext_getElem (by simp) (fun i _ _ => by simp)
      rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR_eq]
      change ε * tdualMultiFibreRK h c F₀ F₀' F₁_base S.R x *
        ((∏ r : Fin S.Bs.length,
            chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) = _
      simp only [mul_assoc]
    let data : TDualFibreSplitDataK K := {
      α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
      R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
      fR := tdualMultiFibreRK h c F₀ F₀' F₁_base S.R,
      compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff,
      compM := compM, compU := compU,
      hRm := S.hRm, hXR := S.hXR,
      hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
      hfR_abs := abs_tdualMultiFibreRK_le_one h c F₀ F₀' F₁_base S.R,
      hfR_inv := tdualMultiFibreRK_inv hc hG0 S.hsqfR0 S.hsqfR1,
      hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
      hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
      hcopRB := fun r => (S.hBsR _ (List.getElem_mem r.2)).symm,
      hQmon := S.hQmon, hQsqf := S.hQsqf,
      hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
      hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
      hcopRQ := S.hQR.symm,
      hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
      hQ_γ := fun _ _ => hγ, hB_γ := fun _ _ _ => hγ,
      hQ_good := fun P hP => by
        have hPQ : P ∣ S.Bs.prod * S.Qstar :=
          dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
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
    have hsum_abs : |∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j))| =
        |subBoxSumK_tdual data| := by
      have hsum_eq : (∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j))) =
          ε * subBoxSumK_tdual data := by
        unfold subBoxSumK_tdual; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl hpt
      rw [hsum_eq, abs_mul, hε1, one_mul]
    have havg := subBoxSumK_tdual_avg_le data
    have hmBox : data.mBox = m_box := hαβ
    rw [← Int.cast_abs, hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
    rw [← Int.cast_abs] at havg
    have havg' : ((|subBoxSumK_tdual data| : ℤ) : ℝ) / (qK K : ℝ) ^ m_box ≤
        (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
          (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by simpa [hmBox] using havg
    refine havg'.trans_eq ?_
    unfold tdualSplitVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
      TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
      TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
    simp only [hmBox]; rfl
  · rw [tdual_subBox_sum_eq_zero_of_not_noXDiv hnoX, Int.cast_zero, abs_zero]
    exact mul_nonneg (tdualSplitVdCRhsK_nonneg S) (by positivity)

/-! ## §4. Gram Inner Sums (`gramInnerEvenK`, `gramInnerOddK`) & Sub-Box Partition Theorems -/

/-- Even-degree Gram inner `F₁`-sum over `Polynomial.degreeLT K m`. -/
noncomputable def gramInnerEvenK {L : ℕ} (h : Fin L → K[X]) (m : ℕ) (F₀ F₀' : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  ∑ F₁ : Polynomial.degreeLT K m,
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j))

/-- Odd-degree Gram inner `F₁`-sum over `MonicDegK K m`. -/
noncomputable def gramInnerOddK {L : ℕ} (h : Fin L → K[X]) (m : ℕ) (F₀ F₀' : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ F₁ : MonicDegK K m,
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j))

/-- Partitioning `Polynomial.degreeLT K m` (`1 ≤ m`) into `q` balanced sub-boxes indexed by `a₀ : K`:
`F₁ = C a₀ + X * frobNormMapK x`, `x ∈ subBoxK (m / 2) ((m - 1) / 2) 0`. -/
theorem sum_degreeLT_eq_sum_const_subBoxK {m : ℕ} (hm : 1 ≤ m) (g : K[X] → ℤ) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    (∑ F₁ : Polynomial.degreeLT K m, g F₁.1) =
      ∑ a₀ : K, ∑ x ∈ subBoxK ((m - 1 + 1) / 2) ((m - 1) / 2) 0,
        g (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (Polynomial.degreeLT K (m - 1)) := fintypeDegreeLTK K (m - 1)
  set α := (m - 1 + 1) / 2; set β := (m - 1) / 2
  have hαβ : α + β = m - 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hstep1 : (∑ F₁ : Polynomial.degreeLT K m, g F₁.1) =
      ∑ a₀ : K, ∑ rem : Polynomial.degreeLT K (m - 1), g (Polynomial.C a₀ + Polynomial.X * rem.1) := by
    rw [← Fintype.sum_prod_type']; symm
    refine Finset.sum_bij (fun (p : K × Polynomial.degreeLT K (m - 1)) _ =>
        ⟨Polynomial.C p.1 + Polynomial.X * p.2.1, by
          refine Submodule.add_mem _ (mem_degreeLTK_of_natDegree_lt (by simp; omega)) ?_
          by_cases h0 : p.2.1 = 0
          · rw [h0, mul_zero]; exact Submodule.zero_mem _
          · exact mem_degreeLTK_of_natDegree_lt (by
              rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
              have := natDegree_lt_of_mem_degreeLTK p.2.2 h0; omega)⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ⟨a₁, r₁⟩ _ ⟨a₂, r₂⟩ _ heq
      have hval : Polynomial.C a₁ + Polynomial.X * r₁.1 = Polynomial.C a₂ + Polynomial.X * r₂.1 :=
        congrArg Subtype.val heq
      have ha : a₁ = a₂ := by
        have h0 := congrArg (fun p : K[X] => p.coeff 0) hval
        simpa using h0
      have hr : r₁.1 = r₂.1 := mul_left_cancel₀ Polynomial.X_ne_zero (by
        rw [ha] at hval; exact add_left_cancel hval)
      exact Prod.ext ha (Subtype.ext hr)
    · intro F₁ _
      set a₀ := F₁.1.coeff 0
      set r := F₁.1 /ₘ Polynomial.X
      have hdiv : F₁.1 %ₘ Polynomial.X + Polynomial.X * r = F₁.1 :=
        Polynomial.modByMonic_add_div F₁.1 Polynomial.X
      have hmod : F₁.1 %ₘ Polynomial.X = Polynomial.C a₀ := by
        rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero]
      rw [hmod] at hdiv
      have hrm : r ∈ Polynomial.degreeLT K (m - 1) := by
        by_cases hr0 : r = 0
        · rw [hr0]; exact Submodule.zero_mem _
        · have hF0 : F₁.1 ≠ 0 := fun h0 => hr0 (by
            dsimp only [r]; rw [h0, Polynomial.zero_divByMonic])
          have hXr_deg : (Polynomial.X * r).natDegree = 1 + r.natDegree := by
            rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hr0, Polynomial.natDegree_X]
          have hC_lt : (Polynomial.C a₀).degree < (Polynomial.X * r).degree := by
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero hr0), hXr_deg]
            exact lt_of_le_of_lt Polynomial.degree_C_le
              (WithBot.coe_lt_coe.mpr (Nat.add_pos_left one_pos r.natDegree))
          have hFdeg : F₁.1.natDegree = 1 + r.natDegree := by
            rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hC_lt),
              hXr_deg]
          have hFlt := natDegree_lt_of_mem_degreeLTK F₁.2 hF0
          exact mem_degreeLTK_of_natDegree_lt (by omega)
      exact ⟨(a₀, ⟨r, hrm⟩), Finset.mem_univ _, Subtype.ext hdiv⟩
  rw [hstep1]
  refine Finset.sum_congr rfl (fun a₀ _ => ?_)
  refine Finset.sum_bij (fun rem _ => splitPairK rem.1) ?_ ?_ ?_ (fun rem _ => by rw [frobNormMapK_splitPairK])
  · intro rem _
    exact (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr (by rw [hαβ, frobNormMapK_splitPairK]; exact rem.2)
  · intro r₁ _ r₂ _ heq
    exact Subtype.ext (by rw [← frobNormMapK_splitPairK r₁.1, ← frobNormMapK_splitPairK r₂.1, heq])
  · intro x hx
    have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rw [hαβ] at hm'
    exact ⟨⟨frobNormMapK x, hm'⟩, Finset.mem_univ _, splitPairK_frobNormMapK x⟩

private theorem even_single_crt_tdual_K {m : ℕ} (hm : 2 ≤ m) (a₀ : K)
    {G v : K[X]} (hGm : G.Monic) (hGd : G.natDegree = m) (hvd : v.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK 1 G
    let y := tdualAffineK (sqrtK (1 : K)⁻¹) isTdiv (tdualCaffK 1 (Polynomial.C a₀) isTdiv) x
    let w := tdualShiftK 1 isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      oddInfSignK K M.natDegree * chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK 1 G
  set y := tdualAffineK (sqrtK (1 : K)⁻¹) isTdiv (tdualCaffK 1 (Polynomial.C a₀) isTdiv) x
  set w := tdualShiftK 1 isTdiv v
  have hMm : M.Monic := tdualModK_monic one_ne_zero hGm.leadingCoeff
  have hMd : M.natDegree = if Polynomial.X ∣ G then m - 1 else m := by
    rw [tdualModK_natDegree one_ne_zero hGm.leadingCoeff, hGd]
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
    · have hisT : isTdiv = true := decide_eq_true hXG
      rw [hisT, ite_eq_left rfl, ite_eq_left hXG]; exact hF1v_deg
    · have hisF : isTdiv = false := decide_eq_false hXG
      rw [hisF, ite_eq_right Bool.false_ne_true, ite_eq_right hXG]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X]; omega
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW =>
    muK_frob_single_odd hMpos hdeg_le hMm rfl hcop hW)

/-- **Even-degree (`n = 2m`) T-dual normalized Gram inner-sum bound**:
for `F₀, F₀' ∈ MonicDegK K m` (`2 ≤ m`, `shiftMaxDegK h < m`) and `S : TDualAdmissibleSplitK h 1 F₀ F₀' (m - 1) j₀`,
`|(gramInnerEvenK h m F₀ F₀' : ℝ)| / q^m ≤ tdualSplitVdCRhsK S`. -/
theorem gramInnerEvenK_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hm : 2 ≤ m) (hmH : shiftMaxDegK h < m)
    {F₀ F₀' : MonicDegK K m}
    (S : TDualAdmissibleSplitK h 1 F₀.1 F₀'.1 (m - 1) j₀) :
    (|(gramInnerEvenK h m F₀.1 F₀'.1 : ℝ)|) / (qK K : ℝ) ^ m ≤ tdualSplitVdCRhsK S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m - 1 + 1) / 2; set β := (m - 1) / 2
  have hαβ : α + β = m - 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).Monic ∧ (condPolyK F₀.1 F₀'.1 side u).natDegree = m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree < m := lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).1 hmH
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by rw [F₀.2.2]; exact hud)
      refine ⟨?_, ?_⟩
      · change (F₀.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀.2.1.leadingCoeff]
      · change (F₀.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀.2.2]
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by rw [F₀'.2.2]; exact hud)
      refine ⟨?_, ?_⟩
      · change (F₀'.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀'.2.1.leadingCoeff]
      · change (F₀'.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀'.2.2]
  have hpart := sum_degreeLT_eq_sum_const_subBoxK (by omega : 1 ≤ m)
    (fun F₁ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)))
  have hgramR : (gramInnerEvenK h m F₀.1 F₀'.1 : ℝ) =
      ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) : ℤ) : ℝ) := by
    unfold gramInnerEvenK; rw [hpart, Int.cast_sum]
  rw [hgramR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc |∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) : ℤ) : ℝ)|
      ≤ ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a₀ : K, tdualSplitVdCRhsK S * (qK K : ℝ) ^ (m - 1) := by
        refine Finset.sum_le_sum (fun a₀ _ => ?_)
        refine tdual_subBox_avg_le_splitVdCRhs_K hinj one_ne_zero
          (fun side u hu => (hG_props side u hu).1.leadingCoeff) S
          (fun side u _ => oddInfSignK K (tdualModK 1 (condPolyK F₀.1 F₀'.1 side u)).natDegree)
          (fun side u _ => abs_oddInfSignK _) (fun _ x hx side u hu v hv => ?_)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1) := by
          have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
        exact even_single_crt_tdual_K hm a₀ (hG_props side u hu).1 (hG_props side u hu).2
          (lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).2 hmH) hfx
    _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ (m - 1)) = _
        have hpow : (qK K : ℝ) * (qK K : ℝ) ^ (m - 1) = (qK K : ℝ) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [← hpow]; ring

/-- Partitioning `MonicDegK K m` (`1 ≤ κmax`, `2 * κmax < m`) into `q^(2 * κmax)` balanced sub-boxes
indexed by `(top, a₀) : MonicDegK K (2 * κmax - 1) × K`:
`F₁ = top.1 * X^(m_box + 1) + C a₀ + X * frobNormMapK x`, `x ∈ subBoxK α β 0`, `m_box = m - 2 * κmax`. -/
theorem sum_monicDegK_eq_sum_top_const_subBoxK {m κmax : ℕ} (hκ1 : 1 ≤ κmax) (h2κ : 2 * κmax < m)
    (g : K[X] → ℤ) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (MonicDegK K (2 * κmax - 1)) := fintypeMonicDegK K (2 * κmax - 1)
    let m_box := m - 2 * κmax
    (∑ F₁ : MonicDegK K m, g F₁.1) =
      ∑ top : MonicDegK K (2 * κmax - 1), ∑ a₀ : K,
        ∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
          g (top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀ + Polynomial.X * frobNormMapK x) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (MonicDegK K (2 * κmax - 1)) := fintypeMonicDegK K (2 * κmax - 1)
  set m_box := m - 2 * κmax
  let _ : Fintype (Polynomial.degreeLT K (m_box + 1)) := fintypeDegreeLTK K (m_box + 1)
  have hm1 : m_box + 1 ≤ m := by dsimp only [m_box]; omega
  -- Step 1: split MonicDegK K m into MonicDegK K (2 * κmax - 1) × degreeLT K (m_box + 1)
  have hstep1 : (∑ F₁ : MonicDegK K m, g F₁.1) =
      ∑ top : MonicDegK K (2 * κmax - 1), ∑ low : Polynomial.degreeLT K (m_box + 1),
        g (top.1 * Polynomial.X ^ (m_box + 1) + low.1) := by
    rw [← Fintype.sum_prod_type']; symm
    refine Finset.sum_bij (fun (p : MonicDegK K (2 * κmax - 1) × Polynomial.degreeLT K (m_box + 1)) _ =>
        ⟨p.1.1 * Polynomial.X ^ (m_box + 1) + p.2.1, by
          have hmT : (p.1.1 * Polynomial.X ^ (m_box + 1)).Monic := p.1.2.1.mul (Polynomial.monic_X_pow _)
          have hdT : (p.1.1 * Polynomial.X ^ (m_box + 1)).natDegree = m := by
            rw [Polynomial.natDegree_mul p.1.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
              Polynomial.natDegree_X_pow, p.1.2.2]; dsimp only [m_box]; omega
          have hlt : p.2.1.degree < (p.1.1 * Polynomial.X ^ (m_box + 1)).degree := by
            rw [Polynomial.degree_eq_natDegree hmT.ne_zero, hdT]
            exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2.2) (WithBot.coe_le_coe.mpr hm1)
          have hnat : p.2.1.natDegree < m := by
            by_cases h0 : p.2.1 = 0
            · rw [h0, Polynomial.natDegree_zero]; omega
            · exact lt_of_lt_of_le (natDegree_lt_of_mem_degreeLTK p.2.2 h0) hm1
          exact ⟨hmT.add_of_left hlt,
            by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hdT]; exact hnat), hdT]⟩⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ⟨t₁, l₁⟩ _ ⟨t₂, l₂⟩ _ heq
      have hval : t₁.1 * Polynomial.X ^ (m_box + 1) + l₁.1 = t₂.1 * Polynomial.X ^ (m_box + 1) + l₂.1 :=
        congrArg Subtype.val heq
      have hmod : ∀ (t : K[X]) (l : Polynomial.degreeLT K (m_box + 1)),
          (t * Polynomial.X ^ (m_box + 1) + l.1) %ₘ Polynomial.X ^ (m_box + 1) = l.1 := fun t l => by
        rw [Polynomial.add_modByMonic,
          (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr (dvd_mul_left _ _),
          zero_add, (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr
            (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp l.2)]
      have hl : l₁.1 = l₂.1 := by rw [← hmod t₁.1 l₁, ← hmod t₂.1 l₂, hval]
      have ht : t₁.1 = t₂.1 := mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero)
        (by rw [hl] at hval; exact add_right_cancel hval)
      exact Prod.ext (Subtype.ext ht) (Subtype.ext hl)
    · intro F₁ _
      set t := F₁.1 /ₘ Polynomial.X ^ (m_box + 1); set l := F₁.1 %ₘ Polynomial.X ^ (m_box + 1)
      have hdiv : l + Polynomial.X ^ (m_box + 1) * t = F₁.1 :=
        Polynomial.modByMonic_add_div F₁.1 (Polynomial.X ^ (m_box + 1))
      have hlm : l ∈ Polynomial.degreeLT K (m_box + 1) := by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt F₁.1 (Polynomial.monic_X_pow (m_box + 1))
        rwa [Polynomial.degree_X_pow] at this
      have ht0 : t ≠ 0 := fun h0 => by
        rw [h0, mul_zero, add_zero] at hdiv
        have hlt := natDegree_lt_of_mem_degreeLTK (hdiv ▸ hlm) F₁.2.1.ne_zero
        rw [F₁.2.2] at hlt; omega
      have hlt_lt : l.degree < (Polynomial.X ^ (m_box + 1) * t).degree := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ht0),
          Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow]
        exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hlm) (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
      have htd : t.natDegree = 2 * κmax - 1 := by
        have hd : F₁.1.natDegree = (Polynomial.X ^ (m_box + 1) * t).natDegree := by
          rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt_lt)]
        rw [F₁.2.2, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0,
          Polynomial.natDegree_X_pow] at hd; dsimp only [m_box] at hd; omega
      have htm : t.Monic := by
        have hlc : (Polynomial.X ^ (m_box + 1) * t).leadingCoeff = F₁.1.leadingCoeff := by
          rw [← hdiv, Polynomial.leadingCoeff_add_of_degree_lt hlt_lt]
        rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_pow (m_box + 1)).leadingCoeff, one_mul,
          F₁.2.1.leadingCoeff] at hlc
        exact hlc
      exact ⟨(⟨t, htm, htd⟩, ⟨l, hlm⟩), Finset.mem_univ _, Subtype.ext (by dsimp only; rw [mul_comm, add_comm]; exact hdiv)⟩
  -- Step 2: apply sum_degreeLT_eq_sum_const_subBoxK to low ∈ degreeLT K (m_box + 1)
  rw [hstep1]
  refine Finset.sum_congr rfl (fun top _ => ?_)
  have hstep2 := sum_degreeLT_eq_sum_const_subBoxK (m := m_box + 1) (by omega)
    (fun low => g (top.1 * Polynomial.X ^ (m_box + 1) + low))
  simpa only [Nat.add_sub_cancel, add_assoc] using hstep2

private theorem odd_single_crt_tdual_K {m κmax : ℕ} {c : K} (hc : c ≠ 0)
    (hκ1 : 1 ≤ κmax) (h2κ : 2 * κmax < m)
    {F₁_base G v : K[X]} (hF1m : F₁_base.Monic) (hF1d : F₁_base.natDegree = m)
    (hGlc : G.leadingCoeff = c) (hGge : m + 1 - κmax ≤ G.natDegree) (hGle : G.natDegree ≤ m)
    (hvd : v.natDegree ≤ m - 2 * κmax)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κmax)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      (if Polynomial.X ∣ G then evenInfSignK F₁_base (Polynomial.C c * M)
       else evenInfSignK (Polynomial.X * F₁_base) (Polynomial.C c * M)) *
        chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set m_box := m - 2 * κmax
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK c G
  set y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
  set w := tdualShiftK c isTdiv v
  have hMm : M.Monic := tdualModK_monic hc hGlc
  have hMd : M.natDegree = if Polynomial.X ∣ G then G.natDegree - 1 else G.natDegree :=
    tdualModK_natDegree hc hGlc
  have hXfx_deg : (Polynomial.X * frobNormMapK x).natDegree ≤ m_box := by
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hδ_star_deg : (Polynomial.X * frobNormMapK x + v).natDegree ≤ m_box :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hXfx_deg hvd)
  have hcinv2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc)
  have hcc2 : Polynomial.C (c⁻¹ ^ 2) * (Polynomial.C c) ^ 2 = 1 := by
    rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one]
  have hcc1 : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v isTdiv x
    by_cases hXG : Polynomial.X ∣ G
    · have hisT : isTdiv = true := decide_eq_true hXG
      have hMd' : M.natDegree = G.natDegree - 1 := by rw [hMd, ite_eq_left hXG]
      set δ := Polynomial.X * frobNormMapK x + v
      have hF0_eq : Polynomial.C c⁻¹ * (F₁_base + δ) = frobNormMapK y + w := by
        rw [hpb, hisT, ite_eq_left rfl]; dsimp only [δ]; ring
      have hcop' : IsCoprime (F₁_base + δ) M := by
        have hsc : F₁_base + δ = Polynomial.C c * (frobNormMapK y + w) := by
          rw [← hF0_eq, ← mul_assoc, hcc1, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
      have hmu_eq : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK ((F₁_base + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [← muK_C_mul hcinv2 ((F₁_base + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2)]
        congr 1; rw [← hF0_eq, mul_pow, mul_pow, Polynomial.C_pow]
        rw [Polynomial.C_pow] at hcc2; linear_combination -(Polynomial.X * M ^ 2) * hcc2
      rw [hmu_eq, ite_eq_left hXG]; rw [← hF0_eq] at hW ⊢
      exact muK_frob_single_even hF1m hF1d hc hMm hMd' rfl
        (by omega) (by dsimp only [m_box] at hδ_star_deg; omega) hcop' hW
    · have hisF : isTdiv = false := decide_eq_false hXG
      have hMd' : M.natDegree = G.natDegree := by rw [hMd, ite_eq_right hXG]
      set F_base_sh := Polynomial.X * F₁_base
      set δ := Polynomial.X * (Polynomial.X * frobNormMapK x + v)
      have hFb_sh_mon : F_base_sh.Monic := Polynomial.monic_X.mul hF1m
      have hFb_sh_deg : F_base_sh.natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hF1m.ne_zero,
          Polynomial.natDegree_X, hF1d]; omega
      have hδ_sh_deg : δ.natDegree ≤ m_box + 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        rw [Polynomial.natDegree_X]; omega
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
      exact muK_frob_single_even hFb_sh_mon hFb_sh_deg hc hMm hMd' rfl
        (by omega) (by dsimp only [m_box] at hδ_sh_deg; omega) hcop' hW)

/-- **Odd-degree (`n = 2m + 1`) T-dual normalized Gram inner-sum bound**:
for `F₀, F₀' ∈ degreeLT K (m + 1)` with common leading coeff `c ≠ 0` and degree drop `≤ κmax`
(`1 ≤ κmax`, `2 * κmax < m`, `shiftMaxDegK h + 2 * κmax ≤ m`), given
`S : TDualAdmissibleSplitK h c F₀.1 F₀'.1 (m - 2 * κmax) j₀`,
`|(gramInnerOddK h m F₀.1 F₀'.1 : ℝ)| / q^m ≤ tdualSplitVdCRhsK S`. -/
theorem gramInnerOddK_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m κmax j₀ : ℕ} {c : K} (hc : c ≠ 0)
    (hκ1 : 1 ≤ κmax) (h2κ : 2 * κmax < m)
    (hHbox : shiftMaxDegK h + 2 * κmax ≤ m)
    {F₀ F₀' : Polynomial.degreeLT K (m + 1)}
    (hF0_lc : F₀.1.leadingCoeff = c) (hF0'_lc : F₀'.1.leadingCoeff = c)
    (hF0_deg : m + 1 - κmax ≤ F₀.1.natDegree) (hF0'_deg : m + 1 - κmax ≤ F₀'.1.natDegree)
    (S : TDualAdmissibleSplitK h c F₀.1 F₀'.1 (m - 2 * κmax) j₀) :
    (|(gramInnerOddK h m F₀.1 F₀'.1 : ℝ)|) / (qK K : ℝ) ^ m ≤ tdualSplitVdCRhsK S := by
  let _ : Fintype (MonicDegK K (2 * κmax - 1)) := fintypeMonicDegK K (2 * κmax - 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  let m_box := m - 2 * κmax
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hF0_ne : F₀.1 ≠ 0 := fun h0 => hc (by rw [← hF0_lc, h0, Polynomial.leadingCoeff_zero])
  have hF0'_ne : F₀'.1 ≠ 0 := fun h0 => hc (by rw [← hF0'_lc, h0, Polynomial.leadingCoeff_zero])
  have hF0_lt : F₀.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀.2 hF0_ne; omega
  have hF0'_lt : F₀'.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀'.2 hF0'_ne; omega
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).leadingCoeff = c ∧
      m + 1 - κmax ≤ (condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h j).1
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · change (F₀.1 + split0K (h j)).leadingCoeff = c; rw [hp.1, hF0_lc]
      · change m + 1 - κmax ≤ (F₀.1 + split0K (h j)).natDegree; rw [hp.2]; omega
      · change (F₀.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · change (F₀'.1 + split0K (h j)).leadingCoeff = c; rw [hp.1, hF0'_lc]
      · change m + 1 - κmax ≤ (F₀'.1 + split0K (h j)).natDegree; rw [hp.2]; omega
      · change (F₀'.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega
  have hpart := sum_monicDegK_eq_sum_top_const_subBoxK hκ1 h2κ
    (fun F₁ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)))
  have hgramR : (gramInnerOddK h m F₀.1 F₀'.1 : ℝ) =
      ∑ top : MonicDegK K (2 * κmax - 1), ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) : ℤ) : ℝ) := by
    unfold gramInnerOddK; rw [hpart, Int.cast_sum]
    exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
  rw [hgramR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc |∑ top : MonicDegK K (2 * κmax - 1), ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) : ℤ) : ℝ)|
      ≤ ∑ top : MonicDegK K (2 * κmax - 1), ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) : ℤ) : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _top : MonicDegK K (2 * κmax - 1), ∑ _a₀ : K, tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box := by
        refine Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => ?_))
        set F₁_base := top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀
        have hm_pos : 0 < m := by omega
        have hF1b_mon : F₁_base.Monic ∧ F₁_base.natDegree = m := by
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
        refine tdual_subBox_avg_le_splitVdCRhs_K hinj hc
          (fun side u hu => (hG_props side u hu).1) S
          (fun side u _ =>
            let G := condPolyK F₀.1 F₀'.1 side u
            let M := tdualModK c G
            if Polynomial.X ∣ G then evenInfSignK F₁_base (Polynomial.C c * M)
            else evenInfSignK (Polynomial.X * F₁_base) (Polynomial.C c * M))
          (fun side u _ => by dsimp only; split_ifs <;> exact abs_evenInfSignK _ _)
          (fun _ x hx side u hu v hv => ?_)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κmax) := by
          have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
        have hvd : (split1K (h j)).natDegree ≤ m - 2 * κmax := by
          have := (splitK_deg_le_shiftMaxDegK h j).2; omega
        exact odd_single_crt_tdual_K hc hκ1 h2κ hF1b_mon.1 hF1b_mon.2
          (hG_props side u hu).1 (hG_props side u hu).2.1 (hG_props side u hu).2.2 hvd hfx
    _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_monicDegK]
        change ((qK K ^ (2 * κmax - 1) : ℕ) : ℝ) * ((qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box)) = _
        push_cast
        have hpow : (qK K : ℝ) ^ (2 * κmax - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box = (qK K : ℝ) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * κmax), ← pow_add,
            show 2 * κmax + m_box = m by dsimp only [m_box]; omega]
        calc (qK K : ℝ) ^ (2 * κmax - 1) * ((qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box))
            = tdualSplitVdCRhsK S * ((qK K : ℝ) ^ (2 * κmax - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box) := by ring
          _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by rw [hpow]

/-! ## §5. Cross-Pair GCD & Diagonal Union Bound (3-Line Exact Count) -/

/-- Bad cross-pair GCD predicate: `F₀ + u a` and `F₀' + u b` share a monic divisor of degree `> D_cr`. -/
def HasBadCrossGcdK {L : ℕ} (u : Fin L → K[X]) (D_cr : ℕ) (F₀ F₀' : K[X]) : Prop :=
  ∃ (a b : Fin L) (G : K[X]), G.Monic ∧ D_cr < G.natDegree ∧ G ∣ (F₀ + u a) ∧ G ∣ (F₀' + u b)

/-- When `¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀ F₀'`, the cross-pair GCD modulus
has `natDegree ≤ L^2 * D_cr`. -/
theorem crossGcdPolyK_natDegree_le_of_not_bad {L : ℕ} {h : Fin L → K[X]} {D_cr : ℕ}
    {F₀ F₀' : K[X]}
    (hne : ∀ u ∈ uShiftsK h, F₀ + u ≠ 0 ∧ F₀' + u ≠ 0)
    (hgood : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀ F₀') :
    (crossGcdPolyK h F₀ F₀').natDegree ≤ L ^ 2 * D_cr := by
  unfold crossGcdPolyK
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun p _ => monicGcdK_monic _ _)]
  have hle : ∀ p ∈ uShiftsK h ×ˢ uShiftsK h, (monicGcdK (F₀ + p.1) (F₀' + p.2)).natDegree ≤ D_cr := by
    intro p hp
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp hp
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hu1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hu2
    by_contra hgt; push Not at hgt
    have hd1 : monicGcdK (F₀ + p.1) (F₀' + p.2) ∣ F₀ + split0K (h a) := by
      rw [ha]; exact monicGcdK_dvd_left (Or.inl (hne p.1 hu1).1)
    have hd2 : monicGcdK (F₀ + p.1) (F₀' + p.2) ∣ F₀' + split0K (h b) := by
      rw [hb]; exact monicGcdK_dvd_right (Or.inl (hne p.1 hu1).1)
    exact hgood ⟨a, b, monicGcdK (F₀ + p.1) (F₀' + p.2), monicGcdK_monic _ _, hgt, hd1, hd2⟩
  calc ∑ p ∈ uShiftsK h ×ˢ uShiftsK h, (monicGcdK (F₀ + p.1) (F₀' + p.2)).natDegree
      ≤ ∑ _p ∈ uShiftsK h ×ˢ uShiftsK h, D_cr := Finset.sum_le_sum hle
    _ = (uShiftsK h).card * (uShiftsK h).card * D_cr := by
        rw [Finset.sum_const, Finset.card_product, smul_eq_mul]
    _ ≤ L * L * D_cr := Nat.mul_le_mul_right _ (Nat.mul_le_mul (uShiftsK_card_le h) (uShiftsK_card_le h))
    _ = L ^ 2 * D_cr := by rw [sq]

/-- Any monic irreducible `P` coprime to `crossGcdPolyK h F₀ F₀'` cannot divide both
`F₀ + split0K (h a)` and `F₀' + split0K (h b)`. -/
theorem not_dvd_both_of_isCoprime_crossGcdPolyK {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' P : K[X]}
    (hIrr : Irreducible P) (hcop : IsCoprime P (crossGcdPolyK h F₀ F₀'))
    (a b : Fin L) (hne : F₀ + split0K (h a) ≠ 0 ∨ F₀' + split0K (h b) ≠ 0) :
    ¬ (P ∣ F₀ + split0K (h a) ∧ P ∣ F₀' + split0K (h b)) := by
  rintro ⟨hd1, hd2⟩
  have ha : split0K (h a) ∈ uShiftsK h := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  have hb : split0K (h b) ∈ uShiftsK h := Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩
  exact hIrr.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl (dvd_crossGcdPolyK ha hb hne hd1 hd2))

/-- Elementary geometric tail bound `∑_{d ∈ Icc a b} (1/q)^d ≤ 2 / q^a` for `q = qK K ≥ 2`. -/
private theorem sum_inv_qK_pow_Icc_le (a b : ℕ) :
    (∑ d ∈ Finset.Icc a b, (1 / (qK K : ℝ)) ^ d) ≤ 2 / (qK K : ℝ) ^ a := by
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  by_cases hab : a ≤ b
  · have hbij : (∑ d ∈ Finset.Icc a b, (1 / (qK K : ℝ)) ^ d) =
        (1 / (qK K : ℝ)) ^ a * ∑ k ∈ Finset.range (b - a + 1), (1 / (qK K : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => d - a) ?_ ?_ ?_ ?_
      · intro d hd; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega)
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := (Finset.mem_Icc.mp hd₁).1; have h2 := (Finset.mem_Icc.mp hd₂).1; omega
      · intro k hk
        refine ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
      · intro d hd
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hd).1]
    have hgeom : (∑ k ∈ Finset.range (b - a + 1), (1 / (qK K : ℝ)) ^ k) ≤ 2 := by
      calc ∑ k ∈ Finset.range (b - a + 1), (1 / (qK K : ℝ)) ^ k
          ≤ ∑ k ∈ Finset.range (b - a + 1), (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (by positivity)
              (one_div_le_one_div_of_le (by norm_num) hq2) k)
        _ = (1 - (1 / 2 : ℝ) ^ (b - a + 1)) / (1 - (1 / 2 : ℝ)) := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            rw [show (1 / 2 : ℝ) - 1 = -(1 - (1 / 2 : ℝ)) by ring, div_neg, ← neg_div, neg_sub]
        _ ≤ 2 := by
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (b - a + 1)]
    rw [hbij]
    calc (1 / (qK K : ℝ)) ^ a * ∑ k ∈ Finset.range (b - a + 1), (1 / (qK K : ℝ)) ^ k
        ≤ (1 / (qK K : ℝ)) ^ a * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 / (qK K : ℝ) ^ a := by rw [_root_.one_div_pow]; ring
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]; positivity

/-- Exact count of `F₀ ∈ degreeLT K n` with `D ∣ F₀ + u` (`D.Monic`, `D.natDegree ≤ n`): `q^(n - deg D)`. -/
theorem card_degreeLTK_dvd_shift {n : ℕ} {D : K[X]} (hDm : D.Monic) (hDn : D.natDegree ≤ n) (u : K[X]) :
    letI : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
    ((Finset.univ : Finset (Polynomial.degreeLT K n)).filter (fun F₀ => D ∣ F₀.1 + u)).card =
      qK K ^ (n - D.natDegree) := by
  let _ : Fintype (Polynomial.degreeLT K n) := fintypeDegreeLTK K n
  let _ : Fintype (Polynomial.degreeLT K (n - D.natDegree)) := fintypeDegreeLTK K (n - D.natDegree)
  rw [← card_degreeLTK (K := K) (n - D.natDegree), ← Finset.card_univ]
  set r := u %ₘ D
  have hrm : r ∈ Polynomial.degreeLT K D.natDegree := by
    rw [Polynomial.mem_degreeLT]
    by_cases hD1 : D = 1
    · dsimp only [r]; rw [hD1, Polynomial.modByMonic_one, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have h := Polynomial.degree_modByMonic_lt u hDm
      rwa [Polynomial.degree_eq_natDegree hDm.ne_zero] at h
  have hDr : D ∣ u + r := by
    have h := Polynomial.modByMonic_add_div u D
    have hsub : u + r = D * (u /ₘ D) := by
      have : r + D * (u /ₘ D) = u := h
      calc u + r = (r + D * (u /ₘ D)) + r := by rw [this]
        _ = D * (u /ₘ D) + (r + r) := by ring
        _ = D * (u /ₘ D) := by rw [add_self_polyK, add_zero]
    exact ⟨u /ₘ D, hsub⟩
  refine Finset.card_bij (fun F₀ hF₀ => ⟨(F₀.1 + r) /ₘ D, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
  · have hdF : D ∣ F₀.1 + u := (Finset.mem_filter.mp hF₀).2
    have hdFr : D ∣ F₀.1 + r := by
      have heq : F₀.1 + r = (F₀.1 + u) + (u + r) := by
        calc F₀.1 + r = F₀.1 + (u + u) + r := by rw [add_self_polyK, add_zero]
          _ = _ := by ring
      rw [heq]; exact dvd_add hdF hDr
    have hdiv : D * ((F₀.1 + r) /ₘ D) = F₀.1 + r := by
      have h := Polynomial.modByMonic_add_div (F₀.1 + r) D
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hdFr, zero_add] at h
    by_cases hq0 : (F₀.1 + r) /ₘ D = 0
    · rw [hq0]; exact Submodule.zero_mem _
    · have hFr_mem : F₀.1 + r ∈ Polynomial.degreeLT K n :=
        Submodule.add_mem _ F₀.2 (Polynomial.mem_degreeLT.mpr
          (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hrm) (WithBot.coe_le_coe.mpr hDn)))
      have hFr0 : F₀.1 + r ≠ 0 := fun h0 => mul_ne_zero hDm.ne_zero hq0 (hdiv.trans h0)
      have hFr_lt := natDegree_lt_of_mem_degreeLTK hFr_mem hFr0
      rw [← hdiv, Polynomial.natDegree_mul hDm.ne_zero hq0] at hFr_lt
      exact mem_degreeLTK_of_natDegree_lt (by omega)
  · intro F₁ hF₁ F₂ hF₂ heq
    have hq : (F₁.1 + r) /ₘ D = (F₂.1 + r) /ₘ D := congrArg Subtype.val heq
    have hmk : ∀ F : Polynomial.degreeLT K n, D ∣ F.1 + u → D * ((F.1 + r) /ₘ D) = F.1 + r := fun F hdF => by
      have hdFr : D ∣ F.1 + r := by
        have heq' : F.1 + r = (F.1 + u) + (u + r) := by
          calc F.1 + r = F.1 + (u + u) + r := by rw [add_self_polyK, add_zero]
            _ = _ := by ring
        rw [heq']; exact dvd_add hdF hDr
      have h := Polynomial.modByMonic_add_div (F.1 + r) D
      rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hdFr, zero_add] at h
    have h1 := hmk F₁ (Finset.mem_filter.mp hF₁).2
    have h2 := hmk F₂ (Finset.mem_filter.mp hF₂).2
    exact Subtype.ext (add_right_cancel (by rw [← h1, ← h2, hq]))
  · intro Q _
    have hmem : D * Q.1 + r ∈ Polynomial.degreeLT K n := by
      refine Submodule.add_mem _ ?_ (Polynomial.mem_degreeLT.mpr
        (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hrm) (WithBot.coe_le_coe.mpr hDn)))
      by_cases hQ0 : Q.1 = 0
      · rw [hQ0, mul_zero]; exact Submodule.zero_mem _
      · exact mem_degreeLTK_of_natDegree_lt (by
          rw [Polynomial.natDegree_mul hDm.ne_zero hQ0]
          have := natDegree_lt_of_mem_degreeLTK Q.2 hQ0; omega)
    have hd : D ∣ (D * Q.1 + r) + u := by
      rw [show (D * Q.1 + r) + u = D * Q.1 + (u + r) by ring]
      exact dvd_add (dvd_mul_right D Q.1) hDr
    refine ⟨⟨D * Q.1 + r, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, Subtype.ext ?_⟩
    change ((D * Q.1 + r) + r) /ₘ D = Q.1
    rw [add_assoc, add_self_polyK, add_zero]
    have hdiv := Polynomial.modByMonic_add_div (D * Q.1) D
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (dvd_mul_right D Q.1), zero_add] at hdiv
    exact mul_left_cancel₀ hDm.ne_zero hdiv

/-- **Even-degree (`n = 2m`) cross-pair GCD & diagonal density bound**:
`#{(F₀, F₀') ∈ MonicDegK K m × MonicDegK K m : HasBadCrossGcdK u D_cr F₀ F₀'} / (q^m)^2 ≤ 2 L^2 / q^(D_cr + 1)`. -/
theorem card_badCrossGcd_even_le {L m D_cr : ℕ} {u : Fin L → K[X]}
    (hu : ∀ a : Fin L, (u a).natDegree < m) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    ((((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card : ℝ)) /
      ((qK K : ℝ) ^ m) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  let S_pair (a b : Fin L) (d : ℕ) (G : MonicDegK K d) : Finset (MonicDegK K m × MonicDegK K m) :=
    ((Finset.univ : Finset (MonicDegK K m)).filter (fun F₀ => G.1 ∣ F₀.1 + u a)) ×ˢ
    ((Finset.univ : Finset (MonicDegK K m)).filter (fun F₀' => G.1 ∣ F₀'.1 + u b))
  have hcov : (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
      (fun p => HasBadCrossGcdK u D_cr p.1.1 p.2.1) ⊆
      ((Finset.univ : Finset (Fin L × Fin L)).biUnion (fun ab =>
        (Finset.Icc (D_cr + 1) m).biUnion (fun d =>
          letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
          (Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G)))) := by
    intro p hp
    obtain ⟨a, b, G, hGm, hGgt, hd1, hd2⟩ := (Finset.mem_filter.mp hp).2
    have hF0u : (p.1.1 + u a).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [p.1.2.2]; exact hu a), p.1.2.2]
    have hF0u_ne : p.1.1 + u a ≠ 0 := by
      have hm1 : 1 ≤ m := by have := hu a; omega
      intro h0; rw [h0, Polynomial.natDegree_zero] at hF0u; omega
    have hGd : G.natDegree ≤ m := hF0u ▸ Polynomial.natDegree_le_of_dvd hd1 hF0u_ne
    let _ : Fintype (MonicDegK K G.natDegree) := fintypeMonicDegK K G.natDegree
    exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨G.natDegree, Finset.mem_Icc.mpr ⟨by omega, hGd⟩,
        Finset.mem_biUnion.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩⟩⟩⟩⟩
  have hcard_one : ∀ (a : Fin L) (d : ℕ) (hd : d ≤ m) (G : MonicDegK K d),
      ((Finset.univ : Finset (MonicDegK K m)).filter (fun F₀ => G.1 ∣ F₀.1 + u a)).card =
        qK K ^ (m - d) := fun a d hd G => by
    set e := monicDegShiftEquivK (hu a)
    have hbij : ((Finset.univ : Finset (MonicDegK K m)).filter (fun F₀ => G.1 ∣ F₀.1 + u a)).card =
        (dvdFinsetK K m G.1).card := by
      refine Finset.card_bij (fun F₀ _ => e F₀) ?_ (fun _ _ _ _ h => e.injective h) ?_
      · intro F₀ hF₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF₀).2⟩
      · intro M hM
        refine ⟨e.symm M, ?_, e.apply_symm_apply M⟩
        have heq : (e.symm M).1 + u a = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ (Finset.mem_filter.mp hM).2⟩
    rw [hbij, card_monicDegK_dvd m G.2.1, G.2.2, ite_eq_left hd]
  have hnat : ((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
      (fun p => HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card ≤
      ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m, qK K ^ d * (qK K ^ (m - d) * qK K ^ (m - d)) := by
    calc _ ≤ ∑ ab : Fin L × Fin L,
            ((Finset.Icc (D_cr + 1) m).biUnion (fun d =>
              letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
              (Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G))).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
            ((Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G)).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
            ∑ G : MonicDegK K d, (S_pair ab.1 ab.2 d G).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
      _ = ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m, qK K ^ d * (qK K ^ (m - d) * qK K ^ (m - d)) := by
          refine Finset.sum_congr rfl (fun ab _ => Finset.sum_congr rfl (fun d hd => ?_))
          let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
          have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
          have hsc : ∀ G : MonicDegK K d, (S_pair ab.1 ab.2 d G).card = qK K ^ (m - d) * qK K ^ (m - d) := fun G => by
            dsimp only [S_pair]; rw [Finset.card_product, hcard_one ab.1 d hdm G, hcard_one ab.2 d hdm G]
          simp_rw [hsc, Finset.sum_const, Finset.card_univ, card_monicDegK, smul_eq_mul]
  calc (((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
          (fun p => HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ m) ^ 2
      ≤ ((∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            ((qK K : ℝ) ^ d * ((qK K : ℝ) ^ (m - d) * (qK K : ℝ) ^ (m - d))))) / ((qK K : ℝ) ^ m) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m, (1 / (qK K : ℝ)) ^ d := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun d hd => ?_)
        have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
        have hqm : (qK K : ℝ) ^ m = (qK K : ℝ) ^ d * (qK K : ℝ) ^ (m - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdm]
        rw [hqm, _root_.one_div_pow]; field_simp [hqpos.ne']
    _ ≤ ∑ _ab : Fin L × Fin L, (2 / (qK K : ℝ) ^ (D_cr + 1)) :=
        Finset.sum_le_sum (fun _ _ => sum_inv_qK_pow_Icc_le (D_cr + 1) m)
    _ = 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **Odd-degree (`n = 2m + 1`) cross-pair GCD & diagonal density bound**:
for `u : Fin L → K[X]` with `(u a).natDegree ≤ m`,
`#{(F₀, F₀') ∈ degreeLT K (m+1)^2 : (∀ a, F₀+u a ≠ 0 ∧ F₀'+u a ≠ 0) ∧ HasBadCrossGcdK u D_cr F₀ F₀'} / (q^(m+1))^2 ≤ 2 L^2 / q^(D_cr+1)`. -/
theorem card_badCrossGcd_odd_le {L m D_cr : ℕ} {u : Fin L → K[X]}
    (hu : ∀ a : Fin L, (u a).natDegree ≤ m) :
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
        (fun p => (∀ a : Fin L, p.1.1 + u a ≠ 0 ∧ p.2.1 + u a ≠ 0) ∧
          HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card : ℝ)) /
      ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  let S_pair (a b : Fin L) (d : ℕ) (G : MonicDegK K d) :
      Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1)) :=
    ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter (fun F₀ => G.1 ∣ F₀.1 + u a)) ×ˢ
    ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter (fun F₀' => G.1 ∣ F₀'.1 + u b))
  have hcov : (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
      (fun p => (∀ a : Fin L, p.1.1 + u a ≠ 0 ∧ p.2.1 + u a ≠ 0) ∧
        HasBadCrossGcdK u D_cr p.1.1 p.2.1) ⊆
      ((Finset.univ : Finset (Fin L × Fin L)).biUnion (fun ab =>
        (Finset.Icc (D_cr + 1) m).biUnion (fun d =>
          letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
          (Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G)))) := by
    intro p hp
    obtain ⟨hne, a, b, G, hGm, hGgt, hd1, hd2⟩ := (Finset.mem_filter.mp hp).2
    have hF0u_mem : p.1.1 + u a ∈ Polynomial.degreeLT K (m + 1) :=
      Submodule.add_mem _ p.1.2 (mem_degreeLTK_of_natDegree_lt (by have := hu a; omega))
    have hF0u_deg : (p.1.1 + u a).natDegree ≤ m := by
      have := natDegree_lt_of_mem_degreeLTK hF0u_mem (hne a).1; omega
    have hGd : G.natDegree ≤ m := (Polynomial.natDegree_le_of_dvd hd1 (hne a).1).trans hF0u_deg
    let _ : Fintype (MonicDegK K G.natDegree) := fintypeMonicDegK K G.natDegree
    exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨G.natDegree, Finset.mem_Icc.mpr ⟨by omega, hGd⟩,
        Finset.mem_biUnion.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩⟩⟩⟩⟩
  have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
      (fun p => (∀ a : Fin L, p.1.1 + u a ≠ 0 ∧ p.2.1 + u a ≠ 0) ∧
        HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card ≤
      ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
        qK K ^ d * (qK K ^ (m + 1 - d) * qK K ^ (m + 1 - d)) := by
    calc _ ≤ ∑ ab : Fin L × Fin L,
            ((Finset.Icc (D_cr + 1) m).biUnion (fun d =>
              letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
              (Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G))).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
            ((Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G)).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
            ∑ G : MonicDegK K d, (S_pair ab.1 ab.2 d G).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
      _ = ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            qK K ^ d * (qK K ^ (m + 1 - d) * qK K ^ (m + 1 - d)) := by
          refine Finset.sum_congr rfl (fun ab _ => Finset.sum_congr rfl (fun d hd => ?_))
          let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
          have hdm : d ≤ m + 1 := by have := (Finset.mem_Icc.mp hd).2; omega
          have hsc : ∀ G : MonicDegK K d, (S_pair ab.1 ab.2 d G).card =
              qK K ^ (m + 1 - d) * qK K ^ (m + 1 - d) := fun G => by
            dsimp only [S_pair]
            rw [Finset.card_product,
              card_degreeLTK_dvd_shift G.2.1 (by rw [G.2.2]; exact hdm) (u ab.1),
              card_degreeLTK_dvd_shift G.2.1 (by rw [G.2.2]; exact hdm) (u ab.2), G.2.2]
          simp_rw [hsc, Finset.sum_const, Finset.card_univ, card_monicDegK, smul_eq_mul]
  calc (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
          (fun p => (∀ a : Fin L, p.1.1 + u a ≠ 0 ∧ p.2.1 + u a ≠ 0) ∧
            HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2
      ≤ ((∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            ((qK K : ℝ) ^ d * ((qK K : ℝ) ^ (m + 1 - d) * (qK K : ℝ) ^ (m + 1 - d))))) /
          ((qK K : ℝ) ^ (m + 1)) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m, (1 / (qK K : ℝ)) ^ d := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun d hd => ?_)
        have hdm : d ≤ m + 1 := by have := (Finset.mem_Icc.mp hd).2; omega
        have hqm : (qK K : ℝ) ^ (m + 1) = (qK K : ℝ) ^ d * (qK K : ℝ) ^ (m + 1 - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdm]
        rw [hqm, _root_.one_div_pow]; field_simp [hqpos.ne']
    _ ≤ ∑ _ab : Fin L × Fin L, (2 / (qK K : ℝ) ^ (D_cr + 1)) :=
        Finset.sum_le_sum (fun _ _ => sum_inv_qK_pow_Icc_le (D_cr + 1) m)
    _ = 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Corollary for any good-column predicate `P` on `degreeLT K (m + 1)` guaranteeing `F₀ + u a ≠ 0`. -/
theorem card_badCrossGcd_odd_of_pred_le {L m D_cr : ℕ} {u : Fin L → K[X]}
    (hu : ∀ a : Fin L, (u a).natDegree ≤ m)
    (P : Polynomial.degreeLT K (m + 1) → Prop)
    (hP_ne : ∀ F₀ : Polynomial.degreeLT K (m + 1), P F₀ → ∀ a : Fin L, F₀.1 + u a ≠ 0) :
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
        (fun p => P p.1 ∧ P p.2 ∧ HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card : ℝ)) /
      ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hsub : (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
      (fun p => P p.1 ∧ P p.2 ∧ HasBadCrossGcdK u D_cr p.1.1 p.2.1) ⊆
      (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
      (fun p => (∀ a : Fin L, p.1.1 + u a ≠ 0 ∧ p.2.1 + u a ≠ 0) ∧
        HasBadCrossGcdK u D_cr p.1.1 p.2.1) := by
    intro p hp
    obtain ⟨h1, h2, hbad⟩ := (Finset.mem_filter.mp hp).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ⟨hP_ne p.1 h1 a, hP_ne p.2 h2 a⟩, hbad⟩
  refine le_trans ?_ (card_badCrossGcd_odd_le hu)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card hsub

end Char2Chowla.Part29b
