/-
Released under the MIT license.
Depends on upstream `CappuChira/fq-char2-full-chowla-collapse` (MIT license).
-/
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Char2Chowla.Part29bTDualSubBoxAndCRTFq
import Char2Chowla.Part29c1GoodSetsAndPackingFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 29d: Exponent-2 Quadrant Assembly, T-Dual Gram `L²` Bounds & Headline Theorems over Every `𝔽_{2^r}[X]`

Assembles the unconditional **exponent-2 (`O_{L,h,q}((log n)² / n²)`)** Complete Arbitrary-Shift
Characteristic-2 Chowla Conjecture over **every** finite field `K` of characteristic `2`
(`|K| = q = 2^r`, `r ≥ 1`), for **every** `L ≥ 1` and **every** injective tuple `h : Fin L → K[X]`:

1. **§1**: Generalized `O(m^{-A})` upper bound on `tdualSplitVdCRhsK` (`tdualSplitVdCRhsK_le_of_params_pow`)
   and T-dual admissible split builder (`tdualLargePrimesK`, `tdualSmallBadModK`,
   `buildTDualSplitOfTargetK`).
2. **§2**: Step-2 good-pair T-dual bounds and Gram `L²` estimates
   (`gram_l2_even_le_pow`, `gram_l2_odd_le_pow`, both `≤ C_L2 / m^4`).
3. **§3**: Explicit asymptotic parameter existence (`exists_exp2_large_m_params`) simultaneously
   satisfying all Step-1 (`A₁ = 3`), Step-2 (`A₂ = 4`), Rankin, squarefull, cross-GCD, and
   prime-band conditions for all `m ≥ M₀(K, L, h)`, plus `O((log m) / m)` density bounds on all
   four bad sets (`E₁`, `E₀` in even and odd degrees).
4. **§4**: Even & odd `2 × 2` quadrant assembly (`thm_exp2_even_Fq`, `thm_exp2_odd_Fq`),
   **Headline Theorems**:
   - `thm_exp2_fibreL1_char2_chowla_Fq` (`fullSpaceFibreL1K K h n ≤ C (log n)² / n²`)
   - `thm_exp2_corr_char2_chowla_Fq` (`|fullSpaceCorrK K h n| ≤ C (log n)² / n²`)
   - `cor_prime_fibre_char2_chowla_Fq` (prime-fibre `L¹` average `≤ C (log m) / m`)
   - Explicit `GaloisField 2 r` (`𝔽_{2^r}`, `r ≥ 1`) and `ZMod 2` (`𝔽₂`) corollaries.

Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Char2Chowla.Part29d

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
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Arbitrary-Power `tdualSplitVdCRhsK` Bound & T-Dual Split Construction -/

/-- **Generalized arbitrary-power `tdualSplitVdCRhsK` bound** for Step 2:
for any `t_max, M_cnt, A, E_A` (in particular `t_max = 4 * L`, `M_cnt = 2 * L`, `A = 4`),
`tdualSplitVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A`. -/
theorem tdualSplitVdCRhsK_le_of_params_pow {L t_max M_cnt A E_A m mBox j₀ K_gap : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {c : K} {F₀ F₀' : K[X]}
    (S : TDualAdmissibleSplitK h c F₀ F₀' mBox j₀)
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
    tdualSplitVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set t := S.Bs.length
  set k := 3 * t + 1
  set r := mBox - S.Qstar.natDegree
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
        have h1 : (qK K : ℝ) ^ (-((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ)) ≤
            (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑mBox - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by
    have := S.hQdeg_lt; dsimp only [r]; omega
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (t := t)
    (ω := (irredSuppK S.Qstar).card) (r := r) (Rdeg := S.R.natDegree)
    hL hM hm1 ht hE hωm (by have := S.hRdeg; omega)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _))))
    hmaxB_nn hE_ind hmaxB_le hj0 hRterm
  have hEq : tdualSplitVdCRhsK S =
      ((2 : ℝ) ^ (k - 3) * (L : ℝ) *
        (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ (irredSuppK S.Qstar).card * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ k : ℕ) : ℝ)) := by
    unfold tdualSplitVdCRhsK; dsimp only [t, k]; simp only [hQsub]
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

/-- Base absorbed modulus for T-dual pair `(F₀, F₀')`: `X * tdualBadShiftPolyK h * crossGcdPolyK h F₀ F₀'`. -/
noncomputable def tdualBaseBadModK {L : ℕ} (h : Fin L → K[X]) (F₀ F₀' : K[X]) : K[X] :=
  Polynomial.X * tdualBadShiftPolyK h * crossGcdPolyK h F₀ F₀'

theorem tdualBaseBadModK_monic {L : ℕ} (h : Fin L → K[X]) (F₀ F₀' : K[X]) :
    (tdualBaseBadModK h F₀ F₀').Monic :=
  (Polynomial.monic_X.mul (tdualBadShiftPolyK_monic h)).mul (crossGcdPolyK_monic h F₀ F₀')

theorem tdualBaseBadModK_natDegree_le {L : ℕ} (h : Fin L → K[X]) (F₀ F₀' : K[X]) :
    (tdualBaseBadModK h F₀ F₀').natDegree ≤
      1 + (tdualBadShiftPolyK h).natDegree + (crossGcdPolyK h F₀ F₀').natDegree := by
  unfold tdualBaseBadModK
  calc (Polynomial.X * tdualBadShiftPolyK h * crossGcdPolyK h F₀ F₀').natDegree
      ≤ (Polynomial.X * tdualBadShiftPolyK h).natDegree + (crossGcdPolyK h F₀ F₀').natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ Polynomial.X.natDegree + (tdualBadShiftPolyK h).natDegree + (crossGcdPolyK h F₀ F₀').natDegree :=
        Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ = 1 + (tdualBadShiftPolyK h).natDegree + (crossGcdPolyK h F₀ F₀').natDegree := by
        rw [Polynomial.natDegree_X]

/-- Large non-bad simple primes across all `2 * |uShiftsK h|` conductors `(side, u)`. -/
noncomputable def tdualLargePrimesK {L : ℕ} (h : Fin L → K[X]) (c : K) (F₀ F₀' : K[X]) (j₀ : ℕ) :
    Finset K[X] :=
  ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).biUnion (fun su =>
    (irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))).filter
      (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ tdualBaseBadModK h F₀ F₀')))

/-- Absorbed small/bad/squarefull/cross-GCD T-dual modulus `R(F₀, F₀')`. -/
noncomputable def tdualSmallBadModK {L : ℕ} (h : Fin L → K[X]) (c : K) (F₀ F₀' : K[X]) (j₀ : ℕ) :
    K[X] :=
  tdualBaseBadModK h F₀ F₀' *
    (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
      sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2)) *
    (∏ P ∈ ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).biUnion (fun su =>
      (irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))).filter
        (fun P => P.natDegree ≤ j₀)), P)

private theorem sum_biUnion_nat_le_29d {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

omit [Fintype K] [CharP K 2] in
private theorem prime_dvd_finset_prod_29d {ι : Type*} {s : Finset ι} {f : ι → K[X]} {P : K[X]}
    (hP : Prime P) (hdvd : P ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, P ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hP.not_isUnit
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hP.dvd_or_dvd hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hPi⟩ := ih h2; exact ⟨i, Finset.mem_insert_of_mem hi, hPi⟩

private theorem tdualSmallBadModK_natDegree_le {L : ℕ} (h : Fin L → K[X]) {c : K}
    {F₀ F₀' : K[X]} {j₀ hstar D₀ : ℕ}
    (hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u)).natDegree ≤ hstar)
    (hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₀ (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u)).natDegree ≤ D₀) :
    (tdualSmallBadModK h c F₀ F₀' j₀).natDegree ≤
      (tdualBaseBadModK h F₀ F₀').natDegree + 2 * L * hstar + 2 * L * D₀ := by
  set SU := (Finset.univ : Finset Bool) ×ˢ uShiftsK h
  set Usm := SU.biUnion (fun su =>
    (irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))).filter
      (fun P => P.natDegree ≤ j₀))
  have hSU_card : SU.card ≤ 2 * L := by
    dsimp only [SU]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (uShiftsK_card_le h)
  have hsq_mon : ∀ su ∈ SU, (sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2)).Monic :=
    fun _ _ => sqfullPartK_monic _
  have hU_mon : ∀ P ∈ Usm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  unfold tdualSmallBadModK
  have h1 : (∏ su ∈ SU, sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2)).natDegree ≤
      2 * L * hstar := by
    rw [Polynomial.natDegree_prod_of_monic SU _ hsq_mon]
    calc _ ≤ ∑ _su ∈ SU, hstar := Finset.sum_le_sum (fun su hsu =>
          hsqf su.1 su.2 (Finset.mem_product.mp hsu).2)
      _ = SU.card * hstar := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * L * hstar := Nat.mul_le_mul_right _ hSU_card
  have h2 : (∏ P ∈ Usm, P).natDegree ≤ 2 * L * D₀ := by
    rw [Polynomial.natDegree_prod_of_monic Usm _ hU_mon]
    calc ∑ P ∈ Usm, P.natDegree
        ≤ ∑ su ∈ SU, ∑ P ∈ (irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))).filter
            (fun P => P.natDegree ≤ j₀), P.natDegree :=
          sum_biUnion_nat_le_29d SU _ Polynomial.natDegree
      _ ≤ ∑ _su ∈ SU, D₀ := Finset.sum_le_sum (fun su hsu => by
          have hsm_deg : (j0SmoothSqfK j₀ (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2)).natDegree =
              ∑ P ∈ (irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))).filter
                (fun P => P.natDegree ≤ j₀), P.natDegree := by
            unfold j0SmoothSqfK
            exact Polynomial.natDegree_prod_of_monic _ _
              (fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
          rw [← hsm_deg]; exact hsm su.1 su.2 (Finset.mem_product.mp hsu).2)
      _ = SU.card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * L * D₀ := Nat.mul_le_mul_right _ hSU_card
  calc (tdualBaseBadModK h F₀ F₀' *
          (∏ su ∈ SU, sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2)) *
          ∏ P ∈ Usm, P).natDegree
      ≤ (tdualBaseBadModK h F₀ F₀' *
          ∏ su ∈ SU, sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2)).natDegree +
          (∏ P ∈ Usm, P).natDegree := Polynomial.natDegree_mul_le
    _ ≤ (tdualBaseBadModK h F₀ F₀').natDegree +
          (∏ su ∈ SU, sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2)).natDegree +
          (∏ P ∈ Usm, P).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ _ := by omega

private theorem tdualSmallBadModK_isCoprime {L : ℕ} (h : Fin L → K[X]) {c : K} (hc : c ≠ 0)
    {F₀ F₀' : K[X]} {j₀ : ℕ}
    (hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    {P : K[X]} (hP : P ∈ tdualLargePrimesK h c F₀ F₀' j₀) :
    IsCoprime P (tdualSmallBadModK h c F₀ F₀' j₀) := by
  set SU := (Finset.univ : Finset Bool) ×ˢ uShiftsK h
  set Usm := SU.biUnion (fun su =>
    (irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))).filter
      (fun P => P.natDegree ≤ j₀))
  have hU_pr : ∀ Q ∈ Usm, Prime Q := fun Q hQ => by
    obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hQm).1
  have hU_mon : ∀ Q ∈ Usm, Q.Monic := fun Q hQ => by
    obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hQm).1
  obtain ⟨su₁, hsu₁, hPmem⟩ := Finset.mem_biUnion.mp hP
  have hu₁ : su₁.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu₁).2
  obtain ⟨hPsf, hPgt, hPnb⟩ := Finset.mem_filter.mp hPmem
  have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
  refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
  unfold tdualSmallBadModK at hd
  rcases hPpr.dvd_or_dvd hd with h1 | h3
  · rcases hPpr.dvd_or_dvd h1 with hbad | hsq
    · exact hPnb hbad
    · obtain ⟨su₂, hsu₂, hPw⟩ := prime_dvd_finset_prod_29d hPpr hsq
      have hu₂ : su₂.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu₂).2
      have hG₂0 : Polynomial.C c⁻¹ * condPolyK F₀ F₀' su₂.1 su₂.2 ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) (hG_ne su₂.1 su₂.2 hu₂)
      have hPw2 : P ^ 2 ∣ Polynomial.C c⁻¹ * condPolyK F₀ F₀' su₂.1 su₂.2 := by
        unfold sqfullPartK at hPw
        obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_29d hPpr hPw
        have hQf := Finset.mem_filter.mp hQm
        have hPQ1 : P ∣ Q := hPpr.dvd_of_dvd_pow hPQ
        have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
          hPpr (prime_of_mem_irredSuppK hQf.1) hPQ1
        subst heq
        exact (pow_dvd_iff_multK_le hPmon hPpr hG₂0 2).mpr hQf.2
      have hP_dvd_G1 : P ∣ condPolyK F₀ F₀' su₁.1 su₁.2 := by
        have hG₁0 : Polynomial.C c⁻¹ * condPolyK F₀ F₀' su₁.1 su₁.2 ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) (hG_ne su₁.1 su₁.2 hu₁)
        have h1' := ((mem_irredSuppK_iff hG₁0).mp (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
        have huC : IsUnit (Polynomial.C c⁻¹) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
        exact (huC.dvd_mul_left).mp h1'
      have hP_dvd_G2 : P ∣ condPolyK F₀ F₀' su₂.1 su₂.2 := by
        have h1' : P ∣ Polynomial.C c⁻¹ * condPolyK F₀ F₀' su₂.1 su₂.2 := dvd_trans ⟨P, sq P⟩ hPw2
        have huC : IsUnit (Polynomial.C c⁻¹) :=
          Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))
        exact (huC.dvd_mul_left).mp h1'
      by_cases hseq : su₁.1 = su₂.1
      · by_cases hueq : su₁.2 = su₂.2
        · have hsu_eq : su₁ = su₂ := Prod.ext hseq hueq
          subst hsu_eq
          have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
          have hm2 := (pow_dvd_iff_multK_le hPmon hPpr hG₂0 2).mp hPw2
          omega
        · have hsum : su₁.2 + su₂.2 = condPolyK F₀ F₀' su₁.1 su₁.2 + condPolyK F₀ F₀' su₁.1 su₂.2 := by
            unfold condPolyK
            calc su₁.2 + su₂.2 =
                  ((if su₁.1 then F₀' else F₀) + (if su₁.1 then F₀' else F₀)) + (su₁.2 + su₂.2) := by
                  rw [add_self_polyK, zero_add]
              _ = _ := by ring
          have hPd : P ∣ su₁.2 + su₂.2 := hsum ▸ dvd_add hP_dvd_G1 (hseq ▸ hP_dvd_G2)
          exact hPnb (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
            (dvd_trans hPd (dvd_tdualBadShiftPolyK_of_ne_uShift hu₁ hu₂ hueq)) _) _)
      · cases hs1 : su₁.1 <;> cases hs2 : su₂.1
        · exact hseq (hs1.trans hs2.symm)
        · rw [hs1] at hP_dvd_G1; rw [hs2] at hP_dvd_G2
          exact hPnb (dvd_mul_of_dvd_right
            (dvd_crossGcdPolyK hu₁ hu₂ (Or.inl (hG_ne false su₁.2 hu₁)) hP_dvd_G1 hP_dvd_G2) _)
        · rw [hs1] at hP_dvd_G1; rw [hs2] at hP_dvd_G2
          exact hPnb (dvd_mul_of_dvd_right
            (dvd_crossGcdPolyK hu₂ hu₁ (Or.inl (hG_ne false su₂.2 hu₂)) hP_dvd_G2 hP_dvd_G1) _)
        · exact hseq (hs1.trans hs2.symm)
  · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_29d hPpr h3
    have hQdeg : Q.natDegree ≤ j₀ := by
      obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
    have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
    subst heq; omega

theorem tdualSmallBadModK_props {L : ℕ} (h : Fin L → K[X]) {c : K} (hc : c ≠ 0)
    {F₀ F₀' : K[X]} {j₀ hstar D₀ : ℕ}
    (hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u)).natDegree ≤ hstar)
    (hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₀ (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u)).natDegree ≤ D₀) :
    (tdualSmallBadModK h c F₀ F₀' j₀).Monic ∧
    (tdualSmallBadModK h c F₀ F₀' j₀).natDegree ≤
      (tdualBaseBadModK h F₀ F₀').natDegree + 2 * L * hstar + 2 * L * D₀ ∧
    tdualBaseBadModK h F₀ F₀' ∣ tdualSmallBadModK h c F₀ F₀' j₀ ∧
    (∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u)) ∣ tdualSmallBadModK h c F₀ F₀' j₀) ∧
    (∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀' + u)) ∣ tdualSmallBadModK h c F₀ F₀' j₀) ∧
    (∀ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, IsCoprime P (tdualSmallBadModK h c F₀ F₀' j₀)) := by
  have hRmon : (tdualSmallBadModK h c F₀ F₀' j₀).Monic := by
    unfold tdualSmallBadModK
    refine ((tdualBaseBadModK_monic h F₀ F₀').mul
      (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ (fun P hP => by
        obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
        exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1))
  refine ⟨hRmon, tdualSmallBadModK_natDegree_le h hsqf hsm,
    by unfold tdualSmallBadModK; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    fun u hu => by
      unfold tdualSmallBadModK
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
      exact Finset.dvd_prod_of_mem (f := fun su : Bool × K[X] =>
        sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))
        (a := (false, u)) (Finset.mem_product.mpr ⟨Finset.mem_univ false, hu⟩),
    fun u hu => by
      unfold tdualSmallBadModK
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
      exact Finset.dvd_prod_of_mem (f := fun su : Bool × K[X] =>
        sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))
        (a := (true, u)) (Finset.mem_product.mpr ⟨Finset.mem_univ true, hu⟩),
    fun P hP => tdualSmallBadModK_isCoprime h hc hG_ne hP⟩

/-- Construct a `TDualAdmissibleSplitK` from any target subset `T ⊆ tdualLargePrimesK h c F₀ F₀' j₀`
whose complement elements all have `deg ≤ m_box - j₀`, using `greedyBinPackK (m_box - j₀)`. -/
noncomputable def buildTDualSplitOfTargetK {L : ℕ} (h : Fin L → K[X]) {c : K} (hc : c ≠ 0)
    {F₀ F₀' : K[X]} {m_box j₀ hstar D₀ : ℕ}
    (hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u)).natDegree ≤ hstar)
    (hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₀ (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u)).natDegree ≤ D₀)
    (hRcap : 2 * ((tdualBaseBadModK h F₀ F₀').natDegree + 2 * L * hstar + 2 * L * D₀) + 2 ≤ m_box)
    {T : Finset K[X]} (hTsub : T ⊆ tdualLargePrimesK h c F₀ F₀' j₀)
    (hTge : (m_box + 1) / 2 ≤ ∑ P ∈ T, P.natDegree) (hTlt : (∑ P ∈ T, P.natDegree) < m_box)
    (hT1 : 1 ≤ ∑ P ∈ T, P.natDegree)
    (hrest_cap : ∀ P ∈ tdualLargePrimesK h c F₀ F₀' j₀ \ T, P.natDegree + j₀ ≤ m_box) :
    TDualAdmissibleSplitK h c F₀ F₀' m_box j₀ :=
  let R := tdualSmallBadModK h c F₀ F₀' j₀
  let Ps := (tdualLargePrimesK h c F₀ F₀' j₀ \ T).toList
  let Bs := greedyBinPackK (m_box - j₀) Ps
  let Qstar := ∏ P ∈ T, P
  have hRp := tdualSmallBadModK_props h hc hG_ne hsqf hsm
  have hLpr : ∀ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hLmon : ∀ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hPsmem : ∀ P ∈ Ps, P ∈ tdualLargePrimesK h c F₀ F₀' j₀ \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hLpr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hLmon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hLmon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hLmon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hLmon P (hTsub hP), hLpr P (hTsub hP)⟩)
  have hQsqf : Squarefree Qstar :=
    squarefree_of_monic_prod_primes_K T (fun P hP => hLmon P (hTsub hP)) (fun P hP => hLpr P (hTsub hP))
  have hQR : IsCoprime Qstar R := IsCoprime.prod_left (fun P hP => hRp.2.2.2.2.2 P (hTsub hP))
  have hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar :=
    greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hLmon Q (hTsub hQ)) (hPs_pr P hP) (hLpr Q (hTsub hQ)) hd))))
  { R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRp.1,
    hXR := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) hRp.2.2.1,
    hRdeg := by have hRd : R.natDegree ≤ (tdualBaseBadModK h F₀ F₀').natDegree + 2 * L * hstar + 2 * L * D₀ := hRp.2.1; omega,
    hbadR := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hRp.2.2.1,
    hcrossR := dvd_trans (dvd_mul_left _ _) hRp.2.2.1,
    hsqfR0 := hRp.2.2.2.1,
    hsqfR1 := hRp.2.2.2.2.1,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hRp.2.2.2.2.2 P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := hBsQ,
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by
        have := hrest_cap P (hPsmem P hP); omega) B hB
      have hj : j₀ ≤ m_box := by
        by_cases hemp : tdualLargePrimesK h c F₀ F₀' j₀ \ T = ∅
        · have : Ps = [] := by simp [Ps, hemp]
          simp [Bs, this, greedyBinPackK] at hB
        · obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr hemp; have := hrest_cap P hP; omega
      omega,
    hQmon := hQmon, hQsqf := hQsqf, hQR := hQR,
    hQdeg_ge := by rw [hQdeg]; exact hTge,
    hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2.1,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2.1,
    hcover0 := fun u hu P hP => by
      by_cases h1 : P.natDegree ≤ j₀
      · left
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨(false, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · by_cases h2 : P ∣ tdualBaseBadModK h F₀ F₀'
        · left; exact dvd_trans h2 hRp.2.2.1
        · have hPl : P ∈ tdualLargePrimesK h c F₀ F₀' j₀ :=
            Finset.mem_biUnion.mpr ⟨(false, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩,
              Finset.mem_filter.mpr ⟨hP, by omega, h2⟩⟩
          by_cases hPT : P ∈ T
          · right; right; exact Finset.dvd_prod_of_mem _ hPT
          · right; left; rw [greedyBinPackK_prod]
            exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩))
    hcover1 := fun u hu P hP => by
      by_cases h1 : P.natDegree ≤ j₀
      · left
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨(true, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩,
            Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · by_cases h2 : P ∣ tdualBaseBadModK h F₀ F₀'
        · left; exact dvd_trans h2 hRp.2.2.1
        · have hPl : P ∈ tdualLargePrimesK h c F₀ F₀' j₀ :=
            Finset.mem_biUnion.mpr ⟨(true, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩,
              Finset.mem_filter.mpr ⟨hP, by omega, h2⟩⟩
          by_cases hPT : P ∈ T
          · right; right; exact Finset.dvd_prod_of_mem _ hPT
          · right; left; rw [greedyBinPackK_prod]
            exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩))
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hBpm : Bs.prod.Monic := by
        rw [greedyBinPackK_prod]
        have aux : ∀ l : List K[X], (∀ Q ∈ l, Q.Monic) → l.prod.Monic := fun l => by
          induction l with
          | nil => intro _; exact Polynomial.monic_one
          | cons Q rest ih => intro hm; exact (hm Q List.mem_cons_self).mul (ih (fun R hR => hm R (List.mem_cons_of_mem Q hR)))
        exact aux Ps hPs_mon
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      have hPl : P ∈ tdualLargePrimesK h c F₀ F₀' j₀ := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPackK_prod] at hB
          have aux : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨R, hR, hPR⟩ := ih h2; exact ⟨R, List.mem_cons_of_mem Q hR, hPR⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [monic_prime_dvd_prime_eq hPmon (hPs_mon Q hQps) hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod_29d hPpr hQ
          rw [monic_prime_dvd_prime_eq hPmon (hLmon Q (hTsub hQT)) hPpr (hLpr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hPl
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (Finset.mem_filter.mp hPm).1
      cases hs : su.1
      · rw [hs] at hPsf; exact ⟨su.2, hu, Or.inl hPsf⟩
      · rw [hs] at hPsf; exact ⟨su.2, hu, Or.inr hPsf⟩ }

private theorem tdualLargePrimesK_sum_le {L d_max j₀ : ℕ} (h : Fin L → K[X]) {c : K}
    {F₀ F₀' : K[X]}
    (hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u).Monic ∧
      (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u).natDegree ≤ d_max) :
    (∑ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.natDegree) ≤ 2 * L * d_max := by
  set SU := (Finset.univ : Finset Bool) ×ˢ uShiftsK h
  have hSU_card : SU.card ≤ 2 * L := by
    dsimp only [SU]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (uShiftsK_card_le h)
  calc (∑ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.natDegree)
      ≤ ∑ su ∈ SU, ∑ P ∈ (irredSuppK (sqfreePartK (Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2))).filter
          (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ tdualBaseBadModK h F₀ F₀')), P.natDegree :=
        sum_biUnion_nat_le_29d SU _ Polynomial.natDegree
    _ ≤ ∑ _su ∈ SU, d_max := Finset.sum_le_sum (fun su hsu => by
        have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
        set G := Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2
        set Ssf := irredSuppK (sqfreePartK G)
        calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (sqfreePartK G).natDegree := by
              rw [sqfreePartK_eq_prod_irredSuppK,
                Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
          _ ≤ G.natDegree := Polynomial.natDegree_le_of_dvd
              ⟨sqfullPartK G, monic_eq_sqfreePartK_mul_sqfullPartK (hG_mon su.1 su.2 hu).1⟩
              (hG_mon su.1 su.2 hu).1.ne_zero
          _ ≤ d_max := (hG_mon su.1 su.2 hu).2)
    _ = SU.card * d_max := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * L * d_max := Nat.mul_le_mul_right d_max hSU_card

private theorem tdualLargePrimesK_sum_ge_of_one_fibre {L d_min mBox j₀ hstar D₀ : ℕ}
    (hL : 1 ≤ L) (h : Fin L → K[X]) {c : K} {F₀ F₀' : K[X]}
    (hG_mon : ∀ u ∈ uShiftsK h,
      (Polynomial.C c⁻¹ * (F₀ + u)).Monic ∧ d_min ≤ (Polynomial.C c⁻¹ * (F₀ + u)).natDegree)
    (hsqf : ∀ u ∈ uShiftsK h, (sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u))).natDegree ≤ hstar)
    (hsm : ∀ u ∈ uShiftsK h, (j0SmoothSqfK j₀ (Polynomial.C c⁻¹ * (F₀ + u))).natDegree ≤ D₀)
    (hR_le : (tdualBaseBadModK h F₀ F₀').natDegree + hstar + D₀ + (mBox + 1) / 2 ≤ d_min) :
    (mBox + 1) / 2 ≤ ∑ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.natDegree := by
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (uShiftsK_card_pos hL h)
  set G := Polynomial.C c⁻¹ * (F₀ + u₀)
  set Ssf := irredSuppK (sqfreePartK G)
  set S₁ := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ tdualBaseBadModK h F₀ F₀'))
  have htot : G.natDegree = (sqfullPartK G).natDegree + ∑ P ∈ Ssf, P.natDegree := by
    have h1 : G = sqfreePartK G * sqfullPartK G := monic_eq_sqfreePartK_mul_sqfullPartK (hG_mon u₀ hu₀).1
    have h2 : G.natDegree = (sqfreePartK G).natDegree + (sqfullPartK G).natDegree := by
      conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
    have h3 : (sqfreePartK G).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      rw [sqfreePartK_eq_prod_irredSuppK]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
    omega
  have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'), P.natDegree) ≤
      (tdualBaseBadModK h F₀ F₀').natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
      (S := Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'))
      (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (tdualBaseBadModK h F₀ F₀')).mpr (fun _ hP => (Finset.mem_filter.mp hP).2))
      (tdualBaseBadModK_monic h F₀ F₀').ne_zero
    rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
  have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) ≤ D₀ := by
    have hdeg : (j0SmoothSqfK j₀ G).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
      unfold j0SmoothSqfK
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    rw [← hdeg]; exact hsm u₀ hu₀
  have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪
      Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀') := fun P hP => by
    by_cases h1 : P.natDegree ≤ j₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
    · by_cases h2 : P ∣ tdualBaseBadModK h F₀ F₀'
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
  have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'), P.natDegree) := by
    have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
    have h2 := Finset.sum_union_inter (s₁ := S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀))
      (s₂ := Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀')) (f := Polynomial.natDegree)
    have h3 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₀))
      (f := Polynomial.natDegree)
    omega
  have hS1_sub : S₁ ⊆ tdualLargePrimesK h c F₀ F₀' j₀ := fun P hP =>
    Finset.mem_biUnion.mpr ⟨(false, u₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu₀⟩, hP⟩
  have hS1_le := Finset.sum_le_sum_of_subset hS1_sub (f := Polynomial.natDegree)
  have hsqG : (sqfullPartK G).natDegree ≤ hstar := hsqf u₀ hu₀
  have hGd : d_min ≤ G.natDegree := (hG_mon u₀ hu₀).2
  omega

/-! ## §2. Step-2 Good-Pair T-Dual Bounds & Gram `L²` Bounds (`O(1 / m^4)`) -/

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_le_one_29d {L : ℕ} (f : Fin L → K[X]) :
    |∏ i : Fin L, muK (f i)| ≤ 1 := by
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (f a)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f a)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact hgen Finset.univ

private theorem abs_gramInnerEvenK_div_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ) (F₀ F₀' : K[X]) :
    |(gramInnerEvenK h m F₀ F₀' : ℝ)| / (qK K : ℝ) ^ m ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [div_le_one (by positivity), ← Int.cast_abs]
  have h1 : |gramInnerEvenK h m F₀ F₀'| ≤ (qK K : ℤ) ^ m := by
    unfold gramInnerEvenK
    calc _ ≤ ∑ _F₁ : Polynomial.degreeLT K m, (1 : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
            rw [abs_mul]
            have ha := abs_prod_muK_le_one_29d (fun j => F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
            have hb := abs_prod_muK_le_one_29d (fun j => F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
            nlinarith [abs_nonneg (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)),
              abs_nonneg (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j))]))
      _ = (qK K : ℤ) ^ m := by simp [card_degreeLTK]
  exact_mod_cast h1

private theorem abs_gramInnerOddK_div_le_one {L : ℕ} (h : Fin L → K[X]) (m : ℕ) (F₀ F₀' : K[X]) :
    |(gramInnerOddK h m F₀ F₀' : ℝ)| / (qK K : ℝ) ^ m ≤ 1 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [div_le_one (by positivity), ← Int.cast_abs]
  have h1 : |gramInnerOddK h m F₀ F₀'| ≤ (qK K : ℤ) ^ m := by
    unfold gramInnerOddK
    calc _ ≤ ∑ _F₁ : MonicDegK K m, (1 : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
            rw [abs_mul]
            have ha := abs_prod_muK_le_one_29d (fun j => F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
            have hb := abs_prod_muK_le_one_29d (fun j => F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
            nlinarith [abs_nonneg (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)),
              abs_nonneg (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j))]))
      _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
  exact_mod_cast h1

/-- **Even-degree good-pair Gram inner-sum bound (`O(1 / m^4)`)**:
for good columns `F₀, F₀' ∈ MonicDegK K m` without bad cross-GCD,
`|gramInnerEvenK h m F₀ F₀'| / q^m ≤ vdcPowConst (4 * L) L (2 * L) / m^4`. -/
theorem good_pair_gramInnerEvenK_le_pow {L E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hmH : shiftMaxDegK h < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {F₀ F₀' : MonicDegK K m}
    (hgood0 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1) :
    |(gramInnerEvenK h m F₀.1 F₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadColEvenK isBadPolyBandsK at hgood0 hgood1; push Not at hgood0 hgood1
  have hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).Monic ∧ (condPolyK F₀.1 F₀'.1 side u).natDegree = m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree < m := lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).1 hmH
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by rw [F₀.2.2]; exact hud)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀.2.1.leadingCoeff],
        by change (F₀.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀.2.2]⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by rw [F₀'.2.2]; exact hud)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀'.2.1.leadingCoeff],
        by change (F₀'.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀'.2.2]⟩
  have hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀.1 F₀'.1 side u ≠ 0 :=
    fun side u hu => (hG_mon side u hu).1.ne_zero
  have hcross_deg : (crossGcdPolyK h F₀.1 F₀'.1).natDegree ≤ L ^ 2 * D_cr :=
    crossGcdPolyK_natDegree_le_of_not_bad (fun u hu => ⟨hG_ne false u hu, hG_ne true u hu⟩) hcross
  have hbase_deg : (tdualBaseBadModK h F₀.1 F₀'.1).natDegree ≤
      1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr :=
    (tdualBaseBadModK_natDegree_le h F₀.1 F₀'.1).trans (by omega)
  have hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C (1 : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ hstar := by
    intro side u hu; rw [inv_one, map_one, one_mul]
    cases side
    · exact (hgood0 u hu).1
    · exact (hgood1 u hu).1
  have hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₂ (Polynomial.C (1 : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ D₀ := by
    intro side u hu; rw [inv_one, map_one, one_mul]
    cases side
    · exact (hgood0 u hu).2.1
    · exact (hgood1 u hu).2.1
  set S_lp := tdualLargePrimesK h 1 F₀.1 F₀'.1 j₂
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [inv_one, map_one, one_mul] at hPsf
    rw [← (hG_mon su.1 su.2 hu).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hG_mon su.1 su.2 hu).1.ne_zero).mp hPsf).2.2
      (hG_mon su.1 su.2 hu).1.ne_zero
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m - 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [inv_one, map_one, one_mul] at hPsf
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0 su.2 hu).2.2.1 P hPsf h1; omega
      · rw [hs] at hPsf; have := (hgood1 su.2 hu).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m - 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m - 1 + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [inv_one, map_one, one_mul] at hPsf
      have h2' : P.natDegree ≤ m / 2 := by omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0 su.2 hu).2.2.2 P hPsf h1; omega
      · rw [hs] at hPsf; have := (hgood1 su.2 hu).2.2.2 P hPsf h1; omega
  have hS_sum_ge : (m - 1 + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    tdualLargePrimesK_sum_ge_of_one_fibre (d_min := m) hL h
      (fun u hu => by
        rw [inv_one, map_one, one_mul]
        have hm' := hG_mon false u hu
        change (F₀.1 + u).Monic ∧ (F₀.1 + u).natDegree = m at hm'
        exact ⟨hm'.1, le_of_eq hm'.2.symm⟩)
      (fun u hu => hsqf false u hu) (fun u hu => hsm false u hu) (by
        have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
        have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega)
        omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m - 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ m - 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildTDualSplitOfTargetK h one_ne_zero hG_ne hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le (d_max := m) h (fun side u hu => by
      rw [inv_one, map_one, one_mul]; exact ⟨(hG_mon side u hu).1, le_of_eq (hG_mon side u hu).2⟩)
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := m - 1) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by omega) hS_mon hS_sum_le hTge (by
        have hsub : m - (m - 1) + j₂ = 1 + j₂ := by omega
        rw [hsub]; exact by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (m - 1 - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ 2 * L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ 2 * L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRgap : (m - 1) / 16 ≤ (m - 1) - 2 * S.R.natDegree := by
    have hRp := (tdualSmallBadModK_props h one_ne_zero hG_ne hsqf hsm).2.1
    change (m - 1) / 16 ≤ (m - 1) - 2 * (tdualSmallBadModK h 1 F₀.1 F₀'.1 j₂).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-(((m - 1) - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ (m - 1) - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ m - 1 ∧ (m - 1) / 6 - 1 ≤ (m - 1) - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16, hqmb16⟩
  exact (gramInnerEvenK_avg_le_splitVdCRhs_K hinj (by omega) hmH S).trans
    (tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) S ht_le
      (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
      hsumB hωm hqj2 hRterm hbr)

/-- **Odd-degree good-pair Gram inner-sum bound (`O(1 / m^4)`)**:
for good columns `F₀, F₀' ∈ degreeLT K (m + 1)` with common leading coeff `c : Kˣ` and no bad cross-GCD,
`|gramInnerOddK h m F₀ F₀'| / q^m ≤ vdcPowConst (4 * L) L (2 * L) / m^4`. -/
theorem good_pair_gramInnerOddK_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : shiftMaxDegK h + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤
      (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (c : Kˣ) {F₀ F₀' : Polynomial.degreeLT K (m + 1)}
    (hF0_lc : F₀.1.leadingCoeff = (c : K)) (hF0'_lc : F₀'.1.leadingCoeff = (c : K))
    (hgood0 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1) :
    |(gramInnerOddK h m F₀.1 F₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadColOddK isBadPolyBandsK at hgood0 hgood1; push Not at hgood0 hgood1
  obtain ⟨⟨hF0_ne, hF0_deg⟩, hgood0_u⟩ := hgood0
  obtain ⟨⟨hF0'_ne, hF0'_deg⟩, hgood1_u⟩ := hgood1
  have hF0_le : F₀.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀.2 hF0_ne; omega
  have hF0'_le : F₀'.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀'.2 hF0'_ne; omega
  set mBox := m - 2 * κ₀
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).leadingCoeff = (c : K) ∧
      m + 1 - κ₀ ≤ (condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h j).1
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = _; rw [hp.1, hF0_lc],
        by change m + 1 - κ₀ ≤ (F₀.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = _; rw [hp.1, hF0'_lc],
        by change m + 1 - κ₀ ≤ (F₀'.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀'.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
  have hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀.1 F₀'.1 side u ≠ 0 :=
    fun side u hu h0 => c.ne_zero (by rw [← (hG_props side u hu).1, h0, Polynomial.leadingCoeff_zero])
  have hCG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).Monic ∧
      m + 1 - κ₀ ≤ (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := fun side u hu =>
    ⟨monic_C_inv_mul_of_leadingCoeff c.ne_zero (hG_props side u hu).1,
     by rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; exact (hG_props side u hu).2.1,
     by rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; exact (hG_props side u hu).2.2⟩
  have hcross_deg : (crossGcdPolyK h F₀.1 F₀'.1).natDegree ≤ L ^ 2 * D_cr :=
    crossGcdPolyK_natDegree_le_of_not_bad (fun u hu => ⟨hG_ne false u hu, hG_ne true u hu⟩) hcross
  have hbase_deg : (tdualBaseBadModK h F₀.1 F₀'.1).natDegree ≤
      1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr :=
    (tdualBaseBadModK_natDegree_le h F₀.1 F₀'.1).trans (by omega)
  have hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ hstar := by
    intro side u hu; rw [sqfullPartK_C_mul (inv_ne_zero c.ne_zero)]
    cases side
    · exact (hgood0_u u hu).1
    · exact (hgood1_u u hu).1
  have hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₂ (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ D₀ := by
    intro side u hu; rw [j0SmoothSqfK_C_mul (inv_ne_zero c.ne_zero)]
    cases side
    · exact (hgood0_u u hu).2.1
    · exact (hgood1_u u hu).2.1
  set S_lp := tdualLargePrimesK h (c : K) F₀.1 F₀'.1 j₂
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact (Polynomial.natDegree_le_of_dvd
      ((mem_irredSuppK_iff (hCG_mon su.1 su.2 hu).1.ne_zero).mp hPsf).2.2
      (hCG_mon su.1 su.2 hu).1.ne_zero).trans (hCG_mon su.1 su.2 hu).2.2
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [irredSuppK_C_mul (inv_ne_zero c.ne_zero)] at hPsf
      have h1' : m - (2 * κ₀ + K_gap) ≤ P.natDegree := by dsimp only [mBox] at h1; omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0_u su.2 hu).2.2.1 P hPsf h1'; omega
      · rw [hs] at hPsf; have := (hgood1_u su.2 hu).2.2.1 P hPsf h1'; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [irredSuppK_C_mul (inv_ne_zero c.ne_zero)] at hPsf
      have h1' : (m - (2 * κ₀ + K_gap)) / 2 ≤ P.natDegree := by dsimp only [mBox] at h1; omega
      have h2' : P.natDegree ≤ (m + 1) / 2 := by dsimp only [mBox] at h2; omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0_u su.2 hu).2.2.2 P hPsf h1'; omega
      · rw [hs] at hPsf; have := (hgood1_u su.2 hu).2.2.2 P hPsf h1'; omega
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    tdualLargePrimesK_sum_ge_of_one_fibre (d_min := m + 1 - κ₀) hL h
      (fun u hu => ⟨(hCG_mon false u hu).1, (hCG_mon false u hu).2.1⟩)
      (fun u hu => hsqf false u hu) (fun u hu => hsm false u hu) (by
        have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
        have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega)
        dsimp only [mBox]; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by dsimp only [mBox]; omega) hS_deg_le hS_no_top
  let S := buildTDualSplitOfTargetK h c.ne_zero hG_ne hsqf hsm (by dsimp only [mBox]; omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le (d_max := m) h (fun side u hu =>
      ⟨(hCG_mon side u hu).1, (hCG_mon side u hu).2.2⟩)
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := mBox) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by dsimp only [mBox]; omega) hS_mon hS_sum_le hTge (by
        have hsub : m - mBox + j₂ = 2 * κ₀ + j₂ := by dsimp only [mBox]; omega
        rw [hsub]; exact by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (mBox - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ 2 * L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ 2 * L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRgap : mBox / 16 ≤ mBox - 2 * S.R.natDegree := by
    have hRp := (tdualSmallBadModK_props h c.ne_zero hG_ne hsqf hsm).2.1
    change mBox / 16 ≤ mBox - 2 * (tdualSmallBadModK h (c : K) F₀.1 F₀'.1 j₂).natDegree
    dsimp only [mBox] at *; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by dsimp only [mBox]; omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16, hqmb16⟩
  exact (gramInnerOddK_avg_le_splitVdCRhs_K hinj c.ne_zero hκ1 (by omega) hmH
      hF0_lc hF0'_lc hF0_deg hF0'_deg S).trans
    (tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) S ht_le
      (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
      hsumB hωm hqj2 hRterm hbr)

/-- **Even-degree Gram `L²` bound (`B_L2 ≤ C_even / m^4`)**. -/
theorem gram_l2_even_le_pow {L E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hmH : shiftMaxDegK h < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
    let S₀ : Finset (MonicDegK K m) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)
    let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
      fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set G₀ := S₀ \ E₀
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  rw [gram_l2_expand_eq S₁ G₀ M, hS₁card, hS₀card]
  have hinner_eq : ∀ F₀ F₀' : MonicDegK K m,
      (∑ F₁ ∈ S₁, (M F₁ F₀ : ℝ) * (M F₁ F₀' : ℝ)) = (gramInnerEvenK h m F₀.1 F₀'.1 : ℝ) := fun F₀ F₀' => by
    unfold gramInnerEvenK M; rw [Int.cast_sum]; refine Finset.sum_congr rfl (fun F₁ _ => by rw [Int.cast_mul])
  simp_rw [hinner_eq]
  rw [← Finset.sum_product']
  set Pbad := (G₀ ×ˢ G₀).filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  set Pgood := (G₀ ×ˢ G₀).filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  have hsplit_sum : (∑ p ∈ G₀ ×ˢ G₀, (gramInnerEvenK h m p.1.1 p.2.1 : ℝ)) =
      (∑ p ∈ Pbad, (gramInnerEvenK h m p.1.1 p.2.1 : ℝ)) +
      (∑ p ∈ Pgood, (gramInnerEvenK h m p.1.1 p.2.1 : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (G₀ ×ˢ G₀) _ _).symm
  rw [hsplit_sum, add_div]
  have hbad_le : (∑ p ∈ Pbad, (gramInnerEvenK h m p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (gramInnerEvenK h m p.1.1 p.2.1 : ℝ)) ≤
        (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ p ∈ Pbad, |(gramInnerEvenK h m p.1.1 p.2.1 : ℝ)| :=
            Finset.sum_le_sum (fun p _ => le_abs_self _)
        _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have := abs_gramInnerEvenK_div_le_one h m p.1.1 p.2.1
            rwa [div_le_one (by positivity)] at this)
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤
        2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
      calc (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2
          ≤ ((((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
              (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ)) /
              ((qK K : ℝ) ^ m) ^ 2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
        _ ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) :=
            card_badCrossGcd_even_le (fun j => lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).1 hmH)
    have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ hqDcr
        rw [_root_.zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
      calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1)
          = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
        _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
  have hgood_le : (∑ p ∈ Pgood, (gramInnerEvenK h m p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (gramInnerEvenK h m p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      have hg1 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have havg := good_pair_gramInnerEvenK_le_pow hinj hL hm49 hmH hK1 hjK hKm hE hR_sum hpack_fit
        hqj2 hqK hW16 hqmb16 hg1 hg2 hncr
      rw [div_le_iff₀ (by positivity)] at havg
      exact (le_abs_self _).trans havg
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ m) ^ 2 := by
      have h1 : Pgood.card ≤ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).card :=
        Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_monicDegK, ← sq] at h1
      exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
      unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2) * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 :=
        add_le_add hbad_le hgood_le
    _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by ring

private noncomputable def oddLeadingUnitK (m : ℕ) (F₀ : Polynomial.degreeLT K (m + 1)) : Kˣ :=
  if h0 : F₀.1 = 0 then 1 else Units.mk0 F₀.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr h0)

private theorem gram_l2_odd_slice_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : shiftMaxDegK h + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤
      (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (c : Kˣ) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let S₁ : Finset (MonicDegK K m) := Finset.univ
    let S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ (S₀ \ E₀).filter (fun y => oddLeadingUnitK m y = c), (M F₁ F₀ : ℝ)) ^ 2) /
      ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set Gc := (S₀ \ E₀).filter (fun y => oddLeadingUnitK m y = c)
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
    dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  rw [gram_l2_expand_eq S₁ Gc M, hS₁card, hS₀card]
  have hinner_eq : ∀ F₀ F₀' : Polynomial.degreeLT K (m + 1),
      (∑ F₁ ∈ S₁, (M F₁ F₀ : ℝ) * (M F₁ F₀' : ℝ)) = (gramInnerOddK h m F₀.1 F₀'.1 : ℝ) := fun F₀ F₀' => by
    unfold gramInnerOddK M; rw [Int.cast_sum]; refine Finset.sum_congr rfl (fun F₁ _ => by rw [Int.cast_mul])
  simp_rw [hinner_eq]
  rw [← Finset.sum_product']
  set Pbad := (Gc ×ˢ Gc).filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  set Pgood := (Gc ×ˢ Gc).filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  have hsplit_sum : (∑ p ∈ Gc ×ˢ Gc, (gramInnerOddK h m p.1.1 p.2.1 : ℝ)) =
      (∑ p ∈ Pbad, (gramInnerOddK h m p.1.1 p.2.1 : ℝ)) +
      (∑ p ∈ Pgood, (gramInnerOddK h m p.1.1 p.2.1 : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (Gc ×ˢ Gc) _ _).symm
  rw [hsplit_sum, add_div]
  have hgood_ne_shift : ∀ F₀ : Polynomial.degreeLT K (m + 1),
      ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1 → ∀ a : Fin L, F₀.1 + split0K (h a) ≠ 0 :=
    fun F₀ hg a => by
      unfold isBadColOddK at hg; push Not at hg
      have hdeg := hg.1.2
      have hu := (splitK_deg_le_shiftMaxDegK h a).1
      have hnd := (add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h a)) (by omega)).2
      intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; omega
  have hbad_le : (∑ p ∈ Pbad, (gramInnerOddK h m p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (gramInnerOddK h m p.1.1 p.2.1 : ℝ)) ≤
        (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ p ∈ Pbad, |(gramInnerOddK h m p.1.1 p.2.1 : ℝ)| :=
            Finset.sum_le_sum (fun p _ => le_abs_self _)
        _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have := abs_gramInnerOddK_div_le_one h m p.1.1 p.2.1
            rwa [div_le_one (by positivity)] at this)
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
        (fun p => (∀ a : Fin L, p.1.1 + split0K (h a) ≠ 0 ∧ p.2.1 + split0K (h a) ≠ 0) ∧
          HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := by
      intro p hp
      obtain ⟨hpm, hcr⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpm
      have hg1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a =>
        ⟨hgood_ne_shift p.1 hg1 a, hgood_ne_shift p.2 hg2 a⟩, hcr⟩
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
        2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
      calc (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2
          ≤ ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
              (fun p => (∀ a : Fin L, p.1.1 + split0K (h a) ≠ 0 ∧ p.2.1 + split0K (h a) ≠ 0) ∧
                HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ)) /
              ((qK K : ℝ) ^ (m + 1)) ^ 2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
        _ ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) :=
            card_badCrossGcd_odd_le (fun j => by have := (splitK_deg_le_shiftMaxDegK h j).1; omega)
    have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ hqDcr
        rw [_root_.zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
      calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1)
          = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
        _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
  have hgood_le : (∑ p ∈ Pgood, (gramInnerOddK h m p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (gramInnerOddK h m p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      obtain ⟨hp1G, hlc1⟩ := Finset.mem_filter.mp hp1
      obtain ⟨hp2G, hlc2⟩ := Finset.mem_filter.mp hp2
      have hg1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1G).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2G).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hne1 : p.1.1 ≠ 0 := by unfold isBadColOddK at hg1; push Not at hg1; exact hg1.1.1
      have hne2 : p.2.1 ≠ 0 := by unfold isBadColOddK at hg2; push Not at hg2; exact hg2.1.1
      have hlc1' : p.1.1.leadingCoeff = (c : K) := by
        have := congrArg Units.val hlc1
        simp only [oddLeadingUnitK, dite_eq_right hne1, Units.val_mk0] at this; exact this
      have hlc2' : p.2.1.leadingCoeff = (c : K) := by
        have := congrArg Units.val hlc2
        simp only [oddLeadingUnitK, dite_eq_right hne2, Units.val_mk0] at this; exact this
      have havg := good_pair_gramInnerOddK_le_pow hinj hL hκ1 hm_box48 hmH hK1 hjK hKm hE hR_sum
        hpack_fit hqj2 hqK hW16 hqmb16 c hlc1' hlc2' hg1 hg2 hncr
      rw [div_le_iff₀ (by positivity)] at havg
      exact (le_abs_self _).trans havg
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ (m + 1)) ^ 2 := by
      have h1 : Pgood.card ≤
          (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).card :=
        Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_degreeLTK, ← sq] at h1
      exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
      unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2) * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 :=
        add_le_add hbad_le hgood_le
    _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by ring

/-- **Odd-degree Gram `L²` bound (`B_L2 ≤ (q - 1)^2 * C_odd / m^4`)**, using
`Part29c1.leading_coeff_units_l2_cs_le` over `c : Kˣ`. -/
theorem gram_l2_odd_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : shiftMaxDegK h + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤
      (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let S₁ : Finset (MonicDegK K m) := Finset.univ
    let S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro S₁ S₀ E₀ M
  have hcs := leading_coeff_units_l2_cs_le (K := K) S₁ S₀ (S₀ \ E₀) (oddLeadingUnitK m) M
  have hslice : ∀ c : Kˣ,
      (∑ F₁ ∈ S₁, (∑ F₀ ∈ (S₀ \ E₀).filter (fun y => oddLeadingUnitK m y = c), (M F₁ F₀ : ℝ)) ^ 2) /
        ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := fun c =>
    gram_l2_odd_slice_le_pow hinj hL hκ1 hm_box48 hmH hK1 hjK hKm hE hR_sum hpack_fit
      hqj2 hqK hqDcr hW16 hqmb16 c
  calc _ ≤ ((qK K - 1 : ℕ) : ℝ) * ∑ c : Kˣ,
          (∑ F₁ ∈ S₁, (∑ F₀ ∈ (S₀ \ E₀).filter (fun y => oddLeadingUnitK m y = c), (M F₁ F₀ : ℝ)) ^ 2) /
            ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) := hcs
    _ ≤ ((qK K - 1 : ℕ) : ℝ) * ∑ _c : Kˣ,
          (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => hslice c)) (Nat.cast_nonneg _)
    _ = ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul]
        change ((qK K - 1 : ℕ) : ℝ) * (((qK K - 1 : ℕ) : ℝ) * _) = _; ring

/-! ## §3. Asymptotic Parameter Existence & `O((log m) / m)` Bad-Set Density Bounds -/

private theorem one_le_log_of_three_le {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hexp : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at this

private theorem log_le_four_rpow_quarter_29d {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
  rw [Real.log_rpow hx] at h1; linarith

private theorem exists_pow_le_exp_linear_29d (a : ℕ) {c : ℝ} (hc : 0 < c) :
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

private theorem ceil_E_log_inv_le {E m : ℕ} (hm : 1 ≤ m) :
    let j := Nat.ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    (qK K : ℝ) ^ (-(j : ℤ)) ≤ (m : ℝ) ^ (-(E : ℤ)) := by
  intro j
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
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

/-- Bundled large-`m` parameter package simultaneously supporting Step 1 (`A₁ = 3`), Step 2 (`A₂ = 4`),
and all four `O((log m) / m)` bad-set density bounds. -/
structure Exp2LargeMParams (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (m : ℕ) where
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
  hmH : 2 * κ₀ + 2 + shiftMaxDegK h ≤ m
  h2κ_le : 2 * κ₀ ≤ m / 2
  hK1_le : 2 * (2 * κ₀ + j₁) + 2 ≤ m
  hK2_le : 2 * (2 * κ₀ + j₂) + 2 ≤ m
  hR1 : badShiftDegMaxK h + L * hstar + L * D₀1 ≤ (m - 2 * κ₀) / 6
  hR2 : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * κ₀ + 2 * L * hstar + 2 * L * D₀2 ≤
    (m - 2 * κ₀) / 6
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

/-- **Asymptotic Parameter Existence (`exists_exp2_large_m_params`)**:
for every `L ≥ 1` and `h : Fin L → K[X]`, there exists `M₀ ≥ 100` such that every `m ≥ M₀`
admits a full `Exp2LargeMParams K h m`. -/
theorem exists_exp2_large_m_params {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → Nonempty (Exp2LargeMParams K h m) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  set E₁ := vdcExpThreshold (2 * L) 3
  set E₂ := vdcExpThreshold (4 * L) 4
  have hE1_pos : 1 ≤ E₁ := by unfold E₁ vdcExpThreshold; omega
  have hE2_pos : 1 ≤ E₂ := by unfold E₂ vdcExpThreshold; omega
  have hE1_le_E2 : E₁ ≤ E₂ := by
    unfold E₁ E₂ vdcExpThreshold
    have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨Mrk1, _, hrk1_spec⟩ := exists_rankin_regime0_threshold_K K E₁ L hE1_pos hL
  obtain ⟨Mrk2, _, hrk2_spec⟩ := exists_rankin_regime0_threshold_K K E₂ (2 * L) hE2_pos (by omega)
  obtain ⟨Mexp, _, hexp_spec⟩ := exists_pow_le_exp_linear_29d E₂ (c := Real.log (qK K : ℝ) / 36) (by positivity)
  set Clog : ℝ := 4 * ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1)
  have hClog_pos : 0 < Clog := by positivity
  set Ch : ℝ := 4 * (4 / Real.log (qK K : ℝ) + 2)
  set B_const : ℕ := max (badShiftDegMaxK h) (1 + (tdualBadShiftPolyK h).natDegree)
  set K_lin : ℝ := (48 * ((4 * L + 1 : ℕ) : ℝ) + 48 * ((L ^ 2 : ℕ) : ℝ) + 48 * ((2 * L : ℕ) : ℝ)) *
    (3 * Clog + Ch)
  set M_W : ℕ := Nat.ceil (((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16)
  set M_sq : ℕ := Nat.ceil (K_lin ^ 2)
  set M₀ : ℕ := max (200 + 4 * shiftMaxDegK h + 48 * B_const)
    (max Mrk1 (max Mrk2 (max Mexp (max M_W M_sq))))
  refine ⟨M₀, by omega, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm3 : 3 ≤ m := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le hm3
  have hlog_q4 : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_29d hm_pos
  have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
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
    have h1 : (κ₀ : ℝ) ≤ 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) = (4 / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj1_log : (j₁ : ℝ) ≤ ((E₁ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (j₁ : ℝ) ≤ (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₁ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj2_log : (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (j₂ : ℝ) ≤ (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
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
    dsimp only [hstar, Ch]; push_cast; nlinarith
  have hKlin_root : K_lin ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : K_lin ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show M_sq ≤ m by omega))
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq (by dsimp only [K_lin]; positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hm34 : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1)).trans_eq (Real.rpow_one _)
  have hbig_bound : 48 * ((((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) +
      ((L ^ 2 * κ₀ : ℕ) : ℝ) + ((2 * L * hstar : ℕ) : ℝ)) ≤ (m : ℝ) := by
    have h2κj : ((2 * κ₀ + j₂ : ℕ) : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hκ_r : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      have hCh_nn : 0 ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
      push_cast; linarith
    have hκ_r : (κ₀ : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      have hCh_nn : 0 ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hCl_nn : 0 ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith
    have hst_r : (hstar : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hCl_nn : 0 ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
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
  have hD01_le : 12 * (L * D₀1) ≤ m - 2 * κ₀ := by
    rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * L)
  have hD02_le : 12 * (2 * L * D₀2) ≤ m - 2 * κ₀ := by
    rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * (2 * L))
  have hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4 := by
    have h1 := ceil_E_log_inv_le (K := K) (E := 4) (m := m) (by omega)
    rwa [show ((4 : ℕ) : ℤ) = 4 from rfl, _root_.zpow_neg, zpow_ofNat, ← one_div] at h1
  have hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) :=
    ceil_E_log_inv_le (K := K) (E := E₁) (m := m) (by omega)
  have hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) :=
    ceil_E_log_inv_le (K := K) (E := E₂) (m := m) (by omega)
  have hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [neg_div, Real.rpow_neg hqpos.le, one_div]
    refine inv_anti₀ (pow_pos hm_pos 2) ?_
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
    have h1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ (4 * L + 1) * (2 * κ₀ + j₂) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hR1 : badShiftDegMaxK h + L * hstar + L * D₀1 ≤ (m - 2 * κ₀) / 6 := by
    have hB1 : badShiftDegMaxK h ≤ B_const := le_max_left _ _
    have hLh : L * hstar ≤ 2 * L * hstar := Nat.mul_le_mul_right hstar (by omega)
    omega
  have hR2 : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * κ₀ + 2 * L * hstar + 2 * L * D₀2 ≤
      (m - 2 * κ₀) / 6 := by
    have hB2 : 1 + (tdualBadShiftPolyK h).natDegree ≤ B_const := le_max_right _ _
    omega
  exact ⟨{
    κ₀ := κ₀, j₁ := j₁, j₂ := j₂, hstar := hstar, D₀1 := D₀1, D₀2 := D₀2,
    hκ1 := hκ1, hj1_1 := hj1_1, hj2_1 := hj2_1,
    hm49 := by omega, hm_box48 := by omega, hmH := by omega, h2κ_le := by omega,
    hK1_le := by omega, hK2_le := by omega,
    hR1 := hR1, hR2 := hR2, hpack1 := hpack1, hpack2 := by omega,
    hqκ := hqκ, hqj1 := hqj1, hqj2 := hqj2, hqhst := hqhst,
    hrk1 := hrk1_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hrk2 := hrk2_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hW16_1 := hW16_1, hW16_2 := hW16_2,
    hqmb16_1 := hqmb16_1, hqmb16_2 := hqmb16_2,
    hκ_log := hκ_log, hj1_log := hj1_log, hj2_log := hj2_log }⟩

/-- Explicit `O_{q,L}((log m) / m)` constant for all four bad-set densities. -/
private noncomputable def badDensityConstK (K : Type*) [Field K] [Fintype K] [CharP K 2] (L : ℕ) : ℝ :=
  let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  let Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  1 + (L : ℝ) * (Csqf + 1 + 10 * Cband)

private theorem badDensityConstK_pos (L : ℕ) : 0 < badDensityConstK K L := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  unfold badDensityConstK; dsimp only; positivity

/-- Uniform `O((log m) / m)` density bounds for all four bad sets under `Exp2LargeMParams`. -/
private theorem exp2_bad_densities_le {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : Exp2LargeMParams K h m) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let Cδ := badDensityConstK K L
    ((((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ (m + 1) ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) := by
    refine le_trans ?_ h1m_le
    exact one_div_le_one_div_of_le hm_pos (by nlinarith)
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) := by
    refine le_trans ?_ h1m_le
    exact one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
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
    have h1 := P.hκ_log; have h2 := P.hj2_log
    dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49; have hmH := P.hmH
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  -- Helper: (num : ℝ) / (den : ℝ) ≤ 4 * Cband * log m / m when num ≤ 2*κ+j+4 and m ≤ 4*den
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2)
        ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. isBadRowEvenK
    have hd := density_isBadRowEvenK (K := K) (h := h) (m := m) (κ₀ := P.κ₀) (j₁ := P.j₁)
      (K_gap := P.j₁) (hstar := P.hstar) (D₀ := P.D₀1) (by omega) (by omega) hE1 hα1_pos
    have htop := hband_div (2 * P.κ₀ + P.j₁ + 1) (m - (2 * P.κ₀ + P.j₁))
      (by push_cast; linarith) (by omega) (by omega)
    have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2)
      ((m - (2 * P.κ₀ + P.j₁)) / 2)
      (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
          have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by
            exact_mod_cast this
          linarith) (by omega) (by omega)
    have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := P.hqκ.trans h1m4_le
    have hrkt := P.hrk1.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ Real.log (m : ℝ) / (m : ℝ) + (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          linarith [hsqf_term, hrkt, htop, hmid]
      _ = Cδ * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [Cδ, badDensityConstK, Csqf, Cband]; ring
  · -- 2. isBadColEvenK
    have hd := density_isBadColEvenK (K := K) (h := h) (m := m) (j₂ := P.j₂) (K_gap := P.j₂)
      (hstar := P.hstar) (D₀ := P.D₀2) (by omega) (by omega) hα2_pos
    have htop := hband_div (P.j₂ + 2) (m - 1 - P.j₂)
      (by push_cast; linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
    have hmid := hband_div (m / 2 + 1 - (m - 1 - P.j₂) / 2) ((m - 1 - P.j₂) / 2)
      (by have : (m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
          have hR : ((m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by
            exact_mod_cast this
          linarith) (by omega) (by omega)
    have hrkt := P.hrk2.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          linarith [hsqf_term, hrkt, htop, hmid]
      _ = ((L : ℝ) * (Csqf + 1 + 10 * Cband)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [Cδ, badDensityConstK, Csqf, Cband]; linarith) (by positivity)) hm_pos.le
  · -- 3. isBadRowOddK
    have hd := density_isBadRowOddK (K := K) (h := h) (m := m) (j₁ := P.j₁) (K_gap := P.j₁)
      (hstar := P.hstar) (D₀ := P.D₀1) (by omega) (by omega) hα1_pos
    have htop := hband_div P.j₁ (m + 1 - P.j₁)
      (by linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
    have hmid := hband_div ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2) (((m + 1) - P.j₁) / 2)
      (by have : ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
          have hR : (((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by
            exact_mod_cast this
          linarith) (by omega) (by omega)
    have hrkt := P.hrk1.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          linarith [hsqf_term, hrkt, htop, hmid]
      _ = ((L : ℝ) * (Csqf + 1 + 10 * Cband)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [Cδ, badDensityConstK, Csqf, Cband]; linarith) (by positivity)) hm_pos.le
  · -- 4. isBadColOddK
    have hd := density_isBadColOddK (K := K) (h := h) (m := m) (κ₀ := P.κ₀) (j₂ := P.j₂)
      (K_gap := P.j₂) (hstar := P.hstar) (D₀ := P.D₀2) (by omega) (by omega) hE2 hα2_pos
    have htop := hband_div (2 * P.κ₀ + P.j₂ + 2) (m - (2 * P.κ₀ + P.j₂))
      (by push_cast; linarith) (by omega) (by omega)
    have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2)
      ((m - (2 * P.κ₀ + P.j₂)) / 2)
      (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
          have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by
            exact_mod_cast this
          linarith) (by omega) (by omega)
    have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := P.hqκ.trans h1m4_le
    have hrkt := P.hrk2.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ Real.log (m : ℝ) / (m : ℝ) + (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          linarith [hsqf_term, hrkt, htop, hmid]
      _ = Cδ * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [Cδ, badDensityConstK, Csqf, Cband]; ring

/-! ## §4. Even & Odd Quadrant Assembly & Headline Exponent-2 Theorems -/

/-- Even-degree exponent-2 full-space `L¹` fibre bound for all sufficiently large `m`. -/
theorem thm_exp2_even_large_m_Fq {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X])
    (hh : Function.Injective h) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      evenFullSpaceFibreL1K h m ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params (K := K) hL h
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := badDensityConstK K L
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := badDensityConstK_pos L
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by
    dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le (by omega)
  set S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
  set S₀ : Finset (MonicDegK K m) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
    fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hlhs_eq : evenFullSpaceFibreL1K h m =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold evenFullSpaceFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold evenFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_le_one_29d _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m ≤ C₁ / (m : ℝ) ^ 3 := fun F₁ hF₁ => by
      have hg : ¬ isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
        (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|evenFibreSumK h m F₁.1| : ℝ) := by
        unfold evenFibreSumK M; rw [Int.cast_sum]
      rw [heq]
      exact good_row_even_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL P.hκ1
        P.hm_box48 P.hmH P.hj1_1 le_rfl (by have := P.hK1_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
        P.hR1 P.hpack1 P.hqj1 P.hqj1 P.hW16_1 P.hqmb16_1 hg
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0, _, _⟩ := exp2_bad_densities_le hL P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 := by
    have hmb_le : (m - 2 * P.κ₀) / 16 ≤ (m - 1) / 16 := Nat.div_le_div_right (by have := P.hκ1; omega)
    have hqmb16' : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤
        (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) := by
      refine le_trans ?_ P.hqmb16_2
      rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hmb_le)
    exact gram_l2_even_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hm49 (by have := P.hmH; omega)
      P.hj2_1 le_rfl (by have := P.hK2_le; have := P.hκ1; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      (P.hR2.trans (Nat.div_le_div_right (by have := P.hκ1; omega)))
      ((Nat.mul_le_mul_left (4 * L + 1) (by have := P.hκ1; omega)).trans P.hpack2)
      P.hqj2 P.hqj2 P.hqκ P.hW16_2 hqmb16'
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
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-- Odd-degree exponent-2 full-space `L¹` fibre bound for all sufficiently large `m`. -/
theorem thm_exp2_odd_large_m_Fq {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X])
    (hh : Function.Injective h) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      oddFullSpaceFibreL1K h m ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params (K := K) hL h
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := badDensityConstK K L
  set CL2 : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L))
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := badDensityConstK_pos L
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by
    dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le (by omega)
  set S₁ : Finset (MonicDegK K m) := Finset.univ
  set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
    fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
    dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
  have hlhs_eq : oddFullSpaceFibreL1K h m =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold oddFullSpaceFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1))]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold oddFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_le_one_29d _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1) ≤ C₁ / (m : ℝ) ^ 3 :=
      fun F₁ hF₁ => by
        have hg : ¬ isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
          (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|oddFibreSumK h m F₁.1| : ℝ) := by
          unfold oddFibreSumK M; rw [Int.cast_sum]
        rw [heq]
        have hqmb16' : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤
            (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) := by
          refine le_trans ?_ P.hqmb16_1
          rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by omega)))
        exact good_row_odd_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
          (by have := P.hm49; omega) (by have := P.hmH; omega) P.hj1_1 le_rfl
          (by have := P.hK1_le; omega)
          (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
          ((Nat.add_le_add_right (Nat.add_le_add_right (badShiftPolyK_natDegree_le_max h) _) _).trans
            (P.hR1.trans (Nat.div_le_div_right (by omega))))
          ((Nat.mul_le_mul_left (2 * L + 1) (Nat.le_add_left P.j₁ (2 * P.κ₀))).trans P.hpack1)
          P.hqj1 P.hqj1 P.hW16_1 hqmb16' hg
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
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨_, _, hδ1, hδ0⟩ := exp2_bad_densities_le hL P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hm_box48
      (by have := P.hmH; omega) P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2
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
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-- **HEADLINE THEOREM 1 (Exponent-2 Full-Space `L¹` Fibre Chowla Bound over Every `𝔽_{2^r}[X]`)**:
For every finite field `K` of characteristic `2`, every `L ≥ 1`, and every injective tuple
`h : Fin L → K[X]`, there exists `C > 0` such that for all `n ≥ 2`,
`fullSpaceFibreL1K K h n ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_fibreL1_char2_chowla_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      fullSpaceFibreL1K K h n ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨Me, hMe, Ce, hCe_pos, hCe⟩ := thm_exp2_even_large_m_Fq (K := K) hL h hh
  obtain ⟨Mo, hMo, Co, hCo_pos, hCo⟩ := thm_exp2_odd_large_m_Fq (K := K) hL h hh
  set M₀ := max Me Mo
  set N₀ := 2 * M₀ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := 9 * (Ce + Co) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun n hn => ?_⟩
  by_cases hn_small : n < N₀
  · have hle1 : fullSpaceFibreL1K K h n ≤ 1 := by
      unfold fullSpaceFibreL1K; split_ifs
      · exact evenFullSpaceFibreL1K_le_one h (n / 2)
      · exact oddFullSpaceFibreL1K_le_one h (n / 2)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hn_small
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h1_le : 1 ≤ C_fin * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      have hsq_n : (n : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le 2
      have hsq_l : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
      dsimp only [C_fin]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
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
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ n))
    have hratio : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hn_pos 2)]
      have h1 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogm_nn hlog_le 2
      have h2 : (n : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
        have hn3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
        nlinarith
      calc (Real.log (m : ℝ)) ^ 2 * (n : ℝ) ^ 2
          ≤ (Real.log (n : ℝ)) ^ 2 * (9 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = 9 * (Real.log (n : ℝ)) ^ 2 * (m : ℝ) ^ 2 := by ring
    have hstep : fullSpaceFibreL1K K h n ≤ (Ce + Co) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
      unfold fullSpaceFibreL1K; split_ifs
      · exact (hCe m hm_ge_Me).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · exact (hCo m hm_ge_Mo).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc fullSpaceFibreL1K K h n
        ≤ (Ce + Co) * (9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = 9 * (Ce + Co) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity])
            (sq_nonneg _)) (sq_nonneg _)

/-- **HEADLINE THEOREM 2 (Exponent-2 Ordinary-Average Chowla Correlation over Every `𝔽_{2^r}[X]`)**:
For every finite field `K` of characteristic `2`, every `L ≥ 1`, and every injective tuple
`h : Fin L → K[X]`, there exists `C > 0` such that for all `n ≥ 2`,
`|fullSpaceCorrK K h n| ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_corr_char2_chowla_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |fullSpaceCorrK K h n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_fibreL1_char2_chowla_Fq (K := K) hL h hh
  exact ⟨C, hCpos, fun n hn =>
    (abs_fullSpaceCorrK_le_fullSpaceFibreL1K h (by omega)).trans (hC n hn)⟩

/-- **HEADLINE THEOREM 3 (Prime-Fibre `L¹` Average over Monic Irreducibles `I_m` in Every `𝔽_{2^r}[X]`)**:
For every finite field `K` of characteristic `2`, every `L ≥ 1`, and every injective tuple
`h : Fin L → K[X]`, there exists `C > 0` such that for all `m ≥ 2`,
`(∑ P ∈ monicIrredFinsetK K m, |oddFibreSumK h m P| / q^(m + 1)) / Iq K m ≤ C * (Real.log m) / m`. -/
theorem cor_prime_fibre_char2_chowla_Fq
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      (∑ P ∈ monicIrredFinsetK K m, |(oddFibreSumK h m P : ℝ)| / (qK K : ℝ) ^ (m + 1)) / (Iq K m : ℝ) ≤
        C * Real.log (m : ℝ) / (m : ℝ) := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params (K := K) hL h
  set Cδ : ℝ := badDensityConstK K L
  set CL2 : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L))
  have hCδ_pos : 0 < Cδ := badDensityConstK_pos L
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (M₀ : ℝ) / Real.log 2
  set C : ℝ := Cδ + Real.sqrt (2 * CL2) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun m hm2 => ?_⟩
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hIq_lb : qK K ^ m ≤ 2 * (m * Iq K m) := Iq_lower_bound (by omega)
  have hIq_pos_nat : 0 < Iq K m := by
    by_contra h0; push Not at h0
    have h0' : Iq K m = 0 := by omega
    rw [h0', mul_zero, mul_zero] at hIq_lb
    have := pow_pos (qK_pos (K := K)) m; omega
  have hIq_pos : (0 : ℝ) < (Iq K m : ℝ) := by exact_mod_cast hIq_pos_nat
  by_cases hm_small : m < M₀
  · have hle1 : (∑ P ∈ monicIrredFinsetK K m, |(oddFibreSumK h m P : ℝ)| / (qK K : ℝ) ^ (m + 1)) /
        (Iq K m : ℝ) ≤ 1 := by
      rw [div_le_one hIq_pos]
      calc _ ≤ ∑ _P ∈ monicIrredFinsetK K m, (1 : ℝ) :=
            Finset.sum_le_sum (fun P _ => abs_oddFibreSumK_div_le_one h m P)
        _ = (Iq K m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]; rfl
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hm_small
    have hlog_ge : Real.log 2 ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have h1_le : 1 ≤ C_fin * Real.log (m : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos, one_mul]
      dsimp only [C_fin]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul hm_le hlog_ge hlog2_pos.le (by positivity)
    have hCf_le : C_fin ≤ C := by dsimp only [C]; linarith [Real.sqrt_nonneg (2 * CL2)]
    exact hle1.trans (h1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCf_le (hlog2_pos.le.trans hlog_ge)) hm_pos.le))
  · push Not at hm_small
    obtain ⟨P⟩ := hP_ex m hm_small
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le (by omega)
    set S₁ : Finset (MonicDegK K m) := Finset.univ
    set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    set I_m := S₁.filter (fun F₁ => Irreducible F₁.1)
    set E₀ := S₀.filter (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => ∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
    have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
      dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
    have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
      dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
    have hIm_card_nat : I_m.card = Iq K m := by
      unfold Iq
      refine Finset.card_bij (fun F₁ _ => F₁.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro F₁ hF₁
        exact mem_monicIrredFinsetK.mpr ⟨F₁.2.1, F₁.2.2, (Finset.mem_filter.mp hF₁).2⟩
      · intro Q hQ
        obtain ⟨hQm, hQd, hQirr⟩ := mem_monicIrredFinsetK.mp hQ
        exact ⟨⟨Q, hQm, hQd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQirr⟩, rfl⟩
    have hIm_card : (I_m.card : ℝ) = (Iq K m : ℝ) := by exact_mod_cast hIm_card_nat
    have hIm_ne : I_m.Nonempty := Finset.card_pos.mp (hIm_card_nat ▸ hIq_pos_nat)
    have hS₀_ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
    have hlhs_eq : (∑ Q ∈ monicIrredFinsetK K m, |(oddFibreSumK h m Q : ℝ)| / (qK K : ℝ) ^ (m + 1)) /
        (Iq K m : ℝ) = (∑ F₁ ∈ I_m, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((I_m.card : ℝ) * (S₀.card : ℝ)) := by
      rw [← Finset.sum_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1)), hIm_card, hS₀card]
      congr 1
      symm
      refine Finset.sum_bij (fun F₁ _ => F₁.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ ?_
      · intro F₁ hF₁
        exact mem_monicIrredFinsetK.mpr ⟨F₁.2.1, F₁.2.2, (Finset.mem_filter.mp hF₁).2⟩
      · intro Q hQ
        obtain ⟨hQm, hQd, hQirr⟩ := mem_monicIrredFinsetK.mp hQ
        exact ⟨⟨Q, hQm, hQd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQirr⟩, rfl⟩
      · intro F₁ _
        unfold oddFibreSumK M; rw [Int.cast_sum]
    have hpf := prime_fibre_l1_le_of_l2 S₁ S₀ I_m E₀ (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hIm_ne hS₀_ne M (fun F₁ _ F₀ _ => abs_prod_muK_le_one_29d _)
    obtain ⟨_, _, _, hδ0⟩ := exp2_bad_densities_le hL P
    rw [← hS₀card] at hδ0
    have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
        CL2 / (m : ℝ) ^ 4 :=
      gram_l2_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hm_box48
        (by have := P.hmH; omega) P.hj2_1 le_rfl (by have := P.hK2_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
        P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2
    have hratio_S1 : (S₁.card : ℝ) / (I_m.card : ℝ) ≤ 2 * (m : ℝ) := by
      rw [hS₁card, hIm_card, div_le_iff₀ hIq_pos]
      have hR : (qK K : ℝ) ^ m ≤ 2 * ((m : ℝ) * (Iq K m : ℝ)) := by exact_mod_cast hIq_lb
      linarith
    have hsqrt_le : Real.sqrt (((S₁.card : ℝ) / (I_m.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
        Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) := by
      have hinner : ((S₁.card : ℝ) / (I_m.card : ℝ)) *
          ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
          (2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) ^ 2 := by
        have h1 := mul_le_mul hratio_S1 hB_L2
          (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
        refine h1.trans ?_
        rw [show (2 * (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) = (2 * CL2) * (1 / (m : ℝ) ^ 3) by
          field_simp [hm_pos.ne']]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_pow, div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        exact mul_le_mul (one_le_pow₀ (n := 2) hlog1)
          (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      calc _ ≤ Real.sqrt ((2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinner
        _ = Real.sqrt (2 * CL2) * (Real.log (m : ℝ) / (m : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) := by ring
    rw [hlhs_eq]
    calc _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) + Real.sqrt (2 * CL2) * Real.log (m : ℝ) / (m : ℝ) :=
          hpf.trans (add_le_add hδ0 hsqrt_le)
      _ = (Cδ + Real.sqrt (2 * CL2)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ C * Real.log (m : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (M₀ : ℝ) / Real.log 2 by positivity])
            (by positivity)) hm_pos.le

end GeneralChar2Field

/-! ## §5. Explicit `GaloisField 2 r` (`𝔽_{2^r}`, `r ≥ 1`) & `ZMod 2` (`𝔽₂`) Corollaries -/

section ConcreteFieldCorollaries

/-- Explicit exponent-2 `L¹` fibre Chowla corollary for `𝔽_{2^r} = GaloisField 2 r` (`r ≥ 1`). -/
theorem cor_exp2_fibreL1_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      fullSpaceFibreL1K (GaloisField 2 r) h n ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_fibreL1_char2_chowla_Fq (K := GaloisField 2 r) hL h hh

/-- Explicit exponent-2 ordinary-average Chowla correlation corollary for `𝔽_{2^r} = GaloisField 2 r` (`r ≥ 1`). -/
theorem cor_exp2_corr_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |fullSpaceCorrK (GaloisField 2 r) h n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact thm_exp2_corr_char2_chowla_Fq (K := GaloisField 2 r) hL h hh

/-- Explicit prime-fibre `L¹` average corollary for `𝔽_{2^r} = GaloisField 2 r` (`r ≥ 1`). -/
theorem cor_exp2_prime_fibre_GaloisField (r : ℕ) (hr : 1 ≤ r)
    {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (GaloisField 2 r)[X]) (hh : Function.Injective h) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      (∑ P ∈ monicIrredFinsetK (GaloisField 2 r) m,
        |(oddFibreSumK h m P : ℝ)| / (qK (GaloisField 2 r) : ℝ) ^ (m + 1)) /
          (Iq (GaloisField 2 r) m : ℝ) ≤
        C * Real.log (m : ℝ) / (m : ℝ) := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have _ : 1 ≤ r := hr
  exact cor_prime_fibre_char2_chowla_Fq (K := GaloisField 2 r) hL h hh

/-- Explicit exponent-2 `L¹` fibre Chowla corollary for `𝔽₂ = ZMod 2`. -/
theorem cor_exp2_fibreL1_F2 {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      fullSpaceFibreL1K (ZMod 2) h n ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_fibreL1_char2_chowla_Fq (K := ZMod 2) hL h hh

/-- Explicit exponent-2 ordinary-average Chowla correlation corollary for `𝔽₂ = ZMod 2`. -/
theorem cor_exp2_corr_F2 {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |fullSpaceCorrK (ZMod 2) h n| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
  thm_exp2_corr_char2_chowla_Fq (K := ZMod 2) hL h hh

/-- Explicit prime-fibre `L¹` average corollary for `𝔽₂ = ZMod 2`. -/
theorem cor_exp2_prime_fibre_F2 {L : ℕ} (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      (∑ P ∈ monicIrredFinsetK (ZMod 2) m,
        |(oddFibreSumK h m P : ℝ)| / (qK (ZMod 2) : ℝ) ^ (m + 1)) /
          (Iq (ZMod 2) m : ℝ) ≤
        C * Real.log (m : ℝ) / (m : ℝ) :=
  cor_prime_fibre_char2_chowla_Fq (K := ZMod 2) hL h hh

end ConcreteFieldCorollaries

end Char2Chowla.Part29d
