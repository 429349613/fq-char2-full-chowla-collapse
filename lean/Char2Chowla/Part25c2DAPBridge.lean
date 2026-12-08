/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c2AAPVdC
import Char2Chowla.Part25c2DAPRegime2
import Char2Chowla.Part24b2CSplitAndRegimes

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c2D2: AP Admissible Split, Multi-Fibre CRT/VdC Bridge & Numeric Bounds

1. `APAdmissibleSplit`, `apSplitVdCRhs`: AP-compatible coprime partition `(R, Bshared, Bs, Qstar)`.
2. `ap_coset_avg_le_vdc`: handles pole-present (`sum = 0` identically) and pole-free cases
   via `Part24b2C.multi_fibre_crt_split` + `Part25c2A.prop_ap_multifibre_vdc_core`.
3. `apSmallBadMod`, `apCopLargePrimes`, `apSharedLargePrimes`, `ap_buildSplitOfTarget`.
4. `apSplitVdCRhs_le_of_params`: numeric VdC bound matching `Part24b2CS.splitVdCRhs_le_of_params`.

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25c2D2

open Polynomial Finset
open Char2Chowla.Part17a
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25c1
open Char2Chowla.Part25c2ASub
open Char2Chowla.Part25c2A
open scoped Classical

private theorem isCoprime_of_dvd_left {a b c : (ZMod 2)[X]} (hab : a ∣ b) (hbc : IsCoprime b c) :
    IsCoprime a c := by
  obtain ⟨k, rfl⟩ := hab; exact hbc.of_mul_left_left

private theorem sum_union_nat_le {α : Type*} [DecidableEq α] (A B : Finset α) (f : α → ℕ) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f); omega

private theorem sum_biUnion_nat_le_local {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_nat_le _ _ _).trans (Nat.add_le_add_left ih _)

private theorem qfnRem_natDegree_le {Qfn : (ZMod 2)[X]} (hQfn : Qfn.Monic) (R : (ZMod 2)[X]) :
    (qfnRem Qfn R).natDegree ≤ Qfn.natDegree :=
  Polynomial.natDegree_le_of_dvd (qfnRem_dvd_self hQfn R) hQfn.ne_zero

/-! ## §1. `APAdmissibleSplit` & Coset VdC Bridge Inside `GAP α β Q_fn` -/

/-- AP-compatible admissible partition `(R, Bshared, Bs, Qstar)` for modulus `Q_fn`. -/
structure APAdmissibleSplit {L : ℕ} (h : Fin L → (ZMod 2)[X]) (Qfn F₁ : (ZMod 2)[X])
    (m_box j₀ : ℕ) where
  R : (ZMod 2)[X]
  Bshared : (ZMod 2)[X]
  Bs : List (ZMod 2)[X]
  Qstar : (ZMod 2)[X]
  hQfn : Qfn.Monic
  hQfn_le : Qfn.natDegree ≤ m_box
  hRm : R.Monic
  hRdeg : 2 * R.natDegree + Qfn.natDegree + 2 ≤ m_box
  hbadR : badShiftPoly h ∣ R
  hsqfR : ∀ v ∈ fibreShifts h, sqfullPart (F₁ + v) ∣ R
  hBsh_m : Bshared.Monic
  hBsh_dvd : Bshared ∣ Qfn
  hBsh_deg : Qfn.natDegree + j₀ ≤ m_box
  hBsh_R : IsCoprime Bshared R
  hBsh_large : ∀ P ∈ irredSupp Bshared, j₀ < P.natDegree
  hBs_mon : ∀ B ∈ Bs, B.Monic
  hBs_pw : Bs.Pairwise IsCoprime
  hBsR : ∀ B ∈ Bs, IsCoprime B R
  hBsQfn : ∀ B ∈ Bs, IsCoprime B Qfn
  hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar
  hBs_deg : ∀ B ∈ Bs, Qfn.natDegree + B.natDegree + j₀ ≤ m_box
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQR : IsCoprime Qstar R
  hQQfn : IsCoprime Qfn Qstar
  hQdeg_ge : m_box - Qfn.natDegree ≤ 2 * Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < m_box - Qfn.natDegree
  hQdeg1 : 1 ≤ Qstar.natDegree
  hQ_large : ∀ P ∈ irredSupp Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ irredSupp B, j₀ < P.natDegree
  hcover : ∀ v ∈ fibreShifts h, ∀ P ∈ irredSupp (sqfreePart (F₁ + v)),
    P ∣ R ∨ P ∣ (Bshared :: Bs).prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSupp ((Bshared :: Bs).prod * Qstar),
    ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v))

def APAdmissibleSplit.allB {L m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    (S : APAdmissibleSplit h Qfn F₁ m_box j₀) (r : Fin (S.Bs.length + 1)) : (ZMod 2)[X] :=
  (S.Bshared :: S.Bs)[r.1]'(by rw [List.length_cons]; exact r.2)

noncomputable def APAdmissibleSplit.allBmod {L m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    (S : APAdmissibleSplit h Qfn F₁ m_box j₀) (r : Fin (S.Bs.length + 1)) : (ZMod 2)[X] :=
  if hr : r.1 = 0 then Qfn else Qfn * S.Bs[r.1 - 1]'(by omega)

noncomputable def apSplitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    {m_box j₀ : ℕ} (S : APAdmissibleSplit h Qfn F₁ m_box j₀) : ℝ :=
  let mAP := m_box - Qfn.natDegree
  let t := S.Bs.length + 1
  let k := 3 * t + 1
  let ω := (irredSupp S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ irredSupp (S.allB r), ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(mAP : ℤ)))
  let diagT := (2 : ℝ) ^ (-(mAP - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (2 : ℝ) ^ (-(m_box - (S.allBmod r).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(mAP - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(mAP - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

private theorem apSplitVdCRhs_inner_nonneg {L m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    (S : APAdmissibleSplit h Qfn F₁ m_box j₀) :
    let mAP := m_box - Qfn.natDegree
    let t := S.Bs.length + 1
    let k := 3 * t + 1
    let ω := (irredSupp S.Qstar).card
    0 ≤ (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ r : Fin t, ∑ P ∈ irredSupp (S.allB r),
        ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(mAP : ℤ)))) +
      Real.sqrt ((2 : ℝ) ^ (-(mAP - S.Qstar.natDegree : ℤ)) +
        (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
        (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(mAP - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun r => (2 : ℝ) ^ (-(m_box - (S.allBmod r).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω *
          (2 : ℝ) ^ (-(mAP - S.Qstar.natDegree : ℤ))) := by
  intro mAP t k ω
  have h1 : 0 ≤ (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      ∑ r : Fin t, ∑ P ∈ irredSupp (S.allB r), ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(mAP : ℤ))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
  exact add_nonneg h1 (Real.sqrt_nonneg _)

theorem apSplitVdCRhs_nonneg {L m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    (S : APAdmissibleSplit h Qfn F₁ m_box j₀) : 0 ≤ apSplitVdCRhs S :=
  Real.rpow_nonneg (apSplitVdCRhs_inner_nonneg S) _

private theorem ap_coset_zero_of_pole {L m_box : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    (x₀ : (ZMod 2)[X] × (ZMod 2)[X]) {i₀ : Fin L} {P : (ZMod 2)[X]} (hPpr : Prime P)
    (hPQfn : P ∣ Qfn) (hPF1 : P ∣ (F₁ + Char2Chowla.Part5.split1 (h i₀)))
    (hPF0 : P ∣ (frobNormMap x₀ + Char2Chowla.Part5.split0 (h i₀)))
    (g : GAP ((m_box + 1) / 2) (m_box / 2) Qfn) :
    (∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap (x₀ + gboxVal g.1) ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  have hFg : frobNormMap (x₀ + gboxVal g.1) ^ 2 + Polynomial.X * F₁ ^ 2 + h i₀ =
      (frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀)) ^ 2 +
        Polynomial.X * (F₁ + Char2Chowla.Part5.split1 (h i₀)) ^ 2 := by
    have h1 : (frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀)) ^ 2 +
        Polynomial.X * (F₁ + Char2Chowla.Part5.split1 (h i₀)) ^ 2 =
        frobNormMap (x₀ + gboxVal g.1) ^ 2 + Polynomial.X * F₁ ^ 2 +
          (Char2Chowla.Part5.split0 (h i₀) ^ 2 + Polynomial.X * Char2Chowla.Part5.split1 (h i₀) ^ 2) := by
      rw [CharTwo.add_sq, CharTwo.add_sq]; ring
    rw [← Char2Chowla.Part5.frobenius_split_exists (h i₀)] at h1; exact h1.symm
  rw [hFg]
  have hP_f0 : P ∣ frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀) := by
    rw [frobNormMap_add, add_right_comm]; exact dvd_add hPF0 (dvd_trans hPQfn g.2)
  have hP2 : P ^ 2 ∣ (frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀)) ^ 2 +
      Polynomial.X * (F₁ + Char2Chowla.Part5.split1 (h i₀)) ^ 2 :=
    dvd_add (pow_dvd_pow_of_dvd hP_f0 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPF1 2) _)
  have hnsq : ¬ Squarefree ((frobNormMap (x₀ + gboxVal g.1) + Char2Chowla.Part5.split0 (h i₀)) ^ 2 +
      Polynomial.X * (F₁ + Char2Chowla.Part5.split1 (h i₀)) ^ 2) := fun hsq =>
    hPpr.not_isUnit (hsq P (by simpa [sq] using hP2))
  unfold Char2Chowla.Part5.muZMod2
  simp [UniqueFactorizationMonoid.moebius, hnsq]

/-- **AP Coset Sub-Box VdC Bridge**: for any `x₀`, either a shared prime `P ∣ Q_fn` hits a pole
making the entire sum over `GAP α β Q_fn` identically `0`, or `prop_ap_multifibre_vdc_core`
bounds the normalized sum by `apSplitVdCRhs S`! -/
theorem ap_coset_avg_le_vdc {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {Qfn F₁ : (ZMod 2)[X]} (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ g : GAP ((m_box + 1) / 2) (m_box / 2) Qfn, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap (x₀ + gboxVal g.1) + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcan (F₁ + v) u (x₀ + gboxVal g.1) *
          ∏ P ∈ irredSupp (sqfreePart (F₁ + v)), chiMultiP (F₁ + v) {u} P (x₀ + gboxVal g.1))
    (S : APAdmissibleSplit h Qfn F₁ m_box j₀) :
    |(∑ g : GAP ((m_box + 1) / 2) (m_box / 2) Qfn,
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap (x₀ + gboxVal g.1) ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ))| /
      (2 : ℝ) ^ (m_box - Qfn.natDegree) ≤ apSplitVdCRhs S := by
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  by_cases hpole : ∃ i : Fin L, ∃ P : (ZMod 2)[X], Prime P ∧ P ∣ Qfn ∧
      P ∣ (F₁ + Char2Chowla.Part5.split1 (h i)) ∧ P ∣ (frobNormMap x₀ + Char2Chowla.Part5.split0 (h i))
  · obtain ⟨i₀, P, hPpr, hPQfn, hPF1, hPF0⟩ := hpole
    simp [ap_coset_zero_of_pole x₀ hPpr hPQfn hPF1 hPF0, apSplitVdCRhs_nonneg S]
  · push Not at hpole
    set Sbox : Finset ((ZMod 2)[X] × (ZMod 2)[X]) := Finset.univ.image (fun g : GAP α β Qfn => x₀ + gboxVal g.1)
    have hsingle' : ∀ x ∈ Sbox, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
        Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
          εof v u * chiSingleHcan (F₁ + v) u x *
            ∏ P ∈ irredSupp (sqfreePart (F₁ + v)), chiMultiP (F₁ + v) {u} P x := by
      intro x hx; obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx; exact hsingle g
    have hall_mon : ∀ B ∈ (S.Bshared :: S.Bs), B.Monic := fun B hB =>
      (List.mem_cons.mp hB).elim (fun h => h ▸ S.hBsh_m) (S.hBs_mon B)
    have hall_pw : (S.Bshared :: S.Bs).Pairwise IsCoprime := List.pairwise_cons.mpr
      ⟨fun B hB => isCoprime_of_dvd_left S.hBsh_dvd (S.hBsQfn B hB).symm, S.hBs_pw⟩
    have hall_R : ∀ B ∈ (S.Bshared :: S.Bs), IsCoprime B S.R := fun B hB =>
      (List.mem_cons.mp hB).elim (fun h => h ▸ S.hBsh_R) (S.hBsR B)
    have hall_Q : ∀ B ∈ (S.Bshared :: S.Bs), IsCoprime B S.Qstar := fun B hB =>
      (List.mem_cons.mp hB).elim (fun h => h ▸ isCoprime_of_dvd_left S.hBsh_dvd S.hQQfn) (S.hBsQ B)
    obtain ⟨ε, fR, hε1, hfR1, hfR_per, hloc, hfac⟩ := multi_fibre_crt_split hinj hM_pos εof hε_abs
      hsingle' S.hbadR S.hsqfR hall_mon S.hQmon hall_pw hall_R S.hQR hall_Q S.hcover S.hsub
    let vOf : (ZMod 2)[X] → (ZMod 2)[X] := fun P =>
      if hex : ∃ v ∈ fibreShifts h, P ∈ irredSupp (sqfreePart (F₁ + v)) then Classical.choose hex else 0
    let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + vOf P
    let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (vOf P)
    have hBpm : (S.Bshared :: S.Bs).prod.Monic := by
      have aux : ∀ l : List (ZMod 2)[X], (∀ B ∈ l, B.Monic) → l.prod.Monic := fun l => by
        induction l with
        | nil => intro _; exact Polynomial.monic_one
        | cons B rest ih => intro hm; exact (hm B List.mem_cons_self).mul (ih (fun Q hQ => hm Q (List.mem_cons_of_mem B hQ)))
      exact aux (S.Bshared :: S.Bs) hall_mon
    let data : APFibreSplitData := {
      α := α, β := β, hbal := hbal, x₀ := x₀, Qfn := Qfn, hQfn := S.hQfn, hQfn_le := by rw [hαβ]; exact S.hQfn_le,
      L := L, t := S.Bs.length + 1, j₀ := j₀, R := S.R, B := S.allB, Bmod := S.allBmod, Qstar := S.Qstar,
      fR := fR, compM := Mof, compU := Uof,
      hRm := S.hRm, hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
      hRrem_le := by have hq := qfnRem_natDegree_le S.hQfn S.R; have := S.hRdeg; omega,
      hfR_abs := hfR1, hfR_inv := fun x t₁ t₂ => hfR_per x (S.R * t₁, S.R * t₂) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩,
      hBm := fun r => hall_mon _ (List.getElem_mem _),
      hBmod_m := fun r => by unfold APAdmissibleSplit.allBmod; split_ifs; exact S.hQfn; exact S.hQfn.mul (S.hBs_mon _ (List.getElem_mem _)),
      hQfn_Bmod := fun r => by unfold APAdmissibleSplit.allBmod; split_ifs; exact dvd_rfl; exact dvd_mul_right _ _,
      hB_Bmod := fun r => by
        unfold APAdmissibleSplit.allB APAdmissibleSplit.allBmod; rcases r with ⟨_ | k, hk⟩
        · simpa using S.hBsh_dvd
        · exact dvd_mul_left _ _,
      hBmod_deg := fun r => by
        unfold APAdmissibleSplit.allBmod; rw [hαβ]; split_ifs with hr
        · exact S.hBsh_deg
        · rw [Polynomial.natDegree_mul S.hQfn.ne_zero (S.hBs_mon _ (List.getElem_mem _)).ne_zero]
          exact S.hBs_deg _ (List.getElem_mem _),
      hcopBmodQ := fun r => by
        unfold APAdmissibleSplit.allBmod; split_ifs with hr
        · exact S.hQQfn
        · exact S.hQQfn.mul_left (S.hBsQ _ (List.getElem_mem _)),
      hQmon := S.hQmon, hQsqf := S.hQsqf, hcopQfnQ := S.hQQfn, hcopRQ := S.hQR.symm,
      hQdeg_ap := by rw [hαβ]; exact S.hQdeg_ge, hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
      hQ_good := fun P hP => by
        have hPr := prime_of_mem_irredSupp hP
        have hPmem : P ∈ irredSupp ((S.Bshared :: S.Bs).prod * S.Qstar) := Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (hBpm.mul S.hQmon).ne_zero).mp
            (dvd_mul_of_dvd_right ((dvd_iff_mult_pos hPr S.hQmon.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)) _)))
        obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem; exact ⟨h1, h2, S.hQ_large P hP, Finset.card_pos.mp h3, h4, h5⟩,
      hB_U := fun r P hP => by
        have hPr := prime_of_mem_irredSupp hP
        have hPmem : P ∈ irredSupp ((S.Bshared :: S.Bs).prod * S.Qstar) := Multiset.mem_toFinset.mpr
          (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (hBpm.mul S.hQmon).ne_zero).mp
            (dvd_mul_of_dvd_left (dvd_trans ((dvd_iff_mult_pos hPr (hall_mon _ (List.getElem_mem _)).ne_zero).mpr
              (mult_pos_of_mem_irredSupp hP)) (List.dvd_prod (List.getElem_mem _))) _)))
        exact (hloc P hPmem).2.2.2.1,
      hB_pole_free := fun r P hP => by
        have hPr := prime_of_mem_irredSupp hP
        rcases r with ⟨_ | k, hk⟩
        · right; intro u hu
          have hPmem : P ∈ irredSupp ((S.Bshared :: S.Bs).prod * S.Qstar) := Multiset.mem_toFinset.mpr
            (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr (hBpm.mul S.hQmon).ne_zero).mp
              (dvd_mul_of_dvd_left (dvd_trans ((dvd_iff_mult_pos hPr S.hBsh_m.ne_zero).mpr
                (mult_pos_of_mem_irredSupp hP)) (List.dvd_prod List.mem_cons_self)) _)))
          obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
          have hPQfn : P ∣ Qfn := dvd_trans ((dvd_iff_mult_pos hPr S.hBsh_m.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)) S.hBsh_dvd
          exact hpole i P hPr hPQfn ((Finset.mem_filter.mp hi_f).2.symm ▸ (hloc P hPmem).1)
        · left
          have hBk := S.hBs_mon _ (List.getElem_mem (show k < S.Bs.length by omega))
          have hPB : P ∣ S.Bs[k]'(by omega) := (dvd_iff_mult_pos hPr hBk.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
          exact (isCoprime_of_dvd_left hPB (S.hBsQfn _ (List.getElem_mem _))).symm }
    have hsum_eq : |(∑ g : GAP α β Qfn,
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap (x₀ + gboxVal g.1) ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ))| =
        |apSubBoxSum data| := by
      have hprod_fin : ∀ x, ((S.Bshared :: S.Bs).map (fun B => chiProd Mof Uof B x)).prod =
          ∏ r : Fin (S.Bs.length + 1), chiProd Mof Uof (S.allB r) x := fun x => by
        rw [List.map_cons, List.prod_cons, Fin.prod_univ_succ]; congr 1
        rw [← List.prod_ofFn]; congr 1
        refine List.ext_getElem (by simp) (fun i hi1 _ => by simp [APAdmissibleSplit.allB])
      have hraw : (∑ g : GAP α β Qfn,
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap (x₀ + gboxVal g.1) ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)) =
          (ε : ℝ) * apSubBoxSum data := by
        unfold apSubBoxSum; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun g _ => ?_)
        have hf := hfac (x₀ + gboxVal g.1) (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
        rw [hprod_fin] at hf; rw [hf]; push_cast; ring
      rw [hraw, abs_mul, show |(ε : ℝ)| = 1 by exact_mod_cast hε1, one_mul]
    have hvdc := prop_ap_multifibre_vdc_core data
    have hmAP : data.mAP = m_box - Qfn.natDegree := by unfold APFibreSplitData.mAP; rw [hαβ]
    have hmR0_ge : m_box - Qfn.natDegree - 2 * S.R.natDegree ≤ data.mR0 := by
      unfold APFibreSplitData.mR0; dsimp only [data]
      have hq := qfnRem_natDegree_le S.hQfn S.R; have := S.hRdeg; omega
    have hR0_le : (2 : ℝ) ^ (-(data.mR0 : ℤ)) ≤ (2 : ℝ) ^ (-(((m_box - Qfn.natDegree : ℕ) : ℤ) - 2 * (S.R.natDegree : ℤ))) :=
      zpow_le_zpow_right₀ (by norm_num) (by have := S.hRdeg; omega)
    have hvdc_rhs : data.apVdCRHS ≤ (apSplitVdCRhs S) ^ (2 ^ (3 * (S.Bs.length + 1) + 1)) := by
      unfold apSplitVdCRhs
      rw [← Real.rpow_natCast, ← Real.rpow_mul (apSplitVdCRhs_inner_nonneg S),
        one_div_mul_cancel (by positivity : ((2 ^ (3 * (S.Bs.length + 1) + 1) : ℕ) : ℝ) ≠ 0), Real.rpow_one]
      unfold APFibreSplitData.apVdCRHS APFibreSplitData.E_ind APFibreSplitData.omegaStar APFibreSplitData.kSteps
      have hmax_eq : data.maxBinInv = (Finset.univ : Finset (Fin (S.Bs.length + 1))).fold max (0 : ℝ)
          (fun r => (2 : ℝ) ^ (-(m_box - (S.allBmod r).natDegree : ℤ))) := by
        unfold APFibreSplitData.maxBinInv; dsimp only [data]; congr 1; ext r
        rw [show (α : ℤ) + (β : ℤ) = (m_box : ℤ) by exact_mod_cast hαβ]
      rw [hmax_eq]; simp only [hmAP]
      refine add_le_add le_rfl (Real.sqrt_le_sqrt (add_le_add (add_le_add le_rfl ?_) le_rfl))
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hR0_le) le_rfl) (by positivity)
    have hpow : (|apSubBoxSum data| / (2 : ℝ) ^ (m_box - Qfn.natDegree)) ^ (2 ^ (3 * (S.Bs.length + 1) + 1)) ≤
        (apSplitVdCRhs S) ^ (2 ^ (3 * (S.Bs.length + 1) + 1)) :=
      (show _ ≤ data.apVdCRHS by simpa [hmAP, APFibreSplitData.kSteps] using hvdc).trans hvdc_rhs
    rw [hsum_eq]; by_contra hgt; push Not at hgt
    have hlt := pow_lt_pow_left₀ hgt (apSplitVdCRhs_nonneg S) (pow_ne_zero (3 * (S.Bs.length + 1) + 1) (show (2 : ℕ) ≠ 0 by decide))
    linarith

/-! ## §2. AP Greedy Split Builder & Numeric VdC Bound -/

/-- `apSmallBadMod h S F₁ j₀`: includes `badShiftPoly h`, `S^2`, `sqfullPart` coprime to `S`, and `j₀`-smooth primes. -/
noncomputable def apSmallBadMod {L : ℕ} (h : Fin L → (ZMod 2)[X]) (S F₁ : (ZMod 2)[X]) (j₀ : ℕ) : (ZMod 2)[X] :=
  badShiftPoly h * S ^ 2 *
    (∏ v ∈ fibreShifts h, sqfullPart ((F₁ + v) /ₘ EuclideanDomain.gcd (F₁ + v) S)) *
    (∏ P ∈ (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀)), P)

theorem sqfullPart_dvd_S2_mul_quot {M S : (ZMod 2)[X]} (hM : M ≠ 0) (hSm : S.Monic) :
    sqfullPart M ∣ S ^ 2 * sqfullPart (M /ₘ EuclideanDomain.gcd M S) := by
  set g := EuclideanDomain.gcd M S
  have hg0 : g ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  set Q := M /ₘ g
  have hMQ : M = g * Q := by
    have hd := Polynomial.modByMonic_add_div M g
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero hg0)).mpr (EuclideanDomain.gcd_dvd_left M S), zero_add] at hd
    exact hd.symm
  have hQ0 : Q ≠ 0 := fun h0 => hM (by rw [hMQ, h0, mul_zero])
  have hsqQ0 := sqfullPart_ne_zero Q
  rw [sqfullPart_eq_prod_filter M]
  have hprod_dvd : ∀ s : Finset (ZMod 2)[X], (∀ P ∈ s, Prime P) →
      (∀ P ∈ s, P ^ mult M P ∣ S ^ 2 * sqfullPart Q) → (∏ P ∈ s, P ^ mult M P) ∣ S ^ 2 * sqfullPart Q := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert P t hPt ih =>
      intro hprs hall; rw [Finset.prod_insert hPt]
      have hPpr := hprs P (Finset.mem_insert_self _ _)
      have hcop : IsCoprime (P ^ mult M P) (∏ R ∈ t, R ^ mult M R) :=
        IsCoprime.prod_right (fun R hRt => (hPpr.irreducible.coprime_iff_not_dvd.mpr
          (fun hd => hPt (prime_dvd_prime_eq hPpr (hprs R (Finset.mem_insert_of_mem hRt)) hd ▸ hRt))).pow)
      exact hcop.mul_dvd (hall P (Finset.mem_insert_self _ _))
        (ih (fun R hR => hprs R (Finset.mem_insert_of_mem hR)) (fun R hR => hall R (Finset.mem_insert_of_mem hR)))
  refine hprod_dvd _ (fun P hP => prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1) (fun P hP => ?_)
  have hm := Finset.mem_filter.mp hP; have hPpr := prime_of_mem_irredSupp hm.1
  have hge2 : 2 ≤ mult M P := by have := mult_pos_of_mem_irredSupp hm.1; have := hm.2; omega
  rw [pow_dvd_iff_mult_le hPpr (mul_ne_zero (pow_ne_zero 2 hSm.ne_zero) hsqQ0),
    mult_mul (pow_ne_zero 2 hSm.ne_zero) hsqQ0,
    show mult (S ^ 2) P = 2 * mult S P by rw [sq, mult_mul hSm.ne_zero hSm.ne_zero]; ring]
  have hMQm : mult M P = mult g P + mult Q P := by rw [hMQ, mult_mul hg0 hQ0]
  have hgS : mult g P ≤ mult S P := (pow_dvd_iff_mult_le hPpr hSm.ne_zero _).mp
    (dvd_trans ((pow_dvd_iff_mult_le hPpr hg0 _).mpr le_rfl) (EuclideanDomain.gcd_dvd_right M S))
  by_cases hQ2 : 2 ≤ mult Q P
  · have hQsq : mult (sqfullPart Q) P = mult Q P := by
      have hQP : P ∈ (irredSupp Q).filter (fun R => mult Q R ≠ 1) :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult Q P; omega)), by omega⟩
      have hle1 := (pow_dvd_iff_mult_le hPpr hsqQ0 _).mp (by rw [sqfullPart_eq_prod_filter Q]; exact Finset.dvd_prod_of_mem _ hQP)
      have hle2 := (pow_dvd_iff_mult_le hPpr hQ0 _).mp (dvd_trans ((pow_dvd_iff_mult_le hPpr hsqQ0 _).mpr le_rfl)
        ⟨sqfreePart Q, (eq_sqfreePart_mul_sqfullPart hQ0).trans (mul_comm _ _)⟩)
      omega
    omega
  · omega

theorem apSmallBadMod_props {L j₀ hstar D₀ : ℕ} (h : Fin L → (ZMod 2)[X]) {S F₁ : (ZMod 2)[X]}
    (hSm : S.Monic) (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic)
    (hsqf : ∀ v ∈ fibreShifts h, (sqfullPart ((F₁ + v) /ₘ EuclideanDomain.gcd (F₁ + v) S)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShifts h, (j0SmoothSqf j₀ ((F₁ + v) /ₘ EuclideanDomain.gcd (F₁ + v) S)).natDegree ≤ D₀) :
    (apSmallBadMod h S F₁ j₀).Monic ∧
    (apSmallBadMod h S F₁ j₀).natDegree ≤ (badShiftPoly h).natDegree + 2 * S.natDegree + L * hstar + L * (D₀ + S.natDegree) := by
  have hUsm_pr : ∀ P ∈ (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀)), Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  refine ⟨(((badShiftPoly_monic h).mul (hSm.pow 2)).mul
    (Polynomial.monic_prod_of_monic _ _ (fun _ _ => monic_of_ne_zero (sqfullPart_ne_zero _)))).mul
    (Polynomial.monic_prod_of_monic _ _ (fun P hP => monic_of_ne_zero (hUsm_pr P hP).ne_zero)), ?_⟩
  have h1 : (∏ v ∈ fibreShifts h, sqfullPart ((F₁ + v) /ₘ EuclideanDomain.gcd (F₁ + v) S)).natDegree ≤ L * hstar := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_of_ne_zero (sqfullPart_ne_zero _))]
    calc _ ≤ ∑ _v ∈ fibreShifts h, hstar := Finset.sum_le_sum (fun v hv => hsqf v hv)
      _ = (fibreShifts h).card * hstar := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
  have h2 : (∏ P ∈ (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀)), P).natDegree ≤ L * (D₀ + S.natDegree) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => monic_of_ne_zero (hUsm_pr P hP).ne_zero)]
    calc _ ≤ ∑ v ∈ fibreShifts h, ∑ P ∈ (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀), P.natDegree :=
          sum_biUnion_nat_le_local _ _ Polynomial.natDegree
      _ ≤ ∑ _v ∈ fibreShifts h, (D₀ + S.natDegree) := Finset.sum_le_sum (fun v hv => by
          set g := EuclideanDomain.gcd (F₁ + v) S
          have hg0 : g ≠ 0 := fun h0 => hSm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
          set Q := (F₁ + v) /ₘ g
          have hMQ : F₁ + v = g * Q := by
            have hd := Polynomial.modByMonic_add_div (F₁ + v) g
            rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_of_ne_zero hg0)).mpr (EuclideanDomain.gcd_dvd_left _ _), zero_add] at hd
            exact hd.symm
          have hQ0 : Q ≠ 0 := fun h0 => (hM_pos v hv).ne_zero (by rw [hMQ, h0, mul_zero])
          have hsub : (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀) ⊆
              (irredSupp (sqfreePart Q)).filter (fun P => P.natDegree ≤ j₀) ∪ irredSupp S := fun P hP => by
            have hm := Finset.mem_filter.mp hP; have hPr := prime_of_mem_irredSupp hm.1
            by_cases hPS : P ∣ S
            · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hSm.ne_zero).mp hPS)))
            · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mpr ?_, hm.2⟩)
              have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hm.1).2
              have hPg0 : mult g P = 0 := Multiset.count_eq_zero.mpr (fun hmem => hPS (dvd_trans ((dvd_iff_mult_pos hPr hg0).mpr (Multiset.count_pos.mpr hmem)) (EuclideanDomain.gcd_dvd_right _ _)))
              have hMQm : mult (F₁ + v) P = mult g P + mult Q P := by rw [hMQ, mult_mul hg0 hQ0]
              have hQ1 : mult Q P = 1 := by omega
              exact ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by change 0 < mult Q P; omega)), hQ1⟩
          have hSdeg : ∑ P ∈ irredSupp S, P.natDegree ≤ S.natDegree := by
            have hprod_dvd : (∏ P ∈ irredSupp S, P) ∣ S := by
              rw [prod_primes_dvd_iff _ (fun _ hP => prime_of_mem_irredSupp hP)]
              exact fun P hP => (dvd_iff_mult_pos (prime_of_mem_irredSupp hP) hSm.ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
            have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hSm.ne_zero
            rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_ne_zero (prime_of_mem_irredSupp hP).ne_zero)] at hle
          have hsm_deg : (j0SmoothSqf j₀ Q).natDegree = ∑ P ∈ (irredSupp (sqfreePart Q)).filter (fun P => P.natDegree ≤ j₀), P.natDegree :=
            Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_ne_zero (prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
          calc _ ≤ ∑ P ∈ (irredSupp (sqfreePart Q)).filter (fun P => P.natDegree ≤ j₀) ∪ irredSupp S, P.natDegree := Finset.sum_le_sum_of_subset hsub
            _ ≤ (∑ P ∈ (irredSupp (sqfreePart Q)).filter (fun P => P.natDegree ≤ j₀), P.natDegree) + ∑ P ∈ irredSupp S, P.natDegree := sum_union_nat_le _ _ _
            _ ≤ D₀ + S.natDegree := Nat.add_le_add (hsm_deg ▸ hsm v hv) hSdeg)
      _ = (fibreShifts h).card * (D₀ + S.natDegree) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * (D₀ + S.natDegree) := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
  have hS2d : (S ^ 2).natDegree = 2 * S.natDegree := Polynomial.natDegree_pow _ _
  unfold apSmallBadMod
  have ha := Polynomial.natDegree_mul_le (p := badShiftPoly h * S ^ 2 * ∏ v ∈ fibreShifts h, sqfullPart ((F₁ + v) /ₘ EuclideanDomain.gcd (F₁ + v) S))
    (q := ∏ P ∈ (fibreShifts h).biUnion (fun v => (irredSupp (sqfreePart (F₁ + v))).filter (fun P => P.natDegree ≤ j₀)), P)
  have hb := Polynomial.natDegree_mul_le (p := badShiftPoly h * S ^ 2)
    (q := ∏ v ∈ fibreShifts h, sqfullPart ((F₁ + v) /ₘ EuclideanDomain.gcd (F₁ + v) S))
  have hc := Polynomial.natDegree_mul_le (p := badShiftPoly h) (q := S ^ 2)
  omega

/-- Large `Q_fn`-coprime primes of `F₁ + v` (`v ∈ V`) outside `R = apSmallBadMod h S F₁ j₀`. -/
noncomputable def apCopLargePrimes {L : ℕ} (h : Fin L → (ZMod 2)[X]) (S Qfn F₁ : (ZMod 2)[X]) (j₀ : ℕ) :
    Finset (ZMod 2)[X] :=
  (largePrimes h F₁ j₀).filter (fun P => ¬ (P ∣ Qfn) ∧ ¬ (P ∣ apSmallBadMod h S F₁ j₀))

/-- Shared large primes `P ∣ Q_fn` of `F₁ + v` outside `R = apSmallBadMod h S F₁ j₀`. -/
noncomputable def apSharedLargePrimes {L : ℕ} (h : Fin L → (ZMod 2)[X]) (S Qfn F₁ : (ZMod 2)[X]) (j₀ : ℕ) :
    Finset (ZMod 2)[X] :=
  (largePrimes h F₁ j₀).filter (fun P => P ∣ Qfn ∧ ¬ (P ∣ apSmallBadMod h S F₁ j₀))

private theorem squarefree_prod_primes_local (s : Finset (ZMod 2)[X]) (hpr : ∀ P ∈ s, Prime P) :
    Squarefree (∏ P ∈ s, P) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hap := hpr a (Finset.mem_insert_self _ _); have hsp : ∀ P ∈ s, Prime P := fun P hP => hpr P (Finset.mem_insert_of_mem hP)
    have hs0 : (∏ P ∈ s, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun Q hQ => (hsp Q hQ).ne_zero)
    have hcop : IsCoprime a (∏ P ∈ s, P) := hap.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
      obtain ⟨Q, hQs, haQ⟩ := prime_dvd_finset_prod hap hd; exact ha (prime_dvd_prime_eq hap (hsp Q hQs) haQ ▸ hQs))
    intro x hx; by_contra hnu
    have hx0 : x ≠ 0 := fun h0 => mul_ne_zero hap.ne_zero hs0 (zero_dvd_iff.mp (by rwa [h0, zero_mul] at hx))
    obtain ⟨p, hpirr, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
    have hp := irreducible_iff_prime_zmod2.mp hpirr
    have hp2 : p * p ∣ a * ∏ P ∈ s, P := dvd_trans (mul_dvd_mul hpx hpx) hx
    rcases hp.dvd_or_dvd (dvd_trans (dvd_mul_right p p) hp2) with hpa | hps
    · have heq := prime_dvd_prime_eq hp hap hpa; subst heq
      exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl ((mul_dvd_mul_iff_left hp.ne_zero).mp hp2))
    · have hcpa : IsCoprime (p * p) a := (hp.irreducible.coprime_iff_not_dvd.mpr (fun hpa => by
        have heq := prime_dvd_prime_eq hp hap hpa; subst heq
        exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hps))).mul_left
        (hp.irreducible.coprime_iff_not_dvd.mpr (fun hpa => by
          have heq := prime_dvd_prime_eq hp hap hpa; subst heq
          exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hps)))
      exact hp.not_isUnit (ih hsp p (hcpa.dvd_of_dvd_mul_left hp2))

/-- Construct an `APAdmissibleSplit` from any target `T ⊆ apCopLargePrimes h S Qfn F₁ j₀`. -/
noncomputable def ap_buildSplitOfTarget {L : ℕ} (h : Fin L → (ZMod 2)[X]) {S Qfn F₁ : (ZMod 2)[X]}
    {m_box j₀ hstar D₀ : ℕ} (hSm : S.Monic) (hQfn : Qfn.Monic)
    (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic)
    (hsqf : ∀ v ∈ fibreShifts h, (sqfullPart ((F₁ + v) /ₘ EuclideanDomain.gcd (F₁ + v) S)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShifts h, (j0SmoothSqf j₀ ((F₁ + v) /ₘ EuclideanDomain.gcd (F₁ + v) S)).natDegree ≤ D₀)
    (hRcap : 2 * ((badShiftPoly h).natDegree + 2 * S.natDegree + L * hstar + L * (D₀ + S.natDegree)) + Qfn.natDegree + 2 ≤ m_box)
    (hQfn_j0 : Qfn.natDegree + j₀ ≤ m_box)
    {T : Finset (ZMod 2)[X]} (hTsub : T ⊆ apCopLargePrimes h S Qfn F₁ j₀)
    (hTge : m_box - Qfn.natDegree ≤ 2 * ∑ P ∈ T, P.natDegree)
    (hTlt : (∑ P ∈ T, P.natDegree) < m_box - Qfn.natDegree) (hT1 : 1 ≤ ∑ P ∈ T, P.natDegree)
    (hrest_cap : ∀ P ∈ apCopLargePrimes h S Qfn F₁ j₀ \ T, Qfn.natDegree + P.natDegree + j₀ ≤ m_box) :
    APAdmissibleSplit h Qfn F₁ m_box j₀ :=
  let R := apSmallBadMod h S F₁ j₀
  let Sh := apSharedLargePrimes h S Qfn F₁ j₀
  let Bsh := ∏ P ∈ Sh, P
  let Ps := (apCopLargePrimes h S Qfn F₁ j₀ \ T).toList
  let Bs := greedyBinPack (m_box - Qfn.natDegree - j₀) Ps
  let Qstar := ∏ P ∈ T, P
  have hRp := apSmallBadMod_props h hSm hM_pos hsqf hsm
  have hLpr : ∀ P ∈ largePrimes h F₁ j₀, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  have hLmon : ∀ P ∈ largePrimes h F₁ j₀, P.Monic := fun P hP => monic_of_ne_zero (hLpr P hP).ne_zero
  have hPsmem : ∀ P ∈ Ps, P ∈ apCopLargePrimes h S Qfn F₁ j₀ \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hLpr P (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hPsmem P hP)).1).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => monic_of_ne_zero (hPs_pr P hP).ne_zero
  have hSh_pr : ∀ P ∈ Sh, Prime P := fun P hP => hLpr P (Finset.mem_filter.mp hP).1
  have hBsh_m : Bsh.Monic := Polynomial.monic_prod_of_monic Sh _ (fun P hP => monic_of_ne_zero (hSh_pr P hP).ne_zero)
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hLmon P (Finset.mem_filter.mp (hTsub hP)).1)
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hLmon P (Finset.mem_filter.mp (hTsub hP)).1)
  have hQirred : irredSupp Qstar = T := by
    ext P; constructor
    · intro hP; have hPr := prime_of_mem_irredSupp hP
      obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod hPr ((dvd_iff_mult_pos hPr hQmon.ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
      rwa [prime_dvd_prime_eq hPr (hLpr Q (Finset.mem_filter.mp (hTsub hQT)).1) hPQ]
    · intro hPT; have hPr := hLpr P (Finset.mem_filter.mp (hTsub hPT)).1
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hQmon.ne_zero).mp (Finset.dvd_prod_of_mem _ hPT)))
  have hBsh_irred : irredSupp Bsh = Sh := by
    ext P; constructor
    · intro hP; have hPr := prime_of_mem_irredSupp hP
      obtain ⟨Q, hQS, hPQ⟩ := prime_dvd_finset_prod hPr ((dvd_iff_mult_pos hPr hBsh_m.ne_zero).mpr (mult_pos_of_mem_irredSupp hP))
      rwa [prime_dvd_prime_eq hPr (hSh_pr Q hQS) hPQ]
    · intro hPS; have hPr := hSh_pr P hPS
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((dvd_iff_mult_pos hPr hBsh_m.ne_zero).mp (Finset.dvd_prod_of_mem _ hPS)))
  { R := R, Bshared := Bsh, Bs := Bs, Qstar := Qstar, hQfn := hQfn, hQfn_le := by omega,
    hRm := hRp.1, hRdeg := by dsimp only [R]; have := hRp.2; omega,
    hbadR := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
    hsqfR := fun v hv => dvd_trans (sqfullPart_dvd_S2_mul_quot (hM_pos v hv).ne_zero hSm)
      (dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hv)) _),
    hBsh_m := hBsh_m,
    hBsh_dvd := by rw [prod_primes_dvd_iff Sh hSh_pr]; exact fun P hP => (Finset.mem_filter.mp hP).2.1,
    hBsh_deg := hQfn_j0,
    hBsh_R := IsCoprime.prod_left (fun P hP => (hSh_pr P hP).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hP).2.2),
    hBsh_large := fun P hP => by
      rw [hBsh_irred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
      exact (Finset.mem_filter.mp hPm).2.1,
    hBs_mon := greedyBinPack_monic hPs_mon,
    hBs_pw := greedyBinPack_pairwise_coprime hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPack_isCoprime_of_all (fun P hP =>
      (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hPsmem P hP)).1).2.2),
    hBsQfn := greedyBinPack_isCoprime_of_all (fun P hP =>
      (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hPsmem P hP)).1).2.1),
    hBsQ := greedyBinPack_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ =>
      (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        (Finset.mem_sdiff.mp (hPsmem P hP)).2 (prime_dvd_prime_eq (hPs_pr P hP) (hLpr Q (Finset.mem_filter.mp (hTsub hQ)).1) hd ▸ hQ)))),
    hBs_deg := fun B hB => by
      have hle := greedyBinPack_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) B hB; omega,
    hQmon := hQmon, hQsqf := squarefree_prod_primes_local T (fun P hP => hLpr P (Finset.mem_filter.mp (hTsub hP)).1),
    hQR := IsCoprime.prod_left (fun P hP => (hLpr P (Finset.mem_filter.mp (hTsub hP)).1).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hTsub hP)).2.2),
    hQQfn := IsCoprime.prod_right (fun P hP => ((hLpr P (Finset.mem_filter.mp (hTsub hP)).1).irreducible.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp (hTsub hP)).2.1).symm),
    hQdeg_ge := by rw [hQdeg]; exact hTge, hQdeg_lt := by rw [hQdeg]; exact hTlt, hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (hTsub hP)).1
      exact (Finset.mem_filter.mp hPm).2.1,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPack_irredSupp_subset hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1).1
      exact (Finset.mem_filter.mp hPm).2.1,
    hcover := fun v hv P hP => by
      by_cases hPR : P ∣ R
      · exact Or.inl hPR
      · have hgt : j₀ < P.natDegree := by
          by_contra hle; push Not at hle
          exact hPR (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, hle⟩⟩)) _)
        have hnb : ¬ P ∣ badShiftPoly h := fun hd => hPR (dvd_trans hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
        have hPl : P ∈ largePrimes h F₁ j₀ := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, hgt, hnb⟩⟩
        by_cases hPQfn : P ∣ Qfn
        · right; left; rw [List.prod_cons]; exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hPl, hPQfn, hPR⟩)) _
        · have hPc : P ∈ apCopLargePrimes h S Qfn F₁ j₀ := Finset.mem_filter.mpr ⟨hPl, hPQfn, hPR⟩
          by_cases hPT : P ∈ T
          · right; right; exact Finset.dvd_prod_of_mem _ hPT
          · right; left; rw [List.prod_cons]
            rw [greedyBinPack_prod]; exact dvd_mul_of_dvd_right (List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPc, hPT⟩))) _
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSupp hP
      have hBs_m : Bs.prod.Monic := by
        dsimp only [Bs]; rw [greedyBinPack_prod]
        have aux : ∀ l : List (ZMod 2)[X], (∀ Q ∈ l, Q.Monic) → l.prod.Monic := fun l => by
          induction l with
          | nil => intro _; exact Polynomial.monic_one
          | cons Q rest ih => intro hm; exact (hm Q List.mem_cons_self).mul (ih (fun R hR => hm R (List.mem_cons_of_mem Q hR)))
        exact aux Ps hPs_mon
      have hPdvd := (dvd_iff_mult_pos hPpr ((hBsh_m.mul hBs_m).mul hQmon).ne_zero).mpr (mult_pos_of_mem_irredSupp hP)
      have hPl : P ∈ largePrimes h F₁ j₀ := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · change P ∣ Bsh * Bs.prod at hB
          rcases hPpr.dvd_or_dvd hB with hSh | hBs'
          · obtain ⟨Q, hQS, hPQ⟩ := prime_dvd_finset_prod hPpr hSh
            rw [prime_dvd_prime_eq hPpr (hSh_pr Q hQS) hPQ]; exact (Finset.mem_filter.mp hQS).1
          · change P ∣ Bs.prod at hBs'; dsimp only [Bs] at hBs'; rw [greedyBinPack_prod] at hBs'
            have aux : ∀ l : List (ZMod 2)[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
              induction l with
              | nil => intro hd; exact absurd hd hPpr.not_dvd_one
              | cons Q rest ih => intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
                                  · exact ⟨Q, List.mem_cons_self, h1⟩
                                  · obtain ⟨R, hR, hPR⟩ := ih h2; exact ⟨R, List.mem_cons_of_mem Q hR, hPR⟩
            obtain ⟨Q, hQps, hPQ⟩ := aux Ps hBs'
            rw [prime_dvd_prime_eq hPpr (hPs_pr Q hQps) hPQ]
            exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hPsmem Q hQps)).1).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod hPpr hQ
          rw [prime_dvd_prime_eq hPpr (hLpr Q (Finset.mem_filter.mp (hTsub hQT)).1) hPQ]
          exact (Finset.mem_filter.mp (hTsub hQT)).1
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hPl; exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }

private theorem apSplitVdCRhs_inner_bounds {L m m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (S : APAdmissibleSplit h Qfn F₁ m_box j₀)
    (ht : S.Bs.length + 1 ≤ 2 * L + 1)
    (hsumB : ∑ r : Fin (S.Bs.length + 1), (irredSupp (S.allB r)).card ≤ L * m)
    (hωm : (irredSupp S.Qstar).card ≤ m)
    (hRgap : (m_box - Qfn.natDegree) / 14 ≤ (m_box - Qfn.natDegree) - 2 * S.R.natDegree)
    (hj0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (hgap : (2 : ℝ) ^ (-(((m_box - Qfn.natDegree) / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ))) :
    let mAP := m_box - Qfn.natDegree
    let t := S.Bs.length + 1
    let k := 3 * t + 1
    let ω := (irredSupp S.Qstar).card
    let E₀ : ℕ := 2 ^ (6 * L + 6) + 8
    (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ r : Fin t, ∑ P ∈ irredSupp (S.allB r), ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(mAP : ℤ)))) ≤
      2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ∧
    (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) + (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
      ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(mAP - 2 * S.R.natDegree : ℤ)) +
        (Finset.univ : Finset (Fin t)).fold max (0 : ℝ) (fun r => (2 : ℝ) ^ (-(m_box - (S.allBmod r).natDegree : ℤ)))) ≤
      4 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) := by
  intro mAP t k ω E₀
  have hk_le : k ≤ 6 * L + 4 := by dsimp only [k, t]; omega
  have h2mAP_le : (2 : ℝ) ^ (-(mAP : ℤ)) ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by have := S.hBsh_deg; dsimp only [mAP]; omega)
  refine ⟨?_, ?_⟩
  · have hsum : (∑ r : Fin t, ∑ P ∈ irredSupp (S.allB r), ((2 : ℝ) ^ (-(P.natDegree : ℤ)) + (2 : ℝ) ^ (-(mAP : ℤ)))) ≤
        ((L * m : ℕ) : ℝ) * (2 * (m : ℝ) ^ (-(E₀ : ℤ))) := by
      calc _ ≤ ∑ r : Fin t, ∑ _P ∈ irredSupp (S.allB r), (2 * (2 : ℝ) ^ (-(j₀ : ℤ))) :=
            Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun P hP => by
              have hPgt : j₀ < P.natDegree := by
                rcases r with ⟨_ | idx, hidx⟩
                · exact S.hBsh_large P hP
                · exact S.hB_large _ (List.getElem_mem (by omega)) P hP
              linarith [show (2 : ℝ) ^ (-(P.natDegree : ℤ)) ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) from
                zpow_le_zpow_right₀ (by norm_num) (by omega)]))
        _ = ((∑ r : Fin t, (irredSupp (S.allB r)).card : ℕ) : ℝ) * (2 * (2 : ℝ) ^ (-(j₀ : ℤ))) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((L * m : ℕ) : ℝ) * (2 * (m : ℝ) ^ (-(E₀ : ℤ))) :=
            mul_le_mul (by exact_mod_cast hsumB) (mul_le_mul_of_nonneg_left hj0 (by norm_num)) (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (6 * L + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) * (((L * m : ℕ) : ℝ) * (2 * (m : ℝ) ^ (-(E₀ : ℤ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  · have hmaxB : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
        (fun r => (2 : ℝ) ^ (-(m_box - (S.allBmod r).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
      have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
          (fun r => (2 : ℝ) ^ (-(m_box - (S.allBmod r).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]; refine max_le ?_ ih
          refine (zpow_le_zpow_right₀ (by norm_num) ?_).trans hj0
          unfold APAdmissibleSplit.allBmod; split_ifs with h0
          · have := S.hBsh_deg; omega
          · rw [Polynomial.natDegree_mul S.hQfn.ne_zero (S.hBs_mon _ (List.getElem_mem _)).ne_zero]
            have := S.hBs_deg _ (List.getElem_mem (show a.1 - 1 < S.Bs.length by omega)); omega
      exact aux Finset.univ
    have hR_b : (2 : ℝ) ^ (-(mAP - 2 * S.R.natDegree : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) :=
      (zpow_le_zpow_right₀ (by norm_num) (by have := S.hRdeg; dsimp only [mAP] at *; omega)).trans hgap
    have hωR : (ω : ℝ) ≤ (m : ℝ) := by exact_mod_cast hωm
    have h2kR : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (6 * L + 4) := pow_le_pow_right₀ (by norm_num) hk_le
    have h1k : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) := by
      have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 4) := by exact_mod_cast Nat.one_le_two_pow
      have h2' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      nlinarith
    have hsum3 : (2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(mAP - 2 * S.R.natDegree : ℤ)) +
        (Finset.univ : Finset (Fin t)).fold max (0 : ℝ) (fun r => (2 : ℝ) ^ (-(m_box - (S.allBmod r).natDegree : ℤ))) ≤
        3 * (m : ℝ) ^ (-(E₀ : ℤ)) := by dsimp only [E₀] at *; linarith
    have hA : (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) := by
      have h1 := mul_le_mul hωR hj0 (by positivity) (Nat.cast_nonneg m)
      dsimp only [E₀] at h1 ⊢
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)) by positivity]
    have hB : (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) * (3 * (m : ℝ) ^ (-(E₀ : ℤ))) ≤
        3 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) := by
      have h1 := mul_le_mul hωR h2kR (by positivity) (Nat.cast_nonneg m)
      have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg L)
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ) ^ (-(E₀ : ℤ)))
      linarith
    have hB0 := mul_le_mul_of_nonneg_left hsum3 (by positivity : (0 : ℝ) ≤ (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ))
    linarith

private theorem apSplitVdCRhs_Atail_le {L m k : ℕ} (hL : 1 ≤ L) (hm1 : 1 ≤ m)
    (hk_le : k ≤ 6 * L + 4) :
    let E₀ : ℕ := 2 ^ (6 * L + 6) + 8
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let A_tail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) +
      Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))))
    A_tail ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ Ctail / (m : ℝ) := by
  intro E₀ Ctail A_tail
  have h2k_le : 2 ^ k ≤ 2 ^ (6 * L + 4) := Nat.pow_le_pow_right (by decide) hk_le
  have h4pow : 4 * 2 ^ (6 * L + 4) = 2 ^ (6 * L + 6) := by
    conv_rhs => rw [show 6 * L + 6 = (6 * L + 4) + 2 by omega, pow_add]
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_exp : (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 * (2 ^ k) : ℕ) : ℤ)) := by
    rw [show (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) = (m : ℝ) ^ (1 + -(E₀ : ℤ)) by rw [zpow_add₀ hm_pos.ne', zpow_one],
      ← Real.rpow_intCast, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1R (by
      have hle : ((2 * 2 ^ k + 1 : ℕ) : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast (by dsimp only [E₀]; omega : 2 * 2 ^ k + 1 ≤ E₀)
      push_cast at hle ⊢; linarith)
  have hsq_m : Real.sqrt ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ≤ (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    refine (Real.sqrt_le_sqrt hm_exp).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have hsq_c : Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ)) ≤ 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 1 := by
    have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 4) := by exact_mod_cast Nat.one_le_two_pow
    have h2' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  have hp1 : 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ≤
      2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    refine mul_le_mul_of_nonneg_left (hm_exp.trans ?_) (by positivity)
    rw [← Real.rpow_intCast, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1R (by
      have hle : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ^ k ≤ 2 * 2 ^ k)
      push_cast at hle ⊢; linarith)
  have hp2 : Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)))) ≤
      (2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 1) * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    rw [Real.sqrt_mul (by positivity)]; exact mul_le_mul hsq_c hsq_m (Real.sqrt_nonneg _) (by positivity)
  have h1 : A_tail ≤ Ctail * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    dsimp only [A_tail, Ctail]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) by positivity]
  have hC1 : 1 ≤ Ctail := by dsimp only [Ctail]; linarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) by positivity]
  calc A_tail ^ (1 / ((2 ^ k : ℕ) : ℝ))
      ≤ (Ctail * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = Ctail ^ (1 / ((2 ^ k : ℕ) : ℝ)) * ((m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ Ctail * (1 / (m : ℝ)) := mul_le_mul
        ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _))
        (by rw [← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]; conv_rhs => rw [one_div, ← Real.rpow_neg_one]
            refine le_of_eq (congrArg ((m : ℝ) ^ ·) ?_); push_cast; field_simp) (by positivity) (by positivity)
    _ = Ctail / (m : ℝ) := by ring

private theorem apSplitVdCRhs_Bwalsh_le {L k ω d : ℕ} (hk_le : k ≤ 6 * L + 4) :
    (Real.sqrt ((1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(d : ℤ)))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      (1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(d : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) := by
  have h2k_le : 2 ^ k ≤ 2 ^ (6 * L + 4) := Nat.pow_le_pow_right (by decide) hk_le
  have hW1 : 1 ≤ 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ ω := by linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ ω by positivity]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hW1 (by
    have h1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    rw [mul_one_div, div_le_one (by positivity)]; linarith)).trans_eq (Real.rpow_one _)) ?_ (by positivity) (by positivity)
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h2eq : (2 : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ ((2 ^ (6 * L + 5) : ℕ) : ℝ) := by
    have h2k' : 2 * 2 ^ k ≤ 2 * 2 ^ (6 * L + 4) := Nat.mul_le_mul_left 2 h2k_le
    have hpow5 : 2 * 2 ^ (6 * L + 4) = 2 ^ (6 * L + 5) := by
      conv_rhs => rw [show 6 * L + 5 = (6 * L + 4) + 1 by omega, pow_succ']
    have : 2 * 2 ^ k ≤ 2 ^ (6 * L + 5) := by omega
    exact_mod_cast this
  rw [Int.cast_neg, Int.cast_natCast, neg_mul, neg_div, neg_le_neg_iff]
  calc (d : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)
      ≤ (d : ℝ) / (2 * ((2 ^ k : ℕ) : ℝ)) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) h2eq
    _ = (d : ℝ) * (1 / 2 * (1 / ((2 ^ k : ℕ) : ℝ))) := by ring

private theorem apSplitVdCRhs_combine {eI diagT divT stabT walshT aE aS bW : ℝ} {k : ℕ}
    (hinner_nn : 0 ≤ eI + Real.sqrt (diagT + divT + stabT + walshT))
    (heI : eI ≤ aE) (hsT : divT + stabT ≤ aS) (hwT : diagT + walshT ≤ bW)
    (haS : 0 ≤ aS) (hbW : 0 ≤ bW) :
    (eI + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤
      ((aE + Real.sqrt aS) + Real.sqrt bW) ^ (1 / ((2 ^ k : ℕ) : ℝ)) := by
  have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun a b ha hb =>
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  refine Real.rpow_le_rpow hinner_nn ?_ (by positivity)
  have harg : diagT + divT + stabT + walshT ≤ aS + bW := by linarith only [hsT, hwT]
  have hsq : Real.sqrt (diagT + divT + stabT + walshT) ≤ Real.sqrt aS + Real.sqrt bW :=
    (Real.sqrt_le_sqrt harg).trans (hsqrt_add aS bW haS hbW)
  linarith only [heI, hsq]

/-- Raw numeric bound on `apSplitVdCRhs S` keeping `(1 + (2^{6L+5} L)^ω)` inside the `1/2^{k+1}`-th root (for Regime 4a). -/
theorem apSplitVdCRhs_le_of_params_raw {L m m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm1 : 1 ≤ m) (S : APAdmissibleSplit h Qfn F₁ m_box j₀)
    (ht : S.Bs.length + 1 ≤ 2 * L + 1)
    (hsumB : ∑ r : Fin (S.Bs.length + 1), (irredSupp (S.allB r)).card ≤ L * m)
    (hωm : (irredSupp S.Qstar).card ≤ m)
    (hRgap : (m_box - Qfn.natDegree) / 14 ≤ (m_box - Qfn.natDegree) - 2 * S.R.natDegree)
    (hj0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (hgap : (2 : ℝ) ^ (-(((m_box - Qfn.natDegree) / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ))) :
    let mAP := m_box - Qfn.natDegree
    let ω := (irredSupp S.Qstar).card
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    apSplitVdCRhs S ≤
      Ctail / (m : ℝ) +
      (Real.sqrt ((1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ ω) *
        (2 : ℝ) ^ (-(((mAP - S.Qstar.natDegree : ℕ) : ℤ))))) ^ (1 / ((2 ^ (3 * (S.Bs.length + 1) + 1) : ℕ) : ℝ)) := by
  intro mAP ω Ctail
  let t := S.Bs.length + 1; let k := 3 * t + 1
  have hk_le : k ≤ 6 * L + 4 := by dsimp only [k, t]; omega
  have ⟨hEind, hstab_b⟩ := apSplitVdCRhs_inner_bounds hL S ht hsumB hωm hRgap hj0 hgap
  have hAtail_le := apSplitVdCRhs_Atail_le (m := m) hL hm1 hk_le
  have hsub_z : (-(mAP - S.Qstar.natDegree : ℤ)) = -(((mAP - S.Qstar.natDegree : ℕ) : ℤ)) := by
    have := S.hQdeg_lt; dsimp only [mAP]; omega
  have hWle : (2 : ℝ) ^ (-(mAP - S.Qstar.natDegree : ℤ)) +
      ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(mAP - S.Qstar.natDegree : ℤ)) ≤
      (1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(((mAP - S.Qstar.natDegree : ℕ) : ℤ))) := by
    rw [hsub_z, show (2 : ℝ) ^ (-(((mAP - S.Qstar.natDegree : ℕ) : ℤ))) +
      ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(((mAP - S.Qstar.natDegree : ℕ) : ℤ))) =
      (1 + ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(((mAP - S.Qstar.natDegree : ℕ) : ℤ))) by ring]
    refine mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)) _)) (by positivity)
  have hinner := apSplitVdCRhs_combine (k := k) (apSplitVdCRhs_inner_nonneg S) hEind hstab_b hWle (by positivity) (by positivity)
  have hinner' : apSplitVdCRhs S ≤ _ := hinner
  have hsubadd : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (a + b) ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ a ^ (1 / ((2 ^ k : ℕ) : ℝ)) + b ^ (1 / ((2 ^ k : ℕ) : ℝ)) := fun a b ha hb =>
    vdc_root_le_sum (by positivity) ha hb (by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg ha hb),
        one_div_mul_cancel (by positivity : ((2 ^ k : ℕ) : ℝ) ≠ 0), Real.rpow_one])
  exact hinner'.trans ((hsubadd _ _ (by positivity) (by positivity)).trans (add_le_add hAtail_le le_rfl))

/-- Numeric bound on `apSplitVdCRhs S` matching `Part24b2CS.splitVdCRhs_le_of_params`. -/
theorem apSplitVdCRhs_le_of_params {L m m_box j₀ : ℕ} {h : Fin L → (ZMod 2)[X]} {Qfn F₁ : (ZMod 2)[X]}
    (hL : 1 ≤ L) (hm1 : 1 ≤ m) (S : APAdmissibleSplit h Qfn F₁ m_box j₀)
    (ht : S.Bs.length + 1 ≤ 2 * L + 1)
    (hsumB : ∑ r : Fin (S.Bs.length + 1), (irredSupp (S.allB r)).card ≤ L * m)
    (hωm : (irredSupp S.Qstar).card ≤ m)
    (hRgap : (m_box - Qfn.natDegree) / 14 ≤ (m_box - Qfn.natDegree) - 2 * S.R.natDegree)
    (hj0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (hgap : (2 : ℝ) ^ (-(((m_box - Qfn.natDegree) / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ))) :
    let mAP := m_box - Qfn.natDegree
    let ω := (irredSupp S.Qstar).card
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    apSplitVdCRhs S ≤
      Ctail / (m : ℝ) +
      (1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ ω) *
        (2 : ℝ) ^ (-(((mAP - S.Qstar.natDegree : ℕ) : ℝ)) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) := by
  intro mAP ω Ctail
  exact (apSplitVdCRhs_le_of_params_raw hL hm1 S ht hsumB hωm hRgap hj0 hgap).trans
    (add_le_add le_rfl (apSplitVdCRhs_Bwalsh_le (by omega)))

end Char2Chowla.Part25c2D2
