/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25b2AMultiFibreVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25b2: Zero-Extra-Step Quadratic & Walsh ANF Sarnak Disjointness

Formalizes Crown Jewel B2 over `(ZMod 2)[X]`:
1. `prop_multifibre_vdc_deg_le_two`: zero-extra-step Multi-Fibre VdC (`e = 0`) for `ANFDegreeLe 2`.
2. `thm_sarnak_walsh_and_quad_disjointness`: uniform `O_h(1/n)` disjointness against all
   Boolean functions of ANF degree `≤ 2` (including all Walsh characters and quadratic phases).
3. `cor_fullspace_walsh_linfty`: full-space `L^∞` Walsh spectrum `‖f̂_h‖_{ℓ^∞} ≪_h 1/n`.

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25b2

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1A
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CS
open Char2Chowla.Part24b2
open Char2Chowla.Part25b1
open Char2Chowla.Part25b2A
open scoped Classical

/-! ## §1. Re-exported Core Names & Zero-Extra-Step Multi-Fibre VdC (`e = 0`) -/

/-- Real-valued Boolean sign phase `(-1)^{Φ(x)} ∈ {±1}`. -/
abbrev boolPhase {V : Type*} (Φ : V → ZMod 2) (x : V) : ℝ :=
  Part25b2A.boolPhase Φ x

/-- Phase-twisted sub-box sum `∑_{x ∈ subBox} fR(x) (∏ B) Q* · ψ(x)`. -/
noncomputable abbrev subBoxTwistedSum (data : FibreSplitData) (ψ : ((ZMod 2)[X] × (ZMod 2)[X]) → ℝ) : ℝ :=
  Part25b2A.subBoxTwistedSum data ψ

/-- **Zero-extra-step Multi-Fibre VdC for `ANFDegreeLe 2`** (`e = 0`):
identical RHS to untwisted `Part24b1.prop_multifibre_vdc`! -/
theorem prop_multifibre_vdc_deg_le_two (data : FibreSplitData)
    (Φ : (ZMod 2)[X] × (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe 2 Φ) :
    (|subBoxTwistedSum data (boolPhase Φ)| / (2 : ℝ) ^ data.mBox) ^ (2 ^ (3 * data.t + 1)) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
  have hΦ' : ANFDegreeLe (3 * data.t + 2 + 0) Φ := anf_mono (by omega) hΦ
  simpa only [extraStepVdCRHS, add_zero, FibreSplitData.kSteps, FibreSplitData.E_ind,
    FibreSplitData.stabTerm, FibreSplitData.walshTerm] using prop_multifibre_vdc_twisted_extra data 0 Φ hΦ'

/-! ## §2. Fibre Sums, Pullback Invariance & Sub-Box VdC Bridge -/

/-- Phase-twisted even fibre sum on `MonicDeg m` for fixed `F₁` and Boolean phase `Φ`. -/
noncomputable def evenTwistedFibreSum {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) (F₁ : (ZMod 2)[X])
    (Φ : (ZMod 2)[X] → ZMod 2) : ℝ :=
  ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
    boolPhase Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)

/-- Phase-twisted odd fibre sum on `degreeLT (m + 1)` for fixed `F₁` and Boolean phase `Φ`. -/
noncomputable def oddTwistedFibreSum {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m : ℕ) (F₁ : (ZMod 2)[X])
    (Φ : (ZMod 2)[X] → ZMod 2) : ℝ :=
  ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
    boolPhase Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)

/-- Worst-case ANF-degree-`≤ D` even fibre average at `F₁`. -/
noncomputable def evenMaxPhaseFibre {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m D : ℕ) (F₁ : (ZMod 2)[X]) : ℝ :=
  sSup {r : ℝ | ∃ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ ∧
    r = |evenTwistedFibreSum h m F₁ Φ| / (2 : ℝ) ^ m}

/-- Worst-case ANF-degree-`≤ D` odd fibre average at `F₁`. -/
noncomputable def oddMaxPhaseFibre {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m D : ℕ) (F₁ : (ZMod 2)[X]) : ℝ :=
  sSup {r : ℝ | ∃ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ ∧
    r = |oddTwistedFibreSum h m F₁ Φ| / (2 : ℝ) ^ (m + 1)}

/-- Full-space worst-case ANF-degree-`≤ D` `L¹` fibre average (`even` or `odd` `n`). -/
noncomputable def fibreMaxPhaseL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n D : ℕ) : ℝ :=
  if Even n then
    (1 / (2 : ℝ) ^ (n / 2)) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2), evenMaxPhaseFibre h (n / 2) D F₁.1
  else
    (1 / (2 : ℝ) ^ (n / 2)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (n / 2), oddMaxPhaseFibre h (n / 2) D F₁.1

/-- Full-space Walsh coefficient `𝔼_{F ∈ MonicDeg n} (-1)^{γ(F)} ∏ μ(F + h_i)`. -/
noncomputable def walshCoeff {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ)
    (γ : (ZMod 2)[X] →+ ZMod 2) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ F : Char2Chowla.Part16.MonicDeg n,
    boolPhase γ F.1 * ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)

/-- Additive map `x ↦ (frobNormMap x)^2` from `(ZMod 2)[X] × (ZMod 2)[X]` into `(ZMod 2)[X]`. -/
noncomputable def frobNormSqHom : ((ZMod 2)[X] × (ZMod 2)[X]) →+ (ZMod 2)[X] where
  toFun x := frobNormMap x ^ 2
  map_zero' := by simp [frobNormMap_zero]
  map_add' x y := by rw [frobNormMap_add, CharTwo.add_sq]

theorem pulledBack_anfDegreeLe {D : ℕ} {Φ : (ZMod 2)[X] → ZMod 2} (hΦ : ANFDegreeLe D Φ)
    (F₁ : (ZMod 2)[X]) :
    ANFDegreeLe D (fun x : (ZMod 2)[X] × (ZMod 2)[X] => Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2)) :=
  anf_comp_addHom frobNormSqHom (anf_comp_add_const hΦ (Polynomial.X * F₁ ^ 2))

theorem abs_prod_mu_le_one {L : ℕ} (f : Fin L → (ZMod 2)[X]) :
    |((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (f i) : ℤ) : ℝ)| ≤ 1 := by
  have h1 : |∏ i : Fin L, Char2Chowla.Part5.muZMod2 (f i)| ≤ 1 := by
    have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, Char2Chowla.Part5.muZMod2 (f i)| ≤ 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, abs_mul]
        have ha1 := Char2Chowla.Part17a.abs_muZMod2_le_one (f a)
        nlinarith [abs_nonneg (Char2Chowla.Part5.muZMod2 (f a)),
          abs_nonneg (∏ i ∈ s, Char2Chowla.Part5.muZMod2 (f i))]
    exact hgen Finset.univ
  exact_mod_cast h1

theorem evenMaxPhaseFibre_bounds {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m D : ℕ) (F₁ : (ZMod 2)[X]) :
    0 ≤ evenMaxPhaseFibre h m D F₁ ∧ evenMaxPhaseFibre h m D F₁ ≤ 1 := by
  set S := {r : ℝ | ∃ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ ∧
    r = |evenTwistedFibreSum h m F₁ Φ| / (2 : ℝ) ^ m}
  have hne : S.Nonempty := ⟨|evenTwistedFibreSum h m F₁ (fun _ => 0)| / (2 : ℝ) ^ m,
    ⟨fun _ => 0, anf_mono (Nat.zero_le D) (anf_const 0), rfl⟩⟩
  have hbdd : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨Φ, _, rfl⟩
    rw [div_le_one (by positivity)]
    calc |evenTwistedFibreSum h m F₁ Φ|
        ≤ ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
            |boolPhase Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
              ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (1 : ℝ) := Finset.sum_le_sum (fun F₀ _ => by
            rw [abs_mul, abs_boolPhase, one_mul]; exact abs_prod_mu_le_one _)
      _ = (2 : ℝ) ^ m := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
  exact ⟨le_trans (div_nonneg (abs_nonneg _) (by positivity))
    (le_csSup ⟨1, hbdd⟩ (show |evenTwistedFibreSum h m F₁ (fun _ => 0)| / (2 : ℝ) ^ m ∈ S from
      ⟨fun _ => 0, anf_mono (Nat.zero_le D) (anf_const 0), rfl⟩)), csSup_le hne hbdd⟩

theorem oddMaxPhaseFibre_bounds {L : ℕ} (h : Fin L → (ZMod 2)[X]) (m D : ℕ) (F₁ : (ZMod 2)[X]) :
    0 ≤ oddMaxPhaseFibre h m D F₁ ∧ oddMaxPhaseFibre h m D F₁ ≤ 1 := by
  set S := {r : ℝ | ∃ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe D Φ ∧
    r = |oddTwistedFibreSum h m F₁ Φ| / (2 : ℝ) ^ (m + 1)}
  have hne : S.Nonempty := ⟨|oddTwistedFibreSum h m F₁ (fun _ => 0)| / (2 : ℝ) ^ (m + 1),
    ⟨fun _ => 0, anf_mono (Nat.zero_le D) (anf_const 0), rfl⟩⟩
  have hbdd : ∀ r ∈ S, r ≤ 1 := by
    rintro r ⟨Φ, _, rfl⟩
    rw [div_le_one (by positivity)]
    calc |oddTwistedFibreSum h m F₁ Φ|
        ≤ ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
            |boolPhase Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
              ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _F₀ : Polynomial.degreeLT (ZMod 2) (m + 1), (1 : ℝ) := Finset.sum_le_sum (fun F₀ _ => by
            rw [abs_mul, abs_boolPhase, one_mul]; exact abs_prod_mu_le_one _)
      _ = (2 : ℝ) ^ (m + 1) := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]
  exact ⟨le_trans (div_nonneg (abs_nonneg _) (by positivity))
    (le_csSup ⟨1, hbdd⟩ (show |oddTwistedFibreSum h m F₁ (fun _ => 0)| / (2 : ℝ) ^ (m + 1) ∈ S from
      ⟨fun _ => 0, anf_mono (Nat.zero_le D) (anf_const 0), rfl⟩)), csSup_le hne hbdd⟩

/-- Twisted sub-box VdC bridge for any `ANFDegreeLe (3 * S.Bs.length + 2 + e) Φ` and any `AdmissibleSplit`. -/
theorem subBox_twisted_le_extraStepVdCRHS {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {F₁ : (ZMod 2)[X]} (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) x₀, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcan (F₁ + v) u x *
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)),
            chiMultiP (F₁ + v) {u} P x)
    (S : AdmissibleSplit h F₁ m_box j₀) (e : ℕ)
    (Φ : (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe (3 * S.Bs.length + 2 + e) Φ) :
    let k_eff := 3 * S.Bs.length + 1 + e
    let E_ind_e := (2 : ℝ) ^ (k_eff - 3) * (L : ℝ) *
      ∑ r : Fin S.Bs.length, ∑ P ∈ Char2Chowla.Part17a.irredSupp S.Bs[r.1], (2 : ℝ) ^ (-(P.natDegree : ℤ))
    let maxBInv := (Finset.univ : Finset (Fin S.Bs.length)).fold max (0 : ℝ)
      (fun r : Fin S.Bs.length => (2 : ℝ) ^ (-(m_box - S.Bs[r.1].natDegree : ℤ)))
    let ω := (Char2Chowla.Part17a.irredSupp S.Qstar).card
    let diag := (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
    let divT := (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))
    let stab_e := (ω : ℝ) * (2 : ℝ) ^ k_eff * (L : ℝ) *
      ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxBInv)
    let walsh_e := ((2 : ℝ) ^ (k_eff + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
    |∑ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) x₀,
        boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)| ≤
      (E_ind_e + Real.sqrt (diag + divT + stab_e + walsh_e)) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) * (2 : ℝ) ^ m_box := by
  intro k_eff E_ind_e maxBInv ω diag divT stab_e walsh_e
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  obtain ⟨ε, fR, hε1, hfR1, hfR_per, hloc, hfac⟩ :=
    multi_fibre_crt_split hinj hM_pos εof hε_abs hsingle S.hbadR S.hsqfR
      S.hBs_mon S.hQmon S.hBs_pw S.hBsR S.hQR S.hBsQ S.hcover S.hsub
  let vOf : (ZMod 2)[X] → (ZMod 2)[X] := fun P =>
    if hex : ∃ v ∈ fibreShifts h, P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))
    then Classical.choose hex else 0
  let Mof : (ZMod 2)[X] → (ZMod 2)[X] := fun P => F₁ + vOf P
  let Uof : (ZMod 2)[X] → Finset (ZMod 2)[X] := fun P => uShiftsAt h (vOf P)
  have hBpm : S.Bs.prod.Monic := by
    have aux : ∀ l : List (ZMod 2)[X], (∀ B ∈ l, B.Monic) → l.prod.Monic := fun l => by
      induction l with
      | nil => intro _; exact Polynomial.monic_one
      | cons B rest ih => intro hm; exact (hm B List.mem_cons_self).mul (ih (fun Q hQ => hm Q (List.mem_cons_of_mem B hQ)))
    exact aux S.Bs S.hBs_mon
  let data : FibreSplitData := {
    α := α, β := β, hbal := hbal, x₀ := x₀, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar, fR := fR, compM := Mof, compU := Uof,
    hRm := S.hRm, hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := hfR1,
    hfR_inv := fun x t₁ t₂ => hfR_per x (S.R * t₁, S.R * t₂) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩,
    hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
    hQmon := S.hQmon, hQsqf := S.hQsqf,
    hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
    hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
    hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
    hQ_good := fun P hP => by
      have hPm := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right
        ((Char2Chowla.Part17a.dvd_iff_mult_pos hPm S.hQmon.ne_zero).mpr (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)) _
      have hPmem : P ∈ Char2Chowla.Part17a.irredSupp (S.Bs.prod * S.Qstar) :=
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPm (hBpm.mul S.hQmon).ne_zero).mp hPQ))
      obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
      exact ⟨h1, h2, S.hQ_large P hP, Finset.card_pos.mp h3, h4, h5⟩,
    hB_U := fun r P hP => by
      have hPm := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((Char2Chowla.Part17a.dvd_iff_mult_pos hPm (S.hBs_mon _ hBr).ne_zero).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)) (List.dvd_prod hBr)) _
      have hPmem : P ∈ Char2Chowla.Part17a.irredSupp (S.Bs.prod * S.Qstar) :=
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp ((Char2Chowla.Part17a.dvd_iff_mult_pos hPm (hBpm.mul S.hQmon).ne_zero).mp hPB))
      exact (hloc P hPmem).2.2.2.1 }
  let Φx : (ZMod 2)[X] × (ZMod 2)[X] → ZMod 2 := fun x => Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2)
  have hsum_abs : |∑ x ∈ subBox α β x₀, boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)| =
      |subBoxTwistedSum data (boolPhase Φx)| := by
    have hprod_fin : ∀ x, (S.Bs.map (fun B => chiProd Mof Uof B x)).prod =
        ∏ r : Fin S.Bs.length, chiProd Mof Uof (S.Bs[r.1]) x := fun x => by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp) (fun _ _ _ => by simp)
    have hsum_eq : (∑ x ∈ subBox α β x₀, boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)) =
        (ε : ℝ) * subBoxTwistedSum data (boolPhase Φx) := by
      unfold subBoxTwistedSum Part25b2A.subBoxTwistedSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hf := hfac x hx; rw [hprod_fin x] at hf
      rw [hf]; change _ = (ε : ℝ) * (((fR x * (∏ r : Fin S.Bs.length, chiProd Mof Uof (S.Bs[r.1]) x) *
        chiProd Mof Uof S.Qstar x : ℤ) : ℝ) * Part25b2A.boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2))
      change Part25b2A.boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
        (((ε * fR x * ∏ r : Fin S.Bs.length, chiProd Mof Uof (S.Bs[r.1]) x) * chiProd Mof Uof S.Qstar x : ℤ) : ℝ) = _
      push_cast; ring
    rw [hsum_eq, abs_mul, show |(ε : ℝ)| = 1 by exact_mod_cast hε1, one_mul]
  have hvdc := prop_multifibre_vdc_twisted_extra data e Φx (pulledBack_anfDegreeLe hΦ F₁)
  have hmBox : data.mBox = m_box := hαβ
  have hroot : |subBoxTwistedSum data (boolPhase Φx)| / (2 : ℝ) ^ m_box ≤
      (extraStepVdCRHS data e) ^ (1 / ((2 ^ k_eff : ℕ) : ℝ)) := by
    have hpow : (|subBoxTwistedSum data (boolPhase Φx)| / (2 : ℝ) ^ m_box) ^ (2 ^ k_eff) ≤ extraStepVdCRHS data e := by
      simpa [hmBox, FibreSplitData.kSteps, k_eff] using hvdc
    have hle := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ k_eff : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : ((2 ^ k_eff : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
    exact hle
  rw [hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m_box)]
  refine hroot.trans_eq ?_
  unfold extraStepVdCRHS FibreSplitData.diagTerm FibreSplitData.divTerm FibreSplitData.maxBinInv
    FibreSplitData.omegaStar FibreSplitData.kSteps
  dsimp only [k_eff, E_ind_e, maxBInv, ω, diag, divT, stab_e, walsh_e]
  rw [hmBox]

theorem subBox_twisted_le_splitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {F₁ : (ZMod 2)[X]} (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) x₀, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcan (F₁ + v) u x *
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)),
            chiMultiP (F₁ + v) {u} P x)
    (S : AdmissibleSplit h F₁ m_box j₀)
    (Φ : (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe 2 Φ) :
    |∑ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) x₀,
        boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2) *
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℤ) : ℝ)| ≤
      splitVdCRhs S * (2 : ℝ) ^ m_box := by
  have hΦ' : ANFDegreeLe (3 * S.Bs.length + 2 + 0) Φ := anf_mono (by omega) hΦ
  have h := subBox_twisted_le_extraStepVdCRHS hinj hM_pos x₀ εof hε_abs hsingle S 0 Φ hΦ'
  unfold splitVdCRhs; simpa only [add_zero] using h

/-- Real-valued version of `abs_sum_monicDeg_le_subBox_avg` for twisted sums. -/
theorem abs_sum_monicDeg_real_le_subBox_avg {m K : ℕ} (hK1 : 1 ≤ K) (hKm : 2 * K ≤ m)
    (g : (ZMod 2)[X] → ℝ) (B : ℝ)
    (hsub : ∀ F₀_base : Char2Chowla.Part16.MonicDeg m,
      |∑ x ∈ subBox ((m - (2 * K - 1) + 1) / 2) ((m - (2 * K - 1)) / 2) (splitPair F₀_base.1),
          g (frobNormMap x)| ≤ B * (2 : ℝ) ^ (m - (2 * K - 1))) :
    |∑ F₀ : Char2Chowla.Part16.MonicDeg m, g F₀.1| / (2 : ℝ) ^ m ≤ B := by
  set α := (m - (2 * K - 1) + 1) / 2; set β := (m - (2 * K - 1)) / 2
  have hαβ : α + β = m - (2 * K - 1) := by dsimp only [α, β]; omega
  have hαβ_lt : α + β < m := by omega
  let mkF₀ : Char2Chowla.Part16.MonicDeg (2 * K - 1) × Polynomial.degreeLT (ZMod 2) (α + β) →
      Char2Chowla.Part16.MonicDeg m := fun p =>
    ⟨p.1.1 * Polynomial.X ^ (α + β) + p.2.1, by
      have hm1 : (p.1.1 * Polynomial.X ^ (α + β)).Monic := p.1.2.1.mul (Polynomial.monic_X_pow _)
      have hd1 : (p.1.1 * Polynomial.X ^ (α + β)).natDegree = m := by
        rw [Polynomial.natDegree_mul p.1.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
          Polynomial.natDegree_X_pow, p.1.2.2]; omega
      have hlt : p.2.1.degree < (p.1.1 * Polynomial.X ^ (α + β)).degree := by
        rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]
        exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2.2) (WithBot.coe_le_coe.mpr (le_of_lt hαβ_lt))
      have hnat_lt : p.2.1.natDegree < m := by
        by_cases h0 : p.2.1 = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · have hlt_d := Polynomial.mem_degreeLT.mp p.2.2; rw [Polynomial.degree_eq_natDegree h0] at hlt_d
          have : p.2.1.natDegree < α + β := by exact_mod_cast hlt_d
          omega
      exact ⟨hm1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hd1]; exact hnat_lt), hd1]⟩⟩
  have hbij : (∑ F₀ : Char2Chowla.Part16.MonicDeg m, g F₀.1) =
      ∑ top : Char2Chowla.Part16.MonicDeg (2 * K - 1),
        ∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), g (mkF₀ (top, rem)).1 := by
    rw [← Fintype.sum_prod_type']; symm
    refine Finset.sum_bij (fun p _ => mkF₀ p) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ⟨t₁, r₁⟩ _ ⟨t₂, r₂⟩ _ heq
      have hval : t₁.1 * Polynomial.X ^ (α + β) + r₁.1 = t₂.1 * Polynomial.X ^ (α + β) + r₂.1 := congrArg Subtype.val heq
      have hrem : r₁.1 = r₂.1 := by
        have hm : ∀ (t : Char2Chowla.Part16.MonicDeg (2 * K - 1)) (r : Polynomial.degreeLT (ZMod 2) (α + β)),
            (t.1 * Polynomial.X ^ (α + β) + r.1) %ₘ Polynomial.X ^ (α + β) = r.1 := fun t r => by
          have hm0 : (t.1 * Polynomial.X ^ (α + β)) %ₘ Polynomial.X ^ (α + β) = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr (dvd_mul_left _ _)
          rw [Polynomial.add_modByMonic, hm0, zero_add,
            (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr
              (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp r.2)]
        rw [← hm t₁ r₁, ← hm t₂ r₂, hval]
      exact Prod.ext (Subtype.ext (mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero)
        (by rw [hrem] at hval; exact add_right_cancel hval))) (Subtype.ext hrem)
    · intro F₀ _
      set t := F₀.1 /ₘ Polynomial.X ^ (α + β); set r := F₀.1 %ₘ Polynomial.X ^ (α + β)
      have hdiv : r + Polynomial.X ^ (α + β) * t = F₀.1 := Polynomial.modByMonic_add_div F₀.1 (Polynomial.X ^ (α + β))
      have hrm : r ∈ Polynomial.degreeLT (ZMod 2) (α + β) := by
        rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt F₀.1 (Polynomial.monic_X_pow (α + β))
        rwa [Polynomial.degree_X_pow] at this
      have ht0 : t ≠ 0 := fun h0 => by
        rw [h0, mul_zero, add_zero] at hdiv
        have hlt : F₀.1.degree < (α + β : WithBot ℕ) := hdiv ▸ Polynomial.mem_degreeLT.mp hrm
        rw [Polynomial.degree_eq_natDegree F₀.2.1.ne_zero, F₀.2.2] at hlt
        have : m < α + β := by exact_mod_cast hlt
        omega
      have htd : t.natDegree = 2 * K - 1 := by
        have hlt : r.degree < (Polynomial.X ^ (α + β) * t).degree := by
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ht0),
            Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow]
          exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hrm) (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
        have hd : F₀.1.natDegree = (Polynomial.X ^ (α + β) * t).natDegree := by
          rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt)]
        rw [F₀.2.2, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0,
          Polynomial.natDegree_X_pow] at hd; omega
      refine ⟨(⟨t, Char2Chowla.Part17a.monic_of_ne_zero ht0, htd⟩, ⟨r, hrm⟩), Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only [mkF₀]; rw [mul_comm, add_comm]; exact hdiv
  have hbox_eq : ∀ top : Char2Chowla.Part16.MonicDeg (2 * K - 1),
      (∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), g (mkF₀ (top, rem)).1) =
        ∑ x ∈ subBox α β (splitPair (mkF₀ (top, 0)).1), g (frobNormMap x) := fun top => by
    have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
    refine Finset.sum_bij (fun rem _ => splitPair (mkF₀ (top, 0)).1 + splitPair rem.1) ?_ ?_ ?_ ?_
    · intro rem _
      have hmem0 : splitPair rem.1 ∈ subBox α β 0 :=
        (mem_subBox_zero_iff_frobNormMap_mem hcase _).mpr (by rw [frobNormMap_splitPair]; exact rem.2)
      obtain ⟨δ, hδ, heq⟩ := Finset.mem_image.mp hmem0
      have hdeq : (δ.1.1, δ.2.1) = splitPair rem.1 := by simpa only [Prod.fst_zero, Prod.snd_zero, zero_add] using heq
      rw [← hdeq]; exact Finset.mem_image.mpr ⟨δ, hδ, rfl⟩
    · intro r₁ _ r₂ _ heq
      exact Subtype.ext (by rw [← frobNormMap_splitPair r₁.1, ← frobNormMap_splitPair r₂.1, add_left_cancel heq])
    · intro x hx
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hx
      have hδ0 : (δ.1.1, δ.2.1) ∈ subBox α β 0 := Finset.mem_image.mpr ⟨δ, hδ, by simp⟩
      exact ⟨⟨frobNormMap (δ.1.1, δ.2.1), (mem_subBox_zero_iff_frobNormMap_mem hcase _).mp hδ0⟩,
        Finset.mem_univ _, by rw [splitPair_frobNormMap]; rfl⟩
    · intro rem _; rw [frobNormMap_add, frobNormMap_splitPair, frobNormMap_splitPair]
      simp [mkF₀]
  rw [hbij, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  calc |∑ top : Char2Chowla.Part16.MonicDeg (2 * K - 1), ∑ rem : Polynomial.degreeLT (ZMod 2) (α + β), g (mkF₀ (top, rem)).1|
      ≤ ∑ top : Char2Chowla.Part16.MonicDeg (2 * K - 1),
          |∑ x ∈ subBox α β (splitPair (mkF₀ (top, 0)).1), g (frobNormMap x)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun top _ => by rw [hbox_eq top]))
    _ ≤ ∑ _top : Char2Chowla.Part16.MonicDeg (2 * K - 1), B * (2 : ℝ) ^ (m - (2 * K - 1)) :=
        Finset.sum_le_sum (fun top _ => hsub (mkF₀ (top, 0)))
    _ = (2 : ℝ) ^ (2 * K - 1) * (B * (2 : ℝ) ^ (m - (2 * K - 1))) := by
        simp [Char2Chowla.Part16.card_monic_deg_zmod2]
    _ = B * (2 : ℝ) ^ m := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (by omega)]

/-! ## §3. Even & Odd Full-Space Degree-`≤ 2` Fibre Bounds & Sarnak Theorems -/

private theorem evenMaxPhaseFibre_le_splitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) {m K j₀ : ℕ} (hK1 : 1 ≤ K) (h2Km : 4 * K ≤ m)
    (hH : shiftMaxDeg h + 1 ≤ m - K) {F₁ : Char2Chowla.Part16.MonicDeg (m - K)}
    (S : AdmissibleSplit h F₁.1 (m - (2 * K - 1)) j₀) :
    evenMaxPhaseFibre h m 2 F₁.1 ≤ splitVdCRhs S := by
  set T := {r : ℝ | ∃ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe 2 Φ ∧
    r = |evenTwistedFibreSum h m F₁.1 Φ| / (2 : ℝ) ^ m}
  have hne : T.Nonempty := ⟨|evenTwistedFibreSum h m F₁.1 (fun _ => 0)| / (2 : ℝ) ^ m,
    ⟨fun _ => 0, anf_mono (Nat.zero_le 2) (anf_const 0), rfl⟩⟩
  refine csSup_le hne ?_
  rintro r ⟨Φ, hΦ, rfl⟩
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvlt : (Char2Chowla.Part5.split1 (h i)).natDegree < m - K :=
      lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvlt)
    exact ⟨F₁.2.1.add_of_left hlt, by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvlt), F₁.2.2]; omega⟩
  refine abs_sum_monicDeg_real_le_subBox_avg hK1 (by omega)
    (fun F₀ => boolPhase Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2) *
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ))
    (splitVdCRhs S) (fun F₀_base => ?_)
  let m_box := m - (2 * K - 1)
  have hαβ : (m_box + 1) / 2 + m_box / 2 = m_box := by omega
  have hbal : (m_box + 1) / 2 = m_box / 2 ∨ (m_box + 1) / 2 = m_box / 2 + 1 := by omega
  let εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun v u => evenInfSign (F₀_base.1 + u) (F₁.1 + v)
  have hε_abs : ∀ v u, |εof v u| = 1 := fun _ _ => by unfold εof evenInfSign; split_ifs <;> norm_num
  have hsingle : ∀ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) (splitPair F₀_base.1),
      ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
        Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2) =
          εof v u * chiSingleHcan (F₁.1 + v) u x *
            ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v)),
              chiMultiP (F₁.1 + v) {u} P x := by
    intro x hx v hv u hu
    obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
    have hvi : Char2Chowla.Part5.split1 (h i) = v := (Finset.mem_filter.mp hi_f).2
    have hdeg_u : (Char2Chowla.Part5.split0 (h i)).natDegree < m :=
      lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).1 (by omega)
    have hdeg_v : v.natDegree < m - K := lt_of_le_of_lt (hvi ▸ (split_deg_le_shiftMaxDeg h i).2) (by omega)
    have hMb_deg : (F₁.1 + v).natDegree = m - K := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hdeg_v), F₁.2.2]
    have hFb_m : (F₀_base.1 + Char2Chowla.Part5.split0 (h i)).Monic :=
      F₀_base.2.1.add_of_left (by
        rw [Polynomial.degree_eq_natDegree F₀_base.2.1.ne_zero, F₀_base.2.2]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg_u))
    have hFb_d : (F₀_base.1 + Char2Chowla.Part5.split0 (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₀_base.2.2]; exact hdeg_u), F₀_base.2.2]
    have hdiff_lt : (frobNormMap x + F₀_base.1).natDegree < m_box := by
      have hx0 : x + splitPair F₀_base.1 ∈ subBox ((m_box + 1) / 2) (m_box / 2) 0 := by
        rw [mem_subBox_iff] at hx ⊢
        simp only [Prod.fst_zero, Prod.snd_zero, add_zero, Prod.fst_add, Prod.snd_add]; exact hx
      have hfm := (mem_subBox_zero_iff_frobNormMap_mem hbal _).mp hx0
      rw [frobNormMap_add, frobNormMap_splitPair, hαβ] at hfm
      by_cases h0 : frobNormMap x + F₀_base.1 = 0
      · rw [h0, Polynomial.natDegree_zero]; dsimp only [m_box]; omega
      · have hlt := Polynomial.mem_degreeLT.mp hfm
        rw [Polynomial.degree_eq_natDegree h0] at hlt; exact WithBot.coe_lt_coe.mp hlt
    have hrew_f : frobNormMap x + Char2Chowla.Part5.split0 (h i) =
        (F₀_base.1 + Char2Chowla.Part5.split0 (h i)) + (frobNormMap x + F₀_base.1) := by
      calc _ = (frobNormMap x + Char2Chowla.Part5.split0 (h i)) + (F₀_base.1 + F₀_base.1) := by
            rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    have hδ_deg : m + (frobNormMap x + F₀_base.1).natDegree ≤ 2 * (F₁.1 + v).natDegree := by
      rw [hMb_deg]; dsimp only [m_box] at hdiff_lt; omega
    exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2 x (εof v (Char2Chowla.Part5.split0 (h i)))
      (fun W hcop hW => by
        rw [hrew_f] at hcop hW ⊢
        exact muZMod2_frob_single_even hFb_m hFb_d (hM_pos v hv).1 (hM_pos v hv).2 (by rw [hMb_deg]; omega) hδ_deg hcop hW)
  exact subBox_twisted_le_splitVdCRhs hinj hM_pos (splitPair F₀_base.1) εof hε_abs hsingle S Φ hΦ

private theorem oddMaxPhaseFibre_le_splitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) {m j₀ : ℕ} (hH : shiftMaxDeg h + 1 ≤ m)
    {F₁ : Char2Chowla.Part16.MonicDeg m} (S : AdmissibleSplit h F₁.1 (m + 1) j₀) :
    oddMaxPhaseFibre h m 2 F₁.1 ≤ splitVdCRhs S := by
  set T := {r : ℝ | ∃ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe 2 Φ ∧
    r = |oddTwistedFibreSum h m F₁.1 Φ| / (2 : ℝ) ^ (m + 1)}
  have hne : T.Nonempty := ⟨|oddTwistedFibreSum h m F₁.1 (fun _ => 0)| / (2 : ℝ) ^ (m + 1),
    ⟨fun _ => 0, anf_mono (Nat.zero_le 2) (anf_const 0), rfl⟩⟩
  refine csSup_le hne ?_
  rintro r ⟨Φ, hΦ, rfl⟩
  have hM_pos : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvlt : (Char2Chowla.Part5.split1 (h i)).natDegree < m :=
      lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvlt)
    exact ⟨F₁.2.1.add_of_left hlt, by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvlt), F₁.2.2]; omega⟩
  set α := (m + 2) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hbij : oddTwistedFibreSum h m F₁.1 Φ =
      ∑ x ∈ subBox α β 0, boolPhase Φ (frobNormMap x ^ 2 + Polynomial.X * F₁.1 ^ 2) *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ) := by
    unfold oddTwistedFibreSum
    refine Finset.sum_bij (fun F₀ _ => splitPair F₀.1)
      (fun F₀ _ => (mem_subBox_zero_iff_frobNormMap_mem hbal _).mpr (by rw [frobNormMap_splitPair, hαβ]; exact F₀.2))
      (fun a _ b _ hab => Subtype.ext (splitPair_injective hab))
      (fun x hx => ⟨⟨frobNormMap x, by rw [← hαβ]; exact (mem_subBox_zero_iff_frobNormMap_mem hbal x).mp hx⟩,
        Finset.mem_univ _, splitPair_frobNormMap x⟩)
      (fun F₀ _ => by rw [frobNormMap_splitPair])
  let εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ := fun _ _ => oddInfSign m
  have hε_abs : ∀ v u, |εof v u| = 1 := fun _ _ => by unfold εof oddInfSign; split_ifs <;> norm_num
  have hsingle : ∀ x ∈ subBox α β 0, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2) =
        εof v u * chiSingleHcan (F₁.1 + v) u x *
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v)),
            chiMultiP (F₁.1 + v) {u} P x := by
    intro x hx v hv u hu
    obtain ⟨i, hi_f, rfl⟩ := Finset.mem_image.mp hu
    have hvi : Char2Chowla.Part5.split1 (h i) = v := (Finset.mem_filter.mp hi_f).2
    have hdeg_u : (Char2Chowla.Part5.split0 (h i)).natDegree ≤ m := le_trans (split_deg_le_shiftMaxDeg h i).1 (by omega)
    have hdeg_v : v.natDegree < m := lt_of_le_of_lt (hvi ▸ (split_deg_le_shiftMaxDeg h i).2) (by omega)
    have hMb_deg : (F₁.1 + v).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hdeg_v), F₁.2.2]
    have hx_deg : (frobNormMap x).natDegree ≤ m := by
      have hm := (mem_subBox_zero_iff_frobNormMap_mem hbal x).mp hx; rw [hαβ] at hm
      by_cases h0 : frobNormMap x = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · have hlt := Polynomial.mem_degreeLT.mp hm; rw [Polynomial.degree_eq_natDegree h0] at hlt
        have : (frobNormMap x).natDegree < m + 1 := WithBot.coe_lt_coe.mp hlt
        omega
    have hF0_le : (frobNormMap x + Char2Chowla.Part5.split0 (h i)).natDegree ≤ m :=
      (Polynomial.natDegree_add_le _ _).trans (max_le hx_deg hdeg_u)
    exact single_crt_split_of_sign (hM_pos v hv).1 (hM_pos v hv).2 x (oddInfSign m)
      (fun W hcop hW => muZMod2_frob_single_odd (by omega : 1 ≤ m) hF0_le (hM_pos v hv).1 hMb_deg hcop hW)
  rw [hbij, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1))]
  exact subBox_twisted_le_splitVdCRhs hinj hM_pos 0 εof hε_abs hsingle S Φ hΦ

/-- Generic degree-stratification helper turning slice bounds `C_sl * K / m` into a `degreeLT m` average bound. -/
theorem avg_degreeLT_of_slice_bounds {L : ℕ} (hL : 1 ≤ L) (f : ℕ → (ZMod 2)[X] → ℝ)
    (hf1 : ∀ m F₁, 0 ≤ f m F₁ ∧ f m F₁ ≤ 1) {C_sl : ℝ} (hCsl : 0 < C_sl)
    (hslice : ∀ m K : ℕ, 1 ≤ K → 20 * L * K ≤ m →
      (1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1 ≤
        C_sl * (K : ℝ) / (m : ℝ)) :
    ∃ M₀ : ℕ, ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f m F₁.1 ≤
        (2 * C_sl + 4 + (M₀ : ℝ)) / (m : ℝ) := by
  obtain ⟨M₀, _, hM0⟩ := Char2Chowla.Part24b2CR.exists_large_m_params L 0 0 hL
  refine ⟨M₀, fun m hm1 => ?_⟩
  have htriv : (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f m F₁.1 ≤ 1 := by
    calc _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _F₁ : Polynomial.degreeLT (ZMod 2) m, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (hf1 m F₁.1).2)) (by positivity)
      _ = 1 := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]
  by_cases hmM : m < M₀
  · refine htriv.trans ?_; rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), one_mul]
    have : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_of_lt hmM
    linarith
  · push Not at hmM
    have hdecomp : (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f m F₁.1 ≤
        1 / (2 : ℝ) ^ m + ∑ K ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ K *
          ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1) := by
      have hpart : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, f m F₁.1) =
          f m 0 + ∑ K ∈ Finset.Icc 1 m, ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Polynomial.degreeLT (ZMod 2) m))]
        congr 1
        have hfib : (Finset.univ.erase (0 : Polynomial.degreeLT (ZMod 2) m)).sum (fun F₁ => f m F₁.1) =
            ∑ K ∈ Finset.Icc 1 m, ∑ F₁ ∈ (Finset.univ.erase (0 : Polynomial.degreeLT (ZMod 2) m)).filter
              (fun F₁ => m - F₁.1.natDegree = K), f m F₁.1 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun F₁ : Polynomial.degreeLT (ZMod 2) m => m - F₁.1.natDegree)]
          intro F₁ hF₁
          have hne0 : F₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hF₁).1 (Subtype.ext h0)
          have hlt : F₁.1.natDegree < m := by
            have := Polynomial.mem_degreeLT.mp F₁.2; rw [Polynomial.degree_eq_natDegree hne0] at this
            exact WithBot.coe_lt_coe.mp this
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [hfib]; refine Finset.sum_congr rfl (fun K hK => ?_)
        have hK1 := (Finset.mem_Icc.mp hK).1; have hKm := (Finset.mem_Icc.mp hK).2
        symm
        have hlt_m : m - K < m := by omega
        refine Finset.sum_bij (fun F₁ _ => ⟨F₁.1, by
            rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
            exact WithBot.coe_lt_coe.mpr hlt_m⟩)
          (fun F₁ _ => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 => F₁.2.1.ne_zero (congrArg Subtype.val h0),
            Finset.mem_univ _⟩, by rw [F₁.2.2]; omega⟩)
          (fun a _ b _ h' => Subtype.ext (congrArg (Subtype.val : Polynomial.degreeLT (ZMod 2) m → (ZMod 2)[X]) h'))
          (fun F₁ hF₁ => by
            have hm := Finset.mem_filter.mp hF₁
            have hne0 : F₁.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hm.1).1 (Subtype.ext h0)
            have hlt : F₁.1.natDegree < m := by
              have := Polynomial.mem_degreeLT.mp F₁.2; rw [Polynomial.degree_eq_natDegree hne0] at this
              exact WithBot.coe_lt_coe.mp this
            exact ⟨⟨F₁.1, Char2Chowla.Part17a.monic_of_ne_zero hne0, by omega⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ => rfl)
      rw [hpart, mul_add, Finset.mul_sum]
      refine add_le_add (by rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right (hf1 m 0).2 (by positivity))
        (le_of_eq (Finset.sum_congr rfl (fun K hK => by
          have hKm := (Finset.mem_Icc.mp hK).2
          rw [← mul_assoc, _root_.one_div_pow, one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le hKm])))
    set K₀ := m / (20 * L)
    have hK0_le : K₀ ≤ m := Nat.div_le_self m (20 * L)
    have hK0_pos : 1 ≤ K₀ := (Nat.le_div_iff_mul_le (by positivity : 0 < 20 * L)).mpr (by omega)
    have hsplit : (∑ K ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ K *
          ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) =
        (∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K *
          ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) +
        (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K *
          ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun K h1 h2 => by
        have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega))]
      refine Finset.sum_congr ?_ (fun _ _ => rfl); ext K; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hhead : (∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K *
          ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) ≤ 2 * C_sl / (m : ℝ) := by
      calc _ ≤ ∑ K ∈ Finset.Icc 1 K₀, (1 / 2 : ℝ) ^ K * (C_sl * (K : ℝ) / (m : ℝ)) :=
            Finset.sum_le_sum (fun K hK => by
              have hm := Finset.mem_Icc.mp hK
              refine mul_le_mul_of_nonneg_left (hslice m K hm.1 ?_) (by positivity)
              exact (Nat.mul_le_mul_left (20 * L) hm.2).trans (Nat.mul_div_le m (20 * L)))
        _ = (C_sl / (m : ℝ)) * ∑ K ∈ Finset.Icc 1 K₀, (K : ℝ) * (1 / 2 : ℝ) ^ K := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ ≤ (C_sl / (m : ℝ)) * 2 := mul_le_mul_of_nonneg_left (Char2Chowla.Part24b2CR.sum_k_two_pow_neg_le K₀) (by positivity)
        _ = 2 * C_sl / (m : ℝ) := by ring
    have htail : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K *
          ((1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), f m F₁.1)) ≤ 1 / (m : ℝ) := by
      have hgeom_tail : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K) ≤ (1 / 2 : ℝ) ^ K₀ := by
        have hshift : (∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K) =
            (1 / 2 : ℝ) ^ (K₀ + 1) * ∑ j ∈ Finset.range (m - K₀), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun K _ => K - (K₀ + 1)) (fun K hK => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hK; omega))
            (fun a ha b hb h' => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
            (fun j hj => ⟨K₀ + 1 + j, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
            (fun K hK => by rw [← pow_add]; congr 1; have := Finset.mem_Icc.mp hK; omega)
        rw [hshift, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        rw [show (1 / 2 : ℝ) ^ (K₀ + 1) * (((1 / 2 : ℝ) ^ (m - K₀) - 1) / (1 / 2 - 1)) =
          (1 / 2 : ℝ) ^ K₀ * (1 - (1 / 2 : ℝ) ^ (m - K₀)) by rw [pow_succ]; ring]
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K₀ by positivity, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - K₀) by positivity]
      have hK0_inv : (1 / 2 : ℝ) ^ K₀ ≤ 1 / (m : ℝ) := by
        have h9 := (hM0 m m m hmM (by omega) (by omega) le_rfl).2.2.2.2.2.2.2.2
        rwa [_root_.zpow_neg, _root_.zpow_natCast, ← _root_.one_div, ← _root_.one_div_pow] at h9
      calc _ ≤ ∑ K ∈ Finset.Icc (K₀ + 1) m, (1 / 2 : ℝ) ^ K := Finset.sum_le_sum (fun K _ =>
              (mul_le_mul_of_nonneg_left (by
                calc _ ≤ (1 / (2 : ℝ) ^ (m - K)) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg (m - K), (1 : ℝ) :=
                      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (hf1 m F₁.1).2)) (by positivity)
                  _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]) (by positivity)).trans_eq (mul_one _))
        _ ≤ (1 / 2 : ℝ) ^ K₀ := hgeom_tail
        _ ≤ 1 / (m : ℝ) := hK0_inv
    have h0term : 1 / (2 : ℝ) ^ m ≤ 1 / (m : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.lt_two_pow_self.le)
    have : (2 * C_sl + 4 + (M₀ : ℝ)) / (m : ℝ) =
        2 * C_sl / (m : ℝ) + 1 / (m : ℝ) + 1 / (m : ℝ) + 2 / (m : ℝ) + (M₀ : ℝ) / (m : ℝ) := by ring
    linarith [show (0 : ℝ) ≤ (M₀ : ℝ) / (m : ℝ) by positivity, show (0 : ℝ) ≤ 2 / (m : ℝ) by positivity]

/-- **Theorem (Zero-Extra-Step Walsh & Quadratic ANF Sarnak Disjointness)**:
for every `L ≥ 1` and injective `h : Fin L → (ZMod 2)[X]`, `fibreMaxPhaseL1 h n 2 ≤ C / n` for all `n ≥ 1`. -/
theorem thm_sarnak_walsh_and_quad_disjointness (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → fibreMaxPhaseL1 h n 2 ≤ C / (n : ℝ) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := unified_regime_L1_bound hL h
  set M_H := 4 * shiftMaxDeg h + 20 * L + 20
  set C_sl : ℝ := C₀ + (M_H : ℝ)
  have hCsl_pos : 0 < C_sl := by positivity
  have hslice : ∀ m K : ℕ, 1 ≤ K → 20 * L * K ≤ m →
      (1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K), evenMaxPhaseFibre h m 2 F₁.1 ≤
        C_sl * (K : ℝ) / (m : ℝ) := by
    intro m K hK1 hKm
    by_cases hm_small : m < M_H
    · have h1 : (1 / (2 : ℝ) ^ (m - K)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (m - K),
          evenMaxPhaseFibre h m 2 F₁.1 ≤ 1 := by
        calc _ ≤ (1 / (2 : ℝ) ^ (m - K)) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg (m - K), (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (evenMaxPhaseFibre_bounds h m 2 F₁.1).2)) (by positivity)
          _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
      refine h1.trans ?_; rw [le_div_iff₀ (by exact_mod_cast (by nlinarith : 0 < m) : (0 : ℝ) < (m : ℝ)), one_mul]
      have hm_le : (m : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast le_of_lt hm_small
      have hK1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      dsimp only [C_sl]; nlinarith
    · push Not at hm_small
      have h20K : 20 * K ≤ m := by nlinarith
      have hb := hC₀ m (m - K) (m - (2 * K - 1)) K hK1 hKm (by omega) (by omega) (by omega) (by omega)
        (fun F₁ => evenMaxPhaseFibre h m 2 F₁.1)
        (fun F₁ => evenMaxPhaseFibre_bounds h m 2 F₁.1)
        (fun F₁ j₀ S => evenMaxPhaseFibre_le_splitVdCRhs hinj hK1 (by dsimp only [M_H] at hm_small; omega)
          (by dsimp only [M_H] at hm_small; omega) S)
      refine hb.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C_sl]; linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  obtain ⟨M₀, hEven⟩ := avg_degreeLT_of_slice_bounds hL (fun m F₁ => evenMaxPhaseFibre h m 2 F₁)
    (fun m F₁ => evenMaxPhaseFibre_bounds h m 2 F₁) hCsl_pos hslice
  set Ce : ℝ := 2 * C_sl + 4 + (M₀ : ℝ)
  set Co : ℝ := C₀ + (M_H : ℝ)
  have hOdd : ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ m) * ∑ F₁ : Char2Chowla.Part16.MonicDeg m, oddMaxPhaseFibre h m 2 F₁.1 ≤ Co / (m : ℝ) := by
    intro m hm1
    by_cases hm_small : m < M_H
    · have htriv : (1 / (2 : ℝ) ^ m) * ∑ F₁ : Char2Chowla.Part16.MonicDeg m, oddMaxPhaseFibre h m 2 F₁.1 ≤ 1 := by
        calc _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg m, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (oddMaxPhaseFibre_bounds h m 2 F₁.1).2)) (by positivity)
          _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
      refine htriv.trans ?_; rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ)), one_mul]
      have : (m : ℝ) ≤ (M_H : ℝ) := by exact_mod_cast le_of_lt hm_small
      dsimp only [Co]; linarith
    · push Not at hm_small
      have hb := hC₀ m m (m + 1) 1 le_rfl (by dsimp only [M_H] at hm_small; omega)
        (by omega) le_rfl le_rfl (by omega)
        (fun F₁ => oddMaxPhaseFibre h m 2 F₁.1)
        (fun F₁ => oddMaxPhaseFibre_bounds h m 2 F₁.1)
        (fun F₁ j₀ S => oddMaxPhaseFibre_le_splitVdCRhs hinj (by dsimp only [M_H] at hm_small; omega) S)
      simp only [Nat.cast_one, mul_one] at hb
      exact hb.trans (div_le_div_of_nonneg_right (by dsimp only [Co]; linarith) (Nat.cast_nonneg _))
  refine ⟨3 * max Ce Co + 2, by positivity, fun n hn1 => ?_⟩
  unfold fibreMaxPhaseL1
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hm1 : 1 ≤ n / 2 := by obtain ⟨k, hk⟩ := hev; omega
    have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
    refine (hEven (n / 2) hm1).trans ?_
    rw [div_le_div_iff₀ hhalf_pos (by positivity)]
    have h2 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by obtain ⟨k, hk⟩ := hev; exact_mod_cast (by omega : n ≤ 3 * (n / 2))
    nlinarith [le_max_left Ce Co, show 0 < Ce by dsimp only [Ce]; positivity]
  · rw [ite_eq_right hev]
    by_cases hn1' : n = 1
    · subst hn1'
      have htriv : (1 / (2 : ℝ) ^ 0) * ∑ F₁ : Char2Chowla.Part16.MonicDeg 0, oddMaxPhaseFibre h 0 2 F₁.1 ≤ 1 := by
        calc _ ≤ (1 / (2 : ℝ) ^ 0) * ∑ _F₁ : Char2Chowla.Part16.MonicDeg 0, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => (oddMaxPhaseFibre_bounds h 0 2 F₁.1).2)) (by positivity)
          _ = 1 := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]
      refine htriv.trans ?_; simp
      linarith [le_trans (by dsimp only [Ce]; positivity) (le_max_left Ce Co)]
    · have hm1 : 1 ≤ n / 2 := by omega
      have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
      refine (hOdd (n / 2) hm1).trans ?_
      rw [div_le_div_iff₀ hhalf_pos (by positivity)]
      have h3 : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n / 2))
      nlinarith [le_max_right Ce Co, show 0 < Co by dsimp only [Co]; positivity]

private theorem twistedAvg_even_le_fibre {L : ℕ} (h : Fin L → (ZMod 2)[X]) {n D : ℕ} (hev : Even n)
    (Φ : (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe D Φ) :
    |(1 / (2 : ℝ) ^ n) * ∑ F : Char2Chowla.Part16.MonicDeg n,
        boolPhase Φ F.1 * ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)| ≤
      (1 / (2 : ℝ) ^ (n / 2)) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2), evenMaxPhaseFibre h (n / 2) D F₁.1 := by
  set m := n / 2
  have h2m : n = 2 * m := by obtain ⟨k, hk⟩ := hev; omega
  have hbij : (∑ F : Char2Chowla.Part16.MonicDeg n, boolPhase Φ F.1 *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)) =
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, evenTwistedFibreSum h m F₁.1 Φ := by
    unfold evenTwistedFibreSum; rw [← Fintype.sum_prod_type']; symm
    refine Finset.sum_bij (fun p _ => ⟨p.2.1 ^ 2 + Polynomial.X * p.1.1 ^ 2, by
        have hsq := p.2.2.1.pow 2
        have hlt : (Polynomial.X * p.1.1 ^ 2).degree < (p.2.1 ^ 2).degree := by
          by_cases h0 : p.1.1 = 0
          · rw [h0]; simp [Polynomial.degree_eq_natDegree hsq.ne_zero]; exact WithBot.bot_lt_coe _
          · have hp1 : p.1.1.natDegree < m := by
              have := Polynomial.mem_degreeLT.mp p.1.2; rw [Polynomial.degree_eq_natDegree h0] at this
              exact WithBot.coe_lt_coe.mp this
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h0)),
              Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h0), Polynomial.natDegree_X,
              Polynomial.natDegree_pow, Polynomial.degree_eq_natDegree hsq.ne_zero, Polynomial.natDegree_pow, p.2.2.2]
            have hlt' : 1 + 2 * p.1.1.natDegree < 2 * m := by omega
            exact WithBot.coe_lt_coe.mpr hlt'
        exact ⟨hsq.add_of_left hlt, by
          rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt),
            Polynomial.natDegree_pow, p.2.2.2]; omega⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq => by
        have hv : b₁.1 ^ 2 + Polynomial.X * a₁.1 ^ 2 = b₂.1 ^ 2 + Polynomial.X * a₂.1 ^ 2 := congrArg Subtype.val heq
        obtain ⟨h1, h2⟩ := Char2Chowla.Part5.frobenius_split_unique (F := 0) hv
        exact Prod.ext (Subtype.ext h2) (Subtype.ext h1))
      (fun F _ => by
        have hF := Char2Chowla.Part5.frobenius_split_exists F.1
        have hdeg1 : Char2Chowla.Part5.split1 F.1 ∈ Polynomial.degreeLT (ZMod 2) m := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split1_eq]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        have hlc : F.1.coeff (2 * m) = 1 := by
          have hnd : F.1.natDegree = 2 * m := F.2.2.trans h2m
          rw [← hnd]; exact F.2.1.coeff_natDegree
        have hne0 : Char2Chowla.Part5.split0 F.1 ≠ 0 := fun h0 => by
          have h1 : (Char2Chowla.Part5.split0 F.1).coeff m = 0 := by rw [h0]; simp
          rw [Char2Chowla.Part17d.coeff_split0_eq, hlc] at h1; exact one_ne_zero h1
        have hd0 : (Char2Chowla.Part5.split0 F.1).natDegree = m := by
          have hle0 : (Char2Chowla.Part5.split0 F.1).natDegree ≤ m := by
            by_contra hgt; push Not at hgt
            have hnz : (Char2Chowla.Part5.split0 F.1).coeff (Char2Chowla.Part5.split0 F.1).natDegree ≠ 0 :=
              Polynomial.leadingCoeff_ne_zero.mpr hne0
            rw [Char2Chowla.Part17d.coeff_split0_eq] at hnz
            exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega))
          have hge0 : m ≤ (Char2Chowla.Part5.split0 F.1).natDegree :=
            Polynomial.le_natDegree_of_ne_zero (by rw [Char2Chowla.Part17d.coeff_split0_eq, hlc]; decide)
          omega
        exact ⟨(⟨Char2Chowla.Part5.split1 F.1, hdeg1⟩, ⟨Char2Chowla.Part5.split0 F.1, Char2Chowla.Part17a.monic_of_ne_zero hne0, hd0⟩),
          Finset.mem_univ _, Subtype.ext hF.symm⟩)
      (fun _ _ => rfl)
  rw [hbij, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
  calc (1 / (2 : ℝ) ^ n) * |∑ F₁ : Polynomial.degreeLT (ZMod 2) m, evenTwistedFibreSum h m F₁.1 Φ|
      ≤ (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |evenTwistedFibreSum h m F₁.1 Φ| / (2 : ℝ) ^ m := by
        rw [Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun F₁ _ => by rw [h2m, two_mul, pow_add]; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => by
        refine le_csSup ?_ ⟨Φ, hΦ, rfl⟩
        exact ⟨1, fun r ⟨Ψ, _, hr⟩ => by
          rw [hr, div_le_one (by positivity)]
          calc |evenTwistedFibreSum h m F₁.1 Ψ|
              ≤ ∑ F₀ : Char2Chowla.Part16.MonicDeg m,
                  |boolPhase Ψ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
                    ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _F₀ : Char2Chowla.Part16.MonicDeg m, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by
                  rw [abs_mul, abs_boolPhase, one_mul]; exact abs_prod_mu_le_one _)
            _ = (2 : ℝ) ^ m := by simp [Char2Chowla.Part16.card_monic_deg_zmod2]⟩)) (by positivity)

private theorem twistedAvg_odd_le_fibre {L : ℕ} (h : Fin L → (ZMod 2)[X]) {n D : ℕ} (hodd : ¬ Even n)
    (Φ : (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe D Φ) :
    |(1 / (2 : ℝ) ^ n) * ∑ F : Char2Chowla.Part16.MonicDeg n,
        boolPhase Φ F.1 * ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)| ≤
      (1 / (2 : ℝ) ^ (n / 2)) * ∑ F₁ : Char2Chowla.Part16.MonicDeg (n / 2), oddMaxPhaseFibre h (n / 2) D F₁.1 := by
  set m := n / 2
  have h2m1 : n = 2 * m + 1 := by obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd; omega
  have hbij : (∑ F : Char2Chowla.Part16.MonicDeg n, boolPhase Φ F.1 *
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)) =
      ∑ F₁ : Char2Chowla.Part16.MonicDeg m, oddTwistedFibreSum h m F₁.1 Φ := by
    unfold oddTwistedFibreSum; rw [← Fintype.sum_prod_type']; symm
    refine Finset.sum_bij (fun p _ => ⟨p.2.1 ^ 2 + Polynomial.X * p.1.1 ^ 2, by
        have hXm : (Polynomial.X * p.1.1 ^ 2).Monic := Polynomial.monic_X.mul (p.1.2.1.pow 2)
        have hXd : (Polynomial.X * p.1.1 ^ 2).natDegree = 2 * m + 1 := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 p.1.2.1.ne_zero),
            Polynomial.natDegree_X, Polynomial.natDegree_pow, p.1.2.2]; ring
        have hlt : (p.2.1 ^ 2).degree < (Polynomial.X * p.1.1 ^ 2).degree := by
          by_cases h0 : p.2.1 = 0
          · rw [h0]; simp [Polynomial.degree_eq_natDegree hXm.ne_zero]
          · have hp2 : p.2.1.natDegree < m + 1 := by
              have := Polynomial.mem_degreeLT.mp p.2.2; rw [Polynomial.degree_eq_natDegree h0] at this
              exact WithBot.coe_lt_coe.mp this
            rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0), Polynomial.natDegree_pow,
              Polynomial.degree_eq_natDegree hXm.ne_zero, hXd]
            have hlt' : 2 * p.2.1.natDegree < 2 * m + 1 := by omega
            exact WithBot.coe_lt_coe.mpr hlt'
        exact ⟨hXm.add_of_right hlt, by
          rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt), hXd]; omega⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq => by
        have hv : b₁.1 ^ 2 + Polynomial.X * a₁.1 ^ 2 = b₂.1 ^ 2 + Polynomial.X * a₂.1 ^ 2 := congrArg Subtype.val heq
        obtain ⟨h1, h2⟩ := Char2Chowla.Part5.frobenius_split_unique (F := 0) hv
        exact Prod.ext (Subtype.ext h2) (Subtype.ext h1))
      (fun F _ => by
        have hF := Char2Chowla.Part5.frobenius_split_exists F.1
        have hdeg0 : Char2Chowla.Part5.split0 F.1 ∈ Polynomial.degreeLT (ZMod 2) (m + 1) := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split0_eq]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        have hne1 : Char2Chowla.Part5.split1 F.1 ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by decide), mul_zero, add_zero] at hF
          have hle : (Char2Chowla.Part5.split0 F.1).natDegree ≤ m := by
            by_cases h0' : Char2Chowla.Part5.split0 F.1 = 0
            · rw [h0', Polynomial.natDegree_zero]; omega
            · have := Polynomial.mem_degreeLT.mp hdeg0; rw [Polynomial.degree_eq_natDegree h0'] at this
              have : (Char2Chowla.Part5.split0 F.1).natDegree < m + 1 := WithBot.coe_lt_coe.mp this
              omega
          have hd := congrArg Polynomial.natDegree hF; rw [F.2.2, Polynomial.natDegree_pow] at hd; omega
        have hd1 : (Char2Chowla.Part5.split1 F.1).natDegree = m := by
          have hle1 : (Char2Chowla.Part5.split1 F.1).natDegree ≤ m := by
            by_contra hgt; push Not at hgt
            have hnz : (Char2Chowla.Part5.split1 F.1).coeff (Char2Chowla.Part5.split1 F.1).natDegree ≠ 0 :=
              Polynomial.leadingCoeff_ne_zero.mpr hne1
            rw [Char2Chowla.Part17d.coeff_split1_eq] at hnz
            exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega))
          have hge1 : m ≤ (Char2Chowla.Part5.split1 F.1).natDegree := by
            have hlc : F.1.coeff (2 * m + 1) = 1 := by
              have hnd : F.1.natDegree = 2 * m + 1 := F.2.2.trans h2m1
              rw [← hnd]; exact F.2.1.coeff_natDegree
            exact Polynomial.le_natDegree_of_ne_zero (by rw [Char2Chowla.Part17d.coeff_split1_eq, hlc]; decide)
          omega
        exact ⟨(⟨Char2Chowla.Part5.split1 F.1, Char2Chowla.Part17a.monic_of_ne_zero hne1, hd1⟩,
          ⟨Char2Chowla.Part5.split0 F.1, hdeg0⟩), Finset.mem_univ _, Subtype.ext hF.symm⟩)
      (fun _ _ => rfl)
  rw [hbij, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
  calc (1 / (2 : ℝ) ^ n) * |∑ F₁ : Char2Chowla.Part16.MonicDeg m, oddTwistedFibreSum h m F₁.1 Φ|
      ≤ (1 / (2 : ℝ) ^ m) * ∑ F₁ : Char2Chowla.Part16.MonicDeg m, |oddTwistedFibreSum h m F₁.1 Φ| / (2 : ℝ) ^ (m + 1) := by
        rw [Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun F₁ _ => by
          rw [h2m1, show 2 * m + 1 = m + (m + 1) by ring, pow_add]; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => by
        refine le_csSup ?_ ⟨Φ, hΦ, rfl⟩
        exact ⟨1, fun r ⟨Ψ, _, hr⟩ => by
          rw [hr, div_le_one (by positivity)]
          calc |oddTwistedFibreSum h m F₁.1 Ψ|
              ≤ ∑ F₀ : Polynomial.degreeLT (ZMod 2) (m + 1),
                  |boolPhase Ψ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) *
                    ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i) : ℤ) : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _F₀ : Polynomial.degreeLT (ZMod 2) (m + 1), (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by
                  rw [abs_mul, abs_boolPhase, one_mul]; exact abs_prod_mu_le_one _)
            _ = (2 : ℝ) ^ (m + 1) := by simp [Char2Chowla.Part16.card_degreeLT_zmod2]⟩)) (by positivity)

theorem abs_twistedAvg_le_fibreMaxPhaseL1 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n D : ℕ)
    (Φ : (ZMod 2)[X] → ZMod 2) (hΦ : ANFDegreeLe D Φ) :
    |(1 / (2 : ℝ) ^ n) * ∑ F : Char2Chowla.Part16.MonicDeg n,
        boolPhase Φ F.1 * ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)| ≤
      fibreMaxPhaseL1 h n D := by
  unfold fibreMaxPhaseL1
  by_cases hev : Even n
  · rw [ite_eq_left hev]; exact twistedAvg_even_le_fibre h hev Φ hΦ
  · rw [ite_eq_right hev]; exact twistedAvg_odd_le_fibre h hev Φ hΦ

/-- **Corollary**: Full-space `L^∞` Walsh spectrum `‖f̂_h‖_{ℓ^∞} ≪_h 1 / n`. -/
theorem cor_fullspace_walsh_linfty (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ γ : (ZMod 2)[X] →+ ZMod 2,
      |walshCoeff h n γ| ≤ C / (n : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := thm_sarnak_walsh_and_quad_disjointness L hL h hinj
  exact ⟨C, hCpos, fun n hn1 γ =>
    (abs_twistedAvg_le_fibreMaxPhaseL1 h n 2 γ (anf_mono (by decide) (anf_addHom γ))).trans (hC n hn1)⟩

end Char2Chowla.Part25b2
