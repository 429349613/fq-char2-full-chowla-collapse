/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part24b2CRegimeBounds

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24b2CS: Admissible Splits, Greedy Bin-Pack Builders & Regime 0–2 Density Bounds

Provides the canonical AdmissibleSplit bridge to Part24b1.prop_multifibre_vdc,
the greedy bin-packing builder buildSplitOfTarget, numeric VdC bound splitVdCRhs_le_of_params,
and the unified density bounds for Regimes 0, 1, 2, and 4B-i.
Every declaration is <= 155 lines and depends only on propext, Classical.choice, Quot.sound.
-/

namespace Char2Chowla.Part24b2CS

open Polynomial Finset
open Char2Chowla.Part24a1
open Char2Chowla.Part24a2
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open scoped Classical

/-! ## §2. Admissible Split & Shared Even/Odd VdC Bridge -/

/-- An admissible coprime partition `(R, Bs, Qstar)` of the fibre moduli `F₁ + v` (`v ∈ fibreShifts h`). -/
structure AdmissibleSplit {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X])
    (m_box j₀ : ℕ) where
  R : (ZMod 2)[X]
  Bs : List (ZMod 2)[X]
  Qstar : (ZMod 2)[X]
  hRm : R.Monic
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : badShiftPoly h ∣ R
  hsqfR : ∀ v ∈ fibreShifts h, Char2Chowla.Part17a.sqfullPart (F₁ + v) ∣ R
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
  hQ_large : ∀ P ∈ Char2Chowla.Part17a.irredSupp Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ Char2Chowla.Part17a.irredSupp B, j₀ < P.natDegree
  hcover : ∀ v ∈ fibreShifts h, ∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)),
    P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Bs.prod * Qstar),
    ∃ v ∈ fibreShifts h, P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))

/-- Abstract numeric VdC RHS associated to an `AdmissibleSplit` (independent of sub-box center `x₀`). -/
noncomputable def splitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]}
    {m_box j₀ : ℕ} (S : AdmissibleSplit h F₁ m_box j₀) : ℝ :=
  let t := S.Bs.length
  let k := 3 * t + 1
  let ω := (Char2Chowla.Part17a.irredSupp S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (S.Bs[r.1]), (2 : ℝ) ^ (-(P.natDegree : ℤ))
  let diagT := (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (2 : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

theorem subBox_avg_le_splitVdCRhs {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {F₁ : (ZMod 2)[X]} (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : (ZMod 2)[X] × (ZMod 2)[X])
    (εof : (ZMod 2)[X] → (ZMod 2)[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) x₀, ∀ v ∈ fibreShifts h, ∀ u ∈ uShiftsAt h v,
      Char2Chowla.Part5.muZMod2 ((frobNormMap x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcan (F₁ + v) u x *
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v)),
            chiMultiP (F₁ + v) {u} P x)
    (S : AdmissibleSplit h F₁ m_box j₀) :
    (|∑ x ∈ subBox ((m_box + 1) / 2) (m_box / 2) x₀,
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| : ℝ) ≤
      splitVdCRhs S * (2 : ℝ) ^ m_box := by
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
  have hsum_abs : |∑ x ∈ subBox α β x₀,
      ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)| = |subBoxSum data| := by
    have hprod_fin : ∀ x, (S.Bs.map (fun B => chiProd Mof Uof B x)).prod =
        ∏ r : Fin S.Bs.length, chiProd Mof Uof (S.Bs[r.1]) x := fun x => by
      rw [← List.prod_ofFn]; congr 1
      apply List.ext_getElem (by simp) (fun i h1 h2 => by simp)
    have hsum_eq : (∑ x ∈ subBox α β x₀,
        ∏ i : Fin L, Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) =
        ε * subBoxSum data := by
      unfold subBoxSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hfac x hx, hprod_fin x]; dsimp only [data]; ring
    rw [hsum_eq, abs_mul, hε1, one_mul]
  have hvdc := prop_multifibre_vdc data
  have hmBox : data.mBox = m_box := hαβ
  have hpow_le : ((|subBoxSum data| : ℝ) / (2 : ℝ) ^ m_box) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
    simpa [hmBox] using hvdc
  have hE_nn : 0 ≤ data.E_ind := by
    unfold FibreSplitData.E_ind
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))
  have hroot : (|subBoxSum data| : ℝ) / (2 : ℝ) ^ m_box ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
    have hle := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0),
      Real.rpow_one] at hle
    exact hle
  have hsum_absR : |∑ x ∈ subBox α β x₀,
      ∏ i : Fin L, (Char2Chowla.Part5.muZMod2 (frobNormMap x ^ 2 + Polynomial.X * F₁ ^ 2 + h i) : ℝ)| =
      (|subBoxSum data| : ℝ) := by exact_mod_cast hsum_abs
  rw [hsum_absR, ← div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m_box)]
  refine hroot.trans_eq ?_
  unfold splitVdCRhs FibreSplitData.E_ind FibreSplitData.diagTerm FibreSplitData.divTerm
    FibreSplitData.stabTerm FibreSplitData.walshTerm FibreSplitData.maxBinInv FibreSplitData.omegaStar
    FibreSplitData.kSteps
  simp only [hmBox]; rfl


/-- Large non-bad simple primes across all shifted fibres `F₁ + v` (`v ∈ fibreShifts h`). -/
noncomputable def largePrimes {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) (j₀ : ℕ) :
    Finset (ZMod 2)[X] :=
  (fibreShifts h).biUnion (fun v =>
    (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter
      (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h)))

/-- Absorbed small/bad/squarefull modulus `R(F₁)`. -/
noncomputable def smallBadMod {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) (j₀ : ℕ) :
    (ZMod 2)[X] :=
  badShiftPoly h *
    (∏ v ∈ fibreShifts h, Char2Chowla.Part17a.sqfullPart (F₁ + v)) *
    (∏ P ∈ (fibreShifts h).biUnion (fun v =>
      (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter
        (fun P => P.natDegree ≤ j₀)), P)

private theorem sum_biUnion_nat_le {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

theorem irredSupp_prod_primes_aux (T : Finset (ZMod 2)[X]) (hpr : ∀ P ∈ T, Prime P) :
    Char2Chowla.Part17a.irredSupp (∏ P ∈ T, P) = T := by
  have hmon : (∏ P ∈ T, P).Monic :=
    Polynomial.monic_prod_of_monic T _ (fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hpr P hP).ne_zero)
  ext P; constructor
  · intro hP
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
    have hPdvd := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr hmon.ne_zero).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
    obtain ⟨Q, hQT, hPQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hPpr hPdvd
    rwa [Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (hpr Q hQT) hPQ]
  · intro hPT
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
      ((Char2Chowla.Part17a.dvd_iff_mult_pos (hpr P hPT) hmon.ne_zero).mp (Finset.dvd_prod_of_mem _ hPT)))

theorem sqfreePart_eq_prod_irredSupp_aux (F : (ZMod 2)[X]) :
    Char2Chowla.Part17a.sqfreePart F = ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F), P := by
  rw [Char2Chowla.Part17a.sqfreePart_eq_prod_filter,
    irredSupp_prod_primes_aux _ (fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1)]

theorem squarefree_of_monic_prod_primes_aux (T : Finset (ZMod 2)[X])
    (hpr : ∀ P ∈ T, Prime P) : Squarefree (∏ P ∈ T, P) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hapr := hpr a (Finset.mem_insert_self a S)
    have hSpr : ∀ P ∈ S, Prime P := fun P hP => hpr P (Finset.mem_insert_of_mem hP)
    have hS0 : (∏ P ∈ S, P) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun Q hQ => (hSpr Q hQ).ne_zero)
    have hcop : IsCoprime a (∏ P ∈ S, P) := IsCoprime.prod_right (fun Q hQ =>
      hapr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        ha (by rwa [Char2Chowla.Part17a.prime_dvd_prime_eq hapr (hSpr Q hQ) hd])))
    intro x hx
    by_contra hnu
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hx; exact mul_ne_zero hapr.ne_zero hS0 (zero_dvd_iff.mp hx)
    obtain ⟨p, hpirr, hpx⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
    have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
    have hp2 : p * p ∣ a * ∏ P ∈ S, P := dvd_trans (mul_dvd_mul hpx hpx) hx
    rcases hp.dvd_or_dvd (dvd_trans (dvd_mul_right p p) hp2) with hpa | hpS
    · have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hp hapr hpa; subst heq
      have hdivS : p ∣ ∏ P ∈ S, P := (mul_dvd_mul_iff_left hp.ne_zero).mp hp2
      exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hdivS)
    · have hcpa : IsCoprime (p * p) a := by
        have h1 : IsCoprime p a := hp.irreducible.coprime_iff_not_dvd.mpr (fun hpa => by
          have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hp hapr hpa; subst heq
          exact hp.not_isUnit (hcop.isUnit_of_dvd' dvd_rfl hpS))
        exact h1.mul_left h1
      exact hp.not_isUnit (ih hSpr p (hcpa.dvd_of_dvd_mul_left hp2))

theorem smallBadMod_props {L : ℕ} (h : Fin L → (ZMod 2)[X]) {F₁ : (ZMod 2)[X]} {j₀ hstar D₀ : ℕ}
    (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic)
    (hsqf : ∀ v ∈ fibreShifts h, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShifts h, (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀) :
    (smallBadMod h F₁ j₀).Monic ∧
    (smallBadMod h F₁ j₀).natDegree ≤ (badShiftPoly h).natDegree + L * hstar + L * D₀ ∧
    badShiftPoly h ∣ smallBadMod h F₁ j₀ ∧
    (∀ v ∈ fibreShifts h, Char2Chowla.Part17a.sqfullPart (F₁ + v) ∣ smallBadMod h F₁ j₀) ∧
    (∀ P ∈ largePrimes h F₁ j₀, IsCoprime P (smallBadMod h F₁ j₀)) := by
  set V := fibreShifts h
  set Usm := V.biUnion (fun v => (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter
    (fun P => P.natDegree ≤ j₀))
  have hsq_mon : ∀ v ∈ V, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).Monic := fun v _ =>
    Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero _)
  have hU_pr : ∀ P ∈ Usm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ Usm, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hU_pr P hP).ne_zero
  have hRmon : (smallBadMod h F₁ j₀).Monic :=
    ((badShiftPoly_monic h).mul (Polynomial.monic_prod_of_monic V _ hsq_mon)).mul
      (Polynomial.monic_prod_of_monic Usm _ hU_mon)
  have hdeg_le : (smallBadMod h F₁ j₀).natDegree ≤ (badShiftPoly h).natDegree + L * hstar + L * D₀ := by
    unfold smallBadMod
    have h1 : (∏ v ∈ V, Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic V _ hsq_mon]
      calc _ ≤ ∑ _v ∈ V, hstar := Finset.sum_le_sum (fun v hv => hsqf v hv)
        _ = V.card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
    have h2 : (∏ P ∈ Usm, P).natDegree ≤ L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic Usm _ hU_mon]
      calc ∑ P ∈ Usm, P.natDegree
          ≤ ∑ v ∈ V, ∑ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter
              (fun P => P.natDegree ≤ j₀), P.natDegree := sum_biUnion_nat_le V _ Polynomial.natDegree
        _ ≤ ∑ _v ∈ V, D₀ := Finset.sum_le_sum (fun v hv => by
            have hsm_deg : (j0SmoothSqf j₀ (F₁ + v)).natDegree =
                ∑ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁ + v))).filter
                  (fun P => P.natDegree ≤ j₀), P.natDegree := by
              unfold j0SmoothSqf
              exact Polynomial.natDegree_prod_of_monic _ _ (fun P hP =>
                Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero)
            rw [← hsm_deg]; exact hsm v hv)
        _ = V.card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * D₀ := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
    calc (badShiftPoly h * (∏ v ∈ V, Char2Chowla.Part17a.sqfullPart (F₁ + v)) * ∏ P ∈ Usm, P).natDegree
        ≤ (badShiftPoly h * ∏ v ∈ V, Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree + (∏ P ∈ Usm, P).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (badShiftPoly h).natDegree + (∏ v ∈ V, Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree + (∏ P ∈ Usm, P).natDegree :=
          Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ _ := by omega
  have hcop : ∀ P ∈ largePrimes h F₁ j₀, IsCoprime P (smallBadMod h F₁ j₀) := by
    intro P hP
    obtain ⟨v, hv, hPmem⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPsf, hPgt, hPnb⟩ := Finset.mem_filter.mp hPmem
    have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    unfold smallBadMod at hd
    rcases hPpr.dvd_or_dvd hd with h1 | h3
    · rcases hPpr.dvd_or_dvd h1 with hbad | hsq
      · exact hPnb hbad
      · obtain ⟨w, hw, hPw⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hPpr hsq
        have hM0 := (hM_pos w hw).ne_zero
        have hPw2 : P ^ 2 ∣ F₁ + w := by
          rw [Char2Chowla.Part17a.sqfullPart_eq_prod_filter] at hPw
          obtain ⟨Q, hQm, hPQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hPpr hPw
          have hQf := Finset.mem_filter.mp hQm
          have hQpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hQf.1
          have hPQ' : P ∣ Q ^ Char2Chowla.Part17a.mult (F₁ + w) Q := hPQ
          have hPQ1 : P ∣ Q := hPpr.dvd_of_dvd_pow hPQ'
          have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hPpr hQpr hPQ1
          subst heq
          have hge2 : 2 ≤ Char2Chowla.Part17a.mult (F₁ + w) P := by
            have hpos := Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hQf.1; have hne1 := hQf.2; omega
          exact (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPpr hM0 2).mpr hge2
        by_cases hvw : v = w
        · subst hvw
          have hm1 := (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPsf).2
          have hm2 := (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPpr hM0 2).mp hPw2
          omega
        · have hPv : P ∣ F₁ + v := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hM_pos v hv).ne_zero).mpr
            (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPsf).1)
          have hPw1 : P ∣ F₁ + w := dvd_trans ⟨P, by ring⟩ hPw2
          have hsum : v + w = (F₁ + v) + (F₁ + w) := by
            linear_combination -F₁ * Char2Chowla.Part17d.two_eq_zero_poly
          exact hPnb (dvd_trans (hsum ▸ dvd_add hPv hPw1) (dvd_badShiftPoly_of_ne_fibre hv hw hvw))
    · obtain ⟨Q, hQ, hPQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hPpr h3
      have hQdeg : Q.natDegree ≤ j₀ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  refine ⟨hRmon, hdeg_le, dvd_mul_of_dvd_left (dvd_mul_right _ _) _, fun v hv =>
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hv) _) _, hcop⟩

/-- Construct an `AdmissibleSplit` from any target subset `T ⊆ largePrimes h F₁ j₀` whose
complement elements all have `deg ≤ m_box - j₀`, using `greedyBinPack (m_box - j₀)`. -/
noncomputable def buildSplitOfTarget {L : ℕ} (h : Fin L → (ZMod 2)[X]) {F₁ : (ZMod 2)[X]}
    {m_box j₀ hstar D₀ : ℕ}
    (hM_pos : ∀ v ∈ fibreShifts h, (F₁ + v).Monic)
    (hsqf : ∀ v ∈ fibreShifts h, (Char2Chowla.Part17a.sqfullPart (F₁ + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShifts h, (j0SmoothSqf j₀ (F₁ + v)).natDegree ≤ D₀)
    (hRcap : 2 * ((badShiftPoly h).natDegree + L * hstar + L * D₀) + 2 ≤ m_box)
    {T : Finset (ZMod 2)[X]} (hTsub : T ⊆ largePrimes h F₁ j₀)
    (hTge : (m_box + 1) / 2 ≤ ∑ P ∈ T, P.natDegree) (hTlt : (∑ P ∈ T, P.natDegree) < m_box)
    (hT1 : 1 ≤ ∑ P ∈ T, P.natDegree)
    (hrest_cap : ∀ P ∈ largePrimes h F₁ j₀ \ T, P.natDegree + j₀ ≤ m_box) :
    AdmissibleSplit h F₁ m_box j₀ :=
  let R := smallBadMod h F₁ j₀
  let Ps := (largePrimes h F₁ j₀ \ T).toList
  let Bs := greedyBinPack (m_box - j₀) Ps
  let Qstar := ∏ P ∈ T, P
  have hRp := smallBadMod_props h hM_pos hsqf hsm
  have hLpr : ∀ P ∈ largePrimes h F₁ j₀, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  have hLmon : ∀ P ∈ largePrimes h F₁ j₀, P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hLpr P hP).ne_zero
  have hPsmem : ∀ P ∈ Ps, P ∈ largePrimes h F₁ j₀ \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hLpr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hLmon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hLmon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hLmon P (hTsub hP))
  have hQirred : Char2Chowla.Part17a.irredSupp Qstar = T := by
    ext P; constructor
    · intro hP
      have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have hPdvd := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr hQmon.ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
      obtain ⟨Q, hQT, hPQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hPpr hPdvd
      rwa [Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (hLpr Q (hTsub hQT)) hPQ]
    · intro hPT
      have hPpr := hLpr P (hTsub hPT)
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
        ((Char2Chowla.Part17a.dvd_iff_mult_pos hPpr hQmon.ne_zero).mp (Finset.dvd_prod_of_mem _ hPT)))
  have hQsqf : Squarefree Qstar :=
    squarefree_of_monic_prod_primes_aux T (fun P hP => hLpr P (hTsub hP))
  have hQR : IsCoprime Qstar R :=
    IsCoprime.prod_left (fun P hP => hRp.2.2.2.2 P (hTsub hP))
  have hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar :=
    greedyBinPack_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (Char2Chowla.Part17a.prime_dvd_prime_eq (hPs_pr P hP) (hLpr Q (hTsub hQ)) hd))))
  { R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRp.1, hRdeg := by have hRd : R.natDegree ≤ (badShiftPoly h).natDegree + L * hstar + L * D₀ := hRp.2.1; omega,
    hbadR := hRp.2.2.1, hsqfR := hRp.2.2.2.1,
    hBs_mon := greedyBinPack_monic hPs_mon,
    hBs_pw := greedyBinPack_pairwise_coprime hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPack_isCoprime_of_all (fun P hP => hRp.2.2.2.2 P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := hBsQ,
    hBs_deg := fun B hB => by
      have hle := greedyBinPack_cap hPs_mon (fun P hP => by
        have := hrest_cap P (hPsmem P hP); omega) B hB
      have hj : j₀ ≤ m_box := by
        by_cases hemp : largePrimes h F₁ j₀ \ T = ∅
        · have : Ps = [] := by simp [Ps, hemp]
          simp [Bs, this, greedyBinPack] at hB
        · obtain ⟨P, hP⟩ := Finset.nonempty_iff_ne_empty.mpr hemp; have := hrest_cap P hP; omega
      omega,
    hQmon := hQmon, hQsqf := hQsqf, hQR := hQR,
    hQdeg_ge := by rw [hQdeg]; exact hTge, hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2.1,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPack_irredSupp_subset hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2.1,
    hcover := fun v hv P hP => by
      by_cases h1 : P.natDegree ≤ j₀
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · by_cases h2 : P ∣ badShiftPoly h
        · left; exact dvd_trans h2 hRp.2.2.1
        · have hPl : P ∈ largePrimes h F₁ j₀ := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega, h2⟩⟩
          by_cases hPT : P ∈ T
          · right; right; exact Finset.dvd_prod_of_mem _ hPT
          · right; left; rw [greedyBinPack_prod]
            exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩))
    hsub := fun P hP => by
      have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have hBpm : Bs.prod.Monic := by
        rw [greedyBinPack_prod]
        have aux : ∀ l : List (ZMod 2)[X], (∀ Q ∈ l, Q.Monic) → l.prod.Monic := fun l => by
          induction l with
          | nil => intro _; exact Polynomial.monic_one
          | cons Q rest ih => intro hm; exact (hm Q List.mem_cons_self).mul (ih (fun R hR => hm R (List.mem_cons_of_mem Q hR)))
        exact aux Ps hPs_mon
      have hPdvd := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr (hBpm.mul hQmon).ne_zero).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
      have hPl : P ∈ largePrimes h F₁ j₀ := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPack_prod] at hB
          have aux : ∀ l : List (ZMod 2)[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨R, hR, hPR⟩ := ih h2; exact ⟨R, List.mem_cons_of_mem Q hR, hPR⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := Char2Chowla.Part17a.prime_dvd_finset_prod hPpr hQ
          rw [Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (hLpr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }

private theorem splitVdCRhs_tail_root_le {L m k : ℕ} (hL : 1 ≤ L) (hm1 : 1 ≤ m)
    (hk_le : k ≤ 6 * L + 1) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let A_tail := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) +
      Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)))
    A_tail ^ (1 / ((2 ^ k : ℕ) : ℝ)) ≤ Ctail / (m : ℝ) := by
  intro E₀ Ctail A_tail
  have h2k_le : 2 ^ k ≤ 2 ^ (6 * L + 1) := Nat.pow_le_pow_right (by norm_num) hk_le
  have h4pow : 4 * 2 ^ (6 * L + 1) = 2 ^ (6 * L + 3) := by
    rw [show 6 * L + 3 = (6 * L + 1) + 2 by omega, pow_add]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_exp : (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 * (2 ^ k) : ℕ) : ℤ)) := by
    rw [show (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) = (m : ℝ) ^ (1 + -(E₀ : ℤ)) by
      rw [zpow_add₀ hm_pos.ne', zpow_one], ← Real.rpow_intCast, ← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le hm1R (by
      have hle : 2 * 2 ^ k + 1 ≤ E₀ := by dsimp only [E₀]; omega
      have hleR : ((2 * 2 ^ k + 1 : ℕ) : ℝ) ≤ (E₀ : ℝ) := by exact_mod_cast hle
      push_cast at hleR ⊢; linarith)
  have hsq_m : Real.sqrt ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ≤ (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    refine (Real.sqrt_le_sqrt hm_exp).trans_eq ?_
    rw [Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_intCast]
    congr 1; push_cast; ring
  have h1 : A_tail ≤ Ctail * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
    have hsq_c : Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ)) ≤ 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 1 := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) := by
        have h1' : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast Nat.one_le_two_pow
        have h2' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        nlinarith
      exact (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
    have hpart1 : (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * ((m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ≤
        (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
      refine mul_le_mul_of_nonneg_left (hm_exp.trans ?_) (by positivity)
      rw [← Real.rpow_intCast, ← Real.rpow_intCast]
      exact Real.rpow_le_rpow_of_exponent_le hm1R (by
        have hle : 2 ^ k ≤ 2 * 2 ^ k := by omega
        have hleR : ((2 ^ k : ℕ) : ℝ) ≤ ((2 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hle
        push_cast at hleR ⊢; linarith)
    have hpart2 : Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) ≤
        (2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 1) * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) := by
      rw [mul_assoc (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ)), Real.sqrt_mul (by positivity)]
      exact mul_le_mul hsq_c hsq_m (Real.sqrt_nonneg _) (by positivity)
    dsimp only [A_tail, Ctail]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ)) by positivity]
  have hC1 : 1 ≤ Ctail := by
    dsimp only [Ctail]
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) := by positivity
    linarith
  calc A_tail ^ (1 / ((2 ^ k : ℕ) : ℝ))
      ≤ (Ctail * (m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = Ctail ^ (1 / ((2 ^ k : ℕ) : ℝ)) * ((m : ℝ) ^ (-((2 ^ k : ℕ) : ℤ))) ^ (1 / ((2 ^ k : ℕ) : ℝ)) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ Ctail * (1 / (m : ℝ)) := mul_le_mul
        ((Real.rpow_le_rpow_of_exponent_le hC1 (div_le_one_of_le₀
          (by exact_mod_cast Nat.one_le_two_pow) (by positivity))).trans_eq (Real.rpow_one _))
        (by
          rw [← Real.rpow_intCast, ← Real.rpow_mul hm_pos.le]
          conv_rhs => rw [one_div, ← Real.rpow_neg_one]
          refine le_of_eq (congrArg ((m : ℝ) ^ ·) ?_); push_cast; field_simp)
        (by positivity) (by positivity)
    _ = Ctail / (m : ℝ) := by ring

private theorem splitVdCRhs_inner_bounds_aux {L m m_box j₀ : ℕ} (hL : 1 ≤ L)
    {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]} (S : AdmissibleSplit h F₁ m_box j₀)
    (ht : S.Bs.length ≤ 2 * L)
    (hsumB : (∑ r : Fin S.Bs.length, (Char2Chowla.Part17a.irredSupp (S.Bs[r.1])).card) ≤ L * m)
    (hωm : (Char2Chowla.Part17a.irredSupp S.Qstar).card ≤ m)
    (hRgap : m_box / 14 ≤ m_box - 2 * S.R.natDegree)
    (hj0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hgap : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ))) :
    let E₀ : ℕ := 2 ^ (6 * L + 3) + 8
    let t := S.Bs.length
    let k := 3 * t + 1
    let r := m_box - S.Qstar.natDegree
    let ω := (Char2Chowla.Part17a.irredSupp S.Qstar).card
    (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (S.Bs[i.1]), (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) ∧
    (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
      (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
        ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) +
          (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
            (fun i => (2 : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ)))) ≤
      (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ)) * (m : ℝ) ^ (-(E₀ : ℤ)) ∧
    (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) +
      ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) ≤
      (1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℤ)) := by
  intro E₀ t k r ω
  have hk_le : k ≤ 6 * L + 1 := by dsimp only [k, t]; omega
  have h2k_le : 2 ^ k ≤ 2 ^ (6 * L + 1) := Nat.pow_le_pow_right (by norm_num) hk_le
  refine ⟨?_, ?_, ?_⟩
  · have hsum_le : (∑ i : Fin t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (S.Bs[i.1]), (2 : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((L * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) := by
      calc _ ≤ ∑ i : Fin t, ∑ _P ∈ Char2Chowla.Part17a.irredSupp (S.Bs[i.1]), (2 : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := S.hB_large _ (List.getElem_mem i.2) P hP
              rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (le_of_lt hPgt))))
        _ = ((∑ i : Fin t, (Char2Chowla.Part17a.irredSupp (S.Bs[i.1])).card : ℕ) : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((L * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (6 * L + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (((L * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le (Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  · have hmaxB_le : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
        (fun i => (2 : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
      have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
          (fun i => (2 : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.fold_insert ha]; refine max_le ?_ ih
          have hBd := S.hBs_deg _ (List.getElem_mem a.2)
          have h1 : (2 : ℝ) ^ (-(m_box - (S.Bs[a.1]).natDegree : ℤ)) ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) := by
            have hsub : (-(↑m_box - ↑(S.Bs[a.1]).natDegree : ℤ)) = -((m_box - (S.Bs[a.1]).natDegree : ℕ) : ℤ) := by omega
            rw [hsub, _root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
          exact h1.trans hj0
      exact aux Finset.univ
    have hRterm : (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) ≤ (m : ℝ) ^ (-(E₀ : ℤ)) := by
      have hsub : (-(↑m_box - 2 * ↑S.R.natDegree : ℤ)) = -((m_box - 2 * S.R.natDegree : ℕ) : ℤ) := by
        have := S.hRdeg; omega
      have h1 : (2 : ℝ) ^ (-((m_box - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) := by
        rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hRgap)
      rw [hsub]; exact h1.trans hgap
    have hωR : (ω : ℝ) ≤ (m : ℝ) := by exact_mod_cast hωm
    have h2kR : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast h2k_le
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h1 : (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) :=
      mul_le_mul hωR hj0 (by positivity) (by positivity)
    have hfold_nn : (0 : ℝ) ≤ (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
        (fun i => (2 : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ))) := by
      have haux : ∀ s : Finset (Fin t), (0 : ℝ) ≤ s.fold max (0 : ℝ)
          (fun i => (2 : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ))) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
      exact haux Finset.univ
    have h2 : (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
        ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) +
          (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
            (fun i => (2 : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ)))) ≤
        (m : ℝ) * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (3 * (m : ℝ) ^ (-(E₀ : ℤ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hωR h2kR (by positivity) (by positivity)) (by positivity))
        (by linarith)
        (by linarith [hfold_nn, show (0 : ℝ) ≤ (2 : ℝ) ^ (-(j₀ : ℤ)) by positivity,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) by positivity]) (by positivity)
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * L + 1) := by exact_mod_cast Nat.one_le_two_pow
      nlinarith
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) by positivity]
  · have hsub : (-(↑m_box - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by have := S.hQdeg_lt; dsimp only [r]; omega
    rw [hsub, show (2 : ℝ) ^ (-(r : ℤ)) + ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(r : ℤ)) =
      (1 + ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℤ)) by ring]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (pow_le_pow_left₀ (show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (L : ℝ) by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show k + 1 ≤ 6 * L + 2 by omega)) (by positivity)) ω)) (by positivity)

/-- Numeric upper bound on `splitVdCRhs S` when `S.Bs.length ≤ 2 * L`, separating the `m^{-1}` tail
from the `2^{-(m_box - deg Q_*)/2^{6L+2}}` main term. -/
theorem splitVdCRhs_le_of_params {L m m_box j₀ : ℕ} (hL : 1 ≤ L) (hm1 : 1 ≤ m)
    {h : Fin L → (ZMod 2)[X]} {F₁ : (ZMod 2)[X]} (S : AdmissibleSplit h F₁ m_box j₀)
    (ht : S.Bs.length ≤ 2 * L)
    (hsumB : (∑ r : Fin S.Bs.length, (Char2Chowla.Part17a.irredSupp (S.Bs[r.1])).card) ≤ L * m)
    (hωm : (Char2Chowla.Part17a.irredSupp S.Qstar).card ≤ m)
    (hRgap : m_box / 14 ≤ m_box - 2 * S.R.natDegree)
    (hj0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ)))
    (hgap : (2 : ℝ) ^ (-((m_box / 14 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 3) + 8 : ℕ) : ℤ))) :
    let Ctail : ℝ := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) + 4
    let r := m_box - S.Qstar.natDegree
    let ω := (Char2Chowla.Part17a.irredSupp S.Qstar).card
    splitVdCRhs S ≤ Ctail / (m : ℝ) +
      ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℤ))) ^ (1 / ((2 ^ (3 * S.Bs.length + 2) : ℕ) : ℝ)) := by
  intro Ctail r ω
  set E₀ : ℕ := 2 ^ (6 * L + 3) + 8
  set t := S.Bs.length; set k := 3 * t + 1
  have hk_le : k ≤ 6 * L + 1 := by dsimp only [k, t]; omega
  obtain ⟨hE_le, hdiv_stab, hdiag_walsh⟩ := splitVdCRhs_inner_bounds_aux hL S ht hsumB hωm hRgap hj0 hgap
  set A_tail := (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) ^ 2 * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)) +
    Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ)))
  set B_main := Real.sqrt ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℤ)))
  have hbase_nn : 0 ≤ (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ Char2Chowla.Part17a.irredSupp (S.Bs[i.1]), (2 : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) +
        (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
        (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (2 : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))) :=
    add_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg (by norm_num) _))))
      (Real.sqrt_nonneg _)
  have h2k_ne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k (by norm_num))
  have hrad_le : (splitVdCRhs S) ^ (2 ^ k) ≤ A_tail + B_main := by
    unfold splitVdCRhs
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn, one_div_mul_cancel h2k_ne, Real.rpow_one]
    have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := fun a b ha hb => by
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
    have hsq_split : Real.sqrt ((2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ)) +
        (ω : ℝ) * (2 : ℝ) ^ (-(j₀ : ℤ)) +
        (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((2 : ℝ) ^ (-(j₀ : ℤ)) + (2 : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (2 : ℝ) ^ (-(m_box - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (2 : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))) ≤
        Real.sqrt (4 * (2 : ℝ) ^ (6 * L + 1) * (L : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E₀ : ℤ))) + B_main :=
      (Real.sqrt_le_sqrt (by linarith)).trans (hsqrt_add _ _ (by positivity) (by positivity))
    linarith
  have hroot := vdc_root_le_sum (x := splitVdCRhs S) (A := A_tail) (B := B_main) (k := k)
    (by unfold splitVdCRhs; exact Real.rpow_nonneg hbase_nn _) (by positivity) (by positivity) hrad_le
  have hB_eq : B_main ^ (1 / ((2 ^ k : ℕ) : ℝ)) =
      ((1 + ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ ω) * (2 : ℝ) ^ (-(r : ℤ))) ^
        (1 / ((2 ^ (3 * t + 2) : ℕ) : ℝ)) := by
    dsimp only [B_main]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    congr 1; dsimp only [k]; rw [pow_succ]; push_cast; ring
  have hA_le := splitVdCRhs_tail_root_le hL hm1 hk_le
  linarith

theorem greedyBinPack_largePrimes_bounds {L m d m_box K_eff j₀ : ℕ}
    (hL : 1 ≤ L) (hKm : 20 * L * K_eff ≤ m) (hmb : m / 2 ≤ m_box)
    (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff) (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4)
    (h : Fin L → (ZMod 2)[X]) (F₁ : Char2Chowla.Part16.MonicDeg d)
    (hM_mon : ∀ v ∈ fibreShifts h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = d)
    (T : Finset (ZMod 2)[X]) :
    (greedyBinPack (m_box - j₀) (largePrimes h F₁.1 j₀ \ T).toList).length ≤ 2 * L ∧
    (∑ r : Fin (greedyBinPack (m_box - j₀) (largePrimes h F₁.1 j₀ \ T).toList).length,
      (Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) (largePrimes h F₁.1 j₀ \ T).toList)[r.1])).card) ≤
      L * m := by
  set V := fibreShifts h
  set Ps := (largePrimes h F₁.1 j₀ \ T).toList
  have hLpr : ∀ P ∈ largePrimes h F₁.1 j₀, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPm).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP =>
    Char2Chowla.Part17a.monic_of_ne_zero (hLpr P (Finset.mem_sdiff.mp (Finset.mem_toList.mp hP)).1).ne_zero
  have hdeg_sum : (Ps.map Polynomial.natDegree).sum ≤ L * d := by
    have h1 : (Ps.map Polynomial.natDegree).sum = ∑ P ∈ largePrimes h F₁.1 j₀ \ T, P.natDegree := by
      rw [Finset.sum_eq_multiset_sum]; dsimp only [Ps]
      rw [← Finset.coe_toList, Multiset.map_coe, Multiset.sum_coe]
    rw [h1]
    calc ∑ P ∈ largePrimes h F₁.1 j₀ \ T, P.natDegree
        ≤ ∑ P ∈ largePrimes h F₁.1 j₀, P.natDegree := Finset.sum_le_sum_of_subset Finset.sdiff_subset
      _ ≤ ∑ v ∈ V, ∑ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v))).filter
            (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPoly h)), P.natDegree :=
          sum_biUnion_nat_le V _ Polynomial.natDegree
      _ ≤ ∑ _v ∈ V, d := Finset.sum_le_sum (fun v hv => by
          set Ssf := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart (F₁.1 + v))
          have hsf_deg : (∑ P ∈ Ssf, P.natDegree) ≤ d := by
            have hprod_deg : (∏ P ∈ Ssf, P).natDegree = ∑ P ∈ Ssf, P.natDegree :=
              Polynomial.natDegree_prod_of_monic Ssf _ (fun P hP =>
                Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.prime_of_mem_irredSupp hP).ne_zero)
            have hdvd : (∏ P ∈ Ssf, P) ∣ F₁.1 + v := by
              rw [← sqfreePart_eq_prod_irredSupp_aux (F₁.1 + v)]
              conv_rhs => rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart (hM_mon v hv).1.ne_zero]
              exact dvd_mul_right _ _
            rw [← hprod_deg, ← (hM_mon v hv).2]; exact Polynomial.natDegree_le_of_dvd hdvd (hM_mon v hv).1.ne_zero
          exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hsf_deg)
      _ = V.card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * d := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
  have hlen : (greedyBinPack (m_box - j₀) Ps).length ≤ 2 * L :=
    card_greedyBinPack_le_two_mul_s hL hPs_mon (by
      have hd_le : d ≤ m_box + 2 * K_eff := by omega
      have h2mb : m ≤ 2 * m_box + 1 := by omega
      have h4mb : 4 * (m_box / 4) ≤ m_box := by omega
      have hmb_j0 : j₀ ≤ m_box := by nlinarith
      have hLd : 2 * (L * d) ≤ 2 * L * m_box + 4 * L * K_eff := by nlinarith
      have hsub : (2 * L + 1) * (m_box - j₀ + 1) + (2 * L + 1) * j₀ = (2 * L + 1) * (m_box + 1) := by
        rw [← Nat.mul_add]; congr 1; omega
      have h3 : 2 * (L * d) < (2 * L + 1) * (m_box - j₀ + 1) := by nlinarith
      omega)
  have hcard : (∑ r : Fin (greedyBinPack (m_box - j₀) Ps).length,
      (Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) Ps)[r.1])).card) ≤ L * m := by
    have hstep : ∀ i : Fin (greedyBinPack (m_box - j₀) Ps).length,
        (Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) Ps)[i.1])).card ≤
          ((greedyBinPack (m_box - j₀) Ps)[i.1]).natDegree := fun i => by
      have hBm := greedyBinPack_monic hPs_mon _ (List.getElem_mem i.2)
      have hpr : ∀ P ∈ Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) Ps)[i.1]), Prime P :=
        fun P hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
      have hprod_dvd : (∏ P ∈ Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) Ps)[i.1]), P) ∣
          (greedyBinPack (m_box - j₀) Ps)[i.1] := by
        rw [Char2Chowla.Part17a.prod_primes_dvd_iff _ hpr]
        intro P hP; exact (Char2Chowla.Part17a.dvd_iff_mult_pos (hpr P hP) hBm.ne_zero).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
      have hle := Polynomial.natDegree_le_of_dvd hprod_dvd hBm.ne_zero
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hpr P hP).ne_zero)] at hle
      have hcard_le : (Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) Ps)[i.1])).card ≤
          ∑ P ∈ Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) Ps)[i.1]), P.natDegree := by
        calc (Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) Ps)[i.1])).card
            = ∑ _P ∈ Char2Chowla.Part17a.irredSupp ((greedyBinPack (m_box - j₀) Ps)[i.1]), 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hpr P hP).irreducible)
      exact hcard_le.trans hle
    calc _ ≤ ∑ i : Fin (greedyBinPack (m_box - j₀) Ps).length, ((greedyBinPack (m_box - j₀) Ps)[i.1]).natDegree :=
          Finset.sum_le_sum (fun i _ => hstep i)
      _ = ((greedyBinPack (m_box - j₀) Ps).map Polynomial.natDegree).sum := by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem (by simp) (fun i _ _ => by simp)
      _ = (Ps.map Polynomial.natDegree).sum := greedyBinPack_deg_sum hPs_mon
      _ ≤ L * m := hdeg_sum.trans (Nat.mul_le_mul_left L hdm)
  exact ⟨hlen, hcard⟩

private theorem regime2_union_density_aux {L m d m_box K_eff j₀ : ℕ}
    (hL : 1 ≤ L) (hK1 : 1 ≤ K_eff) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4) (hj0_sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ))
    {h : Fin L → (ZMod 2)[X]} (hv_lt_d : ∀ v ∈ fibreShifts h, v.natDegree < d) :
    let V := fibreShifts h
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
        (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
          (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ d ≤
      2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) := by
  intro V Creg2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hK1R : (1 : ℝ) ≤ (K_eff : ℝ) := by exact_mod_cast hK1
  set Bcap := d - m_box + j₀
  have hK20 : 20 * K_eff ≤ m := by nlinarith
  have h3j0 : 3 * j₀ ≤ m_box / 4 := by nlinarith
  have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
      ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree)) ⊆
      ((V ×ˢ V).filter (fun p => p.1 ≠ p.2)).biUnion (fun p =>
        (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
          (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))) := fun F₁ hF₁ => by
    have hF1' : ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree) := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hF₁
    obtain ⟨v₁, hv₁, v₂, hv₂, hne, ⟨P₁, hP₁, h1⟩, ⟨P₂, hP₂, h2⟩⟩ := hF1'
    refine Finset.mem_biUnion.mpr ⟨(v₁, v₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩, ?_⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
      ⟨⟨P₁, hP₁, by dsimp only [Bcap]; omega⟩, ⟨P₂, hP₂, by dsimp only [Bcap]; omega⟩⟩
  have hden_nat : m ≤ 16 * ((d - 2 * Bcap) / 4 - 1) := by dsimp only [Bcap]; omega
  have hden_pos : (0 : ℝ) < (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < (d - 2 * Bcap) / 4 - 1)
  have hfrac : ((Bcap + 1 : ℕ) : ℝ) ^ 2 / (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 ≤ 2560 * (K_eff : ℝ) / (m : ℝ) := by
    have hden : (m : ℝ) / 16 ≤ (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]; exact_mod_cast (by omega : m ≤ ((d - 2 * Bcap) / 4 - 1) * 16)
    have hnum : ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ 10 * (m : ℝ) * (K_eff : ℝ) := by
      have h1 : ((Bcap + 1 : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) + ((j₀ : ℝ) + 1) := by
        exact_mod_cast (by dsimp only [Bcap]; omega : Bcap + 1 ≤ 2 * K_eff + (j₀ + 1))
      have hKmR : (K_eff : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : K_eff ≤ m)
      have hsq_add : (2 * (K_eff : ℝ) + ((j₀ : ℝ) + 1)) ^ 2 ≤ 8 * (K_eff : ℝ) ^ 2 + 2 * ((j₀ : ℝ) + 1) ^ 2 := by
        nlinarith [sq_nonneg (2 * (K_eff : ℝ) - ((j₀ : ℝ) + 1))]
      have h1sq : ((Bcap + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * (K_eff : ℝ) + ((j₀ : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [hj0_sq, hK1R, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
    have hden_sq : (m : ℝ) ^ 2 / 256 ≤ (((d - 2 * Bcap) / 4 - 1 : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hden 2; linarith
    rw [div_le_div_iff₀ (pow_pos hden_pos 2) hm_pos]; nlinarith [show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
  have hcov_card : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
      ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
        (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
        (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))).card : ℝ) ≤
      ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
        (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
          (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ) := by
    have hle := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hleR := (Nat.cast_le (α := ℝ)).mpr hle
    rw [Nat.cast_sum] at hleR
    refine le_trans (le_of_eq ?_) (hleR.trans (le_of_eq ?_))
    · congr 2
    · refine Finset.sum_congr rfl (fun _ _ => by congr 2; ext F₁; simp)
  calc _ ≤ (∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
            (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
            (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ)) / (2 : ℝ) ^ d :=
        div_le_div_of_nonneg_right hcov_card (by positivity)
    _ = ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
            (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.1), d - Bcap ≤ P₁.natDegree) ∧
            (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + p.2), d - Bcap ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ d :=
        Finset.sum_div _ _ _
    _ ≤ ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
          (64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
            (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)) * (2560 * (K_eff : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum (fun p hp => by
          have hpm := Finset.mem_filter.mp hp; have hpp := Finset.mem_product.mp hpm.1
          refine (regime2_density_bound hpm.2 (hv_lt_d p.1 hpp.1) (hv_lt_d p.2 hpp.2) (Bcap := Bcap) (by dsimp only [Bcap]; omega)).trans ?_
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hfrac (by have := eulerFacSq_nonneg (p.1 + p.2); positivity))
    _ = 2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) := by rw [← Finset.sum_mul]; dsimp only [Creg2]; ring

theorem regime012_4bi_density_bounds {L m d m_box K_eff j₀ hstar D₀ : ℕ}
    (hL : 1 ≤ L) (hK1 : 1 ≤ K_eff) (hm100 : 100 * L + 100 ≤ m) (hKm : 20 * L * K_eff ≤ m)
    (hmb : m / 2 ≤ m_box) (hmd : m_box ≤ d + 1) (hdm : d ≤ m) (hgap : d + 1 - m_box ≤ 2 * K_eff)
    (hj0_cap : (2 * L + 1) * j₀ ≤ m_box / 4) (hj0_sq : ((j₀ : ℝ) + 1) ^ 2 ≤ (m : ℝ))
    (h2hst : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk0 : (2 : ℝ) ^ (-(1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) * (D₀ : ℝ)) *
      Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ ((1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    {h : Fin L → (ZMod 2)[X]} (hv_lt_d : ∀ v ∈ fibreShifts h, v.natDegree < d)
    {v₀ : (ZMod 2)[X]} (hv₀ : v₀ ∈ fibreShifts h) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) ((p.1 + p.2).natDegree + 1))).card : ℝ) *
        (2 : ℝ) ^ (p.1 + p.2).natDegree * eulerFacSq (p.1 + p.2)
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        ∃ v ∈ V, hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ∨
          D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤ (L : ℝ) * (Csqf + 1) / (m : ℝ) ∧
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        ∃ v ∈ V, ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
      6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) ∧
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        ∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧
          (∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₁), m_box - j₀ ≤ P₁.natDegree) ∧
          (∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₂), m_box - j₀ ≤ P₂.natDegree))).card : ℝ) / (2 : ℝ) ^ d ≤
      2560 * Creg2 * (K_eff : ℝ) / (m : ℝ) ∧
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        ∃ P₁ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀), ∃ P₂ ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v₀),
          P₁ ≠ P₂ ∧ m_box / 3 ≤ P₁.natDegree ∧ m_box / 3 ≤ P₂.natDegree ∧
            m_box ≤ P₁.natDegree + P₂.natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
      72 * (K_eff : ℝ) / (m : ℝ) := by
  intro V Csqf Creg2
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmb_pos : (0 : ℝ) < (m_box : ℝ) := by exact_mod_cast (by omega : 0 < m_box)
  have hmb3_pos : (0 : ℝ) < ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m_box / 3)
  refine ⟨?_, ?_, regime2_union_density_aux hL hK1 hm100 hKm hmb hmd hdm hgap hj0_cap hj0_sq hv_lt_d, ?_⟩
  · have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        ∃ v ∈ V, hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree ∨ D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree) ⊆
        V.biUnion (fun v =>
          ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree)) ∪
          ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree))) := fun F₁ hF₁ => by
      obtain ⟨v, hv, h1 | h2⟩ := (Finset.mem_filter.mp hF₁).2
      · exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)⟩
      · exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)⟩
    have hper : ∀ v ∈ V, ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree)).card : ℝ) +
        (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree)).card : ℝ)) / (2 : ℝ) ^ d ≤ (Csqf + 1) / (m : ℝ) := fun v hv => by
      set e := monicDegShiftEquiv (hv_lt_d v hv)
      have hsh : ∀ (P : (ZMod 2)[X] → Prop) [DecidablePred P],
          ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ => P (F₁.1 + v))).card =
          ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun M => P M.1)).card := fun P _ =>
        Finset.card_bij (fun F₁ _ => e F₁) (fun F₁ hF₁ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF₁).2⟩)
          (fun _ _ _ _ h' => e.injective h') (fun M hM => ⟨e.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have heq : (e.symm M).1 + v = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
            rw [heq]; exact (Finset.mem_filter.mp hM).2⟩, e.apply_symm_apply M⟩)
      rw [add_div, hsh (fun M => hstar < (Char2Chowla.Part17a.sqfullPart M).natDegree),
        hsh (fun M => D₀ < (j0SmoothSqf j₀ M).natDegree)]
      have h1 := (sqfull_monicDeg_tail d hstar).trans (mul_le_mul_of_nonneg_left h2hst (sq_nonneg _))
      have h2 := (rankin_j0_smooth_tail d j₀ D₀ (α := 1 / (2 * ((2 ^ (6 * L + 3) + 8 : ℕ) : ℝ))) (by positivity)).trans hrk0
      have h1' : Csqf * (1 / (m : ℝ) ^ 2) ≤ Csqf / (m : ℝ) := by
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [show Csqf / (m : ℝ) = Csqf * (1 / (m : ℝ)) by ring]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hm_pos (show (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith)) (sq_nonneg _)
      dsimp only [Csqf] at h1' ⊢; rw [add_div]; linarith
    calc _ ≤ ∑ v ∈ V, ((((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => hstar < (Char2Chowla.Part17a.sqfullPart (F₁.1 + v)).natDegree)).card : ℝ) +
          (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => D₀ < (j0SmoothSqf j₀ (F₁.1 + v)).natDegree)).card : ℝ)) / (2 : ℝ) ^ d := by
          rw [← Finset.sum_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_union_le _ _)))
      _ ≤ (V.card : ℝ) * ((Csqf + 1) / (m : ℝ)) := (Finset.sum_le_sum hper).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ (L : ℝ) * (Csqf + 1) / (m : ℝ) := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)
  · have hcov : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        ∃ v ∈ V, ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree) ⊆
        V.biUnion (fun v => (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)) := fun F₁ hF₁ => by
      have hF1' : ∃ v ∈ V, ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree := by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hF₁
      obtain ⟨v, hv, P, hP, hPm⟩ := hF1'
      refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ⟨P, hP, hPm⟩
    have hcov_card : (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter (fun F₁ =>
        ∃ v ∈ V, ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) ≤
        ∑ v ∈ V, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
          (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) := by
      have hleR := (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)
      rw [Nat.cast_sum] at hleR
      refine le_trans (le_of_eq (by congr 2)) (hleR.trans (le_of_eq ?_))
      exact Finset.sum_congr rfl (fun _ _ => by congr 2; ext F₁; simp)
    calc _ ≤ (∑ v ∈ V, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ)) / (2 : ℝ) ^ d :=
          div_le_div_of_nonneg_right hcov_card (by positivity)
      _ = ∑ v ∈ V, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
            (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) / (2 : ℝ) ^ d :=
          Finset.sum_div _ _ _
      _ ≤ (V.card : ℝ) * (6 * (K_eff : ℝ) / (m : ℝ)) := by
          have hper1 : ∀ v ∈ V, (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
              (fun F₁ => ∃ P ∈ Char2Chowla.Part17a.irredSupp (F₁.1 + v), m_box ≤ P.natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
              6 * (K_eff : ℝ) / (m : ℝ) := fun v hv =>
            (card_monicDeg_exists_prime_ge_le (hv_lt_d v hv) (by omega)).trans (by
              rw [div_le_div_iff₀ hmb_pos hm_pos]
              have h1 : ((d + 1 - m_box : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) := by exact_mod_cast hgap
              have h2 : (m : ℝ) ≤ 3 * (m_box : ℝ) := by exact_mod_cast (by omega : m ≤ 3 * m_box)
              nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity])
          exact (Finset.sum_le_sum hper1).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) := by
          rw [show 6 * (L : ℝ) * (K_eff : ℝ) / (m : ℝ) = (L : ℝ) * (6 * (K_eff : ℝ) / (m : ℝ)) by ring]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity)
  · refine (card_monicDeg_two_primes_sum_ge_le (hv_lt_d v₀ hv₀) (by omega)).trans ?_
    rw [div_le_div_iff₀ (pow_pos hmb3_pos 2) hm_pos]
    have hK20 : 20 * K_eff ≤ m := by nlinarith
    have h1 : ((d + 1 - m_box : ℕ) : ℝ) ≤ 2 * (K_eff : ℝ) := by exact_mod_cast hgap
    have h5d : 5 * (d : ℝ) ≤ 6 * (m_box : ℝ) := by exact_mod_cast (by omega : 5 * d ≤ 6 * m_box)
    have h5m : 5 * (m : ℝ) ≤ 11 * (m_box : ℝ) := by exact_mod_cast (by omega : 5 * m ≤ 11 * m_box)
    have h3mb : 3 * (m_box : ℝ) ≤ 10 * ((m_box / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * m_box ≤ 10 * (m_box / 3))
    have hdm_prod : 25 * ((d : ℝ) * (m : ℝ)) ≤ 66 * (m_box : ℝ) ^ 2 := by nlinarith
    have hmb_sq : 9 * (m_box : ℝ) ^ 2 ≤ 100 * ((m_box / 3 : ℕ) : ℝ) ^ 2 := by nlinarith
    have hdm_le : (d : ℝ) * (m : ℝ) ≤ 36 * ((m_box / 3 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith [show (0 : ℝ) ≤ (d : ℝ) * (m : ℝ) by positivity, show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]


end Char2Chowla.Part24b2CS
