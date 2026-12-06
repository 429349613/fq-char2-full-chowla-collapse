/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part19bFibreVdCExponentOne
import Char2Chowla.Part20bCaseBAndAllDegExpOne
import Char2Chowla.Part21a3RestrictedEvenL1
import Char2Chowla.Part22b1HypercubeFibreVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 22b2: General Good-Fibre Trichotomy & Even-Degree Hypercube `L¹` Assembly at Exponent `1`

This module formalizes the general `d`-dependent cutoff parameters (`j0d`, `Lambdad`, `LambdaOddd`),
the general good-fibre trichotomy (`good_fibre_trichotomy_general`), the asymptotic parameter
inequalities (`param_inequalities_d`), and the unconditional elementary even-degree hypercube `L¹`
fibre bound at exponent `1` (`even_hypercube_l1_expOne`, NO `ε`, NO Chebotarev/Weil) over
`(ZMod 2)[X]` for every `d ≥ 1` and every `d`-dimensional `𝔽₂`-subspace `V ⊆ (ZMod 2)[X]`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part22b2

open Polynomial Finset
open Char2Chowla.Part22a1
open Char2Chowla.Part22b1

/-! ## §1. `d`-dependent cutoff parameters and general good-fibre trichotomy -/

section ParametersAndTrichotomy

open scoped Classical

/-- Cutoff `j₀(d, m) = ⌈γ_d · log m / log 2⌉` with `γ_d = 2^{d+2} + 4`. -/
noncomputable def j0d (d m : ℕ) : ℕ :=
  Nat.ceil ((hyperGamma d : ℝ) * Real.log (m : ℝ) / Real.log 2)

/-- Even-degree threshold `Λ(d, m) = ⌊m/2⌋ - K₀(m) - j₀(d, m)`. -/
noncomputable def Lambdad (d m : ℕ) : ℕ :=
  m / 2 - Char2Chowla.Part19b.K0 m - j0d d m

/-- Odd-degree threshold `Λ'(d, m) = ⌊m/2⌋ - j₀(d, m)`. -/
noncomputable def LambdaOddd (d m : ℕ) : ℕ :=
  m / 2 - j0d d m

private lemma insertByDeg_perm (P : (ZMod 2)[X]) (l : List (ZMod 2)[X]) :
    (Char2Chowla.Part19b.insertByDeg P l).Perm (P :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons Q qs ih =>
    unfold Char2Chowla.Part19b.insertByDeg; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons Q).trans (List.Perm.swap P Q qs)

private lemma sortByDeg_perm (l : List (ZMod 2)[X]) :
    (Char2Chowla.Part19b.sortByDeg l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons P ps ih => exact (insertByDeg_perm P _).trans (ih.cons P)

private lemma insertByDeg_pairwise (P : (ZMod 2)[X]) {l : List (ZMod 2)[X]}
    (hl : l.Pairwise (fun A B => A.natDegree ≤ B.natDegree)) :
    (Char2Chowla.Part19b.insertByDeg P l).Pairwise (fun A B => A.natDegree ≤ B.natDegree) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons Q qs ih =>
    unfold Char2Chowla.Part19b.insertByDeg
    rcases List.pairwise_cons.mp hl with ⟨hQ, hqs⟩
    split_ifs with hPQ
    · exact List.pairwise_cons.mpr ⟨fun R hR => by
        rcases List.mem_cons.mp hR with rfl | hR'
        · exact hPQ
        · exact le_trans hPQ (hQ R hR'), hl⟩
    · refine List.pairwise_cons.mpr ⟨fun R hR => ?_, ih hqs⟩
      rcases List.mem_cons.mp ((insertByDeg_perm P qs).subset hR) with rfl | hR'
      · omega
      · exact hQ R hR'

private lemma sortByDeg_pairwise (l : List (ZMod 2)[X]) :
    (Char2Chowla.Part19b.sortByDeg l).Pairwise (fun A B => A.natDegree ≤ B.natDegree) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons P ps ih => exact insertByDeg_pairwise P ih

private lemma list_prod_monic_and_deg (l : List (ZMod 2)[X]) (hl : ∀ P ∈ l, P.Monic) :
    l.prod.Monic ∧ l.prod.natDegree = (l.map Polynomial.natDegree).sum := by
  induction l with
  | nil => simp
  | cons P ps ih =>
    have h1 := ih (fun Q hQ => hl Q (List.mem_cons_of_mem P hQ))
    have hPm := hl P List.mem_cons_self
    exact ⟨hPm.mul h1.1, by rw [List.prod_cons, Polynomial.natDegree_mul hPm.ne_zero h1.1.ne_zero, h1.2]; simp⟩

/-- **General good-fibre trichotomy** parameterized by arbitrary `(j0Val, LamVal, B)`
(serving both even and odd degrees for every `d ≥ 1`). -/
theorem good_fibre_trichotomy_general {F₁ B : (ZMod 2)[X]} {j0Val LamVal hstarVal : ℕ}
    (hF₁ : F₁ ≠ 0) (hB : B ≠ 0)
    (hh : (Char2Chowla.Part17a.sqfullPart F₁).natDegree ≤ hstarVal)
    (hC2 : hstarVal + B.natDegree < LamVal)
    (hC3 : F₁.natDegree < 3 * (LamVal - j0Val + 1))
    (hC5 : j0Val ≤ LamVal) (hLm : LamVal < F₁.natDegree) :
    let G_F := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ B))
    (∃ S_b ⊆ G_F,
        j0Val ≤ F₁.natDegree - (∏ P ∈ S_b, P).natDegree ∧
        F₁.natDegree - (∏ P ∈ S_b, P).natDegree ≤ LamVal) ∨
    (∃ R P : (ZMod 2)[X],
        F₁ = R * P ∧ R.Monic ∧ P ∈ G_F ∧ R.natDegree < j0Val) ∨
    (∃ R P₁ P₂ : (ZMod 2)[X],
        F₁ = R * P₁ * P₂ ∧ R.Monic ∧ P₁ ∈ G_F ∧ P₂ ∈ G_F ∧
        R.natDegree < j0Val ∧ LamVal - j0Val < P₁.natDegree ∧
        LamVal - j0Val < P₂.natDegree ∧ P₁.natDegree ≤ F₁.natDegree - LamVal) := by
  intro G_F
  set S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)
  set Bad := S'.filter (fun P => P ∣ B)
  set H := Char2Chowla.Part17a.sqfullPart F₁
  set FG := H * ∏ P ∈ Bad, P
  have hS'prime : ∀ P ∈ S', Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS'mon : ∀ P ∈ S', P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hS'prime P hP).ne_zero
  obtain ⟨hFa_mon, _, hF₁_ab, _, _⟩ :=
    Char2Chowla.Part19b1.split_Fa_Fb_props hF₁ G_F (Finset.filter_subset _ _)
  have hSdiff : S' \ G_F = Bad := by ext P; simp only [G_F, Bad, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hFG_eq : FG = (∏ P ∈ S' \ G_F, P) * H := by rw [hSdiff]; dsimp only [FG]; ring
  have hFG_mon : FG.Monic := by rwa [hFG_eq]
  have hF₁_prod : F₁ = FG * ∏ P ∈ G_F, P := by rwa [hFG_eq]
  have hBad_deg : (∏ P ∈ Bad, P).natDegree ≤ B.natDegree :=
    Polynomial.natDegree_le_of_dvd ((Char2Chowla.Part17a.prod_primes_dvd_iff Bad
      (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1) B).mpr (fun _ hP => (Finset.mem_filter.mp hP).2)) hB
  have hFG_deg_lt : FG.natDegree < LamVal := by
    have h1 : FG.natDegree = H.natDegree + (∏ P ∈ Bad, P).natDegree :=
      Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfullPart_ne_zero F₁)
        (Polynomial.monic_prod_of_monic Bad _ (fun P hP => hS'mon P (Finset.mem_filter.mp hP).1)).ne_zero
    omega
  set L := Char2Chowla.Part19b.sortByDeg G_F.toList
  have hL_perm : L.Perm G_F.toList := sortByDeg_perm G_F.toList
  have hL_nodup : L.Nodup := hL_perm.nodup_iff.mpr (Finset.nodup_toList G_F)
  have hL_pw : L.Pairwise (fun A B => A.natDegree ≤ B.natDegree) := sortByDeg_pairwise G_F.toList
  have hL_mem : ∀ P, P ∈ L ↔ P ∈ G_F := fun P => by rw [hL_perm.mem_iff, Finset.mem_toList]
  have hL_prod : L.prod = ∏ P ∈ G_F, P := hL_perm.prod_eq.trans (Finset.prod_toList G_F)
  have hL_mon : ∀ P ∈ L, P.Monic := fun P hP => hS'mon P (Finset.mem_filter.mp ((hL_mem P).mp hP)).1
  let s : ℕ → ℕ := fun i => FG.natDegree + ((L.take i).map Polynomial.natDegree).sum
  have hslen : s L.length = F₁.natDegree := by
    dsimp only [s]
    rw [List.take_length, ← (list_prod_monic_and_deg L hL_mon).2, hL_prod,
      ← Polynomial.natDegree_mul hFG_mon.ne_zero
        (by rw [← hL_prod]; exact (list_prod_monic_and_deg L hL_mon).1.ne_zero), ← hF₁_prod]
  by_cases hcase1 : ∃ i ≤ L.length, j0Val ≤ s i ∧ s i ≤ LamVal
  · left
    obtain ⟨i, hi_le, hlo, hhi⟩ := hcase1
    set Sb := (L.drop i).toFinset
    have hSb_deg : (∏ P ∈ Sb, P).natDegree = ((L.drop i).map Polynomial.natDegree).sum := by
      have hprod_eq : ∏ P ∈ Sb, P = (L.drop i).prod := by dsimp only [Sb]; rw [List.prod_toFinset _ hL_nodup.drop]; simp
      rw [hprod_eq]; exact (list_prod_monic_and_deg _ (fun P hP => hL_mon P (List.mem_of_mem_drop hP))).2
    have htot : s i + (∏ P ∈ Sb, P).natDegree = F₁.natDegree := by
      rw [hSb_deg, ← hslen]; dsimp only [s]
      rw [add_assoc, ← List.sum_append, ← List.map_append, List.take_append_drop, List.take_length]
    exact ⟨Sb, fun P hP => (hL_mem P).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hP)), by omega, by omega⟩
  · push Not at hcase1
    have hEx : ∃ i, i ≤ L.length ∧ j0Val ≤ s i := ⟨L.length, le_refl _, by omega⟩
    let iStar := Nat.find hEx
    have hiStar_spec : iStar ≤ L.length ∧ j0Val ≤ s iStar := Nat.find_spec hEx
    have hiStar_pos : 1 ≤ iStar := by
      by_contra h0; have h0' : iStar = 0 := by omega
      have hge := hiStar_spec.2; rw [h0'] at hge
      have := hcase1 0 (Nat.zero_le _) hge; simp [s] at this; omega
    have hprev_lt : s (iStar - 1) < j0Val := by
      by_contra hge; exact Nat.find_min hEx (by omega : iStar - 1 < iStar) ⟨by omega, by omega⟩
    have hiStar_gt : LamVal < s iStar := hcase1 iStar hiStar_spec.1 hiStar_spec.2
    set R := FG * (L.take (iStar - 1)).prod
    set tail := L.drop (iStar - 1)
    have hpref_md := list_prod_monic_and_deg (L.take (iStar - 1)) (fun P hP => hL_mon P (List.mem_of_mem_take hP))
    have hR_mon : R.Monic := hFG_mon.mul hpref_md.1
    have hR_deg : R.natDegree = s (iStar - 1) := by
      dsimp only [R, s]; rw [Polynomial.natDegree_mul hFG_mon.ne_zero hpref_md.1.ne_zero, hpref_md.2]
    have hF₁_Rt : F₁ = R * tail.prod := by
      rw [hF₁_prod, ← hL_prod, ← List.take_append_drop (iStar - 1) L, List.prod_append]
      dsimp only [R, tail]; ring
    have htail_len_pos : 1 ≤ tail.length := by rw [List.length_drop]; omega
    have hstep_s : s iStar = s (iStar - 1) + (L[iStar - 1]'(by omega)).natDegree := by
      dsimp only [s]
      have htk : L.take iStar = L.take (iStar - 1) ++ [L[iStar - 1]'(by omega)] := by
        have := List.take_succ_eq_append_getElem (l := L) (i := iStar - 1) (by omega)
        rwa [show iStar - 1 + 1 = iStar by omega] at this
      rw [htk, List.map_append, List.sum_append]; simp [add_assoc]
    have hcons : tail = L[iStar - 1]'(by omega) :: L.drop iStar := by
      have := List.drop_eq_getElem_cons (l := L) (i := iStar - 1) (by omega)
      rwa [show iStar - 1 + 1 = iStar by omega] at this
    have htail_pw : tail.Pairwise (fun A B => A.natDegree ≤ B.natDegree) := hL_pw.drop
    have htail_all_ge : ∀ P ∈ tail, LamVal - j0Val + 1 ≤ P.natDegree := by
      rw [hcons] at htail_pw ⊢
      rcases List.pairwise_cons.mp htail_pw with ⟨hge, _⟩
      intro P hP; rcases List.mem_cons.mp hP with rfl | hP'
      · omega
      · exact le_trans (by omega) (hge P hP')
    have htail_le2 : tail.length ≤ 2 := by
      have hsum_le : (tail.map Polynomial.natDegree).sum ≤ F₁.natDegree := by
        have h1 := congrArg Polynomial.natDegree hF₁_Rt
        have htm := list_prod_monic_and_deg tail (fun P hP => hL_mon P (List.mem_of_mem_drop hP))
        rw [Polynomial.natDegree_mul hR_mon.ne_zero htm.1.ne_zero, htm.2] at h1; omega
      have hmul_aux : ∀ l : List (ZMod 2)[X], (∀ P ∈ l, LamVal - j0Val + 1 ≤ P.natDegree) →
          l.length * (LamVal - j0Val + 1) ≤ (l.map Polynomial.natDegree).sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons P ps ih =>
          intro hall
          simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
          have hP := hall P List.mem_cons_self
          have hps := ih (fun Q hQ => hall Q (List.mem_cons_of_mem P hQ))
          omega
      have hmul : tail.length * (LamVal - j0Val + 1) ≤ (tail.map Polynomial.natDegree).sum :=
        hmul_aux tail htail_all_ge
      by_contra hgt
      have h3m : 3 * (LamVal - j0Val + 1) ≤ tail.length * (LamVal - j0Val + 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    match htail_eq : tail with
    | [] => simp [htail_eq] at htail_len_pos
    | [P] =>
      right; left
      exact ⟨R, P, by rw [hF₁_Rt, htail_eq, List.prod_singleton], hR_mon,
        (hL_mem P).mp (List.mem_of_mem_drop (i := iStar - 1) (by change P ∈ tail; rw [htail_eq]; simp)), by omega⟩
    | [P₁, P₂] =>
      right; right
      have hP1t : P₁ ∈ tail := by rw [htail_eq]; simp
      have hP2t : P₂ ∈ tail := by rw [htail_eq]; simp
      have hP1G : P₁ ∈ G_F := (hL_mem P₁).mp (List.mem_of_mem_drop (i := iStar - 1) hP1t)
      have hP2G : P₂ ∈ G_F := (hL_mem P₂).mp (List.mem_of_mem_drop (i := iStar - 1) hP2t)
      have hP1ge : LamVal - j0Val + 1 ≤ P₁.natDegree := htail_all_ge P₁ hP1t
      have hP2ge : LamVal - j0Val + 1 ≤ P₂.natDegree := htail_all_ge P₂ hP2t
      have hF₁_eq : F₁ = R * P₁ * P₂ := by rw [hF₁_Rt, htail_eq]; simp [mul_assoc]
      have hP1m := hL_mon P₁ (List.mem_of_mem_drop (i := iStar - 1) hP1t)
      have hP2m := hL_mon P₂ (List.mem_of_mem_drop (i := iStar - 1) hP2t)
      have hdeg_eq : F₁.natDegree = R.natDegree + P₁.natDegree + P₂.natDegree := by
        rw [hF₁_eq, Polynomial.natDegree_mul (hR_mon.mul hP1m).ne_zero hP2m.ne_zero,
          Polynomial.natDegree_mul hR_mon.ne_zero hP1m.ne_zero]
      have hpw' : P₁.natDegree ≤ P₂.natDegree := by
        rw [htail_eq] at htail_pw; exact (List.pairwise_cons.mp htail_pw).1 P₂ (by simp)
      have hP1eq : P₁ = L[iStar - 1]'(by omega) := (List.cons.inj (htail_eq.symm.trans hcons)).1
      have hP1eq_deg : P₁.natDegree = (L[iStar - 1]'(by omega)).natDegree := congrArg Polynomial.natDegree hP1eq
      exact ⟨R, P₁, P₂, hF₁_eq, hR_mon, hP1G, hP2G, by omega, by omega, by omega, by omega⟩
    | _ :: _ :: _ :: _ => simp [htail_eq] at htail_le2

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1; linarith

/-- Uniform asymptotic parameter inequalities for any `d ≥ 1` and `(H_V, D_V)`. -/
theorem param_inequalities_d (d HV DV : ℕ) (hd : 1 ≤ d) :
    ∃ M₀ : ℕ, max 1000 (hyperK d) ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      1 ≤ Char2Chowla.Part19b.K0 m ∧ Char2Chowla.Part19b.K0 m < m ∧ 1 ≤ j0d d m ∧
      hyperK d ≤ m ∧
      2 * Char2Chowla.Part19b.K0 m + HV ≤ m ∧
      Char2Chowla.Part19b.hStar m + DV < Lambdad d m ∧
      m < 3 * (Lambdad d m - j0d d m + 1) ∧
      2 * (Char2Chowla.Part19b.K0 m + j0d d m + 1) ≤ m ∧
      j0d d m ≤ Lambdad d m ∧ j0d d m ≤ m / 3 ∧ m / 4 ≤ Lambdad d m - j0d d m ∧
      Lambdad d m < m - Char2Chowla.Part19b.K0 m ∧ Char2Chowla.Part19b.hStar m < m ∧ HV ≤ m ∧
      (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) ≤ 1 / (m : ℝ) ∧
      (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) ≤ ((m : ℝ) ^ (hyperK d + 1))⁻¹ ∧
      (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤ 64 / (m : ℝ) ∧
      (j0d d m : ℝ) * (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d d m : ℝ) + 2) ≤
        1000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
  set G := hyperGamma d
  have hG12 : 12 ≤ G := by
    dsimp only [G, hyperGamma]
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ d + 2 by omega)
    omega
  set M₀ : ℕ := max (1000000 * G ^ 2) (100 * (HV + DV + hyperK d) + 10000000)
  have hM0_ge : max 1000 (hyperK d) ≤ M₀ := by
    refine max_le ?_ ?_
    · exact le_trans (by omega) (le_max_right _ _)
    · exact le_trans (by omega) (le_max_right _ _)
  refine ⟨M₀, hM0_ge, fun m hm => ?_⟩
  have hmG : 1000000 * G ^ 2 ≤ m := le_trans (le_max_left _ _) hm
  have hmHD : 100 * (HV + DV + hyperK d) + 10000000 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := Char2Chowla.Part17h.half_lt_log_two
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hdiv_log : Real.log (m : ℝ) / Real.log 2 ≤ 2 * Real.log (m : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]
    linarith [mul_lt_mul_of_pos_left hlog2_half (by positivity : (0 : ℝ) < 2 * Real.log (m : ℝ))]
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hlog_lin : Real.log (m : ℝ) ≤ (m : ℝ) / (200 * (G : ℝ)) + 200 * (G : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / (200 * (G : ℝ)))
    rw [Real.log_div hm_pos.ne' (by positivity : (200 * (G : ℝ)) ≠ 0)] at h1
    have h2 : Real.log (200 * (G : ℝ)) ≤ 200 * (G : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hj0_le_lin : j0d d m ≤ m / 50 := by
    have hceil : (j0d d m : ℝ) < (G : ℝ) * Real.log (m : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hG_pos.le hlog_pos.le) hlog2_pos.le)
    have hdiv : (G : ℝ) * Real.log (m : ℝ) / Real.log 2 ≤ 2 * (G : ℝ) * Real.log (m : ℝ) := by
      rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hdiv_log hG_pos.le).trans_eq (by ring)
    have hmul : 2 * (G : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) / 100 + 400 * (G : ℝ) ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hlog_lin (by positivity : (0 : ℝ) ≤ 2 * (G : ℝ))
      have heq : 2 * (G : ℝ) * ((m : ℝ) / (200 * (G : ℝ)) + 200 * (G : ℝ)) =
          (m : ℝ) / 100 + 400 * (G : ℝ) ^ 2 := by field_simp [hG_pos.ne']; ring
      linarith
    have hG2 : 400 * (G : ℝ) ^ 2 ≤ (m : ℝ) / 250 := by
      have : (1000000 : ℝ) * (G : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hmG
      linarith
    have h100 : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10000000 ≤ m)
    have h50 : j0d d m * 50 < m := by
      exact_mod_cast (show (j0d d m : ℝ) * 50 < (m : ℝ) by linarith)
    omega
  have hK0_le_lin : Char2Chowla.Part19b.K0 m ≤ m / 100 := by
    have hceil : (Char2Chowla.Part19b.K0 m : ℝ) < 2 * Real.log (m : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hlog_pos.le) hlog2_pos.le)
    have hdiv : 2 * Real.log (m : ℝ) / Real.log 2 ≤ 4 * Real.log (m : ℝ) := by rw [mul_div_assoc]; linarith
    have hlog2000 : Real.log (m : ℝ) ≤ (m : ℝ) / 2000 + 2000 := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 2000)
      rw [Real.log_div hm_pos.ne' (by norm_num : (2000 : ℝ) ≠ 0)] at h1
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2000)]
    have h100 : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10000000 ≤ m)
    have hlt : Char2Chowla.Part19b.K0 m * 100 < m := by
      exact_mod_cast (show (Char2Chowla.Part19b.K0 m : ℝ) * 100 < (m : ℝ) by linarith)
    omega
  have hK0_pos : 1 ≤ Char2Chowla.Part19b.K0 m := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have h := Nat.le_ceil (2 * Real.log (m : ℝ) / Real.log 2)
    change 2 * Real.log (m : ℝ) / Real.log 2 ≤ (Char2Chowla.Part19b.K0 m : ℝ) at h
    rw [h0, Nat.cast_zero] at h; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hlog_pos) hlog2_pos])
  have hj0_pos : 1 ≤ j0d d m := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have h := Nat.le_ceil ((G : ℝ) * Real.log (m : ℝ) / Real.log 2)
    change (G : ℝ) * Real.log (m : ℝ) / Real.log 2 ≤ (j0d d m : ℝ) at h
    rw [h0, Nat.cast_zero] at h; linarith [div_pos (mul_pos hG_pos hlog_pos) hlog2_pos])
  have h2K : (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) ≤ 1 / (m : ℝ) := by
    have hceilK : 2 * Real.log (m : ℝ) / Real.log 2 ≤ (Char2Chowla.Part19b.K0 m : ℝ) := Nat.le_ceil _
    have h2 : Real.log (m : ℝ) ≤ (Char2Chowla.Part19b.K0 m : ℝ) * Real.log 2 := by
      have := (div_le_iff₀ hlog2_pos).mp hceilK; linarith
    have h3 : (m : ℝ) ≤ (2 : ℝ) ^ (Char2Chowla.Part19b.K0 m : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hm_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]; exact inv_anti₀ hm_pos h3
  have h2j : (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) ≤ ((m : ℝ) ^ (hyperK d + 1))⁻¹ := by
    have hceilJ : (G : ℝ) * Real.log (m : ℝ) / Real.log 2 ≤ (j0d d m : ℝ) := Nat.le_ceil _
    have hGeq : (G : ℝ) = 2 * ((hyperK d + 1 : ℕ) : ℝ) := by
      dsimp only [G, hyperGamma, hyperK]; push_cast; rw [pow_succ']; ring
    have h2 : ((hyperK d + 1 : ℕ) : ℝ) * Real.log (m : ℝ) ≤ ((j0d d m : ℝ) / 2) * Real.log 2 := by
      have := (div_le_iff₀ hlog2_pos).mp hceilJ; rw [hGeq] at this; linarith
    have h3 : (m : ℝ) ^ (hyperK d + 1) ≤ (2 : ℝ) ^ ((j0d d m : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_log (pow_pos hm_pos (hyperK d + 1)), Real.log_pow]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [show -(j0d d m : ℝ) / 2 = -((j0d d m : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (pow_pos hm_pos _) h3
  have h2hs : (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤ 64 / (m : ℝ) := by
    have h3 : (m : ℝ) / 64 ≤ (2 : ℝ) ^ ((Char2Chowla.Part19b.hStar m : ℝ) / 2) := by
      have hexp : Real.log 2 * ((Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤
          Real.exp (Real.log 2 * ((Char2Chowla.Part19b.hStar m : ℝ) / 2)) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
      have hhs_ge : (m : ℝ) / 16 ≤ (Char2Chowla.Part19b.hStar m : ℝ) := by
        have h8r : (m : ℝ) ≤ 8 * ((m / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast (by omega : m ≤ 8 * (m / 8) + 7)
        have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 10000000 ≤ m)
        dsimp only [Char2Chowla.Part19b.hStar]; linarith
      linarith [mul_le_mul_of_nonneg_right hlog2_half.le
        (by positivity : (0 : ℝ) ≤ (Char2Chowla.Part19b.hStar m : ℝ) / 2)]
    rw [show -(Char2Chowla.Part19b.hStar m : ℝ) / 2 = -((Char2Chowla.Part19b.hStar m : ℝ) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) / 64) h3
  have hprod : (j0d d m : ℝ) * (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d d m : ℝ) + 2) ≤
      1000 * ((G + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hlog_q : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hm1
    have hmq1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hK_q : (Char2Chowla.Part19b.K0 m : ℝ) ≤ 17 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hceil : (Char2Chowla.Part19b.K0 m : ℝ) < 2 * Real.log (m : ℝ) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num) hlog_pos.le) hlog2_pos.le)
      have hdiv : 2 * Real.log (m : ℝ) / Real.log 2 ≤ 4 * Real.log (m : ℝ) := by rw [mul_div_assoc]; linarith
      linarith
    have hj_q : (j0d d m : ℝ) ≤ (8 * (G : ℝ) + 1) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hceil : (j0d d m : ℝ) < (G : ℝ) * Real.log (m : ℝ) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hG_pos.le hlog_pos.le) hlog2_pos.le)
      have hdiv : (G : ℝ) * Real.log (m : ℝ) / Real.log 2 ≤ 2 * (G : ℝ) * Real.log (m : ℝ) := by
        rw [mul_div_assoc]; exact (mul_le_mul_of_nonneg_left hdiv_log hG_pos.le).trans_eq (by ring)
      have h1 : 2 * (G : ℝ) * Real.log (m : ℝ) ≤ 8 * (G : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) :=
        (mul_le_mul_of_nonneg_left hlog_q (by positivity : (0 : ℝ) ≤ 2 * (G : ℝ))).trans_eq (by ring)
      linarith
    have hsum_q : 2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d d m : ℝ) + 2 ≤
        (24 * (G : ℝ) + 39) * (m : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hsq : ((m : ℝ) ^ (1 / 4 : ℝ)) * ((m : ℝ) ^ (1 / 4 : ℝ)) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    have hcoeff : (8 * (G : ℝ) + 1) * (24 * (G : ℝ) + 39) ≤ 1000 * ((G + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; have hG12r : (12 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG12
      nlinarith only [hG12r]
    calc _ ≤ ((8 * (G : ℝ) + 1) * (m : ℝ) ^ (1 / 4 : ℝ)) * ((24 * (G : ℝ) + 39) * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hj_q hsum_q (by positivity) (by positivity)
      _ = ((8 * (G : ℝ) + 1) * (24 * (G : ℝ) + 39)) * (((m : ℝ) ^ (1 / 4 : ℝ)) * ((m : ℝ) ^ (1 / 4 : ℝ))) := by ring
      _ = ((8 * (G : ℝ) + 1) * (24 * (G : ℝ) + 39)) * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [hsq]
      _ ≤ 1000 * ((G + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  refine ⟨hK0_pos, by omega, hj0_pos, by omega, by omega, ?_, ?_, by omega, ?_, by omega, ?_, ?_, ?_, by omega,
    h2K, h2j, h2hs, hprod⟩ <;> dsimp only [Lambdad, Char2Chowla.Part19b.hStar] <;> omega

end ParametersAndTrichotomy

/-! ## §2. Even-degree hypercube `L¹` fibre assembly at exponent `1` -/

section EvenHypercubeAssembly

open scoped Classical

private lemma sum_Icc_two_neg_pow_le_one (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ k)⁻¹) ≤ 1 := by
  have hsub : Finset.Icc 1 K ⊆ (Finset.range K).image (· + 1) := by
    intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  calc _ ≤ ∑ k ∈ (Finset.range K).image (· + 1), ((2 : ℝ) ^ k)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ, mul_inv, one_div, inv_pow, mul_comm])
    _ ≤ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (Char2Chowla.Part17a.geom_range_sum_le (by norm_num) (by norm_num) K) (by norm_num)
    _ = 1 := by norm_num

private lemma even_hyper_region_I {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hKm : Char2Chowla.Part19b.K0 m < m)
    (h2K : (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) ≤ 1 / (m : ℝ)) :
    let S_I := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - Char2Chowla.Part19b.K0 m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_I, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤ 1 / (m : ℝ) := by
  intro S_I
  let emb : {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ S_I} →
      Polynomial.degreeLT (ZMod 2) (m - Char2Chowla.Part19b.K0 m) := fun x =>
    ⟨x.1.1, by
      rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (Finset.mem_filter.mp x.2).2.1]
      exact WithBot.coe_lt_coe.mpr (Finset.mem_filter.mp x.2).2.2⟩
  have hcard : S_I.card ≤ 2 ^ (m - Char2Chowla.Part19b.K0 m) := by
    calc S_I.card = (Finset.univ : Finset {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ S_I}).card := by
          rw [Finset.card_univ, Fintype.card_coe]
      _ ≤ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m - Char2Chowla.Part19b.K0 m))).card :=
          Finset.card_le_card_of_injOn emb (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg
              (fun p : Polynomial.degreeLT (ZMod 2) (m - Char2Chowla.Part19b.K0 m) => p.1) h)))
      _ = 2 ^ (m - Char2Chowla.Part19b.K0 m) := by
          rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]
  have hpow : (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ (m - Char2Chowla.Part19b.K0 m) * (2 : ℝ) ^ m) =
      (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) := by
    rw [one_div, ← Real.rpow_natCast 2 (m - Char2Chowla.Part19b.K0 m), ← Real.rpow_natCast 2 m,
      ← Real.rpow_natCast 2 (2 * m), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; rw [Nat.cast_sub (by omega : Char2Chowla.Part19b.K0 m ≤ m)]; push_cast; ring
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((S_I.card : ℝ) * (2 : ℝ) ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _F₁ ∈ S_I, (2 : ℝ) ^ m :=
              Finset.sum_le_sum (fun F₁ _ => by rw [← Int.cast_abs]; exact_mod_cast abs_evenHypercubeFibreSum_le_pow m V F₁.1)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ (m - Char2Chowla.Part19b.K0 m) * (2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ (-(Char2Chowla.Part19b.K0 m : ℝ)) := hpow
    _ ≤ 1 / (m : ℝ) := h2K

private lemma even_hyper_region_II {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hm : 16 ≤ m) (hKm : Char2Chowla.Part19b.K0 m < m) (_hhs : Char2Chowla.Part19b.hStar m < m)
    (h2hs : (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤ 64 / (m : ℝ)) :
    let S_II := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_II, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      64 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 / (m : ℝ) := by
  intro S_II
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hCsf_pos : 0 < Csf := Char2Chowla.Part21a3.csf_pos
  have hcard_le : (S_II.card : ℝ) ≤ ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
      (2 : ℝ) ^ (m - k) * Csf ^ 2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := fun F₁ : Polynomial.degreeLT (ZMod 2) m => m - F₁.1.natDegree)
        (t := Finset.Icc 1 (Char2Chowla.Part19b.K0 m))
        (fun F₁ hF₁ => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hF₁).2.2.1, (Finset.mem_filter.mp hF₁).2.2.2.1⟩)]
    refine Finset.sum_le_sum (fun k hk => ?_)
    have hk1 := (Finset.mem_Icc.mp hk).1; have hkK := (Finset.mem_Icc.mp hk).2
    set Sk := S_II.filter (fun F₁ => m - F₁.1.natDegree = k)
    have hSk_eq : (∑ _F₁ ∈ Sk, ((1 : ℕ) : ℝ)) = (Sk.card : ℝ) := by simp
    rw [hSk_eq]
    by_cases hle : Char2Chowla.Part19b.hStar m ≤ m - k
    · let emb : {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ Sk} → Char2Chowla.Part16.MonicDeg (m - k) :=
        fun x => ⟨x.1.1, Char2Chowla.Part17a.monic_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.1,
          by have := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT x.1.2 (by omega)
             have := (Finset.mem_filter.mp x.2).2; omega⟩
      have hsub : Sk.card ≤ ((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg (m - k))).filter
          (fun F => Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F.1).natDegree)).card := by
        calc Sk.card = (Finset.univ : Finset {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ Sk}).card := by
              rw [Finset.card_univ, Fintype.card_coe]
          _ ≤ _ := Finset.card_le_card_of_injOn emb
              (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.2.2.2⟩)
              (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg
                (fun p : Char2Chowla.Part16.MonicDeg (m - k) => p.1) h)))
      have hsub_r : (Sk.card : ℝ) ≤ (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg (m - k))).filter
          (fun F => Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F.1).natDegree)).card : ℝ) := by
        exact_mod_cast hsub
      exact (hsub_r.trans (Char2Chowla.Part21a3.sqfull_monic_filter_card_le hle)).trans_eq (by dsimp only [Csf]; ring)
    · have hemp : Sk = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun F₁ hF₁ => by
        have hgt := (Finset.mem_filter.mp (Finset.mem_filter.mp hF₁).1).2.2.2.2
        have hF₁0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hF₁).1).2.1
        have hkeq := (Finset.mem_filter.mp hF₁).2
        have hlt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
        have hdvd := Polynomial.natDegree_le_of_dvd
          ⟨Char2Chowla.Part17a.sqfreePart F₁.1, by rw [mul_comm]; exact Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁0⟩ hF₁0
        omega)
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((S_II.card : ℝ) * (2 : ℝ) ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _F₁ ∈ S_II, (2 : ℝ) ^ m :=
              Finset.sum_le_sum (fun F₁ _ => by rw [← Int.cast_abs]; exact_mod_cast abs_evenHypercubeFibreSum_le_pow m V F₁.1)
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (2 : ℝ) ^ m) * (S_II.card : ℝ) := by
        rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
        field_simp; exact le_refl _
    _ ≤ (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m),
          (2 : ℝ) ^ (m - k) * Csf ^ 2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left hcard_le (by positivity)
    _ = (Csf ^ 2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2)) *
          ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkK := (Finset.mem_Icc.mp hk).2
        have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp
    _ ≤ (Csf ^ 2 * (64 / (m : ℝ))) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2hs (by positivity))
          (sum_Icc_two_neg_pow_le_one _) (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = 64 * Csf ^ 2 / (m : ℝ) := by ring

private lemma even_hyper_case_i {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hm : 16 ≤ m) (hKm : Char2Chowla.Part19b.K0 m < m) (hKmK : hyperK (Module.finrank (ZMod 2) V) ≤ m)
    (hC1 : 2 * Char2Chowla.Part19b.K0 m + hypercubeMaxDeg V ≤ m)
    (hC4 : 2 * (Char2Chowla.Part19b.K0 m + j0d (Module.finrank (ZMod 2) V) m + 1) ≤ m)
    (h2j : (2 : ℝ) ^ (-(j0d (Module.finrank (ZMod 2) V) m : ℝ) / 2) ≤
      ((m : ℝ) ^ (hyperK (Module.finrank (ZMod 2) V) + 1))⁻¹) :
    let d := Module.finrank (ZMod 2) V
    let S_i := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
        (fun P => ¬ (P ∣ hypercubeBadPoly V)),
        j0d d m ≤ F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree ∧
        F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree ≤ Lambdad d m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_i, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      4 * (2 : ℝ) ^ (hyperK d - 1) / (m : ℝ) := by
  intro d S_i
  set K := hyperK d
  have hK1 : 1 ≤ K := Nat.le_add_left 1 _
  have hpt : ∀ F₁ ∈ S_i, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      4 * (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk1, hkK, S_b, hSb, hlo, hhi⟩ := (Finset.mem_filter.mp hF₁).2
    have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
    have hdb_ge : (m + 1) / 2 ≤ (∏ P ∈ S_b, P).natDegree := by dsimp only [Lambdad] at hhi; omega
    have hvdc := prop_vdc_hyper_even V hd (by omega) hF₁0 (by omega) hF₁lt (by omega) S_b hSb hdb_ge
    have hCK : (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) ≤ (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card :=
      (hyperC_rpow_half_le_hyperK d S_b.card).trans (pow_le_pow_right₀ (by exact_mod_cast hK1)
        (Finset.card_le_card (fun P hP => (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hSb hP)).1).1)))
    have he1 : (2 : ℝ) ^ (-(((m - F₁.1.natDegree + (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (j0d d m : ℝ) ≤ ((m - F₁.1.natDegree + (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j0d d m ≤ m - F₁.1.natDegree + (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree))
        linarith)
    have he2 : (2 : ℝ) ^ (-(((m - 2 * (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (j0d d m : ℝ) ≤ ((m - 2 * (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) := by
          dsimp only [Lambdad] at hhi
          exact_mod_cast (by omega : j0d d m ≤ m - 2 * (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree))
        linarith)
    calc |(evenHypercubeFibreSum m V F₁.1 : ℝ)|
        ≤ 2 * (hyperC d : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
            ((2 : ℝ) ^ (-(j0d d m : ℝ) / 2) + (2 : ℝ) ^ (-(j0d d m : ℝ) / 2)) :=
          hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
      _ ≤ 4 * (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) := by
          rw [← two_mul]
          calc _ ≤ 2 * (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m *
                (2 * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hCK (by norm_num)) (by positivity)) (by positivity)
            _ = _ := by ring
  have hfiber : (∑ F₁ ∈ S_i, (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
      ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), (2 : ℝ) ^ (m - k) * ((2 * m : ℕ) : ℝ) ^ (K - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun F₁ : Polynomial.degreeLT (ZMod 2) m => m - F₁.1.natDegree)
      (t := Finset.Icc 1 (Char2Chowla.Part19b.K0 m))
      (fun F₁ hF₁ => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hF₁).2.2.1, (Finset.mem_filter.mp hF₁).2.2.2.1⟩)]
    refine Finset.sum_le_sum (fun k hk => ?_)
    set Sk := S_i.filter (fun F₁ => m - F₁.1.natDegree = k)
    let emb : {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ Sk} → Char2Chowla.Part16.MonicDeg (m - k) :=
      fun x => ⟨x.1.1, Char2Chowla.Part17a.monic_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.1,
        by have := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT x.1.2 (by omega)
           have := (Finset.mem_filter.mp x.2).2; omega⟩
    have hsum_eq : (∑ F₁ ∈ Sk, (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
        ∑ F : Char2Chowla.Part16.MonicDeg (m - k), (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card := by
      rw [← Finset.sum_coe_sort Sk,
        ← Finset.sum_image (f := fun F : Char2Chowla.Part16.MonicDeg (m - k) =>
          (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card) (g := emb)
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun p : Char2Chowla.Part16.MonicDeg (m - k) => p.1) h)))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have hdm : (∑ F : Char2Chowla.Part16.MonicDeg (m - k), (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card) ≤
        (2 : ℝ) ^ (m - k) * (Nat.choose (m - k + (K - 1)) (m - k) : ℝ) := by
      exact_mod_cast sum_pow_omega_monicDeg K (m - k) hK1
    calc _ ≤ (2 : ℝ) ^ (m - k) * (Nat.choose (m - k + (K - 1)) (m - k) : ℝ) := hsum_eq.trans hdm
      _ ≤ (2 : ℝ) ^ (m - k) * ((m - k + (K - 1) : ℕ) : ℝ) ^ (K - 1) :=
          mul_le_mul_of_nonneg_left (choose_add_le_pow (m - k) (K - 1)) (by positivity)
      _ ≤ (2 : ℝ) ^ (m - k) * ((2 * m : ℕ) : ℝ) ^ (K - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
            (by exact_mod_cast (by omega : m - k + (K - 1) ≤ 2 * m)) _) (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hrat : ((2 * m : ℕ) : ℝ) ^ (K - 1) * ((m : ℝ) ^ (K + 1))⁻¹ ≤ (2 : ℝ) ^ (K - 1) / (m : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    have h1 : (m : ℝ) ^ (K + 1) = (m : ℝ) ^ (K - 1) * (m : ℝ) * (m : ℝ) := by
      rw [show K + 1 = K - 1 + 1 + 1 by omega, pow_succ, pow_succ]
    rw [h1]
    have h1le : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    rw [show (2 : ℝ) ^ (K - 1) * (m : ℝ) ^ (K - 1) * ((m : ℝ) ^ (K - 1) * (m : ℝ) * (m : ℝ))⁻¹ =
        (2 : ℝ) ^ (K - 1) / ((m : ℝ) * (m : ℝ)) by field_simp [hm_pos.ne']]
    exact div_le_div_of_nonneg_left (by positivity) hm_pos (by nlinarith)
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) *
          (4 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) *
            ∑ F₁ ∈ S_i, (K : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun F₁ hF₁ => (hpt F₁ hF₁).trans_eq (by ring))
    _ ≤ (1 / (2 : ℝ) ^ (2 * m)) *
          (4 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2) *
            ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), (2 : ℝ) ^ (m - k) * ((2 * m : ℕ) : ℝ) ^ (K - 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfiber (by positivity)) (by positivity)
    _ = 4 * (((2 * m : ℕ) : ℝ) ^ (K - 1) * (2 : ℝ) ^ (-(j0d d m : ℝ) / 2)) *
          ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹ := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkK := (Finset.mem_Icc.mp hk).2
        have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hpow]; field_simp
    _ ≤ 4 * (((2 * m : ℕ) : ℝ) ^ (K - 1) * ((m : ℝ) ^ (K + 1))⁻¹) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2j (by positivity)) (by norm_num))
          (sum_Icc_two_neg_pow_le_one _) (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ ≤ 4 * ((2 : ℝ) ^ (K - 1) / (m : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by norm_num)) (by norm_num)
    _ = 4 * (2 : ℝ) ^ (K - 1) / (m : ℝ) := by ring

private lemma even_hyper_case_iia {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hd : 1 ≤ Module.finrank (ZMod 2) V)
    (hm : 16 ≤ m) (hKm : Char2Chowla.Part19b.K0 m < m)
    (hC1 : 2 * Char2Chowla.Part19b.K0 m + hypercubeMaxDeg V ≤ m)
    (hC4 : 2 * (Char2Chowla.Part19b.K0 m + j0d (Module.finrank (ZMod 2) V) m + 1) ≤ m)
    (hj3 : j0d (Module.finrank (ZMod 2) V) m ≤ m / 3) :
    let d := Module.finrank (ZMod 2) V
    let S_iia := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ hypercubeBadPoly V)) ∧ R.natDegree < j0d d m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iia, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      8 * (hyperK d : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by
  intro d S_iia
  change 2 * (Char2Chowla.Part19b.K0 m + j0d d m + 1) ≤ m at hC4
  change j0d d m ≤ m / 3 at hj3
  set K := hyperK d
  set pairs := Finset.Icc 1 (Char2Chowla.Part19b.K0 m) ×ˢ Finset.range (j0d d m)
  let stratum : ℕ × ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun ki =>
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = ki.1 ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ hypercubeBadPoly V)) ∧ R.natDegree = ki.2)
  have hcover : S_iia ⊆ pairs.biUnion stratum := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk1, hkK, R, P, hRP, hRm, hPG, hRlt⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨(m - F₁.1.natDegree, R.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩, Finset.mem_range.mpr hRlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, rfl, R, P, hRP, hRm, hPG, rfl⟩⟩
  have hstrat : ∀ ki ∈ pairs,
      (∑ F₁ ∈ stratum ki, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) ≤
        ((2 : ℝ) ^ (m - ki.1) / ((m : ℝ) / 2)) * (4 * (K : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(ki.2 : ℝ) / 2)) := by
    intro ⟨k, i⟩ hki
    have hk1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hki).1).1
    have hkK := (Finset.mem_Icc.mp (Finset.mem_product.mp hki).1).2
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hki).2
    have hpt : ∀ F₁ ∈ stratum (k, i), |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤
        4 * (K : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
      intro F₁ hF₁
      obtain ⟨hF₁0, hkeq, R, P, hRP, hRm, hPG, hRdeg⟩ := (Finset.mem_filter.mp hF₁).2
      have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
      have hPprime := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
      have hPdeg : P.natDegree = m - k - i := by
        have hdeg := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hPprime.ne_zero).ne_zero, hRdeg] at hdeg
        omega
      have hvdc := prop_vdc_hyper_even V hd (by omega) hF₁0 (by omega) hF₁lt (by omega) {P}
        (Finset.singleton_subset_iff.mpr hPG) (by rw [Finset.prod_singleton, hPdeg]; omega)
      simp only [Finset.card_singleton, Finset.prod_singleton, Nat.cast_one] at hvdc
      have hCK : (hyperC d : ℝ) ^ ((1 : ℝ) / 2) ≤ (K : ℝ) := by
        simpa using hyperC_rpow_half_le_hyperK d 1
      have he1 : (2 : ℝ) ^ (-(((m - F₁.1.natDegree + (F₁.1.natDegree - P.natDegree) : ℕ) : ℝ) / 2)) ≤
          (2 : ℝ) ^ (-(i : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ ((m - F₁.1.natDegree + (F₁.1.natDegree - P.natDegree) : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith)
      have he2 : (2 : ℝ) ^ (-(((m - 2 * (F₁.1.natDegree - P.natDegree) : ℕ) : ℝ) / 2)) ≤
          (2 : ℝ) ^ (-(i : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ ((m - 2 * (F₁.1.natDegree - P.natDegree) : ℕ) : ℝ) := by exact_mod_cast (by omega)
          linarith)
      calc _ ≤ 2 * (hyperC d : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ m *
            ((2 : ℝ) ^ (-(i : ℝ) / 2) + (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
            hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
        _ ≤ 4 * (K : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
            rw [← two_mul]
            calc _ ≤ 2 * (K : ℝ) * (2 : ℝ) ^ m * (2 * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hCK (by norm_num)) (by positivity)) (by positivity)
              _ = _ := by ring
    have hcard : ((stratum (k, i)).card : ℝ) ≤ (2 : ℝ) ^ (m - k) / ((m : ℝ) / 2) := by
      set Target := Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset (m - k - i)
      have hc : (stratum (k, i)).card ≤ 2 ^ i * Char2Chowla.Part17a.I2 (m - k - i) := by
        have hsub : (stratum (k, i)).image Subtype.val ⊆ Target.image (fun p => p.1 * p.2) := by
          intro G hG
          obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hG
          obtain ⟨_, hkeq, R, P, hRP, hRm, hPG, hRdeg⟩ := (Finset.mem_filter.mp hF₁).2
          have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
          have hPprime := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
          have hPdeg : P.natDegree = m - k - i := by
            have hdeg := congrArg Polynomial.natDegree hRP
            rw [Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hPprime.ne_zero).ne_zero] at hdeg
            omega
          exact Finset.mem_image.mpr ⟨(R, P),
            Finset.mem_product.mpr ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRdeg⟩,
              Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hPprime.irreducible, hPdeg⟩⟩, hRP.symm⟩
        calc (stratum (k, i)).card
            = ((stratum (k, i)).image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (Target.image (fun p => p.1 * p.2)).card := Finset.card_le_card hsub
          _ ≤ Target.card := Finset.card_image_le
          _ = 2 ^ i * Char2Chowla.Part17a.I2 (m - k - i) := by
                rw [Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl
      have hI2 := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ m - k - i)
      rw [Real.rpow_natCast] at hI2
      have hdi_r : (m : ℝ) / 2 ≤ ((m - k - i : ℕ) : ℝ) := by
        have : (m : ℝ) ≤ 2 * ((m - k - i : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - k - i))
        linarith
      have hI2_div : (Char2Chowla.Part17a.I2 (m - k - i) : ℝ) ≤ (2 : ℝ) ^ (m - k - i) / ((m : ℝ) / 2) := by
        have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by
          have hmp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          linarith
        rw [le_div_iff₀ hm2]
        calc _ ≤ ((m - k - i : ℕ) : ℝ) * (Char2Chowla.Part17a.I2 (m - k - i) : ℝ) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdi_r (Nat.cast_nonneg _)
          _ ≤ (2 : ℝ) ^ (m - k - i) := hI2
      calc ((stratum (k, i)).card : ℝ) ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 (m - k - i) : ℝ) := by exact_mod_cast hc
        _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ (m - k - i) / ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left hI2_div (by positivity)
        _ = (2 : ℝ) ^ (m - k) / ((m : ℝ) / 2) := by rw [mul_div_assoc', ← pow_add]; congr 2; omega
    exact ((Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hcard (by positivity))
  have hsum_i : (∑ i ∈ Finset.range (j0d d m), (2 : ℝ) ^ (-(i : ℝ) / 2)) ≤ (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have hpow : ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ) / 2) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i := fun i => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    simp_rw [hpow]
    exact Char2Chowla.Part17a.geom_range_sum_le (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)) _
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ∑ ki ∈ pairs, ∑ F₁ ∈ stratum ki, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => abs_nonneg _)).trans
          (Char2Chowla.Part21a3.sum_biUnion_le_of_nonneg pairs stratum _ (fun _ => abs_nonneg _))) (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ∑ ki ∈ pairs,
          ((2 : ℝ) ^ (m - ki.1) / ((m : ℝ) / 2)) * (4 * (K : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(ki.2 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstrat) (by positivity)
    _ = (8 * (K : ℝ) / (m : ℝ)) * (∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹) *
          (∑ i ∈ Finset.range (j0d d m), (2 : ℝ) ^ (-(i : ℝ) / 2)) := by
        rw [Finset.sum_product, Finset.mul_sum]
        conv_rhs => rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkK := (Finset.mem_Icc.mp hk).2
        rw [Finset.mul_sum, ← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hpow : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        rw [hpow]; field_simp [hm_pos.ne']; ring
    _ ≤ (8 * (K : ℝ) / (m : ℝ)) * 1 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
        have h1 := mul_le_mul_of_nonneg_left (sum_Icc_two_neg_pow_le_one (Char2Chowla.Part19b.K0 m))
          (by positivity : (0 : ℝ) ≤ 8 * (K : ℝ) / (m : ℝ))
        exact mul_le_mul h1 hsum_i (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = 8 * (K : ℝ) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by ring

private lemma even_hyper_case_iib {m : ℕ}
    (V : Submodule (ZMod 2) (ZMod 2)[X]) [FiniteDimensional (ZMod 2) V]
    (hm : 16 ≤ m) (hKm : Char2Chowla.Part19b.K0 m < m)
    (hLm4 : m / 4 ≤ Lambdad (Module.finrank (ZMod 2) V) m - j0d (Module.finrank (ZMod 2) V) m)
    (hprod : (j0d (Module.finrank (ZMod 2) V) m : ℝ) *
      (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d (Module.finrank (ZMod 2) V) m : ℝ) + 2) ≤
      1000 * ((hyperGamma (Module.finrank (ZMod 2) V) + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ)) :
    let d := Module.finrank (ZMod 2) V
    let S_iib := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < j0d d m ∧
        Lambdad d m - j0d d m < P₁.natDegree ∧ Lambdad d m - j0d d m < P₂.natDegree ∧
        P₁.natDegree ≤ F₁.1.natDegree - Lambdad d m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iib, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤
      16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) := by
  intro d S_iib
  change m / 4 ≤ Lambdad d m - j0d d m at hLm4
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  set I_a := Finset.Icc (Lambdad d m - j0d d m + 1) (m - Lambdad d m)
  set triples := (Finset.Icc 1 (Char2Chowla.Part19b.K0 m) ×ˢ Finset.range (j0d d m)) ×ˢ I_a
  let strat : (ℕ × ℕ) × ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun kia =>
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = kia.1.1 ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = kia.1.2 ∧
        P₁.natDegree = kia.2 ∧ Lambdad d m - j0d d m < P₂.natDegree)
  have hcover : S_iib ⊆ triples.biUnion strat := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk1, hkK, R, P₁, P₂, hRP, hRm, hI1, hI2, hRlt, hP1gt, hP2gt, hP1le⟩ := (Finset.mem_filter.mp hF₁).2
    have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
    exact Finset.mem_biUnion.mpr ⟨((m - F₁.1.natDegree, R.natDegree), P₁.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩, Finset.mem_range.mpr hRlt⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, rfl, R, P₁, P₂, hRP, hRm, hI1, hI2, rfl, rfl, hP2gt⟩⟩
  have hcard_strat : ∀ kia ∈ triples,
      ((strat kia).card : ℝ) ≤ (2 : ℝ) ^ (m - kia.1.1) * (16 / (m : ℝ) ^ 2) := by
    intro ⟨⟨k, i⟩, a⟩ hkia
    have ha1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hkia).2).1
    have hkK := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hkia).1).1).2
    by_cases hvalid : i + a + (Lambdad d m - j0d d m) < m - k
    · set b := m - k - i - a
      set Target := (Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset a) ×ˢ
        Char2Chowla.Part17a.monicIrredFinset b
      have hc : (strat ((k, i), a)).card ≤ 2 ^ i * Char2Chowla.Part17a.I2 a * Char2Chowla.Part17a.I2 b := by
        have hsub : (strat ((k, i), a)).image Subtype.val ⊆ Target.image (fun p => p.1.1 * p.1.2 * p.2) := by
          intro G hG
          obtain ⟨F₁, hF₁, rfl⟩ := Finset.mem_image.mp hG
          obtain ⟨_, hkeq, R, P₁, P₂, hRP, hRm, hI1, hI2, hRd, hP1d, _⟩ := (Finset.mem_filter.mp hF₁).2
          have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
          have hP2d : P₂.natDegree = b := by
            have hdeg := congrArg Polynomial.natDegree hRP
            rw [Polynomial.natDegree_mul (hRm.mul (Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero)).ne_zero
                (Char2Chowla.Part17a.monic_of_ne_zero hI2.ne_zero).ne_zero,
              Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero).ne_zero] at hdeg
            dsimp only [b] at *; omega
          exact Finset.mem_image.mpr ⟨((R, P₁), P₂),
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRd⟩,
               Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hI1, hP1d⟩⟩,
              Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hI2, hP2d⟩⟩, hRP.symm⟩
        calc (strat ((k, i), a)).card
            = ((strat ((k, i), a)).image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ (Target.image (fun p => p.1.1 * p.1.2 * p.2)).card := Finset.card_le_card hsub
          _ ≤ Target.card := Finset.card_image_le
          _ = 2 ^ i * Char2Chowla.Part17a.I2 a * Char2Chowla.Part17a.I2 b := by
                rw [Finset.card_product, Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl
      have hI2_div : ∀ r : ℕ, m / 4 < r → (Char2Chowla.Part17a.I2 r : ℝ) ≤ (2 : ℝ) ^ r * (4 / (m : ℝ)) := by
        intro r hr
        have hI := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ r)
        rw [Real.rpow_natCast] at hI
        have hr4 : (m : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * r)
        rw [show (2 : ℝ) ^ r * (4 / (m : ℝ)) = 4 * (2 : ℝ) ^ r / (m : ℝ) by ring, le_div_iff₀ hm_pos]
        calc _ ≤ (4 * (r : ℝ)) * (Char2Chowla.Part17a.I2 r : ℝ) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr4 (Nat.cast_nonneg _)
          _ = 4 * ((r : ℝ) * (Char2Chowla.Part17a.I2 r : ℝ)) := by ring
          _ ≤ 4 * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hI (by norm_num)
      calc ((strat ((k, i), a)).card : ℝ)
          ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 a : ℝ) * (Char2Chowla.Part17a.I2 b : ℝ) := by exact_mod_cast hc
        _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ a * (4 / (m : ℝ))) * ((2 : ℝ) ^ b * (4 / (m : ℝ))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hI2_div a (by omega)) (by positivity))
              (hI2_div b (by dsimp only [b]; omega)) (Nat.cast_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2) := by
            have hp : (2 : ℝ) ^ i * (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (m - k) := by
              rw [← pow_add, ← pow_add]; congr 1; dsimp only [b]; omega
            calc _ = ((2 : ℝ) ^ i * (2 : ℝ) ^ a * (2 : ℝ) ^ b) * ((4 / (m : ℝ)) * (4 / (m : ℝ))) := by ring
              _ = _ := by rw [hp]; ring
    · have hemp : strat ((k, i), a) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun F₁ hF₁ => by
        obtain ⟨_, hkeq, R, P₁, P₂, hRP, hRm, hI1, hI2, hRd, hP1d, hP2gt⟩ := (Finset.mem_filter.mp hF₁).2
        have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
        have hdeg := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul (hRm.mul (Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero)).ne_zero
            (Char2Chowla.Part17a.monic_of_ne_zero hI2.ne_zero).ne_zero,
          Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hI1.ne_zero).ne_zero] at hdeg
        dsimp only at hkeq hRd hP1d; omega)
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hIa_card : (I_a.card : ℝ) ≤ 2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d d m : ℝ) + 2 := by
    have h1 : I_a.card ≤ 2 * Char2Chowla.Part19b.K0 m + 3 * j0d d m + 2 := by
      dsimp only [I_a, Lambdad]; rw [Nat.card_Icc]; omega
    exact_mod_cast h1
  calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (S_iib.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _F₁ ∈ S_iib, (2 : ℝ) ^ m :=
              Finset.sum_le_sum (fun F₁ _ => by rw [← Int.cast_abs]; exact_mod_cast abs_evenHypercubeFibreSum_le_pow m V F₁.1)
          _ = (2 : ℝ) ^ m * (S_iib.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (1 / (2 : ℝ) ^ m) * ∑ kia ∈ triples, ((strat kia).card : ℝ) := by
        have hcard_u : (S_iib.card : ℝ) ≤ ∑ kia ∈ triples, ((strat kia).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        rw [show (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (S_iib.card : ℝ)) = (1 / (2 : ℝ) ^ m) * (S_iib.card : ℝ) by
          rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]; field_simp]
        exact mul_le_mul_of_nonneg_left hcard_u (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ m) * ∑ kia ∈ triples, ((2 : ℝ) ^ (m - kia.1.1) * (16 / (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcard_strat) (by positivity)
    _ = (16 / (m : ℝ) ^ 2) * ((j0d d m : ℝ) * (I_a.card : ℝ)) *
          ∑ k ∈ Finset.Icc 1 (Char2Chowla.Part19b.K0 m), ((2 : ℝ) ^ k)⁻¹ := by
        rw [Finset.sum_product, Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hkK := (Finset.mem_Icc.mp hk).2
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k := by rw [← pow_add]; congr 1; omega
        rw [hpow]; field_simp
    _ ≤ (16 / (m : ℝ) ^ 2) * ((j0d d m : ℝ) * (2 * (Char2Chowla.Part19b.K0 m : ℝ) + 3 * (j0d d m : ℝ) + 2)) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hIa_card (by positivity)) (by positivity))
          (sum_Icc_two_neg_pow_le_one _) (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ ≤ (16 / (m : ℝ) ^ 2) * (1000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) := by
        have hsqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        rw [show (16 / (m : ℝ) ^ 2) * (1000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ)) =
            16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * (m : ℝ)) by ring,
          div_le_div_iff₀ (mul_pos hm_pos hm_pos) hm_pos]
        nlinarith [show (0 : ℝ) ≤ 16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) by positivity]

/-- **Even-degree hypercube `L¹` fibre bound for all `m ≥ 1` (NO `ε`)**:
`(1 / 2^(2m)) ∑_{F₁ ∈ degreeLT m} |S_V(F₁; m)| ≤ C / m`. -/
theorem even_hypercube_l1_expOne (V : Submodule (ZMod 2) (ZMod 2)[X])
    [FiniteDimensional (ZMod 2) V] (hd : 1 ≤ Module.finrank (ZMod 2) V) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤ C / (m : ℝ) := by
  set d := Module.finrank (ZMod 2) V
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hCsf_pos : 0 < Csf := Char2Chowla.Part21a3.csf_pos
  set C0 : ℝ := 1 + 64 * Csf ^ 2 + 4 * (2 : ℝ) ^ (hyperK d - 1) +
    8 * (hyperK d : ℝ) * Csf + 16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2
  obtain ⟨M₀, hM₀_ge, hparams⟩ := param_inequalities_d d (hypercubeMaxDeg V) (hypercubeBadPoly V).natDegree hd
  refine ⟨max C0 (M₀ : ℝ), lt_of_lt_of_le (by positivity : 0 < C0) (le_max_left _ _), fun m hm1 => ?_⟩
  by_cases hmM : M₀ ≤ m
  · obtain ⟨_, hKm, _, hKmK, hC1, hC2, hC3, hC4, hC5, hj3, hLm4, hLm, hhs_lt, _, h2K, h2j, h2hs, hprod⟩ :=
      hparams m hmM
    have hm16 : 16 ≤ m := by omega
    have hzero : evenHypercubeFibreSum m V 0 = 0 := by
      unfold evenHypercubeFibreSum
      refine Finset.sum_eq_zero (fun F₀ _ => Finset.prod_eq_zero ((mem_hypercubeFinset V 0).mpr V.zero_mem) ?_)
      rw [add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      have hnsq : ¬ Squarefree (F₀.1 ^ 2) := fun hsq => by
        have hdeg0 : F₀.1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (hsq F₀.1 (by rw [sq]))
        rw [F₀.2.2] at hdeg0; omega
      exact Char2Chowla.Part5.mu_of_not_squarefree _ hnsq
    set S_I := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - Char2Chowla.Part19b.K0 m)
    set S_II := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    set S_i := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
        (fun P => ¬ (P ∣ hypercubeBadPoly V)),
        j0d d m ≤ F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree ∧
        F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree ≤ Lambdad d m)
    set S_iia := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ hypercubeBadPoly V)) ∧ R.natDegree < j0d d m)
    set S_iib := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < j0d d m ∧
        Lambdad d m - j0d d m < P₁.natDegree ∧ Lambdad d m - j0d d m < P₂.natDegree ∧
        P₁.natDegree ≤ F₁.1.natDegree - Lambdad d m)
    have hcover : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => F₁.1 ≠ 0) ⊆
        S_I ∪ S_II ∪ S_i ∪ S_iia ∪ S_iib := by
      intro F₁ hF₁
      have hF₁0 := (Finset.mem_filter.mp hF₁).2
      have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 hm1
      by_cases hI : F₁.1.natDegree < m - Char2Chowla.Part19b.K0 m
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, hI⟩))))
      · have hk1 : 1 ≤ m - F₁.1.natDegree := by omega
        have hkK : m - F₁.1.natDegree ≤ Char2Chowla.Part19b.K0 m := by omega
        by_cases hII : Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, hk1, hkK, hII⟩))))
        · rcases good_fibre_trichotomy_general hF₁0 (hypercubeBadPoly_ne_zero V) (Nat.le_of_not_lt hII)
              hC2 (by omega) hC5 (by omega) with
            ⟨S_b, hSb, hlo, hhi⟩ | ⟨R, P, hRP, hRm, hPG, hRlt⟩ |
            ⟨R, P₁, P₂, hRP, hRm, hP1G, hP2G, hRlt, hP1gt, hP2gt, hP1le⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, hk1, hkK, S_b, hSb, hlo, hhi⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, hk1, hkK, R, P, hRP, hRm, hPG, hRlt⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, hk1, hkK, R, P₁, P₂,
              hRP, hRm, (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP1G).1).irreducible,
              (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP2G).1).irreducible,
              hRlt, hP1gt, hP2gt, hP1le⟩)
    have hsplit : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) ≤
        (∑ F₁ ∈ S_I, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) + (∑ F₁ ∈ S_II, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_i, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) + (∑ F₁ ∈ S_iia, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) +
        (∑ F₁ ∈ S_iib, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) := by
      have hfilt : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) =
          ∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => F₁.1 ≠ 0),
            |(evenHypercubeFibreSum m V F₁.1 : ℝ)| := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 ≠ 0)]
        have hz : (∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => ¬ F₁.1 ≠ 0),
            |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) = 0 :=
          Finset.sum_eq_zero (fun F₁ hF₁ => by
            rw [not_not.mp (Finset.mem_filter.mp hF₁).2, hzero, Int.cast_zero, abs_zero])
        rw [hz, add_zero]
      rw [hfilt]
      have hU := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun F₁ : Polynomial.degreeLT (ZMod 2) m => |(evenHypercubeFibreSum m V F₁.1 : ℝ)|)
        hcover (fun _ _ _ => abs_nonneg _)
      have hle : ∀ A B : Finset (Polynomial.degreeLT (ZMod 2) m),
          (∑ F₁ ∈ A ∪ B, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) ≤
            (∑ F₁ ∈ A, |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) + ∑ F₁ ∈ B, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| :=
        fun A B => Char2Chowla.Part21a3.sum_union_le_of_nonneg A B
          (fun F₁ => |(evenHypercubeFibreSum m V F₁.1 : ℝ)|) (fun _ => abs_nonneg _)
      linarith [hle (S_I ∪ S_II ∪ S_i ∪ S_iia) S_iib, hle (S_I ∪ S_II ∪ S_i) S_iia, hle (S_I ∪ S_II) S_i, hle S_I S_II]
    have hR1 := even_hyper_region_I V hKm h2K
    have hR2 := even_hyper_region_II V hm16 hKm hhs_lt h2hs
    have hRi := even_hyper_case_i V hd hm16 hKm hKmK hC1 hC4 h2j
    have hRiia := even_hyper_case_iia V hd hm16 hKm hC1 hC4 hj3
    have hRiib := even_hyper_case_iib V hm16 hKm hLm4 hprod
    have hC0 : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤ C0 / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsplit (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m))
      have : C0 / (m : ℝ) = 1 / (m : ℝ) + 64 * Csf ^ 2 / (m : ℝ) + 4 * (2 : ℝ) ^ (hyperK d - 1) / (m : ℝ) +
          8 * (hyperK d : ℝ) * Csf / (m : ℝ) + 16000 * ((hyperGamma d + 1 : ℕ) : ℝ) ^ 2 / (m : ℝ) := by
        dsimp only [C0]; ring
      linarith
    exact hC0.trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast (by omega : m ≤ M₀)
    have htriv : (1 / (2 : ℝ) ^ (2 * m)) *
        ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(evenHypercubeFibreSum m V F₁.1 : ℝ)| ≤ 1 := by
      calc _ ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            calc _ ≤ ∑ _F₁ : Polynomial.degreeLT (ZMod 2) m, (2 : ℝ) ^ m :=
                  Finset.sum_le_sum (fun F₁ _ => by rw [← Int.cast_abs]; exact_mod_cast abs_evenHypercubeFibreSum_le_pow m V F₁.1)
              _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
                  rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]; simp
        _ = 1 := by rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]; field_simp
    calc _ ≤ 1 := htriv
      _ ≤ (M₀ : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hm_le
      _ ≤ max C0 (M₀ : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hm_pos.le

end EvenHypercubeAssembly


end Char2Chowla.Part22b2
