/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part19b1FibreVdCProp3
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 19b: Section 5 Assembly & Unconditional Exponent `1` Theorem A (NO `ε`)

This module formalizes **Section 5 Assembly** of Round 2 Part I over `(ZMod 2)[X]`, combining
`Char2Chowla.Part19a` (Lemma 1 `W(8)`) and `Char2Chowla.Part19b1` (Proposition 3 Fibre van der
Corput & divisor-moment bound `(2)` at `z = 5`) to prove **Theorem A** (`Case A`: `n = 2m`,
`h = h₀²`, `q = 2`) with **exponent `1` (`O_{h₀}(m⁻¹)` and `O_{h₀}((2m)⁻¹)`, NO `ε`)**.

## Main Results

* `Char2Chowla.Part19b.proposition_3_fibre_vdc`: re-exported Proposition 3 (Fibre van der Corput).
* `Char2Chowla.Part19b.good_fibre_trichotomy`: Section 5 trichotomy into Case `(i)`, Case `(ii-a)`,
  and Case `(ii-b)`.
* `Char2Chowla.Part19b.theorem_A_full_space_even_zmod2_expOne`:
  `|fullSpaceCorr (2 * m) h₀| ≤ C / m` for all `m ≥ M₀` (NO `ε`).
* `Char2Chowla.Part19b.theorem_A_full_space_even_deg_zmod2_expOne`:
  `|fullSpaceCorr (2 * m) h₀| ≤ C / (2 * m)` for all `2 * m ≥ N₀` (NO `ε`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part19b

open Polynomial Finset
open scoped Classical

/-! ## §1. Re-export of Proposition 3 (Fibre van der Corput) -/

/-- **Proposition 3 (fibre van der Corput bound, square-root form)**:
`|S(F₁; m)| ≤ 2 · 24^{ω_b/2} · 2^m · (2^{-(k+d_a)/2} + 2^{-(m-2d_a)/2})`. -/
theorem proposition_3_fibre_vdc {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hdb_ge : (m + 1) / 2 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := F₁.natDegree - d_b
    let k := m - F₁.natDegree
    |(Char2Chowla.Part19b1.fibreSum m h₀ F₁ : ℝ)| ≤
      2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
        ((2 : ℝ) ^ (-(((k + d_a : ℕ) : ℝ) / 2)) + (2 : ℝ) ^ (-(((m - 2 * d_a : ℕ) : ℝ) / 2))) :=
  Char2Chowla.Part19b1.proposition_3_fibre_vdc hm hF₁ hd1 hdm hmh S_b hSb hdb_ge

/-! ## §2. Section 5 parameters, degree sorting, and fibre trichotomy -/

section ParametersAndTrichotomy

open scoped Classical

/-- Section 5 parameters (`q = 2`). -/
noncomputable def K0 (m : ℕ) : ℕ := Nat.ceil (2 * Real.log (m : ℝ) / Real.log 2)
def hStar (m : ℕ) : ℕ := m / 8
noncomputable def j0 (m : ℕ) : ℕ := Nat.ceil (12 * Real.log (m : ℝ) / Real.log 2)
noncomputable def Lambda (m : ℕ) : ℕ := m / 2 - K0 m - j0 m

/-- Insertion sort by `natDegree` for `List (ZMod 2)[X]`. -/
def insertByDeg (P : (ZMod 2)[X]) : List (ZMod 2)[X] → List (ZMod 2)[X]
  | [] => [P]
  | Q :: qs => if P.natDegree ≤ Q.natDegree then P :: Q :: qs else Q :: insertByDeg P qs

def sortByDeg : List (ZMod 2)[X] → List (ZMod 2)[X]
  | [] => []
  | P :: ps => insertByDeg P (sortByDeg ps)

private lemma insertByDeg_perm (P : (ZMod 2)[X]) (l : List (ZMod 2)[X]) :
    (insertByDeg P l).Perm (P :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons Q qs ih =>
    unfold insertByDeg; split_ifs
    · exact List.Perm.refl _
    · exact (ih.cons Q).trans (List.Perm.swap P Q qs)

private lemma sortByDeg_perm (l : List (ZMod 2)[X]) : (sortByDeg l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons P ps ih => exact (insertByDeg_perm P _).trans (ih.cons P)

private lemma insertByDeg_pairwise (P : (ZMod 2)[X]) {l : List (ZMod 2)[X]}
    (hl : l.Pairwise (fun A B => A.natDegree ≤ B.natDegree)) :
    (insertByDeg P l).Pairwise (fun A B => A.natDegree ≤ B.natDegree) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons Q qs ih =>
    unfold insertByDeg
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
    (sortByDeg l).Pairwise (fun A B => A.natDegree ≤ B.natDegree) := by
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

private lemma tail_length_le_two {m : ℕ} {F₁ R : (ZMod 2)[X]} {tail : List (ZMod 2)[X]}
    (hF₁lt : F₁.natDegree < m) (hC3 : m - 1 < 3 * (Lambda m - j0 m + 1))
    (hR_mon : R.Monic) (htail_mon : ∀ P ∈ tail, P.Monic) (hF₁_Rt : F₁ = R * tail.prod)
    (htail_ge : ∀ P ∈ tail, Lambda m - j0 m + 1 ≤ P.natDegree) :
    tail.length ≤ 2 := by
  have hsum_le : (tail.map Polynomial.natDegree).sum ≤ F₁.natDegree := by
    have h1 := congrArg Polynomial.natDegree hF₁_Rt
    rw [Polynomial.natDegree_mul hR_mon.ne_zero (list_prod_monic_and_deg tail htail_mon).1.ne_zero,
      (list_prod_monic_and_deg tail htail_mon).2] at h1
    omega
  have hmul : tail.length * (Lambda m - j0 m + 1) ≤ (tail.map Polynomial.natDegree).sum := by
    clear hF₁_Rt hsum_le htail_mon
    induction tail with
    | nil => simp
    | cons P ps ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
      have hP := htail_ge P List.mem_cons_self
      have hps := ih (fun Q hQ => htail_ge Q (List.mem_cons_of_mem P hQ))
      omega
  by_contra hgt
  have h3 : 3 ≤ tail.length := by omega
  have h3m : 3 * (Lambda m - j0 m + 1) ≤ tail.length * (Lambda m - j0 m + 1) :=
    Nat.mul_le_mul_right _ h3
  omega

/-- **Section 5 fibre trichotomy**: every good fibre (`1 ≤ k ≤ K₀`, `h ≤ h_*`) falls into
Case `(i)` (good divisor in `[j₀, Λ]`), Case `(ii-a)` (`F₁ = R · P`), or Case `(ii-b)`
(`F₁ = R · P₁ · P₂`). -/
theorem good_fibre_trichotomy {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (hh₀ : h₀ ≠ 0) (hF₁lt : F₁.natDegree < m)
    (hkK : m - F₁.natDegree ≤ K0 m) (hh : (Char2Chowla.Part17a.sqfullPart F₁).natDegree ≤ hStar m)
    (hC2 : hStar m + h₀.natDegree < Lambda m)
    (hC3 : m - 1 < 3 * (Lambda m - j0 m + 1))
    (hC5 : j0 m ≤ Lambda m) (hLm : Lambda m < m - K0 m) :
    let G_F := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)).filter
      (fun P => ¬ (P ∣ h₀))
    (∃ S_b ⊆ G_F,
        j0 m ≤ F₁.natDegree - (∏ P ∈ S_b, P).natDegree ∧
        F₁.natDegree - (∏ P ∈ S_b, P).natDegree ≤ Lambda m) ∨
    (∃ R P : (ZMod 2)[X],
        F₁ = R * P ∧ R.Monic ∧ P ∈ G_F ∧ R.natDegree < j0 m) ∨
    (∃ R P₁ P₂ : (ZMod 2)[X],
        F₁ = R * P₁ * P₂ ∧ R.Monic ∧ P₁ ∈ G_F ∧ P₂ ∈ G_F ∧
        R.natDegree < j0 m ∧ Lambda m - j0 m < P₁.natDegree ∧
        Lambda m - j0 m < P₂.natDegree ∧ P₁.natDegree ≤ F₁.natDegree - Lambda m) := by
  intro G_F
  set S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁)
  set Bad := S'.filter (fun P => P ∣ h₀)
  set H := Char2Chowla.Part17a.sqfullPart F₁
  set FG := H * ∏ P ∈ Bad, P
  have hS'prime : ∀ P ∈ S', Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS'mon : ∀ P ∈ S', P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hS'prime P hP).ne_zero
  obtain ⟨hFa_mon, _, hF₁_ab, _, _⟩ :=
    Char2Chowla.Part19b1.split_Fa_Fb_props hF₁ G_F (Finset.filter_subset _ _)
  have hSdiff : S' \ G_F = Bad := by
    ext P; simp only [G_F, Bad, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hFG_eq : FG = (∏ P ∈ S' \ G_F, P) * H := by rw [hSdiff]; dsimp only [FG]; ring
  have hFG_mon : FG.Monic := by rwa [hFG_eq]
  have hF₁_prod : F₁ = FG * ∏ P ∈ G_F, P := by rwa [hFG_eq]
  have hBad_deg : (∏ P ∈ Bad, P).natDegree ≤ h₀.natDegree :=
    Polynomial.natDegree_le_of_dvd ((Char2Chowla.Part17a.prod_primes_dvd_iff Bad
      (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1) h₀).mpr (fun _ hP => (Finset.mem_filter.mp hP).2)) hh₀
  have hFG_deg_lt : FG.natDegree < Lambda m := by
    have h1 : FG.natDegree = H.natDegree + (∏ P ∈ Bad, P).natDegree :=
      Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfullPart_ne_zero F₁)
        (Polynomial.monic_prod_of_monic Bad _ (fun P hP => hS'mon P (Finset.mem_filter.mp hP).1)).ne_zero
    omega
  set L := sortByDeg G_F.toList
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
  by_cases hcase1 : ∃ i ≤ L.length, j0 m ≤ s i ∧ s i ≤ Lambda m
  · left
    obtain ⟨i, hi_le, hlo, hhi⟩ := hcase1
    set Sb := (L.drop i).toFinset
    have hSb_deg : (∏ P ∈ Sb, P).natDegree = ((L.drop i).map Polynomial.natDegree).sum := by
      have hprod_eq : ∏ P ∈ Sb, P = (L.drop i).prod := by
        dsimp only [Sb]
        rw [List.prod_toFinset _ hL_nodup.drop]; simp
      rw [hprod_eq]
      exact (list_prod_monic_and_deg _ (fun P hP => hL_mon P (List.mem_of_mem_drop hP))).2
    have htot : s i + (∏ P ∈ Sb, P).natDegree = F₁.natDegree := by
      rw [hSb_deg, ← hslen]; dsimp only [s]
      rw [add_assoc, ← List.sum_append, ← List.map_append, List.take_append_drop, List.take_length]
    exact ⟨Sb, fun P hP => (hL_mem P).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hP)), by omega, by omega⟩
  · push Not at hcase1
    have hEx : ∃ i, i ≤ L.length ∧ j0 m ≤ s i := ⟨L.length, le_refl _, by omega⟩
    let iStar := Nat.find hEx
    have hiStar_spec : iStar ≤ L.length ∧ j0 m ≤ s iStar := Nat.find_spec hEx
    have hiStar_pos : 1 ≤ iStar := by
      by_contra h0; have h0' : iStar = 0 := by omega
      have hge := hiStar_spec.2; rw [h0'] at hge
      have := hcase1 0 (Nat.zero_le _) hge; simp [s] at this; omega
    have hprev_lt : s (iStar - 1) < j0 m := by
      by_contra hge; exact Nat.find_min hEx (by omega : iStar - 1 < iStar) ⟨by omega, by omega⟩
    have hiStar_gt : Lambda m < s iStar := hcase1 iStar hiStar_spec.1 hiStar_spec.2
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
    have htail_all_ge : ∀ P ∈ tail, Lambda m - j0 m + 1 ≤ P.natDegree := by
      rw [hcons] at htail_pw ⊢
      rcases List.pairwise_cons.mp htail_pw with ⟨hge, _⟩
      intro P hP; rcases List.mem_cons.mp hP with rfl | hP'
      · omega
      · exact le_trans (by omega) (hge P hP')
    have htail_le2 : tail.length ≤ 2 := tail_length_le_two hF₁lt hC3 hR_mon
      (fun P hP => hL_mon P (List.mem_of_mem_drop hP)) hF₁_Rt htail_all_ge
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
      have hP1ge : Lambda m - j0 m + 1 ≤ P₁.natDegree := htail_all_ge P₁ hP1t
      have hP2ge : Lambda m - j0 m + 1 ≤ P₂.natDegree := htail_all_ge P₂ hP2t
      have hF₁_eq : F₁ = R * P₁ * P₂ := by rw [hF₁_Rt, htail_eq]; simp [mul_assoc]
      have hP1m := hL_mon P₁ (List.mem_of_mem_drop (i := iStar - 1) hP1t)
      have hP2m := hL_mon P₂ (List.mem_of_mem_drop (i := iStar - 1) hP2t)
      have hdeg_eq : F₁.natDegree = R.natDegree + P₁.natDegree + P₂.natDegree := by
        rw [hF₁_eq, Polynomial.natDegree_mul (hR_mon.mul hP1m).ne_zero hP2m.ne_zero,
          Polynomial.natDegree_mul hR_mon.ne_zero hP1m.ne_zero]
      have hP1eq : P₁ = L[iStar - 1]'(by omega) := (List.cons.inj (htail_eq.symm.trans hcons)).1
      have hP1eq_deg : P₁.natDegree = (L[iStar - 1]'(by omega)).natDegree := congrArg Polynomial.natDegree hP1eq
      have hpw' : P₁.natDegree ≤ P₂.natDegree := by
        rw [htail_eq] at htail_pw; exact (List.pairwise_cons.mp htail_pw).1 P₂ (by simp)
      exact ⟨R, P₁, P₂, hF₁_eq, hR_mon, hP1G, hP2G, by omega, by omega, by omega, by omega⟩
    | _ :: _ :: _ :: _ => simp [htail_eq] at htail_le2

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  rw [Real.log_rpow hxpos] at h1
  linarith

private lemma param_inequalities (h₀ : (ZMod 2)[X]) :
    ∃ M₀ : ℕ, 1000 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      1 ≤ K0 m ∧ K0 m < m ∧ 1 ≤ j0 m ∧
      2 * K0 m + h₀.natDegree ≤ m ∧
      hStar m + h₀.natDegree < Lambda m ∧
      m - 1 < 3 * (Lambda m - j0 m + 1) ∧
      2 * (K0 m + j0 m + 1) ≤ m ∧
      j0 m ≤ Lambda m ∧ j0 m ≤ m / 3 ∧ m / 4 ≤ Lambda m - j0 m ∧
      Lambda m < m - K0 m ∧ hStar m < m ∧
      (2 : ℝ) ^ (-(K0 m : ℝ)) ≤ 1 / (m : ℝ) ∧
      (2 : ℝ) ^ (-(j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹ ∧
      (2 : ℝ) ^ (-(hStar m : ℝ) / 2) ≤ 64 / (m : ℝ) ∧
      (j0 m : ℝ) * (2 * (K0 m : ℝ) + 3 * (j0 m : ℝ) + 2) ≤ 40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by
  set M₀ : ℕ := max 10000000 (100 * h₀.natDegree + 10000000)
  refine ⟨M₀, by omega, fun m hm => ?_⟩
  have hm_big : 10000000 ≤ m := le_trans (le_max_left _ _) hm
  have hm_deg : 100 * h₀.natDegree + 10000000 ≤ m := le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := Char2Chowla.Part17h.half_lt_log_two
  have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_lin : Real.log (m : ℝ) ≤ (m : ℝ) / 2000 + 2000 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (m : ℝ) / 2000)
    rw [Real.log_div hm_pos.ne' (by norm_num : (2000 : ℝ) ≠ 0)] at h1
    have h2 : Real.log 2000 ≤ 2000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  have hlog_q : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hm1
  have hdiv_log : Real.log (m : ℝ) / Real.log 2 ≤ 2 * Real.log (m : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]
    have hmul := mul_lt_mul_of_pos_left hlog2_half (by positivity : (0 : ℝ) < 2 * Real.log (m : ℝ))
    linarith
  have hK0_le_lin : K0 m ≤ m / 100 := by
    have hceil : (K0 m : ℝ) < 2 * Real.log (m : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv : 2 * Real.log (m : ℝ) / Real.log 2 ≤ 4 * Real.log (m : ℝ) := by
      rw [mul_div_assoc]; linarith
    have h3 : K0 m * 100 < m := by
      have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
      exact_mod_cast (show (K0 m : ℝ) * 100 < (m : ℝ) by linarith)
    omega
  have hj0_le_lin : j0 m ≤ m / 50 := by
    have hceil : (j0 m : ℝ) < 12 * Real.log (m : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hdiv : 12 * Real.log (m : ℝ) / Real.log 2 ≤ 24 * Real.log (m : ℝ) := by
      rw [mul_div_assoc]; linarith
    have h3 : j0 m * 50 < m := by
      have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
      exact_mod_cast (show (j0 m : ℝ) * 50 < (m : ℝ) by linarith)
    omega
  have hK0_pos : 1 ≤ K0 m := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have h := Nat.le_ceil (2 * Real.log (m : ℝ) / Real.log 2)
    change 2 * Real.log (m : ℝ) / Real.log 2 ≤ (K0 m : ℝ) at h
    rw [h0, Nat.cast_zero] at h; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hlog_pos) hlog2_pos])
  have hj0_pos : 1 ≤ j0 m := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have h := Nat.le_ceil (12 * Real.log (m : ℝ) / Real.log 2)
    change 12 * Real.log (m : ℝ) / Real.log 2 ≤ (j0 m : ℝ) at h
    rw [h0, Nat.cast_zero] at h; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 12) hlog_pos) hlog2_pos])
  have h2K : (2 : ℝ) ^ (-(K0 m : ℝ)) ≤ 1 / (m : ℝ) := by
    have hceilK : 2 * Real.log (m : ℝ) / Real.log 2 ≤ (K0 m : ℝ) := Nat.le_ceil _
    have h2 : Real.log (m : ℝ) ≤ (K0 m : ℝ) * Real.log 2 := by
      have := (div_le_iff₀ hlog2_pos).mp hceilK; linarith
    have h3 : (m : ℝ) ≤ (2 : ℝ) ^ (K0 m : ℝ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log hm_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]; exact inv_anti₀ hm_pos h3
  have h2j : (2 : ℝ) ^ (-(j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹ := by
    have hceilJ : 12 * Real.log (m : ℝ) / Real.log 2 ≤ (j0 m : ℝ) := Nat.le_ceil _
    have h2 : 6 * Real.log (m : ℝ) ≤ ((j0 m : ℝ) / 2) * Real.log 2 := by
      have := (div_le_iff₀ hlog2_pos).mp hceilJ; linarith
    have h3 : (m : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ ((j0 m : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (pow_pos hm_pos 6), Real.log_pow]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [show -(j0 m : ℝ) / 2 = -((j0 m : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (pow_pos hm_pos 6) h3
  have h2hs : (2 : ℝ) ^ (-(hStar m : ℝ) / 2) ≤ 64 / (m : ℝ) := by
    have h3 : (m : ℝ) / 64 ≤ (2 : ℝ) ^ ((hStar m : ℝ) / 2) := by
      have hexp : Real.log 2 * ((hStar m : ℝ) / 2) ≤ Real.exp (Real.log 2 * ((hStar m : ℝ) / 2)) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
      have hhs_ge : (m : ℝ) / 16 ≤ (hStar m : ℝ) := by
        have h8n : m ≤ 8 * (m / 8) + 7 := by omega
        have h8r : (m : ℝ) ≤ 8 * ((m / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast h8n
        have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
        dsimp only [hStar]; linarith
      have hmul := mul_le_mul_of_nonneg_right hlog2_half.le (by positivity : (0 : ℝ) ≤ (hStar m : ℝ) / 2)
      linarith
    rw [show -(hStar m : ℝ) / 2 = -((hStar m : ℝ) / 2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) / 64) h3
  have hprod_jK : (j0 m : ℝ) * (2 * (K0 m : ℝ) + 3 * (j0 m : ℝ) + 2) ≤
      40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hmq1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hK_q : (K0 m : ℝ) ≤ 17 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hceil : (K0 m : ℝ) < 2 * Real.log (m : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiv : 2 * Real.log (m : ℝ) / Real.log 2 ≤ 4 * Real.log (m : ℝ) := by
        rw [mul_div_assoc]; linarith
      linarith
    have hj_q : (j0 m : ℝ) ≤ 97 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hceil : (j0 m : ℝ) < 12 * Real.log (m : ℝ) / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiv : 12 * Real.log (m : ℝ) / Real.log 2 ≤ 24 * Real.log (m : ℝ) := by
        rw [mul_div_assoc]; linarith
      linarith
    have hsum_q : 2 * (K0 m : ℝ) + 3 * (j0 m : ℝ) + 2 ≤ 327 * (m : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hsq : ((m : ℝ) ^ (1 / 4 : ℝ)) * ((m : ℝ) ^ (1 / 4 : ℝ)) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    calc (j0 m : ℝ) * (2 * (K0 m : ℝ) + 3 * (j0 m : ℝ) + 2)
        ≤ (97 * (m : ℝ) ^ (1 / 4 : ℝ)) * (327 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hj_q hsum_q (by positivity) (by positivity)
      _ = 31719 * (((m : ℝ) ^ (1 / 4 : ℝ)) * ((m : ℝ) ^ (1 / 4 : ℝ))) := by ring
      _ = 31719 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [hsq]
      _ ≤ 40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by linarith [show (0 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) by positivity]
  refine ⟨hK0_pos, by omega, hj0_pos, by omega, ?_, ?_, by omega, ?_, by omega, ?_, ?_, ?_,
    h2K, h2j, h2hs, hprod_jK⟩ <;> dsimp only [Lambda, hStar] <;> omega

end ParametersAndTrichotomy

/-! ## §3. Case `(i)`, Case `(ii-a)`, and Case `(ii-b)` contribution bounds -/

section CaseBounds

open scoped Classical

private lemma choose_add_four_le (d : ℕ) : (Nat.choose (d + 4) d : ℝ) ≤ ((d + 4 : ℕ) : ℝ) ^ 4 := by
  have hle : ∀ k n : ℕ, Nat.choose n k ≤ n ^ k := by
    intro k
    induction k with
    | zero => intro n; simp
    | succ k ihk =>
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Nat.choose_succ_succ]
        have hpow : n ^ k + n ^ (k + 1) ≤ (n + 1) ^ (k + 1) := by
          conv_rhs => rw [pow_succ', add_mul, one_mul]
          have h1 : n ^ (k + 1) ≤ n * (n + 1) ^ k := by
            rw [pow_succ']; exact Nat.mul_le_mul_left n (Nat.pow_le_pow_left (Nat.le_succ n) k)
          have h2 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
          omega
        exact (Nat.add_le_add (ihk n) ihn).trans hpow
  have h1 : Nat.choose (d + 4) d = Nat.choose (d + 4) 4 := by rw [← Nat.choose_symm_add]
  have h4 : Nat.choose (d + 4) d ≤ (d + 4) ^ 4 := by rw [h1]; exact hle 4 (d + 4)
  exact_mod_cast h4

private lemma sum_Icc_two_neg_pow_le_one (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ k)⁻¹) ≤ 1 := by
  have hsub : Finset.Icc 1 K ⊆ (Finset.range K).image (· + 1) := by
    intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
  calc ∑ k ∈ Finset.Icc 1 K, ((2 : ℝ) ^ k)⁻¹
      ≤ ∑ k ∈ (Finset.range K).image (· + 1), ((2 : ℝ) ^ k)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ, mul_inv, one_div, inv_pow, mul_comm])
    _ ≤ (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left (Char2Chowla.Part17a.geom_range_sum_le (by norm_num) (by norm_num) K) (by norm_num)
    _ = 1 := by norm_num

private lemma case_i_bound {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hKm : K0 m < m)
    (hC1 : 2 * K0 m + h₀.natDegree ≤ m) (hC4 : 2 * (K0 m + j0 m + 1) ≤ m)
    (h2j : (2 : ℝ) ^ (-(j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹) :
    let S_i := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K0 m ∧
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
        (fun P => ¬ (P ∣ h₀)),
        j0 m ≤ F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree ∧
        F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree ≤ Lambda m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_i, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| ≤ 64 / (m : ℝ) := by
  intro S_i
  have hpt : ∀ F₁ ∈ S_i, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| ≤
      4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
        (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0 m : ℝ) / 2) := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk1, hkK, S_b, hSb, hlo, hhi⟩ := (Finset.mem_filter.mp hF₁).2
    have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
    have hdb_ge : (m + 1) / 2 ≤ (∏ P ∈ S_b, P).natDegree := by dsimp only [Lambda] at hhi; omega
    have hvdc := proposition_3_fibre_vdc (by omega) hF₁0 (by omega) hF₁lt (by omega) S_b hSb hdb_ge
    have h24_5 : (24 : ℝ) ^ ((S_b.card : ℝ) / 2) ≤ (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
      have hcard_le : S_b.card ≤ (Char2Chowla.Part17a.irredSupp F₁.1).card :=
        Finset.card_le_card (fun P hP =>
          (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp (Finset.mem_filter.mp (hSb hP)).1).1)
      have hsqrt : (24 : ℝ) ^ ((S_b.card : ℝ) / 2) ≤ (5 : ℝ) ^ S_b.card := by
        rw [show (S_b.card : ℝ) / 2 = (1 / 2 : ℝ) * (S_b.card : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24), Real.rpow_natCast]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have hsq : ((24 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 24 := by
          rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]; norm_num
        nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ (1 / 2 : ℝ) by positivity]
      exact hsqrt.trans (pow_le_pow_right₀ (by norm_num) hcard_le)
    have he1 : (2 : ℝ) ^ (-(((m - F₁.1.natDegree + (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(j0 m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (j0 m : ℝ) ≤ ((m - F₁.1.natDegree + (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j0 m ≤ m - F₁.1.natDegree + (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree))
        linarith)
    have he2 : (2 : ℝ) ^ (-(((m - 2 * (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(j0 m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (j0 m : ℝ) ≤ ((m - 2 * (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) := by
          dsimp only [Lambda] at hhi
          exact_mod_cast (by omega : j0 m ≤ m - 2 * (F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree))
        linarith)
    calc |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|
        ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ m *
            ((2 : ℝ) ^ (-(j0 m : ℝ) / 2) + (2 : ℝ) ^ (-(j0 m : ℝ) / 2)) :=
          hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
      _ ≤ 4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0 m : ℝ) / 2) := by
          rw [← two_mul]
          calc _ ≤ 2 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m *
                (2 * (2 : ℝ) ^ (-(j0 m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h24_5 (by norm_num)) (by positivity)) (by positivity)
            _ = _ := by ring
  have hfiber : (∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
      ∑ k ∈ Finset.Icc 1 (K0 m), (2 : ℝ) ^ (m - k) * ((m + 4 : ℕ) : ℝ) ^ 4 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun F₁ : Polynomial.degreeLT (ZMod 2) m => m - F₁.1.natDegree)
      (t := Finset.Icc 1 (K0 m))
      (fun F₁ hF₁ => Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hF₁).2.2.1, (Finset.mem_filter.mp hF₁).2.2.2.1⟩)]
    refine Finset.sum_le_sum (fun k hk => ?_)
    set Sk := S_i.filter (fun F₁ => m - F₁.1.natDegree = k)
    let emb : {F₁ : Polynomial.degreeLT (ZMod 2) m // F₁ ∈ Sk} → Char2Chowla.Part16.MonicDeg (m - k) :=
      fun x => ⟨x.1.1, Char2Chowla.Part17a.monic_of_ne_zero (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2.1, by
        have hlt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT x.1.2 (by omega)
        have hkeq := (Finset.mem_filter.mp x.2).2; omega⟩
    have hsum_eq : (∑ F₁ ∈ Sk, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
        ∑ F : Char2Chowla.Part16.MonicDeg (m - k), (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card := by
      rw [← Finset.sum_coe_sort Sk,
        ← Finset.sum_image (f := fun F : Char2Chowla.Part16.MonicDeg (m - k) =>
          (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card) (g := emb)
          (fun a _ b _ h => Subtype.ext (Subtype.ext (congrArg (fun x : Char2Chowla.Part16.MonicDeg (m - k) => x.1) h)))]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have hdm : (∑ F : Char2Chowla.Part16.MonicDeg (m - k), (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F.1).card) ≤
        (2 : ℝ) ^ (m - k) * (Nat.choose (m - k + 4) (m - k) : ℝ) := by
      exact_mod_cast Char2Chowla.Part19b1.sum_five_pow_omega_monicDeg (m - k)
    have hch : (Nat.choose (m - k + 4) (m - k) : ℝ) ≤ ((m + 4 : ℕ) : ℝ) ^ 4 :=
      (choose_add_four_le (m - k)).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast (by omega : m - k + 4 ≤ m + 4)) 4)
    exact hsum_eq.trans (hdm.trans (mul_le_mul_of_nonneg_left hch (by positivity)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : ((m + 4 : ℕ) : ℝ) ^ 4 ≤ 16 * (m : ℝ) ^ 4 := by
    calc ((m + 4 : ℕ) : ℝ) ^ 4 ≤ (2 * (m : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m + 4 ≤ 2 * m)) 4
      _ = 16 * (m : ℝ) ^ 4 := by ring
  calc (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_i, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_i,
          (4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0 m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = 4 * (2 : ℝ) ^ (-(j0 m : ℝ) / 2) * (1 / (2 : ℝ) ^ m) *
          ∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
        have hpull : (∑ F₁ ∈ S_i, 4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0 m : ℝ) / 2)) =
            (4 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(j0 m : ℝ) / 2)) *
              ∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hpull, show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
        field_simp
    _ ≤ 4 * (2 : ℝ) ^ (-(j0 m : ℝ) / 2) * ((m + 4 : ℕ) : ℝ) ^ 4 *
          ∑ k ∈ Finset.Icc 1 (K0 m), ((2 : ℝ) ^ k)⁻¹ := by
        have hsum2 : (1 / (2 : ℝ) ^ m) * ∑ k ∈ Finset.Icc 1 (K0 m), (2 : ℝ) ^ (m - k) * ((m + 4 : ℕ) : ℝ) ^ 4 =
            ((m + 4 : ℕ) : ℝ) ^ 4 * ∑ k ∈ Finset.Icc 1 (K0 m), ((2 : ℝ) ^ k)⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 hKm.le
          rw [show (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k by rw [← pow_add]; congr 1; omega]
          field_simp
        calc _ ≤ 4 * (2 : ℝ) ^ (-(j0 m : ℝ) / 2) * ((1 / (2 : ℝ) ^ m) *
                ∑ k ∈ Finset.Icc 1 (K0 m), (2 : ℝ) ^ (m - k) * ((m + 4 : ℕ) : ℝ) ^ 4) := by
              rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hfiber (by positivity)
          _ = _ := by rw [hsum2]; ring
    _ ≤ 4 * ((m : ℝ) ^ (6 : ℕ))⁻¹ * (16 * (m : ℝ) ^ 4) * 1 :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h2j (by norm_num)) hm4
          (by positivity) (by positivity)) (sum_Icc_two_neg_pow_le_one (K0 m))
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ ≤ 64 / (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [show (m : ℝ) ^ (6 : ℕ) = (m : ℝ) ^ 4 * (m : ℝ) * (m : ℝ) by ring]
        field_simp; nlinarith [pow_pos hm_pos 4]

private lemma case_iia_stratum_bound {m k i : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hk1 : 1 ≤ k) (hkK : k ≤ K0 m) (hilt : i < j0 m)
    (hC1 : 2 * K0 m + h₀.natDegree ≤ m) (hC4 : 2 * (K0 m + j0 m + 1) ≤ m) (hj3 : j0 m ≤ m / 3) :
    let strat := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = k ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree = i)
    (∑ F₁ ∈ strat, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) ≤
      ((2 : ℝ) ^ (m - k) / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2)) := by
  intro strat
  set d := m - k
  have hdi_pos : 1 ≤ d - i := by omega
  have hpt : ∀ F₁ ∈ strat,
      |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| ≤ 20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hkeq, R, P, hRP, hRm, hPG, hRdeg⟩ := (Finset.mem_filter.mp hF₁).2
    have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
    have hPprime := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
    have hPmon := Char2Chowla.Part17a.monic_of_ne_zero hPprime.ne_zero
    have hPdeg : P.natDegree = d - i := by
      have := congrArg Polynomial.natDegree hRP
      rw [Polynomial.natDegree_mul hRm.ne_zero hPmon.ne_zero, hRdeg] at this; omega
    have hdb_ge : (m + 1) / 2 ≤ (∏ Q ∈ ({P} : Finset (ZMod 2)[X]), Q).natDegree := by
      rw [Finset.prod_singleton, hPdeg]; omega
    have hvdc := proposition_3_fibre_vdc (by omega) hF₁0 (by omega) hF₁lt (by omega) {P}
      (Finset.singleton_subset_iff.mpr hPG) hdb_ge
    dsimp only at hvdc
    rw [Finset.prod_singleton, Finset.card_singleton, hPdeg,
      show F₁.1.natDegree - (d - i) = i by omega] at hvdc
    have he1 : (2 : ℝ) ^ (-(((m - F₁.1.natDegree + i : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (i : ℝ) ≤ ((m - F₁.1.natDegree + i : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ m - F₁.1.natDegree + i)
        linarith)
    have he2 : (2 : ℝ) ^ (-(((m - 2 * i : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (i : ℝ) ≤ ((m - 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ m - 2 * i)
        linarith)
    have h4sqrt : 4 * (24 : ℝ) ^ ((1 : ℝ) / 2) ≤ 20 := by
      have hsq : ((24 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 24 := by
        rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]; norm_num
      nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
    calc |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|
        ≤ 2 * (24 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ m *
            ((2 : ℝ) ^ (-(i : ℝ) / 2) + (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
          hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
      _ = (4 * (24 : ℝ) ^ ((1 : ℝ) / 2)) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2) := by push_cast; ring
      _ ≤ 20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4sqrt (by positivity)) (by positivity)
  have hcard : (strat.card : ℝ) ≤ (2 : ℝ) ^ d / ((m : ℝ) / 2) := by
    set Target := Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset (d - i)
    let f : Polynomial.degreeLT (ZMod 2) m → (ZMod 2)[X] × (ZMod 2)[X] := fun F₁ =>
      if h : ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
          P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
            (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree = i then
        (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else (0, 0)
    have hmaps : ∀ F₁ ∈ strat, f F₁ ∈ Target := by
      intro F₁ hF₁
      have hEx := (Finset.mem_filter.mp hF₁).2.2.2
      have hkeq := (Finset.mem_filter.mp hF₁).2.2.1
      have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
      set R' := Classical.choose hEx
      set P' := Classical.choose (Classical.choose_spec hEx)
      obtain ⟨hRP, hRm, hPG, hRdeg⟩ := Classical.choose_spec (Classical.choose_spec hEx)
      have hPprime := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
      have hPdeg : P'.natDegree = d - i := by
        have hdeg := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hPprime.ne_zero).ne_zero] at hdeg
        change F₁.1.natDegree = R'.natDegree + P'.natDegree at hdeg
        change R'.natDegree = i at hRdeg
        omega
      exact Finset.mem_product.mpr ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRdeg⟩,
        Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hPprime.irreducible, hPdeg⟩⟩
    have hinj : ((strat : Set _)).InjOn f := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hEx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2.2.2
      have hEx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2.2.2
      dsimp only [f] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hEx1), dite_eq_left_of_eq_true (eq_true hEx2)] at hEq
      have hmulEq := congrArg (fun p : (ZMod 2)[X] × (ZMod 2)[X] => p.1 * p.2) hEq
      dsimp only at hmulEq
      exact Subtype.ext (by
        rw [(Classical.choose_spec (Classical.choose_spec hEx1)).1,
          (Classical.choose_spec (Classical.choose_spec hEx2)).1]
        exact hmulEq)
    have hc : strat.card ≤ 2 ^ i * Char2Chowla.Part17a.I2 (d - i) :=
      (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
        (by rw [Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl)
    have hI2 := Char2Chowla.Part17a.I2_upper_bound hdi_pos
    rw [Real.rpow_natCast] at hI2
    have hdi_r : (m : ℝ) / 2 ≤ ((d - i : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ 2 * ((d - i : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (d - i))
      linarith
    have hI2_div : (Char2Chowla.Part17a.I2 (d - i) : ℝ) ≤ (2 : ℝ) ^ (d - i) / ((m : ℝ) / 2) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        linarith
      rw [le_div_iff₀ hm_pos]
      calc (Char2Chowla.Part17a.I2 (d - i) : ℝ) * ((m : ℝ) / 2)
          ≤ ((d - i : ℕ) : ℝ) * (Char2Chowla.Part17a.I2 (d - i) : ℝ) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdi_r (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (d - i) := hI2
    calc (strat.card : ℝ) ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 (d - i) : ℝ) := by exact_mod_cast hc
      _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ (d - i) / ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left hI2_div (by positivity)
      _ = (2 : ℝ) ^ d / ((m : ℝ) / 2) := by rw [mul_div_assoc', ← pow_add]; congr 2; omega
  calc (∑ F₁ ∈ strat, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|)
      ≤ (strat.card : ℝ) * (20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
        (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add (le_refl _) ih)

private lemma case_iia_bound {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hKm : K0 m < m)
    (hC1 : 2 * K0 m + h₀.natDegree ≤ m) (hC4 : 2 * (K0 m + j0 m + 1) ≤ m) (hj3 : j0 m ≤ m / 3) :
    let S_iia := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K0 m ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree < j0 m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iia, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| ≤
      40 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by
  intro S_iia
  set pairs := Finset.Icc 1 (K0 m) ×ˢ Finset.range (j0 m)
  let stratum : ℕ × ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun ki =>
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ m - F₁.1.natDegree = ki.1 ∧
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree = ki.2)
  have hcover : S_iia ⊆ pairs.biUnion stratum := by
    intro F₁ hF₁
    obtain ⟨hF₁0, hk1, hkK, R, P, hRP, hRm, hPG, hRlt⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨(m - F₁.1.natDegree, R.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩, Finset.mem_range.mpr hRlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, rfl, R, P, hRP, hRm, hPG, rfl⟩⟩
  have hsum_i : (∑ i ∈ Finset.range (j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have hr : ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ) / 2) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i := fun i => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    simp_rw [hr]
    refine Char2Chowla.Part17a.geom_range_sum_le (by positivity) ?_ (j0 m)
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hbi : (∑ F₁ ∈ S_iia, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) ≤
      ∑ ki ∈ pairs, ∑ F₁ ∈ stratum ki, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => abs_nonneg _)).trans
      (sum_biUnion_le_of_nonneg pairs stratum _ (fun _ => abs_nonneg _))
  calc (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iia, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ∑ ki ∈ pairs,
          ((2 : ℝ) ^ (m - ki.1) / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(ki.2 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hbi.trans (Finset.sum_le_sum (fun ⟨k, i⟩ hki => by
          obtain ⟨hk, hi⟩ := Finset.mem_product.mp hki
          exact case_iia_stratum_bound hm (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
            (Finset.mem_range.mp hi) hC1 hC4 hj3))) (by positivity)
    _ = (40 / (m : ℝ)) * (∑ k ∈ Finset.Icc 1 (K0 m), ((2 : ℝ) ^ k)⁻¹) *
          (∑ i ∈ Finset.range (j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2)) := by
        rw [Finset.sum_product, Finset.mul_sum]
        have hpull : (∑ k ∈ Finset.Icc 1 (K0 m),
            (1 / (2 : ℝ) ^ (2 * m)) * ∑ i ∈ Finset.range (j0 m),
              ((2 : ℝ) ^ (m - k) / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(i : ℝ) / 2))) =
            ∑ k ∈ Finset.Icc 1 (K0 m),
              ((40 / (m : ℝ)) * ((2 : ℝ) ^ k)⁻¹) * ∑ i ∈ Finset.range (j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 hKm.le
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k * (2 : ℝ) ^ m by
            rw [← pow_add, ← pow_add]; congr 1; omega]
          field_simp; ring
        rw [hpull, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ (40 / (m : ℝ)) * 1 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
        have hbase : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
          have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
            exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
          linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left (sum_Icc_two_neg_pow_le_one (K0 m)) (by positivity))
          hsum_i (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = 40 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by ring

private lemma case_iib_stratum_card {m k i r : ℕ}
    (hm : 16 ≤ m) (hLm4 : m / 4 ≤ Lambda m - j0 m) (hr : Lambda m - j0 m + 1 ≤ r) :
    let strat := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      m - F₁.1.natDegree = k ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = i ∧
        P₁.natDegree = r ∧ Lambda m - j0 m < P₂.natDegree)
    (strat.card : ℝ) ≤ (2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2) := by
  intro strat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set d := m - k
  by_cases hne : strat.Nonempty
  · obtain ⟨F0, hF0⟩ := hne
    obtain ⟨hkeq0, R0, P10, P20, hRP0, hRm0, hP10, hP20, hR0deg, hP10deg, hP20gt⟩ :=
      (Finset.mem_filter.mp hF0).2
    have hF0lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F0.2 (by omega)
    have hdeg0 : d = i + r + P20.natDegree := by
      have := congrArg Polynomial.natDegree hRP0
      rw [Polynomial.natDegree_mul (hRm0.mul (Char2Chowla.Part17a.monic_of_ne_zero hP10.ne_zero)).ne_zero
        (Char2Chowla.Part17a.monic_of_ne_zero hP20.ne_zero).ne_zero,
        Polynomial.natDegree_mul hRm0.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hP10.ne_zero).ne_zero,
        hR0deg, hP10deg] at this; omega
    set r2 := d - i - r
    set Target := (Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset r) ×ˢ
      Char2Chowla.Part17a.monicIrredFinset r2
    let f : Polynomial.degreeLT (ZMod 2) m → ((ZMod 2)[X] × (ZMod 2)[X]) × (ZMod 2)[X] := fun F₁ =>
      if h : ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
          Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = i ∧
          P₁.natDegree = r ∧ Lambda m - j0 m < P₂.natDegree then
        ((Classical.choose h, Classical.choose (Classical.choose_spec h)),
         Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
      else ((0, 0), 0)
    have hmaps : ∀ F₁ ∈ strat, f F₁ ∈ Target := by
      intro F₁ hF₁
      have hEx := (Finset.mem_filter.mp hF₁).2.2
      have hkeq := (Finset.mem_filter.mp hF₁).2.1
      have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
      set R' := Classical.choose hEx
      set P1' := Classical.choose (Classical.choose_spec hEx)
      set P2' := Classical.choose (Classical.choose_spec (Classical.choose_spec hEx))
      obtain ⟨hRP, hRm, hP1, hP2, hRd, hP1d, _⟩ :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
      have hP2d : P2'.natDegree = r2 := by
        have hdeg := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul (hRm.mul (Char2Chowla.Part17a.monic_of_ne_zero hP1.ne_zero)).ne_zero
          (Char2Chowla.Part17a.monic_of_ne_zero hP2.ne_zero).ne_zero,
          Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hP1.ne_zero).ne_zero] at hdeg
        change F₁.1.natDegree = R'.natDegree + P1'.natDegree + P2'.natDegree at hdeg
        change R'.natDegree = i at hRd
        change P1'.natDegree = r at hP1d
        omega
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRd⟩,
         Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP1, hP1d⟩⟩,
        Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP2, hP2d⟩⟩
    have hinj : ((strat : Set _)).InjOn f := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hEx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2.2
      have hEx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2.2
      dsimp only [f] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hEx1), dite_eq_left_of_eq_true (eq_true hEx2)] at hEq
      have hmulEq := congrArg (fun p : ((ZMod 2)[X] × (ZMod 2)[X]) × (ZMod 2)[X] => p.1.1 * p.1.2 * p.2) hEq
      dsimp only at hmulEq
      exact Subtype.ext (by
        rw [(Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx1))).1,
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx2))).1]
        exact hmulEq)
    have hc : strat.card ≤ 2 ^ i * Char2Chowla.Part17a.I2 r * Char2Chowla.Part17a.I2 r2 :=
      (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
        (by rw [Finset.card_product, Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl)
    have hI_bound : ∀ t : ℕ, m / 4 < t → (Char2Chowla.Part17a.I2 t : ℝ) ≤ (2 : ℝ) ^ t * (4 / (m : ℝ)) := by
      intro t ht
      have h := Char2Chowla.Part17a.I2_upper_bound (by omega : 1 ≤ t)
      rw [Real.rpow_natCast] at h
      have ht_ge : (m : ℝ) / 4 ≤ (t : ℝ) := by
        have : (m : ℝ) ≤ 4 * (t : ℝ) := by exact_mod_cast (by omega : m ≤ 4 * t)
        linarith
      rw [show (2 : ℝ) ^ t * (4 / (m : ℝ)) = (2 : ℝ) ^ t / ((m : ℝ) / 4) by field_simp]
      exact (le_div_iff₀ (by positivity)).mpr (by
        calc (Char2Chowla.Part17a.I2 t : ℝ) * ((m : ℝ) / 4)
            ≤ (t : ℝ) * (Char2Chowla.Part17a.I2 t : ℝ) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right ht_ge (Nat.cast_nonneg _)
          _ ≤ (2 : ℝ) ^ t := h)
    calc (strat.card : ℝ)
        ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 r : ℝ) * (Char2Chowla.Part17a.I2 r2 : ℝ) := by exact_mod_cast hc
      _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ r * (4 / (m : ℝ))) * ((2 : ℝ) ^ r2 * (4 / (m : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hI_bound r (by omega)) (by positivity))
            (hI_bound r2 (by omega)) (Nat.cast_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ d * (16 / (m : ℝ) ^ 2) := by
          have hd' : (2 : ℝ) ^ i * (2 : ℝ) ^ r * (2 : ℝ) ^ r2 = (2 : ℝ) ^ d := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc _ = ((2 : ℝ) ^ i * (2 : ℝ) ^ r * (2 : ℝ) ^ r2) * (16 / (m : ℝ) ^ 2) := by ring
            _ = _ := by rw [hd']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma case_iib_bound {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hKm : K0 m < m) (hLm4 : m / 4 ≤ Lambda m - j0 m)
    (hprod : (j0 m : ℝ) * (2 * (K0 m : ℝ) + 3 * (j0 m : ℝ) + 2) ≤ 40000 * (m : ℝ) ^ (1 / 2 : ℝ)) :
    let S_iib := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K0 m ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < j0 m ∧
        Lambda m - j0 m < P₁.natDegree ∧ Lambda m - j0 m < P₂.natDegree ∧
        P₁.natDegree ≤ F₁.1.natDegree - Lambda m)
    (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iib, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| ≤
      640000 / (m : ℝ) := by
  intro S_iib
  set rSet := Finset.Icc (Lambda m - j0 m + 1) (m - Lambda m)
  set triples := (Finset.Icc 1 (K0 m) ×ˢ Finset.range (j0 m)) ×ˢ rSet
  let strat : (ℕ × ℕ) × ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun kir =>
    (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
      m - F₁.1.natDegree = kir.1.1 ∧
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = kir.1.2 ∧
        P₁.natDegree = kir.2 ∧ Lambda m - j0 m < P₂.natDegree)
  have hcover : S_iib ⊆ triples.biUnion strat := by
    intro F₁ hF₁
    obtain ⟨_, hk1, hkK, R, P₁, P₂, hRP, hRm, hP1, hP2, hRlt, hP1gt, hP2gt, hP1le⟩ :=
      (Finset.mem_filter.mp hF₁).2
    have hF₁lt := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 (by omega)
    exact Finset.mem_biUnion.mpr ⟨((m - F₁.1.natDegree, R.natDegree), P₁.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hkK⟩,
        Finset.mem_range.mpr hRlt⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, R, P₁, P₂, hRP, hRm, hP1, hP2, rfl, rfl, hP2gt⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hrSet_card : (rSet.card : ℝ) ≤ 2 * (K0 m : ℝ) + 3 * (j0 m : ℝ) + 2 := by
    have hc : rSet.card ≤ 2 * K0 m + 3 * j0 m + 2 := by dsimp only [rSet, Lambda]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  have hbi : (∑ F₁ ∈ S_iib, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) ≤
      (2 : ℝ) ^ m * ∑ kir ∈ triples, ((strat kir).card : ℝ) := by
    calc _ ≤ ∑ _F₁ ∈ S_iib, (2 : ℝ) ^ m :=
          Finset.sum_le_sum (fun F₁ _ => by exact_mod_cast Char2Chowla.Part19b1.abs_fibreSum_le_pow m h₀ F₁.1)
      _ = (2 : ℝ) ^ m * (S_iib.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le) (by positivity)
  calc (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_iib, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m * ∑ kir ∈ triples, (2 : ℝ) ^ (m - kir.1.1) * (16 / (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbi.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun ⟨⟨k, i⟩, r⟩ hkir =>
            case_iib_stratum_card hm hLm4 (Finset.mem_Icc.mp (Finset.mem_product.mp hkir).2).1))
          (by positivity))) (by positivity)
    _ = (16 / (m : ℝ) ^ 2) * (j0 m : ℝ) * (rSet.card : ℝ) * ∑ k ∈ Finset.Icc 1 (K0 m), ((2 : ℝ) ^ k)⁻¹ := by
        rw [Finset.sum_product, Finset.sum_product]
        have hinner : ∀ k ∈ Finset.Icc 1 (K0 m),
            (∑ _i ∈ Finset.range (j0 m), ∑ _r ∈ rSet, (2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2)) =
              (j0 m : ℝ) * (rSet.card : ℝ) * ((2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2)) := fun k _ => by
          simp [mul_assoc]
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
        have hpull : (1 / (2 : ℝ) ^ (2 * m)) * ((2 : ℝ) ^ m *
            ((j0 m : ℝ) * (rSet.card : ℝ) * ∑ k ∈ Finset.Icc 1 (K0 m), (2 : ℝ) ^ (m - k) * (16 / (m : ℝ) ^ 2))) =
            ∑ k ∈ Finset.Icc 1 (K0 m), (16 / (m : ℝ) ^ 2) * (j0 m : ℝ) * (rSet.card : ℝ) * ((2 : ℝ) ^ k)⁻¹ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hkm : k ≤ m := le_trans (Finset.mem_Icc.mp hk).2 hKm.le
          rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k by
            rw [← pow_add, ← pow_add]; congr 1; omega]
          field_simp
        rw [← Finset.mul_sum] at hpull; exact hpull
    _ ≤ (16 / (m : ℝ) ^ 2) * ((j0 m : ℝ) * (2 * (K0 m : ℝ) + 3 * (j0 m : ℝ) + 2)) * 1 := by
        have h1 : (16 / (m : ℝ) ^ 2) * (j0 m : ℝ) * (rSet.card : ℝ) ≤
            (16 / (m : ℝ) ^ 2) * ((j0 m : ℝ) * (2 * (K0 m : ℝ) + 3 * (j0 m : ℝ) + 2)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrSet_card (by positivity)) (by positivity)
        exact mul_le_mul h1 (sum_Icc_two_neg_pow_le_one (K0 m))
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ ≤ (16 / (m : ℝ) ^ 2) * (40000 * (m : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 640000 / (m : ℝ) := by
        have hsqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        rw [show (16 / (m : ℝ) ^ 2) * (40000 * (m : ℝ) ^ (1 / 2 : ℝ)) =
          640000 * (m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * (m : ℝ)) by ring,
          div_le_div_iff₀ (mul_pos hm_pos hm_pos) hm_pos]
        nlinarith

end CaseBounds

/-! ## §4. Headline Theorem A: Unconditional Exponent `1` (`NO ε`) -/

section HeadlineTheoremA

open scoped Classical

private lemma fibreSum_zero_eq_zero {m : ℕ} (hm : 1 ≤ m) (h₀ : (ZMod 2)[X]) :
    Char2Chowla.Part19b1.fibreSum m h₀ 0 = 0 := by
  unfold Char2Chowla.Part19b1.fibreSum
  refine Finset.sum_eq_zero (fun F₀ _ => ?_)
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
  have hnsq : ¬ Squarefree (F₀.1 ^ 2) := fun hsq => by
    have hdeg0 : F₀.1.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit (hsq F₀.1 (by rw [sq]))
    rw [F₀.2.2] at hdeg0; omega
  rw [Char2Chowla.Part5.mu_of_not_squarefree _ hnsq, zero_mul]

/-- **Theorem A (Theorem 1.1 in Case A with exponent `1`, `m`-normalization, NO `ε`)**:
For every nonzero `h₀ ∈ (ZMod 2)[X]`, there exist `C > 0` and `M₀ : ℕ` such that for all `m ≥ M₀`,
`|fullSpaceCorr (2 * m) h₀| ≤ C / m`. -/
theorem theorem_A_full_space_even_zmod2_expOne
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤ C / (m : ℝ) := by
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hbase : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have hCsf_pos : 0 < Csf := inv_pos.mpr hbase
  set C : ℝ := 1 + 64 * Csf ^ 2 + 64 + 40 * Csf + 640000
  obtain ⟨M₀, hM₀_ge, hparams⟩ := param_inequalities h₀
  refine ⟨C, M₀, by positivity, fun m hm => ?_⟩
  obtain ⟨_, hKm, _, hC1, hC2, hC3, hC4, hC5, hj3, hLm4, hLm, hhs_lt, h2K, h2j, h2hs, hprod⟩ :=
    hparams m hm
  have hm1 : 1 ≤ m := by omega
  have hm16 : 16 ≤ m := by omega
  rw [Char2Chowla.Part16.fullSpaceCorr_even_frobenius m hm1 h₀, Finset.sum_comm, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m))]
  have htri : |∑ F₁ : Polynomial.degreeLT (ZMod 2) m,
      ∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| ≤
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl (fun F₁ _ => by rw [Char2Chowla.Part19b1.fibreSum_cast_eq]))
  set S_I := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
    F₁.1 ≠ 0 ∧ F₁.1.natDegree < m - K0 m)
  set S_II := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
    1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K0 m ∧
      hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
  set S_i := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
    F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K0 m ∧
    ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ h₀)),
      j0 m ≤ F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree ∧
      F₁.1.natDegree - (∏ P ∈ S_b, P).natDegree ≤ Lambda m)
  set S_iia := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
    F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K0 m ∧
    ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
      P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
        (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree < j0 m)
  set S_iib := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ =>
    F₁.1 ≠ 0 ∧ 1 ≤ m - F₁.1.natDegree ∧ m - F₁.1.natDegree ≤ K0 m ∧
    ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
      Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < j0 m ∧
      Lambda m - j0 m < P₁.natDegree ∧ Lambda m - j0 m < P₂.natDegree ∧
      P₁.natDegree ≤ F₁.1.natDegree - Lambda m)
  have hcover_all : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => F₁.1 ≠ 0) ⊆
      S_I ∪ S_II ∪ S_i ∪ S_iia ∪ S_iib := by
    intro F₁ hF₁
    have hF₁0 : F₁.1 ≠ 0 := (Finset.mem_filter.mp hF₁).2
    have hF₁lt : F₁.1.natDegree < m := Char2Chowla.Part16.natDegree_lt_of_mem_degreeLT F₁.2 hm1
    by_cases hI : F₁.1.natDegree < m - K0 m
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, hI⟩))))
    · have hk1 : 1 ≤ m - F₁.1.natDegree := by omega
      have hkK : m - F₁.1.natDegree ≤ K0 m := by omega
      by_cases hII : hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1, hkK, hII⟩))))
      · rcases good_fibre_trichotomy hF₁0 hh₀ hF₁lt hkK (Nat.le_of_not_lt hII) hC2 hC3 hC5 hLm with
          ⟨S_b, hSb, hlo, hhi⟩ | ⟨R, P, hRP, hRm, hPG, hRlt⟩ |
          ⟨R, P₁, P₂, hRP, hRm, hP1G, hP2G, hRlt, hP1gt, hP2gt, hP1le⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, hk1, hkK, S_b, hSb, hlo, hhi⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF₁0, hk1, hkK, R, P, hRP, hRm, hPG, hRlt⟩))
        · have hP1i := (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP1G).1).irreducible
          have hP2i := (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP2G).1).irreducible
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hF₁0, hk1, hkK, R, P₁, P₂, hRP, hRm, hP1i, hP2i, hRlt, hP1gt, hP2gt, hP1le⟩)
  have hsum_split : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) ≤
      (∑ F₁ ∈ S_I, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
      (∑ F₁ ∈ S_II, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
      (∑ F₁ ∈ S_i, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
      (∑ F₁ ∈ S_iia, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
      (∑ F₁ ∈ S_iib, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) := by
    have hfilt : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) =
        ∑ F₁ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => F₁.1 ≠ 0),
          |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun F₁ : Polynomial.degreeLT (ZMod 2) m => F₁.1 ≠ 0)]
      have hz : (∑ F₁ ∈ Finset.univ.filter (fun F₁ : Polynomial.degreeLT (ZMod 2) m => ¬ F₁.1 ≠ 0),
          |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) = 0 :=
        Finset.sum_eq_zero (fun F₁ hF₁ => by
          rw [not_not.mp (Finset.mem_filter.mp hF₁).2, fibreSum_zero_eq_zero hm1 h₀, Int.cast_zero, abs_zero])
      rw [hz, add_zero]
    rw [hfilt]
    have hU := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun F₁ : Polynomial.degreeLT (ZMod 2) m => |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|)
      hcover_all (fun _ _ _ => abs_nonneg _)
    have hle : ∀ (A B : Finset (Polynomial.degreeLT (ZMod 2) m)),
        (∑ F₁ ∈ A ∪ B, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) ≤
          (∑ F₁ ∈ A, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
          (∑ F₁ ∈ B, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) :=
      fun A B => sum_union_le_of_nonneg A B _ (fun _ => abs_nonneg _)
    linarith [hle (S_I ∪ S_II ∪ S_i ∪ S_iia) S_iib, hle (S_I ∪ S_II ∪ S_i) S_iia,
      hle (S_I ∪ S_II) S_i, hle S_I S_II]
  have hR_I : (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_I, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| ≤
      1 / (m : ℝ) := by
    have h2 : (∑ F₁ ∈ S_I, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) ≤
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m, ∑ F₁ ∈ S_I, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun F₁ _ => by rw [Char2Chowla.Part19b1.fibreSum_cast_eq]; exact Finset.abs_sum_le_sum_abs _ _)
    exact ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans
      (Char2Chowla.Part17a.region_I_real_bound h₀ hm1 hKm.le)).trans h2K
  have hR_II : (1 / (2 : ℝ) ^ (2 * m)) * ∑ F₁ ∈ S_II, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)| ≤
      64 * Csf ^ 2 / (m : ℝ) := by
    have h2 : (∑ F₁ ∈ S_II, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) ≤
        ∑ F₀ : Char2Chowla.Part16.MonicDeg m, ∑ F₁ ∈ S_II, |Char2Chowla.Part16.boxTerm m h₀ F₀ F₁| := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun F₁ _ => by rw [Char2Chowla.Part19b1.fibreSum_cast_eq]; exact Finset.abs_sum_le_sum_abs _ _)
    calc _ ≤ Csf ^ 2 * (2 : ℝ) ^ (-(hStar m : ℝ) / 2) :=
          (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
            (Char2Chowla.Part17a.region_II_real_bound h₀ (K := K0 m) hhs_lt)
      _ ≤ Csf ^ 2 * (64 / (m : ℝ)) := mul_le_mul_of_nonneg_left h2hs (by positivity)
      _ = 64 * Csf ^ 2 / (m : ℝ) := by ring
  have hR_i := case_i_bound (h₀ := h₀) hm16 hKm hC1 hC4 h2j
  have hR_iia := case_iia_bound (h₀ := h₀) hm16 hKm hC1 hC4 hj3
  have hR_iib := case_iib_bound (h₀ := h₀) hm16 hKm hLm4 hprod
  calc (1 / (2 : ℝ) ^ (2 * m)) * |∑ F₁ : Polynomial.degreeLT (ZMod 2) m,
          ∑ F₀ : Char2Chowla.Part16.MonicDeg m, Char2Chowla.Part16.boxTerm m h₀ F₀ F₁|
      ≤ (1 / (2 : ℝ) ^ (2 * m)) *
          ((∑ F₁ ∈ S_I, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
           (∑ F₁ ∈ S_II, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
           (∑ F₁ ∈ S_i, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
           (∑ F₁ ∈ S_iia, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|) +
           (∑ F₁ ∈ S_iib, |(Char2Chowla.Part19b1.fibreSum m h₀ F₁.1 : ℝ)|)) :=
        mul_le_mul_of_nonneg_left (htri.trans hsum_split) (by positivity)
    _ ≤ 1 / (m : ℝ) + 64 * Csf ^ 2 / (m : ℝ) + 64 / (m : ℝ) + 40 * Csf / (m : ℝ) + 640000 / (m : ℝ) := by
        linarith [hR_I, hR_II, hR_i, hR_iia, hR_iib]
    _ = C / (m : ℝ) := by dsimp only [C]; ring

/-- **Theorem A in the degree variable `n = 2m` (exponent `1`, NO `ε`)**:
For every nonzero `h₀ ∈ (ZMod 2)[X]`, there exist `C > 0` and `N₀ : ℕ` such that whenever `N₀ ≤ 2 * m`,
`|fullSpaceCorr (2 * m) h₀| ≤ C / (2 * m)`. -/
theorem theorem_A_full_space_even_deg_zmod2_expOne
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ m : ℕ, N₀ ≤ 2 * m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀| ≤ C / ((2 * m : ℕ) : ℝ) := by
  obtain ⟨C, M₀, hC, hM⟩ := theorem_A_full_space_even_zmod2_expOne h₀ hh₀
  refine ⟨2 * C, 2 * M₀, by linarith, fun m hm => ?_⟩
  have h1 := hM m (by omega)
  have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hcast]
  calc |Char2Chowla.Part16.fullSpaceCorr (2 * m) h₀|
      ≤ C / (m : ℝ) := h1
    _ = 2 * C / (2 * (m : ℝ)) := by ring

end HeadlineTheoremA

end Char2Chowla.Part19b
