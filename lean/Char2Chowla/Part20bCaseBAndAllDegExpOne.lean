/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part19bFibreVdCExponentOne
import Char2Chowla.Part20a2OddFibreVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 20b: Case B Odd-Degree Exponent-`1` Assembly & Combined All-Degree Square-Shift Theorem

This module completes the unconditional **exponent `1` (`O_{h₀}(n⁻¹)`, NO `ε`)** formalization
for square shifts `h = h₀²` over `(ZMod 2)[X]`:

1. **Case B (odd degree `n = 2m + 1`)**: combines `Char2Chowla.Part20a1` (odd-degree
   Double-Frobenius localization) and `Char2Chowla.Part20a2` (odd-degree fibre van der Corput
   bound) with the odd-degree good-fibre trichotomy (`odd_good_fibre_trichotomy`) and the
   divisor-moment bound at `z = 5` (`Part19b1.sum_five_pow_omega_monicDeg`) to prove both the
   stronger `L¹` fibre bound (`caseB_odd_fibre_l1_expOne`) and the normalized odd-degree
   correlation bounds `|fullSpaceCorr (2 * m + 1) h₀| ≤ C / m` and
   `|fullSpaceCorr (2 * m + 1) h₀| ≤ C / (2 * m + 1)`.
2. **Combined All-Degree Square-Shift Theorem**: merges Case A (`Part19b`) and Case B (`Part20b`)
   to establish `|fullSpaceCorr n h₀| ≤ C / n` unconditionally for **all** even and odd degrees
   `n ≥ N₀` (and `∀ n ≥ 1` in `theorem_all_degree_square_shift_zmod2_expOne_all_pos`), with NO `ε`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part20b

open Polynomial Finset
open scoped Classical

/-! ## §1. Re-export of odd-degree fibre van der Corput bound -/

/-- **Odd-degree fibre van der Corput bound (square-root form)**:
`|S_odd(F₁; m)| ≤ 2 · 24^{ω_b/2} · 2^{m + 1} · (2^{-(d_a + 1)/2} + 2^{-(m + 1 - 2 d_a)/2})`. -/
theorem proposition_odd_fibre_vdc {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 1 ≤ m) (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀.natDegree ≤ m)
    (S_b : Finset (ZMod 2)[X])
    (hSb : S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ h₀)))
    (hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree) :
    let d_b := (∏ P ∈ S_b, P).natDegree
    let d_a := m - d_b
    |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
      2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
        ((2 : ℝ) ^ (-(((d_a + 1 : ℕ) : ℝ) / 2)) + (2 : ℝ) ^ (-(((m + 1 - 2 * d_a : ℕ) : ℝ) / 2))) :=
  Char2Chowla.Part20a2.proposition_odd_fibre_vdc hm F₁ hh₀ S_b hSb hdb_ge

/-! ## §2. Odd-degree parameters, sorting, and fibre trichotomy -/

section OddParametersAndTrichotomy

/-- Odd-degree threshold `Λ'(m) = ⌊m/2⌋ - j₀(m)`. -/
noncomputable def LambdaOdd (m : ℕ) : ℕ := m / 2 - Char2Chowla.Part19b.j0 m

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

private lemma odd_tail_length_le_two {m : ℕ} {F₁ R : (ZMod 2)[X]} {tail : List (ZMod 2)[X]}
    (hF₁deg : F₁.natDegree = m) (hC3 : m < 3 * (LambdaOdd m - Char2Chowla.Part19b.j0 m + 1))
    (hR_mon : R.Monic) (htail_mon : ∀ P ∈ tail, P.Monic) (hF₁_Rt : F₁ = R * tail.prod)
    (htail_ge : ∀ P ∈ tail, LambdaOdd m - Char2Chowla.Part19b.j0 m + 1 ≤ P.natDegree) :
    tail.length ≤ 2 := by
  have hsum_le : (tail.map Polynomial.natDegree).sum ≤ m := by
    have h1 := congrArg Polynomial.natDegree hF₁_Rt
    rw [Polynomial.natDegree_mul hR_mon.ne_zero (list_prod_monic_and_deg tail htail_mon).1.ne_zero,
      (list_prod_monic_and_deg tail htail_mon).2, hF₁deg] at h1
    omega
  have hmul : tail.length * (LambdaOdd m - Char2Chowla.Part19b.j0 m + 1) ≤ (tail.map Polynomial.natDegree).sum := by
    clear hF₁_Rt hsum_le htail_mon
    induction tail with
    | nil => simp
    | cons P ps ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul, one_mul]
      have hP := htail_ge P List.mem_cons_self
      have hps := ih (fun Q hQ => htail_ge Q (List.mem_cons_of_mem P hQ))
      omega
  by_contra hgt
  have h3m : 3 * (LambdaOdd m - Char2Chowla.Part19b.j0 m + 1) ≤
      tail.length * (LambdaOdd m - Char2Chowla.Part19b.j0 m + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Odd-degree good-fibre trichotomy**: every `F₁ ∈ MonicDeg m` with `deg(sqfullPart F₁) ≤ h_*`
falls into Case `(i)` (good divisor in `[j₀, Λ']`), Case `(ii-a)` (`F₁ = R · P`), or Case `(ii-b)`
(`F₁ = R · P₁ · P₂`). -/
theorem odd_good_fibre_trichotomy {m : ℕ} {h₀ : (ZMod 2)[X]}
    (F₁ : Char2Chowla.Part16.MonicDeg m) (hh₀ : h₀ ≠ 0)
    (hh : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ Char2Chowla.Part19b.hStar m)
    (hC2 : Char2Chowla.Part19b.hStar m + h₀.natDegree < LambdaOdd m)
    (hC3 : m < 3 * (LambdaOdd m - Char2Chowla.Part19b.j0 m + 1))
    (hC5 : Char2Chowla.Part19b.j0 m ≤ LambdaOdd m) (hLm : LambdaOdd m < m) :
    let G_F := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ h₀))
    (∃ S_b ⊆ G_F,
        Char2Chowla.Part19b.j0 m ≤ m - (∏ P ∈ S_b, P).natDegree ∧
        m - (∏ P ∈ S_b, P).natDegree ≤ LambdaOdd m) ∨
    (∃ R P : (ZMod 2)[X],
        F₁.1 = R * P ∧ R.Monic ∧ P ∈ G_F ∧ R.natDegree < Char2Chowla.Part19b.j0 m) ∨
    (∃ R P₁ P₂ : (ZMod 2)[X],
        F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧ P₁ ∈ G_F ∧ P₂ ∈ G_F ∧
        R.natDegree < Char2Chowla.Part19b.j0 m ∧
        LambdaOdd m - Char2Chowla.Part19b.j0 m < P₁.natDegree ∧
        LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree ∧
        P₁.natDegree ≤ m - LambdaOdd m) := by
  intro G_F
  set S' := Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)
  set Bad := S'.filter (fun P => P ∣ h₀)
  set H := Char2Chowla.Part17a.sqfullPart F₁.1
  set FG := H * ∏ P ∈ Bad, P
  have hS'prime : ∀ P ∈ S', Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hS'mon : ∀ P ∈ S', P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hS'prime P hP).ne_zero
  obtain ⟨hFa_mon, _, hF₁_ab, _, _⟩ :=
    Char2Chowla.Part19b1.split_Fa_Fb_props F₁.2.1.ne_zero G_F (Finset.filter_subset _ _)
  have hSdiff : S' \ G_F = Bad := by ext P; simp only [G_F, Bad, Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hFG_eq : FG = (∏ P ∈ S' \ G_F, P) * H := by rw [hSdiff]; dsimp only [FG]; ring
  have hFG_mon : FG.Monic := by rwa [hFG_eq]
  have hF₁_prod : F₁.1 = FG * ∏ P ∈ G_F, P := by rwa [hFG_eq]
  have hBad_deg : (∏ P ∈ Bad, P).natDegree ≤ h₀.natDegree :=
    Polynomial.natDegree_le_of_dvd ((Char2Chowla.Part17a.prod_primes_dvd_iff Bad
      (fun P hP => hS'prime P (Finset.mem_filter.mp hP).1) h₀).mpr (fun _ hP => (Finset.mem_filter.mp hP).2)) hh₀
  have hFG_deg_lt : FG.natDegree < LambdaOdd m := by
    have h1 : FG.natDegree = H.natDegree + (∏ P ∈ Bad, P).natDegree :=
      Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1)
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
  have hslen : s L.length = m := by
    dsimp only [s]
    rw [List.take_length, ← (list_prod_monic_and_deg L hL_mon).2, hL_prod,
      ← Polynomial.natDegree_mul hFG_mon.ne_zero
        (by rw [← hL_prod]; exact (list_prod_monic_and_deg L hL_mon).1.ne_zero), ← hF₁_prod, F₁.2.2]
  by_cases hcase1 : ∃ i ≤ L.length, Char2Chowla.Part19b.j0 m ≤ s i ∧ s i ≤ LambdaOdd m
  · left
    obtain ⟨i, hi_le, hlo, hhi⟩ := hcase1
    set Sb := (L.drop i).toFinset
    have hSb_deg : (∏ P ∈ Sb, P).natDegree = ((L.drop i).map Polynomial.natDegree).sum := by
      have hprod_eq : ∏ P ∈ Sb, P = (L.drop i).prod := by
        dsimp only [Sb]; rw [List.prod_toFinset _ hL_nodup.drop]; simp
      rw [hprod_eq]; exact (list_prod_monic_and_deg _ (fun P hP => hL_mon P (List.mem_of_mem_drop hP))).2
    have htot : s i + (∏ P ∈ Sb, P).natDegree = m := by
      rw [hSb_deg, ← hslen]; dsimp only [s]
      rw [add_assoc, ← List.sum_append, ← List.map_append, List.take_append_drop, List.take_length]
    exact ⟨Sb, fun P hP => (hL_mem P).mp (List.mem_of_mem_drop (List.mem_toFinset.mp hP)), by omega, by omega⟩
  · push Not at hcase1
    have hEx : ∃ i, i ≤ L.length ∧ Char2Chowla.Part19b.j0 m ≤ s i := ⟨L.length, le_refl _, by omega⟩
    let iStar := Nat.find hEx
    have hiStar_spec : iStar ≤ L.length ∧ Char2Chowla.Part19b.j0 m ≤ s iStar := Nat.find_spec hEx
    have hiStar_pos : 1 ≤ iStar := by
      by_contra h0; have h0' : iStar = 0 := by omega
      have hge := hiStar_spec.2; rw [h0'] at hge
      have := hcase1 0 (Nat.zero_le _) hge; simp [s] at this; omega
    have hprev_lt : s (iStar - 1) < Char2Chowla.Part19b.j0 m := by
      by_contra hge; exact Nat.find_min hEx (by omega : iStar - 1 < iStar) ⟨by omega, by omega⟩
    have hiStar_gt : LambdaOdd m < s iStar := hcase1 iStar hiStar_spec.1 hiStar_spec.2
    set R := FG * (L.take (iStar - 1)).prod
    set tail := L.drop (iStar - 1)
    have hpref_md := list_prod_monic_and_deg (L.take (iStar - 1)) (fun P hP => hL_mon P (List.mem_of_mem_take hP))
    have hR_mon : R.Monic := hFG_mon.mul hpref_md.1
    have hR_deg : R.natDegree = s (iStar - 1) := by
      dsimp only [R, s]; rw [Polynomial.natDegree_mul hFG_mon.ne_zero hpref_md.1.ne_zero, hpref_md.2]
    have hF₁_Rt : F₁.1 = R * tail.prod := by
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
    have htail_all_ge : ∀ P ∈ tail, LambdaOdd m - Char2Chowla.Part19b.j0 m + 1 ≤ P.natDegree := by
      rw [hcons] at htail_pw ⊢
      rcases List.pairwise_cons.mp htail_pw with ⟨hge, _⟩
      intro P hP; rcases List.mem_cons.mp hP with rfl | hP'
      · omega
      · exact le_trans (by omega) (hge P hP')
    have htail_le2 : tail.length ≤ 2 := odd_tail_length_le_two F₁.2.2 hC3 hR_mon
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
      have hP1ge : LambdaOdd m - Char2Chowla.Part19b.j0 m + 1 ≤ P₁.natDegree := htail_all_ge P₁ hP1t
      have hP2ge : LambdaOdd m - Char2Chowla.Part19b.j0 m + 1 ≤ P₂.natDegree := htail_all_ge P₂ hP2t
      have hF₁_eq : F₁.1 = R * P₁ * P₂ := by rw [hF₁_Rt, htail_eq]; simp [mul_assoc]
      have hP1m := hL_mon P₁ (List.mem_of_mem_drop (i := iStar - 1) hP1t)
      have hP2m := hL_mon P₂ (List.mem_of_mem_drop (i := iStar - 1) hP2t)
      have hdeg_eq : m = R.natDegree + P₁.natDegree + P₂.natDegree := by
        rw [← F₁.2.2, hF₁_eq, Polynomial.natDegree_mul (hR_mon.mul hP1m).ne_zero hP2m.ne_zero,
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

private lemma odd_param_inequalities (h₀ : (ZMod 2)[X]) :
    ∃ M₀ : ℕ, 1000 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m →
      1 ≤ Char2Chowla.Part19b.j0 m ∧
      h₀.natDegree < m ∧
      Char2Chowla.Part19b.hStar m + h₀.natDegree < LambdaOdd m ∧
      m < 3 * (LambdaOdd m - Char2Chowla.Part19b.j0 m + 1) ∧
      m / 2 + 1 ≤ m - Char2Chowla.Part19b.j0 m ∧
      Char2Chowla.Part19b.j0 m ≤ LambdaOdd m ∧
      Char2Chowla.Part19b.j0 m ≤ m / 3 ∧
      m / 4 ≤ LambdaOdd m - Char2Chowla.Part19b.j0 m ∧
      LambdaOdd m < m ∧ Char2Chowla.Part19b.hStar m < m ∧
      (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹ ∧
      (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤ 64 / (m : ℝ) ∧
      (Char2Chowla.Part19b.j0 m : ℝ) * (3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2) ≤
        40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by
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
  have hj0_le_lin : Char2Chowla.Part19b.j0 m ≤ m / 50 := by
    have hceil : (Char2Chowla.Part19b.j0 m : ℝ) < 12 * Real.log (m : ℝ) / Real.log 2 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hdiv : 12 * Real.log (m : ℝ) / Real.log 2 ≤ 24 * Real.log (m : ℝ) := by
      rw [mul_div_assoc]; linarith
    have h3 : Char2Chowla.Part19b.j0 m * 50 < m := by
      have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
      exact_mod_cast (show (Char2Chowla.Part19b.j0 m : ℝ) * 50 < (m : ℝ) by linarith)
    omega
  have hj0_pos : 1 ≤ Char2Chowla.Part19b.j0 m := Nat.one_le_iff_ne_zero.mpr (fun h0 => by
    have h := Nat.le_ceil (12 * Real.log (m : ℝ) / Real.log 2)
    change 12 * Real.log (m : ℝ) / Real.log 2 ≤ (Char2Chowla.Part19b.j0 m : ℝ) at h
    rw [h0, Nat.cast_zero] at h; linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 12) hlog_pos) hlog2_pos])
  have h2j : (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹ := by
    have hceilJ : 12 * Real.log (m : ℝ) / Real.log 2 ≤ (Char2Chowla.Part19b.j0 m : ℝ) := Nat.le_ceil _
    have h2 : 6 * Real.log (m : ℝ) ≤ ((Char2Chowla.Part19b.j0 m : ℝ) / 2) * Real.log 2 := by
      have := (div_le_iff₀ hlog2_pos).mp hceilJ; linarith
    have h3 : (m : ℝ) ^ (6 : ℕ) ≤ (2 : ℝ) ^ ((Char2Chowla.Part19b.j0 m : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_log (pow_pos hm_pos 6), Real.log_pow]
      exact Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [show -(Char2Chowla.Part19b.j0 m : ℝ) / 2 = -((Char2Chowla.Part19b.j0 m : ℝ) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_anti₀ (pow_pos hm_pos 6) h3
  have h2hs : (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤ 64 / (m : ℝ) := by
    have h3 : (m : ℝ) / 64 ≤ (2 : ℝ) ^ ((Char2Chowla.Part19b.hStar m : ℝ) / 2) := by
      have hexp : Real.log 2 * ((Char2Chowla.Part19b.hStar m : ℝ) / 2) ≤
          Real.exp (Real.log 2 * ((Char2Chowla.Part19b.hStar m : ℝ) / 2)) :=
        (Real.add_one_le_exp _).trans' (by linarith)
      rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
      have hhs_ge : (m : ℝ) / 16 ≤ (Char2Chowla.Part19b.hStar m : ℝ) := by
        have h8r : (m : ℝ) ≤ 8 * ((m / 8 : ℕ) : ℝ) + 7 := by exact_mod_cast (by omega : m ≤ 8 * (m / 8) + 7)
        have : (10000000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_big
        dsimp only [Char2Chowla.Part19b.hStar]; linarith
      have hmul := mul_le_mul_of_nonneg_right hlog2_half.le
        (by positivity : (0 : ℝ) ≤ (Char2Chowla.Part19b.hStar m : ℝ) / 2)
      linarith
    rw [show -(Char2Chowla.Part19b.hStar m : ℝ) / 2 = -((Char2Chowla.Part19b.hStar m : ℝ) / 2) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < (m : ℝ) / 64) h3
  have hprod_j : (Char2Chowla.Part19b.j0 m : ℝ) * (3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2) ≤
      40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hmq1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    have hj_q : (Char2Chowla.Part19b.j0 m : ℝ) ≤ 97 * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hceil : (Char2Chowla.Part19b.j0 m : ℝ) < 12 * Real.log (m : ℝ) / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hdiv : 12 * Real.log (m : ℝ) / Real.log 2 ≤ 24 * Real.log (m : ℝ) := by
        rw [mul_div_assoc]; linarith
      linarith
    have hsq : ((m : ℝ) ^ (1 / 4 : ℝ)) * ((m : ℝ) ^ (1 / 4 : ℝ)) = (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm_pos]; norm_num
    calc (Char2Chowla.Part19b.j0 m : ℝ) * (3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2)
        ≤ (97 * (m : ℝ) ^ (1 / 4 : ℝ)) * (293 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hj_q (by linarith) (by positivity) (by positivity)
      _ = 28421 * (((m : ℝ) ^ (1 / 4 : ℝ)) * ((m : ℝ) ^ (1 / 4 : ℝ))) := by ring
      _ = 28421 * (m : ℝ) ^ (1 / 2 : ℝ) := by rw [hsq]
      _ ≤ 40000 * (m : ℝ) ^ (1 / 2 : ℝ) := by linarith [show (0 : ℝ) ≤ (m : ℝ) ^ (1 / 2 : ℝ) by positivity]
  refine ⟨hj0_pos, by omega, ?_, ?_, by omega, ?_, by omega, ?_, ?_, ?_, h2j, h2hs, hprod_j⟩ <;>
    dsimp only [LambdaOdd, Char2Chowla.Part19b.hStar] <;> omega

end OddParametersAndTrichotomy

/-! ## §3. Odd-degree Region II, Case `(i)`, Case `(ii-a)`, and Case `(ii-b)` bounds -/

section OddCaseBounds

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
  exact_mod_cast (show Nat.choose (d + 4) d ≤ (d + 4) ^ 4 by rw [h1]; exact hle 4 (d + 4))

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ A ∪ B, f x) ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  linarith [Finset.sum_nonneg (s := A ∩ B) (f := f) (fun x _ => hf x)]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg _ _ f hf).trans (add_le_add (le_refl _) ih)

/-- **Odd-degree Region II bound**: squarefull degree `> h_*` contributes at most
`C_sf² · 2^{-h_*/2}`. -/
theorem odd_region_II_bound {m hstar : ℕ} (h₀ : (ZMod 2)[X]) (hhs : hstar < m) :
    let S_II := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      hstar < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_II, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
  intro S_II
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hbase : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have hCsf_nn : 0 ≤ Csf := inv_nonneg.mpr hbase.le
  have hfib_card : ∀ h ∈ Finset.Ioc hstar m,
      ((S_II.filter (fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h)).card : ℝ) ≤
        Csf * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
    intro h hh
    have hhm : h ≤ m := (Finset.mem_Ioc.mp hh).2
    set Sh := S_II.filter (fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h)
    set SqfH := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg h)).filter
      (fun H => Char2Chowla.Part17a.IsSquarefull H.1)
    set Target := Char2Chowla.Part17a.monicFinset (m - h) ×ˢ SqfH
    let f : Char2Chowla.Part16.MonicDeg m → (ZMod 2)[X] × Char2Chowla.Part16.MonicDeg h := fun F₁ =>
      if hEq : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h then
        (Char2Chowla.Part17a.sqfreePart F₁.1,
         ⟨Char2Chowla.Part17a.sqfullPart F₁.1,
          Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1), hEq⟩)
      else (0, ⟨Polynomial.X ^ h, Polynomial.monic_X_pow h, Polynomial.natDegree_X_pow h⟩)
    have hmaps : ∀ F₁ ∈ Sh, f F₁ ∈ Target := by
      intro F₁ hF₁
      have hEq := (Finset.mem_filter.mp hF₁).2
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEq)]
      have hM0 := Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1
      have hH0 := Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1
      have hdegM : (Char2Chowla.Part17a.sqfreePart F₁.1).natDegree = m - h := by
        have h1 := congrArg Polynomial.natDegree (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero)
        rw [Polynomial.natDegree_mul hM0 hH0, F₁.2.2, hEq] at h1; omega
      exact Finset.mem_product.mpr
        ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨Char2Chowla.Part17a.monic_of_ne_zero hM0, hdegM⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, Char2Chowla.Part17a.sqfullPart_isSquarefull F₁.1⟩⟩
    have hinj : ((Sh : Set _)).InjOn f := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have he1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2
      have he2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2
      dsimp only [f] at hEq
      rw [dite_eq_left_of_eq_true (eq_true he1), dite_eq_left_of_eq_true (eq_true he2)] at hEq
      have h1 := congrArg (fun p : (ZMod 2)[X] × Char2Chowla.Part16.MonicDeg h => p.1 * p.2.1) hEq
      dsimp only at h1
      exact Subtype.ext (by
        rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero,
          Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart F₂.2.1.ne_zero]
        exact h1)
    have hc : (Sh.card : ℝ) ≤ (2 : ℝ) ^ (m - h) * (SqfH.card : ℝ) := by
      have := (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
        (by rw [Finset.card_product, Char2Chowla.Part17a.card_monicFinset])
      exact_mod_cast this
    have hsq := Char2Chowla.Part17a.sqfull_monic_card_bound h
    calc (Sh.card : ℝ) ≤ (2 : ℝ) ^ (m - h) * (Csf * (2 : ℝ) ^ ((h : ℝ) / 2)) :=
          hc.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = Csf * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
          have hmh : (2 : ℝ) ^ (m - h) * (2 : ℝ) ^ ((h : ℝ) / 2) = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(h : ℝ) / 2) := by
            rw [← Real.rpow_natCast 2 (m - h), ← Real.rpow_natCast 2 m,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; rw [Nat.cast_sub hhm]; ring
          calc _ = Csf * ((2 : ℝ) ^ (m - h) * (2 : ℝ) ^ ((h : ℝ) / 2)) := by ring
            _ = _ := by rw [hmh]; ring
  have hcard_all : (S_II.card : ℝ) ≤ Csf ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
    have hmaps_h : ∀ F₁ ∈ S_II, (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ∈ Finset.Ioc hstar m := by
      intro F₁ hF₁
      have hgt := (Finset.mem_filter.mp hF₁).2
      have hle : (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree ≤ m := by
        have h1 := congrArg Polynomial.natDegree (Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart F₁.2.1.ne_zero)
        rw [Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero F₁.1)
          (Char2Chowla.Part17a.sqfullPart_ne_zero F₁.1), F₁.2.2] at h1; omega
      exact Finset.mem_Ioc.mpr ⟨hgt, hle⟩
    have hsum_card : (S_II.card : ℝ) = ∑ h ∈ Finset.Ioc hstar m,
        ((S_II.filter (fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h)).card : ℝ) := by
      have hnat : S_II.card = ∑ h ∈ Finset.Ioc hstar m,
          (S_II.filter (fun F₁ => (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree = h)).card := by
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps_h]
        exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.card_eq_sum_ones])
      exact_mod_cast hnat
    have hgeom : (∑ h ∈ Finset.Ioc hstar m, (2 : ℝ) ^ (-(h : ℝ) / 2)) ≤
        Csf * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
      have hsub : Finset.Ioc hstar m ⊆ (Finset.range (m - hstar)).image (fun j => hstar + 1 + j) := by
        intro h hh; obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hh
        exact Finset.mem_image.mpr ⟨h - hstar - 1, Finset.mem_range.mpr (by omega), by omega⟩
      calc ∑ h ∈ Finset.Ioc hstar m, (2 : ℝ) ^ (-(h : ℝ) / 2)
          ≤ ∑ h ∈ (Finset.range (m - hstar)).image (fun j => hstar + 1 + j), (2 : ℝ) ^ (-(h : ℝ) / 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (2 : ℝ) ^ (-((hstar + 1 : ℕ) : ℝ) / 2) * ∑ j ∈ Finset.range (m - hstar), ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
            rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            congr 1; push_cast; ring
        _ ≤ (2 : ℝ) ^ (-(hstar : ℝ) / 2) * Csf :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith))
              (Char2Chowla.Part17a.geom_range_sum_le (by positivity) (by
                rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
                exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))) _)
              (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
        _ = Csf * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by ring
    calc (S_II.card : ℝ)
        ≤ ∑ h ∈ Finset.Ioc hstar m, (Csf * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(h : ℝ) / 2)) := by
          rw [hsum_card]; exact Finset.sum_le_sum hfib_card
      _ = Csf * (2 : ℝ) ^ m * ∑ h ∈ Finset.Ioc hstar m, (2 : ℝ) ^ (-(h : ℝ) / 2) := by rw [← Finset.mul_sum]
      _ ≤ Csf * (2 : ℝ) ^ m * (Csf * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = Csf ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by ring
  calc (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_II, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (m + 1) * (S_II.card : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc _ ≤ ∑ _F₁ ∈ S_II, (2 : ℝ) ^ (m + 1) :=
              Finset.sum_le_sum (fun F₁ _ => by exact_mod_cast Char2Chowla.Part20a1.abs_oddFibreSum_le_pow m h₀ F₁.1)
          _ = (2 : ℝ) ^ (m + 1) * (S_II.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (m + 1) * (Csf ^ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(hstar : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_all (by positivity)) (by positivity)
    _ = Csf ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
        rw [show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
        field_simp

private lemma odd_case_i_bound {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hh₀ : h₀.natDegree ≤ m) (hj1 : 1 ≤ Char2Chowla.Part19b.j0 m)
    (h2j : (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) ≤ ((m : ℝ) ^ (6 : ℕ))⁻¹)
    (S_i : Finset (Char2Chowla.Part16.MonicDeg m))
    (hS_i : ∀ F₁ ∈ S_i,
      ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
        (fun P => ¬ (P ∣ h₀)),
        Char2Chowla.Part19b.j0 m ≤ m - (∏ P ∈ S_b, P).natDegree ∧
        m - (∏ P ∈ S_b, P).natDegree ≤ LambdaOdd m) :
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_i, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
      64 / (m : ℝ) := by
  have hpt : ∀ F₁ ∈ S_i, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
      4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
        (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) := by
    intro F₁ hF₁
    obtain ⟨S_b, hSb, hlo, hhi⟩ := hS_i F₁ hF₁
    have hdb_ge : m / 2 + 1 ≤ (∏ P ∈ S_b, P).natDegree := by dsimp only [LambdaOdd] at hhi; omega
    have hvdc := proposition_odd_fibre_vdc (by omega) F₁ hh₀ S_b hSb hdb_ge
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
    have he1 : (2 : ℝ) ^ (-(((m - (∏ P ∈ S_b, P).natDegree + 1 : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (Char2Chowla.Part19b.j0 m : ℝ) ≤ ((m - (∏ P ∈ S_b, P).natDegree + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Char2Chowla.Part19b.j0 m ≤ m - (∏ P ∈ S_b, P).natDegree + 1)
        linarith)
    have he2 : (2 : ℝ) ^ (-(((m + 1 - 2 * (m - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) / 2)) ≤
        (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (Char2Chowla.Part19b.j0 m : ℝ) ≤ ((m + 1 - 2 * (m - (∏ P ∈ S_b, P).natDegree) : ℕ) : ℝ) := by
          dsimp only [LambdaOdd] at hhi
          exact_mod_cast (by omega : Char2Chowla.Part19b.j0 m ≤ m + 1 - 2 * (m - (∏ P ∈ S_b, P).natDegree))
        linarith)
    calc |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|
        ≤ 2 * (24 : ℝ) ^ ((S_b.card : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
            ((2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) + (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
          hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
      _ ≤ 4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ (m + 1) *
            (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) := by
          rw [← two_mul]
          calc _ ≤ 2 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card * (2 : ℝ) ^ (m + 1) *
                (2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h24_5 (by norm_num)) (by positivity)) (by positivity)
            _ = _ := by ring
  have hsum5 : (∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
      (2 : ℝ) ^ m * ((m + 4 : ℕ) : ℝ) ^ 4 := by
    have h1 : (∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    have hdm : (∑ F₁ : Char2Chowla.Part16.MonicDeg m, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card) ≤
        (2 : ℝ) ^ m * (Nat.choose (m + 4) m : ℝ) := by
      exact_mod_cast Char2Chowla.Part19b1.sum_five_pow_omega_monicDeg m
    exact h1.trans (hdm.trans (mul_le_mul_of_nonneg_left (choose_add_four_le m) (by positivity)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm4 : ((m + 4 : ℕ) : ℝ) ^ 4 ≤ 16 * (m : ℝ) ^ 4 := by
    calc ((m + 4 : ℕ) : ℝ) ^ 4 ≤ (2 * (m : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : m + 4 ≤ 2 * m)) 4
      _ = 16 * (m : ℝ) ^ 4 := by ring
  calc (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_i, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_i,
          (4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
            (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) * (1 / (2 : ℝ) ^ m) *
          ∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
        have hpull : (∑ F₁ ∈ S_i, 4 * (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card *
            (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) =
            (4 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2)) *
              ∑ F₁ ∈ S_i, (5 : ℝ) ^ (Char2Chowla.Part17a.irredSupp F₁.1).card := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hpull, show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
        field_simp
    _ ≤ 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) * ((m + 4 : ℕ) : ℝ) ^ 4 := by
        calc _ ≤ 4 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.j0 m : ℝ) / 2) *
                ((1 / (2 : ℝ) ^ m) * ((2 : ℝ) ^ m * ((m + 4 : ℕ) : ℝ) ^ 4)) := by
              rw [mul_assoc (4 * _)]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum5 (by positivity)) (by positivity)
          _ = _ := by field_simp
    _ ≤ 4 * ((m : ℝ) ^ (6 : ℕ))⁻¹ * (16 * (m : ℝ) ^ 4) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2j (by norm_num)) hm4 (by positivity) (by positivity)
    _ ≤ 64 / (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        rw [show (m : ℝ) ^ (6 : ℕ) = (m : ℝ) ^ 4 * (m : ℝ) * (m : ℝ) by ring]
        field_simp; nlinarith [pow_pos hm_pos 4]

private lemma odd_case_iia_stratum_bound {m i : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hh₀ : h₀.natDegree ≤ m) (hilt : i < Char2Chowla.Part19b.j0 m)
    (hj3 : Char2Chowla.Part19b.j0 m ≤ m / 3) :
    let strat := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree = i)
    (∑ F₁ ∈ strat, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) ≤
      ((2 : ℝ) ^ m / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2)) := by
  intro strat
  have hmi_pos : 1 ≤ m - i := by omega
  have hpt : ∀ F₁ ∈ strat,
      |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤ 20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2) := by
    intro F₁ hF₁
    obtain ⟨R, P, hRP, hRm, hPG, hRdeg⟩ := (Finset.mem_filter.mp hF₁).2
    have hPprime := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
    have hPmon := Char2Chowla.Part17a.monic_of_ne_zero hPprime.ne_zero
    have hPdeg : P.natDegree = m - i := by
      have := congrArg Polynomial.natDegree hRP
      rw [Polynomial.natDegree_mul hRm.ne_zero hPmon.ne_zero, F₁.2.2, hRdeg] at this; omega
    have hdb_ge : m / 2 + 1 ≤ (∏ Q ∈ ({P} : Finset (ZMod 2)[X]), Q).natDegree := by
      rw [Finset.prod_singleton, hPdeg]; omega
    have hvdc := proposition_odd_fibre_vdc (by omega) F₁ hh₀ {P} (Finset.singleton_subset_iff.mpr hPG) hdb_ge
    dsimp only at hvdc
    rw [Finset.prod_singleton, Finset.card_singleton, hPdeg, show m - (m - i) = i by omega] at hvdc
    have he1 : (2 : ℝ) ^ (-(((i + 1 : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    have he2 : (2 : ℝ) ^ (-(((m + 1 - 2 * i : ℕ) : ℝ) / 2)) ≤ (2 : ℝ) ^ (-(i : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
        have : (i : ℝ) ≤ ((m + 1 - 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ m + 1 - 2 * i)
        linarith)
    have h4sqrt : 4 * (24 : ℝ) ^ ((1 : ℝ) / 2) ≤ 20 := by
      have hsq : ((24 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = 24 := by
        rw [← Real.rpow_natCast ((24 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 24)]; norm_num
      nlinarith [show (0 : ℝ) ≤ (24 : ℝ) ^ ((1 : ℝ) / 2) by positivity]
    calc |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|
        ≤ 2 * (24 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) * (2 : ℝ) ^ (m + 1) *
            ((2 : ℝ) ^ (-(i : ℝ) / 2) + (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
          hvdc.trans (mul_le_mul_of_nonneg_left (add_le_add he1 he2) (by positivity))
      _ = (4 * (24 : ℝ) ^ ((1 : ℝ) / 2)) * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2) := by push_cast; ring
      _ ≤ 20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4sqrt (by positivity)) (by positivity)
  have hcard : (strat.card : ℝ) ≤ (2 : ℝ) ^ m / ((m : ℝ) / 2) := by
    set Target := Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset (m - i)
    let f : Char2Chowla.Part16.MonicDeg m → (ZMod 2)[X] × (ZMod 2)[X] := fun F₁ =>
      if h : ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
          P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
            (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree = i then
        (Classical.choose h, Classical.choose (Classical.choose_spec h))
      else (0, 0)
    have hmaps : ∀ F₁ ∈ strat, f F₁ ∈ Target := by
      intro F₁ hF₁
      have hEx := (Finset.mem_filter.mp hF₁).2
      dsimp only [f]; rw [dite_eq_left_of_eq_true (eq_true hEx)]
      set R' := Classical.choose hEx
      set P' := Classical.choose (Classical.choose_spec hEx)
      obtain ⟨hRP, hRm, hPG, hRdeg⟩ := Classical.choose_spec (Classical.choose_spec hEx)
      have hPprime := Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hPG).1
      have hPdeg : P'.natDegree = m - i := by
        have hdeg := congrArg Polynomial.natDegree hRP
        rw [Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hPprime.ne_zero).ne_zero,
          F₁.2.2] at hdeg
        change m = R'.natDegree + P'.natDegree at hdeg; change R'.natDegree = i at hRdeg; omega
      exact Finset.mem_product.mpr ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRdeg⟩,
        Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hPprime.irreducible, hPdeg⟩⟩
    have hinj : ((strat : Set _)).InjOn f := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hEx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2
      have hEx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2
      dsimp only [f] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hEx1), dite_eq_left_of_eq_true (eq_true hEx2)] at hEq
      have hmulEq := congrArg (fun p : (ZMod 2)[X] × (ZMod 2)[X] => p.1 * p.2) hEq
      dsimp only at hmulEq
      exact Subtype.ext (by
        rw [(Classical.choose_spec (Classical.choose_spec hEx1)).1,
          (Classical.choose_spec (Classical.choose_spec hEx2)).1]
        exact hmulEq)
    have hc : strat.card ≤ 2 ^ i * Char2Chowla.Part17a.I2 (m - i) :=
      (Finset.card_le_card_of_injOn f hmaps hinj).trans_eq
        (by rw [Finset.card_product, Char2Chowla.Part17a.card_monicFinset]; rfl)
    have hI2 := Char2Chowla.Part17a.I2_upper_bound hmi_pos
    rw [Real.rpow_natCast] at hI2
    have hmi_r : (m : ℝ) / 2 ≤ ((m - i : ℕ) : ℝ) := by
      have : (m : ℝ) ≤ 2 * ((m - i : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ 2 * (m - i))
      linarith
    have hI2_div : (Char2Chowla.Part17a.I2 (m - i) : ℝ) ≤ (2 : ℝ) ^ (m - i) / ((m : ℝ) / 2) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by
        have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        linarith
      rw [le_div_iff₀ hm_pos]
      calc (Char2Chowla.Part17a.I2 (m - i) : ℝ) * ((m : ℝ) / 2)
          ≤ ((m - i : ℕ) : ℝ) * (Char2Chowla.Part17a.I2 (m - i) : ℝ) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right hmi_r (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ (m - i) := hI2
    calc (strat.card : ℝ) ≤ (2 : ℝ) ^ i * (Char2Chowla.Part17a.I2 (m - i) : ℝ) := by exact_mod_cast hc
      _ ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ (m - i) / ((m : ℝ) / 2)) := mul_le_mul_of_nonneg_left hI2_div (by positivity)
      _ = (2 : ℝ) ^ m / ((m : ℝ) / 2) := by rw [mul_div_assoc', ← pow_add]; congr 2; omega
  calc (∑ F₁ ∈ strat, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|)
      ≤ (strat.card : ℝ) * (20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
        (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)

private lemma odd_case_iia_bound {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hh₀ : h₀.natDegree ≤ m) (hj3 : Char2Chowla.Part19b.j0 m ≤ m / 3) :
    let S_iia := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree < Char2Chowla.Part19b.j0 m)
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iia, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
      40 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by
  intro S_iia
  let stratum : ℕ → Finset (Char2Chowla.Part16.MonicDeg m) := fun i =>
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
        P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
          (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree = i)
  have hcover : S_iia ⊆ (Finset.range (Char2Chowla.Part19b.j0 m)).biUnion stratum := by
    intro F₁ hF₁
    obtain ⟨R, P, hRP, hRm, hPG, hRlt⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨R.natDegree, Finset.mem_range.mpr hRlt,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P, hRP, hRm, hPG, rfl⟩⟩
  have hsum_i : (∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2)) ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have hr : ∀ i : ℕ, (2 : ℝ) ^ (-(i : ℝ) / 2) = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i := fun i => by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    simp_rw [hr]
    refine Char2Chowla.Part17a.geom_range_sum_le (by positivity) ?_ _
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have hbi : (∑ F₁ ∈ S_iia, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) ≤
      ∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m),
        ∑ F₁ ∈ stratum i, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => abs_nonneg _)).trans
      (sum_biUnion_le_of_nonneg _ stratum _ (fun _ => abs_nonneg _))
  calc (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iia, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m),
          ((2 : ℝ) ^ m / ((m : ℝ) / 2)) * (20 * (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(i : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hbi.trans (Finset.sum_le_sum (fun i hi =>
          odd_case_iia_stratum_bound hm hh₀ (Finset.mem_range.mp hi) hj3))) (by positivity)
    _ = (40 / (m : ℝ)) * ∑ i ∈ Finset.range (Char2Chowla.Part19b.j0 m), (2 : ℝ) ^ (-(i : ℝ) / 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ (m + 1) by rw [← pow_add]; congr 1; omega]
        field_simp; ring
    _ ≤ (40 / (m : ℝ)) * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hsum_i (by positivity)
    _ = 40 * (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ / (m : ℝ) := by ring

private lemma odd_case_iib_stratum_card {m i r : ℕ}
    (hm : 16 ≤ m) (hLm4 : m / 4 ≤ LambdaOdd m - Char2Chowla.Part19b.j0 m)
    (hr : LambdaOdd m - Char2Chowla.Part19b.j0 m + 1 ≤ r) :
    let strat := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = i ∧
        P₁.natDegree = r ∧ LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree)
    (strat.card : ℝ) ≤ (2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2) := by
  intro strat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  by_cases hne : strat.Nonempty
  · obtain ⟨F0, hF0⟩ := hne
    obtain ⟨R0, P10, P20, hRP0, hRm0, hP10, hP20, hR0deg, hP10deg, hP20gt⟩ := (Finset.mem_filter.mp hF0).2
    have hdeg0 : m = i + r + P20.natDegree := by
      have := congrArg Polynomial.natDegree hRP0
      rw [Polynomial.natDegree_mul (hRm0.mul (Char2Chowla.Part17a.monic_of_ne_zero hP10.ne_zero)).ne_zero
        (Char2Chowla.Part17a.monic_of_ne_zero hP20.ne_zero).ne_zero,
        Polynomial.natDegree_mul hRm0.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hP10.ne_zero).ne_zero,
        F0.2.2, hR0deg, hP10deg] at this; omega
    set r2 := m - i - r
    set Target := (Char2Chowla.Part17a.monicFinset i ×ˢ Char2Chowla.Part17a.monicIrredFinset r) ×ˢ
      Char2Chowla.Part17a.monicIrredFinset r2
    let f : Char2Chowla.Part16.MonicDeg m → ((ZMod 2)[X] × (ZMod 2)[X]) × (ZMod 2)[X] := fun F₁ =>
      if h : ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
          Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = i ∧
          P₁.natDegree = r ∧ LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree then
        ((Classical.choose h, Classical.choose (Classical.choose_spec h)),
         Classical.choose (Classical.choose_spec (Classical.choose_spec h)))
      else ((0, 0), 0)
    have hmaps : ∀ F₁ ∈ strat, f F₁ ∈ Target := by
      intro F₁ hF₁
      have hEx := (Finset.mem_filter.mp hF₁).2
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
          Polynomial.natDegree_mul hRm.ne_zero (Char2Chowla.Part17a.monic_of_ne_zero hP1.ne_zero).ne_zero,
          F₁.2.2] at hdeg
        change m = R'.natDegree + P1'.natDegree + P2'.natDegree at hdeg
        change R'.natDegree = i at hRd; change P1'.natDegree = r at hP1d; omega
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Char2Chowla.Part17a.mem_monicFinset.mpr ⟨hRm, hRd⟩,
         Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP1, hP1d⟩⟩,
        Char2Chowla.Part17a.mem_monicIrredFinset.mpr ⟨hP2, hP2d⟩⟩
    have hinj : ((strat : Set _)).InjOn f := by
      intro F₁ hF₁ F₂ hF₂ hEq
      have hEx1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₁)).2
      have hEx2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hF₂)).2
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
      _ = (2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2) := by
          have hd' : (2 : ℝ) ^ i * (2 : ℝ) ^ r * (2 : ℝ) ^ r2 = (2 : ℝ) ^ m := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc _ = ((2 : ℝ) ^ i * (2 : ℝ) ^ r * (2 : ℝ) ^ r2) * (16 / (m : ℝ) ^ 2) := by ring
            _ = _ := by rw [hd']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

private lemma odd_case_iib_bound {m : ℕ} {h₀ : (ZMod 2)[X]}
    (hm : 16 ≤ m) (hLm4 : m / 4 ≤ LambdaOdd m - Char2Chowla.Part19b.j0 m)
    (hprod : (Char2Chowla.Part19b.j0 m : ℝ) * (3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2) ≤
      40000 * (m : ℝ) ^ (1 / 2 : ℝ)) :
    let S_iib := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < Char2Chowla.Part19b.j0 m ∧
        LambdaOdd m - Char2Chowla.Part19b.j0 m < P₁.natDegree ∧
        LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree ∧
        P₁.natDegree ≤ m - LambdaOdd m)
    (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iib, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
      640000 / (m : ℝ) := by
  intro S_iib
  set rSet := Finset.Icc (LambdaOdd m - Char2Chowla.Part19b.j0 m + 1) (m - LambdaOdd m)
  set pairs := Finset.range (Char2Chowla.Part19b.j0 m) ×ˢ rSet
  let strat : ℕ × ℕ → Finset (Char2Chowla.Part16.MonicDeg m) := fun ir =>
    (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
      ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
        Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree = ir.1 ∧
        P₁.natDegree = ir.2 ∧ LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree)
  have hcover : S_iib ⊆ pairs.biUnion strat := by
    intro F₁ hF₁
    obtain ⟨R, P₁, P₂, hRP, hRm, hP1, hP2, hRlt, hP1gt, hP2gt, hP1le⟩ := (Finset.mem_filter.mp hF₁).2
    exact Finset.mem_biUnion.mpr ⟨(R.natDegree, P₁.natDegree),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hRlt, Finset.mem_Icc.mpr ⟨by omega, hP1le⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P₁, P₂, hRP, hRm, hP1, hP2, rfl, rfl, hP2gt⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hrSet_card : (rSet.card : ℝ) ≤ 3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2 := by
    have hc : rSet.card ≤ 3 * Char2Chowla.Part19b.j0 m + 2 := by
      dsimp only [rSet, LambdaOdd]; rw [Nat.card_Icc]; omega
    exact_mod_cast hc
  have hbi : (∑ F₁ ∈ S_iib, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) ≤
      (2 : ℝ) ^ (m + 1) * ∑ ir ∈ pairs, ((strat ir).card : ℝ) := by
    calc _ ≤ ∑ _F₁ ∈ S_iib, (2 : ℝ) ^ (m + 1) :=
          Finset.sum_le_sum (fun F₁ _ => by exact_mod_cast Char2Chowla.Part20a1.abs_oddFibreSum_le_pow m h₀ F₁.1)
      _ = (2 : ℝ) ^ (m + 1) * (S_iib.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (by exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le) (by positivity)
  calc (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_iib, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) * ((2 : ℝ) ^ (m + 1) *
          ∑ _ir ∈ pairs, (2 : ℝ) ^ m * (16 / (m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (hbi.trans (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun ⟨i, r⟩ hir =>
            odd_case_iib_stratum_card hm hLm4 (Finset.mem_Icc.mp (Finset.mem_product.mp hir).2).1))
          (by positivity))) (by positivity)
    _ = (16 / (m : ℝ) ^ 2) * ((Char2Chowla.Part19b.j0 m : ℝ) * (rSet.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_range]
        rw [show (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ m by rw [← pow_add]; congr 1; omega]
        push_cast; field_simp
    _ ≤ (16 / (m : ℝ) ^ 2) * ((Char2Chowla.Part19b.j0 m : ℝ) * (3 * (Char2Chowla.Part19b.j0 m : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrSet_card (by positivity)) (by positivity)
    _ ≤ (16 / (m : ℝ) ^ 2) * (40000 * (m : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ ≤ 640000 / (m : ℝ) := by
        have hsqrt : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
        rw [show (16 / (m : ℝ) ^ 2) * (40000 * (m : ℝ) ^ (1 / 2 : ℝ)) =
          640000 * (m : ℝ) ^ (1 / 2 : ℝ) / ((m : ℝ) * (m : ℝ)) by ring,
          div_le_div_iff₀ (mul_pos hm_pos hm_pos) hm_pos]
        nlinarith

end OddCaseBounds

/-! ## §4. Headline Case B & Combined All-Degree Square-Shift Theorems (NO `ε`) -/

section HeadlineTheorems

/-- **Case B `L¹` fibre bound (exponent `1`, NO `ε`)**:
For every nonzero `h₀ ∈ (ZMod 2)[X]`, there exist `C > 0` and `M₀ : ℕ` such that for all `m ≥ M₀`,
`(1 / 2^(2m+1)) ∑_{F₁ ∈ M_m} |S_odd(F₁; m)| ≤ C / m`. -/
theorem caseB_odd_fibre_l1_expOne
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      (1 / (2 : ℝ) ^ (2 * m + 1)) *
        ∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
        C / (m : ℝ) := by
  set Csf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hbase : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith
  have hCsf_pos : 0 < Csf := inv_pos.mpr hbase
  set C : ℝ := 64 * Csf ^ 2 + 64 + 40 * Csf + 640000
  obtain ⟨M₀, hM₀_ge, hparams⟩ := odd_param_inequalities h₀
  refine ⟨C, M₀, by positivity, fun m hm => ?_⟩
  obtain ⟨hj1, hdeg, hC2, hC3, _, hC5, hj3, hLm4, hLm, hhs_lt, h2j, h2hs, hprod⟩ := hparams m hm
  have hm16 : 16 ≤ m := by omega
  set S_II := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
    Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree)
  let P_i : Char2Chowla.Part16.MonicDeg m → Prop := fun F₁ =>
    ∃ S_b ⊆ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
      (fun P => ¬ (P ∣ h₀)),
      Char2Chowla.Part19b.j0 m ≤ m - (∏ P ∈ S_b, P).natDegree ∧
      m - (∏ P ∈ S_b, P).natDegree ≤ LambdaOdd m
  set S_i := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter P_i
  set S_iia := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
    ∃ R P : (ZMod 2)[X], F₁.1 = R * P ∧ R.Monic ∧
      P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁.1)).filter
        (fun Q => ¬ (Q ∣ h₀)) ∧ R.natDegree < Char2Chowla.Part19b.j0 m)
  set S_iib := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)).filter (fun F₁ =>
    ∃ R P₁ P₂ : (ZMod 2)[X], F₁.1 = R * P₁ * P₂ ∧ R.Monic ∧
      Irreducible P₁ ∧ Irreducible P₂ ∧ R.natDegree < Char2Chowla.Part19b.j0 m ∧
      LambdaOdd m - Char2Chowla.Part19b.j0 m < P₁.natDegree ∧
      LambdaOdd m - Char2Chowla.Part19b.j0 m < P₂.natDegree ∧
      P₁.natDegree ≤ m - LambdaOdd m)
  have hcover_all : (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg m)) ⊆
      S_II ∪ S_i ∪ S_iia ∪ S_iib := by
    intro F₁ _
    by_cases hII : Char2Chowla.Part19b.hStar m < (Char2Chowla.Part17a.sqfullPart F₁.1).natDegree
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hII⟩)))
    · rcases odd_good_fibre_trichotomy F₁ hh₀ (Nat.le_of_not_lt hII) hC2 hC3 hC5 hLm with
        ⟨S_b, hSb, hlo, hhi⟩ | ⟨R, P, hRP, hRm, hPG, hRlt⟩ |
        ⟨R, P₁, P₂, hRP, hRm, hP1G, hP2G, hRlt, hP1gt, hP2gt, hP1le⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, S_b, hSb, hlo, hhi⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, R, P, hRP, hRm, hPG, hRlt⟩))
      · have hP1i := (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP1G).1).irreducible
        have hP2i := (Char2Chowla.Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP2G).1).irreducible
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, R, P₁, P₂, hRP, hRm, hP1i, hP2i, hRlt, hP1gt, hP2gt, hP1le⟩)
  have hsum_split : (∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) ≤
      (∑ F₁ ∈ S_II, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) +
      (∑ F₁ ∈ S_i, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) +
      (∑ F₁ ∈ S_iia, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) +
      (∑ F₁ ∈ S_iib, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) := by
    have hU := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun F₁ : Char2Chowla.Part16.MonicDeg m => |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|)
      hcover_all (fun _ _ _ => abs_nonneg _)
    have hle : ∀ (A B : Finset (Char2Chowla.Part16.MonicDeg m)),
        (∑ F₁ ∈ A ∪ B, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) ≤
          (∑ F₁ ∈ A, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) +
          (∑ F₁ ∈ B, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) :=
      fun A B => sum_union_le_of_nonneg A B _ (fun _ => abs_nonneg _)
    linarith [hle (S_II ∪ S_i ∪ S_iia) S_iib, hle (S_II ∪ S_i) S_iia, hle S_II S_i]
  have hR_II : (1 / (2 : ℝ) ^ (2 * m + 1)) * ∑ F₁ ∈ S_II, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)| ≤
      64 * Csf ^ 2 / (m : ℝ) := by
    calc _ ≤ Csf ^ 2 * (2 : ℝ) ^ (-(Char2Chowla.Part19b.hStar m : ℝ) / 2) := odd_region_II_bound h₀ hhs_lt
      _ ≤ Csf ^ 2 * (64 / (m : ℝ)) := mul_le_mul_of_nonneg_left h2hs (by positivity)
      _ = 64 * Csf ^ 2 / (m : ℝ) := by ring
  have hR_i := odd_case_i_bound (h₀ := h₀) hm16 hdeg.le hj1 h2j S_i (fun F₁ hF₁ => (Finset.mem_filter.mp hF₁).2)
  have hR_iia := odd_case_iia_bound (h₀ := h₀) hm16 hdeg.le hj3
  have hR_iib := odd_case_iib_bound (h₀ := h₀) hm16 hLm4 hprod
  calc (1 / (2 : ℝ) ^ (2 * m + 1)) *
          ∑ F₁ : Char2Chowla.Part16.MonicDeg m, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|
      ≤ (1 / (2 : ℝ) ^ (2 * m + 1)) *
          ((∑ F₁ ∈ S_II, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) +
           (∑ F₁ ∈ S_i, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) +
           (∑ F₁ ∈ S_iia, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|) +
           (∑ F₁ ∈ S_iib, |(Char2Chowla.Part20a1.oddFibreSum m h₀ F₁.1 : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hsum_split (by positivity)
    _ ≤ 64 * Csf ^ 2 / (m : ℝ) + 64 / (m : ℝ) + 40 * Csf / (m : ℝ) + 640000 / (m : ℝ) := by
        linarith [hR_II, hR_i, hR_iia, hR_iib]
    _ = C / (m : ℝ) := by dsimp only [C]; ring

/-- **Theorem B (Case B odd-degree binary Chowla at exponent `1`, `m`-normalization, NO `ε`)**:
For every nonzero `h₀ ∈ (ZMod 2)[X]`, there exist `C > 0` and `M₀ : ℕ` such that for all `m ≥ M₀`,
`|fullSpaceCorr (2 * m + 1) h₀| ≤ C / m`. -/
theorem theorem_B_full_space_odd_zmod2_expOne
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ (C : ℝ) (M₀ : ℕ), 0 < C ∧ ∀ m : ℕ, M₀ ≤ m →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m + 1) h₀| ≤ C / (m : ℝ) := by
  obtain ⟨C, M₀, hC, hM⟩ := caseB_odd_fibre_l1_expOne h₀ hh₀
  refine ⟨C, M₀, hC, fun m hm => ?_⟩
  rw [Char2Chowla.Part20a1.fullSpaceCorr_odd_frobenius m h₀, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * m + 1))]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans (hM m hm)

/-- **Theorem B in the degree variable `n = 2m + 1` (exponent `1`, NO `ε`)**:
For every nonzero `h₀ ∈ (ZMod 2)[X]`, there exist `C > 0` and `N₀ : ℕ` such that whenever
`N₀ ≤ 2 * m + 1`, `|fullSpaceCorr (2 * m + 1) h₀| ≤ C / (2 * m + 1)`. -/
theorem theorem_B_full_space_odd_deg_zmod2_expOne
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
      |Char2Chowla.Part16.fullSpaceCorr (2 * m + 1) h₀| ≤ C / ((2 * m + 1 : ℕ) : ℝ) := by
  obtain ⟨C, M₀, hC, hM⟩ := theorem_B_full_space_odd_zmod2_expOne h₀ hh₀
  refine ⟨3 * C, max 3 (2 * M₀ + 1), by linarith, fun m hm => ?_⟩
  have hmM : M₀ ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  have h1 := hM m hmM
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h2m1_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
  have hle3 : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
    have : (2 * m + 1 : ℕ) ≤ 3 * m := by omega
    exact_mod_cast this
  calc |Char2Chowla.Part16.fullSpaceCorr (2 * m + 1) h₀|
      ≤ C / (m : ℝ) := h1
    _ ≤ 3 * C / ((2 * m + 1 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hm_pos h2m1_pos]
        nlinarith

/-- **Combined All-Degree Square-Shift Theorem (exponent `1`, NO `ε`)**:
For every nonzero `h₀ ∈ (ZMod 2)[X]`, there exist `C > 0` and `N₀ : ℕ` such that for **all**
degrees `n ≥ N₀` (both even and odd), `|fullSpaceCorr n h₀| ≤ C / n`. -/
theorem theorem_all_degree_square_shift_zmod2_expOne
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 < C ∧ ∀ n : ℕ, N₀ ≤ n →
      |Char2Chowla.Part16.fullSpaceCorr n h₀| ≤ C / (n : ℝ) := by
  obtain ⟨CA, NA, hCA, hA⟩ := Char2Chowla.Part19b.theorem_A_full_space_even_deg_zmod2_expOne h₀ hh₀
  obtain ⟨CB, NB, hCB, hB⟩ := theorem_B_full_space_odd_deg_zmod2_expOne h₀ hh₀
  refine ⟨max CA CB, max NA NB, lt_of_lt_of_le hCA (le_max_left _ _), fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2m : m + m = 2 * m := by omega
    rw [h2m] at hn ⊢
    exact (hA m (le_trans (le_max_left _ _) hn)).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · exact (hB m (le_trans (le_max_right _ _) hn)).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

private lemma abs_fullSpaceCorr_le_one (n : ℕ) (h₀ : (ZMod 2)[X]) :
    |Char2Chowla.Part16.fullSpaceCorr n h₀| ≤ 1 := by
  unfold Char2Chowla.Part16.fullSpaceCorr
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n)]
  have hsum : |∑ F : Char2Chowla.Part16.MonicDeg n,
      ((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + h₀ ^ 2) : ℤ) : ℝ)| ≤
      (2 : ℝ) ^ n := by
    calc _ ≤ ∑ F : Char2Chowla.Part16.MonicDeg n,
            |((Char2Chowla.Part5.muZMod2 F.1 * Char2Chowla.Part5.muZMod2 (F.1 + h₀ ^ 2) : ℤ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _F : Char2Chowla.Part16.MonicDeg n, (1 : ℝ) := by
          refine Finset.sum_le_sum (fun F _ => ?_)
          rw [← Int.cast_abs, abs_mul]
          have h1 : |Char2Chowla.Part5.muZMod2 F.1| * |Char2Chowla.Part5.muZMod2 (F.1 + h₀ ^ 2)| ≤ 1 :=
            (mul_le_mul (Char2Chowla.Part17a.abs_muZMod2_le_one _)
              (Char2Chowla.Part17a.abs_muZMod2_le_one _) (abs_nonneg _) (by decide)).trans_eq (one_mul 1)
          exact_mod_cast h1
      _ = (2 : ℝ) ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]; simp
  calc (1 / (2 : ℝ) ^ n) * _ ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp

/-- **Combined All-Degree Square-Shift Theorem for all positive degrees `n ≥ 1` (NO `ε`)**:
For every nonzero `h₀ ∈ (ZMod 2)[X]`, there exists `C > 0` such that for all `n ≥ 1`,
`|fullSpaceCorr n h₀| ≤ C / n`. -/
theorem theorem_all_degree_square_shift_zmod2_expOne_all_pos
    (h₀ : (ZMod 2)[X]) (hh₀ : h₀ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      |Char2Chowla.Part16.fullSpaceCorr n h₀| ≤ C / (n : ℝ) := by
  obtain ⟨C, N₀, hC, hN⟩ := theorem_all_degree_square_shift_zmod2_expOne h₀ hh₀
  refine ⟨max C (N₀ : ℝ), lt_of_lt_of_le hC (le_max_left _ _), fun n hn => ?_⟩
  by_cases hge : N₀ ≤ n
  · exact (hN n hge).trans (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : n ≤ N₀)
    calc |Char2Chowla.Part16.fullSpaceCorr n h₀|
        ≤ 1 := abs_fullSpaceCorr_le_one n h₀
      _ ≤ (N₀ : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr hn_le
      _ ≤ max C (N₀ : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (le_max_right _ _) hn_pos.le

end HeadlineTheorems

end Char2Chowla.Part20b
