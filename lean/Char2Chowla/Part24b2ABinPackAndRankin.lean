/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17dRegionIIIRegionIVAndFullSpaceUnconditional
import Char2Chowla.Part24b1MultiFibreVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24b2A: Deterministic Greedy Bin Packing, Rankin Smooth Tail & Squarefull Tail

This module provides:
1. Deterministic first-fit greedy bin packing `greedyBinPack W Ps` with exact cap, product,
   coprimality, and `≤ 2 * s` bin-count bounds (`card_greedyBinPack_le_two_mul_s`).
2. Elementary Regime-0 Rankin `j₀`-smooth tail (`rankin_j0_smooth_tail`) and squarefull tail
   (`sqfull_monicDeg_tail`) on `MonicDeg d`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part24b2A

open Polynomial Finset
open scoped Classical

/-! ## §1. Deterministic Greedy Bin Packing (`greedyBinPack`) -/

/-- Insert a polynomial `P` into the first bin of capacity `≤ W` that fits it, or open a new bin. -/
noncomputable def insertBin (W : ℕ) (P : (ZMod 2)[X]) : List (ZMod 2)[X] → List (ZMod 2)[X]
  | [] => [P]
  | B :: Bs =>
    if B.natDegree + P.natDegree ≤ W then (B * P) :: Bs else B :: insertBin W P Bs

/-- Deterministic first-fit greedy bin packing of `Ps` into bins of degree `≤ W`. -/
noncomputable def greedyBinPack (W : ℕ) : List (ZMod 2)[X] → List (ZMod 2)[X]
  | [] => []
  | P :: Ps => insertBin W P (greedyBinPack W Ps)

theorem insertBin_prod (W : ℕ) (P : (ZMod 2)[X]) (Bs : List (ZMod 2)[X]) :
    (insertBin W P Bs).prod = P * Bs.prod := by
  induction Bs with
  | nil => simp [insertBin]
  | cons B Bs ih =>
    unfold insertBin; split_ifs
    · simp only [List.prod_cons]; ring
    · simp only [List.prod_cons, ih]; ring

theorem greedyBinPack_prod (W : ℕ) (Ps : List (ZMod 2)[X]) :
    (greedyBinPack W Ps).prod = Ps.prod := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp only [greedyBinPack, insertBin_prod, ih, List.prod_cons]

theorem insertBin_mem_cases {W : ℕ} {P C : (ZMod 2)[X]} {Bs : List (ZMod 2)[X]}
    (hC : C ∈ insertBin W P Bs) :
    C = P ∨ C ∈ Bs ∨ ∃ B ∈ Bs, C = B * P := by
  induction Bs with
  | nil => simp [insertBin] at hC; exact Or.inl hC
  | cons B Bs ih =>
    unfold insertBin at hC; split_ifs at hC
    · rcases List.mem_cons.mp hC with rfl | hrest
      · exact Or.inr (Or.inr ⟨B, List.mem_cons_self, rfl⟩)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem B hrest))
    · rcases List.mem_cons.mp hC with rfl | hrest
      · exact Or.inr (Or.inl List.mem_cons_self)
      · rcases ih hrest with rfl | hmem | ⟨B', hB', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.mem_cons_of_mem B hmem))
        · exact Or.inr (Or.inr ⟨B', List.mem_cons_of_mem B hB', rfl⟩)

theorem greedyBinPack_monic {W : ℕ} {Ps : List (ZMod 2)[X]}
    (hmon : ∀ P ∈ Ps, P.Monic) : ∀ B ∈ greedyBinPack W Ps, B.Monic := by
  induction Ps with
  | nil => intro B hB; simp [greedyBinPack] at hB
  | cons P Ps ih =>
    intro B hB
    have hPm : P.Monic := hmon P List.mem_cons_self
    have hih := ih (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    rcases insertBin_mem_cases hB with rfl | hmem | ⟨B₀, hB₀, rfl⟩
    · exact hPm
    · exact hih B hmem
    · exact (hih B₀ hB₀).mul hPm

theorem greedyBinPack_cap {W : ℕ} {Ps : List (ZMod 2)[X]}
    (hmon : ∀ P ∈ Ps, P.Monic) (hcap : ∀ P ∈ Ps, P.natDegree ≤ W) :
    ∀ B ∈ greedyBinPack W Ps, B.natDegree ≤ W := by
  induction Ps with
  | nil => intro B hB; simp [greedyBinPack] at hB
  | cons P Ps ih =>
    have hPm : P.Monic := hmon P List.mem_cons_self
    have hPc : P.natDegree ≤ W := hcap P List.mem_cons_self
    have hihm := greedyBinPack_monic (W := W) (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    have hihc := ih (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
      (fun Q hQ => hcap Q (List.mem_cons_of_mem P hQ))
    have hstep : ∀ Bs : List (ZMod 2)[X], (∀ B ∈ Bs, B.Monic) → (∀ B ∈ Bs, B.natDegree ≤ W) →
        ∀ B ∈ insertBin W P Bs, B.natDegree ≤ W := by
      intro Bs
      induction Bs with
      | nil => intro _ _ B hB; simp [insertBin] at hB; rw [hB]; exact hPc
      | cons B₀ rest ih2 =>
        intro hm hc B hB
        unfold insertBin at hB; split_ifs at hB with hfit
        · rcases List.mem_cons.mp hB with rfl | hrest
          · rw [Polynomial.natDegree_mul (hm B₀ List.mem_cons_self).ne_zero hPm.ne_zero]; exact hfit
          · exact hc B (List.mem_cons_of_mem B₀ hrest)
        · rcases List.mem_cons.mp hB with rfl | hrest
          · exact hc B List.mem_cons_self
          · exact ih2 (fun Q hQ => hm Q (List.mem_cons_of_mem B₀ hQ))
              (fun Q hQ => hc Q (List.mem_cons_of_mem B₀ hQ)) B hrest
    exact hstep (greedyBinPack W Ps) hihm hihc

theorem greedyBinPack_pairwise_gt {W : ℕ} {Ps : List (ZMod 2)[X]}
    (hmon : ∀ P ∈ Ps, P.Monic) :
    (greedyBinPack W Ps).Pairwise (fun A B => W < A.natDegree + B.natDegree) := by
  induction Ps with
  | nil => exact List.Pairwise.nil
  | cons P Ps ih =>
    have hPm : P.Monic := hmon P List.mem_cons_self
    have hihm := greedyBinPack_monic (W := W) (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    have hihpw := ih (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    have hstep : ∀ Bs : List (ZMod 2)[X], (∀ B ∈ Bs, B.Monic) →
        Bs.Pairwise (fun A B => W < A.natDegree + B.natDegree) →
        (insertBin W P Bs).Pairwise (fun A B => W < A.natDegree + B.natDegree) := by
      intro Bs
      induction Bs with
      | nil => intro _ _; exact List.pairwise_singleton _ _
      | cons B₀ rest ih2 =>
        intro hm hpw
        rcases List.pairwise_cons.mp hpw with ⟨hB₀, hrest⟩
        unfold insertBin; split_ifs with hfit
        · refine List.pairwise_cons.mpr ⟨fun C hC => ?_, hrest⟩
          have hdeg : (B₀ * P).natDegree = B₀.natDegree + P.natDegree :=
            Polynomial.natDegree_mul (hm B₀ List.mem_cons_self).ne_zero hPm.ne_zero
          have := hB₀ C hC; omega
        · refine List.pairwise_cons.mpr ⟨fun C hC => ?_,
            ih2 (fun Q hQ => hm Q (List.mem_cons_of_mem B₀ hQ)) hrest⟩
          rcases insertBin_mem_cases hC with rfl | hmem | ⟨C₀, hC₀, rfl⟩
          · omega
          · exact hB₀ C hmem
          · have hdeg : (C₀ * P).natDegree = C₀.natDegree + P.natDegree :=
              Polynomial.natDegree_mul (hm C₀ (List.mem_cons_of_mem B₀ hC₀)).ne_zero hPm.ne_zero
            have := hB₀ C₀ hC₀; omega
    exact hstep (greedyBinPack W Ps) hihm hihpw

theorem list_pairwise_sum_gt_bound {W : ℕ} (Bs : List (ZMod 2)[X])
    (hlen : 2 ≤ Bs.length)
    (hpw : Bs.Pairwise (fun A B => W < A.natDegree + B.natDegree)) :
    Bs.length * (W + 1) ≤ 2 * (Bs.map Polynomial.natDegree).sum := by
  have hstrong : ∀ n : ℕ, ∀ l : List (ZMod 2)[X], l.length = n → 2 ≤ n →
      l.Pairwise (fun A B => W < A.natDegree + B.natDegree) →
      l.length * (W + 1) ≤ 2 * (l.map Polynomial.natDegree).sum := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l hln hn2 hlpw
      match l with
      | [] => simp at hln; omega
      | [_] => simp at hln; omega
      | [A, B] =>
        rcases List.pairwise_cons.mp hlpw with ⟨hA, _⟩
        have hAB := hA B List.mem_cons_self
        simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        omega
      | [A, B, C] =>
        rcases List.pairwise_cons.mp hlpw with ⟨hA, hBC⟩
        rcases List.pairwise_cons.mp hBC with ⟨hB, _⟩
        have h1 := hA B List.mem_cons_self
        have h2 := hA C (List.mem_cons_of_mem B List.mem_cons_self)
        have h3 := hB C List.mem_cons_self
        simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero]
        omega
      | A :: B :: C :: D :: rest =>
        rcases List.pairwise_cons.mp hlpw with ⟨hA, hrest1⟩
        rcases List.pairwise_cons.mp hrest1 with ⟨_, hrest2⟩
        have hAB := hA B List.mem_cons_self
        have hsub := ih (C :: D :: rest).length (by simp [← hln]) (C :: D :: rest) rfl (by simp) hrest2
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hsub ⊢
        have hmul : (rest.length + 1 + 1 + 1 + 1) * (W + 1) = (rest.length + 1 + 1) * (W + 1) + 2 * (W + 1) := by ring
        omega
  exact hstrong Bs.length Bs rfl hlen hpw

theorem greedyBinPack_deg_sum {W : ℕ} {Ps : List (ZMod 2)[X]}
    (hmon : ∀ P ∈ Ps, P.Monic) :
    ((greedyBinPack W Ps).map Polynomial.natDegree).sum = (Ps.map Polynomial.natDegree).sum := by
  have hprod := greedyBinPack_prod W Ps
  have hdeg_list : ∀ l : List (ZMod 2)[X], (∀ Q ∈ l, Q.Monic) →
      l.prod.natDegree = (l.map Polynomial.natDegree).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons Q qs ih =>
      intro hm
      have hQm := hm Q List.mem_cons_self
      have hqsm : qs.prod.Monic := by
        have hmp : ∀ m : List (ZMod 2)[X], (∀ R ∈ m, R.Monic) → m.prod.Monic := fun m => by
          induction m with
          | nil => intro _; exact Polynomial.monic_one
          | cons A as ih2 => intro h; exact (h A List.mem_cons_self).mul (ih2 (fun B hB => h B (List.mem_cons_of_mem A hB)))
        exact hmp qs (fun B hB => hm B (List.mem_cons_of_mem Q hB))
      rw [List.prod_cons, Polynomial.natDegree_mul hQm.ne_zero hqsm.ne_zero,
        ih (fun A hA => hm A (List.mem_cons_of_mem Q hA))]
      simp
  rw [← hdeg_list (greedyBinPack W Ps) (greedyBinPack_monic hmon), hprod, hdeg_list Ps hmon]

/-- **Greedy bin-packing count bound**: whenever `1 ≤ s` and
`2 * ∑_{P ∈ Ps} deg P < (2 * s + 1) * (W + 1)`, `greedyBinPack W Ps` produces at most `2 * s` bins. -/
theorem card_greedyBinPack_le_two_mul_s {W s : ℕ} {Ps : List (ZMod 2)[X]}
    (hs : 1 ≤ s)
    (hmon : ∀ P ∈ Ps, P.Monic)
    (hdeg : 2 * (Ps.map Polynomial.natDegree).sum < (2 * s + 1) * (W + 1)) :
    (greedyBinPack W Ps).length ≤ 2 * s := by
  by_cases h2 : 2 ≤ (greedyBinPack W Ps).length
  · have hmul := list_pairwise_sum_gt_bound (greedyBinPack W Ps) h2 (greedyBinPack_pairwise_gt hmon)
    rw [greedyBinPack_deg_sum hmon] at hmul
    have hlt : (greedyBinPack W Ps).length * (W + 1) < (2 * s + 1) * (W + 1) := lt_of_le_of_lt hmul hdeg
    have hlt' : (greedyBinPack W Ps).length < 2 * s + 1 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  · omega

theorem greedyBinPack_isCoprime_of_all {W : ℕ} {Ps : List (ZMod 2)[X]} {Q : (ZMod 2)[X]}
    (hcpr : ∀ P ∈ Ps, IsCoprime P Q) :
    ∀ B ∈ greedyBinPack W Ps, IsCoprime B Q := by
  induction Ps with
  | nil => intro B hB; simp [greedyBinPack] at hB
  | cons P Ps ih =>
    intro B hB
    have hP := hcpr P List.mem_cons_self
    have hih := ih (fun R hR => hcpr R (List.mem_cons_of_mem P hR))
    rcases insertBin_mem_cases hB with rfl | hmem | ⟨B₀, hB₀, rfl⟩
    · exact hP
    · exact hih B hmem
    · exact (hih B₀ hB₀).mul_left hP

theorem greedyBinPack_irredSupp_subset {W : ℕ} {Ps : List (ZMod 2)[X]}
    (hpr : ∀ P ∈ Ps, Prime P) :
    ∀ B ∈ greedyBinPack W Ps, ∀ P ∈ Char2Chowla.Part17a.irredSupp B, P ∈ Ps := by
  have hmon : ∀ P ∈ Ps, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hpr P hP).ne_zero
  intro B hB P hP
  have hPpr := Char2Chowla.Part17a.prime_of_mem_irredSupp hP
  have hBm := greedyBinPack_monic hmon B hB
  have hPB : P ∣ B := (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr hBm.ne_zero).mpr
    (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp hP)
  have hBprod : B ∣ (greedyBinPack W Ps).prod := List.dvd_prod hB
  have hPprod : P ∣ Ps.prod := by rw [← greedyBinPack_prod W Ps]; exact dvd_trans hPB hBprod
  have hdvd_mem : ∀ l : List (ZMod 2)[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := by
    intro l; induction l with
    | nil => intro h; exact absurd (isUnit_of_dvd_one h) hPpr.not_isUnit
    | cons Q qs ih =>
      intro h; rw [List.prod_cons] at h
      rcases hPpr.dvd_or_dvd h with h1 | h2
      · exact ⟨Q, List.mem_cons_self, h1⟩
      · obtain ⟨R, hR, hPR⟩ := ih h2; exact ⟨R, List.mem_cons_of_mem Q hR, hPR⟩
  obtain ⟨Q, hQ, hPQ⟩ := hdvd_mem Ps hPprod
  have heq := Char2Chowla.Part17a.prime_dvd_prime_eq hPpr (hpr Q hQ) hPQ
  rwa [heq]

theorem greedyBinPack_pairwise_coprime {W : ℕ} {Ps : List (ZMod 2)[X]}
    (hpr : ∀ P ∈ Ps, Prime P) (hnd : Ps.Nodup) :
    (greedyBinPack W Ps).Pairwise IsCoprime := by
  have hmon : ∀ P ∈ Ps, P.Monic := fun P hP => Char2Chowla.Part17a.monic_of_ne_zero (hpr P hP).ne_zero
  induction Ps with
  | nil => exact List.Pairwise.nil
  | cons P Ps ih =>
    rcases List.nodup_cons.mp hnd with ⟨hPnot, hPsnd⟩
    have hPpr := hpr P List.mem_cons_self
    have hPspr : ∀ Q ∈ Ps, Prime Q := fun Q hQ => hpr Q (List.mem_cons_of_mem P hQ)
    have hih := ih hPspr hPsnd (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    have hPcop : ∀ B ∈ greedyBinPack W Ps, IsCoprime P B := fun B hB =>
      (hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
        have hBm := greedyBinPack_monic (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ)) B hB
        have hmpos : 0 < Char2Chowla.Part17a.mult B P :=
          (Char2Chowla.Part17a.dvd_iff_mult_pos hPpr hBm.ne_zero).mp hd
        have hmem : P ∈ Char2Chowla.Part17a.irredSupp B :=
          Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hmpos)
        exact hPnot (greedyBinPack_irredSupp_subset hPspr B hB P hmem)))
    have hstep : ∀ Bs : List (ZMod 2)[X], Bs.Pairwise IsCoprime → (∀ B ∈ Bs, IsCoprime P B) →
        (insertBin W P Bs).Pairwise IsCoprime := by
      intro Bs
      induction Bs with
      | nil => intro _ _; exact List.pairwise_singleton _ _
      | cons B₀ rest ih2 =>
        intro hpw hcop
        rcases List.pairwise_cons.mp hpw with ⟨hB₀, hrest⟩
        unfold insertBin; split_ifs
        · refine List.pairwise_cons.mpr ⟨fun C hC =>
            (hB₀ C hC).mul_left (hcop C (List.mem_cons_of_mem B₀ hC)), hrest⟩
        · refine List.pairwise_cons.mpr ⟨fun C hC => ?_,
            ih2 hrest (fun Q hQ => hcop Q (List.mem_cons_of_mem B₀ hQ))⟩
          rcases insertBin_mem_cases hC with rfl | hmem | ⟨C₀, hC₀, rfl⟩
          · exact (hcop B₀ List.mem_cons_self).symm
          · exact hB₀ C hmem
          · exact (hB₀ C₀ hC₀).mul_right (hcop B₀ List.mem_cons_self).symm
    exact hstep (greedyBinPack W Ps) hih hPcop

/-! ## §2. Regime 0: Elementary Rankin `j₀`-Smooth Tail & Squarefull Tail -/

/-- The squarefree `j₀`-smooth part of `M`: product of all simple primes `P ∥ M` with `deg P ≤ j₀`. -/
noncomputable def j0SmoothSqf (j₀ : ℕ) (M : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart M)).filter
    (fun P => P.natDegree ≤ j₀), P

/-- **Elementary Rankin smooth-part tail (`rankin_j0_smooth_tail`)**:
for any `d, j₀, D₀ : ℕ` and `0 < α`,
`#{M ∈ MonicDeg d : deg (j0SmoothSqf j₀ M) > D₀} / 2^d ≤ 2^{-α D₀} · exp(j₀ · 2^{α j₀})`. -/
theorem rankin_j0_smooth_tail (d j₀ D₀ : ℕ) {α : ℝ} (hα0 : 0 < α) :
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
      (2 : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))) := by
  set U := Char2Chowla.Part17a.smoothPrimes j₀
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP => Char2Chowla.Part17a.prime_of_mem_smoothPrimes hP
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => Char2Chowla.Part17a.monic_of_mem_smoothPrimes hP
  set BadM := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
    (fun M => D₀ < (j0SmoothSqf j₀ M.1).natDegree)
  set GoodS := U.powerset.filter (fun S => D₀ < (∑ P ∈ S, P.natDegree) ∧ (∑ P ∈ S, P.natDegree) ≤ d)
  have hcover : BadM ⊆ GoodS.biUnion (fun S => Char2Chowla.Part17a.dvdFinset d (∏ P ∈ S, P)) := by
    intro M hM
    have hgt : D₀ < (j0SmoothSqf j₀ M.1).natDegree := (Finset.mem_filter.mp hM).2
    set S := (Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart M.1)).filter
      (fun P => P.natDegree ≤ j₀)
    have hSU : S ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP
      exact Char2Chowla.Part17a.mem_smoothPrimes.mpr
        ⟨(Char2Chowla.Part17a.prime_of_mem_irredSupp hm.1).irreducible, hm.2⟩
    have hSmon : ∀ P ∈ S, P.Monic := fun P hP => hUmon P (hSU hP)
    have hSdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S _ hSmon
    have hdvd : (∏ P ∈ S, P) ∣ M.1 := by
      have h1 : (∏ P ∈ S, P) ∣ Char2Chowla.Part17a.sqfreePart M.1 := by
        rw [Char2Chowla.Part17a.prod_primes_dvd_iff S (fun P hP => hUpr P (hSU hP))]
        intro P hP
        exact (Char2Chowla.Part17a.dvd_iff_mult_pos (hUpr P (hSU hP))
          (Char2Chowla.Part17a.sqfreePart_ne_zero M.1)).mpr
          (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp (Finset.mem_filter.mp hP).1)
      have h2 : Char2Chowla.Part17a.sqfreePart M.1 ∣ M.1 := by
        conv_rhs => rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart M.2.1.ne_zero]
        exact dvd_mul_right _ _
      exact dvd_trans h1 h2
    have hle_d : (∑ P ∈ S, P.natDegree) ≤ d := by
      rw [← hSdeg, ← M.2.2]; exact Polynomial.natDegree_le_of_dvd hdvd M.2.1.ne_zero
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU,
      by rwa [← hSdeg], hle_d⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hdvd⟩⟩
  have hcard_le : (BadM.card : ℝ) / (2 : ℝ) ^ d ≤
      ∑ S ∈ GoodS, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    have h1 : BadM.card ≤ ∑ S ∈ GoodS, (Char2Chowla.Part17a.dvdFinset d (∏ P ∈ S, P)).card :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    have h1R : (BadM.card : ℝ) ≤ ∑ S ∈ GoodS, ((Char2Chowla.Part17a.dvdFinset d (∏ P ∈ S, P)).card : ℝ) := by
      exact_mod_cast h1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
    refine h1R.trans ?_; rw [Finset.sum_mul]
    refine Finset.sum_le_sum (fun S hS => ?_)
    have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hle_d := (Finset.mem_filter.mp hS).2.2
    have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    rw [Char2Chowla.Part17a.card_monicDeg_dvd d (∏ P ∈ S, P) hDmon, ite_eq_left (by omega)]
    push_cast; rw [hDdeg]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add h2pos, ← Real.rpow_natCast (2 : ℝ)]
    refine le_of_eq (congrArg _ ?_); rw [Nat.cast_sub hle_d, Nat.cast_sum]; ring
  have hrankin : (∑ S ∈ GoodS, (2 : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤
      (2 : ℝ) ^ (-α * (D₀ : ℝ)) *
        ∑ S ∈ U.powerset, ∏ P ∈ S, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ GoodS, (2 : ℝ) ^ (-α * (D₀ : ℝ)) *
            ∏ P ∈ S, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          have hgt := (Finset.mem_filter.mp hS).2.1
          have h2pos : (0 : ℝ) < 2 := by norm_num
          have hprod : (∏ P ∈ S, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
              (2 : ℝ) ^ ((α - 1) * ((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
            rw [Nat.cast_sum, Finset.mul_sum]
            simp_rw [Real.rpow_def_of_pos h2pos]
            rw [← Real.exp_sum, ← Finset.mul_sum]
          rw [hprod, ← Real.rpow_add h2pos]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hgtR : (D₀ : ℝ) ≤ ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt hgt
          nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have heuler : (∑ S ∈ U.powerset, ∏ P ∈ S, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) ≤
      Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))) := by
    rw [← Finset.prod_one_add U]
    calc ∏ P ∈ U, (1 + (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))
        ≤ ∏ P ∈ U, Real.exp ((2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by
            have := Real.add_one_le_exp ((2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))); linarith)
      _ = Real.exp (∑ P ∈ U, (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hpart : U = (Finset.Icc 1 j₀).biUnion (fun k => Char2Chowla.Part17a.monicIrredFinset k) := by
            ext P; simp only [U, Char2Chowla.Part17a.mem_smoothPrimes, Finset.mem_biUnion,
              Finset.mem_Icc, Char2Chowla.Part17a.mem_monicIrredFinset]
            exact ⟨fun ⟨hIrr, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hIrr, hle⟩, hIrr, rfl⟩,
              fun ⟨k, ⟨_, hkj⟩, hIrr, hdeg⟩ => ⟨hIrr, hdeg ▸ hkj⟩⟩
          rw [hpart, Finset.sum_biUnion]
          · calc ∑ k ∈ Finset.Icc 1 j₀, ∑ P ∈ Char2Chowla.Part17a.monicIrredFinset k,
                  (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))
                ≤ ∑ _k ∈ Finset.Icc 1 j₀, (2 : ℝ) ^ (α * (j₀ : ℝ)) := by
                  refine Finset.sum_le_sum (fun k hk => ?_)
                  have hk1 := (Finset.mem_Icc.mp hk).1; have hkj := (Finset.mem_Icc.mp hk).2
                  have hcongr : (∑ P ∈ Char2Chowla.Part17a.monicIrredFinset k,
                      (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
                      (Char2Chowla.Part17a.I2 k : ℝ) * (2 : ℝ) ^ ((α - 1) * (k : ℝ)) := by
                    have h1 : ∀ P ∈ Char2Chowla.Part17a.monicIrredFinset k,
                        (2 : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) = (2 : ℝ) ^ ((α - 1) * (k : ℝ)) :=
                      fun P hP => by rw [(Char2Chowla.Part17a.mem_monicIrredFinset.mp hP).2]
                    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]; rfl
                  rw [hcongr]
                  have hI2 : (Char2Chowla.Part17a.I2 k : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
                    have hup := Char2Chowla.Part17a.I2_upper_bound hk1
                    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                    nlinarith [show (0 : ℝ) ≤ (Char2Chowla.Part17a.I2 k : ℝ) by positivity]
                  calc (Char2Chowla.Part17a.I2 k : ℝ) * (2 : ℝ) ^ ((α - 1) * (k : ℝ))
                      ≤ (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ ((α - 1) * (k : ℝ)) :=
                        mul_le_mul_of_nonneg_right hI2 (by positivity)
                    _ = (2 : ℝ) ^ (α * (k : ℝ)) := by
                        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
                    _ ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                        (mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) hα0.le)
              _ = (j₀ : ℝ) * (2 : ℝ) ^ (α * (j₀ : ℝ)) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
            intro P hi hj
            exact hij ((Char2Chowla.Part17a.mem_monicIrredFinset.mp hi).2.symm.trans
              (Char2Chowla.Part17a.mem_monicIrredFinset.mp hj).2)
  exact hcard_le.trans (hrankin.trans (mul_le_mul_of_nonneg_left heuler (by positivity)))

/-- **Squarefull tail on `MonicDeg d`** (`sqfull_monicDeg_tail`):
`#{M ∈ MonicDeg d : deg (sqfullPart M) > hstar} / 2^d ≤ C_sqf² · 2^{-hstar / 2}`. -/
theorem sqfull_monicDeg_tail (d hstar : ℕ) :
    (((Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
        (fun M => hstar < (Char2Chowla.Part17a.sqfullPart M.1).natDegree)).card : ℝ) / (2 : ℝ) ^ d ≤
      (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
  set C : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hCnn : 0 ≤ C := inv_nonneg.mpr (by
    have hlt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    linarith)
  set S := (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg d)).filter
    (fun M => hstar < (Char2Chowla.Part17a.sqfullPart M.1).natDegree)
  by_cases hd : hstar + 1 ≤ d
  · set T := (Finset.Icc (hstar + 1) d).biUnion
      (fun h => Char2Chowla.Part17a.sqfullPolyFinset h ×ˢ
        (Finset.univ : Finset (Char2Chowla.Part16.MonicDeg (d - h))).image Subtype.val)
    have hcard : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn
        (fun M => (Char2Chowla.Part17a.sqfullPart M.1, Char2Chowla.Part17a.sqfreePart M.1)) ?_ ?_
      · intro M hM
        have hgt := (Finset.mem_filter.mp hM).2
        have hdeg_add : (Char2Chowla.Part17a.sqfreePart M.1).natDegree +
            (Char2Chowla.Part17a.sqfullPart M.1).natDegree = d := by
          rw [← Polynomial.natDegree_mul (Char2Chowla.Part17a.sqfreePart_ne_zero M.1)
            (Char2Chowla.Part17a.sqfullPart_ne_zero M.1),
            ← Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart M.2.1.ne_zero, M.2.2]
        refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(Char2Chowla.Part17a.sqfullPart M.1).natDegree,
          Finset.mem_Icc.mpr ⟨hgt, by omega⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩)
        · exact Char2Chowla.Part17a.mem_sqfullPolyFinset.mpr
            ⟨Char2Chowla.Part17a.sqfullPart_isSquarefull M.1, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨Char2Chowla.Part17a.sqfreePart M.1,
            Char2Chowla.Part17a.monic_of_ne_zero (Char2Chowla.Part17a.sqfreePart_ne_zero M.1),
            by omega⟩, Finset.mem_univ _, rfl⟩
      · intro M₁ _ M₂ _ heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        apply Subtype.ext
        rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart M₁.2.1.ne_zero,
          Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart M₂.2.1.ne_zero, h1, h2]
    have hTle : (T.card : ℝ) ≤ (2 : ℝ) ^ d * (C * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2))) := by
      have hnat : T.card ≤ ∑ h ∈ Finset.Icc (hstar + 1) d,
          (Char2Chowla.Part17a.sqfullPolyFinset h).card * 2 ^ (d - h) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun h _ => ?_))
        rw [Finset.card_product]
        refine Nat.mul_le_mul_left _ (Finset.card_image_le.trans ?_)
        rw [Finset.card_univ, Char2Chowla.Part16.card_monic_deg_zmod2]
      have hR : (T.card : ℝ) ≤ ∑ h ∈ Finset.Icc (hstar + 1) d,
          (C * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (d - h) := by
        have hnatR : (T.card : ℝ) ≤ ∑ h ∈ Finset.Icc (hstar + 1) d,
            ((Char2Chowla.Part17a.sqfullPolyFinset h).card : ℝ) * (2 : ℝ) ^ (d - h) := by exact_mod_cast hnat
        refine hnatR.trans ?_
        refine Finset.sum_le_sum (fun h _ => mul_le_mul_of_nonneg_right ?_ (by positivity))
        rw [Char2Chowla.Part17a.card_sqfullPolyFinset]
        exact Char2Chowla.Part17a.sqfull_monic_card_bound h
      have hpt : ∀ h ∈ Finset.Icc (hstar + 1) d,
          (C * (2 : ℝ) ^ ((h : ℝ) / 2)) * (2 : ℝ) ^ (d - h) =
            C * (2 : ℝ) ^ d * (2 : ℝ) ^ (-(h : ℝ) / 2) := fun h hh => by
        have hhd := (Finset.mem_Icc.mp hh).2
        have h2pos : (0 : ℝ) < 2 := by norm_num
        rw [← Real.rpow_natCast (2 : ℝ) (d - h), ← Real.rpow_natCast (2 : ℝ) d, Nat.cast_sub hhd]
        calc C * (2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) - (h : ℝ))
            = C * ((2 : ℝ) ^ ((h : ℝ) / 2) * (2 : ℝ) ^ ((d : ℝ) - (h : ℝ))) := by ring
          _ = C * ((2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(h : ℝ) / 2)) := by
              rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]; congr 2; ring
          _ = _ := by ring
      have hgeom : (∑ h ∈ Finset.Icc (hstar + 1) d, (2 : ℝ) ^ (-(h : ℝ) / 2)) ≤
          C * (2 : ℝ) ^ (-(hstar : ℝ) / 2) := by
        have hIcc : Finset.Icc (hstar + 1) d = Finset.Ico (hstar + 1) (hstar + 1 + (d - hstar)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hIcc]
        exact Char2Chowla.Part16.region_II_weight_bound (q := (2 : ℝ)) (by norm_num) hstar (d - hstar)
      calc (T.card : ℝ) ≤ C * (2 : ℝ) ^ d * ∑ h ∈ Finset.Icc (hstar + 1) d, (2 : ℝ) ^ (-(h : ℝ) / 2) := by
            rw [Finset.mul_sum]; exact hR.trans_eq (Finset.sum_congr rfl hpt)
        _ ≤ C * (2 : ℝ) ^ d * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ d)]
    calc (S.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      _ ≤ (2 : ℝ) ^ d * (C * (C * (2 : ℝ) ^ (-(hstar : ℝ) / 2))) := hTle
      _ = _ := by ring
  · have hemp : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro M hM
      have hgt := (Finset.mem_filter.mp hM).2
      have hle : (Char2Chowla.Part17a.sqfullPart M.1).natDegree ≤ M.1.natDegree :=
        Polynomial.natDegree_le_of_dvd (by
          conv_rhs => rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart M.2.1.ne_zero]
          exact dvd_mul_left _ _) M.2.1.ne_zero
      rw [M.2.2] at hle; omega
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity

end Char2Chowla.Part24b2A
