/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27b1MultiFibreVdCFq
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27b2A: Greedy Bin Packing, Rankin Smooth Tail & Squarefull Tail over `K[X]`

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = qK K`):
1. Deterministic first-fit greedy bin packing `greedyBinPackK W Ps` with exact cap, product,
   coprimality, and `≤ 2 * s` bin-count bounds (`card_greedyBinPackK_le_two_mul_s`).
2. Divisor counting on `MonicDegK K d` (`card_monicDegK_dvd`), elementary Regime-0 Rankin
   `j₀`-smooth tail (`rankin_j0_smooth_tail_K`), and squarefull tail (`sqfull_monicDegK_tail`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part27b2A

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Deterministic Greedy Bin Packing over `K[X]` -/

noncomputable def insertBinK (W : ℕ) (P : K[X]) : List K[X] → List K[X]
  | [] => [P]
  | B :: Bs => if B.natDegree + P.natDegree ≤ W then (B * P) :: Bs else B :: insertBinK W P Bs

noncomputable def greedyBinPackK (W : ℕ) : List K[X] → List K[X]
  | [] => []
  | P :: Ps => insertBinK W P (greedyBinPackK W Ps)

omit [Fintype K] [CharP K 2] in
theorem insertBinK_prod (W : ℕ) (P : K[X]) (Bs : List K[X]) :
    (insertBinK W P Bs).prod = P * Bs.prod := by
  induction Bs with
  | nil => simp [insertBinK]
  | cons B Bs ih =>
    unfold insertBinK; split_ifs <;> simp only [List.prod_cons, ih] <;> ring

omit [Fintype K] [CharP K 2] in
theorem greedyBinPackK_prod (W : ℕ) (Ps : List K[X]) :
    (greedyBinPackK W Ps).prod = Ps.prod := by
  induction Ps with
  | nil => rfl
  | cons P Ps ih => simp only [greedyBinPackK, insertBinK_prod, ih, List.prod_cons]

omit [Fintype K] [CharP K 2] in
theorem insertBinK_mem_cases {W : ℕ} {P C : K[X]} {Bs : List K[X]}
    (hC : C ∈ insertBinK W P Bs) :
    C = P ∨ C ∈ Bs ∨ ∃ B ∈ Bs, C = B * P := by
  induction Bs with
  | nil => simp [insertBinK] at hC; exact Or.inl hC
  | cons B Bs ih =>
    unfold insertBinK at hC; split_ifs at hC
    · rcases List.mem_cons.mp hC with rfl | hrest
      · exact Or.inr (Or.inr ⟨B, List.mem_cons_self, rfl⟩)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem B hrest))
    · rcases List.mem_cons.mp hC with rfl | hrest
      · exact Or.inr (Or.inl List.mem_cons_self)
      · rcases ih hrest with rfl | hmem | ⟨B', hB', rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (List.mem_cons_of_mem B hmem))
        · exact Or.inr (Or.inr ⟨B', List.mem_cons_of_mem B hB', rfl⟩)

omit [Fintype K] [CharP K 2] in
theorem greedyBinPackK_monic {W : ℕ} {Ps : List K[X]}
    (hmon : ∀ P ∈ Ps, P.Monic) : ∀ B ∈ greedyBinPackK W Ps, B.Monic := by
  induction Ps with
  | nil => intro B hB; simp [greedyBinPackK] at hB
  | cons P Ps ih =>
    intro B hB; have hPm := hmon P List.mem_cons_self
    have hih := ih (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    rcases insertBinK_mem_cases hB with rfl | hmem | ⟨B₀, hB₀, rfl⟩
    · exact hPm
    · exact hih B hmem
    · exact (hih B₀ hB₀).mul hPm

omit [Fintype K] [CharP K 2] in
theorem greedyBinPackK_cap {W : ℕ} {Ps : List K[X]}
    (hmon : ∀ P ∈ Ps, P.Monic) (hcap : ∀ P ∈ Ps, P.natDegree ≤ W) :
    ∀ B ∈ greedyBinPackK W Ps, B.natDegree ≤ W := by
  induction Ps with
  | nil => intro B hB; simp [greedyBinPackK] at hB
  | cons P Ps ih =>
    have hPm := hmon P List.mem_cons_self; have hPc := hcap P List.mem_cons_self
    have hihm := greedyBinPackK_monic (W := W) (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    have hihc := ih (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ)) (fun Q hQ => hcap Q (List.mem_cons_of_mem P hQ))
    have hstep : ∀ Bs : List K[X], (∀ B ∈ Bs, B.Monic) → (∀ B ∈ Bs, B.natDegree ≤ W) →
        ∀ B ∈ insertBinK W P Bs, B.natDegree ≤ W := by
      intro Bs; induction Bs with
      | nil => intro _ _ B hB; simp [insertBinK] at hB; rw [hB]; exact hPc
      | cons B₀ rest ih2 =>
        intro hm hc B hB; unfold insertBinK at hB; split_ifs at hB with hfit
        · rcases List.mem_cons.mp hB with rfl | hrest
          · rw [Polynomial.natDegree_mul (hm B₀ List.mem_cons_self).ne_zero hPm.ne_zero]; exact hfit
          · exact hc B (List.mem_cons_of_mem B₀ hrest)
        · rcases List.mem_cons.mp hB with rfl | hrest
          · exact hc B List.mem_cons_self
          · exact ih2 (fun Q hQ => hm Q (List.mem_cons_of_mem B₀ hQ))
              (fun Q hQ => hc Q (List.mem_cons_of_mem B₀ hQ)) B hrest
    exact hstep (greedyBinPackK W Ps) hihm hihc

omit [Fintype K] [CharP K 2] in
theorem greedyBinPackK_pairwise_gt {W : ℕ} {Ps : List K[X]} (hmon : ∀ P ∈ Ps, P.Monic) :
    (greedyBinPackK W Ps).Pairwise (fun A B => W < A.natDegree + B.natDegree) := by
  induction Ps with
  | nil => exact List.Pairwise.nil
  | cons P Ps ih =>
    have hPm := hmon P List.mem_cons_self
    have hihm := greedyBinPackK_monic (W := W) (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    have hihpw := ih (fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ))
    have hstep : ∀ Bs : List K[X], (∀ B ∈ Bs, B.Monic) →
        Bs.Pairwise (fun A B => W < A.natDegree + B.natDegree) →
        (insertBinK W P Bs).Pairwise (fun A B => W < A.natDegree + B.natDegree) := by
      intro Bs; induction Bs with
      | nil => intro _ _; exact List.pairwise_singleton _ _
      | cons B₀ rest ih2 =>
        intro hm hpw; rcases List.pairwise_cons.mp hpw with ⟨hB₀, hrest⟩
        unfold insertBinK; split_ifs with hfit
        · refine List.pairwise_cons.mpr ⟨fun C hC => ?_, hrest⟩
          have hdeg : (B₀ * P).natDegree = B₀.natDegree + P.natDegree :=
            Polynomial.natDegree_mul (hm B₀ List.mem_cons_self).ne_zero hPm.ne_zero
          have := hB₀ C hC; omega
        · refine List.pairwise_cons.mpr ⟨fun C hC => ?_, ih2 (fun Q hQ => hm Q (List.mem_cons_of_mem B₀ hQ)) hrest⟩
          rcases insertBinK_mem_cases hC with rfl | hmem | ⟨C₀, hC₀, rfl⟩
          · omega
          · exact hB₀ C hmem
          · have hdeg : (C₀ * P).natDegree = C₀.natDegree + P.natDegree :=
              Polynomial.natDegree_mul (hm C₀ (List.mem_cons_of_mem B₀ hC₀)).ne_zero hPm.ne_zero
            have := hB₀ C₀ hC₀; omega
    exact hstep (greedyBinPackK W Ps) hihm hihpw

omit [Fintype K] [CharP K 2] in
private theorem list_pairwise_sum_gt_bound_K {W : ℕ} (Bs : List K[X])
    (hlen : 2 ≤ Bs.length) (hpw : Bs.Pairwise (fun A B => W < A.natDegree + B.natDegree)) :
    Bs.length * (W + 1) ≤ 2 * (Bs.map Polynomial.natDegree).sum := by
  have hstrong : ∀ n : ℕ, ∀ l : List K[X], l.length = n → 2 ≤ n →
      l.Pairwise (fun A B => W < A.natDegree + B.natDegree) →
      l.length * (W + 1) ≤ 2 * (l.map Polynomial.natDegree).sum := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro l hln hn2 hlpw; match l with
      | [] => simp at hln; omega
      | [_] => simp at hln; omega
      | [A, B] =>
        rcases List.pairwise_cons.mp hlpw with ⟨hA, _⟩
        have hAB := hA B List.mem_cons_self
        simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        omega
      | [A, B, C] =>
        rcases List.pairwise_cons.mp hlpw with ⟨hA, hBC⟩
        rcases List.pairwise_cons.mp hBC with ⟨hB, _⟩
        have h1 := hA B List.mem_cons_self
        have h2 := hA C (List.mem_cons_of_mem B List.mem_cons_self)
        have h3 := hB C List.mem_cons_self
        simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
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

omit [Fintype K] [CharP K 2] in
theorem greedyBinPackK_deg_sum {W : ℕ} {Ps : List K[X]} (hmon : ∀ P ∈ Ps, P.Monic) :
    ((greedyBinPackK W Ps).map Polynomial.natDegree).sum = (Ps.map Polynomial.natDegree).sum := by
  have hprod := greedyBinPackK_prod W Ps
  have hdeg_list : ∀ l : List K[X], (∀ Q ∈ l, Q.Monic) → l.prod.natDegree = (l.map Polynomial.natDegree).sum := by
    intro l; induction l with
    | nil => intro _; simp
    | cons Q qs ih =>
      intro hm; have hQm := hm Q List.mem_cons_self
      have hqsm : qs.prod.Monic := by
        have hmp : ∀ m : List K[X], (∀ R ∈ m, R.Monic) → m.prod.Monic := fun m => by
          induction m with
          | nil => intro _; exact Polynomial.monic_one
          | cons A as ih2 => intro h; exact (h A List.mem_cons_self).mul (ih2 (fun B hB => h B (List.mem_cons_of_mem A hB)))
        exact hmp qs (fun B hB => hm B (List.mem_cons_of_mem Q hB))
      rw [List.prod_cons, Polynomial.natDegree_mul hQm.ne_zero hqsm.ne_zero,
        ih (fun A hA => hm A (List.mem_cons_of_mem Q hA))]; simp
  rw [← hdeg_list (greedyBinPackK W Ps) (greedyBinPackK_monic hmon), hprod, hdeg_list Ps hmon]

omit [Fintype K] [CharP K 2] in
theorem card_greedyBinPackK_le_two_mul_s {W s : ℕ} {Ps : List K[X]}
    (hs : 1 ≤ s) (hmon : ∀ P ∈ Ps, P.Monic)
    (hdeg : 2 * (Ps.map Polynomial.natDegree).sum < (2 * s + 1) * (W + 1)) :
    (greedyBinPackK W Ps).length ≤ 2 * s := by
  by_cases h2 : 2 ≤ (greedyBinPackK W Ps).length
  · have hmul := list_pairwise_sum_gt_bound_K (greedyBinPackK W Ps) h2 (greedyBinPackK_pairwise_gt hmon)
    rw [greedyBinPackK_deg_sum hmon] at hmul
    have hlt : (greedyBinPackK W Ps).length < 2 * s + 1 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hmul hdeg)
    omega
  · omega

omit [Fintype K] [CharP K 2] in
theorem greedyBinPackK_isCoprime_of_all {W : ℕ} {Ps : List K[X]} {Q : K[X]}
    (hcpr : ∀ P ∈ Ps, IsCoprime P Q) : ∀ B ∈ greedyBinPackK W Ps, IsCoprime B Q := by
  induction Ps with
  | nil => intro B hB; simp [greedyBinPackK] at hB
  | cons P Ps ih =>
    intro B hB; have hP := hcpr P List.mem_cons_self
    have hih := ih (fun R hR => hcpr R (List.mem_cons_of_mem P hR))
    rcases insertBinK_mem_cases hB with rfl | hmem | ⟨B₀, hB₀, rfl⟩
    · exact hP
    · exact hih B hmem
    · exact (hih B₀ hB₀).mul_left hP

omit [Fintype K] [CharP K 2] in
theorem greedyBinPackK_irredSuppK_subset {W : ℕ} {Ps : List K[X]}
    (hmon : ∀ P ∈ Ps, P.Monic) (hpr : ∀ P ∈ Ps, Prime P) :
    ∀ B ∈ greedyBinPackK W Ps, ∀ P ∈ irredSuppK B, P ∈ Ps := by
  intro B hB P hP
  have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
  have hBm := greedyBinPackK_monic hmon B hB
  have hPB : P ∣ B := (dvd_iff_multK_pos hPmon hPpr hBm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hP)
  have hPprod : P ∣ Ps.prod := by rw [← greedyBinPackK_prod W Ps]; exact dvd_trans hPB (List.dvd_prod hB)
  have hdvd_mem : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := by
    intro l; induction l with
    | nil => intro h; exact absurd (isUnit_of_dvd_one h) hPpr.not_isUnit
    | cons Q qs ih =>
      intro h; rw [List.prod_cons] at h
      rcases hPpr.dvd_or_dvd h with h1 | h2
      · exact ⟨Q, List.mem_cons_self, h1⟩
      · obtain ⟨R, hR, hPR⟩ := ih h2; exact ⟨R, List.mem_cons_of_mem Q hR, hPR⟩
  obtain ⟨Q, hQ, hPQ⟩ := hdvd_mem Ps hPprod
  have heq := monic_prime_dvd_prime_eq hPmon (hmon Q hQ) hPpr (hpr Q hQ) hPQ
  rwa [heq]

omit [Fintype K] [CharP K 2] in
theorem greedyBinPackK_pairwise_coprime {W : ℕ} {Ps : List K[X]}
    (hmon : ∀ P ∈ Ps, P.Monic) (hpr : ∀ P ∈ Ps, Prime P) (hnd : Ps.Nodup) :
    (greedyBinPackK W Ps).Pairwise IsCoprime := by
  induction Ps with
  | nil => exact List.Pairwise.nil
  | cons P Ps ih =>
    rcases List.nodup_cons.mp hnd with ⟨hPnot, hPsnd⟩
    have hPpr := hpr P List.mem_cons_self
    have hPspr : ∀ Q ∈ Ps, Prime Q := fun Q hQ => hpr Q (List.mem_cons_of_mem P hQ)
    have hPsmon : ∀ Q ∈ Ps, Q.Monic := fun Q hQ => hmon Q (List.mem_cons_of_mem P hQ)
    have hih := ih hPsmon hPspr hPsnd
    have hPcop : ∀ B ∈ greedyBinPackK W Ps, IsCoprime P B := fun B hB =>
      hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => by
        have hBm := greedyBinPackK_monic hPsmon B hB
        have hmem : P ∈ irredSuppK B :=
          (mem_irredSuppK_iff hBm.ne_zero).mpr ⟨hmon P List.mem_cons_self, hPpr.irreducible, hd⟩
        exact hPnot (greedyBinPackK_irredSuppK_subset hPsmon hPspr B hB P hmem))
    have hstep : ∀ Bs : List K[X], Bs.Pairwise IsCoprime → (∀ B ∈ Bs, IsCoprime P B) →
        (insertBinK W P Bs).Pairwise IsCoprime := by
      intro Bs; induction Bs with
      | nil => intro _ _; exact List.pairwise_singleton _ _
      | cons B₀ rest ih2 =>
        intro hpw hcop; rcases List.pairwise_cons.mp hpw with ⟨hB₀, hrest⟩
        unfold insertBinK; split_ifs
        · exact List.pairwise_cons.mpr ⟨fun C hC => (hB₀ C hC).mul_left (hcop C (List.mem_cons_of_mem B₀ hC)), hrest⟩
        · refine List.pairwise_cons.mpr ⟨fun C hC => ?_, ih2 hrest (fun Q hQ => hcop Q (List.mem_cons_of_mem B₀ hQ))⟩
          rcases insertBinK_mem_cases hC with rfl | hmem | ⟨C₀, hC₀, rfl⟩
          · exact (hcop B₀ List.mem_cons_self).symm
          · exact hB₀ C hmem
          · exact (hB₀ C₀ hC₀).mul_right (hcop B₀ List.mem_cons_self).symm
    exact hstep (greedyBinPackK W Ps) hih hPcop

/-! ## §2. Divisor Counting, Rankin `j₀`-Smooth Tail & Squarefull Tail over `K[X]` -/

/-- Set of monic degree-`d` polynomials over `K` divisible by `D`. -/
noncomputable def dvdFinsetK (K : Type*) [Field K] [Fintype K] (d : ℕ) (D : K[X]) :
    Finset (MonicDegK K d) :=
  letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  Finset.univ.filter (fun M => D ∣ M.1)

omit [CharP K 2] in
theorem card_monicDegK_dvd (d : ℕ) {D : K[X]} (hDm : D.Monic) :
    (dvdFinsetK K d D).card = if D.natDegree ≤ d then qK K ^ (d - D.natDegree) else 0 := by
  let : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  by_cases hle : D.natDegree ≤ d
  · rw [ite_eq_left hle]
    let : Fintype (MonicDegK K (d - D.natDegree)) := fintypeMonicDegK K _
    rw [← card_monicDegK (K := K) (d - D.natDegree), ← Finset.card_univ]
    refine Finset.card_bij (fun M hM => ⟨M.1 /ₘ D, ?_, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · have hdiv := Polynomial.modByMonic_add_div M.1 D
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (Finset.mem_filter.mp hM).2, zero_add] at hdiv
      have hlc := congrArg Polynomial.leadingCoeff hdiv
      rw [Polynomial.leadingCoeff_mul, hDm.leadingCoeff, one_mul, M.2.1.leadingCoeff] at hlc
      exact hlc
    · have hdiv := Polynomial.modByMonic_add_div M.1 D
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (Finset.mem_filter.mp hM).2, zero_add] at hdiv
      have hq0 : M.1 /ₘ D ≠ 0 := fun h0 => M.2.1.ne_zero (by rw [← hdiv, h0, mul_zero])
      have hdeg := congrArg Polynomial.natDegree hdiv
      rw [Polynomial.natDegree_mul hDm.ne_zero hq0, M.2.2] at hdeg; omega
    · intro M₁ hM₁ M₂ hM₂ heq
      have hq : M₁.1 /ₘ D = M₂.1 /ₘ D := congrArg Subtype.val heq
      have h1 := Polynomial.modByMonic_add_div M₁.1 D
      have h2 := Polynomial.modByMonic_add_div M₂.1 D
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (Finset.mem_filter.mp hM₁).2, zero_add] at h1
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (Finset.mem_filter.mp hM₂).2, zero_add] at h2
      exact Subtype.ext (by rw [← h1, ← h2, hq])
    · intro Q _
      have hmulm : (D * Q.1).Monic := hDm.mul Q.2.1
      have hmuld : (D * Q.1).natDegree = d := by
        rw [Polynomial.natDegree_mul hDm.ne_zero Q.2.1.ne_zero, Q.2.2]; omega
      refine ⟨⟨D * Q.1, hmulm, hmuld⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right D Q.1⟩, ?_⟩
      apply Subtype.ext; change (D * Q.1) /ₘ D = Q.1
      have hdiv := Polynomial.modByMonic_add_div (D * Q.1) D
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr (dvd_mul_right D Q.1), zero_add] at hdiv
      exact mul_left_cancel₀ hDm.ne_zero hdiv
  · rw [ite_eq_right hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro M hM; have hd := (Finset.mem_filter.mp hM).2
    have := Polynomial.natDegree_le_of_dvd hd M.2.1.ne_zero; rw [M.2.2] at this; omega

omit [CharP K 2] in
theorem mem_monicIrredFinsetK_iff {d : ℕ} {P : K[X]} :
    P ∈ monicIrredFinsetK K d ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = d := by
  rw [mem_monicIrredFinsetK]; tauto

omit [CharP K 2] in
theorem mem_smoothPrimesK_iff {B : ℕ} {P : K[X]} :
    P ∈ smoothPrimesK K B ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ B := by
  rw [mem_smoothPrimesK]
  exact ⟨fun ⟨h1, _, h3, h4⟩ => ⟨h1, h4, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, Irreducible.natDegree_pos h2, h3, h2⟩⟩

omit [Fintype K] [CharP K 2] in
/-- Helper: product of distinct monic primes divides `F` iff each divides `F`. -/
theorem prod_monic_primes_dvd_iff_K {S : Finset K[X]} (hmon : ∀ P ∈ S, P.Monic)
    (hpr : ∀ P ∈ S, Prime P) (F : K[X]) :
    (∏ P ∈ S, P) ∣ F ↔ ∀ P ∈ S, P ∣ F := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert P S hPS ih =>
    rw [Finset.prod_insert hPS]
    have hPm := hmon P (Finset.mem_insert_self P S)
    have hPpr := hpr P (Finset.mem_insert_self P S)
    have hSm : ∀ Q ∈ S, Q.Monic := fun Q hQ => hmon Q (Finset.mem_insert_of_mem hQ)
    have hSpr : ∀ Q ∈ S, Prime Q := fun Q hQ => hpr Q (Finset.mem_insert_of_mem hQ)
    have hcop : IsCoprime P (∏ Q ∈ S, Q) := IsCoprime.prod_right (fun Q hQ =>
      hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hPS ((monic_prime_dvd_prime_eq hPm (hSm Q hQ) hPpr (hSpr Q hQ) hd) ▸ hQ)))
    constructor
    · intro hd Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQS
      · exact dvd_trans (dvd_mul_right Q _) hd
      · exact (ih hSm hSpr).mp (dvd_trans (dvd_mul_left _ P) hd) Q hQS
    · intro hall
      exact hcop.mul_dvd (hall P (Finset.mem_insert_self P S))
        ((ih hSm hSpr).mpr (fun Q hQ => hall Q (Finset.mem_insert_of_mem hQ)))

/-- Squarefree `j₀`-smooth part of `M ∈ K[X]`. -/
noncomputable def j0SmoothSqfK (j₀ : ℕ) (M : K[X]) : K[X] :=
  ∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P.natDegree ≤ j₀), P

/-- **Elementary Rankin smooth-part tail over `K[X]`**:
`#{M ∈ MonicDegK K d : deg (j0SmoothSqfK j₀ M) > D₀} / q^d ≤ q^{-α D₀} · exp(j₀ · q^{α j₀})`. -/
theorem rankin_j0_smooth_tail_K (d j₀ D₀ : ℕ) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => D₀ < (j0SmoothSqfK j₀ M.1).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
  let : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set U := smoothPrimesK K j₀
  have hUpr : ∀ P ∈ U, Prime P := fun _ hP => UniqueFactorizationMonoid.irreducible_iff_prime.mp ((mem_smoothPrimesK_iff.mp hP).2.1)
  have hUmon : ∀ P ∈ U, P.Monic := fun _ hP => (mem_smoothPrimesK_iff.mp hP).1
  set BadM := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => D₀ < (j0SmoothSqfK j₀ M.1).natDegree)
  set GoodS := U.powerset.filter (fun S => D₀ < (∑ P ∈ S, P.natDegree) ∧ (∑ P ∈ S, P.natDegree) ≤ d)
  have hcover : BadM ⊆ GoodS.biUnion (fun S => dvdFinsetK K d (∏ P ∈ S, P)) := by
    intro M hM; have hgt := (Finset.mem_filter.mp hM).2
    set S := (irredSuppK (sqfreePartK M.1)).filter (fun P => P.natDegree ≤ j₀)
    have hSU : S ⊆ U := fun P hP => by
      have hm := Finset.mem_filter.mp hP
      exact mem_smoothPrimesK_iff.mpr ⟨monic_of_mem_irredSuppK hm.1, irreducible_of_mem_irredSuppK hm.1, hm.2⟩
    have hSmon : ∀ P ∈ S, P.Monic := fun P hP => hUmon P (hSU hP)
    have hSdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree := Polynomial.natDegree_prod_of_monic S _ hSmon
    have hdvd : (∏ P ∈ S, P) ∣ M.1 := by
      have h1 : (∏ P ∈ S, P) ∣ sqfreePartK M.1 := by
        rw [prod_monic_primes_dvd_iff_K hSmon (fun P hP => hUpr P (hSU hP))]
        intro P hP
        exact (dvd_iff_multK_pos (hSmon P hP) (hUpr P (hSU hP)) (sqfreePartK_monic M.1).ne_zero).mpr
          (multK_pos_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      have h2 : sqfreePartK M.1 ∣ M.1 := ⟨sqfullPartK M.1, monic_eq_sqfreePartK_mul_sqfullPartK M.2.1⟩
      exact dvd_trans h1 h2
    have hle_d : (∑ P ∈ S, P.natDegree) ≤ d := by
      rw [← hSdeg, ← M.2.2]; exact Polynomial.natDegree_le_of_dvd hdvd M.2.1.ne_zero
    exact Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU,
      by rwa [← hSdeg], hle_d⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hdvd⟩⟩
  have hcard_le : (BadM.card : ℝ) / (qK K : ℝ) ^ d ≤
      ∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
    have h1R : (BadM.card : ℝ) ≤ ∑ S ∈ GoodS, ((dvdFinsetK K d (∏ P ∈ S, P)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
    refine h1R.trans ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum (fun S hS => ?_)
    have hSU := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hle_d := (Finset.mem_filter.mp hS).2.2
    have hDmon : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    have hDdeg : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
      Polynomial.natDegree_prod_of_monic S _ (fun P hP => hUmon P (hSU hP))
    rw [card_monicDegK_dvd d hDmon, ite_eq_left (by omega)]; push_cast; rw [hDdeg]
    rw [← Real.rpow_natCast (qK K : ℝ) d, ← Real.rpow_add hqpos, ← Real.rpow_natCast (qK K : ℝ)]
    refine le_of_eq (congrArg _ ?_); rw [Nat.cast_sub hle_d, Nat.cast_sum]; ring
  have hrankin : (∑ S ∈ GoodS, (qK K : ℝ) ^ (-((∑ P ∈ S, P.natDegree : ℕ) : ℝ))) ≤
      (qK K : ℝ) ^ (-α * (D₀ : ℝ)) *
        ∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ S ∈ GoodS, (qK K : ℝ) ^ (-α * (D₀ : ℝ)) *
            ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)) := by
          refine Finset.sum_le_sum (fun S hS => ?_)
          have hgt := (Finset.mem_filter.mp hS).2.1
          have hprod : (∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
              (qK K : ℝ) ^ ((α - 1) * ((∑ P ∈ S, P.natDegree : ℕ) : ℝ)) := by
            rw [Nat.cast_sum, Finset.mul_sum]; simp_rw [Real.rpow_def_of_pos hqpos]
            rw [← Real.exp_sum, ← Finset.mul_sum]
          rw [hprod, ← Real.rpow_add hqpos]
          refine Real.rpow_le_rpow_of_exponent_le hqge1 ?_
          have hgtR : (D₀ : ℝ) ≤ ((∑ P ∈ S, P.natDegree : ℕ) : ℝ) := by exact_mod_cast le_of_lt hgt
          nlinarith
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
  have heuler : (∑ S ∈ U.powerset, ∏ P ∈ S, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) ≤
      Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
    rw [← Finset.prod_one_add U]
    calc ∏ P ∈ U, (1 + (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ)))
        ≤ ∏ P ∈ U, Real.exp ((qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun P _ => by
            have := Real.add_one_le_exp ((qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))); linarith)
      _ = Real.exp (∑ P ∈ U, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hpart : U = (Finset.Icc 1 j₀).biUnion (fun k => monicIrredFinsetK K k) := by
            ext P; simp only [U, mem_smoothPrimesK_iff, Finset.mem_biUnion, Finset.mem_Icc,
              mem_monicIrredFinsetK_iff]
            exact ⟨fun ⟨hm, hIrr, hle⟩ => ⟨P.natDegree, ⟨Irreducible.natDegree_pos hIrr, hle⟩, hm, hIrr, rfl⟩,
              fun ⟨k, ⟨_, hkj⟩, hm, hIrr, hdeg⟩ => ⟨hm, hIrr, hdeg ▸ hkj⟩⟩
          rw [hpart, Finset.sum_biUnion]
          · calc ∑ k ∈ Finset.Icc 1 j₀, ∑ P ∈ monicIrredFinsetK K k, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))
                ≤ ∑ _k ∈ Finset.Icc 1 j₀, (qK K : ℝ) ^ (α * (j₀ : ℝ)) := by
                  refine Finset.sum_le_sum (fun k hk => ?_)
                  have hk1 := (Finset.mem_Icc.mp hk).1; have hkj := (Finset.mem_Icc.mp hk).2
                  have hcongr : (∑ P ∈ monicIrredFinsetK K k, (qK K : ℝ) ^ ((α - 1) * (P.natDegree : ℝ))) =
                      (Iq K k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ)) := by
                    rw [Finset.sum_congr rfl (fun P hP => by rw [(mem_monicIrredFinsetK_iff.mp hP).2.2]),
                      Finset.sum_const, nsmul_eq_mul]; rfl
                  rw [hcongr]
                  have hIq : (Iq K k : ℝ) ≤ (qK K : ℝ) ^ (k : ℝ) := by
                    have hup : (k : ℝ) * (Iq K k : ℝ) ≤ (qK K : ℝ) ^ k := by exact_mod_cast Iq_upper_bound (K := K) hk1
                    rw [Real.rpow_natCast]
                    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
                    nlinarith [show (0 : ℝ) ≤ (Iq K k : ℝ) by positivity]
                  calc (Iq K k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ))
                      ≤ (qK K : ℝ) ^ (k : ℝ) * (qK K : ℝ) ^ ((α - 1) * (k : ℝ)) := mul_le_mul_of_nonneg_right hIq (by positivity)
                    _ = (qK K : ℝ) ^ (α * (k : ℝ)) := by rw [← Real.rpow_add hqpos]; congr 1; ring
                    _ ≤ (qK K : ℝ) ^ (α * (j₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hqge1
                        (mul_le_mul_of_nonneg_left (by exact_mod_cast hkj) hα0.le)
              _ = (j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ)) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
          · intro _ _ _ _ hij; rw [Function.onFun, Finset.disjoint_left]; intro P hi hj
            exact hij ((mem_monicIrredFinsetK_iff.mp hi).2.2.symm.trans (mem_monicIrredFinsetK_iff.mp hj).2.2)
  exact hcard_le.trans (hrankin.trans (mul_le_mul_of_nonneg_left heuler (by positivity)))

omit [Fintype K] [CharP K 2] in
/-- Every squarefull part `sqfullPartK M` factors as `A^2 * B^3` with monic `A, B`. -/
private theorem sqfullPartK_eq_sq_mul_cube (M : K[X]) :
    ∃ A B : K[X], A.Monic ∧ B.Monic ∧ sqfullPartK M = A ^ 2 * B ^ 3 := by
  set S := (irredSuppK M).filter (fun P => 2 ≤ multK M P)
  set B := ∏ P ∈ S.filter (fun P => Odd (multK M P)), P
  set A := ∏ P ∈ S, P ^ ((if Odd (multK M P) then multK M P - 3 else multK M P) / 2)
  have hSmon : ∀ P ∈ S, P.Monic := fun P hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
  refine ⟨A, B, Polynomial.monic_prod_of_monic _ _ (fun P hP => (hSmon P hP).pow _),
    Polynomial.monic_prod_of_monic _ _ (fun P hP => hSmon P (Finset.mem_filter.mp hP).1), ?_⟩
  unfold sqfullPartK
  have hB3 : B ^ 3 = ∏ P ∈ S, P ^ (if Odd (multK M P) then 3 else 0) := by
    dsimp only [B]; rw [← Finset.prod_pow, ← Finset.prod_filter_mul_prod_filter_not S (fun P => Odd (multK M P))]
    have h1 : (∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) =
        ∏ P ∈ S.filter (fun P => Odd (multK M P)), P ^ 3 :=
      Finset.prod_congr rfl (fun P hP => by rw [ite_eq_left (Finset.mem_filter.mp hP).2])
    have h2 : (∏ P ∈ S.filter (fun P => ¬ Odd (multK M P)), P ^ (if Odd (multK M P) then 3 else 0)) = 1 :=
      Finset.prod_eq_one (fun P hP => by rw [ite_eq_right (Finset.mem_filter.mp hP).2, pow_zero])
    rw [h1, h2, mul_one]
  rw [hB3]; dsimp only [A]; rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun P hP => ?_)
  have hge2 : 2 ≤ multK M P := (Finset.mem_filter.mp hP).2
  rw [← pow_mul, ← pow_add]; congr 1
  by_cases hodd : Odd (multK M P)
  · rw [ite_eq_left hodd, ite_eq_left hodd]; rcases hodd with ⟨k, hk⟩; omega
  · rw [ite_eq_right hodd, ite_eq_right hodd]; rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩; omega

/-- **Squarefull tail on `MonicDegK K d`** over every finite field `K`:
`#{M ∈ MonicDegK K d : deg (sqfullPartK M) > hstar} / q^d ≤ (1 - q^{-1/2})^{-2} · q^{-hstar / 2}`. -/
theorem sqfull_monicDegK_tail (d hstar : ℕ) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => hstar < (sqfullPartK M.1).natDegree)).card : ℝ) / (qK K : ℝ) ^ d ≤
      (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
  let : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  set r : ℝ := (qK K : ℝ) ^ (-(1 / 2 : ℝ))
  have hrpos : 0 < r := Real.rpow_pos_of_pos hqpos _
  have hrlt1 : r < 1 := by
    dsimp only [r]; rw [Real.rpow_neg hqpos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hqgt1 (by norm_num))
  set C : ℝ := (1 - r)⁻¹
  have hCpos : 0 < C := inv_pos.mpr (by linarith)
  have hsqf_cnt : ∀ h : ℕ, (((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => (sqfullPartK M.1).natDegree = h)).card : ℝ) ≤
      C * (qK K : ℝ) ^ (d : ℝ) * r ^ h := by
    intro h
    by_cases hhd : h ≤ d
    · set Fh := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK M.1).natDegree = h)
      set T := (Finset.range (h / 3 + 1)).filter (fun b => 2 ∣ h - 3 * b)
      have hcard_nat : Fh.card ≤ ∑ b ∈ T, qK K ^ ((h - 3 * b) / 2) * qK K ^ b * qK K ^ (d - h) := by
        let bigT := T.biUnion (fun b =>
          letI : Fintype (MonicDegK K ((h - 3 * b) / 2)) := fintypeMonicDegK K _
          letI : Fintype (MonicDegK K b) := fintypeMonicDegK K _
          letI : Fintype (MonicDegK K (d - h)) := fintypeMonicDegK K _
          ((Finset.univ : Finset (MonicDegK K ((h - 3 * b) / 2))) ×ˢ
           (Finset.univ : Finset (MonicDegK K b)) ×ˢ
           (Finset.univ : Finset (MonicDegK K (d - h)))).image (fun p => p.1.1 ^ 2 * p.2.1.1 ^ 3 * p.2.2.1))
        have hsub : Fh.image Subtype.val ⊆ bigT := by
          intro P hP; obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hP
          have hdeg_sf : (sqfullPartK M.1).natDegree = h := (Finset.mem_filter.mp hM).2
          obtain ⟨A, B, hAm, hBm, hAB⟩ := sqfullPartK_eq_sq_mul_cube M.1
          have hdeg_AB : 2 * A.natDegree + 3 * B.natDegree = h := by
            rw [← hdeg_sf, hAB, Polynomial.natDegree_mul (hAm.pow 2).ne_zero (hBm.pow 3).ne_zero,
              hAm.natDegree_pow, hBm.natDegree_pow]
          have hb_mem : B.natDegree ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨A.natDegree, by omega⟩⟩
          have hdeg_sqf : (sqfreePartK M.1).natDegree = d - h := by
            have htot := congrArg Polynomial.natDegree (monic_eq_sqfreePartK_mul_sqfullPartK M.2.1)
            rw [M.2.2, Polynomial.natDegree_mul (sqfreePartK_monic M.1).ne_zero (sqfullPartK_monic M.1).ne_zero, hdeg_sf] at htot; omega
          let : Fintype (MonicDegK K ((h - 3 * B.natDegree) / 2)) := fintypeMonicDegK K _
          let : Fintype (MonicDegK K B.natDegree) := fintypeMonicDegK K _
          let : Fintype (MonicDegK K (d - h)) := fintypeMonicDegK K _
          refine Finset.mem_biUnion.mpr ⟨B.natDegree, hb_mem, Finset.mem_image.mpr
            ⟨(⟨A, hAm, by omega⟩, ⟨B, hBm, rfl⟩, ⟨sqfreePartK M.1, sqfreePartK_monic M.1, hdeg_sqf⟩),
              Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩, ?_⟩⟩
          dsimp only; rw [← hAB, mul_comm, ← monic_eq_sqfreePartK_mul_sqfullPartK M.2.1]
        have h1 : Fh.card ≤ bigT.card := by
          rw [← Finset.card_image_of_injective Fh Subtype.val_injective]; exact Finset.card_le_card hsub
        refine h1.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun b _ => ?_)))
        refine Finset.card_image_le.trans ?_
        simp only [Finset.card_product, Finset.card_univ, card_monicDegK]; ring_nf; exact le_refl _
      have hcardR : (Fh.card : ℝ) ≤ ∑ b ∈ T, (qK K : ℝ) ^ (d : ℝ) * r ^ h * r ^ b := by
        have h1 : (Fh.card : ℝ) ≤ ∑ b ∈ T, (qK K : ℝ) ^ ((h - 3 * b) / 2) * (qK K : ℝ) ^ b * (qK K : ℝ) ^ (d - h) := by
          exact_mod_cast hcard_nat
        refine h1.trans_eq (Finset.sum_congr rfl (fun b hb => ?_))
        have h2d : 2 ∣ h - 3 * b := (Finset.mem_filter.mp hb).2
        have hb3 : 3 * b ≤ h := by have := Finset.mem_range.mp (Finset.mem_filter.mp hb).1; omega
        dsimp only [r]
        rw [← Real.rpow_natCast (qK K : ℝ) ((h - 3 * b) / 2), ← Real.rpow_natCast (qK K : ℝ) b,
          ← Real.rpow_natCast (qK K : ℝ) (d - h), ← Real.rpow_natCast ((qK K : ℝ) ^ _) h,
          ← Real.rpow_natCast ((qK K : ℝ) ^ _) b, ← Real.rpow_mul hqpos.le, ← Real.rpow_mul hqpos.le,
          ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        congr 1; rcases h2d with ⟨a, ha⟩
        have haR : ((h - 3 * b) / 2 : ℕ) = a := by omega
        have hsumR : (2 : ℝ) * (a : ℝ) + 3 * (b : ℝ) = (h : ℝ) := by exact_mod_cast (by omega : 2 * a + 3 * b = h)
        rw [haR, Nat.cast_sub hhd]; linarith
      have hsum_b : (∑ b ∈ T, r ^ b) ≤ C := by
        calc ∑ b ∈ T, r ^ b ≤ ∑ b ∈ Finset.range (h / 3 + 1), r ^ b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = (1 - r ^ (h / 3 + 1)) / (1 - r) := by
              rw [geom_sum_eq hrlt1.ne]
              have h1 : (r - 1) ≠ 0 := by linarith
              have h2 : (1 - r) ≠ 0 := by linarith
              field_simp [h1, h2]; ring
          _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by have : 0 ≤ r ^ (h / 3 + 1) := pow_nonneg hrpos.le _; linarith) (by linarith)
          _ = C := one_div _
      calc (Fh.card : ℝ) ≤ (qK K : ℝ) ^ (d : ℝ) * r ^ h * ∑ b ∈ T, r ^ b := by
            rw [Finset.mul_sum]; exact hcardR
        _ ≤ (qK K : ℝ) ^ (d : ℝ) * r ^ h * C := mul_le_mul_of_nonneg_left hsum_b (by positivity)
        _ = C * (qK K : ℝ) ^ (d : ℝ) * r ^ h := by ring
    · have hemp : (Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK M.1).natDegree = h) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro M hM
        have hle := Polynomial.natDegree_le_of_dvd
          ⟨sqfreePartK M.1, by rw [mul_comm, ← monic_eq_sqfreePartK_mul_sqfullPartK M.2.1]⟩ M.2.1.ne_zero
        rw [M.2.2, (Finset.mem_filter.mp hM).2] at hle; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  -- Sum over h ∈ Icc (hstar + 1) d
  set S := (Finset.univ : Finset (MonicDegK K d)).filter (fun M => hstar < (sqfullPartK M.1).natDegree)
  have hS_part : S.card = ∑ h ∈ Finset.Icc (hstar + 1) d,
      ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK M.1).natDegree = h)).card := by
    have hmap : ∀ M ∈ S, (sqfullPartK M.1).natDegree ∈ Finset.Icc (hstar + 1) d := fun M hM => by
      have hgt := (Finset.mem_filter.mp hM).2
      have hle := Polynomial.natDegree_le_of_dvd
        ⟨sqfreePartK M.1, by rw [mul_comm, ← monic_eq_sqfreePartK_mul_sqfullPartK M.2.1]⟩ M.2.1.ne_zero
      rw [M.2.2] at hle; exact Finset.mem_Icc.mpr ⟨hgt, hle⟩
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl (fun h hh => ?_)
    congr 1; ext M; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hh1 := (Finset.mem_Icc.mp hh).1
    exact ⟨fun ⟨_, heq⟩ => heq, fun heq => ⟨by omega, heq⟩⟩
  have hgeom : (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) ≤ C * r ^ hstar := by
    by_cases hle : hstar + 1 ≤ d
    · have hshift : (∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h) =
          r ^ (hstar + 1) * ∑ j ∈ Finset.range (d - hstar), r ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun h _ => h - (hstar + 1))
          (fun h hh => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hh; omega))
          (fun h₁ h1 h₂ h2 heq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun j hj => ⟨j + (hstar + 1), Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun h hh => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hh).1])
      rw [hshift, geom_sum_eq hrlt1.ne]
      have hsub1 : (r ^ (d - hstar) - 1) / (r - 1) ≤ C := by
        have hrew : (r ^ (d - hstar) - 1) / (r - 1) = (1 - r ^ (d - hstar)) / (1 - r) := by
          have : (r - 1) ≠ 0 := by linarith
          have : (1 - r) ≠ 0 := by linarith
          field_simp; ring
        rw [hrew, show C = 1 / (1 - r) from (one_div _).symm]
        exact div_le_div_of_nonneg_right (by have : 0 ≤ r ^ (d - hstar) := pow_nonneg hrpos.le _; linarith) (by linarith)
      calc r ^ (hstar + 1) * ((r ^ (d - hstar) - 1) / (r - 1))
          ≤ r ^ (hstar + 1) * C := mul_le_mul_of_nonneg_left hsub1 (by positivity)
        _ ≤ r ^ hstar * C := mul_le_mul_of_nonneg_right
            (by rw [pow_succ]; nlinarith [pow_nonneg hrpos.le hstar]) hCpos.le
        _ = C * r ^ hstar := mul_comm _ _
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ d)]
  have hrh : r ^ hstar = (qK K : ℝ) ^ (-(hstar : ℝ) / 2) := by
    dsimp only [r]; rw [← Real.rpow_natCast ((qK K : ℝ) ^ _) hstar, ← Real.rpow_mul hqpos.le]
    congr 1; ring
  calc (S.card : ℝ) = ∑ h ∈ Finset.Icc (hstar + 1) d,
          (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => (sqfullPartK M.1).natDegree = h)).card : ℝ) := by
        rw [hS_part]; push_cast; rfl
    _ ≤ ∑ h ∈ Finset.Icc (hstar + 1) d, C * (qK K : ℝ) ^ (d : ℝ) * r ^ h := Finset.sum_le_sum (fun h _ => hsqf_cnt h)
    _ = C * (qK K : ℝ) ^ (d : ℝ) * ∑ h ∈ Finset.Icc (hstar + 1) d, r ^ h := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (qK K : ℝ) ^ (d : ℝ) * (C * r ^ hstar) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = C ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) * (qK K : ℝ) ^ d := by
        rw [hrh, Real.rpow_natCast]; ring

end Char2Chowla.Part27b2A
