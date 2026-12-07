/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part19aW8LocalBound
import Char2Chowla.Part22a1HypercubeLocalChar
import Char2Chowla.Part24a1CubicAnnihilation

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 24a2: Generalized `(k+1)`-Step Frobenius-Norm Local Walsh Bound (Wave 130-B Lemma 1.2)

This module formalizes:
1. Iterated symmetric difference `iterSymmDiff` (`S^{(j+1)} = S^{(j)} Δ (S^{(j)} + δ_{j,u})`)
   with cardinality bound `|iterSymmDiff ds S| ≤ 2^{ds.length} * |S|` and empty-collapse
   stabilizer witness (`exists_mem_poleStab_of_iterSymmDiff_empty`).
2. Additive stabilizer `poleStab S` with `|poleStab S| ≤ |S|` for nonempty `S`.
3. Generalized `(k+1)`-step Frobenius-norm local Walsh bound (`lem_gen_kplus1_walsh_general`,
   `lem_gen_kplus1_walsh`, `lem_gen_kplus1_walsh_cor`) at `α = 1` (zero Weil!).
4. Polynomial-ring lift to `Part17e.localWalsh` for `deltaList (ds ++ [δk]) (chiMultiP M U P)`
   at any good simple prime `P ∥ M` (`abs_localWalsh_deltaList_chiMultiP_le`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part24a2

open Polynomial Finset
open Char2Chowla.Part24a1
open scoped Classical

/-! ## §1. Iterated Symmetric Difference & Additive Stabilizer -/

/-- Iterated symmetric difference `S^{(j+1)} = S^{(j)} Δ (S^{(j)} + d_j)`. -/
def iterSymmDiff {E : Type*} [AddCommGroup E] [DecidableEq E] :
    List E → Finset E → Finset E
  | [], S => S
  | d :: ds, S => iterSymmDiff ds (symmDiff S (S.image (· + d)))

/-- Additive stabilizer `Stab(S) = {t ∈ E : S Δ (S + t) = ∅}`. -/
def poleStab {E : Type*} [AddCommGroup E] [DecidableEq E] [Fintype E] (S : Finset E) :
    Finset E :=
  Finset.univ.filter (fun t => symmDiff S (S.image (· + t)) = ∅)

@[simp] theorem iterSymmDiff_nil {E : Type*} [AddCommGroup E] [DecidableEq E] (S : Finset E) :
    iterSymmDiff [] S = S := rfl

@[simp] theorem iterSymmDiff_cons {E : Type*} [AddCommGroup E] [DecidableEq E]
    (d : E) (ds : List E) (S : Finset E) :
    iterSymmDiff (d :: ds) S = iterSymmDiff ds (symmDiff S (S.image (· + d))) := rfl

theorem card_symmDiff_le {E : Type*} [DecidableEq E] (A B : Finset E) :
    (symmDiff A B).card ≤ A.card + B.card := by
  have hsub : symmDiff A B ⊆ A ∪ B := by
    intro x hx
    rcases Finset.mem_symmDiff.mp hx with ⟨hA, _⟩ | ⟨hB, _⟩
    · exact Finset.mem_union_left B hA
    · exact Finset.mem_union_right A hB
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le A B)

/-- Cardinality bound `|iterSymmDiff ds S| ≤ 2^{ds.length} * |S|`. -/
theorem card_iterSymmDiff_le {E : Type*} [AddCommGroup E] [DecidableEq E]
    (ds : List E) (S : Finset E) :
    (iterSymmDiff ds S).card ≤ 2 ^ ds.length * S.card := by
  induction ds generalizing S with
  | nil => simp
  | cons d ds ih =>
    simp only [iterSymmDiff_cons, List.length_cons]
    have hstep : (symmDiff S (S.image (· + d))).card ≤ 2 * S.card := by
      have h1 := card_symmDiff_le S (S.image (· + d))
      have h2 := Finset.card_image_le (f := (· + d)) (s := S)
      omega
    calc (iterSymmDiff ds (symmDiff S (S.image (· + d)))).card
        ≤ 2 ^ ds.length * (symmDiff S (S.image (· + d))).card := ih _
      _ ≤ 2 ^ ds.length * (2 * S.card) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (ds.length + 1) * S.card := by ring

/-- Stabilizer cardinality bound: for nonempty `S`, `|poleStab S| ≤ |S|`. -/
theorem card_poleStab_le {E : Type*} [AddCommGroup E] [DecidableEq E] [Fintype E]
    {S : Finset E} (hS : S.Nonempty) : (poleStab S).card ≤ S.card := by
  obtain ⟨a, ha⟩ := hS
  refine Finset.card_le_card_of_injOn (fun t => a + t) ?_ ?_
  · intro t ht
    have hsd : symmDiff S (S.image (· + t)) = ∅ := (Finset.mem_filter.mp ht).2
    have heq : S = S.image (· + t) := symmDiff_eq_bot.mp hsd
    have hmem : a + t ∈ S.image (· + t) := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (heq ▸ hmem)
  · intro t₁ _ t₂ _ h
    exact add_left_cancel h

/-- If `S` is nonempty and `iterSymmDiff ds S = ∅`, then some step `j` hits the stabilizer
of the nonempty intermediate set `S^{(j)} = iterSymmDiff (ds.take j) S`. -/
theorem exists_mem_poleStab_of_iterSymmDiff_empty {E : Type*} [AddCommGroup E] [DecidableEq E]
    [Fintype E] (ds : List E) {S : Finset E} (hS : S.Nonempty)
    (hemp : iterSymmDiff ds S = ∅) :
    ∃ j : Fin ds.length,
      (iterSymmDiff (ds.take j.1) S).Nonempty ∧
      ds[j.1] ∈ poleStab (iterSymmDiff (ds.take j.1) S) := by
  induction ds generalizing S with
  | nil => simp [iterSymmDiff] at hemp; exact absurd hemp hS.ne_empty
  | cons d ds ih =>
    rw [iterSymmDiff_cons] at hemp
    by_cases h1 : symmDiff S (S.image (· + d)) = ∅
    · refine ⟨⟨0, by simp⟩, ?_, ?_⟩
      · simpa using hS
      · simp only [poleStab, List.take_zero, iterSymmDiff_nil, List.getElem_cons_zero]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · have hne1 : (symmDiff S (S.image (· + d))).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr h1
      obtain ⟨j, hjne, hjmem⟩ := ih hne1 hemp
      refine ⟨⟨j.1 + 1, by simp [j.2]⟩, ?_, ?_⟩
      · simpa [iterSymmDiff_cons] using hjne
      · simpa [iterSymmDiff_cons] using hjmem

/-- In characteristic 2, summing over `A` plus summing over `B` equals summing over `symmDiff A B`. -/
theorem sum_symmDiff_char2 {E : Type*} [Ring E] [CharP E 2] [DecidableEq E]
    (A B : Finset E) (φ : E → E) :
    (∑ η ∈ A, φ η) + (∑ η ∈ B, φ η) = ∑ η ∈ symmDiff A B, φ η := by
  have hA : ∑ η ∈ A, φ η = (∑ η ∈ A \ B, φ η) + (∑ η ∈ A ∩ B, φ η) := by
    rw [← Finset.sum_union (disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ η ∈ B, φ η = (∑ η ∈ B \ A, φ η) + (∑ η ∈ B ∩ A, φ η) := by
    rw [← Finset.sum_union (disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  have hsd : symmDiff A B = (A \ B) ∪ (B \ A) := rfl
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hA, hB, hsd, Finset.sum_union hdisj, Finset.inter_comm B A]
  have hcancel : (∑ η ∈ A ∩ B, φ η) + (∑ η ∈ A ∩ B, φ η) = 0 := CharTwo.add_self_eq_zero _
  calc ((∑ η ∈ A \ B, φ η) + (∑ η ∈ A ∩ B, φ η)) +
        ((∑ η ∈ B \ A, φ η) + (∑ η ∈ A ∩ B, φ η))
      = ((∑ η ∈ A \ B, φ η) + (∑ η ∈ B \ A, φ η)) +
        ((∑ η ∈ A ∩ B, φ η) + (∑ η ∈ A ∩ B, φ η)) := by abel
    _ = (∑ η ∈ A \ B, φ η) + (∑ η ∈ B \ A, φ η) := by rw [hcancel, add_zero]

/-- In characteristic 2, the `2^k`-fold shifted sum over `S` collapses to `iterSymmDiff ds S`. -/
theorem sum_bits_eq_sum_iterSymmDiff {E : Type*} [Ring E] [CharP E 2] [DecidableEq E]
    (ds : List E) (S : Finset E) (φ : E → E) :
    (∑ ε : Fin ds.length → Bool, ∑ η ∈ S, φ (η + bitShiftSum ds ε)) =
      ∑ η ∈ iterSymmDiff ds S, φ η := by
  induction ds generalizing S with
  | nil =>
    simp [bitShiftSum, iterSymmDiff]
  | cons d ds ih =>
    let e : (Bool × (Fin ds.length → Bool)) ≃ (Fin (d :: ds).length → Bool) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun ε => (ε 0, fun j => ε j.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun ε => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
    rw [← Fintype.sum_equiv e (fun p => ∑ η ∈ S, φ (η + bitShiftSum (d :: ds) (e p)))
      (fun ε => ∑ η ∈ S, φ (η + bitShiftSum (d :: ds) ε)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∀ g : Fin ds.length → Bool,
        bitShiftSum (d :: ds) (e (false, g)) = bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (false, g) i then (d :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    have htrue : ∀ g : Fin ds.length → Bool,
        bitShiftSum (d :: ds) (e (true, g)) = d + bitShiftSum ds g := fun g => by
      unfold bitShiftSum
      change (∑ i : Fin (ds.length + 1), if e (true, g) i then (d :: ds)[i] else 0) = _
      rw [Fin.sum_univ_succ]; simp [e]; rfl
    simp_rw [hfalse, htrue]
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ g : Fin ds.length → Bool,
        (∑ η ∈ S, φ (η + (d + bitShiftSum ds g))) + (∑ η ∈ S, φ (η + bitShiftSum ds g)) =
          ∑ η ∈ symmDiff S (S.image (· + d)), φ (η + bitShiftSum ds g) := fun g => by
      have himg : (∑ η ∈ S, φ (η + (d + bitShiftSum ds g))) =
          ∑ η ∈ S.image (· + d), φ (η + bitShiftSum ds g) := by
        rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
        refine Finset.sum_congr rfl (fun η _ => by rw [add_assoc])
      rw [himg, add_comm]
      exact sum_symmDiff_char2 S (S.image (· + d)) (fun η => φ (η + bitShiftSum ds g))
    simp_rw [hstep]
    rw [iterSymmDiff_cons]
    exact ih (symmDiff S (S.image (· + d)))

/-- Every element of `iterSymmDiff ds S` is a shifted element `η₀ + bitShiftSum ds ε` (`η₀ ∈ S`). -/
theorem mem_iterSymmDiff_subset_shifts {E : Type*} [AddCommGroup E] [DecidableEq E]
    (ds : List E) (S : Finset E) {η : E} (hη : η ∈ iterSymmDiff ds S) :
    ∃ (ε : Fin ds.length → Bool) (η₀ : E), η₀ ∈ S ∧ η = η₀ + bitShiftSum ds ε := by
  induction ds generalizing S with
  | nil =>
    exact ⟨Fin.elim0, η, hη, by simp [bitShiftSum]⟩
  | cons d ds ih =>
    rw [iterSymmDiff_cons] at hη
    obtain ⟨ε, η₁, hη₁, rfl⟩ := ih (symmDiff S (S.image (· + d))) hη
    rcases Finset.mem_symmDiff.mp hη₁ with ⟨hS, _⟩ | ⟨himg, _⟩
    · refine ⟨fun i => Fin.cases false ε i, η₁, hS, ?_⟩
      congr 1; unfold bitShiftSum
      change _ = ∑ i : Fin (ds.length + 1), if (Fin.cases false ε i : Bool) = true then (d :: ds)[i] else 0
      rw [Fin.sum_univ_succ]; simp; rfl
    · obtain ⟨η₀, hη₀, rfl⟩ := Finset.mem_image.mp himg
      refine ⟨fun i => Fin.cases true ε i, η₀, hη₀, ?_⟩
      rw [add_assoc]; congr 1; unfold bitShiftSum
      change _ = ∑ i : Fin (ds.length + 1), if (Fin.cases true ε i : Bool) = true then (d :: ds)[i] else 0
      rw [Fin.sum_univ_succ]; simp; rfl

/-! ## §2. Partial-Fraction Root Count & Quadratic Equation Bound -/

/-- Cleared-denominator polynomial `c · ∏_{η ∈ S} (X + η) + ∑_{η ∈ S} ∏_{η' ≠ η} (X + η')`. -/
noncomputable def pfRecipPoly {E : Type*} [Field E] [DecidableEq E]
    (S : Finset E) (c : E) : E[X] :=
  Polynomial.C c * (∏ η ∈ S, (Polynomial.X + Polynomial.C η)) +
    ∑ η ∈ S, ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')

theorem pfRecipPoly_natDegree_le {E : Type*} [Field E] [DecidableEq E]
    (S : Finset E) (c : E) : (pfRecipPoly S c).natDegree ≤ S.card := by
  unfold pfRecipPoly
  have hdeg_prod : ∀ T : Finset E, (∏ η ∈ T, (Polynomial.X + Polynomial.C η)).natDegree ≤ T.card := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hlin : (Polynomial.X + Polynomial.C a : E[X]).natDegree ≤ 1 := by
        calc (Polynomial.X + Polynomial.C a).natDegree
            ≤ max Polynomial.X.natDegree (Polynomial.C a).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ 1 := by simp
      exact (Polynomial.natDegree_mul_le).trans (by omega)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_mul_le).trans (by
      have := hdeg_prod S; simp only [Polynomial.natDegree_C, zero_add]; exact this)
  · exact Polynomial.natDegree_sum_le_of_forall_le S _ (fun η hη =>
      (hdeg_prod (S.erase η)).trans (by rw [Finset.card_erase_of_mem hη]; omega))

theorem pfRecipPoly_ne_zero {E : Type*} [Field E] [CharP E 2] [DecidableEq E]
    {S : Finset E} (hS : S.Nonempty) (c : E) : pfRecipPoly S c ≠ 0 := by
  obtain ⟨η₀, hη₀⟩ := hS
  intro hzero
  have heval : (pfRecipPoly S c).eval η₀ = 0 := by rw [hzero, Polynomial.eval_zero]
  unfold pfRecipPoly at heval
  have hsum_ev : (∑ η ∈ S, ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval η₀ =
      ∑ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval η₀ :=
    map_sum (Polynomial.evalRingHom η₀) (fun η => ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')) S
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, hsum_ev] at heval
  have hprod0 : (∏ η ∈ S, (Polynomial.X + Polynomial.C η).eval η₀) = 0 := by
    refine Finset.prod_eq_zero hη₀ ?_
    simp [CharTwo.add_self_eq_zero]
  have hsum_single : (∑ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval η₀) =
      ∏ η' ∈ S.erase η₀, (η₀ + η') := by
    rw [Finset.sum_eq_single η₀]
    · rw [Polynomial.eval_prod]
      refine Finset.prod_congr rfl (fun η' _ => by simp)
    · intro η hη hne
      rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hη₀⟩) ?_
      simp [CharTwo.add_self_eq_zero]
    · intro hnot; exact absurd hη₀ hnot
  rw [hprod0, mul_zero, zero_add, hsum_single] at heval
  have hne0 : (∏ η' ∈ S.erase η₀, (η₀ + η')) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr (fun η' hη' => ?_)
    have hne : η' ≠ η₀ := (Finset.mem_erase.mp hη').1
    intro h0
    exact hne ((Char2Chowla.Part17b.add_eq_zero_iff_eq η₀ η').mp h0).symm
  exact hne0 heval

theorem pfRecipPoly_eval_eq_zero_of_recip_eq {E : Type*} [Field E] [CharP E 2] [DecidableEq E]
    (S : Finset E) (c u : E) (hu : u ∉ S) (hsum : (∑ η ∈ S, (u + η)⁻¹) = c) :
    (pfRecipPoly S c).eval u = 0 := by
  unfold pfRecipPoly
  have hsum_ev : (∑ η ∈ S, ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u =
      ∑ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u :=
    map_sum (Polynomial.evalRingHom u) (fun η => ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')) S
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, hsum_ev]
  have hne : ∀ η ∈ S, u + η ≠ 0 := fun η hη h0 =>
    hu (((Char2Chowla.Part17b.add_eq_zero_iff_eq u η).mp h0) ▸ hη)
  have hterm : ∀ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u =
      (u + η)⁻¹ * ∏ η' ∈ S, (u + η') := fun η hη => by
    rw [Polynomial.eval_prod]
    have hfac : (∏ η' ∈ S, (u + η')) = (u + η) * ∏ η' ∈ S.erase η, (u + η') :=
      (Finset.mul_prod_erase S (fun η' => u + η') hη).symm
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ (hne η hη), one_mul]
    refine Finset.prod_congr rfl (fun η' _ => by simp)
  have hP : (∏ η ∈ S, (Polynomial.X + Polynomial.C η).eval u) = ∏ η ∈ S, (u + η) :=
    Finset.prod_congr rfl (fun η _ => by simp)
  rw [hP, Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum, CharTwo.add_self_eq_zero]

/-- At most `|S|` points `u ∉ S` satisfy `∑_{η ∈ S} (u + η)⁻¹ = c` whenever `S` is nonempty. -/
theorem card_recip_eq_le {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    {S : Finset E} (hS : S.Nonempty) (c : E) :
    (Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = c)).card ≤ S.card := by
  have hsub : Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = c) ⊆
      Finset.univ.filter (fun u : E => (pfRecipPoly S c).eval u = 0) := by
    intro u hu
    obtain ⟨hnu, heq⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, pfRecipPoly_eval_eq_zero_of_recip_eq S c u hnu heq⟩
  exact (Finset.card_le_card hsub).trans
    (Char2Chowla.Part19a.card_filter_eval_eq_zero_le (pfRecipPoly S c)
      (pfRecipPoly_ne_zero hS c) S.card (pfRecipPoly_natDegree_le S c))

/-- Quadratic-in-`W` + partial-fraction root count: at most `2 * |S|` values `u ∉ S` solve
`rt2 ((s₀ / D²) R̃(u)) + (s₀² / D²) R̃(u) = w`. -/
theorem card_beta_eq_le {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    {S : Finset E} (hS : S.Nonempty) (D s₀ w : E) (hD : D ≠ 0) (hs : s₀ ≠ 0) :
    (Finset.univ.filter (fun u : E =>
      u ∉ S ∧
      Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) +
        s₀ ^ 2 / D ^ 2 * (∑ η ∈ S, (u + η)⁻¹) = w)).card ≤ 2 * S.card := by
  set F := Finset.univ.filter (fun u : E =>
    u ∉ S ∧
    Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) +
      s₀ ^ 2 / D ^ 2 * (∑ η ∈ S, (u + η)⁻¹) = w)
  let U : E → E := fun u => Char2Chowla.Part19a.rt2 (∑ η ∈ S, (u + η)⁻¹)
  set c₂ : E := s₀ ^ 2 / D ^ 2
  set c₁ : E := Char2Chowla.Part19a.rt2 (s₀ / D ^ 2)
  have hc₂ : c₂ ≠ 0 := div_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hD)
  set Q : E[X] := Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C w
  have hQdeg : Q.natDegree = 2 := by
    have hlt : (Polynomial.C c₁ * Polynomial.X + Polynomial.C w).natDegree < 2 := by
      calc (Polynomial.C c₁ * Polynomial.X + Polynomial.C w).natDegree
          ≤ max (Polynomial.C c₁ * Polynomial.X).natDegree (Polynomial.C w).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (le_trans Polynomial.natDegree_mul_le (by simp)) (by simp)
        _ < 2 := by decide
    have hlead : (Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul hc₂, Polynomial.natDegree_X_pow]
    rw [show Q = Polynomial.C c₂ * Polynomial.X ^ 2 + (Polynomial.C c₁ * Polynomial.X + Polynomial.C w) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hQ0 : Q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hQdeg; omega
  set T := Finset.univ.filter (fun W : E => Q.eval W = 0)
  have hTcard : T.card ≤ 2 :=
    Char2Chowla.Part19a.card_filter_eval_eq_zero_le Q hQ0 2 (le_of_eq hQdeg)
  have hmaps : ∀ u ∈ F, U u ∈ T := by
    intro u hu
    obtain ⟨_, hβ⟩ := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    have hU2 : (U u) ^ 2 = ∑ η ∈ S, (u + η)⁻¹ := Char2Chowla.Part19a.rt2_sq _
    have hrt : Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) = c₁ * U u :=
      Char2Chowla.Part19a.rt2_mul _ _
    rw [hU2, ← hrt]
    change c₂ * (∑ η ∈ S, (u + η)⁻¹) +
      Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) + w = 0
    rw [add_comm (c₂ * _), hβ, CharTwo.add_self_eq_zero]
  have hfib : ∀ W ∈ T, (F.filter (fun u => U u = W)).card ≤ S.card := by
    intro W _
    have hsub : F.filter (fun u => U u = W) ⊆
        Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = W ^ 2) := by
      intro u hu
      have hm := Finset.mem_filter.mp hu
      have hnu : u ∉ S := (Finset.mem_filter.mp hm.1).2.1
      have hsq : (∑ η ∈ S, (u + η)⁻¹) = W ^ 2 := by
        rw [← hm.2]; exact (Char2Chowla.Part19a.rt2_sq _).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hnu, hsq⟩
    exact (Finset.card_le_card hsub).trans (card_recip_eq_le hS (W ^ 2))
  calc F.card ≤ T.card * S.card :=
        Char2Chowla.Part19a.card_le_mul_of_fiber_bound F T U S.card hmaps hfib
    _ ≤ 2 * S.card := Nat.mul_le_mul_right S.card hTcard

/-! ## §3. Generalized `(k+1)`-Step Frobenius-Norm Local Walsh Bound (`lem:gen-kplus1-walsh`) -/

/-- Abstract multi-pole local character with per-pole `b`-offsets `sMap`. -/
noncomputable def chiAbstractWithOffset {E : Type*} [Field E] [CharP E 2] [Fintype E]
    [DecidableEq E] (trE : E →+ ZMod 2) (D σ : E) (S : Finset E) (sMap : E → E)
    (x : E × E) : ℤ :=
  let u := x.1 + σ ^ 2 * x.2
  if u ∈ S then 0
  else Char2Chowla.Part2.signZ2
    (trE (∑ η ∈ S, (x.2 + sMap η + σ * D) ^ 3 / (D ^ 2 * (u + η))))

/-- Abstract multi-pole local character (zero `b`-offset form). -/
noncomputable def chiAbstract {E : Type*} [Field E] [CharP E 2] [Fintype E]
    [DecidableEq E] (trE : E →+ ZMod 2) (D σ : E) (S : Finset E) (x : E × E) : ℤ :=
  chiAbstractWithOffset trE D σ S (fun _ => 0) x

/-- 2D Walsh transform on `E × E` with respect to `trE`. -/
noncomputable def walsh2 {E : Type*} [Field E] [Fintype E]
    (trE : E →+ ZMod 2) (f : E × E → ℤ) (ζ : E × E) : ℤ :=
  ∑ x : E × E, f x * Char2Chowla.Part2.signZ2 (trE (ζ.1 * x.1 + ζ.2 * x.2))

private theorem sum_signZ2_tr_mul_eq_zero {E : Type*} [Field E] [Fintype E]
    (trE : E →+ ZMod 2) (htr : ∃ z, trE z ≠ 0) {c : E} (hc : c ≠ 0) :
    (∑ y : E, Char2Chowla.Part2.signZ2 (trE (c * y))) = 0 := by
  obtain ⟨z, hz⟩ := htr
  have h1 : trE z = 1 :=
    ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (trE z)).resolve_left hz
  set y₀ : E := c⁻¹ * z
  have hcy₀ : trE (c * y₀) = 1 := by
    dsimp only [y₀]; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, h1]
  set S := ∑ y : E, Char2Chowla.Part2.signZ2 (trE (c * y))
  have hshift : S = -S := by
    have hre : S = ∑ y : E, Char2Chowla.Part2.signZ2 (trE (c * (y + y₀))) :=
      (Fintype.sum_equiv (Equiv.addRight y₀) _ _ (fun _ => rfl)).symm
    calc S = ∑ y : E, Char2Chowla.Part2.signZ2 (trE (c * (y + y₀))) := hre
      _ = ∑ y : E, -(Char2Chowla.Part2.signZ2 (trE (c * y))) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [mul_add, map_add, hcy₀, Char2Chowla.Part2.signZ2_add]
          change Char2Chowla.Part2.signZ2 _ * (-1 : ℤ) = _; ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  omega

private def castBits {α β : Type*} (f : α → β) (ds : List α)
    (ε : Fin ds.length → Bool) : Fin (ds.map f).length → Bool :=
  fun i => ε (i.cast (List.length_map f))

private theorem bitShiftSum_coord {E : Type*} [Field E] [CharP E 2]
    (σ : E) (ds : List (E × E)) (ε : Fin ds.length → Bool) :
    (bitShiftSum ds ε).1 + σ ^ 2 * (bitShiftSum ds ε).2 =
      bitShiftSum (ds.map (fun d => d.1 + σ ^ 2 * d.2))
        (castBits (fun d => d.1 + σ ^ 2 * d.2) ds ε) := by
  unfold bitShiftSum castBits
  have h1 : (∑ i : Fin ds.length, if ε i then ds[i] else (0 : E × E)).1 =
      ∑ i : Fin ds.length, if ε i then ds[i].1 else 0 := by
    rw [Prod.fst_sum]; refine Finset.sum_congr rfl (fun i _ => by cases ε i <;> simp)
  have h2' : (∑ i : Fin ds.length, if ε i then ds[i] else (0 : E × E)).2 =
      ∑ i : Fin ds.length, if ε i then ds[i].2 else 0 := by
    rw [Prod.snd_sum]; refine Finset.sum_congr rfl (fun i _ => by cases ε i <;> simp)
  rw [h1, h2', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun i _ => ⟨i.1, by simp [i.2]⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun b _ => ⟨⟨b.1, by have := b.2; simp at this; exact this⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by cases hε : ε i <;> simp [hε])

private theorem gXY_phase_collapse {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z)
    (D σ : E) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E)
    (hku : δk.1 + σ ^ 2 * δk.2 = 0)
    (u : E) (hgood : ∀ ε : Fin (ds.map (fun d => d.1 + σ ^ 2 * d.2)).length → Bool,
      u + bitShiftSum (ds.map (fun d => d.1 + σ ^ 2 * d.2)) ε ∉ S) :
    let du := ds.map (fun d => d.1 + σ ^ 2 * d.2)
    let Sk := iterSymmDiff du S
    let s₀ := δk.2
    let βu := Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) +
      s₀ ^ 2 / D ^ 2 * (∑ η ∈ Sk, (u + η)⁻¹)
    ∃ c_u : ZMod 2, ∀ y : E,
      deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)
        (u + σ ^ 2 * (y + σ * D), y + σ * D) =
        Char2Chowla.Part2.signZ2 (trE (βu * y) + c_u) := by
  have h2 : (2 : E) = 0 := Char2Chowla.Part22a1.two_eq_zero_E
  intro du Sk s₀ βu
  let bShift : (Fin ds.length → Bool) → E := fun ε => (bitShiftSum ds ε).2
  let cB : (Fin ds.length → Bool) → (Fin du.length → Bool) :=
    castBits (fun d => d.1 + σ ^ 2 * d.2) ds
  let c_u : ZMod 2 := ∑ ε : Fin ds.length → Bool,
    trE (∑ η ∈ S,
      (s₀ * (bShift ε + sMap η) ^ 2 + s₀ ^ 2 * (bShift ε + sMap η) + s₀ ^ 3) /
        (D ^ 2 * (u + bitShiftSum du (cB ε) + η)))
  refine ⟨c_u, fun y => ?_⟩
  set p : E × E := (u + σ ^ 2 * (y + σ * D), y + σ * D)
  have hp_u : p.1 + σ ^ 2 * p.2 = u := by
    dsimp only [p]; linear_combination (σ ^ 2 * (y + σ * D)) * h2
  have hp_y : p.2 + σ * D = y := by
    dsimp only [p]; linear_combination (σ * D) * h2
  rw [deltaList_append, deltaList_cons, deltaList_nil]
  unfold deltaOne
  rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits, ← Finset.prod_mul_distrib]
  have hpair : ∀ ε : Fin ds.length → Bool,
      chiAbstractWithOffset trE D σ S sMap (p + bitShiftSum ds ε) *
        chiAbstractWithOffset trE D σ S sMap (p + δk + bitShiftSum ds ε) =
      Char2Chowla.Part2.signZ2
        (trE ((s₀ * y ^ 2 + s₀ ^ 2 * y) * (∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹)) +
          trE (∑ η ∈ S,
            (s₀ * (bShift ε + sMap η) ^ 2 + s₀ ^ 2 * (bShift ε + sMap η) + s₀ ^ 3) /
              (D ^ 2 * (u + bitShiftSum du (cB ε) + η)))) := by
    intro ε
    have hsc : (bitShiftSum ds ε).1 + σ ^ 2 * (bitShiftSum ds ε).2 = bitShiftSum du (cB ε) :=
      bitShiftSum_coord σ ds ε
    have hu1 : (p + bitShiftSum ds ε).1 + σ ^ 2 * (p + bitShiftSum ds ε).2 = u + bitShiftSum du (cB ε) := by
      simp only [Prod.fst_add, Prod.snd_add]; linear_combination hp_u + hsc
    have hu2 : (p + δk + bitShiftSum ds ε).1 + σ ^ 2 * (p + δk + bitShiftSum ds ε).2 =
        u + bitShiftSum du (cB ε) := by
      simp only [Prod.fst_add, Prod.snd_add]; linear_combination hp_u + hku + hsc
    have hy1 : (p + bitShiftSum ds ε).2 + σ * D = y + bShift ε := by
      simp only [Prod.snd_add]; linear_combination hp_y
    have hy2 : (p + δk + bitShiftSum ds ε).2 + σ * D = y + s₀ + bShift ε := by
      simp only [Prod.snd_add]; linear_combination hp_y
    unfold chiAbstractWithOffset; dsimp only
    rw [hu1, hu2, ite_eq_right (hgood (cB ε)), ite_eq_right (hgood (cB ε)), ← Char2Chowla.Part2.signZ2_add]
    congr 1; rw [← map_add, ← map_add]; congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun η _ => ?_)
    have hb1 : (p + bitShiftSum ds ε).2 + sMap η + σ * D = y + (bShift ε + sMap η) := by
      linear_combination hy1
    have hb2 : (p + δk + bitShiftSum ds ε).2 + sMap η + σ * D = y + s₀ + (bShift ε + sMap η) := by
      linear_combination hy2
    rw [hb1, hb2]
    set c := bShift ε + sMap η
    have hcub : (y + c) ^ 3 + (y + s₀ + c) ^ 3 =
        (s₀ * y ^ 2 + s₀ ^ 2 * y) + (s₀ * c ^ 2 + s₀ ^ 2 * c + s₀ ^ 3) := by
      linear_combination ((y + c) ^ 3 + s₀ * (y ^ 2 + c ^ 2) + s₀ ^ 2 * (y + c) + 3 * s₀ * y * c) * h2
    calc (y + c) ^ 3 / (D ^ 2 * (u + bitShiftSum du (cB ε) + η)) +
          (y + s₀ + c) ^ 3 / (D ^ 2 * (u + bitShiftSum du (cB ε) + η))
        = ((y + c) ^ 3 + (y + s₀ + c) ^ 3) / (D ^ 2 * (u + bitShiftSum du (cB ε) + η)) := by ring
      _ = _ := by rw [hcub]; ring
  simp_rw [hpair, Char2Chowla.Part17f.prod_signZ2, Finset.sum_add_distrib]
  congr 1; dsimp only [c_u]; congr 1; rw [← map_sum]
  have hsum_inv : (∑ ε : Fin ds.length → Bool,
      (s₀ * y ^ 2 + s₀ ^ 2 * y) * ∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹) =
      (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) * y ^ 2 +
        (s₀ ^ 2 / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) * y := by
    rw [← Finset.mul_sum]
    have hDinv : ∀ ε : Fin ds.length → Bool,
        (∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹) =
          (D ^ 2)⁻¹ * ∑ η ∈ S, (u + (η + bitShiftSum du (cB ε)))⁻¹ := fun ε => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun η _ => by rw [mul_inv]; congr 2; ring)
    simp_rw [hDinv, ← Finset.mul_sum]
    have hbij : (∑ ε : Fin ds.length → Bool, ∑ η ∈ S, (u + (η + bitShiftSum du (cB ε)))⁻¹) =
        ∑ ε : Fin du.length → Bool, ∑ η ∈ S, (u + (η + bitShiftSum du ε))⁻¹ := by
      refine Finset.sum_bij (fun ε _ => cB ε) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => funext (fun i => by
          have := congrFun h (i.cast (List.length_map _).symm)
          simpa [cB, castBits] using this))
        (fun b _ => ⟨fun i => b (i.cast (List.length_map _).symm), Finset.mem_univ _,
          funext (fun i => by simp [cB, castBits])⟩)
        (fun _ _ => rfl)
    rw [hbij, sum_bits_eq_sum_iterSymmDiff du S (fun z => (u + z)⁻¹)]
    dsimp only [Sk]; ring
  rw [hsum_inv, map_add, Char2Chowla.Part19a.tr_mul_sq trE htr_sq, ← map_add, ← add_mul]

/-- **Lemma 1.2 (general offset form, `lem:gen-kplus1-walsh`)**:
Under `δk.1 + σ² δk.2 = 0`, `δk.2 ≠ 0`, and `S^{(k)} ≠ ∅`, completely elementarily (`α = 1`, zero Weil):
`|walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ| ≤ 2 * |S^{(k)}| * |E|`. -/
theorem lem_gen_kplus1_walsh_general {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (htr : ∃ z, trE z ≠ 0)
    (D σ : E) (hD : D ≠ 0) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E)
    (hku : δk.1 + σ ^ 2 * δk.2 = 0) (hks : δk.2 ≠ 0)
    (hne : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).Nonempty)
    (ζ : E × E) :
    |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ| ≤
      2 * ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) *
        (Fintype.card E : ℤ) := by
  have h2 : (2 : E) = 0 := Char2Chowla.Part22a1.two_eq_zero_E
  set du : List E := ds.map (fun d => d.1 + σ ^ 2 * d.2)
  set Sk : Finset E := iterSymmDiff du S
  set s₀ : E := δk.2
  set w : E := ζ.1 * σ ^ 2 + ζ.2
  let e : (E × E) ≃ (E × E) :=
    { toFun := fun p => (p.1 + σ ^ 2 * p.2, p.2 + σ * D)
      invFun := fun q => (q.1 + σ ^ 2 * (q.2 + σ * D), q.2 + σ * D)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by linear_combination (σ ^ 2 * b + σ ^ 2 * (σ * D)) * h2)
        (by linear_combination (σ * D) * h2)
      right_inv := fun ⟨u, y⟩ => Prod.ext
        (by linear_combination (σ ^ 2 * (y + σ * D)) * h2)
        (by linear_combination (σ * D) * h2) }
  let gXY : E → E → ℤ := fun u y =>
    deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap) (e.symm (u, y))
  have hwalsh_eq : |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ| =
      |∑ u : E, ∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))| := by
    have hsum : walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ =
        Char2Chowla.Part2.signZ2 (trE (w * (σ * D))) *
          ∑ u : E, ∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y)) := by
      unfold walsh2
      rw [← Fintype.sum_prod_type', Finset.mul_sum]
      refine Fintype.sum_equiv e _ _ (fun ⟨a, b⟩ => ?_)
      dsimp only [gXY]
      change _ = Char2Chowla.Part2.signZ2 (trE (w * (σ * D))) *
        (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap) (e.symm (e (a, b))) *
          Char2Chowla.Part2.signZ2 (trE (ζ.1 * (a + σ ^ 2 * b) + w * (b + σ * D))))
      rw [e.symm_apply_apply]
      have hlin : ζ.1 * a + ζ.2 * b =
          w * (σ * D) + (ζ.1 * (a + σ ^ 2 * b) + w * (b + σ * D)) := by
        dsimp only [w]; linear_combination -(ζ.1 * σ ^ 2 * b + (ζ.1 * σ ^ 2 + ζ.2) * (σ * D)) * h2
      rw [hlin, map_add, Char2Chowla.Part2.signZ2_add]; ring
    rw [hsum, abs_mul, Char2Chowla.Part2.abs_signZ2, one_mul]
  rw [hwalsh_eq]
  let β : E → E := fun u =>
    Char2Chowla.Part19a.rt2 (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) +
      s₀ ^ 2 / D ^ 2 * (∑ η ∈ Sk, (u + η)⁻¹)
  set Fsurv : Finset E := Finset.univ.filter (fun u : E => u ∉ Sk ∧ β u = w)
  have hcardF : Fsurv.card ≤ 2 * Sk.card := card_beta_eq_le hne D s₀ w hD hks
  have hinner : ∀ u : E,
      |∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))| ≤
        if u ∈ Fsurv then (Fintype.card E : ℤ) else 0 := by
    intro u
    by_cases hgood : ∀ ε : Fin du.length → Bool, u + bitShiftSum du ε ∉ S
    · have hu_not_Sk : u ∉ Sk := fun huSk => by
        obtain ⟨ε, η₀, hη₀, heq⟩ := mem_iterSymmDiff_subset_shifts du S huSk
        exact hgood ε (by rw [heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]; exact hη₀)
      obtain ⟨c_u, hc_u⟩ := gXY_phase_collapse trE htr_sq D σ S sMap ds δk hku u hgood
      by_cases hβ : β u = w
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_not_Sk, hβ⟩)]
        calc |∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))|
            ≤ ∑ y : E, |gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : E, (1 : ℤ) := Finset.sum_le_sum (fun y _ => by
              rw [show gXY u y = Char2Chowla.Part2.signZ2 (trE (β u * y) + c_u) from hc_u y,
                abs_mul, Char2Chowla.Part2.abs_signZ2, Char2Chowla.Part2.abs_signZ2, mul_one])
          _ = (Fintype.card E : ℤ) := by simp
      · rw [ite_eq_right (fun hm => hβ (Finset.mem_filter.mp hm).2.2)]
        have hzero : (∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))) = 0 := by
          have hrew : ∀ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y)) =
              Char2Chowla.Part2.signZ2 (c_u + trE (ζ.1 * u)) *
                Char2Chowla.Part2.signZ2 (trE ((β u + w) * y)) := fun y => by
            have hgy : gXY u y = Char2Chowla.Part2.signZ2 (trE (β u * y) + c_u) := hc_u y
            have hlin1 : trE (ζ.1 * u + w * y) = trE (ζ.1 * u) + trE (w * y) := map_add _ _ _
            have hlin2 : trE ((β u + w) * y) = trE (β u * y) + trE (w * y) := by rw [add_mul, map_add]
            rw [hgy, ← Char2Chowla.Part2.signZ2_add, ← Char2Chowla.Part2.signZ2_add, hlin1, hlin2]
            congr 1; ring
          simp_rw [hrew, ← Finset.mul_sum]
          rw [sum_signZ2_tr_mul_eq_zero trE htr
            (fun h0 => hβ ((Char2Chowla.Part17b.add_eq_zero_iff_eq _ _).mp h0)), mul_zero]
        rw [hzero, abs_zero]
    · push Not at hgood; obtain ⟨ε₀, hε₀⟩ := hgood
      let ε₁ : Fin ds.length → Bool := fun i => ε₀ (i.cast (by simp [du]))
      have hcB_eq : castBits (fun d => d.1 + σ ^ 2 * d.2) ds ε₁ = ε₀ :=
        funext (fun i => by simp [castBits, ε₁])
      have hg0 : ∀ y : E, gXY u y = 0 := fun y => by
        dsimp only [gXY]
        rw [deltaList_append, deltaList_cons, deltaList_nil]; unfold deltaOne
        rw [deltaList_eq_prod_bits]
        have h1 : (∏ ε : Fin ds.length → Bool,
            chiAbstractWithOffset trE D σ S sMap (e.symm (u, y) + bitShiftSum ds ε)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ ε₁) ?_
          unfold chiAbstractWithOffset; dsimp only
          have hcoord : (e.symm (u, y) + bitShiftSum ds ε₁).1 +
              σ ^ 2 * (e.symm (u, y) + bitShiftSum ds ε₁).2 = u + bitShiftSum du ε₀ := by
            have he0 : (e.symm (u, y)).1 + σ ^ 2 * (e.symm (u, y)).2 = u :=
              congrArg Prod.fst (e.apply_symm_apply (u, y))
            have hsc : (bitShiftSum ds ε₁).1 + σ ^ 2 * (bitShiftSum ds ε₁).2 = bitShiftSum du ε₀ := by
              have := bitShiftSum_coord σ ds ε₁; rwa [hcB_eq] at this
            simp only [Prod.fst_add, Prod.snd_add]; linear_combination he0 + hsc
          rw [hcoord, ite_eq_left hε₀]
        rw [h1, zero_mul]
      simp_rw [hg0, zero_mul, Finset.sum_const_zero, abs_zero]; split_ifs <;> positivity
  calc |∑ u : E, ∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))|
      ≤ ∑ u : E, |∑ y : E, gXY u y * Char2Chowla.Part2.signZ2 (trE (ζ.1 * u + w * y))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : E, if u ∈ Fsurv then (Fintype.card E : ℤ) else 0 := Finset.sum_le_sum (fun u _ => hinner u)
    _ = (Fsurv.card : ℤ) * (Fintype.card E : ℤ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Sk.card : ℤ)) * (Fintype.card E : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (Nat.cast_nonneg _)
    _ = 2 * (Sk.card : ℤ) * (Fintype.card E : ℤ) := by ring

/-- **Lemma 1.2 (zero-offset form, `lem_gen_kplus1_walsh`)**:
`|walsh2 trE (deltaList (ds ++ [δk]) (chiAbstract trE D σ S)) ζ| ≤ 2 * |S^{(k)}| * |E|`. -/
theorem lem_gen_kplus1_walsh {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (htr : ∃ z, trE z ≠ 0)
    (D σ : E) (hD : D ≠ 0) (S : Finset E) (ds : List (E × E)) (δk : E × E)
    (hku : δk.1 + σ ^ 2 * δk.2 = 0) (hks : δk.2 ≠ 0)
    (hne : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).Nonempty)
    (ζ : E × E) :
    |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstract trE D σ S)) ζ| ≤
      2 * ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) *
        (Fintype.card E : ℤ) :=
  lem_gen_kplus1_walsh_general trE htr_sq htr D σ hD S (fun _ => 0) ds δk hku hks hne ζ

/-- Corollary: `|walsh2 ...| ≤ 2^{k+1} * |S| * |E|`. -/
theorem lem_gen_kplus1_walsh_cor {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (htr : ∃ z, trE z ≠ 0)
    (D σ : E) (hD : D ≠ 0) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E)
    (hku : δk.1 + σ ^ 2 * δk.2 = 0) (hks : δk.2 ≠ 0)
    (hne : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).Nonempty)
    (ζ : E × E) :
    |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ| ≤
      2 ^ (ds.length + 1) * (S.card : ℤ) * (Fintype.card E : ℤ) := by
  have h1 := lem_gen_kplus1_walsh_general trE htr_sq htr D σ hD S sMap ds δk hku hks hne ζ
  have h2 : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card ≤ 2 ^ ds.length * S.card := by
    have := card_iterSymmDiff_le (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S
    simpa using this
  have h2z : ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) ≤
      2 ^ ds.length * (S.card : ℤ) := by exact_mod_cast h2
  calc |walsh2 trE (deltaList (ds ++ [δk]) (chiAbstractWithOffset trE D σ S sMap)) ζ|
      ≤ 2 * ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) *
          (Fintype.card E : ℤ) := h1
    _ ≤ 2 * (2 ^ ds.length * (S.card : ℤ)) * (Fintype.card E : ℤ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2z (by norm_num)) (Nat.cast_nonneg _)
    _ = 2 ^ (ds.length + 1) * (S.card : ℤ) * (Fintype.card E : ℤ) := by rw [pow_succ]; ring

/-! ## §4. Polynomial-Ring Lift to `Part17e.localWalsh` -/

private theorem chiMultiP_eq_chiAbstract
    {P M : (ZMod 2)[X]} {U : Finset (ZMod 2)[X]}
    (hP : P.Monic) (hIrr : Irreducible P)
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    ∃ sMap : AdjoinRoot P → AdjoinRoot P,
      (poleSet P U).card = U.card ∧
      ∀ x : (ZMod 2)[X] × (ZMod 2)[X],
        chiMultiP M U P x =
          chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap (AdjoinRoot.mk P x.1, AdjoinRoot.mk P x.2) := by
  let sMap : AdjoinRoot P → AdjoinRoot P := fun η =>
    if h : ∃ v ∈ U, Char2Chowla.Part17b.etaLocal P v = η then
      AdjoinRoot.mk P (Char2Chowla.Part5.split1 (Classical.choose h))
    else 0
  have heta_inj : Set.InjOn (fun v => Char2Chowla.Part17b.etaLocal P v) (U : Set (ZMod 2)[X]) := by
    intro v₁ hv₁ v₂ hv₂ heq
    by_contra hne'
    have h0 : Char2Chowla.Part17b.etaLocal P v₁ + Char2Chowla.Part17b.etaLocal P v₂ = 0 := by
      dsimp only at heq; rw [heq, CharTwo.add_self_eq_zero]
    have hpc : poleCoord P (splitPair (v₁ + v₂)) = 0 := by
      rw [splitPair_add, poleCoord_add]; exact h0
    have hdvd := (poleCoord_eq_zero_iff P _).mp hpc
    rw [frobNormMap_splitPair] at hdvd
    exact hUinj v₁ hv₁ v₂ hv₂ hne' hdvd
  have hsMap_spec : ∀ v ∈ U, sMap (Char2Chowla.Part17b.etaLocal P v) =
      AdjoinRoot.mk P (Char2Chowla.Part5.split1 v) := by
    intro v hv
    have hex : ∃ w ∈ U, Char2Chowla.Part17b.etaLocal P w = Char2Chowla.Part17b.etaLocal P v :=
      ⟨v, hv, rfl⟩
    unfold sMap; rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [heta_inj hspec.1 hv hspec.2]
  refine ⟨sMap, Finset.card_image_of_injOn heta_inj, fun x => ?_⟩
  unfold chiMultiP; rw [dite_eq_left hIrr]
  have haux : @chiMultiPaux P M U (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero) ⟨hIrr⟩
      (Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr)
      (Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)) x =
      chiMultiPaux P M U hP x := by
    unfold chiMultiPaux poleCoord poleSet Char2Chowla.Part17c.localPhiSimple
      Char2Chowla.Part17b.sigmaRoot Char2Chowla.Part17b.etaLocal
    have hsub : ∀ (a b : Fintype (AdjoinRoot P)), a = b := fun a b => Subsingleton.elim a b
    cases hsub (Char2Chowla.Part17b.fintypeAdjoinRoot P (Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero)) ‹_›
    rfl
  rw [haux]; unfold chiMultiPaux chiAbstractWithOffset poleCoord; dsimp only
  split_ifs with hc
  · rfl
  · congr 1
    unfold Char2Chowla.Part17c.localPhiSimple
    rw [← map_sum (Char2Chowla.Part17b.trE P hP)]; congr 1
    unfold poleSet; rw [Finset.sum_image (fun a ha b hb h => heta_inj ha hb h)]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [hsMap_spec v hv]; unfold Char2Chowla.Part17b.etaLocal
    simp only [map_add]; congr 1; congr 1; ring

/-- Polynomial-ring lift of Lemma 1.2 to `Part17e.localWalsh` at any good simple prime `P ∥ M`
on which the pole shifts `u ∈ U` are pairwise distinct modulo `P`. -/
theorem abs_localWalsh_deltaList_chiMultiP_le
    {P M : (ZMod 2)[X]} {U : Finset (ZMod 2)[X]}
    (hP : P.Monic) (hIrr : Irreducible P) (hP1 : P ∣ M) (hP2 : ¬ (P ^ 2 ∣ M))
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    (ds : List ((ZMod 2)[X] × (ZMod 2)[X])) (δk : (ZMod 2)[X] × (ZMod 2)[X])
    (hku : P ∣ frobNormMap δk) (hks : ¬ (P ∣ δk.2))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hne : (iterSymmDiff (ds.map (poleCoord P)) (poleSet P U)).Nonempty)
    (u t : (ZMod 2)[X]) :
    |Char2Chowla.Part17e.localWalsh P
      (fun _ a b => deltaList (ds ++ [δk]) (chiMultiP M U P) (a, b)) u t| ≤
      2 ^ (ds.length + 1) * (U.card : ℤ) * (2 : ℤ) ^ P.natDegree := by
  have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  obtain ⟨ι, hι⟩ := Char2Chowla.Part17g.exists_inv_derivative hP h1 hIrr
  rw [Char2Chowla.Part17g.localWalsh_eq_walshAdjoin hP h1
    (fun _ a b => deltaList (ds ++ [δk]) (chiMultiP M U P) (a, b)) hι u t]
  set p₁ : AdjoinRoot P := AdjoinRoot.mk P (ι * u)
  set p₂ : AdjoinRoot P := AdjoinRoot.mk P (ι * t)
  obtain ⟨sMap, hcardU, hchi_eq⟩ := chiMultiP_eq_chiAbstract (M := M) hP hIrr hUinj
  let mkPair : ((ZMod 2)[X] × (ZMod 2)[X]) → (AdjoinRoot P × AdjoinRoot P) :=
    fun x => (AdjoinRoot.mk P x.1, AdjoinRoot.mk P x.2)
  have hmk_add : ∀ x y, mkPair (x + y) = mkPair x + mkPair y := fun x y =>
    Prod.ext (map_add _ _ _) (map_add _ _ _)
  have hdelta_eq : ∀ (l : List ((ZMod 2)[X] × (ZMod 2)[X])) (x : (ZMod 2)[X] × (ZMod 2)[X]),
      deltaList l (chiMultiP M U P) x =
        deltaList (l.map mkPair)
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap) (mkPair x) := by
    intro l
    have hgen : ∀ (f : ((ZMod 2)[X] × (ZMod 2)[X]) → ℤ)
        (g : (AdjoinRoot P × AdjoinRoot P) → ℤ),
        (∀ y, f y = g (mkPair y)) →
        ∀ y, deltaList l f y = deltaList (l.map mkPair) g (mkPair y) := by
      induction l with
      | nil => intro f g hfg y; exact hfg y
      | cons d l' ih =>
        intro f g hfg y
        simp only [List.map_cons, deltaList_cons]
        exact ih (deltaOne d f) (deltaOne (mkPair d) g)
          (fun z => by unfold deltaOne; rw [hfg z, hfg (z + d), hmk_add]) y
    exact hgen (chiMultiP M U P) _ hchi_eq
  have hbridge : Char2Chowla.Part17g.walshAdjoin P hP
      (fun _ a b => deltaList (ds ++ [δk]) (chiMultiP M U P) (a, b)) p₁ p₂ =
      walsh2 (Char2Chowla.Part17b.trE P hP)
        (deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap)) (p₁, p₂) := by
    unfold Char2Chowla.Part17g.walshAdjoin walsh2
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    have hpt : ∀ (a b : Polynomial.degreeLT (ZMod 2) P.natDegree),
        deltaList (ds ++ [δk]) (chiMultiP M U P) (a.1, b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) =
        deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap) (AdjoinRoot.mk P a.1, AdjoinRoot.mk P b.1) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) := fun a b => by
      congr 1; simpa [mkPair] using hdelta_eq (ds ++ [δk]) (a.1, b.1)
    simp_rw [hpt]
    have hinner : ∀ a : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (∑ b : Polynomial.degreeLT (ZMod 2) P.natDegree,
          deltaList (ds.map mkPair ++ [mkPair δk])
            (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
              (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
              (poleSet P U) sMap) (AdjoinRoot.mk P a.1, AdjoinRoot.mk P b.1) *
            Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
              (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1))) =
        ∑ b : AdjoinRoot P,
          deltaList (ds.map mkPair ++ [mkPair δk])
            (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
              (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
              (poleSet P U) sMap) (AdjoinRoot.mk P a.1, b) *
            Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
              (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)) := fun a =>
      Char2Chowla.Part17c.sum_degreeLT_adjoinRoot P hP h1 (fun b =>
        deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap) (AdjoinRoot.mk P a.1, b) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP
            (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)))
    simp_rw [hinner]
    exact Char2Chowla.Part17c.sum_degreeLT_adjoinRoot P hP h1 (fun a =>
      ∑ b : AdjoinRoot P,
        deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffset (Char2Chowla.Part17b.trE P hP)
            (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P)
            (poleSet P U) sMap) (a, b) *
          Char2Chowla.Part2.signZ2 (Char2Chowla.Part17b.trE P hP (p₁ * a + p₂ * b)))
  rw [hbridge]
  have hD : Char2Chowla.Part17b.dLocal P M ≠ 0 := Char2Chowla.Part17b.dLocal_ne_zero P M hP1 hP2
  have hku' : (mkPair δk).1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * (mkPair δk).2 = 0 :=
    (poleCoord_eq_zero_iff P δk).mpr hku
  have hks' : (mkPair δk).2 ≠ 0 := fun h0 => hks (AdjoinRoot.mk_eq_zero.mp h0)
  have hmap_eq : (ds.map mkPair).map (fun d => d.1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * d.2) =
      ds.map (poleCoord P) := by rw [List.map_map]; rfl
  have hne' : (iterSymmDiff ((ds.map mkPair).map
      (fun d => d.1 + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * d.2)) (poleSet P U)).Nonempty := by
    rwa [hmap_eq]
  have hbound := lem_gen_kplus1_walsh_cor (Char2Chowla.Part17b.trE P hP)
    (Char2Chowla.Part17b.trE_sq hP h1) (Char2Chowla.Part17b.trE_ne_zero hP h1 hIrr)
    (Char2Chowla.Part17b.dLocal P M) (Char2Chowla.Part17b.sigmaRoot P) hD
    (poleSet P U) sMap (ds.map mkPair) (mkPair δk) hku' hks' hne' (p₁, p₂)
  rw [List.length_map, Char2Chowla.Part17b.card_adjoinRoot_zmod2 P hP, Nat.cast_pow, Nat.cast_ofNat] at hbound
  rwa [hcardU] at hbound

end Char2Chowla.Part24a2
