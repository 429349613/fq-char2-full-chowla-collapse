/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27a3ALocalPhaseAnd3StepFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27a3B: Generalized `(k+1)`-Step Local Walsh Bound & CRT 2D Fourier Factorization over `K[X]`

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`):
1. Iterated symmetric difference `iterSymmDiff` and additive stabilizer `poleStab` with
   `|iterSymmDiff ds S| ≤ 2^{|ds|} |S|`, `|poleStab S| ≤ |S|`, and empty-collapse witness.
2. Partial-fraction root count and quadratic equation bound over any finite char-2 field `E`.
3. Elementary `(k+1)`-step local Walsh bound (`lem_gen_kplus1_walsh_general_Fq`,
   `lem_gen_kplus1_walsh_cor_Fq`) at `α = 1` (zero Weil!).
4. 2D residue Fourier transform `localWalshK M f u v` over `degreeLT K (M.natDegree)`,
   exact orthogonality & Fourier inversion, CRT pointwise product factorization across
   coprime monic moduli, and injective sub-box Fourier completion (`subBox_fourier_completion_K`).
5. Polynomial-ring lift `abs_localWalshK_deltaList_chiMultiPK_le`:
   `|localWalshK P (deltaList (ds ++ [δk]) (chiMultiPK M U P)) u v| ≤ 2^{|ds|+1} |U| q^{deg P}`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part27a3B

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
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

theorem card_poleStab_le {E : Type*} [AddCommGroup E] [DecidableEq E] [Fintype E]
    {S : Finset E} (hS : S.Nonempty) : (poleStab S).card ≤ S.card := by
  obtain ⟨a, ha⟩ := hS
  refine Finset.card_le_card_of_injOn (fun t => a + t) ?_ ?_
  · intro t ht
    have hsd : symmDiff S (S.image (· + t)) = ∅ := (Finset.mem_filter.mp ht).2
    have heq : S = S.image (· + t) := symmDiff_eq_bot.mp hsd
    have hmem : a + t ∈ S.image (· + t) := Finset.mem_image.mpr ⟨a, ha, rfl⟩
    exact Finset.mem_coe.mpr (heq ▸ hmem)
  · intro _ _ _ _ h; exact add_left_cancel h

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
    · refine ⟨⟨0, by simp⟩, by simpa using hS, ?_⟩
      simp only [poleStab, List.take_zero, iterSymmDiff_nil, List.getElem_cons_zero]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
    · have hne1 : (symmDiff S (S.image (· + d))).Nonempty :=
        Finset.nonempty_iff_ne_empty.mpr h1
      obtain ⟨j, hjne, hjmem⟩ := ih hne1 hemp
      refine ⟨⟨j.1 + 1, by simp [j.2]⟩, by simpa [iterSymmDiff_cons] using hjne,
        by simpa [iterSymmDiff_cons] using hjmem⟩

theorem sum_symmDiff_char2 {E : Type*} [Ring E] [CharP E 2] [DecidableEq E]
    (A B : Finset E) (φ : E → E) :
    (∑ η ∈ A, φ η) + (∑ η ∈ B, φ η) = ∑ η ∈ symmDiff A B, φ η := by
  have hA : ∑ η ∈ A, φ η = (∑ η ∈ A \ B, φ η) + (∑ η ∈ A ∩ B, φ η) := by
    rw [← Finset.sum_union (disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : ∑ η ∈ B, φ η = (∑ η ∈ B \ A, φ η) + (∑ η ∈ B ∩ A, φ η) := by
    rw [← Finset.sum_union (disjoint_sdiff_inter B A), Finset.sdiff_union_inter]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hA, hB, show symmDiff A B = (A \ B) ∪ (B \ A) from rfl,
    Finset.sum_union hdisj, Finset.inter_comm B A]
  have hcancel : (∑ η ∈ A ∩ B, φ η) + (∑ η ∈ A ∩ B, φ η) = 0 := CharTwo.add_self_eq_zero _
  calc ((∑ η ∈ A \ B, φ η) + (∑ η ∈ A ∩ B, φ η)) + ((∑ η ∈ B \ A, φ η) + (∑ η ∈ A ∩ B, φ η))
      = ((∑ η ∈ A \ B, φ η) + (∑ η ∈ B \ A, φ η)) + ((∑ η ∈ A ∩ B, φ η) + (∑ η ∈ A ∩ B, φ η)) := by abel
    _ = (∑ η ∈ A \ B, φ η) + (∑ η ∈ B \ A, φ η) := by rw [hcancel, add_zero]

theorem sum_bits_eq_sum_iterSymmDiff {E : Type*} [Ring E] [CharP E 2] [DecidableEq E]
    (ds : List E) (S : Finset E) (φ : E → E) :
    (∑ ε : Fin ds.length → Bool, ∑ η ∈ S, φ (η + bitShiftSum ds ε)) =
      ∑ η ∈ iterSymmDiff ds S, φ η := by
  induction ds generalizing S with
  | nil => simp [bitShiftSum, iterSymmDiff]
  | cons d ds ih =>
    let e : (Bool × (Fin ds.length → Bool)) ≃ (Fin (d :: ds).length → Bool) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun ε => (ε 0, fun j => ε j.succ)
        left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
        right_inv := fun _ => funext fun i => by refine Fin.cases rfl (fun _ => rfl) i }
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
        rw [Finset.sum_image (fun _ _ _ _ h => add_right_cancel h)]
        exact Finset.sum_congr rfl (fun _ _ => by rw [add_assoc])
      rw [himg, add_comm]
      exact sum_symmDiff_char2 S (S.image (· + d)) (fun η => φ (η + bitShiftSum ds g))
    simp_rw [hstep]; rw [iterSymmDiff_cons]; exact ih _

theorem mem_iterSymmDiff_subset_shifts {E : Type*} [AddCommGroup E] [DecidableEq E]
    (ds : List E) (S : Finset E) {η : E} (hη : η ∈ iterSymmDiff ds S) :
    ∃ (ε : Fin ds.length → Bool) (η₀ : E), η₀ ∈ S ∧ η = η₀ + bitShiftSum ds ε := by
  induction ds generalizing S with
  | nil => exact ⟨Fin.elim0, η, hη, by simp [bitShiftSum]⟩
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

theorem card_filter_eval_eq_zero_le {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (Q : E[X]) (hQ : Q ≠ 0) (d : ℕ) (hd : Q.natDegree ≤ d) :
    (Finset.univ.filter (fun u : E => Q.eval u = 0)).card ≤ d := by
  have hsub : Finset.univ.filter (fun u : E => Q.eval u = 0) ⊆ Q.roots.toFinset := by
    intro u hu
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact (Finset.mem_filter.mp hu).2
  calc (Finset.univ.filter (fun u : E => Q.eval u = 0)).card
      ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le Q.roots
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ d := hd

theorem card_le_mul_of_fiber_bound {α β : Type*} [DecidableEq β]
    (F : Finset α) (T : Finset β) (f : α → β) (C : ℕ)
    (hmaps : ∀ a ∈ F, f a ∈ T) (hfib : ∀ b ∈ T, (F.filter (fun a => f a = b)).card ≤ C) :
    F.card ≤ T.card * C := by
  calc F.card = ∑ b ∈ T, (F.filter (fun a => f a = b)).card :=
        Finset.card_eq_sum_card_fiberwise (fun a ha => hmaps a ha)
    _ ≤ ∑ _b ∈ T, C := Finset.sum_le_sum (fun b hb => hfib b hb)
    _ = T.card * C := by simp

/-- Cleared-denominator polynomial `c · ∏_{η ∈ S} (X + η) + ∑_{η ∈ S} ∏_{η' ≠ η} (X + η')`. -/
noncomputable def pfRecipPoly {E : Type*} [Field E] [DecidableEq E] (S : Finset E) (c : E) : E[X] :=
  Polynomial.C c * (∏ η ∈ S, (Polynomial.X + Polynomial.C η)) +
    ∑ η ∈ S, ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')

theorem pfRecipPoly_natDegree_le {E : Type*} [Field E] [DecidableEq E] (S : Finset E) (c : E) :
    (pfRecipPoly S c).natDegree ≤ S.card := by
  unfold pfRecipPoly
  have hdeg_prod : ∀ T : Finset E, (∏ η ∈ T, (Polynomial.X + Polynomial.C η)).natDegree ≤ T.card := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hlin : (Polynomial.X + Polynomial.C a : E[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      exact Polynomial.natDegree_mul_le.trans (by omega)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le.trans (by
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
    map_sum (Polynomial.evalRingHom η₀) _ S
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, hsum_ev] at heval
  have hprod0 : (∏ η ∈ S, (Polynomial.X + Polynomial.C η).eval η₀) = 0 :=
    Finset.prod_eq_zero hη₀ (by simp [CharTwo.add_self_eq_zero])
  have hsum_single : (∑ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval η₀) =
      ∏ η' ∈ S.erase η₀, (η₀ + η') := by
    rw [Finset.sum_eq_single η₀]
    · rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl (fun _ _ => by simp)
    · intro η _ hne; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hη₀⟩) (by simp [CharTwo.add_self_eq_zero])
    · intro hnot; exact absurd hη₀ hnot
  rw [hprod0, mul_zero, zero_add, hsum_single] at heval
  have hne0 : (∏ η' ∈ S.erase η₀, (η₀ + η')) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun η' hη' h0 =>
      (Finset.mem_erase.mp hη').1 ((add_eq_zero_iff_eq_K (K := E)).mp h0).symm)
  exact hne0 heval

theorem pfRecipPoly_eval_eq_zero_of_recip_eq {E : Type*} [Field E] [CharP E 2] [DecidableEq E]
    (S : Finset E) (c u : E) (hu : u ∉ S) (hsum : (∑ η ∈ S, (u + η)⁻¹) = c) :
    (pfRecipPoly S c).eval u = 0 := by
  unfold pfRecipPoly
  have hsum_ev : (∑ η ∈ S, ∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u =
      ∑ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u :=
    map_sum (Polynomial.evalRingHom u) _ S
  rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, hsum_ev]
  have hne : ∀ η ∈ S, u + η ≠ 0 := fun η hη h0 => hu (((add_eq_zero_iff_eq_K (K := E)).mp h0) ▸ hη)
  have hterm : ∀ η ∈ S, (∏ η' ∈ S.erase η, (Polynomial.X + Polynomial.C η')).eval u =
      (u + η)⁻¹ * ∏ η' ∈ S, (u + η') := fun η hη => by
    rw [Polynomial.eval_prod]
    have hfac := (Finset.mul_prod_erase S (fun η' => u + η') hη).symm
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ (hne η hη), one_mul]
    exact Finset.prod_congr rfl (fun _ _ => by simp)
  have hP : (∏ η ∈ S, (Polynomial.X + Polynomial.C η).eval u) = ∏ η ∈ S, (u + η) :=
    Finset.prod_congr rfl (fun _ _ => by simp)
  rw [hP, Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum, CharTwo.add_self_eq_zero]

theorem card_recip_eq_le {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    {S : Finset E} (hS : S.Nonempty) (c : E) :
    (Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = c)).card ≤ S.card := by
  have hsub : Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = c) ⊆
      Finset.univ.filter (fun u : E => (pfRecipPoly S c).eval u = 0) := by
    intro u hu; obtain ⟨hnu, heq⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, pfRecipPoly_eval_eq_zero_of_recip_eq S c u hnu heq⟩
  exact (Finset.card_le_card hsub).trans
    (card_filter_eval_eq_zero_le (pfRecipPoly S c) (pfRecipPoly_ne_zero hS c) S.card (pfRecipPoly_natDegree_le S c))

theorem sqrtK_mul {E : Type*} [Field E] [Fintype E] [CharP E 2] (a b : E) :
    sqrtK (a * b) = sqrtK a * sqrtK b := by
  apply (frobEquivK (K := E)).injective
  change (sqrtK (a * b)) ^ 2 = (sqrtK a * sqrtK b) ^ 2
  rw [mul_pow, sq_sqrtK, sq_sqrtK, sq_sqrtK]

theorem tr_mul_sq_K {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (a y : E) :
    trE (a * y ^ 2) = trE (sqrtK a * y) := by
  rw [← htr_sq (sqrtK a * y), mul_pow, sq_sqrtK]

theorem card_beta_eq_le {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    {S : Finset E} (hS : S.Nonempty) (D s₀ w : E) (hD : D ≠ 0) (hs : s₀ ≠ 0) :
    (Finset.univ.filter (fun u : E =>
      u ∉ S ∧
      sqrtK (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) +
        s₀ ^ 2 / D ^ 2 * (∑ η ∈ S, (u + η)⁻¹) = w)).card ≤ 2 * S.card := by
  set F := Finset.univ.filter (fun u : E =>
    u ∉ S ∧
    sqrtK (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) + s₀ ^ 2 / D ^ 2 * (∑ η ∈ S, (u + η)⁻¹) = w)
  let U : E → E := fun u => sqrtK (∑ η ∈ S, (u + η)⁻¹)
  set c₂ : E := s₀ ^ 2 / D ^ 2
  set c₁ : E := sqrtK (s₀ / D ^ 2)
  have hc₂ : c₂ ≠ 0 := div_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hD)
  set Q : E[X] := Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + Polynomial.C w
  have hQdeg : Q.natDegree = 2 := by
    have hlt : (Polynomial.C c₁ * Polynomial.X + Polynomial.C w).natDegree < 2 := by
      calc (Polynomial.C c₁ * Polynomial.X + Polynomial.C w).natDegree
          ≤ max (Polynomial.C c₁ * Polynomial.X).natDegree (Polynomial.C w).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ max 1 0 := max_le_max (Polynomial.natDegree_mul_le.trans (by simp)) (by simp)
        _ < 2 := by decide
    have hlead : (Polynomial.C c₂ * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul hc₂, Polynomial.natDegree_X_pow]
    rw [show Q = Polynomial.C c₂ * Polynomial.X ^ 2 + (Polynomial.C c₁ * Polynomial.X + Polynomial.C w) by ring,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hQ0 : Q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hQdeg; omega
  set T := Finset.univ.filter (fun W : E => Q.eval W = 0)
  have hTcard : T.card ≤ 2 := card_filter_eval_eq_zero_le Q hQ0 2 (le_of_eq hQdeg)
  have hmaps : ∀ u ∈ F, U u ∈ T := by
    intro u hu; obtain ⟨_, hβ⟩ := (Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [show (U u) ^ 2 = ∑ η ∈ S, (u + η)⁻¹ from sq_sqrtK _,
      show c₁ * U u = sqrtK (s₀ / D ^ 2 * ∑ η ∈ S, (u + η)⁻¹) from (sqrtK_mul _ _).symm]
    rw [add_comm (c₂ * _), hβ, CharTwo.add_self_eq_zero]
  have hfib : ∀ W ∈ T, (F.filter (fun u => U u = W)).card ≤ S.card := by
    intro W _
    have hsub : F.filter (fun u => U u = W) ⊆
        Finset.univ.filter (fun u : E => u ∉ S ∧ (∑ η ∈ S, (u + η)⁻¹) = W ^ 2) := by
      intro u hu; have hm := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hm.1).2.1,
        by rw [← hm.2]; exact (sq_sqrtK _).symm⟩
    exact (Finset.card_le_card hsub).trans (card_recip_eq_le hS (W ^ 2))
  calc F.card ≤ T.card * S.card := card_le_mul_of_fiber_bound F T U S.card hmaps hfib
    _ ≤ 2 * S.card := Nat.mul_le_mul_right S.card hTcard

/-! ## §3. Generalized `(k+1)`-Step Local Walsh Bound (`α = 1`, Zero Weil) -/

/-- Abstract multi-pole local character with per-pole `b`-offsets `sMap`. -/
noncomputable def chiAbstractWithOffsetK {E : Type*} [Field E] [CharP E 2] [Fintype E]
    [DecidableEq E] (trE : E →+ ZMod 2) (D σ : E) (S : Finset E) (sMap : E → E)
    (x : E × E) : ℤ :=
  let u := x.1 + σ ^ 2 * x.2
  if u ∈ S then 0
  else Part1.signZ2 (trE (∑ η ∈ S, (x.2 + sMap η + σ * D) ^ 3 / (D ^ 2 * (u + η))))

/-- 2D Walsh transform on `E × E` with respect to `trE`. -/
noncomputable def walsh2K {E : Type*} [Field E] [Fintype E]
    (trE : E →+ ZMod 2) (f : E × E → ℤ) (ζ : E × E) : ℤ :=
  ∑ x : E × E, f x * Part1.signZ2 (trE (ζ.1 * x.1 + ζ.2 * x.2))

private theorem sum_signZ2_tr_mul_eq_zero_K {E : Type*} [Field E] [Fintype E]
    (trE : E →+ ZMod 2) (htr : ∃ z, trE z ≠ 0) {c : E} (hc : c ≠ 0) :
    (∑ y : E, Part1.signZ2 (trE (c * y))) = 0 := by
  obtain ⟨z, hz⟩ := htr
  have h1 : trE z = 1 := ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (trE z)).resolve_left hz
  set y₀ : E := c⁻¹ * z
  have hcy₀ : trE (c * y₀) = 1 := by dsimp only [y₀]; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, h1]
  set S := ∑ y : E, Part1.signZ2 (trE (c * y))
  have hshift : S = -S := by
    have hre : S = ∑ y : E, Part1.signZ2 (trE (c * (y + y₀))) :=
      (Fintype.sum_equiv (Equiv.addRight y₀) _ _ (fun _ => rfl)).symm
    calc S = ∑ y : E, Part1.signZ2 (trE (c * (y + y₀))) := hre
      _ = ∑ y : E, -(Part1.signZ2 (trE (c * y))) := by
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [mul_add, map_add, hcy₀, Part1.signZ2_add]
          change Part1.signZ2 _ * (-1 : ℤ) = _; ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  omega

private def castBitsK {α β : Type*} (f : α → β) (ds : List α)
    (ε : Fin ds.length → Bool) : Fin (ds.map f).length → Bool :=
  fun i => ε (i.cast (List.length_map f))

private theorem bitShiftSum_coord_K {E : Type*} [Field E] [CharP E 2]
    (σ : E) (ds : List (E × E)) (ε : Fin ds.length → Bool) :
    (bitShiftSum ds ε).1 + σ ^ 2 * (bitShiftSum ds ε).2 =
      bitShiftSum (ds.map (fun d => d.1 + σ ^ 2 * d.2))
        (castBitsK (fun d => d.1 + σ ^ 2 * d.2) ds ε) := by
  unfold bitShiftSum castBitsK
  have h1 : (∑ i : Fin ds.length, if ε i then ds[i] else (0 : E × E)).1 =
      ∑ i : Fin ds.length, if ε i then ds[i].1 else 0 := by
    rw [Prod.fst_sum]; exact Finset.sum_congr rfl (fun i _ => by cases ε i <;> simp)
  have h2' : (∑ i : Fin ds.length, if ε i then ds[i] else (0 : E × E)).2 =
      ∑ i : Fin ds.length, if ε i then ds[i].2 else 0 := by
    rw [Prod.snd_sum]; exact Finset.sum_congr rfl (fun i _ => by cases ε i <;> simp)
  rw [h1, h2', Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_bij (fun i _ => ⟨i.1, by simp [i.2]⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun b _ => ⟨⟨b.1, by have := b.2; simp at this; exact this⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ => by cases hε : ε i <;> simp [hε])

private theorem gXY_phase_collapse_Fq {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z)
    (D σ : E) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E) (hku : δk.1 + σ ^ 2 * δk.2 = 0)
    (u : E) (hgood : ∀ ε : Fin (ds.map (fun d => d.1 + σ ^ 2 * d.2)).length → Bool,
      u + bitShiftSum (ds.map (fun d => d.1 + σ ^ 2 * d.2)) ε ∉ S) :
    let du := ds.map (fun d => d.1 + σ ^ 2 * d.2)
    let Sk := iterSymmDiff du S
    let s₀ := δk.2
    let βu := sqrtK (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) + s₀ ^ 2 / D ^ 2 * (∑ η ∈ Sk, (u + η)⁻¹)
    ∃ c_u : ZMod 2, ∀ y : E,
      deltaList (ds ++ [δk]) (chiAbstractWithOffsetK trE D σ S sMap)
        (u + σ ^ 2 * (y + σ * D), y + σ * D) = Part1.signZ2 (trE (βu * y) + c_u) := by
  have h2 : (2 : E) = 0 := two_eq_zero_K
  intro du Sk s₀ βu
  let bShift : (Fin ds.length → Bool) → E := fun ε => (bitShiftSum ds ε).2
  let cB : (Fin ds.length → Bool) → (Fin du.length → Bool) :=
    castBitsK (fun d => d.1 + σ ^ 2 * d.2) ds
  let c_u : ZMod 2 := ∑ ε : Fin ds.length → Bool,
    trE (∑ η ∈ S, (s₀ * (bShift ε + sMap η) ^ 2 + s₀ ^ 2 * (bShift ε + sMap η) + s₀ ^ 3) /
        (D ^ 2 * (u + bitShiftSum du (cB ε) + η)))
  refine ⟨c_u, fun y => ?_⟩
  set p : E × E := (u + σ ^ 2 * (y + σ * D), y + σ * D)
  have hp_u : p.1 + σ ^ 2 * p.2 = u := by dsimp only [p]; linear_combination (σ ^ 2 * (y + σ * D)) * h2
  have hp_y : p.2 + σ * D = y := by dsimp only [p]; linear_combination (σ * D) * h2
  rw [deltaList_append, deltaList_cons, deltaList_nil]
  unfold deltaOne
  rw [deltaList_eq_prod_bits, deltaList_eq_prod_bits, ← Finset.prod_mul_distrib]
  have hpair : ∀ ε : Fin ds.length → Bool,
      chiAbstractWithOffsetK trE D σ S sMap (p + bitShiftSum ds ε) *
        chiAbstractWithOffsetK trE D σ S sMap (p + δk + bitShiftSum ds ε) =
      Part1.signZ2 (trE ((s₀ * y ^ 2 + s₀ ^ 2 * y) * (∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹)) +
          trE (∑ η ∈ S, (s₀ * (bShift ε + sMap η) ^ 2 + s₀ ^ 2 * (bShift ε + sMap η) + s₀ ^ 3) /
              (D ^ 2 * (u + bitShiftSum du (cB ε) + η)))) := by
    intro ε
    have hsc := bitShiftSum_coord_K σ ds ε
    have hu1 : (p + bitShiftSum ds ε).1 + σ ^ 2 * (p + bitShiftSum ds ε).2 = u + bitShiftSum du (cB ε) := by
      simp only [Prod.fst_add, Prod.snd_add]; linear_combination hp_u + hsc
    have hu2 : (p + δk + bitShiftSum ds ε).1 + σ ^ 2 * (p + δk + bitShiftSum ds ε).2 = u + bitShiftSum du (cB ε) := by
      simp only [Prod.fst_add, Prod.snd_add]; linear_combination hp_u + hku + hsc
    have hy1 : (p + bitShiftSum ds ε).2 + σ * D = y + bShift ε := by simp only [Prod.snd_add]; linear_combination hp_y
    have hy2 : (p + δk + bitShiftSum ds ε).2 + σ * D = y + s₀ + bShift ε := by simp only [Prod.snd_add]; linear_combination hp_y
    unfold chiAbstractWithOffsetK; dsimp only
    rw [hu1, hu2, ite_eq_right (hgood (cB ε)), ite_eq_right (hgood (cB ε)), ← Part1.signZ2_add]
    congr 1; rw [← map_add, ← map_add]; congr 1
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun η _ => ?_)
    have hb1 : (p + bitShiftSum ds ε).2 + sMap η + σ * D = y + (bShift ε + sMap η) := by linear_combination hy1
    have hb2 : (p + δk + bitShiftSum ds ε).2 + sMap η + σ * D = y + s₀ + (bShift ε + sMap η) := by linear_combination hy2
    rw [hb1, hb2]; set c := bShift ε + sMap η
    have hcub : (y + c) ^ 3 + (y + s₀ + c) ^ 3 =
        (s₀ * y ^ 2 + s₀ ^ 2 * y) + (s₀ * c ^ 2 + s₀ ^ 2 * c + s₀ ^ 3) := by
      linear_combination ((y + c) ^ 3 + s₀ * (y ^ 2 + c ^ 2) + s₀ ^ 2 * (y + c) + 3 * s₀ * y * c) * h2
    calc (y + c) ^ 3 / (D ^ 2 * (u + bitShiftSum du (cB ε) + η)) +
          (y + s₀ + c) ^ 3 / (D ^ 2 * (u + bitShiftSum du (cB ε) + η))
        = ((y + c) ^ 3 + (y + s₀ + c) ^ 3) / (D ^ 2 * (u + bitShiftSum du (cB ε) + η)) := by ring
      _ = _ := by rw [hcub]; ring
  simp_rw [hpair, prod_signZ2_K, Finset.sum_add_distrib]
  congr 1; dsimp only [c_u]; congr 1; rw [← map_sum]
  have hsum_inv : (∑ ε : Fin ds.length → Bool,
      (s₀ * y ^ 2 + s₀ ^ 2 * y) * ∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹) =
      (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) * y ^ 2 + (s₀ ^ 2 / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) * y := by
    rw [← Finset.mul_sum]
    have hDinv : ∀ ε : Fin ds.length → Bool,
        (∑ η ∈ S, (D ^ 2 * (u + bitShiftSum du (cB ε) + η))⁻¹) =
          (D ^ 2)⁻¹ * ∑ η ∈ S, (u + (η + bitShiftSum du (cB ε)))⁻¹ := fun ε => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun η _ => by rw [mul_inv]; congr 2; ring)
    simp_rw [hDinv, ← Finset.mul_sum]
    have hbij : (∑ ε : Fin ds.length → Bool, ∑ η ∈ S, (u + (η + bitShiftSum du (cB ε)))⁻¹) =
        ∑ ε : Fin du.length → Bool, ∑ η ∈ S, (u + (η + bitShiftSum du ε))⁻¹ := by
      refine Finset.sum_bij (fun ε _ => cB ε) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => funext (fun i => by
          have := congrFun h (i.cast (List.length_map _).symm); simpa [cB, castBitsK] using this))
        (fun b _ => ⟨fun i => b (i.cast (List.length_map _).symm), Finset.mem_univ _,
          funext (fun i => by simp [cB, castBitsK])⟩)
        (fun _ _ => rfl)
    rw [hbij, sum_bits_eq_sum_iterSymmDiff du S (fun z => (u + z)⁻¹)]; dsimp only [Sk]; ring
  rw [hsum_inv, map_add, tr_mul_sq_K trE htr_sq, ← map_add, ← add_mul]

/-- **Generalized `(k+1)`-step local Walsh bound** over any finite characteristic-2 field `E`:
`|walsh2K trE (deltaList (ds ++ [δk]) (chiAbstractWithOffsetK ...)) ζ| ≤ 2 * |S^{(k)}| * |E|`. -/
theorem lem_gen_kplus1_walsh_general_Fq {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (htr : ∃ z, trE z ≠ 0)
    (D σ : E) (hD : D ≠ 0) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E) (hku : δk.1 + σ ^ 2 * δk.2 = 0) (hks : δk.2 ≠ 0)
    (hne : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).Nonempty) (ζ : E × E) :
    |walsh2K trE (deltaList (ds ++ [δk]) (chiAbstractWithOffsetK trE D σ S sMap)) ζ| ≤
      2 * ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) * (Fintype.card E : ℤ) := by
  have h2 : (2 : E) = 0 := two_eq_zero_K
  set du : List E := ds.map (fun d => d.1 + σ ^ 2 * d.2)
  set Sk : Finset E := iterSymmDiff du S
  set s₀ : E := δk.2
  set w : E := ζ.1 * σ ^ 2 + ζ.2
  let e : (E × E) ≃ (E × E) :=
    { toFun := fun p => (p.1 + σ ^ 2 * p.2, p.2 + σ * D)
      invFun := fun q => (q.1 + σ ^ 2 * (q.2 + σ * D), q.2 + σ * D)
      left_inv := fun ⟨_, b⟩ => Prod.ext (by linear_combination (σ ^ 2 * b + σ ^ 2 * (σ * D)) * h2)
        (by linear_combination (σ * D) * h2)
      right_inv := fun ⟨_, y⟩ => Prod.ext (by linear_combination (σ ^ 2 * (y + σ * D)) * h2)
        (by linear_combination (σ * D) * h2) }
  let gXY : E → E → ℤ := fun u y =>
    deltaList (ds ++ [δk]) (chiAbstractWithOffsetK trE D σ S sMap) (e.symm (u, y))
  have hwalsh_eq : |walsh2K trE (deltaList (ds ++ [δk]) (chiAbstractWithOffsetK trE D σ S sMap)) ζ| =
      |∑ u : E, ∑ y : E, gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y))| := by
    have hsum : walsh2K trE (deltaList (ds ++ [δk]) (chiAbstractWithOffsetK trE D σ S sMap)) ζ =
        Part1.signZ2 (trE (w * (σ * D))) *
          ∑ u : E, ∑ y : E, gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y)) := by
      unfold walsh2K; rw [← Fintype.sum_prod_type', Finset.mul_sum]
      refine Fintype.sum_equiv e _ _ (fun ⟨a, b⟩ => ?_)
      dsimp only [gXY]
      change _ = Part1.signZ2 (trE (w * (σ * D))) *
        (deltaList (ds ++ [δk]) (chiAbstractWithOffsetK trE D σ S sMap) (e.symm (e (a, b))) *
          Part1.signZ2 (trE (ζ.1 * (a + σ ^ 2 * b) + w * (b + σ * D))))
      rw [e.symm_apply_apply]
      have hlin : ζ.1 * a + ζ.2 * b = w * (σ * D) + (ζ.1 * (a + σ ^ 2 * b) + w * (b + σ * D)) := by
        dsimp only [w]; linear_combination -(ζ.1 * σ ^ 2 * b + (ζ.1 * σ ^ 2 + ζ.2) * (σ * D)) * h2
      rw [hlin, map_add, Part1.signZ2_add]; ring
    rw [hsum, abs_mul, abs_signZ2_K, one_mul]
  rw [hwalsh_eq]
  let β : E → E := fun u =>
    sqrtK (s₀ / D ^ 2 * ∑ η ∈ Sk, (u + η)⁻¹) + s₀ ^ 2 / D ^ 2 * (∑ η ∈ Sk, (u + η)⁻¹)
  set Fsurv : Finset E := Finset.univ.filter (fun u : E => u ∉ Sk ∧ β u = w)
  have hcardF : Fsurv.card ≤ 2 * Sk.card := card_beta_eq_le hne D s₀ w hD hks
  have hinner : ∀ u : E, |∑ y : E, gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y))| ≤
      if u ∈ Fsurv then (Fintype.card E : ℤ) else 0 := by
    intro u
    by_cases hgood : ∀ ε : Fin du.length → Bool, u + bitShiftSum du ε ∉ S
    · have hu_not_Sk : u ∉ Sk := fun huSk => by
        obtain ⟨ε, η₀, hη₀, heq⟩ := mem_iterSymmDiff_subset_shifts du S huSk
        exact hgood ε (by rw [heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]; exact hη₀)
      obtain ⟨c_u, hc_u⟩ := gXY_phase_collapse_Fq trE htr_sq D σ S sMap ds δk hku u hgood
      by_cases hβ : β u = w
      · rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu_not_Sk, hβ⟩)]
        calc |∑ y : E, gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y))|
            ≤ ∑ y : E, |gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y : E, (1 : ℤ) := Finset.sum_le_sum (fun y _ => by
              rw [show gXY u y = Part1.signZ2 (trE (β u * y) + c_u) from hc_u y,
                abs_mul, abs_signZ2_K, abs_signZ2_K, mul_one])
          _ = (Fintype.card E : ℤ) := by simp
      · rw [ite_eq_right (fun hm => hβ (Finset.mem_filter.mp hm).2.2)]
        have hzero : (∑ y : E, gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y))) = 0 := by
          have hrew : ∀ y : E, gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y)) =
              Part1.signZ2 (c_u + trE (ζ.1 * u)) * Part1.signZ2 (trE ((β u + w) * y)) := fun y => by
            have hgy : gXY u y = Part1.signZ2 (trE (β u * y) + c_u) := hc_u y
            have hlin1 : trE (ζ.1 * u + w * y) = trE (ζ.1 * u) + trE (w * y) := map_add _ _ _
            have hlin2 : trE ((β u + w) * y) = trE (β u * y) + trE (w * y) := by rw [add_mul, map_add]
            rw [hgy, ← Part1.signZ2_add, ← Part1.signZ2_add, hlin1, hlin2]; congr 1; ring
          simp_rw [hrew, ← Finset.mul_sum]
          rw [sum_signZ2_tr_mul_eq_zero_K trE htr
            (fun h0 => hβ ((add_eq_zero_iff_eq_K (K := E)).mp h0)), mul_zero]
        rw [hzero, abs_zero]
    · push Not at hgood; obtain ⟨ε₀, hε₀⟩ := hgood
      let ε₁ : Fin ds.length → Bool := fun i => ε₀ (i.cast (by simp [du]))
      have hcB_eq : castBitsK (fun d => d.1 + σ ^ 2 * d.2) ds ε₁ = ε₀ :=
        funext (fun i => by simp [castBitsK, ε₁])
      have hg0 : ∀ y : E, gXY u y = 0 := fun y => by
        dsimp only [gXY]
        rw [deltaList_append, deltaList_cons, deltaList_nil]; unfold deltaOne
        rw [deltaList_eq_prod_bits]
        have h1 : (∏ ε : Fin ds.length → Bool,
            chiAbstractWithOffsetK trE D σ S sMap (e.symm (u, y) + bitShiftSum ds ε)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ ε₁) ?_
          unfold chiAbstractWithOffsetK; dsimp only
          have hcoord : (e.symm (u, y) + bitShiftSum ds ε₁).1 +
              σ ^ 2 * (e.symm (u, y) + bitShiftSum ds ε₁).2 = u + bitShiftSum du ε₀ := by
            have he0 : (e.symm (u, y)).1 + σ ^ 2 * (e.symm (u, y)).2 = u :=
              congrArg Prod.fst (e.apply_symm_apply (u, y))
            have hsc : (bitShiftSum ds ε₁).1 + σ ^ 2 * (bitShiftSum ds ε₁).2 = bitShiftSum du ε₀ := by
              have := bitShiftSum_coord_K σ ds ε₁; rwa [hcB_eq] at this
            simp only [Prod.fst_add, Prod.snd_add]; linear_combination he0 + hsc
          rw [hcoord, ite_eq_left hε₀]
        rw [h1, zero_mul]
      simp_rw [hg0, zero_mul, Finset.sum_const_zero, abs_zero]; split_ifs <;> positivity
  calc |∑ u : E, ∑ y : E, gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y))|
      ≤ ∑ u : E, |∑ y : E, gXY u y * Part1.signZ2 (trE (ζ.1 * u + w * y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ u : E, if u ∈ Fsurv then (Fintype.card E : ℤ) else 0 := Finset.sum_le_sum (fun u _ => hinner u)
    _ = (Fsurv.card : ℤ) * (Fintype.card E : ℤ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Sk.card : ℤ)) * (Fintype.card E : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcardF) (Nat.cast_nonneg _)
    _ = 2 * (Sk.card : ℤ) * (Fintype.card E : ℤ) := by ring

theorem lem_gen_kplus1_walsh_cor_Fq {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]
    (trE : E →+ ZMod 2) (htr_sq : ∀ z : E, trE (z ^ 2) = trE z) (htr : ∃ z, trE z ≠ 0)
    (D σ : E) (hD : D ≠ 0) (S : Finset E) (sMap : E → E)
    (ds : List (E × E)) (δk : E × E) (hku : δk.1 + σ ^ 2 * δk.2 = 0) (hks : δk.2 ≠ 0)
    (hne : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).Nonempty) (ζ : E × E) :
    |walsh2K trE (deltaList (ds ++ [δk]) (chiAbstractWithOffsetK trE D σ S sMap)) ζ| ≤
      2 ^ (ds.length + 1) * (S.card : ℤ) * (Fintype.card E : ℤ) := by
  have h1 := lem_gen_kplus1_walsh_general_Fq trE htr_sq htr D σ hD S sMap ds δk hku hks hne ζ
  have h2 : (iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card ≤ 2 ^ ds.length * S.card := by
    simpa using card_iterSymmDiff_le (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S
  have h2z : ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) ≤
      2 ^ ds.length * (S.card : ℤ) := by exact_mod_cast h2
  calc |walsh2K trE (deltaList (ds ++ [δk]) (chiAbstractWithOffsetK trE D σ S sMap)) ζ|
      ≤ 2 * ((iterSymmDiff (ds.map (fun d => d.1 + σ ^ 2 * d.2)) S).card : ℤ) * (Fintype.card E : ℤ) := h1
    _ ≤ 2 * (2 ^ ds.length * (S.card : ℤ)) * (Fintype.card E : ℤ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2z (by norm_num)) (Nat.cast_nonneg _)
    _ = 2 ^ (ds.length + 1) * (S.card : ℤ) * (Fintype.card E : ℤ) := by rw [pow_succ]; ring

/-! ## §4. 2D Residue Fourier Transform, CRT Factorization & Injective Sub-Box Completion -/

section ResidueFourier

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Additive residue character `a ↦ (-1)^{Tr_{K/𝔽₂}(resInfK a M)}` on `K[X]`. -/
noncomputable def resCharK (M a : K[X]) : ℤ :=
  Part1.signZ2 (trK (resInfK a M))

omit [Fintype K] in
theorem resCharK_zero (M : K[X]) : resCharK M 0 = 1 := by
  simp [resCharK, Part1.signZ2_zero]

omit [Fintype K] in
theorem resCharK_add (M a b : K[X]) : resCharK M (a + b) = resCharK M a * resCharK M b := by
  unfold resCharK; rw [resInfK_add_left, map_add, Part1.signZ2_add]

omit [Fintype K] in
theorem resCharK_eq_of_dvd_sub {M a b : K[X]} (h : M ∣ a - b) : resCharK M a = resCharK M b := by
  unfold resCharK; rw [resInfK_eq_of_dvd_sub h]

omit [Fintype K] in
theorem resCharK_modByMonic {M : K[X]} (_hMm : M.Monic) (a : K[X]) :
    resCharK M (a %ₘ M) = resCharK M a := by
  refine resCharK_eq_of_dvd_sub ⟨-(a /ₘ M), ?_⟩
  have h := Polynomial.modByMonic_add_div a M; linear_combination h

omit [Fintype K] in
theorem abs_resCharK (M a : K[X]) : |resCharK M a| = 1 := abs_signZ2_K _

/-- Orthogonality of `resCharK M` on a subspace `degreeLT K d` (`d ≤ deg M`). -/
theorem sum_resCharK_degreeLTK_sub {M : K[X]} (hMm : M.Monic) {d : ℕ} (hd : d ≤ M.natDegree)
    (u : K[X]) :
    letI : Fintype (Polynomial.degreeLT K d) := fintypeDegreeLTK K d
    (∑ a : Polynomial.degreeLT K d, resCharK M (u * a.1)) =
      if (u %ₘ M).natDegree < M.natDegree - d ∨ (u %ₘ M) = 0 then (qK K : ℤ) ^ d else 0 := by
  let : Fintype (Polynomial.degreeLT K d) := fintypeDegreeLTK K d
  set r := u %ₘ M
  have hrew : ∀ a : Polynomial.degreeLT K d, resCharK M (u * a.1) = resCharK M (r * a.1) := fun a => by
    refine resCharK_eq_of_dvd_sub ?_
    have hsp := Polynomial.modByMonic_add_div u M
    exact ⟨(u /ₘ M) * a.1, by linear_combination -a.1 * hsp⟩
  simp_rw [hrew]
  by_cases hcond : r.natDegree < M.natDegree - d ∨ r = 0
  · rw [ite_eq_left hcond]
    have hall : ∀ a : Polynomial.degreeLT K d, resCharK M (r * a.1) = 1 := fun a => by
      by_cases ha0 : a.1 = 0
      · rw [ha0, mul_zero, resCharK_zero]
      · rcases hcond with hlt | hr0
        · have had : a.1.natDegree < d := by
            have h := Polynomial.mem_degreeLT.mp a.2
            rw [Polynomial.degree_eq_natDegree ha0] at h; exact WithBot.coe_lt_coe.mp h
          have hdeg : (r * a.1).natDegree + 2 ≤ M.natDegree :=
            (Nat.add_le_add_right Polynomial.natDegree_mul_le 2).trans (by omega)
          unfold resCharK; rw [resInfK_eq_zero_of_deg_le hdeg, map_zero, Part1.signZ2_zero]
        · rw [hr0, zero_mul, resCharK_zero]
    simp_rw [hall, Finset.sum_const, Finset.card_univ, card_degreeLTK, nsmul_eq_mul, mul_one,
      Nat.cast_pow]
  · rw [ite_eq_right hcond]
    push Not at hcond; obtain ⟨hrge, hr0⟩ := hcond
    have hM1 : M ≠ 1 := fun h1 => hr0 (by simp [r, h1])
    have hrlt : r.natDegree < M.natDegree := Polynomial.natDegree_modByMonic_lt u hMm hM1
    set k := M.natDegree - 1 - r.natDegree
    have hklt : k < d := by omega
    obtain ⟨z, hz⟩ := trK_ne_zero (K := K)
    have hz1 : trK z = 1 := ((by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (trK z)).resolve_left hz
    set c : K := z * r.leadingCoeff⁻¹
    have hlc_ne : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr0
    set a₀_poly : K[X] := Polynomial.C c * Polynomial.X ^ k
    have ha₀_mem : a₀_poly ∈ Polynomial.degreeLT K d := by
      rw [Polynomial.mem_degreeLT]
      by_cases hc0 : c = 0
      · rw [show a₀_poly = 0 by simp [a₀_poly, hc0], Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree (by simp [a₀_poly, hc0]),
          Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_X_pow]
        exact WithBot.coe_lt_coe.mpr hklt
    let a₀ : Polynomial.degreeLT K d := ⟨a₀_poly, ha₀_mem⟩
    have hres_a0 : resInfK (r * a₀.1) M = z := by
      have hdeg_ra : (r * a₀.1).natDegree = M.natDegree - 1 := by
        have hc0 : c ≠ 0 := by
          intro h
          have hz0 : z ≠ 0 := fun h0 => hz (by rw [h0, map_zero])
          exact hz0 ((mul_eq_zero.mp h).resolve_right (inv_ne_zero hlc_ne))
        have ha0_ne : a₀.1 ≠ 0 := by simp [a₀, a₀_poly, hc0]
        rw [Polynomial.natDegree_mul hr0 ha0_ne]
        change r.natDegree + (Polynomial.C c * Polynomial.X ^ k).natDegree = M.natDegree - 1
        rw [Polynomial.natDegree_C_mul hc0, Polynomial.natDegree_X_pow]; omega
      have hlt_M : (r * a₀.1).natDegree < M.natDegree := by omega
      rw [resInfK_of_monic _ hMm]
      unfold Char2Chowla.Part11.resInf
      rw [ite_eq_right (by omega : M.natDegree ≠ 0), Polynomial.modByMonic_eq_self_iff hMm |>.mpr (by
        by_cases h0 : r * a₀.1 = 0
        · rw [h0, Polynomial.degree_zero, Polynomial.degree_eq_natDegree hMm.ne_zero]
          exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hMm.ne_zero]
          exact WithBot.coe_lt_coe.mpr hlt_M)]
      rw [← hdeg_ra, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul]
      change r.leadingCoeff * (Polynomial.C c * Polynomial.X ^ k).leadingCoeff = z
      rw [Polynomial.leadingCoeff_C_mul_X_pow]; dsimp only [c]
      rw [mul_comm z, ← mul_assoc, mul_inv_cancel₀ hlc_ne, one_mul]
    have hchar_a0 : resCharK M (r * a₀.1) = -1 := by
      unfold resCharK; rw [hres_a0, hz1]; rfl
    set S := ∑ a : Polynomial.degreeLT K d, resCharK M (r * a.1)
    have hshift : S = -S := by
      have hre : S = ∑ a : Polynomial.degreeLT K d, resCharK M (r * (a + a₀).1) :=
        (Fintype.sum_equiv (Equiv.addRight a₀) _ _ (fun _ => rfl)).symm
      calc S = ∑ a : Polynomial.degreeLT K d, resCharK M (r * (a + a₀).1) := hre
        _ = ∑ a : Polynomial.degreeLT K d, -(resCharK M (r * a.1)) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            change resCharK M (r * (a.1 + a₀.1)) = _
            rw [mul_add, resCharK_add, hchar_a0]; ring
        _ = -S := by rw [Finset.sum_neg_distrib]
    omega

/-- Full-modulus orthogonality of `resCharK M` on `degreeLT K M.natDegree`. -/
theorem sum_resCharK_degreeLTK {M : K[X]} (hMm : M.Monic) (u : K[X]) :
    letI : Fintype (Polynomial.degreeLT K M.natDegree) := fintypeDegreeLTK K M.natDegree
    (∑ a : Polynomial.degreeLT K M.natDegree, resCharK M (u * a.1)) =
      if M ∣ u then (qK K : ℤ) ^ M.natDegree else 0 := by
  let : Fintype (Polynomial.degreeLT K M.natDegree) := fintypeDegreeLTK K M.natDegree
  rw [sum_resCharK_degreeLTK_sub hMm (le_refl _)]
  have hiff : ((u %ₘ M).natDegree < M.natDegree - M.natDegree ∨ u %ₘ M = 0) ↔ M ∣ u := by
    rw [Nat.sub_self, Polynomial.modByMonic_eq_zero_iff_dvd hMm]; simp
  simp only [hiff]

/-- 2D residue Walsh transform `localWalshK M f u v` over `K[X] / M`. -/
noncomputable def localWalshK (M : K[X]) (f : (K[X] × K[X]) → ℤ) (u v : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K M.natDegree) := fintypeDegreeLTK K M.natDegree
  ∑ a : Polynomial.degreeLT K M.natDegree, ∑ b : Polynomial.degreeLT K M.natDegree,
    f (a.1, b.1) * resCharK M (u * a.1 + v * b.1)

theorem localWalshK_eq_of_dvd_sub {M : K[X]} (f : (K[X] × K[X]) → ℤ) {u₁ u₂ v₁ v₂ : K[X]}
    (hu : M ∣ u₁ - u₂) (hv : M ∣ v₁ - v₂) :
    localWalshK M f u₁ v₁ = localWalshK M f u₂ v₂ := by
  unfold localWalshK
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  congr 1
  refine resCharK_eq_of_dvd_sub ?_
  rw [show u₁ * a.1 + v₁ * b.1 - (u₂ * a.1 + v₂ * b.1) = (u₁ - u₂) * a.1 + (v₁ - v₂) * b.1 by ring]
  exact dvd_add (dvd_mul_of_dvd_left hu _) (dvd_mul_of_dvd_left hv _)

/-- 2D Fourier inversion over `K[X] / M` for any `M`-periodic function `f`. -/
theorem fourier_inversion_2d_K {M : K[X]} (hMm : M.Monic) (f : (K[X] × K[X]) → ℤ)
    (hf : ∀ x : K[X] × K[X], f x = f (x.1 %ₘ M, x.2 %ₘ M)) (x : K[X] × K[X]) :
    letI : Fintype (Polynomial.degreeLT K M.natDegree) := fintypeDegreeLTK K M.natDegree
    (qK K : ℤ) ^ (2 * M.natDegree) * f x =
      ∑ u : Polynomial.degreeLT K M.natDegree, ∑ v : Polynomial.degreeLT K M.natDegree,
        localWalshK M f u.1 v.1 * resCharK M (u.1 * x.1 + v.1 * x.2) := by
  let : Fintype (Polynomial.degreeLT K M.natDegree) := fintypeDegreeLTK K M.natDegree
  have hmem : ∀ p : K[X], p %ₘ M ∈ Polynomial.degreeLT K M.natDegree := fun p => by
    rw [Polynomial.mem_degreeLT]
    by_cases hM1 : M = 1
    · rw [hM1, Polynomial.modByMonic_one, Polynomial.degree_zero, Polynomial.natDegree_one]
      exact WithBot.bot_lt_coe 0
    · by_cases h0 : p %ₘ M = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree h0]
        exact WithBot.coe_lt_coe.mpr (Polynomial.natDegree_modByMonic_lt p hMm hM1)
  let x1 : Polynomial.degreeLT K M.natDegree := ⟨x.1 %ₘ M, hmem x.1⟩
  let x2 : Polynomial.degreeLT K M.natDegree := ⟨x.2 %ₘ M, hmem x.2⟩
  unfold localWalshK
  simp_rw [Finset.sum_mul]
  have hswap : (∑ a : Polynomial.degreeLT K M.natDegree,
      ∑ u : Polynomial.degreeLT K M.natDegree,
        ∑ v : Polynomial.degreeLT K M.natDegree,
          ∑ b : Polynomial.degreeLT K M.natDegree,
            f (a.1, b.1) * resCharK M (u.1 * a.1 + v.1 * b.1) * resCharK M (u.1 * x.1 + v.1 * x.2)) =
      ∑ a : Polynomial.degreeLT K M.natDegree, ∑ b : Polynomial.degreeLT K M.natDegree,
        f (a.1, b.1) * ((∑ u : Polynomial.degreeLT K M.natDegree, resCharK M ((a.1 + x.1) * u.1)) *
          (∑ v : Polynomial.degreeLT K M.natDegree, resCharK M ((b.1 + x.2) * v.1))) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    calc _ = ∑ u : Polynomial.degreeLT K M.natDegree, ∑ b : Polynomial.degreeLT K M.natDegree,
              ∑ v : Polynomial.degreeLT K M.natDegree,
                f (a.1, b.1) * resCharK M (u.1 * a.1 + v.1 * b.1) * resCharK M (u.1 * x.1 + v.1 * x.2) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ b : Polynomial.degreeLT K M.natDegree, ∑ u : Polynomial.degreeLT K M.natDegree,
            ∑ v : Polynomial.degreeLT K M.natDegree,
              f (a.1, b.1) * resCharK M (u.1 * a.1 + v.1 * b.1) * resCharK M (u.1 * x.1 + v.1 * x.2) :=
            Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl (fun b _ => ?_)
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [mul_assoc]; congr 1
            rw [← resCharK_add, ← resCharK_add]; congr 1; ring
  -- Apply hswap after pulling ∑ a out of ∑ u, ∑ v
  have hlhs_rw : (∑ u : Polynomial.degreeLT K M.natDegree, ∑ v : Polynomial.degreeLT K M.natDegree,
      ∑ a : Polynomial.degreeLT K M.natDegree, ∑ b : Polynomial.degreeLT K M.natDegree,
        f (a.1, b.1) * resCharK M (u.1 * a.1 + v.1 * b.1) * resCharK M (u.1 * x.1 + v.1 * x.2)) =
      ∑ a : Polynomial.degreeLT K M.natDegree, ∑ u : Polynomial.degreeLT K M.natDegree,
        ∑ v : Polynomial.degreeLT K M.natDegree, ∑ b : Polynomial.degreeLT K M.natDegree,
          f (a.1, b.1) * resCharK M (u.1 * a.1 + v.1 * b.1) * resCharK M (u.1 * x.1 + v.1 * x.2) := by
    calc _ = ∑ u : Polynomial.degreeLT K M.natDegree, ∑ a : Polynomial.degreeLT K M.natDegree,
              ∑ v : Polynomial.degreeLT K M.natDegree, ∑ b : Polynomial.degreeLT K M.natDegree,
                f (a.1, b.1) * resCharK M (u.1 * a.1 + v.1 * b.1) * resCharK M (u.1 * x.1 + v.1 * x.2) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hlhs_rw, hswap]
  have hdvd_eq : ∀ (a : Polynomial.degreeLT K M.natDegree) (p : K[X]),
      (M ∣ a.1 + p) ↔ a = ⟨p %ₘ M, hmem p⟩ := fun a p => by
    constructor
    · intro hd
      have h1 : a.1 %ₘ M = p %ₘ M := by
        rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hMm,
          sub_eq_add_polyK]
        exact hd
      have h2 : a.1 %ₘ M = a.1 := Polynomial.modByMonic_eq_self_iff hMm |>.mpr (by
        rw [Polynomial.degree_eq_natDegree hMm.ne_zero]; exact Polynomial.mem_degreeLT.mp a.2)
      exact Subtype.ext (h2.symm.trans h1)
    · intro h; subst h
      have hsp := Polynomial.modByMonic_add_div p M
      refine ⟨p /ₘ M, ?_⟩
      calc p %ₘ M + p = p %ₘ M + (p %ₘ M + M * (p /ₘ M)) := by conv_rhs => rw [hsp]
        _ = (p %ₘ M + p %ₘ M) + M * (p /ₘ M) := by ring
        _ = M * (p /ₘ M) := by rw [add_self_polyK, zero_add]
  simp_rw [sum_resCharK_degreeLTK hMm, hdvd_eq]
  rw [Finset.sum_eq_single x1]
  · rw [Finset.sum_eq_single x2]
    · simp only [↓reduceIte, hf x, x1, x2]; rw [← pow_add, ← two_mul]; ring
    · intro b _ hb; simp [hb, x2]
    · intro h; exact absurd (Finset.mem_univ x2) h
  · intro a _ ha; exact Finset.sum_eq_zero (fun _ _ => by simp [ha, x1])
  · intro h; exact absurd (Finset.mem_univ x1) h

/-- **Injective Sub-Box Fourier Completion**: for monic `M` with `α ≤ deg M`, `β ≤ deg M`,
`M`-periodic `f`, and uniform Walsh bound `|localWalshK M f u v| ≤ W` for all `u, v`,
`|(∑_{x ∈ subBoxK α β x₀} f x : ℝ)| ≤ W`! -/
theorem subBox_fourier_completion_K {M : K[X]} (hMm : M.Monic) {α β : ℕ}
    (hα : α ≤ M.natDegree) (hβ : β ≤ M.natDegree) (x₀ : K[X] × K[X])
    (f : (K[X] × K[X]) → ℤ) (hf : ∀ x, f x = f (x.1 %ₘ M, x.2 %ₘ M))
    (W : ℝ) (hW : ∀ u v : K[X], |(localWalshK M f u v : ℝ)| ≤ W) :
    |(∑ x ∈ subBoxK α β x₀, (f x : ℝ))| ≤ W := by
  let : Fintype (Polynomial.degreeLT K M.natDegree) := fintypeDegreeLTK K M.natDegree
  let : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hbox_eq : (qK K : ℤ) ^ (2 * M.natDegree) * (∑ x ∈ subBoxK α β x₀, f x) =
      ∑ u : Polynomial.degreeLT K M.natDegree, ∑ v : Polynomial.degreeLT K M.natDegree,
        localWalshK M f u.1 v.1 * resCharK M (u.1 * x₀.1 + v.1 * x₀.2) *
          ((∑ a : Polynomial.degreeLT K α, resCharK M (u.1 * a.1)) *
            (∑ b : Polynomial.degreeLT K β, resCharK M (v.1 * b.1))) := by
    rw [Finset.mul_sum]
    have hinv : ∀ x ∈ subBoxK α β x₀, (qK K : ℤ) ^ (2 * M.natDegree) * f x =
        ∑ u : Polynomial.degreeLT K M.natDegree, ∑ v : Polynomial.degreeLT K M.natDegree,
          localWalshK M f u.1 v.1 * resCharK M (u.1 * x.1 + v.1 * x.2) := fun x _ =>
      fourier_inversion_2d_K hMm f hf x
    rw [Finset.sum_congr rfl hinv]
    unfold subBoxK
    rw [Finset.sum_image (fun p _ q _ hpq => Prod.ext
      (Subtype.ext (add_left_cancel (congrArg Prod.fst hpq)))
      (Subtype.ext (add_left_cancel (congrArg Prod.snd hpq))))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    dsimp only
    rw [show u.1 * (x₀.1 + a.1) + v.1 * (x₀.2 + b.1) =
        (u.1 * x₀.1 + v.1 * x₀.2) + (u.1 * a.1 + v.1 * b.1) by ring]
    simp only [resCharK_add]; ring
  have hmod_self : ∀ u : Polynomial.degreeLT K M.natDegree, u.1 %ₘ M = u.1 := fun u =>
    Polynomial.modByMonic_eq_self_iff hMm |>.mpr (by
      rw [Polynomial.degree_eq_natDegree hMm.ne_zero]; exact Polynomial.mem_degreeLT.mp u.2)
  have hcond_iff : ∀ (d : ℕ) (hd : d ≤ M.natDegree) (u : Polynomial.degreeLT K M.natDegree),
      ((u.1 %ₘ M).natDegree < M.natDegree - d ∨ u.1 %ₘ M = 0) ↔
        u.1 ∈ Polynomial.degreeLT K (M.natDegree - d) := fun d _ u => by
    rw [hmod_self u, Polynomial.mem_degreeLT]
    by_cases hu0 : u.1 = 0
    · simp [hu0, Polynomial.degree_zero]
    · simp [hu0, Polynomial.degree_eq_natDegree hu0]
  have hsum_abs_orth : ∀ (d : ℕ) (hd : d ≤ M.natDegree),
      letI : Fintype (Polynomial.degreeLT K d) := fintypeDegreeLTK K d
      (∑ u : Polynomial.degreeLT K M.natDegree,
        |(∑ a : Polynomial.degreeLT K d, resCharK M (u.1 * a.1) : ℤ)|) =
        (qK K : ℤ) ^ M.natDegree := fun d hd => by
    let : Fintype (Polynomial.degreeLT K d) := fintypeDegreeLTK K d
    have hpt : ∀ u : Polynomial.degreeLT K M.natDegree,
        |(∑ a : Polynomial.degreeLT K d, resCharK M (u.1 * a.1))| =
          if u.1 ∈ Polynomial.degreeLT K (M.natDegree - d) then (qK K : ℤ) ^ d else 0 := fun u => by
      have hcond := hcond_iff d hd u
      simp only [sum_resCharK_degreeLTK_sub hMm hd, hcond]
      split_ifs
      · exact abs_of_nonneg (by positivity)
      · exact abs_zero
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun u : Polynomial.degreeLT K M.natDegree =>
        u.1 ∈ Polynomial.degreeLT K (M.natDegree - d))).card = qK K ^ (M.natDegree - d) := by
      let : Fintype (Polynomial.degreeLT K (M.natDegree - d)) := fintypeDegreeLTK K _
      let emb : Polynomial.degreeLT K (M.natDegree - d) → Polynomial.degreeLT K M.natDegree :=
        fun w => ⟨w.1, Polynomial.mem_degreeLT.mpr
          ((Polynomial.mem_degreeLT.mp w.2).trans_le (WithBot.coe_le_coe.mpr (Nat.sub_le _ _)))⟩
      have himg : Finset.univ.filter (fun u : Polynomial.degreeLT K M.natDegree =>
          u.1 ∈ Polynomial.degreeLT K (M.natDegree - d)) =
          (Finset.univ : Finset (Polynomial.degreeLT K (M.natDegree - d))).image emb := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
        exact ⟨fun hu => ⟨⟨u.1, hu⟩, rfl⟩, fun ⟨w, hw⟩ => by rw [← hw]; exact w.2⟩
      rw [himg, Finset.card_image_of_injective _ (show Function.Injective emb from
        fun _ _ h => Subtype.ext (congrArg (fun x : Polynomial.degreeLT K M.natDegree => x.1) h)),
        Finset.card_univ, card_degreeLTK]
    rw [hcard, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hd]
  have hbound_mul : (qK K : ℝ) ^ (2 * M.natDegree) * |(∑ x ∈ subBoxK α β x₀, (f x : ℝ))| ≤
      W * (qK K : ℝ) ^ (2 * M.natDegree) := by
    have hlhs : (qK K : ℝ) ^ (2 * M.natDegree) * |(∑ x ∈ subBoxK α β x₀, (f x : ℝ))| =
        |(((qK K : ℤ) ^ (2 * M.natDegree) * (∑ x ∈ subBoxK α β x₀, f x) : ℤ) : ℝ)| := by
      push_cast; rw [abs_mul, abs_of_pos (pow_pos hqpos _)]
    rw [hlhs, hbox_eq]
    push_cast
    calc |∑ u : Polynomial.degreeLT K M.natDegree, ∑ v : Polynomial.degreeLT K M.natDegree,
            (localWalshK M f u.1 v.1 : ℝ) * (resCharK M (u.1 * x₀.1 + v.1 * x₀.2) : ℝ) *
              ((∑ a : Polynomial.degreeLT K α, (resCharK M (u.1 * a.1) : ℝ)) *
                (∑ b : Polynomial.degreeLT K β, (resCharK M (v.1 * b.1) : ℝ)))|
        ≤ ∑ u : Polynomial.degreeLT K M.natDegree, ∑ v : Polynomial.degreeLT K M.natDegree,
            W * (|(∑ a : Polynomial.degreeLT K α, (resCharK M (u.1 * a.1) : ℝ))| *
              |(∑ b : Polynomial.degreeLT K β, (resCharK M (v.1 * b.1) : ℝ))|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun u _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun v _ => ?_))))
          rw [abs_mul, abs_mul, abs_mul, show |(resCharK M (u.1 * x₀.1 + v.1 * x₀.2) : ℝ)| = 1 by
            exact_mod_cast abs_resCharK M _, mul_one]
          exact mul_le_mul_of_nonneg_right (hW u.1 v.1) (by positivity)
      _ = W * ((∑ u : Polynomial.degreeLT K M.natDegree,
              |(∑ a : Polynomial.degreeLT K α, (resCharK M (u.1 * a.1) : ℝ))|) *
            (∑ v : Polynomial.degreeLT K M.natDegree,
              |(∑ b : Polynomial.degreeLT K β, (resCharK M (v.1 * b.1) : ℝ))|)) := by
          simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      _ = W * ((qK K : ℝ) ^ M.natDegree * (qK K : ℝ) ^ M.natDegree) := by
          congr 1; congr 1
          · exact_mod_cast hsum_abs_orth α hα
          · exact_mod_cast hsum_abs_orth β hβ
      _ = W * (qK K : ℝ) ^ (2 * M.natDegree) := by rw [← pow_add, ← two_mul]
  have hpos : (0 : ℝ) < (qK K : ℝ) ^ (2 * M.natDegree) := by positivity
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- Binary CRT factorization of `localWalshK`: for coprime monic `M₁, M₂` and periodic `f₁, f₂`,
`localWalshK (M₁ * M₂) (f₁ * f₂) u v = localWalshK M₁ f₁ (u * c₁) (v * c₁) * localWalshK M₂ f₂ (u * c₂) (v * c₂)`. -/
theorem localWalshK_mul_coprime {M₁ M₂ : K[X]} (h1 : M₁.Monic) (h2 : M₂.Monic)
    (hcop : IsCoprime M₁ M₂) (f₁ f₂ : (K[X] × K[X]) → ℤ)
    (hf₁ : ∀ x, f₁ x = f₁ (x.1 %ₘ M₁, x.2 %ₘ M₁))
    (hf₂ : ∀ x, f₂ x = f₂ (x.1 %ₘ M₂, x.2 %ₘ M₂)) (u v : K[X]) :
    ∃ c₁ c₂ : K[X],
      localWalshK (M₁ * M₂) (fun x => f₁ x * f₂ x) u v =
        localWalshK M₁ f₁ (u * c₁) (v * c₁) * localWalshK M₂ f₂ (u * c₂) (v * c₂) := by
  have ⟨U, V, hbez⟩ := hcop
  refine ⟨V, U, ?_⟩
  let : Fintype (Polynomial.degreeLT K (M₁ * M₂).natDegree) := fintypeDegreeLTK K _
  let : Fintype (Polynomial.degreeLT K M₁.natDegree) := fintypeDegreeLTK K _
  let : Fintype (Polynomial.degreeLT K M₂.natDegree) := fintypeDegreeLTK K _
  have hdeg : (M₁ * M₂).natDegree = M₁.natDegree + M₂.natDegree :=
    Polynomial.natDegree_mul h1.ne_zero h2.ne_zero
  have hmem : ∀ (M : K[X]) (hM : M.Monic) (p : K[X]), p %ₘ M ∈ Polynomial.degreeLT K M.natDegree := by
    intro M hM p; rw [Polynomial.mem_degreeLT]
    by_cases hM1 : M = 1
    · rw [hM1, Polynomial.modByMonic_one, Polynomial.degree_zero, Polynomial.natDegree_one]
      exact WithBot.bot_lt_coe 0
    · by_cases h0 : p %ₘ M = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree h0]
        exact WithBot.coe_lt_coe.mpr (Polynomial.natDegree_modByMonic_lt p hM hM1)
  -- CRT bijection degreeLT (deg (M₁*M₂)) ≃ degreeLT (deg M₁) × degreeLT (deg M₂)
  let fwd : Polynomial.degreeLT K (M₁ * M₂).natDegree →
      Polynomial.degreeLT K M₁.natDegree × Polynomial.degreeLT K M₂.natDegree :=
    fun a => (⟨a.1 %ₘ M₁, hmem M₁ h1 a.1⟩, ⟨a.1 %ₘ M₂, hmem M₂ h2 a.1⟩)
  have hfwd_inj : Function.Injective fwd := by
    intro a b hab
    have h1eq : a.1 %ₘ M₁ = b.1 %ₘ M₁ := congrArg (fun p => p.1.1) hab
    have h2eq : a.1 %ₘ M₂ = b.1 %ₘ M₂ := congrArg (fun p => p.2.1) hab
    have hd1 : M₁ ∣ a.1 - b.1 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd h1).mp (by rw [Polynomial.sub_modByMonic, h1eq, sub_self])
    have hd2 : M₂ ∣ a.1 - b.1 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd h2).mp (by rw [Polynomial.sub_modByMonic, h2eq, sub_self])
    have hd12 : M₁ * M₂ ∣ a.1 - b.1 := hcop.mul_dvd hd1 hd2
    have hmod_ab : (a.1 - b.1) %ₘ (M₁ * M₂) = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd (h1.mul h2)).mpr hd12
    have ha_self : a.1 %ₘ (M₁ * M₂) = a.1 := Polynomial.modByMonic_eq_self_iff (h1.mul h2) |>.mpr (by
      rw [Polynomial.degree_eq_natDegree (h1.mul h2).ne_zero]; exact Polynomial.mem_degreeLT.mp a.2)
    have hb_self : b.1 %ₘ (M₁ * M₂) = b.1 := Polynomial.modByMonic_eq_self_iff (h1.mul h2) |>.mpr (by
      rw [Polynomial.degree_eq_natDegree (h1.mul h2).ne_zero]; exact Polynomial.mem_degreeLT.mp b.2)
    rw [Polynomial.sub_modByMonic, ha_self, hb_self, sub_eq_zero] at hmod_ab
    exact Subtype.ext hmod_ab
  have hcard_eq : Fintype.card (Polynomial.degreeLT K (M₁ * M₂).natDegree) =
      Fintype.card (Polynomial.degreeLT K M₁.natDegree × Polynomial.degreeLT K M₂.natDegree) := by
    rw [Fintype.card_prod, card_degreeLTK, card_degreeLTK, card_degreeLTK, hdeg, pow_add]
  let e := Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hfwd_inj, hcard_eq⟩)
  have hchar_split : ∀ p : K[X],
      resCharK (M₁ * M₂) p = resCharK M₁ (p * V) * resCharK M₂ (p * U) := fun p => by
    unfold resCharK
    rw [resInfK_coprime_split h1.ne_zero h2.ne_zero hbez, map_add, Part1.signZ2_add]
  unfold localWalshK
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e2 : (Polynomial.degreeLT K (M₁ * M₂).natDegree × Polynomial.degreeLT K (M₁ * M₂).natDegree) ≃
      ((Polynomial.degreeLT K M₁.natDegree × Polynomial.degreeLT K M₁.natDegree) ×
       (Polynomial.degreeLT K M₂.natDegree × Polynomial.degreeLT K M₂.natDegree)) :=
    (Equiv.prodCongr e e).trans (Equiv.prodProdProdComm _ _ _ _)
  refine Fintype.sum_equiv e2 _ _ (fun ⟨a, b⟩ => ?_)
  simp only [e2, e, fwd, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply,
    Equiv.ofBijective_apply, Prod.map_apply]
  rw [hf₁ (a.1, b.1), hf₂ (a.1, b.1), hchar_split]
  have hc1 : resCharK M₁ ((u * a.1 + v * b.1) * V) =
      resCharK M₁ ((u * V) * (a.1 %ₘ M₁) + (v * V) * (b.1 %ₘ M₁)) := by
    refine resCharK_eq_of_dvd_sub ?_
    have ha := Polynomial.modByMonic_add_div a.1 M₁
    have hb := Polynomial.modByMonic_add_div b.1 M₁
    refine ⟨u * V * (a.1 /ₘ M₁) + v * V * (b.1 /ₘ M₁), ?_⟩
    linear_combination -(u * V) * ha - (v * V) * hb
  have hc2 : resCharK M₂ ((u * a.1 + v * b.1) * U) =
      resCharK M₂ ((u * U) * (a.1 %ₘ M₂) + (v * U) * (b.1 %ₘ M₂)) := by
    refine resCharK_eq_of_dvd_sub ?_
    have ha := Polynomial.modByMonic_add_div a.1 M₂
    have hb := Polynomial.modByMonic_add_div b.1 M₂
    refine ⟨u * U * (a.1 /ₘ M₂) + v * U * (b.1 /ₘ M₂), ?_⟩
    linear_combination -(u * U) * ha - (v * U) * hb
  rw [hc1, hc2]; ring

/-- Inducted CRT pointwise bound for a product of pairwise coprime monic factors. -/
theorem abs_localWalshK_finset_prod_le {ι : Type*} (S : Finset ι)
    (M : ι → K[X]) (f : ι → (K[X] × K[X]) → ℤ) (B : ι → ℝ)
    (hmon : ∀ i ∈ S, (M i).Monic)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (M i) (M j))
    (hper : ∀ i ∈ S, ∀ x, f i x = f i (x.1 %ₘ M i, x.2 %ₘ M i))
    (hB : ∀ i ∈ S, ∀ u v : K[X], |(localWalshK (M i) (f i) u v : ℝ)| ≤ B i)
    (u v : K[X]) :
    |(localWalshK (∏ i ∈ S, M i) (fun x => ∏ i ∈ S, f i x) u v : ℝ)| ≤ ∏ i ∈ S, B i := by
  induction S using Finset.induction_on generalizing u v with
  | empty =>
    simp only [Finset.prod_empty]
    unfold localWalshK
    let : Fintype (Polynomial.degreeLT K (1 : K[X]).natDegree) := fintypeDegreeLTK K _
    have hcard1 : (Finset.univ : Finset (Polynomial.degreeLT K (1 : K[X]).natDegree)) = {0} := by
      ext a; rw [Finset.mem_singleton]
      exact iff_of_true (Finset.mem_univ a) (Subtype.ext (by
        have h : (a.1).degree < (0 : WithBot ℕ) := by
          simpa [Polynomial.natDegree_one] using Polynomial.mem_degreeLT.mp a.2
        change a.1 = 0
        by_contra h0
        rw [Polynomial.degree_eq_natDegree h0] at h
        exact absurd h (not_lt_of_ge (WithBot.coe_le_coe.mpr (Nat.zero_le _)))))
    have hsum1 : (∑ a : Polynomial.degreeLT K (1 : K[X]).natDegree,
        ∑ b : Polynomial.degreeLT K (1 : K[X]).natDegree,
          (1 : ℤ) * resCharK 1 (u * a.1 + v * b.1)) = 1 := by
      rw [hcard1]; simp [resCharK_zero]
    rw [hsum1]; norm_num
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hMa : (M a).Monic := hmon a (Finset.mem_insert_self a s)
    have hMs : (∏ i ∈ s, M i).Monic :=
      Polynomial.monic_prod_of_monic s M (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
    have hcop_as : IsCoprime (M a) (∏ i ∈ s, M i) :=
      IsCoprime.prod_right (fun i hi => hcop a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi)))
    have hper_s : ∀ x, (∏ i ∈ s, f i x) = ∏ i ∈ s, f i (x.1 %ₘ (∏ j ∈ s, M j), x.2 %ₘ (∏ j ∈ s, M j)) := by
      intro x; refine Finset.prod_congr rfl (fun i hi => ?_)
      have hMi_dvd : M i ∣ ∏ j ∈ s, M j := Finset.dvd_prod_of_mem M hi
      have hMi : (M i).Monic := hmon i (Finset.mem_insert_of_mem hi)
      have hmod : ∀ p : K[X], (p %ₘ (∏ j ∈ s, M j)) %ₘ M i = p %ₘ M i := fun p => by
        rw [← sub_eq_zero, ← Polynomial.sub_modByMonic, Polynomial.modByMonic_eq_zero_iff_dvd hMi]
        have hsp := Polynomial.modByMonic_add_div p (∏ j ∈ s, M j)
        exact dvd_trans hMi_dvd ⟨-(p /ₘ (∏ j ∈ s, M j)), by linear_combination hsp⟩
      calc f i x = f i (x.1 %ₘ M i, x.2 %ₘ M i) := hper i (Finset.mem_insert_of_mem hi) x
        _ = f i ((x.1 %ₘ (∏ j ∈ s, M j)) %ₘ M i, (x.2 %ₘ (∏ j ∈ s, M j)) %ₘ M i) := by rw [hmod, hmod]
        _ = f i (x.1 %ₘ (∏ j ∈ s, M j), x.2 %ₘ (∏ j ∈ s, M j)) :=
            (hper i (Finset.mem_insert_of_mem hi) (x.1 %ₘ _, x.2 %ₘ _)).symm
    have hfun : (fun x => ∏ i ∈ insert a s, f i x) = fun x => f a x * ∏ i ∈ s, f i x :=
      funext (fun x => Finset.prod_insert ha)
    rw [hfun]
    obtain ⟨c₁, c₂, hfac⟩ := localWalshK_mul_coprime hMa hMs hcop_as (f a) (fun x => ∏ i ∈ s, f i x)
      (hper a (Finset.mem_insert_self a s)) hper_s u v
    rw [hfac, Int.cast_mul, abs_mul]
    have h1 := hB a (Finset.mem_insert_self a s) (u * c₁) (v * c₁)
    have h2 := ih (fun i hi => hmon i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => hper i (Finset.mem_insert_of_mem hi))
      (fun i hi => hB i (Finset.mem_insert_of_mem hi)) (u * c₂) (v * c₂)
    exact mul_le_mul h1 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h1)

/-! ## §5. Polynomial-Ring Lift to `localWalshK` at Good Simple Primes `P ∥ M` -/

omit [CharP K 2] in
private theorem sum_degreeLTK_adjoinRoot {P : K[X]} (hPm : P.Monic) [Fact (Irreducible P)]
    [Fintype (AdjoinRoot P)] (g : AdjoinRoot P → ℤ) :
    letI : Fintype (Polynomial.degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
    (∑ a : Polynomial.degreeLT K P.natDegree, g (AdjoinRoot.mk P a.1)) = ∑ z : AdjoinRoot P, g z := by
  let : Fintype (Polynomial.degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
  have hIrr : Irreducible P := Fact.out
  have hP1 : P ≠ 1 := hIrr.not_isUnit ∘ (fun h => h ▸ isUnit_one)
  let fwd : Polynomial.degreeLT K P.natDegree → AdjoinRoot P := fun a => AdjoinRoot.mk P a.1
  have hinj : Function.Injective fwd := by
    intro a b hab
    have hdvd : P ∣ a.1 - b.1 := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, sub_eq_zero]; exact hab)
    have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
    have ha : a.1 %ₘ P = a.1 := Polynomial.modByMonic_eq_self_iff hPm |>.mpr (by
      rw [Polynomial.degree_eq_natDegree hPm.ne_zero]; exact Polynomial.mem_degreeLT.mp a.2)
    have hb : b.1 %ₘ P = b.1 := Polynomial.modByMonic_eq_self_iff hPm |>.mpr (by
      rw [Polynomial.degree_eq_natDegree hPm.ne_zero]; exact Polynomial.mem_degreeLT.mp b.2)
    rw [Polynomial.sub_modByMonic, ha, hb, sub_eq_zero] at hmod
    exact Subtype.ext hmod
  have hcard : Fintype.card (Polynomial.degreeLT K P.natDegree) = Fintype.card (AdjoinRoot P) := by
    rw [card_degreeLTK, card_adjoinRootK P]
  let e := Equiv.ofBijective fwd ((Fintype.bijective_iff_injective_and_card fwd).mpr ⟨hinj, hcard⟩)
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem chiMultiPK_eq_chiAbstractK {P M : K[X]} {U : Finset K[X]}
    (hIrr : Irreducible P) (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    ∃ sMap : AdjoinRoot P → AdjoinRoot P,
      (poleSetK P U).card = U.card ∧
      ∀ x : K[X] × K[X],
        chiMultiPK M U P x =
          chiAbstractWithOffsetK (trEF2 P) (dLocalK P M) (sigmaRootK P)
            (poleSetK P U) sMap (AdjoinRoot.mk P x.1, AdjoinRoot.mk P x.2) := by
  let sMap : AdjoinRoot P → AdjoinRoot P := fun η =>
    if h : ∃ v ∈ U, etaLocalK P v = η then AdjoinRoot.mk P (split1K (Classical.choose h)) else 0
  have heta_inj : Set.InjOn (fun v => etaLocalK P v) (U : Set K[X]) := by
    intro v₁ hv₁ v₂ hv₂ heq; by_contra hne'
    have h0 : etaLocalK P v₁ + etaLocalK P v₂ = 0 := by dsimp only at heq; rw [heq, CharTwo.add_self_eq_zero]
    have hpc : poleCoordK P (splitPairK (v₁ + v₂)) = 0 := by rw [splitPairK_add, poleCoordK_add]; exact h0
    have hdvd := (poleCoordK_eq_zero_iff P _).mp hpc
    rw [frobNormMapK_splitPairK] at hdvd; exact hUinj v₁ hv₁ v₂ hv₂ hne' hdvd
  have hsMap_spec : ∀ v ∈ U, sMap (etaLocalK P v) = AdjoinRoot.mk P (split1K v) := by
    intro v hv
    have hex : ∃ w ∈ U, etaLocalK P w = etaLocalK P v := ⟨v, hv, rfl⟩
    unfold sMap; rw [dite_eq_left hex]
    have hspec := Classical.choose_spec hex
    rw [heta_inj hspec.1 hv hspec.2]
  refine ⟨sMap, Finset.card_image_of_injOn heta_inj, fun x => ?_⟩
  unfold chiMultiPK; rw [dite_eq_left hIrr]
  have haux : @chiMultiPKaux K _ _ _ P M U ⟨hIrr⟩ (charPAdjoinRootK P) (fintypeAdjoinRootK P) x =
      chiMultiPKaux P M U x := by
    cases Subsingleton.elim (fintypeAdjoinRootK P) ‹Fintype (AdjoinRoot P)›
    cases Subsingleton.elim (charPAdjoinRootK P) ‹CharP (AdjoinRoot P) 2›
    rfl
  rw [haux]; unfold chiMultiPKaux chiAbstractWithOffsetK poleCoordK; dsimp only
  split_ifs with hc
  · rfl
  · congr 1; unfold localPhiSimpleK; rw [← map_sum (trEF2 P)]; congr 1
    unfold poleSetK; rw [Finset.sum_image (fun a ha b hb h => heta_inj ha hb h)]
    refine Finset.sum_congr rfl (fun v hv => ?_)
    rw [hsMap_spec v hv]; unfold etaLocalK; simp only [map_add]; congr 1; congr 1; ring

/-- **Polynomial-ring lift of the `(k+1)`-step local Walsh bound** to `localWalshK` at any good
simple prime `P ∥ M` over `K[X]`. -/
theorem abs_localWalshK_deltaList_chiMultiPK_le {P M : K[X]} {U : Finset K[X]}
    (hP : P.Monic) (hIrr : Irreducible P) (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M)
    (hUinj : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))
    (ds : List (K[X] × K[X])) (δk : K[X] × K[X])
    (hku : P ∣ frobNormMapK δk) (hks : ¬ P ∣ δk.2)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hne : (iterSymmDiff (ds.map (poleCoordK P)) (poleSetK P U)).Nonempty) (u v : K[X]) :
    |localWalshK P (deltaList (ds ++ [δk]) (chiMultiPK M U P)) u v| ≤
      2 ^ (ds.length + 1) * (U.card : ℤ) * (qK K : ℤ) ^ P.natDegree := by
  have hD_ne : AdjoinRoot.mk P P.derivative ≠ 0 := by
    intro hz; have hPd := AdjoinRoot.mk_eq_zero.mp hz
    have hP'0 : P.derivative ≠ 0 := fun h0 => by
      have hB0 : split1K P = 0 := sq_eq_zero_iff.mp (by rw [← derivative_eq_split1K_sq, h0])
      have hPsq : P = split0K P * split0K P := by
        have h := frobenius_split_exists_K P
        rw [hB0, zero_pow (by decide), mul_zero, add_zero, sq] at h; exact h
      exact hIrr.not_isUnit (hPsq ▸ ((hIrr.isUnit_or_isUnit hPsq).elim id id).mul
        ((hIrr.isUnit_or_isUnit hPsq).elim id id))
    have hlt := Polynomial.natDegree_derivative_lt (Irreducible.natDegree_pos hIrr).ne'
    have hle := Polynomial.natDegree_le_of_dvd hPd hP'0; omega
  set p₁ : AdjoinRoot P := AdjoinRoot.mk P u / AdjoinRoot.mk P P.derivative
  set p₂ : AdjoinRoot P := AdjoinRoot.mk P v / AdjoinRoot.mk P P.derivative
  obtain ⟨sMap, hcardU, hchi_eq⟩ := chiMultiPK_eq_chiAbstractK (M := M) hIrr hUinj
  let mkPair : (K[X] × K[X]) → (AdjoinRoot P × AdjoinRoot P) :=
    fun x => (AdjoinRoot.mk P x.1, AdjoinRoot.mk P x.2)
  have hdelta_eq : ∀ (l : List (K[X] × K[X])) (x : K[X] × K[X]),
      deltaList l (chiMultiPK M U P) x =
        deltaList (l.map mkPair) (chiAbstractWithOffsetK (trEF2 P) (dLocalK P M)
          (sigmaRootK P) (poleSetK P U) sMap) (mkPair x) := by
    intro l
    have hgen : ∀ (f : (K[X] × K[X]) → ℤ) (g : (AdjoinRoot P × AdjoinRoot P) → ℤ),
        (∀ y, f y = g (mkPair y)) → ∀ y, deltaList l f y = deltaList (l.map mkPair) g (mkPair y) := by
      induction l with
      | nil => intro _ _ hfg y; exact hfg y
      | cons d l' ih =>
        intro f g hfg y; simp only [List.map_cons, deltaList_cons]
        exact ih (deltaOne d f) (deltaOne (mkPair d) g)
          (fun z => by unfold deltaOne; rw [hfg z, hfg (z + d)]; rfl) y
    exact hgen (chiMultiPK M U P) _ hchi_eq
  have hchar_eq : ∀ a b : K[X],
      resCharK P (u * a + v * b) =
        Part1.signZ2 (trEF2 P (p₁ * AdjoinRoot.mk P a + p₂ * AdjoinRoot.mk P b)) := fun a b => by
    unfold resCharK; congr 1
    rw [resInfK_eq_trEF2 hP hD_ne]; congr 1
    simp only [map_add, map_mul, p₁, p₂]; field_simp [hD_ne]
  have hbridge : localWalshK P (deltaList (ds ++ [δk]) (chiMultiPK M U P)) u v =
      walsh2K (trEF2 P) (deltaList (ds.map mkPair ++ [mkPair δk])
        (chiAbstractWithOffsetK (trEF2 P) (dLocalK P M) (sigmaRootK P) (poleSetK P U) sMap)) (p₁, p₂) := by
    unfold localWalshK walsh2K; rw [Fintype.sum_prod_type]
    let : Fintype (Polynomial.degreeLT K P.natDegree) := fintypeDegreeLTK K P.natDegree
    have hpt : ∀ (a b : Polynomial.degreeLT K P.natDegree),
        deltaList (ds ++ [δk]) (chiMultiPK M U P) (a.1, b.1) * resCharK P (u * a.1 + v * b.1) =
        deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffsetK (trEF2 P) (dLocalK P M) (sigmaRootK P) (poleSetK P U) sMap)
          (AdjoinRoot.mk P a.1, AdjoinRoot.mk P b.1) *
          Part1.signZ2 (trEF2 P (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1)) := fun a b => by
      rw [hchar_eq]; congr 1; simpa [mkPair] using hdelta_eq (ds ++ [δk]) (a.1, b.1)
    simp_rw [hpt]
    have hinner : ∀ a : Polynomial.degreeLT K P.natDegree,
        (∑ b : Polynomial.degreeLT K P.natDegree,
          deltaList (ds.map mkPair ++ [mkPair δk])
            (chiAbstractWithOffsetK (trEF2 P) (dLocalK P M) (sigmaRootK P) (poleSetK P U) sMap)
            (AdjoinRoot.mk P a.1, AdjoinRoot.mk P b.1) *
            Part1.signZ2 (trEF2 P (p₁ * AdjoinRoot.mk P a.1 + p₂ * AdjoinRoot.mk P b.1))) =
        ∑ b : AdjoinRoot P,
          deltaList (ds.map mkPair ++ [mkPair δk])
            (chiAbstractWithOffsetK (trEF2 P) (dLocalK P M) (sigmaRootK P) (poleSetK P U) sMap)
            (AdjoinRoot.mk P a.1, b) * Part1.signZ2 (trEF2 P (p₁ * AdjoinRoot.mk P a.1 + p₂ * b)) := fun a =>
      sum_degreeLTK_adjoinRoot hP (fun z =>
        deltaList (ds.map mkPair ++ [mkPair δk])
          (chiAbstractWithOffsetK (trEF2 P) (dLocalK P M) (sigmaRootK P) (poleSetK P U) sMap)
          (AdjoinRoot.mk P a.1, z) * Part1.signZ2 (trEF2 P (p₁ * AdjoinRoot.mk P a.1 + p₂ * z)))
    simp_rw [hinner]
    exact sum_degreeLTK_adjoinRoot hP (fun z => ∑ b : AdjoinRoot P,
      deltaList (ds.map mkPair ++ [mkPair δk])
        (chiAbstractWithOffsetK (trEF2 P) (dLocalK P M) (sigmaRootK P) (poleSetK P U) sMap)
        (z, b) * Part1.signZ2 (trEF2 P (p₁ * z + p₂ * b)))
  rw [hbridge]
  have hD : dLocalK P M ≠ 0 := dLocalK_ne_zero hP1 hP2
  have hku' : (mkPair δk).1 + (sigmaRootK P) ^ 2 * (mkPair δk).2 = 0 :=
    (poleCoordK_eq_zero_iff P δk).mpr hku
  have hks' : (mkPair δk).2 ≠ 0 := fun h0 => hks (AdjoinRoot.mk_eq_zero.mp h0)
  have hmap_eq : (ds.map mkPair).map (fun d => d.1 + (sigmaRootK P) ^ 2 * d.2) =
      ds.map (poleCoordK P) := by rw [List.map_map]; rfl
  have hbound := lem_gen_kplus1_walsh_cor_Fq (trEF2 P) (trEF2_sq P hP) (trEF2_ne_zero P hP)
    (dLocalK P M) (sigmaRootK P) hD (poleSetK P U) sMap (ds.map mkPair) (mkPair δk)
    hku' hks' (by rwa [hmap_eq]) (p₁, p₂)
  rw [List.length_map, card_adjoinRootK P, Nat.cast_pow, hcardU] at hbound
  exact hbound

end ResidueFourier

end Char2Chowla.Part27a3B
