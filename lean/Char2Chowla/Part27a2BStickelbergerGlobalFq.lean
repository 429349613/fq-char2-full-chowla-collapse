/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27a2AResidueAndLagrangeFq
import Mathlib.FieldTheory.SplittingField.Construction

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27a2B: Pure Characteristic-2 Berlekamp–Dalén Theorem & Global `muK`–`phiDFK` Closure over `K[X]`

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`):
1. Pure characteristic-2 Berlekamp–Dalén Frobenius-shift theorem (`dalen_finset_frob_shift`):
   for every monic squarefree `F ∈ K[X]` splitting in a finite extension `L / K` with root
   square-roots `Γ : Finset L`, there exists `β ∈ L` with `β² + β = (dalenZFinset Γ)²` and
   `β^{qK K} + β = ((F.natDegree - (irredSuppK F).card : ℕ) : L)`.
2. Global trace identity (`berlekamp_dalen_global_trace`) combining `Part27a2A.lagrange_newton_residue_identity`
   and Cauchy's residue split on `ℙ¹` with zero Witt-vector or `ZMod 8` machinery.
3. Single-factor Double-Frobenius phase theorems over `K[X]`:
   - `muK_frob_single_odd` (constant `oddInfSignK K m`),
   - `muK_frob_single_even` (sub-box constant `evenInfSignK F₀_base F₁` for any nonzero `lc(F₁)`).

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part27a2B

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open scoped Classical

/-! ## §1. Pure Characteristic-2 Berlekamp–Dalén Frobenius-Shift Theorem -/

section BerlekampDalen

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Ordered-pair Berlekamp–Dalén sum `β(α) = ∑_{i < j} α_i / (α_i + α_j)` in `L`. -/
noncomputable def dalenBeta {L : Type*} [Field L] {n : ℕ} (α : Fin n → L) : L :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then α i / (α i + α j) else 0

private theorem sum_pow_char2 {L : Type*} [Field L] [CharP L 2] {ι : Type*} (s : Finset ι)
    (f : ι → L) (k : ℕ) :
    (∑ x ∈ s, f x) ^ (2 ^ k) = ∑ x ∈ s, (f x) ^ (2 ^ k) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_pow (pow_ne_zero k (by decide))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_pow_char_pow, ih, Finset.sum_insert ha]

private theorem sum_pow_qK {L : Type*} [Field L] [CharP L 2] {ι : Type*} (s : Finset ι)
    (f : ι → L) :
    (∑ x ∈ s, f x) ^ (qK K) = ∑ x ∈ s, (f x) ^ (qK K) := by
  rw [qK_eq_two_pow_rankK]
  exact sum_pow_char2 s f (rankK K)

private theorem pow_qK_injective {L : Type*} [Field L] [CharP L 2] :
    Function.Injective (fun x : L => x ^ qK K) := by
  intro x y hxy
  rw [qK_eq_two_pow_rankK] at hxy
  have hiter : ∀ k : ℕ, ∀ a b : L, a ^ (2 ^ k) = b ^ (2 ^ k) → a = b := fun k => by
    induction k with
    | zero => intro a b h; simpa using h
    | succ k ih =>
      intro a b h
      rw [pow_succ, pow_mul, pow_mul] at h
      have hsq := (frobenius_inj L 2) (by simpa [frobenius_def] using h)
      exact ih a b hsq
  exact hiter (rankK K) x y hxy

private theorem eval_map_pow_qK {L : Type*} [Field L] [CharP L 2] [Algebra K L]
    (P : K[X]) (x : L) :
    (P.map (algebraMap K L)).eval (x ^ qK K) = ((P.map (algebraMap K L)).eval x) ^ qK K := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, Polynomial.eval_add, hp, hq]
    rw [qK_eq_two_pow_rankK, add_pow_char_pow]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_pow]
    rw [← map_pow, pow_qK_eq_self, ← pow_mul, mul_comm (qK K) n, pow_mul]

private theorem dalenBeta_sq_add_self {L : Type*} [Field L] [CharP L 2] {n : ℕ}
    (γ : Fin n → L) (hγ : Function.Injective γ) :
    (dalenBeta (fun i => γ i ^ 2)) ^ 2 + dalenBeta (fun i => γ i ^ 2) =
      (dalenZFinset (Finset.univ.image γ)) ^ 2 := by
  have hsq_sum : ∀ (s : Finset (Fin n)) (f : Fin n → L), (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 :=
    fun s f => by simpa using sum_pow_char2 s f 1
  unfold dalenBeta
  rw [hsq_sum]
  simp_rw [hsq_sum, ← Finset.sum_add_distrib]
  have hpt : ∀ i j : Fin n,
      (if i < j then γ i ^ 2 / (γ i ^ 2 + γ j ^ 2) else (0 : L)) ^ 2 +
      (if i < j then γ i ^ 2 / (γ i ^ 2 + γ j ^ 2) else 0) =
      if i < j then (γ i * γ j / (γ i + γ j) ^ 2) ^ 2 else 0 := fun i j => by
    split_ifs with hij
    · have hne : γ i ≠ γ j := fun h => ne_of_lt hij (hγ h)
      have hsum0 : γ i + γ j ≠ 0 := fun h0 => hne ((add_eq_zero_iff_eq_K (K := L)).mp h0)
      have hsq : γ i ^ 2 + γ j ^ 2 = (γ i + γ j) ^ 2 := (CharTwo.add_sq _ _).symm
      rw [hsq]
      have h2z : (2 : L) = 0 := two_eq_zero_K
      field_simp [hsum0]
      linear_combination (γ i ^ 4 + γ i ^ 3 * γ j) * h2z
    · simp
  simp_rw [hpt]
  unfold dalenZFinset
  rw [show (∑ p ∈ (Finset.univ.image γ).powersetCard 2, (∏ x ∈ p, x) / (∑ x ∈ p, x) ^ 2) ^ 2 =
      ∑ p ∈ (Finset.univ.image γ).powersetCard 2, ((∏ x ∈ p, x) / (∑ x ∈ p, x) ^ 2) ^ 2 from by
        simpa using sum_pow_char2 ((Finset.univ.image γ).powersetCard 2) _ 1]
  -- Bijection between {(i, j) : Fin n × Fin n | i < j} and (univ.image γ).powersetCard 2
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => {γ p.1, γ p.2}) ?_ ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair (fun h => ne_of_lt hlt (hγ h))⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_image_of_mem γ (Finset.mem_univ _)
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_image_of_mem γ (Finset.mem_univ _)
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hm1 : γ p₁.1 ∈ ({γ p₂.1, γ p₂.2} : Finset L) := heq ▸ Finset.mem_insert_self _ _
    have hm2 : γ p₁.2 ∈ ({γ p₂.1, γ p₂.2} : Finset L) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm1 with hA | hA
    · have ha : p₁.1 = p₂.1 := hγ hA
      rcases Finset.mem_insert.mp hm2 with hB | hB
      · exfalso; have := hγ hB; omega
      · have hb : p₁.2 = p₂.2 := hγ (Finset.mem_singleton.mp hB); exact Prod.ext ha hb
    · have ha : p₁.1 = p₂.2 := hγ (Finset.mem_singleton.mp hA)
      rcases Finset.mem_insert.mp hm2 with hB | hB
      · exfalso; have := hγ hB; omega
      · exfalso; have := hγ (Finset.mem_singleton.mp hB); omega
  · intro q hq
    obtain ⟨hqsub, hqcard⟩ := Finset.mem_powersetCard.mp hq
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hqcard
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hqsub (Finset.mem_insert_self a {b}))
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hqsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    · exact absurd rfl hab
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, Finset.pair_comm _ _⟩
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : γ p.1 ≠ γ p.2 := fun h => ne_of_lt hlt (hγ h)
    rw [Finset.prod_pair hne, Finset.sum_pair hne]

/-- Frobenius-shift telescope `(dalenBeta α)^(qK K) + dalenBeta α = (d - 1 : L)` for any
injective cyclic Frobenius orbit `α : Fin d → L`. -/
private theorem dalenBeta_frob_shift_cycle {L : Type*} [Field L] [CharP L 2] {d : ℕ}
    (hd_pos : 1 ≤ d) {α : Fin d → L} (hα_inj : Function.Injective α)
    (hα_pow : ∀ k : Fin d,
      (α k) ^ qK K = α (if hk : k.1 + 1 < d then ⟨k.1 + 1, hk⟩ else ⟨0, by omega⟩)) :
    (dalenBeta α) ^ qK K + dalenBeta α = ((d - 1 : ℕ) : L) := by
  unfold dalenBeta
  rw [sum_pow_qK (K := K)]
  simp_rw [sum_pow_qK (K := K)]
  let next : Fin d → Fin d := fun k =>
    if hk : k.1 + 1 < d then ⟨k.1 + 1, hk⟩ else ⟨0, by omega⟩
  have hterm_pow : ∀ i j : Fin d,
      (if i < j then α i / (α i + α j) else (0 : L)) ^ qK K =
      if i < j then α (next i) / (α (next i) + α (next j)) else 0 := fun i j => by
    split_ifs
    · rw [div_pow, qK_eq_two_pow_rankK, add_pow_char_pow, ← qK_eq_two_pow_rankK, hα_pow, hα_pow]
    · exact zero_pow (Nat.ne_of_gt qK_pos)
  simp_rw [hterm_pow]
  have hnext_bij : Function.Bijective next := by
    refine (Finite.injective_iff_bijective).mp (fun a b hab => ?_)
    dsimp only [next] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
    · exfalso; have := congrArg Fin.val hab; dsimp only at this; omega
    · exfalso; have := congrArg Fin.val hab; dsimp only at this; omega
    · exact Fin.ext (by omega)
  let eNext : Fin d ≃ Fin d := Equiv.ofBijective next hnext_bij
  have hsum1 : (∑ i : Fin d, ∑ j : Fin d, if i < j then α (next i) / (α (next i) + α (next j)) else 0) =
      ∑ i : Fin d, ∑ j : Fin d, if eNext.symm i < eNext.symm j then α i / (α i + α j) else 0 := by
    refine Fintype.sum_equiv eNext _ _ (fun i => Fintype.sum_equiv eNext _ _ (fun j => ?_))
    simp [eNext]
  rw [hsum1, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib]
  have hpair_diff : ∀ i j : Fin d,
      (if eNext.symm i < eNext.symm j then α i / (α i + α j) else (0 : L)) +
      (if i < j then α i / (α i + α j) else 0) =
      if i.1 = 0 ∧ 0 < j.1 then α i / (α i + α j)
      else if 0 < i.1 ∧ j.1 = 0 then α i / (α i + α j) else 0 := fun i j => by
    have hsym : ∀ k : Fin d, (eNext.symm k).1 = if k.1 = 0 then d - 1 else k.1 - 1 := fun k => by
      have h := eNext.apply_symm_apply k
      change next (eNext.symm k) = k at h
      dsimp only [next] at h
      split_ifs at h with h1
      · have hv := congrArg Fin.val h; dsimp only at hv
        rw [ite_eq_right (by omega)]; omega
      · have hv := congrArg Fin.val h; dsimp only at hv
        rw [ite_eq_left (by omega)]; omega
    have hlt_iff : eNext.symm i < eNext.symm j ↔
        (if i.1 = 0 then d - 1 else i.1 - 1) < (if j.1 = 0 then d - 1 else j.1 - 1) := by
      rw [Fin.lt_def, hsym i, hsym j]
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · have h1 : ¬ (eNext.symm i < eNext.symm j) := by
        rw [hlt_iff, ite_eq_left hi0, ite_eq_left hj0]; exact lt_irrefl _
      have h2 : ¬ (i < j) := by rw [Fin.lt_def]; omega
      simp [h1, h2, hi0, hj0]
    · have h1 : ¬ (eNext.symm i < eNext.symm j) := by
        rw [hlt_iff, ite_eq_left hi0, ite_eq_right hj0]; omega
      have h2 : i < j := by rw [Fin.lt_def]; omega
      simp [h1, h2, hi0, show 0 < j.1 by omega]
    · have h1 : eNext.symm i < eNext.symm j := by
        rw [hlt_iff, ite_eq_right hi0, ite_eq_left hj0]; omega
      have h2 : ¬ (i < j) := by rw [Fin.lt_def]; omega
      simp [h1, h2, hi0, hj0, show 0 < i.1 by omega]
    · have heq_lt : (eNext.symm i < eNext.symm j) ↔ (i < j) := by
        rw [hlt_iff, ite_eq_right hi0, ite_eq_right hj0, Fin.lt_def]; omega
      rw [show (if eNext.symm i < eNext.symm j then α i / (α i + α j) else (0 : L)) =
        if i < j then α i / (α i + α j) else 0 from by simp [heq_lt]]
      rw [add_self_K]; simp [hi0, hj0]
  simp_rw [hpair_diff]
  set z0 : Fin d := ⟨0, by omega⟩
  have hsplit_sum :
      (∑ i : Fin d, ∑ j : Fin d,
        if i.1 = 0 ∧ 0 < j.1 then α i / (α i + α j)
        else if 0 < i.1 ∧ j.1 = 0 then α i / (α i + α j) else 0) =
      ∑ j ∈ (Finset.univ : Finset (Fin d)).erase z0, (α z0 / (α z0 + α j) + α j / (α j + α z0)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
    have hz0 : (∑ j : Fin d,
        if z0.1 = 0 ∧ 0 < j.1 then α z0 / (α z0 + α j)
        else if 0 < z0.1 ∧ j.1 = 0 then α z0 / (α z0 + α j) else 0) =
        ∑ j ∈ (Finset.univ : Finset (Fin d)).erase z0, α z0 / (α z0 + α j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      simp only [z0, lt_self_iff_false, and_false, false_and, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 => (Finset.mem_erase.mp hj).1 (Fin.ext h0))
      simp [hjpos]
    have hrest : (∑ i ∈ (Finset.univ : Finset (Fin d)).erase z0, ∑ j : Fin d,
        if i.1 = 0 ∧ 0 < j.1 then α i / (α i + α j)
        else if 0 < i.1 ∧ j.1 = 0 then α i / (α i + α j) else 0) =
        ∑ i ∈ (Finset.univ : Finset (Fin d)).erase z0, α i / (α i + α z0) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0))
      rw [Finset.sum_eq_single z0]
      · simp [Nat.ne_of_gt hipos, hipos, z0]
      · intro j _ hjne
        have hjne0 : j.1 ≠ 0 := fun h0 => hjne (Fin.ext h0)
        simp [Nat.ne_of_gt hipos, hjne0]
      · intro h; exact absurd (Finset.mem_univ z0) h
    rw [hz0, hrest, ← Finset.sum_add_distrib]
  rw [hsplit_sum]
  have hone : ∀ j ∈ (Finset.univ : Finset (Fin d)).erase z0,
      α z0 / (α z0 + α j) + α j / (α j + α z0) = 1 := fun j hj => by
    have hne : α z0 + α j ≠ 0 := fun h0 =>
      (Finset.mem_erase.mp hj).1 (hα_inj ((add_eq_zero_iff_eq_K (K := L)).mp h0)).symm
    rw [add_comm (α j) (α z0), ← add_div, div_self hne]
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin]

/-- **Irreducible-factor Berlekamp–Dalén Frobenius-shift identity**:
For monic irreducible `P ∈ K[X]` of degree `d` splitting in a finite extension `L / K`,
its roots are `α_k = α₀^{q^k}` (`k : Fin d`) and `β(α)^q + β(α) = d - 1` in `L`. -/
private theorem dalen_irred_frob_shift {L : Type*} [Field L] [CharP L 2] [Fintype L] [Algebra K L]
    {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hSplit : Polynomial.Splits (P.map (algebraMap K L))) :
    ∃ (Γ : Finset L) (β : L),
      P.map (algebraMap K L) = ∏ g ∈ Γ, (Polynomial.X + Polynomial.C (g ^ 2)) ∧
      β ^ 2 + β = (dalenZFinset Γ) ^ 2 ∧
      β ^ (qK K) + β = ((P.natDegree - 1 : ℕ) : L) := by
  have hd_pos : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  set d := P.natDegree
  have hPmL : (P.map (algebraMap K L)).Monic := hPm.map (algebraMap K L)
  have hPdL : (P.map (algebraMap K L)).natDegree = d := hPm.natDegree_map (algebraMap K L)
  obtain ⟨m, hm⟩ := Polynomial.splits_iff_exists_multiset'.mp hSplit
  rw [hPmL.leadingCoeff, map_one, one_mul] at hm
  have hmcard : m.card = d := by
    have hdeg := congrArg Polynomial.natDegree hm
    rw [hPdL] at hdeg
    have hmp : (m.map (fun r => Polynomial.X + Polynomial.C r)).prod.natDegree = m.card := by
      clear hm hdeg
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
        have hm1 : (Polynomial.X + Polynomial.C a : L[X]).Monic := Polynomial.monic_X_add_C a
        have hm2 : (s.map (fun r => Polynomial.X + Polynomial.C r)).prod.Monic := by
          clear ih; induction s using Multiset.induction_on with
          | empty => simp [Polynomial.monic_one]
          | cons b t iht => rw [Multiset.map_cons, Multiset.prod_cons]; exact (Polynomial.monic_X_add_C b).mul iht
        rw [Polynomial.natDegree_mul hm1.ne_zero hm2.ne_zero, Polynomial.natDegree_X_add_C, ih]; omega
    omega
  obtain ⟨α₀, hα₀m⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < m.card)
  have hα₀_root : (P.map (algebraMap K L)).eval α₀ = 0 := by
    rw [hm, Polynomial.eval_multiset_prod]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr
      ⟨Polynomial.X + Polynomial.C α₀, Multiset.mem_map.mpr ⟨α₀, hα₀m, rfl⟩, by simp [add_self_K]⟩)
  -- Define α k = α₀ ^ (q^k) and γ k = sqrtK (α k)
  let α : Fin d → L := fun k => α₀ ^ (qK K ^ k.1)
  let γ : Fin d → L := fun k => sqrtK (K := L) (α k)
  have hα_root : ∀ k : Fin d, (P.map (algebraMap K L)).eval (α k) = 0 := fun k => by
    dsimp only [α]
    induction k.1 with
    | zero => simpa using hα₀_root
    | succ t ih => rw [pow_succ, pow_mul, eval_map_pow_qK, ih, zero_pow (Nat.ne_of_gt qK_pos)]
  -- Embed AdjoinRoot P into L sending root P ↦ α₀
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let φ : AdjoinRoot P →+* L := AdjoinRoot.lift (algebraMap K L) α₀ (by
    simpa [Polynomial.eval₂_eq_eval_map] using hα₀_root)
  have hφ_root : φ (AdjoinRoot.root P) = α₀ := AdjoinRoot.lift_root _
  have hφ_inj : Function.Injective φ := φ.injective
  have hα_cyc : α₀ ^ (qK K ^ d) = α₀ := by
    have hmf : Module.Finite K (AdjoinRoot P) := (AdjoinRoot.powerBasis hIrr.ne_zero).finite
    have hfinE : Finite (AdjoinRoot P) := Module.finite_of_finite K
    let _ : Fintype (AdjoinRoot P) := Fintype.ofFinite (AdjoinRoot P)
    have hfin : Module.finrank K (AdjoinRoot P) = d := by
      rw [PowerBasis.finrank (AdjoinRoot.powerBasis hIrr.ne_zero), AdjoinRoot.powerBasis_dim hIrr.ne_zero]
    have hcardE : Fintype.card (AdjoinRoot P) = qK K ^ d := by
      have h := Module.card_eq_pow_finrank (K := K) (V := AdjoinRoot P)
      simpa [qK, hfin] using h
    have hpowE : (AdjoinRoot.root P) ^ (qK K ^ d) = AdjoinRoot.root P := by
      rw [← hcardE]; exact FiniteField.pow_card _
    have h := congrArg φ hpowE
    rwa [map_pow, hφ_root] at h
  have hα_inj : Function.Injective α := by
    have hlt_contra : ∀ i j : Fin d, α i = α j → i.1 < j.1 → False := fun i j hij hlt => by
      have hpow_eq : (α₀ ^ (qK K ^ (j.1 - i.1))) ^ (qK K ^ i.1) = α₀ ^ (qK K ^ i.1) := by
        rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]; exact hij.symm
      have hiter_inj : ∀ t : ℕ, Function.Injective (fun x : L => x ^ (qK K ^ t)) := fun t => by
        induction t with
        | zero => intro a b h; simpa using h
        | succ t ih =>
          intro a b h; dsimp only at h; rw [pow_succ, pow_mul, pow_mul] at h
          exact ih (pow_qK_injective (K := K) h)
      have hfix : α₀ ^ (qK K ^ (j.1 - i.1)) = α₀ := hiter_inj i.1 hpow_eq
      have hfixE : (AdjoinRoot.root P) ^ (qK K ^ (j.1 - i.1)) = AdjoinRoot.root P :=
        hφ_inj (by rw [map_pow, hφ_root, hfix])
      have hdvd : P ∣ Polynomial.X ^ (qK K ^ (j.1 - i.1)) - Polynomial.X := by
        rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]; exact hfixE
      have hdiv := (irreducible_dvd_X_pow_q_pow_sub_X_iff hIrr (by omega)).mp hdvd
      have hle := Nat.le_of_dvd (by omega) hdiv
      omega
    intro i j hij
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd (hlt_contra i j hij hlt) id
    · exact Fin.ext heq
    · exact absurd (hlt_contra j i hij.symm hgt) id
  have hγ_inj : Function.Injective γ := fun i j h => hα_inj (sqrtK_injective (K := L) h)
  -- Hence P.map = ∏ k : Fin d, (X + C (α k)) = ∏ g ∈ univ.image γ, (X + C (g ^ 2))
  have hprod_α : P.map (algebraMap K L) = ∏ k : Fin d, (Polynomial.X + Polynomial.C (α k)) := by
    set Q := ∏ k : Fin d, (Polynomial.X + Polynomial.C (α k))
    have hQm : Q.Monic := Polynomial.monic_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)
    have hQd : Q.natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)]
      simp
    have hQdvd : Q ∣ P.map (algebraMap K L) := by
      have hgen : ∀ s : Finset (Fin d), (∏ k ∈ s, (Polynomial.X + Polynomial.C (α k))) ∣ P.map (algebraMap K L) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hcop : IsCoprime (Polynomial.X + Polynomial.C (α a)) (∏ k ∈ s, (Polynomial.X + Polynomial.C (α k))) := by
            refine IsCoprime.prod_right (fun k hk => ?_)
            have hne : α a + α k ≠ 0 := fun h0 =>
              ha ((hα_inj ((add_eq_zero_iff_eq_K (K := L)).mp h0)) ▸ hk)
            refine ⟨Polynomial.C (α a + α k)⁻¹, Polynomial.C (α a + α k)⁻¹, ?_⟩
            have hsum : (Polynomial.X + Polynomial.C (α a)) + (Polynomial.X + Polynomial.C (α k)) =
                Polynomial.C (α a + α k) := by
              rw [map_add]; calc Polynomial.X + Polynomial.C (α a) + (Polynomial.X + Polynomial.C (α k))
                  = (Polynomial.X + Polynomial.X) + (Polynomial.C (α a) + Polynomial.C (α k)) := by ring
                _ = Polynomial.C (α a) + Polynomial.C (α k) := by rw [add_self_polyK, zero_add]
            calc Polynomial.C (α a + α k)⁻¹ * (Polynomial.X + Polynomial.C (α a)) +
                  Polynomial.C (α a + α k)⁻¹ * (Polynomial.X + Polynomial.C (α k))
                = Polynomial.C (α a + α k)⁻¹ * Polynomial.C (α a + α k) := by rw [← mul_add, hsum]
              _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hne, map_one]
          have hd1 : Polynomial.X + Polynomial.C (α a) ∣ P.map (algebraMap K L) := by
            have hsub : Polynomial.X + Polynomial.C (α a) = Polynomial.X - Polynomial.C (α a) := by
              rw [sub_eq_add_polyK]
            rw [hsub, Polynomial.dvd_iff_isRoot]; exact hα_root a
          exact hcop.mul_dvd hd1 ih
      exact hgen Finset.univ
    obtain ⟨c, hc⟩ := hQdvd
    have hc_ne : c ≠ 0 := fun h0 => hPmL.ne_zero (by rw [hc, h0, mul_zero])
    have hc_deg : c.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hc
      rw [hPdL, Polynomial.natDegree_mul hQm.ne_zero hc_ne, hQd] at hdeg; omega
    have hcm : c.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hc
      rw [hPmL.leadingCoeff, Polynomial.leadingCoeff_mul, hQm.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    rw [hc, Polynomial.eq_one_of_monic_natDegree_zero hcm hc_deg, mul_one]
  refine ⟨Finset.univ.image γ, dalenBeta α, ?_, ?_, ?_⟩
  · rw [hprod_α, Finset.prod_image (fun i _ j _ h => hγ_inj h)]
    exact Finset.prod_congr rfl (fun k _ => by simp [γ])
  · have hαeq : α = fun i => γ i ^ 2 := funext (fun i => by simp [γ])
    rw [hαeq]; exact dalenBeta_sq_add_self γ hγ_inj
  · have hα_pow : ∀ k : Fin d,
        (α k) ^ qK K = α (if hk : k.1 + 1 < d then ⟨k.1 + 1, hk⟩ else ⟨0, by omega⟩) := fun k => by
      dsimp only [α]
      split_ifs with hk
      · rw [← pow_mul, ← pow_succ]
      · have hk_eq : k.1 + 1 = d := by omega
        rw [← pow_mul, ← pow_succ, hk_eq, hα_cyc]; simp
    exact dalenBeta_frob_shift_cycle (K := K) hd_pos hα_inj hα_pow

/-- Disjoint-union decomposition of `dalenZFinset`. -/
private theorem dalenZFinset_union_disjoint {L : Type*} [Field L]
    {Γ₁ Γ₂ : Finset L} (hdisj : Disjoint Γ₁ Γ₂) :
    dalenZFinset (Γ₁ ∪ Γ₂) =
      dalenZFinset Γ₁ + dalenZFinset Γ₂ + ∑ g₁ ∈ Γ₁, ∑ g₂ ∈ Γ₂, g₁ * g₂ / (g₁ + g₂) ^ 2 := by
  unfold dalenZFinset
  set P1 := Γ₁.powersetCard 2
  set P2 := Γ₂.powersetCard 2
  set P12 := (Γ₁ ×ˢ Γ₂).image (fun p => ({p.1, p.2} : Finset L))
  have hunion : (Γ₁ ∪ Γ₂).powersetCard 2 = P1 ∪ P2 ∪ P12 := by
    ext q; simp only [Finset.mem_powersetCard, Finset.mem_union, P1, P2, P12,
      Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨hqsub, hqcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hqcard
      have ha := Finset.mem_union.mp (hqsub (Finset.mem_insert_self a {b}))
      have hb := Finset.mem_union.mp (hqsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)))
      rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
      · exact Or.inl (Or.inl ⟨Finset.insert_subset_iff.mpr ⟨ha1, Finset.singleton_subset_iff.mpr hb1⟩, Finset.card_pair hab⟩)
      · exact Or.inr ⟨(a, b), ⟨ha1, hb2⟩, rfl⟩
      · exact Or.inr ⟨(b, a), ⟨hb1, ha2⟩, Finset.pair_comm b a⟩
      · exact Or.inl (Or.inr ⟨Finset.insert_subset_iff.mpr ⟨ha2, Finset.singleton_subset_iff.mpr hb2⟩, Finset.card_pair hab⟩)
    · rintro ((⟨hs, hc⟩ | ⟨hs, hc⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩)
      · exact ⟨hs.trans Finset.subset_union_left, hc⟩
      · exact ⟨hs.trans Finset.subset_union_right, hc⟩
      · have hab : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
        exact ⟨Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ ha,
          Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hb)⟩, Finset.card_pair hab⟩
  have hd12 : Disjoint P1 P2 := Finset.disjoint_left.mpr (fun q h1 h2 => by
    obtain ⟨a, _, _, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp h1).2
    exact Finset.disjoint_left.mp hdisj ((Finset.mem_powersetCard.mp h1).1 (Finset.mem_insert_self _ _))
      ((Finset.mem_powersetCard.mp h2).1 (Finset.mem_insert_self _ _)))
  have hd_cross : Disjoint (P1 ∪ P2) P12 := Finset.disjoint_left.mpr (fun q h1 h2 => by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    rcases Finset.mem_union.mp h1 with hq1 | hq2
    · exact Finset.disjoint_left.mp hdisj ((Finset.mem_powersetCard.mp hq1).1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))) hb
    · exact Finset.disjoint_left.mp hdisj ha ((Finset.mem_powersetCard.mp hq2).1 (Finset.mem_insert_self a {b})))
  rw [hunion, Finset.sum_union hd_cross, Finset.sum_union hd12]
  congr 1
  dsimp only [P12]
  rw [Finset.sum_image]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun g₁ hg₁ => Finset.sum_congr rfl (fun g₂ hg₂ => ?_))
    have hne : g₁ ≠ g₂ := fun h => Finset.disjoint_left.mp hdisj hg₁ (h ▸ hg₂)
    rw [Finset.prod_pair hne, Finset.sum_pair hne]
  · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    dsimp only at heq
    have ha1 := (Finset.mem_product.mp h1).1; have hb1 := (Finset.mem_product.mp h1).2
    have ha2 := (Finset.mem_product.mp h2).1; have hb2 := (Finset.mem_product.mp h2).2
    have hm1 : a₁ ∈ ({a₂, b₂} : Finset L) := heq ▸ Finset.mem_insert_self _ _
    have hm2 : b₁ ∈ ({a₂, b₂} : Finset L) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have ha_eq : a₁ = a₂ := by
      rcases Finset.mem_insert.mp hm1 with rfl | h
      · rfl
      · exfalso; exact Finset.disjoint_left.mp hdisj ha1 ((Finset.mem_singleton.mp h) ▸ hb2)
    have hb_eq : b₁ = b₂ := by
      rcases Finset.mem_insert.mp hm2 with h | h
      · exfalso; exact Finset.disjoint_left.mp hdisj (h ▸ ha2) hb1
      · exact Finset.mem_singleton.mp h
    exact Prod.ext ha_eq hb_eq

/-- **Composite Berlekamp–Dalén Frobenius-Shift Theorem**:
For any finite set `S` of monic irreducibles in `K[X]` whose product `F = ∏ P ∈ S, P` splits
in a finite extension `L / K` as `∏ g ∈ Γ, (X + g²)`, there exists `β ∈ L` with
`β² + β = (dalenZFinset Γ)²` and `β^{qK K} + β = ∑ P ∈ S, (P.natDegree - 1)`. -/
private theorem dalen_finset_frob_shift {L : Type*} [Field L] [CharP L 2] [Fintype L] [Algebra K L]
    (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hSplit : ∀ P ∈ S, Polynomial.Splits (P.map (algebraMap K L))) :
    ∃ (Γ : Finset L) (β : L),
      (∏ P ∈ S, P).map (algebraMap K L) = ∏ g ∈ Γ, (Polynomial.X + Polynomial.C (g ^ 2)) ∧
      β ^ 2 + β = (dalenZFinset Γ) ^ 2 ∧
      β ^ (qK K) + β = ((∑ P ∈ S, (P.natDegree - 1) : ℕ) : L) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅, 0, by simp, ?_, by simp [zero_pow (Nat.ne_of_gt qK_pos)]⟩
    unfold dalenZFinset
    have hpe : Finset.powersetCard 2 (∅ : Finset L) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr (by simp)
    rw [hpe]; simp
  | insert P S hPS ih =>
    have hPm := (hS P (Finset.mem_insert_self P S)).1
    have hPirr := (hS P (Finset.mem_insert_self P S)).2
    obtain ⟨Γ₁, β₁, hP_prod, hβ₁_sq, hβ₁_q⟩ :=
      dalen_irred_frob_shift hPm hPirr (hSplit P (Finset.mem_insert_self P S))
    obtain ⟨Γ₂, β₂, hS_prod, hβ₂_sq, hβ₂_q⟩ :=
      ih (fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)) (fun Q hQ => hSplit Q (Finset.mem_insert_of_mem hQ))
    -- Disjointness of Γ₁ and Γ₂ (coprimality of P and ∏ Q ∈ S, Q)
    have hdisj : Disjoint Γ₁ Γ₂ := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      have hcop : IsCoprime P (∏ Q ∈ S, Q) := by
        refine IsCoprime.prod_right (fun Q hQ => ?_)
        refine hPirr.coprime_iff_not_dvd.mpr (fun hdvd => ?_)
        have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
        have hQpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hS Q (Finset.mem_insert_of_mem hQ)).2
        exact hPS ((monic_prime_dvd_prime_eq hPm (hS Q (Finset.mem_insert_of_mem hQ)).1 hPpr hQpr hdvd) ▸ hQ)
      obtain ⟨U, V, hUV⟩ := hcop
      have hmap := congrArg (Polynomial.map (algebraMap K L)) hUV
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one] at hmap
      have hev := congrArg (Polynomial.eval (g ^ 2)) hmap
      have h1 : (P.map (algebraMap K L)).eval (g ^ 2) = 0 := by
        rw [hP_prod, Polynomial.eval_prod]; exact Finset.prod_eq_zero hg1 (by simp [add_self_K])
      have h2 : ((∏ Q ∈ S, Q).map (algebraMap K L)).eval (g ^ 2) = 0 := by
        rw [hS_prod, Polynomial.eval_prod]; exact Finset.prod_eq_zero hg2 (by simp [add_self_K])
      simp [h1, h2] at hev
    -- Cross term C = ∑ g₁ ∈ Γ₁, ∑ g₂ ∈ Γ₂, g₁² / (g₁² + g₂²) is FIXED by x ↦ x^(qK K)!
    set C : L := ∑ g₁ ∈ Γ₁, ∑ g₂ ∈ Γ₂, g₁ ^ 2 / (g₁ ^ 2 + g₂ ^ 2)
    have hC_fix : C ^ qK K = C := by
      -- x ↦ x^(qK K) permutes Γ₁ (roots of P) and Γ₂ (roots of ∏ S)
      have hperm : ∀ (F : K[X]) (Γ : Finset L),
          F.map (algebraMap K L) = ∏ g ∈ Γ, (Polynomial.X + Polynomial.C (g ^ 2)) →
          Γ.image (fun g => g ^ qK K) = Γ := fun F Γ hF => by
        refine Finset.eq_of_subset_of_card_le ?_ (by
          rw [Finset.card_image_of_injective Γ (pow_qK_injective (K := K))])
        intro y hy
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hy
        have hroot : (F.map (algebraMap K L)).eval (g ^ 2) = 0 := by
          rw [hF, Polynomial.eval_prod]; exact Finset.prod_eq_zero hg (by simp [add_self_K])
        have hrootq : (F.map (algebraMap K L)).eval ((g ^ qK K) ^ 2) = 0 := by
          rw [← pow_mul, mul_comm, pow_mul, eval_map_pow_qK, hroot, zero_pow (Nat.ne_of_gt qK_pos)]
        rw [hF, Polynomial.eval_prod] at hrootq
        obtain ⟨g', hg', h0⟩ := Finset.prod_eq_zero_iff.mp hrootq
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h0
        have heq_sq := (add_eq_zero_iff_eq_K (K := L)).mp h0
        have heq : g ^ qK K = g' := (frobenius_inj L 2) (by simpa [frobenius_def] using heq_sq)
        exact heq ▸ hg'
      have hP1 := hperm P Γ₁ hP_prod
      have hP2 := hperm (∏ Q ∈ S, Q) Γ₂ hS_prod
      dsimp only [C]
      rw [sum_pow_qK (K := K)]
      simp_rw [sum_pow_qK (K := K)]
      have hstep : ∀ g₁ g₂ : L, (g₁ ^ 2 / (g₁ ^ 2 + g₂ ^ 2)) ^ qK K =
          (g₁ ^ qK K) ^ 2 / ((g₁ ^ qK K) ^ 2 + (g₂ ^ qK K) ^ 2) := fun g₁ g₂ => by
        rw [div_pow, qK_eq_two_pow_rankK, add_pow_char_pow, ← qK_eq_two_pow_rankK]
        simp only [← pow_mul, mul_comm 2 (qK K)]
      simp_rw [hstep]
      conv_rhs => rw [← hP1]
      rw [Finset.sum_image (fun a _ b _ h => pow_qK_injective (K := K) h)]
      refine Finset.sum_congr rfl (fun g₁ _ => ?_)
      conv_rhs => rw [← hP2]
      rw [Finset.sum_image (fun a _ b _ h => pow_qK_injective (K := K) h)]
    have hC_sq : C ^ 2 + C = ∑ g₁ ∈ Γ₁, ∑ g₂ ∈ Γ₂, (g₁ * g₂ / (g₁ + g₂) ^ 2) ^ 2 := by
      dsimp only [C]
      have hsq : ∀ (s : Finset L) (f : L → L), (∑ x ∈ s, f x) ^ 2 = ∑ x ∈ s, (f x) ^ 2 :=
        fun s f => by simpa using sum_pow_char2 s f 1
      rw [hsq]; simp_rw [hsq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun g₁ hg₁ => Finset.sum_congr rfl (fun g₂ hg₂ => ?_))
      have hne : g₁ ≠ g₂ := fun h => Finset.disjoint_left.mp hdisj hg₁ (h ▸ hg₂)
      have h0 : g₁ + g₂ ≠ 0 := fun h => hne ((add_eq_zero_iff_eq_K (K := L)).mp h)
      rw [show g₁ ^ 2 + g₂ ^ 2 = (g₁ + g₂) ^ 2 from (CharTwo.add_sq g₁ g₂).symm]
      have h2z : (2 : L) = 0 := two_eq_zero_K
      field_simp [h0]; linear_combination (g₁ ^ 4 + g₁ ^ 3 * g₂) * h2z
    -- Split dalenZFinset (Γ₁ ∪ Γ₂) = dalenZFinset Γ₁ + dalenZFinset Γ₂ + cross pairs
    have hZ_union := dalenZFinset_union_disjoint hdisj
    refine ⟨Γ₁ ∪ Γ₂, β₁ + β₂ + C, ?_, ?_, ?_⟩
    · rw [Finset.prod_insert hPS, Polynomial.map_mul, hP_prod, hS_prod, Finset.prod_union hdisj]
    · rw [hZ_union, CharTwo.add_sq, CharTwo.add_sq, CharTwo.add_sq, CharTwo.add_sq]
      have hcross_sq : (∑ g₁ ∈ Γ₁, ∑ g₂ ∈ Γ₂, g₁ * g₂ / (g₁ + g₂) ^ 2) ^ 2 =
          ∑ g₁ ∈ Γ₁, ∑ g₂ ∈ Γ₂, (g₁ * g₂ / (g₁ + g₂) ^ 2) ^ 2 := by
        have hsq : ∀ (s : Finset L) (f : L → L), (∑ x ∈ s, f x) ^ 2 = ∑ x ∈ s, (f x) ^ 2 :=
          fun s f => by simpa using sum_pow_char2 s f 1
        rw [hsq]; simp_rw [hsq]
      rw [hcross_sq, ← hC_sq, ← hβ₁_sq, ← hβ₂_sq]; ring
    · rw [qK_eq_two_pow_rankK, add_pow_char_pow, add_pow_char_pow, ← qK_eq_two_pow_rankK,
        Finset.sum_insert hPS, Nat.cast_add]
      calc β₁ ^ qK K + β₂ ^ qK K + C ^ qK K + (β₁ + β₂ + C)
          = (β₁ ^ qK K + β₁) + (β₂ ^ qK K + β₂) + (C ^ qK K + C) := by ring
        _ = ((P.natDegree - 1 : ℕ) : L) + ((∑ Q ∈ S, (Q.natDegree - 1) : ℕ) : L) + 0 := by
            rw [hβ₁_q, hβ₂_q, hC_fix, add_self_K]
        _ = ((P.natDegree - 1 : ℕ) : L) + ((∑ Q ∈ S, (Q.natDegree - 1) : ℕ) : L) := add_zero _

end BerlekampDalen

/-! ## §2. Global Stickelberger–Berlekamp–Double-Frobenius Closure -/

section GlobalClosure

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- Lagrange–Newton image of `resInfK (numPsiK F₀ F₁ * V) F` in a splitting field `L`. -/
private theorem berlekamp_resInfK_map_eq {L : Type*} [Field L] [CharP L 2] (ι : K →+* L)
    {F₀ F₁ U V : K[X]} {Γ : Finset L}
    (hbez : U * (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) + V * F₁ ^ 2 = 1)
    (hF_lin : (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).map ι = ∏ g ∈ Γ, (Polynomial.X + Polynomial.C (g ^ 2)))
    (hΓ_card : Γ.card = (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).natDegree) :
    ι (resInfK (numPsiK F₀ F₁ * V) (F₀ ^ 2 + Polynomial.X * F₁ ^ 2)) =
      dalenZFinset Γ +
        ((Nat.choose (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).natDegree 2 +
          Nat.choose (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).natDegree 3 +
          Nat.choose (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).natDegree 4 : ℕ) : L) := by
  set F := F₀ ^ 2 + Polynomial.X * F₁ ^ 2
  have hF0F1_map : (F₀.map ι) ^ 2 + Polynomial.X * (F₁.map ι) ^ 2 =
      ∏ g ∈ Γ, (Polynomial.X + Polynomial.C (g ^ 2)) := by
    have h : F.map ι = (F₀.map ι) ^ 2 + Polynomial.X * (F₁.map ι) ^ 2 := by
      dsimp only [F]; simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    rw [← h, hF_lin]
  rw [resInfK_map ι, Polynomial.map_mul, hF_lin]
  have hnum_map : (numPsiK F₀ F₁).map ι = numPsiK (F₀.map ι) (F₁.map ι) := by
    unfold numPsiK; simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.derivative_map]
  rw [hnum_map]
  have hsq_inj : Function.Injective (fun g : L => g ^ 2) := fun a b h =>
    (frobenius_inj L 2) (by simpa [frobenius_def] using h)
  have hprod_im : (∏ g ∈ Γ, (Polynomial.X + Polynomial.C (g ^ 2))) =
      ∏ r ∈ Γ.image (fun g => g ^ 2), (Polynomial.X + Polynomial.C r) :=
    (Finset.prod_image (f := fun r => Polynomial.X + Polynomial.C r) (fun a _ b _ h => hsq_inj h)).symm
  rw [hprod_im, resInfK_prod_linear_char2, Finset.sum_image (fun a _ b _ h => hsq_inj h)]
  have hterm : ∀ g ∈ Γ,
      (numPsiK (F₀.map ι) (F₁.map ι) * V.map ι).eval (g ^ 2) /
        (∏ r' ∈ (Γ.image (fun x => x ^ 2)).erase (g ^ 2), (g ^ 2 + r')) =
      (numPsiK (F₀.map ι) (F₁.map ι)).eval (g ^ 2) / ((F₁.map ι).eval (g ^ 2)) ^ 4 := fun g hg => by
    have hder_eq : (F.map ι).derivative.eval (g ^ 2) =
        ∏ r' ∈ (Γ.image (fun x => x ^ 2)).erase (g ^ 2), (g ^ 2 + r') := by
      have hfac : F.map ι = (∏ r' ∈ (Γ.image (fun x => x ^ 2)).erase (g ^ 2),
          (Polynomial.X + Polynomial.C r')) * (Polynomial.X + Polynomial.C (g ^ 2)) := by
        rw [hF_lin, hprod_im]
        exact (Finset.prod_erase_mul (Γ.image (fun x => x ^ 2)) (fun r => Polynomial.X + Polynomial.C r)
          (Finset.mem_image_of_mem _ hg)).symm
      rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, add_self_K, mul_zero, zero_add,
        Polynomial.eval_one, mul_one, Polynomial.eval_prod]
      exact Finset.prod_congr rfl (fun r' _ => by simp)
    have hder_F1 : (F.map ι).derivative = (F₁.map ι) ^ 2 := by
      rw [show F.map ι = (F₀.map ι) ^ 2 + Polynomial.X * (F₁.map ι) ^ 2 from by rw [hF_lin, ← hF0F1_map]]
      exact Char2Chowla.Part1.frobenius_split_derivative (F₀.map ι) (F₁.map ι)
    have hF1_prod : (∏ r' ∈ (Γ.image (fun x => x ^ 2)).erase (g ^ 2), (g ^ 2 + r')) =
        ((F₁.map ι).eval (g ^ 2)) ^ 2 := by
      rw [← hder_eq, hder_F1, Polynomial.eval_pow]
    have hV_ev : (V.map ι).eval (g ^ 2) * ((F₁.map ι).eval (g ^ 2)) ^ 2 = 1 := by
      have hm := congrArg (fun p => (p.map ι).eval (g ^ 2)) hbez
      have hFg0 : ((F₀ ^ 2 + Polynomial.X * F₁ ^ 2).map ι).eval (g ^ 2) = 0 := by
        change (F.map ι).eval (g ^ 2) = 0
        rw [hF_lin, Polynomial.eval_prod]; exact Finset.prod_eq_zero hg (by simp [add_self_K])
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_one, hFg0, mul_zero, zero_add] at hm
      exact hm
    have hF1_ne : (F₁.map ι).eval (g ^ 2) ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide), mul_zero] at hV_ev; exact zero_ne_one hV_ev
    have hV_eq : (V.map ι).eval (g ^ 2) = (((F₁.map ι).eval (g ^ 2)) ^ 2)⁻¹ := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hF1_ne)
      rw [hV_ev, inv_mul_cancel₀ (pow_ne_zero 2 hF1_ne)]
    rw [hF1_prod, Polynomial.eval_mul, hV_eq]; field_simp [hF1_ne]
  rw [Finset.sum_congr rfl hterm, lagrange_newton_residue_identity (F₀.map ι) (F₁.map ι) Γ hF0F1_map, hΓ_card]

/-- **Global Stickelberger–Berlekamp–Double-Frobenius Trace Identity**:
For monic squarefree `F = F₀² + X F₁²` (`F₁ ≠ 0`) with `U * F + V * F₁² = 1`:
`trK (resInfK (numPsiK F₀ F₁ * V) F + (cnConst F.natDegree : K)) = ((F.natDegree - (irredSuppK F).card : ℕ) : ZMod 2)`. -/
theorem berlekamp_dalen_global_trace {F₀ F₁ U V : K[X]}
    (hFm : (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).Monic)
    (hFsf : Squarefree (F₀ ^ 2 + Polynomial.X * F₁ ^ 2))
    (hbez : U * (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) + V * F₁ ^ 2 = 1) :
    let F := F₀ ^ 2 + Polynomial.X * F₁ ^ 2
    trK (resInfK (numPsiK F₀ F₁ * V) F) +
        (if cnConst F.natDegree = 1 then trK (1 : K) else 0) =
      ((F.natDegree - (irredSuppK F).card : ℕ) : ZMod 2) := by
  intro F
  -- Work in the finite splitting field L = F.SplittingField
  set L := Polynomial.SplittingField F
  let _ : Fintype L := Fintype.ofFinite L
  let _ : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  have hF_prod : F = ∏ P ∈ irredSuppK F, P := by
    have hFm' : F.Monic := hFm
    conv_lhs => rw [monic_eq_prod_irredSuppK hFm']
    refine Finset.prod_congr rfl (fun P hP => ?_)
    have hpos := multK_pos_of_mem_irredSuppK hP
    have hle1 : multK F P = 1 := by
      by_contra hne
      have hP2 : P ^ 2 ∣ F := (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hP)
        (prime_of_mem_irredSuppK hP) hFm'.ne_zero 2).mpr (by omega)
      rw [sq] at hP2
      exact (irreducible_of_mem_irredSuppK hP).not_isUnit (hFsf P hP2)
    rw [hle1, pow_one]
  have hSplitF : Polynomial.Splits (F.map (algebraMap K L)) := Polynomial.SplittingField.splits F
  have hSplitP : ∀ P ∈ irredSuppK F, Polynomial.Splits (P.map (algebraMap K L)) := fun P hP => by
    have hPdvd : P ∣ F := by rw [hF_prod]; exact Finset.dvd_prod_of_mem id hP
    exact Polynomial.Splits.of_dvd hSplitF
      (Polynomial.map_ne_zero_iff (algebraMap K L).injective |>.mpr hFm.ne_zero)
      (Polynomial.map_dvd (algebraMap K L) hPdvd)
  obtain ⟨Γ, β, hF_lin, hβ_sq, hβ_q⟩ := dalen_finset_frob_shift (K := K) (L := L)
    (irredSuppK F) (fun P hP => ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP⟩) hSplitP
  rw [← hF_prod] at hF_lin
  have hΓ_card : Γ.card = F.natDegree := by
    have hdeg := congrArg Polynomial.natDegree hF_lin
    rw [hFm.natDegree_map (algebraMap K L),
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_add_C _)] at hdeg
    simp only [Polynomial.natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
    exact hdeg.symm
  -- Compute algebraMap K L (resInfK (numPsiK F₀ F₁ * V) F) via Lagrange-Newton!
  set ι := algebraMap K L
  have hres_map := berlekamp_resInfK_map_eq ι hbez hF_lin hΓ_card
  -- Now set zK ∈ K so that ι zK = dalenZFinset Γ, and take trK!
  set cK : K := if cnConst F.natDegree = 1 then (1 : K) else 0
  have hcK_map : ι cK = ((Nat.choose F.natDegree 2 + Nat.choose F.natDegree 3 + Nat.choose F.natDegree 4 : ℕ) : L) := by
    have hnat : ∀ N : ℕ, (N : L) = if ((N : ZMod 2)) = 1 then (1 : L) else 0 := fun N => by
      rcases Nat.even_or_odd N with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have hL : ((t + t : ℕ) : L) = 0 := by rw [Nat.cast_add, add_self_K]
        have hZ : ((t + t : ℕ) : ZMod 2) = 0 := by rw [Nat.cast_add, CharTwo.add_self_eq_zero]
        rw [hL, hZ]; simp
      · have hL : ((2 * t + 1 : ℕ) : L) = 1 := by
          rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : L) = 0 from by simpa using two_eq_zero_K (K := L),
            zero_mul, zero_add, Nat.cast_one]
        have hZ : ((2 * t + 1 : ℕ) : ZMod 2) = 1 := by
          rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add, Nat.cast_one]
        rw [hL, hZ]; simp
    dsimp only [cK]
    rw [hnat]
    have hcn : cnConst F.natDegree =
        ((Nat.choose F.natDegree 2 + Nat.choose F.natDegree 3 + Nat.choose F.natDegree 4 : ℕ) : ZMod 2) := by
      unfold cnConst; push_cast; rfl
    rw [← hcn]
    split_ifs <;> simp
  set zK : K := resInfK (numPsiK F₀ F₁ * V) F + cK
  have hzK_map : ι zK = dalenZFinset Γ := by
    dsimp only [zK]; rw [map_add, hres_map, hcK_map, add_assoc, add_self_K, add_zero]
  -- Telescope: algebraMap (ZMod 2) L (trK zK) = β^(qK K) + β = ∑ (deg P - 1) = F.natDegree - |irredSuppK F|!
  have htr_eq : trK zK = ((∑ P ∈ irredSuppK F, (P.natDegree - 1) : ℕ) : ZMod 2) := by
    let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
    let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
    apply FaithfulSMul.algebraMap_injective (ZMod 2) L
    have hcomp : algebraMap (ZMod 2) L (trK zK) = ι (algebraMap (ZMod 2) K (trK zK)) := by
      have hring : (algebraMap (ZMod 2) L) = ι.comp (algebraMap (ZMod 2) K) :=
        Subsingleton.elim _ _
      exact RingHom.congr_fun hring (trK zK)
    rw [hcomp, ← trK_sq zK, algebraMap_trK_eq_sum_pow (zK ^ 2), map_sum]
    have htele : (∑ i ∈ Finset.range (rankK K), ι ((zK ^ 2) ^ (2 ^ i))) = β ^ (qK K) + β := by
      have hterm : ∀ i : ℕ, ι ((zK ^ 2) ^ (2 ^ i)) = β ^ (2 ^ (i + 1)) + β ^ (2 ^ i) := fun i => by
        rw [map_pow, map_pow, hzK_map, ← hβ_sq, add_pow_char_pow, ← pow_mul, pow_succ']
      simp_rw [hterm]
      have hgen : ∀ r : ℕ, (∑ i ∈ Finset.range r, (β ^ (2 ^ (i + 1)) + β ^ (2 ^ i))) = β ^ (2 ^ r) + β := by
        intro r; induction r with
        | zero => simp [add_self_K]
        | succ r ih =>
          rw [Finset.sum_range_succ, ih]
          calc β ^ (2 ^ r) + β + (β ^ (2 ^ (r + 1)) + β ^ (2 ^ r))
              = β ^ (2 ^ (r + 1)) + β + (β ^ (2 ^ r) + β ^ (2 ^ r)) := by ring
            _ = β ^ (2 ^ (r + 1)) + β := by rw [add_self_K, add_zero]
      rw [hgen (rankK K), ← qK_eq_two_pow_rankK]
    rw [htele, hβ_q, map_natCast]
  have hsum_deg : ∑ P ∈ irredSuppK F, (P.natDegree - 1) = F.natDegree - (irredSuppK F).card := by
    have hFdeg : F.natDegree = ∑ P ∈ irredSuppK F, P.natDegree := by
      conv_lhs => rw [hF_prod]
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)
    have hge1 : ∀ P ∈ irredSuppK F, 1 ≤ P.natDegree :=
      fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP)
    have hsum1 : (∑ P ∈ irredSuppK F, (P.natDegree - 1)) + (irredSuppK F).card =
        ∑ P ∈ irredSuppK F, P.natDegree := by
      have h1 : (irredSuppK F).card = ∑ _P ∈ irredSuppK F, (1 : ℕ) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun P hP => Nat.sub_add_cancel (hge1 P hP))
    omega
  rw [← hsum_deg, ← htr_eq]
  dsimp only [zK, cK]
  rw [map_add]
  congr 1; split_ifs <;> simp

/-- Sign helper `(-1)^n = signZ2 (n : ZMod 2)` on `ℤ`. -/
private theorem neg_one_pow_eq_signZ2 (n : ℕ) :
    (-1 : ℤ) ^ n = Char2Chowla.Part1.signZ2 (n : ZMod 2) := by
  rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have h1 : (-1 : ℤ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    have h2 : ((t + t : ℕ) : ZMod 2) = 0 := by rw [Nat.cast_add, CharTwo.add_self_eq_zero]
    rw [h1, h2, Char2Chowla.Part1.signZ2_zero]
  · have h1 : (-1 : ℤ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : ((2 * t + 1 : ℕ) : ZMod 2) = 1 := by
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul, zero_add, Nat.cast_one]
    rw [h1, h2, Char2Chowla.Part1.signZ2_one]

/-- Unified infinity-place sign `infSignK F₀ F₁ ∈ {±1}` for monic `F = F₀² + X F₁²`. -/
noncomputable def infSignK (F₀ F₁ : K[X]) : ℤ :=
  let F := F₀ ^ 2 + Polynomial.X * F₁ ^ 2
  Char2Chowla.Part1.signZ2
    ((F.natDegree : ZMod 2) +
      trK (resInfK (numPsiK F₀ F₁) (F * F₁ ^ 2)) +
      (if cnConst F.natDegree = 1 then trK (1 : K) else 0))

/-- Constant odd-degree infinity-place sign `oddInfSignK K m ∈ {±1}`. -/
noncomputable def oddInfSignK (K : Type*) [Field K] [Fintype K] [CharP K 2] (m : ℕ) : ℤ :=
  Char2Chowla.Part1.signZ2
    (((2 * m + 1 : ℕ) : ZMod 2) +
      trK (m : K) +
      (if cnConst (2 * m + 1) = 1 then trK (1 : K) else 0))

/-- Constant even-degree sub-box infinity-place sign `evenInfSignK F₀_base F₁ ∈ {±1}`. -/
noncomputable def evenInfSignK (F₀_base F₁ : K[X]) : ℤ :=
  infSignK F₀_base F₁

omit [Fintype K] in
theorem abs_infSignK (F₀ F₁ : K[X]) : |infSignK F₀ F₁| = 1 := by
  unfold infSignK Char2Chowla.Part1.signZ2; dsimp only; split_ifs <;> decide

theorem abs_oddInfSignK (m : ℕ) : |oddInfSignK K m| = 1 := by
  unfold oddInfSignK Char2Chowla.Part1.signZ2; split_ifs <;> decide

omit [Fintype K] in
theorem abs_evenInfSignK (F₀_base F₁ : K[X]) : |evenInfSignK F₀_base F₁| = 1 :=
  abs_infSignK F₀_base F₁

/-- **Master Global Phase Identity over `K[X]`**:
For monic `F = F₀² + X F₁²` with `F₁ = C c * M` (`c ≠ 0`, `M` monic), `IsCoprime F₀ M`, and
`M² ∣ (C c⁻¹ * F₀) * W - 1`:
`muK F = infSignK F₀ F₁ * signZ2 (trK (phiDFK M (C c⁻¹ * F₀) W))`. -/
theorem muK_eq_infSignK_mul_phiDFK {F₀ F₁ M W : K[X]} {c : K}
    (hc : c ≠ 0) (hMm : M.Monic) (hF1 : F₁ = Polynomial.C c * M)
    (hFm : (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).Monic)
    (hcop : IsCoprime F₀ M) (hW : M ^ 2 ∣ (Polynomial.C c⁻¹ * F₀) * W - 1) :
    muK (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) =
      infSignK F₀ F₁ * Char2Chowla.Part1.signZ2 (trK (phiDFK M (Polynomial.C c⁻¹ * F₀) W)) := by
  set F := F₀ ^ 2 + Polynomial.X * F₁ ^ 2
  have hF1_ne : F₁ ≠ 0 := hF1 ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hMm.ne_zero
  have hcopF1 : IsCoprime F₀ F₁ := by
    have hcopC : IsCoprime F₀ (Polynomial.C c) :=
      ⟨0, Polynomial.C c⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hc, map_one]⟩
    rw [hF1]; exact hcopC.mul_right hcop
  have hFsf : Squarefree F := (frobenius_split_squarefree_iff_isCoprime_K F₀ F₁).mpr hcopF1
  have hcopFF1 : IsCoprime F (F₁ ^ 2) := by
    have h1 : IsCoprime (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) (F₁ ^ 2) := by
      rw [Char2Chowla.Part1.isCoprime_add_mul_iff]
      exact (hcopF1.pow_left (m := 2)).pow_right (n := 2)
    exact h1
  obtain ⟨U, V, hbez⟩ := hcopFF1
  have htr := berlekamp_dalen_global_trace hFm hFsf hbez
  -- Cauchy residue split: resInfK Num (F * F₁²) = resInfK (Num * V) F + resInfK (Num * U) (F₁²)
  have hcauchy : resInfK (numPsiK F₀ F₁) (F * F₁ ^ 2) =
      resInfK (numPsiK F₀ F₁ * V) F + phiDFK M (Polynomial.C c⁻¹ * F₀) W := by
    rw [resInfK_coprime_split hFm.ne_zero (pow_ne_zero 2 hF1_ne) hbez,
      resInfK_numPsiK_at_F1_eq_phiDFK hc hMm hF1 hW hbez]
  -- Compute muK F = (-1)^{|irredSuppK F|} = signZ2 (|irredSuppK F| : ZMod 2)
  have hcard_eq : (UniqueFactorizationMonoid.normalizedFactors F).card = (irredSuppK F).card := by
    have hnodup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hFm.ne_zero).mp hFsf
    exact (Multiset.toFinset_card_of_nodup hnodup).symm
  have hmu : muK F = Char2Chowla.Part1.signZ2 ((irredSuppK F).card : ZMod 2) := by
    unfold muK; rw [ite_eq_left hFsf, hcard_eq, neg_one_pow_eq_signZ2]
  have hcard_le : (irredSuppK F).card ≤ F.natDegree := by
    have hFprod : F = ∏ P ∈ irredSuppK F, P := by
      conv_lhs => rw [monic_eq_prod_irredSuppK hFm]
      refine Finset.prod_congr rfl (fun P hP => ?_)
      have hpos := multK_pos_of_mem_irredSuppK hP
      have h1 : multK F P = 1 := by
        by_contra hne
        have hP2 := (pow_dvd_iff_multK_le (monic_of_mem_irredSuppK hP)
          (prime_of_mem_irredSuppK hP) hFm.ne_zero 2).mpr (by omega)
        rw [sq] at hP2; exact (irreducible_of_mem_irredSuppK hP).not_isUnit (hFsf P hP2)
      rw [h1, pow_one]
    have hdeg : F.natDegree = ∑ P ∈ irredSuppK F, P.natDegree := by
      conv_lhs => rw [hFprod]
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)
    rw [hdeg]
    calc (irredSuppK F).card = ∑ _P ∈ irredSuppK F, 1 := by simp
      _ ≤ ∑ P ∈ irredSuppK F, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
  unfold infSignK; dsimp only
  rw [hmu, ← Char2Chowla.Part1.signZ2_add]
  congr 1
  rw [hcauchy, map_add]
  have hsub_z2 : ((F.natDegree - (irredSuppK F).card : ℕ) : ZMod 2) =
      (F.natDegree : ZMod 2) + ((irredSuppK F).card : ZMod 2) := by
    have hadd := Nat.sub_add_cancel hcard_le
    have hcast := congrArg (fun n : ℕ => (n : ZMod 2)) hadd
    rw [Nat.cast_add] at hcast
    have h2 : ((irredSuppK F).card : ZMod 2) + ((irredSuppK F).card : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
    calc ((F.natDegree - (irredSuppK F).card : ℕ) : ZMod 2)
        = ((F.natDegree - (irredSuppK F).card : ℕ) : ZMod 2) +
            (((irredSuppK F).card : ZMod 2) + ((irredSuppK F).card : ZMod 2)) := by rw [h2, add_zero]
      _ = (((F.natDegree - (irredSuppK F).card : ℕ) : ZMod 2) + ((irredSuppK F).card : ZMod 2)) +
            ((irredSuppK F).card : ZMod 2) := by ring
      _ = (F.natDegree : ZMod 2) + ((irredSuppK F).card : ZMod 2) := by rw [hcast]
  have htr' : trK (resInfK (numPsiK F₀ F₁ * V) F) +
      (if cnConst F.natDegree = 1 then trK (1 : K) else 0) =
      (F.natDegree : ZMod 2) + ((irredSuppK F).card : ZMod 2) := htr.trans hsub_z2
  have h2z : ∀ a : ZMod 2, a + a = 0 := CharTwo.add_self_eq_zero
  calc ((irredSuppK F).card : ZMod 2)
      = ((F.natDegree : ZMod 2) + (F.natDegree : ZMod 2)) + ((irredSuppK F).card : ZMod 2) := by rw [h2z, zero_add]
    _ = (F.natDegree : ZMod 2) + ((F.natDegree : ZMod 2) + ((irredSuppK F).card : ZMod 2)) := by ring
    _ = (F.natDegree : ZMod 2) + (trK (resInfK (numPsiK F₀ F₁ * V) F) +
          (if cnConst F.natDegree = 1 then trK (1 : K) else 0)) +
          (trK (phiDFK M (Polynomial.C c⁻¹ * F₀) W) + trK (phiDFK M (Polynomial.C c⁻¹ * F₀) W)) := by
        rw [← htr', h2z, add_zero]
    _ = _ := by ring

/-- **Single-Factor Odd-Degree Double-Frobenius Phase Identity over `K[X]`**. -/
theorem muK_frob_single_odd {m : ℕ} (hm : 1 ≤ m) {F₀ F₁ W : K[X]}
    (hF0 : F₀.natDegree ≤ m) (hF1m : F₁.Monic) (hF1d : F₁.natDegree = m)
    (hcop : IsCoprime F₀ F₁) (hW : F₁ ^ 2 ∣ F₀ * W - 1) :
    muK (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) =
      oddInfSignK K m * Char2Chowla.Part1.signZ2 (trK (phiDFK F₁ F₀ W)) := by
  have h1m : (Polynomial.X * F₁ ^ 2).Monic := Polynomial.monic_X.mul (hF1m.pow 2)
  have h1d : (Polynomial.X * F₁ ^ 2).natDegree = 2 * m + 1 := by
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (hF1m.pow 2).ne_zero,
      Polynomial.natDegree_X, hF1m.natDegree_pow, hF1d]; ring
  have h0lt : (F₀ ^ 2).degree < (Polynomial.X * F₁ ^ 2).degree := by
    rw [Polynomial.degree_eq_natDegree h1m.ne_zero, h1d]
    by_cases h0 : F₀ = 0
    · rw [h0, zero_pow (by decide), Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0), Polynomial.natDegree_pow]
      have hnat : 2 * F₀.natDegree < 2 * m + 1 := by omega
      exact WithBot.coe_lt_coe.mpr hnat
  have hFm : (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).Monic := h1m.add_of_right h0lt
  have hFd : (F₀ ^ 2 + Polynomial.X * F₁ ^ 2).natDegree = 2 * m + 1 := by
    rw [Polynomial.natDegree_add_eq_right_of_degree_lt h0lt, h1d]
  have hmain := muK_eq_infSignK_mul_phiDFK (c := (1 : K)) one_ne_zero hF1m
    (by simp) hFm hcop (by simpa using hW)
  simp only [inv_one, map_one, one_mul] at hmain
  rw [hmain]; congr 1
  unfold infSignK oddInfSignK; dsimp only
  rw [hFd, oddInfResK_eq hm hF0 hF1m hF1d]

/-- **Single-Factor Even-Degree Sub-Box Double-Frobenius Phase Identity over `K[X]`**
(valid for any nonzero leading coefficient `c` of `F₁ = C c * M`). -/
theorem muK_frob_single_even {m d : ℕ} {F₀_base δ F₁ M W : K[X]} {c : K}
    (hFb : F₀_base.Monic) (hFbd : F₀_base.natDegree = m)
    (hc : c ≠ 0) (hMm : M.Monic) (hMd : M.natDegree = d) (hF1 : F₁ = Polynomial.C c * M)
    (hdm : d < m) (hδdeg : m + δ.natDegree ≤ 2 * d)
    (hcop : IsCoprime (F₀_base + δ) M)
    (hW : M ^ 2 ∣ (Polynomial.C c⁻¹ * (F₀_base + δ)) * W - 1) :
    muK ((F₀_base + δ) ^ 2 + Polynomial.X * F₁ ^ 2) =
      evenInfSignK F₀_base F₁ *
        Char2Chowla.Part1.signZ2 (trK (phiDFK M (Polynomial.C c⁻¹ * (F₀_base + δ)) W)) := by
  have hF10 : F₁ ≠ 0 := hF1 ▸ mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hMm.ne_zero
  have hF1d : F₁.natDegree = d := by rw [hF1, Polynomial.natDegree_C_mul hc, hMd]
  have hδlt : δ.natDegree < m := by omega
  have hF0δm : (F₀_base + δ).Monic := hFb.add_of_left (by
    rw [Polynomial.degree_eq_natDegree hFb.ne_zero, hFbd]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hδlt))
  have hF0δd : (F₀_base + δ).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hFbd]
  have h1lt_base : (Polynomial.X * F₁ ^ 2).natDegree < (F₀_base ^ 2).natDegree := by
    rw [hFb.natDegree_pow, hFbd]
    have h2 : (F₁ ^ 2).natDegree ≤ 2 * F₁.natDegree := Polynomial.natDegree_pow_le
    exact Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X]; omega)
  have h1lt_δ : (Polynomial.X * F₁ ^ 2).natDegree < ((F₀_base + δ) ^ 2).natDegree := by
    rw [hF0δm.natDegree_pow, hF0δd]
    have h2 : (F₁ ^ 2).natDegree ≤ 2 * F₁.natDegree := Polynomial.natDegree_pow_le
    exact Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X]; omega)
  have hFm : ((F₀_base + δ) ^ 2 + Polynomial.X * F₁ ^ 2).Monic := (hF0δm.pow 2).add_of_left (by
    rw [Polynomial.degree_eq_natDegree (hF0δm.pow 2).ne_zero]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr h1lt_δ))
  have hFd_δ : ((F₀_base + δ) ^ 2 + Polynomial.X * F₁ ^ 2).natDegree = 2 * m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1lt_δ, hF0δm.natDegree_pow, hF0δd]
  have hFd_base : (F₀_base ^ 2 + Polynomial.X * F₁ ^ 2).natDegree = 2 * m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h1lt_base, hFb.natDegree_pow, hFbd]
  rw [muK_eq_infSignK_mul_phiDFK hc hMm hF1 hFm hcop hW]
  congr 1
  unfold evenInfSignK infSignK; dsimp only
  rw [hFd_δ, hFd_base, evenInfResK_invariance hFb hFbd hF10 hF1d hdm hδdeg]

end GlobalClosure

end Char2Chowla.Part27a2B
