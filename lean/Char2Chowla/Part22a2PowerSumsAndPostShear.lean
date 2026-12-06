/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part22a1HypercubeLocalChar

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 22a2: Linearized Subspace Polynomials, Coset Power Sums, Sheared Cube & Post-Shear `L^∞`

This module formalizes Section 5.4 Lemmas `lem:linearized-interpolant` (`lem:power-sums`),
`lem:sheared-cube`, and `lem:post-shear` over an arbitrary finite field `E` of characteristic `2`:

1. Linearized subspace polynomial `L_V(X) = ∏_{η ∈ V} (X + η) = ∑_{j=0}^d ℓ_j X^{2^j}` (`ℓ_d = 1`,
   `ℓ_0 ≠ 0`), derivative `L_V' = C ℓ_0`, and logarithmic derivative `∑_{η ∈ V} (x + η)⁻¹ = ℓ_0 / L_V(x)`.
2. **Lemma `lem:power-sums` / `lem:linearized-interpolant`**:
   - (a) `∑_{η ∈ V} (x + η)^j = 0` for `0 ≤ j ≤ 2^d - 2` and `= ℓ_0` for `j = 2^d - 1`;
   - (b) unique linearized interpolant `λ_V(X) = ∑_{i=0}^{d-1} c_i X^{2^i}` with `λ_V|_V = s`;
   - (c) trace adjoints `λ_V^*` and `L_V^*` with `Im L_V^* ⊆ V^⊥`.
3. **Lemma `lem:sheared-cube`**:
   `∑_{η ∈ V} (z + λ_V(x + η))³ / (x + η) = ℓ_0 z³ / L_V(x) + κ₁ z + κ₀` for all `d ≥ 1`.
4. **Lemma `lem:post-shear`**:
   closed form `χ̂^{(d)}(u, v) = 1[ũ ∈ V^⊥] ψ(k₀) |E| (#{t : L̂(Z_{w̃}(t)) = ũ} - 2^d)`,
   root bound `≤ 3 · 2^d`, integrality `g_P^{(d)}(u, v) ∈ {0, ..., 2^{d+1}}`, and uniform
   `L^∞` bound `|χ̂^{(d)}(u, v)| ≤ 2^{d+1} |E|`.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part22a2

open Polynomial Finset
open Char2Chowla.Part22a1

/-! ## §1. Linearized subspace polynomial `L_V(X)` and logarithmic derivative -/

section SubspacePolynomial

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]

/-- Subspace polynomial `L_V(X) = ∏_{η ∈ V} (X + C η) ∈ E[X]`. -/
noncomputable def subspacePoly (V : Submodule (ZMod 2) E) : E[X] :=
  ∏ η ∈ subspaceFinset V, (Polynomial.X + Polynomial.C η)

/-- Linearized polynomial `∑_{j=0}^d C (ℓ j) * X^(2^j)` from a coefficient sequence `ℓ`. -/
noncomputable def linPolyOfCoeffs (d : ℕ) (ℓ : ℕ → E) : E[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (ℓ j) * Polynomial.X ^ (2 ^ j)

/-- Evaluation of a linearized combination `∑_{i=0}^{n-1} c_i x^{2^i}`. -/
def linEval (n : ℕ) (c : ℕ → E) (x : E) : E :=
  ∑ i ∈ Finset.range n, c i * x ^ (2 ^ i)

/-- Trace adjoint `∑_{i=0}^{n-1} (c_i Y)^{2^{-i}}`. -/
noncomputable def linAdjEval (n : ℕ) (c : ℕ → E) (Y : E) : E :=
  ∑ i ∈ Finset.range n, rt2Pow i (c i * Y)

omit [Fintype E] [Module (ZMod 2) E] in
theorem linEval_add (n : ℕ) (c : ℕ → E) (a b : E) :
    linEval n c (a + b) = linEval n c a + linEval n c b := by
  unfold linEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [add_pow_two_pow, mul_add]

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
theorem linEval_zero (n : ℕ) (c : ℕ → E) : linEval n c 0 = 0 := by
  unfold linEval
  exact Finset.sum_eq_zero (fun i _ => by rw [zero_pow (pow_ne_zero i (by decide : 2 ≠ 0)), mul_zero])

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
private lemma coeff_sum_finset {ι : Type*} (s : Finset ι) (f : ι → E[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
private lemma eval_sum_finset {ι : Type*} (s : Finset ι) (f : ι → E[X]) (x : E) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
private lemma deriv_finset_prod {ι : Type*} (s : Finset ι) (f : ι → E[X]) :
    Polynomial.derivative (∏ i ∈ s, f i) =
      ∑ i ∈ s, Polynomial.derivative (f i) * ∏ j ∈ s.erase i, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hne : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
private lemma natDegree_sum_lt {ι : Type*} (s : Finset ι) (f : ι → E[X]) {n : ℕ}
    (hn : 0 < n) (h : ∀ i ∈ s, (f i).natDegree < n) : (∑ i ∈ s, f i).natDegree < n := by
  induction s using Finset.induction_on with
  | empty => simpa using hn
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))))

omit [CharP E 2] [Fintype E] [Module (ZMod 2) E] in
theorem eval_linPolyOfCoeffs (d : ℕ) (ℓ : ℕ → E) (x : E) :
    (linPolyOfCoeffs d ℓ).eval x = linEval (d + 1) ℓ x := by
  unfold linPolyOfCoeffs linEval
  rw [eval_sum_finset]
  refine Finset.sum_congr rfl (fun j _ => by simp)

omit [Fintype E] [Module (ZMod 2) E] in
private lemma poly_add_pow_two_pow (k : ℕ) (p q : E[X]) :
    (p + q) ^ (2 ^ k) = p ^ (2 ^ k) + q ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

omit [Fintype E] [Module (ZMod 2) E] in
private lemma linPolyOfCoeffs_comp_X_add_C (d : ℕ) (ℓ : ℕ → E) (δ : E) :
    (linPolyOfCoeffs d ℓ).comp (Polynomial.X + Polynomial.C δ) =
      linPolyOfCoeffs d ℓ + Polynomial.C ((linPolyOfCoeffs d ℓ).eval δ) := by
  unfold linPolyOfCoeffs
  rw [Polynomial.sum_comp, eval_sum_finset, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    poly_add_pow_two_pow, mul_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]

omit [Fintype E] [Module (ZMod 2) E] in
private lemma linPolyOfCoeffs_sq_add_mul (d : ℕ) (ℓ' : ℕ → E) (γ : E) :
    let ℓ : ℕ → E := fun j =>
      match j with
      | 0 => γ * ℓ' 0
      | k + 1 => (ℓ' k) ^ 2 + (if k < d then γ * ℓ' (k + 1) else 0)
    (linPolyOfCoeffs d ℓ') ^ 2 + Polynomial.C γ * linPolyOfCoeffs d ℓ' =
      linPolyOfCoeffs (d + 1) ℓ := by
  intro ℓ
  have hsq : (linPolyOfCoeffs d ℓ') ^ 2 =
      ∑ j ∈ Finset.range (d + 1), Polynomial.C ((ℓ' j) ^ 2) * Polynomial.X ^ (2 ^ (j + 1)) := by
    unfold linPolyOfCoeffs
    have hsum : ∀ (s : Finset ℕ) (f : ℕ → E[X]), (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, CharTwo.add_sq, ih, Finset.sum_insert ha]
    rw [hsum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_pow, ← map_pow, ← pow_mul, ← pow_succ]
  rw [hsq]
  unfold linPolyOfCoeffs
  conv_rhs => rw [Finset.sum_range_succ']
  have hsplit : ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (ℓ (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) =
      (∑ k ∈ Finset.range (d + 1), Polynomial.C ((ℓ' k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1))) +
      ∑ k ∈ Finset.range d, Polynomial.C (γ * ℓ' (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) := by
    rw [Finset.sum_range_succ (fun k => Polynomial.C ((ℓ' k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1))) d,
      Finset.sum_range_succ (fun k => Polynomial.C (ℓ (k + 1)) * Polynomial.X ^ (2 ^ (k + 1))) d]
    have hlast : Polynomial.C (ℓ (d + 1)) * Polynomial.X ^ (2 ^ (d + 1)) =
        Polynomial.C ((ℓ' d) ^ 2) * Polynomial.X ^ (2 ^ (d + 1)) := by
      simp [ℓ]
    rw [hlast]
    have hbody : ∑ k ∈ Finset.range d, Polynomial.C (ℓ (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) =
        (∑ k ∈ Finset.range d, Polynomial.C ((ℓ' k) ^ 2) * Polynomial.X ^ (2 ^ (k + 1))) +
        ∑ k ∈ Finset.range d, Polynomial.C (γ * ℓ' (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hlt : k < d := Finset.mem_range.mp hk
      simp [ℓ, hlt, add_mul]
    rw [hbody]; ring
  rw [hsplit, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_range_succ' (fun j => Polynomial.C γ * (Polynomial.C (ℓ' j) * Polynomial.X ^ (2 ^ j))) d]
  have h0 : Polynomial.C (ℓ 0) * Polynomial.X ^ (2 ^ 0) =
      Polynomial.C γ * (Polynomial.C (ℓ' 0) * Polynomial.X ^ (2 ^ 0)) := by
    simp [ℓ, mul_assoc]
  have hrest : ∑ k ∈ Finset.range d, Polynomial.C γ * (Polynomial.C (ℓ' (k + 1)) * Polynomial.X ^ (2 ^ (k + 1))) =
      ∑ k ∈ Finset.range d, Polynomial.C (γ * ℓ' (k + 1)) * Polynomial.X ^ (2 ^ (k + 1)) :=
    Finset.sum_congr rfl (fun k _ => by rw [← mul_assoc, ← map_mul])
  rw [h0, hrest]; ring

/-- Splitting a `(d + 1)`-dimensional `𝔽₂`-subspace `V ⊆ E` as `V' ⊔ 𝔽₂ · δ`. -/
theorem exists_subspace_codim_one {d : ℕ} (V : Submodule (ZMod 2) E)
    (hdim : Module.finrank (ZMod 2) V = d + 1) :
    ∃ (δ : E) (V' : Submodule (ZMod 2) E),
      δ ∈ V ∧ δ ≠ 0 ∧ V' ≤ V ∧ δ ∉ V' ∧ Module.finrank (ZMod 2) V' = d ∧
      subspaceFinset V = subspaceFinset V' ∪ (subspaceFinset V').image (· + δ) ∧
      Disjoint (subspaceFinset V') ((subspaceFinset V').image (· + δ)) := by
  have hcard : 2 ≤ (subspaceFinset V).card := by
    rw [card_subspaceFinset, hdim]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  have hne : ((subspaceFinset V).erase 0).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ((mem_subspaceFinset V 0).mpr V.zero_mem)]
    omega
  obtain ⟨δ, hδer⟩ := hne
  have hδ0 : δ ≠ 0 := (Finset.mem_erase.mp hδer).1
  have hδV : δ ∈ V := (mem_subspaceFinset V δ).mp (Finset.mem_erase.mp hδer).2
  let L : Submodule (ZMod 2) V := Submodule.span (ZMod 2) {⟨δ, hδV⟩}
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl L
  let V' : Submodule (ZMod 2) E := W.map V.subtype
  have hV'le : V' ≤ V := fun x hx => by obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx; exact hy
  have hδnot : δ ∉ V' := fun hmem => by
    obtain ⟨⟨y, hy⟩, hyW, hyEq⟩ := hmem
    have hL : (⟨δ, hδV⟩ : V) ∈ L := Submodule.subset_span (Set.mem_singleton _)
    have heqV : (⟨y, hy⟩ : V) = ⟨δ, hδV⟩ := Subtype.ext hyEq
    have hW : (⟨δ, hδV⟩ : V) ∈ W := heqV ▸ hyW
    have hbot : (⟨δ, hδV⟩ : V) ∈ (⊥ : Submodule (ZMod 2) V) := hcompl.inf_eq_bot ▸ ⟨hL, hW⟩
    have h0 : (⟨δ, hδV⟩ : V) = 0 := by simpa using hbot
    exact hδ0 (congrArg Subtype.val h0)
  have hsplit : ∀ x, x ∈ V ↔ x ∈ V' ∨ x + δ ∈ V' := by
    intro x; constructor
    · intro hx
      have htop : (⟨x, hx⟩ : V) ∈ L ⊔ W := by rw [hcompl.sup_eq_top]; exact Submodule.mem_top
      obtain ⟨a, haL, b, hbW, hab⟩ := Submodule.mem_sup.mp htop
      rw [Submodule.mem_span_singleton] at haL
      obtain ⟨c, rfl⟩ := haL
      rcases ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) c) with rfl | rfl
      · left; rw [zero_smul, zero_add] at hab
        exact ⟨b, hbW, congrArg Subtype.val hab⟩
      · right; rw [one_smul] at hab
        have h1 : δ + b.1 = x := congrArg Subtype.val hab
        have h2 : x + δ = b.1 := by rw [← h1, add_comm δ b.1, add_assoc, add_self_E, add_zero]
        exact ⟨b, hbW, h2.symm⟩
    · rintro (h | h)
      · exact hV'le h
      · have h1 := V.add_mem (hV'le h) hδV
        rwa [add_assoc, add_self_E, add_zero] at h1
  have hun : subspaceFinset V = subspaceFinset V' ∪ (subspaceFinset V').image (· + δ) := by
    ext x
    rw [mem_subspaceFinset, hsplit, Finset.mem_union, mem_subspaceFinset, Finset.mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨x + δ, (mem_subspaceFinset V' _).mpr h, by rw [add_assoc, add_self_E, add_zero]⟩
    · rintro (h | ⟨y, hy, rfl⟩)
      · exact Or.inl h
      · right; rw [add_assoc, add_self_E, add_zero]; exact (mem_subspaceFinset V' y).mp hy
  have hdisj : Disjoint (subspaceFinset V') ((subspaceFinset V').image (· + δ)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx2
    have h3 := V'.add_mem ((mem_subspaceFinset V' _).mp hx1) ((mem_subspaceFinset V' y).mp hy)
    have h4 : y + δ + y = δ := by rw [add_comm y δ, add_assoc, add_self_E, add_zero]
    rw [h4] at h3; exact hδnot h3
  have hdimV' : Module.finrank (ZMod 2) V' = d := by
    have hc : 2 ^ (d + 1) = 2 * 2 ^ Module.finrank (ZMod 2) V' := by
      have h1 := card_subspaceFinset V
      rw [hdim, hun, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a b h => add_right_cancel h),
        card_subspaceFinset] at h1
      omega
    rw [pow_succ'] at hc
    exact (Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hc)).symm
  exact ⟨δ, V', hδV, hδ0, hV'le, hδnot, hdimV', hun, hdisj⟩

/-- **Linearized structure of `L_V(X) = ∏_{η ∈ V} (X + η)`**:
`L_V(X) = ∑_{j=0}^d ℓ_j X^{2^j}` with `ℓ_d = 1` and `ℓ_0 ≠ 0`. -/
theorem exists_subspacePoly_linearized :
    ∀ (d : ℕ) (V : Submodule (ZMod 2) E), Module.finrank (ZMod 2) V = d →
      ∃ ℓ : ℕ → E, subspacePoly V = linPolyOfCoeffs d ℓ ∧ ℓ d = 1 ∧ ℓ 0 ≠ 0 := by
  intro d
  induction d with
  | zero =>
    intro V hdim
    have hset : subspaceFinset V = {0} := by
      have h0 : (0 : E) ∈ subspaceFinset V := (mem_subspaceFinset V 0).mpr V.zero_mem
      have hc : (subspaceFinset V).card = 1 := by rw [card_subspaceFinset, hdim]; simp
      exact Finset.card_eq_one.mp hc |>.elim (fun a ha => by
        rw [ha] at h0; rw [ha, Finset.mem_singleton.mp h0])
    refine ⟨fun _ => 1, ?_, rfl, one_ne_zero⟩
    unfold subspacePoly linPolyOfCoeffs
    rw [hset]; simp
  | succ d ih =>
    intro V hdim
    obtain ⟨δ, V', hδV, _, _, hδnot, hdimV', hun, hdisj⟩ := exists_subspace_codim_one V hdim
    obtain ⟨ℓ', hL', hℓ'd, hℓ'0⟩ := ih V' hdimV'
    set γ : E := (subspacePoly V').eval δ
    have hγ0 : γ ≠ 0 := by
      dsimp only [γ, subspacePoly]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr (fun η hη h0 => ?_)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at h0
      rw [add_eq_zero_iff_E] at h0
      exact hδnot (h0 ▸ (mem_subspaceFinset V' η).mp hη)
    have hprod : subspacePoly V = (subspacePoly V') ^ 2 + Polynomial.C γ * subspacePoly V' := by
      have h1 : subspacePoly V = subspacePoly V' * ∏ η ∈ subspaceFinset V', (Polynomial.X + Polynomial.C (η + δ)) := by
        unfold subspacePoly
        rw [hun, Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => add_right_cancel h)]
      have hshift : ∏ η ∈ subspaceFinset V', (Polynomial.X + Polynomial.C (η + δ)) =
          (subspacePoly V').comp (Polynomial.X + Polynomial.C δ) := by
        unfold subspacePoly
        rw [Polynomial.prod_comp]
        refine Finset.prod_congr rfl (fun η _ => ?_)
        rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, map_add]; ring
      rw [h1, hshift, hL', linPolyOfCoeffs_comp_X_add_C, ← hL']
      ring
    let ℓ : ℕ → E := fun j =>
      match j with
      | 0 => γ * ℓ' 0
      | k + 1 => (ℓ' k) ^ 2 + (if k < d then γ * ℓ' (k + 1) else 0)
    refine ⟨ℓ, ?_, ?_, ?_⟩
    · rw [hprod, hL']; exact linPolyOfCoeffs_sq_add_mul d ℓ' γ
    · simp [ℓ, hℓ'd]
    · exact mul_ne_zero hγ0 hℓ'0

/-- Canonical linearized coefficients `ℓ_j` of `L_V(X) = ∑_{j=0}^d ℓ_j X^{2^j}`. -/
noncomputable def subspaceCoeffs (V : Submodule (ZMod 2) E) : ℕ → E :=
  (exists_subspacePoly_linearized (Module.finrank (ZMod 2) V) V rfl).choose

theorem subspacePoly_eq_linPoly (V : Submodule (ZMod 2) E) :
    subspacePoly V = linPolyOfCoeffs (Module.finrank (ZMod 2) V) (subspaceCoeffs V) :=
  (exists_subspacePoly_linearized (Module.finrank (ZMod 2) V) V rfl).choose_spec.1

theorem subspaceCoeffs_top (V : Submodule (ZMod 2) E) :
    subspaceCoeffs V (Module.finrank (ZMod 2) V) = 1 :=
  (exists_subspacePoly_linearized (Module.finrank (ZMod 2) V) V rfl).choose_spec.2.1

theorem subspaceCoeffs_zero_ne_zero (V : Submodule (ZMod 2) E) :
    subspaceCoeffs V 0 ≠ 0 :=
  (exists_subspacePoly_linearized (Module.finrank (ZMod 2) V) V rfl).choose_spec.2.2

theorem subspacePoly_eval_eq_linEval (V : Submodule (ZMod 2) E) (x : E) :
    (subspacePoly V).eval x = linEval (Module.finrank (ZMod 2) V + 1) (subspaceCoeffs V) x := by
  rw [subspacePoly_eq_linPoly, eval_linPolyOfCoeffs]

theorem subspacePoly_eval_add (V : Submodule (ZMod 2) E) (a b : E) :
    (subspacePoly V).eval (a + b) = (subspacePoly V).eval a + (subspacePoly V).eval b := by
  rw [subspacePoly_eval_eq_linEval, subspacePoly_eval_eq_linEval, subspacePoly_eval_eq_linEval]
  exact linEval_add _ _ a b

theorem subspacePoly_eval_eq_zero_iff (V : Submodule (ZMod 2) E) (x : E) :
    (subspacePoly V).eval x = 0 ↔ x ∈ V := by
  unfold subspacePoly
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    add_eq_zero_iff_E, mem_subspaceFinset]
  exact ⟨fun ⟨η, hη, hx⟩ => hx ▸ hη, fun hx => ⟨x, hx, rfl⟩⟩

/-- Derivative identity `L_V'(X) = C (ℓ_0)`. -/
theorem derivative_subspacePoly (V : Submodule (ZMod 2) E) :
    Polynomial.derivative (subspacePoly V) = Polynomial.C (subspaceCoeffs V 0) := by
  rw [subspacePoly_eq_linPoly]
  unfold linPolyOfCoeffs
  rw [map_sum, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range (Module.finrank (ZMod 2) V),
      Polynomial.derivative (Polynomial.C (subspaceCoeffs V (k + 1)) * Polynomial.X ^ (2 ^ (k + 1))) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    have h2 : ((2 ^ (k + 1) : ℕ) : E) = 0 := by
      rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, two_eq_zero_E, mul_zero]
    rw [h2, map_zero, zero_mul, mul_zero]
  rw [hrest, zero_add]
  simp

/-- Logarithmic derivative of `L_V`: for `x ∉ V`,
`∑_{η ∈ V} (x + η)⁻¹ = ℓ_0 / L_V(x)`. -/
theorem sum_inv_subspace_coset (V : Submodule (ZMod 2) E) {x : E} (hx : x ∉ V) :
    ∑ η ∈ subspaceFinset V, (x + η)⁻¹ = subspaceCoeffs V 0 / (subspacePoly V).eval x := by
  have hLx : (subspacePoly V).eval x ≠ 0 := fun h => hx ((subspacePoly_eval_eq_zero_iff V x).mp h)
  have hderiv : (Polynomial.derivative (subspacePoly V)).eval x = subspaceCoeffs V 0 := by
    rw [derivative_subspacePoly, Polynomial.eval_C]
  have hprod_deriv : (Polynomial.derivative (subspacePoly V)).eval x =
      ∑ η ∈ subspaceFinset V, ∏ ζ ∈ (subspaceFinset V).erase η, (x + ζ) := by
    unfold subspacePoly
    rw [deriv_finset_prod, eval_sum_finset]
    refine Finset.sum_congr rfl (fun η _ => ?_)
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hd : (Polynomial.derivative (Polynomial.X + Polynomial.C η)).eval x = 1 := by simp
    rw [hd, one_mul]
    refine Finset.prod_congr rfl (fun ζ _ => by simp)
  have hterm : ∀ η ∈ subspaceFinset V,
      (x + η)⁻¹ * (subspacePoly V).eval x = ∏ ζ ∈ (subspaceFinset V).erase η, (x + ζ) := by
    intro η hη
    have hxη : x + η ≠ 0 := fun h => hx ((add_eq_zero_iff_E x η).mp h ▸ (mem_subspaceFinset V η).mp hη)
    unfold subspacePoly
    rw [Polynomial.eval_prod, ← Finset.mul_prod_erase (subspaceFinset V) _ hη]
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [← mul_assoc, inv_mul_cancel₀ hxη, one_mul]
  rw [eq_div_iff hLx, Finset.sum_mul]
  calc ∑ η ∈ subspaceFinset V, (x + η)⁻¹ * (subspacePoly V).eval x
      = ∑ η ∈ subspaceFinset V, ∏ ζ ∈ (subspaceFinset V).erase η, (x + ζ) :=
        Finset.sum_congr rfl hterm
    _ = subspaceCoeffs V 0 := by rw [← hprod_deriv, hderiv]

end SubspacePolynomial

/-! ## §2. Power sums (`lem:power-sums`), linearized interpolant `λ_V`, and trace adjoints -/

section PowerSumsAndInterpolant

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]

/-- Lagrange interpolation sum identity over a `d`-dimensional `𝔽₂`-subspace `V`:
for every polynomial `f ∈ E[X]` of degree `< 2^d`, `∑_{η ∈ V} f(η) = ℓ_0 · [X^{2^d - 1}] f`. -/
theorem subspace_lagrange_sum (V : Submodule (ZMod 2) E) (f : E[X])
    (hf : f.natDegree < 2 ^ Module.finrank (ZMod 2) V) :
    ∑ η ∈ subspaceFinset V, f.eval η =
      subspaceCoeffs V 0 * f.coeff (2 ^ Module.finrank (ZMod 2) V - 1) := by
  set d := Module.finrank (ZMod 2) V
  set N := 2 ^ d
  have hNpos : 1 ≤ N := Nat.one_le_pow d 2 (by decide)
  have hcardV : (subspaceFinset V).card = N := card_subspaceFinset V
  let B : E → E[X] := fun η => ∏ ζ ∈ (subspaceFinset V).erase η, (Polynomial.X + Polynomial.C ζ)
  have hB_monic : ∀ η ∈ subspaceFinset V, (B η).Monic ∧ (B η).natDegree = N - 1 := fun η hη => by
    have hmon : ∀ ζ ∈ (subspaceFinset V).erase η, (Polynomial.X + Polynomial.C ζ).Monic :=
      fun ζ _ => Polynomial.monic_X_add_C ζ
    refine ⟨Polynomial.monic_prod_of_monic _ _ hmon, ?_⟩
    rw [Polynomial.natDegree_prod_of_monic _ _ hmon]
    have hdeg : ∀ ζ ∈ (subspaceFinset V).erase η, (Polynomial.X + Polynomial.C ζ).natDegree = 1 :=
      fun ζ _ => Polynomial.natDegree_X_add_C ζ
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hη, hcardV]
  have hB_eval : ∀ η ∈ subspaceFinset V, ∀ η₀ ∈ subspaceFinset V,
      (B η).eval η₀ = if η = η₀ then subspaceCoeffs V 0 else 0 := by
    intro η hη η₀ hη₀
    by_cases heq : η = η₀
    · subst heq; simp only [↓reduceIte]
      have hderiv : (Polynomial.derivative (subspacePoly V)).eval η = subspaceCoeffs V 0 := by
        rw [derivative_subspacePoly, Polynomial.eval_C]
      rw [← hderiv]; unfold subspacePoly
      rw [deriv_finset_prod, eval_sum_finset]
      rw [Finset.sum_eq_single η]
      · simp [B, Polynomial.eval_prod]
      · intro μ hμ hne
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hzero : ∏ ζ ∈ (subspaceFinset V).erase μ, (Polynomial.X + Polynomial.C ζ).eval η = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hη⟩) (by simp [add_self_E])
        rw [hzero, mul_zero]
      · intro hnot; exact absurd hη hnot
    · simp only [heq, ↓reduceIte]; unfold B; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm heq, hη₀⟩) (by simp [add_self_E])
  set R : E[X] := (∑ η ∈ subspaceFinset V, Polynomial.C (f.eval η) * B η) +
    Polynomial.C (subspaceCoeffs V 0) * f
  have hR_deg : R.natDegree < N := by
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine natDegree_sum_lt (subspaceFinset V) _ (by omega : 0 < N) (fun η hη => ?_)
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by rw [(hB_monic η hη).2]; omega)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hf
  have hR_zero : R = 0 := by
    by_contra hR0
    have hroots : (subspaceFinset V).card ≤ R.natDegree := by
      have hsub : subspaceFinset V ⊆ Finset.univ.filter (fun x : E => R.eval x = 0) := by
        intro η₀ hη₀
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [R, Polynomial.eval_add, eval_sum_finset, Polynomial.eval_mul, Polynomial.eval_C]
        rw [Finset.sum_congr rfl (fun η hη => by rw [hB_eval η hη η₀ hη₀]),
          Finset.sum_eq_single η₀ (fun η _ hne => by simp only [hne, ↓reduceIte, mul_zero])
            (fun h => absurd hη₀ h)]
        simp only [↓reduceIte]
        rw [mul_comm, add_self_E]
      exact (Finset.card_le_card hsub).trans
        (Char2Chowla.Part19a.card_filter_eval_eq_zero_le R hR0 R.natDegree le_rfl)
    omega
  have hcoeff := congrArg (fun p : E[X] => p.coeff (N - 1)) hR_zero
  simp only [R, Polynomial.coeff_zero, Polynomial.coeff_add, coeff_sum_finset,
    Polynomial.coeff_C_mul] at hcoeff
  rw [Finset.sum_congr rfl (fun η hη => by
    rw [← (hB_monic η hη).2, (hB_monic η hη).1.coeff_natDegree, mul_one])] at hcoeff
  exact (add_eq_zero_iff_E _ _).mp hcoeff

/-- **Lemma `lem:power-sums` (`lem:linearized-interpolant(a)`)**:
for every `x ∈ E` and `0 ≤ j < 2^d`,
`∑_{η ∈ V} (x + η)^j = 0` if `j < 2^d - 1`, and `= ℓ_0` if `j = 2^d - 1`. -/
theorem lem_power_sums (V : Submodule (ZMod 2) E) (x : E) (j : ℕ)
    (hj : j < 2 ^ Module.finrank (ZMod 2) V) :
    ∑ η ∈ subspaceFinset V, (x + η) ^ j =
      if j = 2 ^ Module.finrank (ZMod 2) V - 1 then subspaceCoeffs V 0 else 0 := by
  set f : E[X] := (Polynomial.X + Polynomial.C x) ^ j
  have hf_mon : f.Monic := (Polynomial.monic_X_add_C x).pow j
  have hf_deg : f.natDegree = j := by
    rw [Polynomial.Monic.natDegree_pow (Polynomial.monic_X_add_C x), Polynomial.natDegree_X_add_C, mul_one]
  have hsum : ∑ η ∈ subspaceFinset V, (x + η) ^ j = ∑ η ∈ subspaceFinset V, f.eval η :=
    Finset.sum_congr rfl (fun η _ => by simp [f, add_comm])
  rw [hsum, subspace_lagrange_sum V f (by rw [hf_deg]; exact hj)]
  split_ifs with heq
  · rw [← heq, ← hf_deg, hf_mon.coeff_natDegree, mul_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]

/-- **Lemma `lem:linearized-interpolant(b)` (existence)**: for any `𝔽₂`-additive map `s` on `V`
(`dim V = d`), there exists `c : ℕ → E` with `linEval d c η = s η` for all `η ∈ V`. -/
theorem exists_linearized_interpolant :
    ∀ (d : ℕ) (V : Submodule (ZMod 2) E), Module.finrank (ZMod 2) V = d →
      ∀ (s : E → E), (∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂) →
        ∃ c : ℕ → E, (∀ i, d ≤ i → c i = 0) ∧ ∀ η ∈ V, linEval d c η = s η := by
  intro d
  induction d with
  | zero =>
    intro V hdim s hs
    refine ⟨fun _ => 0, fun _ _ => rfl, fun η hη => ?_⟩
    have h0 : η = 0 := by
      have hcard : (subspaceFinset V).card = 1 := by rw [card_subspaceFinset, hdim]; simp
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have h0m : (0 : E) ∈ subspaceFinset V := (mem_subspaceFinset V 0).mpr V.zero_mem
      have hηm : η ∈ subspaceFinset V := (mem_subspaceFinset V η).mpr hη
      rw [ha, Finset.mem_singleton] at h0m hηm; rw [hηm, h0m]
    subst h0
    have hs0 : s 0 = 0 := by
      have h := hs 0 V.zero_mem 0 V.zero_mem
      rw [add_zero, add_self_E] at h; exact h
    simp [linEval, hs0]
  | succ d ih =>
    intro V hdim s hs
    obtain ⟨δ, V', hδV, _, hV'le, hδnot, hdimV', hun, _⟩ := exists_subspace_codim_one V hdim
    obtain ⟨c', hc'0, hc'eq⟩ := ih V' hdimV' s (fun a ha b hb => hs a (hV'le ha) b (hV'le hb))
    set γ : E := (subspacePoly V').eval δ
    have hγ0 : γ ≠ 0 := fun h => hδnot ((subspacePoly_eval_eq_zero_iff V' δ).mp h)
    set α : E := (s δ + linEval d c' δ) / γ
    let c : ℕ → E := fun i =>
      if i ≤ d then c' i + α * subspaceCoeffs V' i else 0
    have hlin_c : ∀ x : E, linEval (d + 1) c x = linEval d c' x + α * (subspacePoly V').eval x := by
      intro x
      rw [subspacePoly_eval_eq_linEval, hdimV']
      unfold linEval
      rw [Finset.sum_range_succ (fun i => c i * x ^ (2 ^ i)) d,
        Finset.sum_range_succ (fun i => subspaceCoeffs V' i * x ^ (2 ^ i)) d,
        mul_add, Finset.mul_sum, ← add_assoc, ← Finset.sum_add_distrib]
      have hbody : ∑ i ∈ Finset.range d, c i * x ^ (2 ^ i) =
          ∑ i ∈ Finset.range d, (c' i * x ^ (2 ^ i) + α * (subspaceCoeffs V' i * x ^ (2 ^ i))) :=
        Finset.sum_congr rfl (fun i hi => by
          have hle : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
          simp only [c, hle, ↓reduceIte]; ring)
      rw [hbody]
      simp only [c, le_refl, ↓reduceIte, hc'0 d le_rfl, zero_add]; ring
    refine ⟨c, fun i hi => ite_eq_right_of_eq_false _ _ (eq_false (by omega)), fun η hη => ?_⟩
    have hηm : η ∈ subspaceFinset V := (mem_subspaceFinset V η).mpr hη
    rw [hun, Finset.mem_union] at hηm
    rcases hηm with h1 | h2
    · have hηV' : η ∈ V' := (mem_subspaceFinset V' η).mp h1
      rw [hlin_c η, (subspacePoly_eval_eq_zero_iff V' η).mpr hηV', mul_zero, add_zero]
      exact hc'eq η hηV'
    · obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp h2
      have hμV' : μ ∈ V' := (mem_subspaceFinset V' μ).mp hμ
      rw [hlin_c (μ + δ), linEval_add, subspacePoly_eval_add,
        (subspacePoly_eval_eq_zero_iff V' μ).mpr hμV', zero_add, hc'eq μ hμV',
        hs μ (hV'le hμV') δ hδV]
      dsimp only [α, γ]
      rw [div_mul_cancel₀ _ hγ0]
      have h2 : (2 : E) = 0 := two_eq_zero_E
      linear_combination (linEval d c' δ) * h2

/-- **Lemma `lem:linearized-interpolant(b)` (uniqueness)**: two linearized polynomials of degree
`< 2^d` agreeing on `V` (`dim V = d`) have identical coefficients. -/
theorem unique_linearized_interpolant (V : Submodule (ZMod 2) E) (c₁ c₂ : ℕ → E)
    (heq : ∀ η ∈ V, linEval (Module.finrank (ZMod 2) V) c₁ η =
      linEval (Module.finrank (ZMod 2) V) c₂ η) :
    ∀ i < Module.finrank (ZMod 2) V, c₁ i = c₂ i := by
  set d := Module.finrank (ZMod 2) V
  set P : E[X] := ∑ i ∈ Finset.range d, Polynomial.C (c₁ i + c₂ i) * Polynomial.X ^ (2 ^ i)
  have hP0 : P = 0 := by
    by_contra hne
    have hdeg : P.natDegree < 2 ^ d := by
      refine natDegree_sum_lt (Finset.range d) _ (Nat.pos_of_ne_zero (pow_ne_zero d (by decide : 2 ≠ 0))) (fun i hi => ?_)
      have hlt : i < d := Finset.mem_range.mp hi
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (by rw [Polynomial.natDegree_X_pow]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)
    have hroots : (subspaceFinset V).card ≤ P.natDegree := by
      have hsub : subspaceFinset V ⊆ Finset.univ.filter (fun x : E => P.eval x = 0) := by
        intro η hη
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hηV : η ∈ V := (mem_subspaceFinset V η).mp hη
        simp only [P, eval_sum_finset, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hsplit : ∑ i ∈ Finset.range d, (c₁ i + c₂ i) * η ^ (2 ^ i) =
            linEval d c₁ η + linEval d c₂ η := by
          unfold linEval; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hsplit, heq η hηV, add_self_E]
      exact (Finset.card_le_card hsub).trans
        (Char2Chowla.Part19a.card_filter_eval_eq_zero_le P hne P.natDegree le_rfl)
    rw [card_subspaceFinset] at hroots
    change 2 ^ d ≤ P.natDegree at hroots
    omega
  intro i hi
  have hc := congrArg (fun p : E[X] => p.coeff (2 ^ i)) hP0
  simp only [P, Polynomial.coeff_zero, coeff_sum_finset, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hc
  rw [Finset.sum_eq_single i (fun j _ hne => by
    simp only [show ¬ (2 ^ i = 2 ^ j) from fun h => hne (Nat.pow_right_injective (by decide : 2 ≤ 2) h.symm),
      ↓reduceIte, mul_zero])
    (fun h => absurd (Finset.mem_range.mpr hi) h)] at hc
  simp only [↓reduceIte, mul_one] at hc
  exact (add_eq_zero_iff_E _ _).mp hc

omit [Module (ZMod 2) E] in
/-- **Lemma `lem:linearized-interpolant(c)` (trace adjoint)**:
`tr (Y * linEval n c x) = tr (linAdjEval n c Y * x)`. -/
theorem tr_mul_linEval (tr : E →+ ZMod 2) (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (n : ℕ) (c : ℕ → E) (Y x : E) :
    tr (Y * linEval n c x) = tr (linAdjEval n c Y * x) := by
  unfold linEval linAdjEval
  rw [Finset.mul_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show Y * (c i * x ^ (2 ^ i)) = (c i * Y) * x ^ (2 ^ i) by ring]
  exact tr_mul_pow_two_pow tr htr_sq i (c i * Y) x

/-- **Lemma `lem:linearized-interpolant(c)` (`Im L_V^* ⊆ V^⊥`)**:
`tr (L_V^*(Y) * η) = 0` for all `Y ∈ E` and `η ∈ V`. -/
theorem tr_mul_linAdj_subspace_eq_zero (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (V : Submodule (ZMod 2) E) (Y : E)
    {η : E} (hη : η ∈ V) :
    tr (linAdjEval (Module.finrank (ZMod 2) V + 1) (subspaceCoeffs V) Y * η) = 0 := by
  rw [← tr_mul_linEval tr htr_sq, ← subspacePoly_eval_eq_linEval,
    (subspacePoly_eval_eq_zero_iff V η).mpr hη, mul_zero, map_zero]

end PowerSumsAndInterpolant

/-! ## §3. Coset sum of the sheared cube (`lem:sheared-cube`) -/

section ShearedCube

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]

private lemma sum_linEval_div (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d) (c : ℕ → E)
    {x : E} (hx : x ∉ V) :
    ∑ η ∈ subspaceFinset V, linEval d c (x + η) / (x + η) = 0 := by
  have hterm : ∀ η ∈ subspaceFinset V,
      linEval d c (x + η) / (x + η) = ∑ i ∈ Finset.range d, c i * (x + η) ^ (2 ^ i - 1) := by
    intro η hη
    have hxη : x + η ≠ 0 := fun h => hx ((add_eq_zero_iff_E x η).mp h ▸ (mem_subspaceFinset V η).mp hη)
    unfold linEval; rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hp : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    rw [mul_div_assoc, show (x + η) ^ (2 ^ i) = (x + η) ^ (2 ^ i - 1) * (x + η) by
      rw [← pow_succ, Nat.sub_add_cancel hp], mul_div_cancel_right₀ _ hxη]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hilt : i < d := Finset.mem_range.mp hi
  have hexp : 2 ^ i - 1 < 2 ^ d - 1 := by
    have h1 : 2 ^ i ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
    have h3 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by decide)
    omega
  rw [← Finset.mul_sum, lem_power_sums V x (2 ^ i - 1) (by rw [hdim]; omega),
    ite_eq_right_of_eq_false _ _ (eq_false (by rw [hdim]; omega)), mul_zero]

private lemma sum_linEval_sq_div (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d) (c : ℕ → E)
    {x : E} (hx : x ∉ V) :
    ∑ η ∈ subspaceFinset V, (linEval d c (x + η)) ^ 2 / (x + η) =
      subspaceCoeffs V 0 * (c (d - 1)) ^ 2 := by
  have hterm : ∀ η ∈ subspaceFinset V,
      (linEval d c (x + η)) ^ 2 / (x + η) =
        ∑ i ∈ Finset.range d, (c i) ^ 2 * (x + η) ^ (2 ^ (i + 1) - 1) := by
    intro η hη
    have hxη : x + η ≠ 0 := fun h => hx ((add_eq_zero_iff_E x η).mp h ▸ (mem_subspaceFinset V η).mp hη)
    unfold linEval
    have hsq := sum_pow_two_pow (Finset.range d) (fun i => c i * (x + η) ^ (2 ^ i)) 1
    simp only [pow_one] at hsq
    rw [hsq, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hp : 1 ≤ 2 ^ (i + 1) := Nat.one_le_pow _ 2 (by decide)
    rw [mul_pow, ← pow_mul, ← pow_succ, mul_div_assoc,
      show (x + η) ^ (2 ^ (i + 1)) = (x + η) ^ (2 ^ (i + 1) - 1) * (x + η) by
        rw [← pow_succ, Nat.sub_add_cancel hp], mul_div_cancel_right₀ _ hxη]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [Finset.sum_eq_single (d - 1)]
  · rw [← Finset.mul_sum, Nat.sub_add_cancel hd, lem_power_sums V x (2 ^ d - 1) (by
      rw [hdim]; exact Nat.sub_lt (Nat.pos_of_ne_zero (pow_ne_zero d (by decide))) (by decide))]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hdim])), mul_comm]
  · intro i hi hne
    have hilt : i < d := Finset.mem_range.mp hi
    have hexp : 2 ^ (i + 1) - 1 < 2 ^ d - 1 := by
      have h1 : 2 ^ (i + 1) ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
      have h3 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    rw [← Finset.mul_sum, lem_power_sums V x (2 ^ (i + 1) - 1) (by rw [hdim]; omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by rw [hdim]; omega)), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma sum_pow_add_two_pow_sub_one (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d) (x : E) (i : ℕ) (hi : i < d) :
    ∑ η ∈ subspaceFinset V, (x + η) ^ (2 ^ d + 2 ^ i - 1) =
      if i = d - 1 then subspaceCoeffs V (d - 1) * subspaceCoeffs V 0 else 0 := by
  have h1i : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  have hpow_eq : ∀ η ∈ subspaceFinset V,
      (x + η) ^ (2 ^ d + 2 ^ i - 1) =
        (subspacePoly V).eval x * (x + η) ^ (2 ^ i - 1) +
        ∑ k ∈ Finset.range d, subspaceCoeffs V k * (x + η) ^ (2 ^ k + 2 ^ i - 1) := by
    intro η hη
    have hηV : η ∈ V := (mem_subspaceFinset V η).mp hη
    have hLx : (subspacePoly V).eval (x + η) = (subspacePoly V).eval x := by
      rw [subspacePoly_eval_add, (subspacePoly_eval_eq_zero_iff V η).mpr hηV, add_zero]
    rw [subspacePoly_eval_eq_linEval, hdim] at hLx
    unfold linEval at hLx
    rw [Finset.sum_range_succ, ← hdim, subspaceCoeffs_top V, one_mul, hdim] at hLx
    have hXd : (x + η) ^ (2 ^ d) =
        (subspacePoly V).eval x + ∑ k ∈ Finset.range d, subspaceCoeffs V k * (x + η) ^ (2 ^ k) := by
      rw [← hLx, add_comm _ ((x + η) ^ (2 ^ d)), add_assoc, add_self_E, add_zero]
    rw [Nat.add_sub_assoc h1i, pow_add, hXd, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [mul_assoc, ← pow_add, ← Nat.add_sub_assoc h1i]
  rw [Finset.sum_congr rfl hpow_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hfirst : ∑ η ∈ subspaceFinset V, (x + η) ^ (2 ^ i - 1) = 0 := by
    have hexp : 2 ^ i - 1 < 2 ^ d - 1 := by
      have h1 : 2 ^ i ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h2 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
      have h3 : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by decide)
      omega
    rw [lem_power_sums V x (2 ^ i - 1) (by rw [hdim]; omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by rw [hdim]; omega))]
  rw [hfirst, mul_zero, zero_add]
  have hbound : ∀ k ∈ Finset.range d, 2 ^ k + 2 ^ i - 1 ≤ 2 ^ d - 1 := fun k hk => by
    have h1 : 2 ^ k ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by have := Finset.mem_range.mp hk; omega)
    have h2 : 2 ^ i ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
    omega
  by_cases hid : i = d - 1
  · subst hid; simp only [↓reduceIte]
    rw [Finset.sum_eq_single (d - 1)]
    · rw [← Finset.mul_sum, show 2 ^ (d - 1) + 2 ^ (d - 1) - 1 = 2 ^ d - 1 by
        have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
        omega]
      rw [lem_power_sums V x (2 ^ d - 1) (by
        rw [hdim]; exact Nat.sub_lt (Nat.pos_of_ne_zero (pow_ne_zero d (by decide))) (by decide)),
        ite_eq_left_of_eq_true _ _ (eq_true (by rw [hdim]))]
    · intro k hk hkne
      have hlt : 2 ^ k + 2 ^ (d - 1) - 1 < 2 ^ d - 1 := by
        have h1 : 2 ^ k < 2 ^ (d - 1) := Nat.pow_lt_pow_right (by decide : 1 < 2)
          (by have := Finset.mem_range.mp hk; omega)
        have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
        omega
      rw [← Finset.mul_sum, lem_power_sums V x _ (by rw [hdim]; omega),
        ite_eq_right_of_eq_false _ _ (eq_false (by rw [hdim]; omega)), mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · simp only [hid, ↓reduceIte]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hlt : 2 ^ k + 2 ^ i - 1 < 2 ^ d - 1 := by
      have h1 : 2 ^ k ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2)
        (by have := Finset.mem_range.mp hk; omega)
      have h2 : 2 ^ i < 2 ^ (d - 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
      have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
      omega
    rw [← Finset.mul_sum, lem_power_sums V x _ (by rw [hdim]; omega),
      ite_eq_right_of_eq_false _ _ (eq_false (by rw [hdim]; omega)), mul_zero]

private lemma sum_linEval_cube_div (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d) (c : ℕ → E)
    {x : E} (hx : x ∉ V) :
    ∑ η ∈ subspaceFinset V, (linEval d c (x + η)) ^ 3 / (x + η) =
      subspaceCoeffs V 0 * (c (d - 1) * (if 2 ≤ d then c (d - 2) else 0) ^ 2 +
        subspaceCoeffs V (d - 1) * (c (d - 1)) ^ 3) := by
  have hterm : ∀ η ∈ subspaceFinset V,
      (linEval d c (x + η)) ^ 3 / (x + η) =
        ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d,
          c i * (c j) ^ 2 * (x + η) ^ (2 ^ i + 2 ^ (j + 1) - 1) := by
    intro η hη
    have hxη : x + η ≠ 0 := fun h => hx ((add_eq_zero_iff_E x η).mp h ▸ (mem_subspaceFinset V η).mp hη)
    have hcube : (linEval d c (x + η)) ^ 3 = linEval d c (x + η) * (linEval d c (x + η)) ^ 2 := by ring
    rw [hcube]
    unfold linEval
    have hsq := sum_pow_two_pow (Finset.range d) (fun j => c j * (x + η) ^ (2 ^ j)) 1
    simp only [pow_one] at hsq
    rw [hsq, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hp : 1 ≤ 2 ^ i + 2 ^ (j + 1) :=
      Nat.le_trans (Nat.one_le_pow i 2 (by decide)) (Nat.le_add_right _ _)
    rw [mul_pow, ← pow_mul, ← pow_succ]
    have hmul : c i * (x + η) ^ (2 ^ i) * ((c j) ^ 2 * (x + η) ^ (2 ^ (j + 1))) =
        c i * (c j) ^ 2 * (x + η) ^ (2 ^ i + 2 ^ (j + 1) - 1) * (x + η) := by
      have h1 : (x + η) ^ (2 ^ i) * (x + η) ^ (2 ^ (j + 1)) =
          (x + η) ^ (2 ^ i + 2 ^ (j + 1) - 1) * (x + η) := by
        rw [← pow_add, ← pow_succ, Nat.sub_add_cancel hp]
      calc c i * (x + η) ^ (2 ^ i) * ((c j) ^ 2 * (x + η) ^ (2 ^ (j + 1)))
          = c i * (c j) ^ 2 * ((x + η) ^ (2 ^ i) * (x + η) ^ (2 ^ (j + 1))) := by ring
        _ = c i * (c j) ^ 2 * ((x + η) ^ (2 ^ i + 2 ^ (j + 1) - 1) * (x + η)) := by rw [h1]
        _ = _ := by ring
    rw [hmul, mul_div_cancel_right₀ _ hxη]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range d,
      (∑ η ∈ subspaceFinset V, ∑ j ∈ Finset.range d,
          c i * (c j) ^ 2 * (x + η) ^ (2 ^ i + 2 ^ (j + 1) - 1)) =
        (if i = d - 1 then
          subspaceCoeffs V 0 * (c (d - 1) * (if 2 ≤ d then c (d - 2) else 0) ^ 2 +
            subspaceCoeffs V (d - 1) * (c (d - 1)) ^ 3)
        else 0) := by
    intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel hd
    rw [Finset.sum_comm]
    conv_lhs => rw [← hd_eq, Finset.sum_range_succ]
    rw [hd_eq]
    have hlast : (∑ η ∈ subspaceFinset V, c i * (c (d - 1)) ^ 2 * (x + η) ^ (2 ^ i + 2 ^ d - 1)) =
        if i = d - 1 then subspaceCoeffs V 0 * (subspaceCoeffs V (d - 1) * (c (d - 1)) ^ 3) else 0 := by
      rw [← Finset.mul_sum, show 2 ^ i + 2 ^ d - 1 = 2 ^ d + 2 ^ i - 1 by omega,
        sum_pow_add_two_pow_sub_one V hdim hd x i hilt]
      split_ifs with hid
      · subst hid; ring
      · rw [mul_zero]
    have hprev : (∑ j ∈ Finset.range (d - 1), ∑ η ∈ subspaceFinset V,
          c i * (c j) ^ 2 * (x + η) ^ (2 ^ i + 2 ^ (j + 1) - 1)) =
        if i = d - 1 then subspaceCoeffs V 0 * (c (d - 1) * (if 2 ≤ d then c (d - 2) else 0) ^ 2) else 0 := by
      by_cases hd2 : 2 ≤ d
      · by_cases hid : i = d - 1
        · subst hid; simp only [hd2, ↓reduceIte]
          rw [Finset.sum_eq_single (d - 2)]
          · rw [← Finset.mul_sum, show d - 2 + 1 = d - 1 by omega,
              show 2 ^ (d - 1) + 2 ^ (d - 1) - 1 = 2 ^ d - 1 by
                have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
                omega]
            rw [lem_power_sums V x (2 ^ d - 1) (by
              rw [hdim]; exact Nat.sub_lt (Nat.pos_of_ne_zero (pow_ne_zero d (by decide))) (by decide)),
              ite_eq_left_of_eq_true _ _ (eq_true (by rw [hdim]))]; ring
          · intro j hj hne
            have hjlt : j < d - 1 := Finset.mem_range.mp hj
            have hexp : 2 ^ (d - 1) + 2 ^ (j + 1) - 1 < 2 ^ d - 1 := by
              have h1 : 2 ^ (j + 1) < 2 ^ (d - 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
              have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
              have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by decide)
              omega
            rw [← Finset.mul_sum, lem_power_sums V x _ (by rw [hdim]; omega),
              ite_eq_right_of_eq_false _ _ (eq_false (by rw [hdim]; omega)), mul_zero]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · simp only [hid, ↓reduceIte]
          refine Finset.sum_eq_zero (fun j hj => ?_)
          have hjlt : j < d - 1 := Finset.mem_range.mp hj
          have hexp : 2 ^ i + 2 ^ (j + 1) - 1 < 2 ^ d - 1 := by
            have h1 : 2 ^ i < 2 ^ (d - 1) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
            have h2 : 2 ^ (j + 1) ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
            have h3 : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
            have hpos : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ 2 (by decide)
            omega
          rw [← Finset.mul_sum, lem_power_sums V x _ (by rw [hdim]; omega),
            ite_eq_right_of_eq_false _ _ (eq_false (by rw [hdim]; omega)), mul_zero]
      · have hd1 : d - 1 = 0 := by omega
        rw [hd1, Finset.range_zero, Finset.sum_empty]
        simp only [hd2, ↓reduceIte]; split_ifs <;> ring
    rw [hprev, hlast]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single (d - 1)
    (fun i _ hne => ite_eq_right_of_eq_false _ _ (eq_false hne))
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
  simp only [↓reduceIte]

/-- **Lemma `lem:sheared-cube`**: for every `d ≥ 1`, every `d`-dim `𝔽₂`-subspace `V ⊆ E`,
`x ∉ V`, and `z ∈ E`,
`∑_{η ∈ V} (z + λ_V(x + η))³ / (x + η) = ℓ_0 z³ / L_V(x) + κ₁ z + κ₀`. -/
theorem lem_sheared_cube (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d) (c : ℕ → E)
    {x : E} (hx : x ∉ V) (z : E) :
    let ℓ0 := subspaceCoeffs V 0
    let κ1 := ℓ0 * (c (d - 1)) ^ 2
    let κ0 := ℓ0 * (c (d - 1) * (if 2 ≤ d then c (d - 2) else 0) ^ 2 +
      subspaceCoeffs V (d - 1) * (c (d - 1)) ^ 3)
    ∑ η ∈ subspaceFinset V, (z + linEval d c (x + η)) ^ 3 / (x + η) =
      ℓ0 * z ^ 3 / (subspacePoly V).eval x + κ1 * z + κ0 := by
  intro ℓ0 κ1 κ0
  have h2 : (2 : E) = 0 := two_eq_zero_E
  have hexp : ∀ η ∈ subspaceFinset V,
      (z + linEval d c (x + η)) ^ 3 / (x + η) =
        z ^ 3 * (x + η)⁻¹ + z ^ 2 * (linEval d c (x + η) / (x + η)) +
        z * ((linEval d c (x + η)) ^ 2 / (x + η)) + (linEval d c (x + η)) ^ 3 / (x + η) := by
    intro η hη
    have hxη : x + η ≠ 0 := fun h => hx ((add_eq_zero_iff_E x η).mp h ▸ (mem_subspaceFinset V η).mp hη)
    set L := linEval d c (x + η)
    have hcube : (z + L) ^ 3 = z ^ 3 + z ^ 2 * L + z * L ^ 2 + L ^ 3 := by
      linear_combination (z ^ 2 * L + z * L ^ 2) * h2
    rw [hcube]; field_simp [hxη]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_inv_subspace_coset V hx, sum_linEval_div V hdim hd c hx,
    sum_linEval_sq_div V hdim hd c hx, sum_linEval_cube_div V hdim hd c hx]
  dsimp only [ℓ0, κ1, κ0]; ring

end ShearedCube

/-! ## §4. Post-shear closed form, root bound `≤ 3 · 2^d`, integrality, and `L^∞` bound -/

section PostShear

open scoped Classical

variable {E : Type*} [Field E] [CharP E 2] [Fintype E] [Module (ZMod 2) E]

/-- Fiber-count bound: for `γ ≠ 0` and `V` of dim `d`, the equation
`L_V^*(rt2 γ * t^{3 · 2^d} + wTilde * t^{2 · 2^d}) = uTilde` has at most `3 · 2^d` solutions `t ∈ E`. -/
theorem card_linAdj_cubic_le_three_pow (V : Submodule (ZMod 2) E) {d : ℕ}
    (_hdim : Module.finrank (ZMod 2) V = d) (γ wTilde uTilde : E) (hγ : γ ≠ 0) :
    let Lstar : E → E := linAdjEval (d + 1) (subspaceCoeffs V)
    let N := 2 ^ d
    (Finset.univ.filter (fun t : E =>
      Lstar (Char2Chowla.Part19a.rt2 γ * t ^ (3 * N) + wTilde * t ^ (2 * N)) = uTilde)).card ≤
      3 * N := by
  intro Lstar N
  set ℓ := subspaceCoeffs V
  have hℓ0 : ℓ 0 ≠ 0 := subspaceCoeffs_zero_ne_zero V
  set S := Finset.univ.filter (fun t : E =>
    Lstar (Char2Chowla.Part19a.rt2 γ * t ^ (3 * N) + wTilde * t ^ (2 * N)) = uTilde)
  let f : E → E := fun t => Char2Chowla.Part19a.rt2 γ * t ^ (3 * N) + wTilde * t ^ (2 * N)
  set P : E[X] := (∑ j ∈ Finset.range (d + 1),
    Polynomial.C ((ℓ j) ^ (2 ^ (d - j))) * Polynomial.X ^ (2 ^ (d - j))) +
    Polynomial.C (uTilde ^ N)
  have hPdeg : P.natDegree = N := by
    have hsplit : P = Polynomial.C ((ℓ 0) ^ N) * Polynomial.X ^ N +
        ((∑ j ∈ Finset.range d,
          Polynomial.C ((ℓ (j + 1)) ^ (2 ^ (d - (j + 1)))) * Polynomial.X ^ (2 ^ (d - (j + 1)))) +
        Polynomial.C (uTilde ^ N)) := by
      dsimp only [P]; rw [Finset.sum_range_succ']; simp [N]; ring
    have hlead : (Polynomial.C ((ℓ 0) ^ N) * Polynomial.X ^ N).natDegree = N := by
      rw [Polynomial.natDegree_C_mul (pow_ne_zero N hℓ0), Polynomial.natDegree_X_pow]
    have hlow : ((∑ j ∈ Finset.range d,
        Polynomial.C ((ℓ (j + 1)) ^ (2 ^ (d - (j + 1)))) * Polynomial.X ^ (2 ^ (d - (j + 1)))) +
        Polynomial.C (uTilde ^ N)).natDegree < N := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · refine natDegree_sum_lt (Finset.range d) _ (Nat.pos_of_ne_zero (pow_ne_zero d (by decide))) (fun j hj => ?_)
        have hjlt : j < d := Finset.mem_range.mp hj
        exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by
          rw [Polynomial.natDegree_X_pow]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
      · rw [Polynomial.natDegree_C]; exact Nat.pos_of_ne_zero (pow_ne_zero d (by decide))
    rw [hsplit, Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
  have hP0 : P ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hPdeg
    exact pow_ne_zero d (by decide : 2 ≠ 0) hPdeg.symm
  set T := Finset.univ.filter (fun Y : E => P.eval Y = 0)
  have hTcard : T.card ≤ N :=
    Char2Chowla.Part19a.card_filter_eval_eq_zero_le P hP0 N (le_of_eq hPdeg)
  have hmaps : ∀ t ∈ S, f t ∈ T := by
    intro t ht
    have hL : Lstar (f t) = uTilde := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hpow : (Lstar (f t)) ^ N = uTilde ^ N := congrArg (· ^ N) hL
    have hexp : (Lstar (f t)) ^ N =
        ∑ j ∈ Finset.range (d + 1), (ℓ j) ^ (2 ^ (d - j)) * (f t) ^ (2 ^ (d - j)) := by
      dsimp only [Lstar, linAdjEval, N]
      rw [sum_pow_two_pow]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      conv_lhs => rw [show d = j + (d - j) by omega]
      rw [pow_add, pow_mul, rt2Pow_pow_two_pow, mul_pow]
    simp only [P, Polynomial.eval_add, eval_sum_finset, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← hexp, hpow, add_self_E]
  have hfib : ∀ Y ∈ T, (S.filter (fun t => f t = Y)).card ≤ 3 := by
    intro Y _
    set Q : E[X] := Polynomial.C (rt2Pow (d + 1) γ) * Polynomial.X ^ 3 +
      Polynomial.C (rt2Pow d wTilde) * Polynomial.X ^ 2 + Polynomial.C (rt2Pow d Y)
    have hcoeff_ne : rt2Pow (d + 1) γ ≠ 0 := rt2Pow_ne_zero hγ
    have hQdeg : Q.natDegree = 3 := by
      have hlow : (Polynomial.C (rt2Pow d wTilde) * Polynomial.X ^ 2 +
          Polynomial.C (rt2Pow d Y)).natDegree < 3 := by
        calc _ ≤ max (Polynomial.C (rt2Pow d wTilde) * Polynomial.X ^ 2).natDegree
                  (Polynomial.C (rt2Pow d Y)).natDegree := Polynomial.natDegree_add_le _ _
          _ ≤ max 2 0 := max_le_max
              (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)) (by simp)
          _ < 3 := by decide
      have hlead : (Polynomial.C (rt2Pow (d + 1) γ) * Polynomial.X ^ 3).natDegree = 3 := by
        rw [Polynomial.natDegree_C_mul hcoeff_ne, Polynomial.natDegree_X_pow]
      rw [show Q = Polynomial.C (rt2Pow (d + 1) γ) * Polynomial.X ^ 3 +
          (Polynomial.C (rt2Pow d wTilde) * Polynomial.X ^ 2 + Polynomial.C (rt2Pow d Y)) by ring,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hlead]
    have hQ0 : Q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hQdeg; omega
    have hsub : S.filter (fun t => f t = Y) ⊆ Finset.univ.filter (fun t : E => Q.eval t = 0) := by
      intro t ht
      have hft : f t = Y := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [Q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      apply pow_two_pow_injective d
      dsimp only
      rw [add_pow_two_pow, add_pow_two_pow, mul_pow, mul_pow,
        rt2Pow_pow_two_pow, rt2Pow_pow_two_pow, zero_pow (pow_ne_zero d (by decide : 2 ≠ 0))]
      have hrt : (rt2Pow (d + 1) γ) ^ (2 ^ d) = Char2Chowla.Part19a.rt2 γ := by
        apply (Char2Chowla.Part2.frobEquiv E).injective
        change ((rt2Pow (d + 1) γ) ^ (2 ^ d)) ^ 2 = (Char2Chowla.Part19a.rt2 γ) ^ 2
        rw [← pow_mul, ← pow_succ, rt2Pow_pow_two_pow, Char2Chowla.Part19a.rt2_sq]
      rw [hrt, ← pow_mul, ← pow_mul]
      change f t + Y = 0
      rw [hft, add_self_E]
    exact (Finset.card_le_card hsub).trans
      (Char2Chowla.Part19a.card_filter_eval_eq_zero_le Q hQ0 3 (le_of_eq hQdeg))
  calc S.card ≤ T.card * 3 := Char2Chowla.Part19a.card_le_mul_of_fiber_bound S T f 3 hmaps hfib
    _ ≤ N * 3 := Nat.mul_le_mul_right 3 hTcard
    _ = 3 * N := by ring

/-- Step (ii) of `lem:post-shear`: affine shear bijection `(a, b) ↦ (x, z)` and trace phase identity. -/
private theorem post_shear_change_of_vars (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z)
    (σ D : E) (hD : D ≠ 0) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d)
    (s : E → E) (c : ℕ → E) (hc : ∀ η ∈ V, linEval d c η = s η) (u v : E) :
    let ℓ0 := subspaceCoeffs V 0
    let κ1 := ℓ0 * (c (d - 1)) ^ 2
    let κ0 := ℓ0 * (c (d - 1) * (if 2 ≤ d then c (d - 2) else 0) ^ 2 +
      subspaceCoeffs V (d - 1) * (c (d - 1)) ^ 3)
    let w := u * σ ^ 2 + v
    let wTilde := w + κ1 / D ^ 2
    let uTilde := u + linAdjEval d c w
    let k0 := w * σ * D + κ0 / D ^ 2
    walshHyper tr σ D V s u v =
      Char2Chowla.Part2.signZ2 (tr k0) *
        ∑ x ∈ Finset.univ.filter (fun x : E => x ∉ V),
          ∑ z : E, Char2Chowla.Part2.signZ2
            (tr (ℓ0 * z ^ 3 / (D ^ 2 * (subspacePoly V).eval x) + wTilde * z + uTilde * x)) := by
  intro ℓ0 κ1 κ0 w wTilde uTilde k0
  have h2 : (2 : E) = 0 := two_eq_zero_E
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  let e : E × E ≃ E × E :=
    { toFun := fun p => (p.1 + σ ^ 2 * p.2, p.2 + σ * D + linEval d c (p.1 + σ ^ 2 * p.2))
      invFun := fun q =>
        let b := q.2 + linEval d c q.1 + σ * D
        (q.1 + σ ^ 2 * b, b)
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (by
          have hb : b + σ * D + linEval d c (a + σ ^ 2 * b) + linEval d c (a + σ ^ 2 * b) + σ * D = b := by
            linear_combination (linEval d c (a + σ ^ 2 * b) + σ * D) * h2
          dsimp only; rw [hb]; linear_combination (σ ^ 2 * b) * h2)
        (by dsimp only; linear_combination (linEval d c (a + σ ^ 2 * b) + σ * D) * h2)
      right_inv := fun ⟨x, z⟩ => Prod.ext
        (by dsimp only; linear_combination (σ ^ 2 * (z + linEval d c x + σ * D)) * h2)
        (by
          dsimp only
          have hx : x + σ ^ 2 * (z + linEval d c x + σ * D) + σ ^ 2 * (z + linEval d c x + σ * D) = x := by
            linear_combination (σ ^ 2 * (z + linEval d c x + σ * D)) * h2
          rw [hx]; linear_combination (linEval d c x + σ * D) * h2) }
  unfold walshHyper
  rw [← Fintype.sum_prod_type',
    Fintype.sum_equiv e _
      (fun q : E × E =>
        if q.1 ∈ V then (0 : ℤ)
        else Char2Chowla.Part2.signZ2 (tr k0) *
          Char2Chowla.Part2.signZ2
            (tr (ℓ0 * q.2 ^ 3 / (D ^ 2 * (subspacePoly V).eval q.1) +
              wTilde * q.2 + uTilde * q.1)))
      (fun ⟨a, b⟩ => by
        set x := a + σ ^ 2 * b
        set z := b + σ * D + linEval d c x
        change chiHyper tr σ D V s a b * Char2Chowla.Part2.signZ2 (tr (u * a + v * b)) =
          if x ∈ V then 0 else _
        unfold chiHyper; dsimp only
        rw [show a + σ ^ 2 * b = x from rfl]
        by_cases hxV : x ∈ V
        · simp only [hxV, ↓reduceIte, zero_mul]
        · simp only [hxV, ↓reduceIte]
          rw [← Char2Chowla.Part2.signZ2_add, ← Char2Chowla.Part2.signZ2_add]
          congr 1
          have hsum_cube : (∑ η ∈ subspaceFinset V, (b + s η + σ * D) ^ 3 / (D ^ 2 * (x + η))) =
              (ℓ0 * z ^ 3 / (subspacePoly V).eval x + κ1 * z + κ0) / D ^ 2 := by
            rw [← lem_sheared_cube V hdim hd c hxV z, Finset.sum_div]
            refine Finset.sum_congr rfl (fun η hη => ?_)
            have hηV : η ∈ V := (mem_subspaceFinset V η).mp hη
            have hnum : b + s η + σ * D = z + linEval d c (x + η) := by
              rw [linEval_add, hc η hηV]; dsimp only [z]
              linear_combination -(linEval d c x) * h2
            rw [hnum, div_div, mul_comm (x + η) (D ^ 2)]
          rw [hsum_cube, ← map_add, ← map_add]
          have hlin : u * a + v * b =
              u * x + w * z + w * linEval d c x + w * σ * D := by
            have ha : a = x + σ ^ 2 * b := by dsimp only [x]; linear_combination -(σ ^ 2 * b) * h2
            have hb : b = z + linEval d c x + σ * D := by
              dsimp only [z]; linear_combination -(linEval d c x + σ * D) * h2
            rw [ha, hb]; dsimp only [w]; ring
          rw [hlin, map_add, map_add, map_add, map_add, tr_mul_linEval tr htr_sq d c w x]
          rw [← map_add, ← map_add, ← map_add, ← map_add]
          congr 1
          have he1 : (e (a, b)).1 = x := rfl
          have he2 : (e (a, b)).2 = z := rfl
          rw [he1, he2]
          dsimp only [wTilde, uTilde, k0]
          field_simp [hD2]
          ring)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  dsimp only
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : E => x ∉ V)]
  have hV0 : ∑ x ∈ Finset.univ.filter (fun x : E => ¬ x ∉ V),
      ∑ y : E, (if x ∈ V then (0 : ℤ)
        else Char2Chowla.Part2.signZ2 (tr k0) *
          Char2Chowla.Part2.signZ2
            (tr (ℓ0 * y ^ 3 / (D ^ 2 * (subspacePoly V).eval x) +
              wTilde * y + uTilde * x))) = 0 :=
    Finset.sum_eq_zero (fun x hx => by
      have hmem : x ∈ V := not_not.mp (Finset.mem_filter.mp hx).2
      exact Finset.sum_eq_zero (fun _ _ => ite_eq_left_of_eq_true _ _ (eq_true hmem)))
  rw [hV0, add_zero]
  refine Finset.sum_congr rfl (fun x hx => ?_)
  have hxV : x ∉ V := (Finset.mem_filter.mp hx).2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun z _ => ite_eq_right_of_eq_false _ _ (eq_false hxV))

/-- **Lemma `lem:post-shear` (i)+(ii)+(iii) (exact closed form)**:
For any `d ≥ 1`, `d`-dim `𝔽₂`-subspace `V ⊆ E`, `D ≠ 0`, and `𝔽₂`-additive `s` on `V`,
`walshHyper` has the exact post-shear closed form with root-count factor `#{t : L^*(Y(t)) = ũ} - 2^d`. -/
theorem lem_post_shear_closed_form (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D : E) (hD : D ≠ 0) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d)
    (s : E → E) (c : ℕ → E) (hc : ∀ η ∈ V, linEval d c η = s η) (u v : E) :
    let ℓ0 := subspaceCoeffs V 0
    let κ1 := ℓ0 * (c (d - 1)) ^ 2
    let κ0 := ℓ0 * (c (d - 1) * (if 2 ≤ d then c (d - 2) else 0) ^ 2 +
      subspaceCoeffs V (d - 1) * (c (d - 1)) ^ 3)
    let w := u * σ ^ 2 + v
    let wTilde := w + κ1 / D ^ 2
    let uTilde := u + linAdjEval d c w
    let k0 := w * σ * D + κ0 / D ^ 2
    let Lstar : E → E := linAdjEval (d + 1) (subspaceCoeffs V)
    let N : ℕ := 2 ^ d
    walshHyper tr σ D V s u v =
      if ∀ η ∈ V, tr (uTilde * η) = 0 then
        Char2Chowla.Part2.signZ2 (tr k0) * (Fintype.card E : ℤ) *
          (((Finset.univ.filter (fun t : E =>
            Lstar (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) +
              wTilde * t ^ (2 * N)) = uTilde)).card : ℤ) - (N : ℤ))
      else 0 := by
  intro ℓ0 κ1 κ0 w wTilde uTilde k0 Lstar N
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hstep1 := post_shear_change_of_vars tr htr_sq σ D hD V hdim hd s c hc u v
  have hstep2 : (∑ x ∈ Finset.univ.filter (fun x : E => x ∉ V),
      ∑ z : E, Char2Chowla.Part2.signZ2
        (tr (ℓ0 * z ^ 3 / (D ^ 2 * (subspacePoly V).eval x) + wTilde * z + uTilde * x))) =
      ∑ t : E, ∑ x ∈ Finset.univ.filter (fun x : E => x ∉ V),
        Char2Chowla.Part2.signZ2 (tr ((Lstar (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) +
          wTilde * t ^ (2 * N)) + uTilde) * x)) := by
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    have hxV : x ∉ V := (Finset.mem_filter.mp hx).2
    have hLx : (subspacePoly V).eval x ≠ 0 := fun h => hxV ((subspacePoly_eval_eq_zero_iff V x).mp h)
    let ez : E ≃ E := (powTwoPowEquiv (d + 1)).trans (Equiv.mulRight₀ ((subspacePoly V).eval x) hLx)
    refine (Fintype.sum_equiv ez _ _ (fun t => ?_)).symm
    congr 1
    have hz : ez t = t ^ (2 * N) * (subspacePoly V).eval x := by
      change t ^ (2 ^ (d + 1)) * (subspacePoly V).eval x = t ^ (2 * N) * (subspacePoly V).eval x
      rw [pow_succ']
    rw [hz, map_add, map_add]
    have hcub : tr (ℓ0 * (t ^ (2 * N) * (subspacePoly V).eval x) ^ 3 / (D ^ 2 * (subspacePoly V).eval x)) =
        tr (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) * (subspacePoly V).eval x) := by
      rw [← htr_sq (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) * (subspacePoly V).eval x)]
      congr 1
      rw [mul_pow, mul_pow, mul_pow, Char2Chowla.Part19a.rt2_sq, ← pow_mul, ← pow_mul]
      have he6 : 3 * N * 2 = 2 * N * 3 := by ring
      rw [he6]; field_simp [hD2, hLx]
    rw [hcub, ← map_add, ← mul_assoc wTilde, ← add_mul, show (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) +
        wTilde * t ^ (2 * N)) * (subspacePoly V).eval x =
        (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) + wTilde * t ^ (2 * N)) *
          linEval (d + 1) (subspaceCoeffs V) x by rw [← hdim, ← subspacePoly_eval_eq_linEval],
      tr_mul_linEval tr htr_sq (d + 1) (subspaceCoeffs V), ← map_add, ← add_mul]
  rw [hstep1, hstep2]
  have hinner : ∀ t : E,
      (∑ x ∈ Finset.univ.filter (fun x : E => x ∉ V),
        Char2Chowla.Part2.signZ2 (tr ((Lstar (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) +
          wTilde * t ^ (2 * N)) + uTilde) * x))) =
      (if Lstar (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) +
            wTilde * t ^ (2 * N)) = uTilde then (Fintype.card E : ℤ) else 0) -
      (if ∀ η ∈ V, tr (uTilde * η) = 0 then (N : ℤ) else 0) := by
    intro t
    set Yt := Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) + wTilde * t ^ (2 * N)
    set Θ := Lstar Yt + uTilde
    have hfull : (∑ x ∈ Finset.univ.filter (fun x : E => x ∉ V), Char2Chowla.Part2.signZ2 (tr (Θ * x))) +
        (∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (Θ * η))) =
        ∑ x : E, Char2Chowla.Part2.signZ2 (tr (Θ * x)) := by
      have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset E) (fun x : E => x ∉ V)
        (fun x => Char2Chowla.Part2.signZ2 (tr (Θ * x)))
      have hsub : Finset.univ.filter (fun x : E => ¬ x ∉ V) = subspaceFinset V := by
        ext x; simp [subspaceFinset]
      rwa [hsub] at h1
    have hVsum : ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (Θ * η)) =
        if ∀ η ∈ V, tr (uTilde * η) = 0 then (N : ℤ) else 0 := by
      have hcongr : ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (Θ * η)) =
          ∑ η ∈ subspaceFinset V, Char2Chowla.Part2.signZ2 (tr (uTilde * η)) := by
        refine Finset.sum_congr rfl (fun η hη => ?_)
        have hηV : η ∈ V := (mem_subspaceFinset V η).mp hη
        dsimp only [Θ]; rw [add_mul, map_add]
        have h0 := tr_mul_linAdj_subspace_eq_zero tr htr_sq V Yt hηV
        rw [hdim] at h0; rw [h0, zero_add]
      rw [hcongr, sum_signZ2_subspace, card_subspaceFinset, hdim]
    have hEsum : ∑ x : E, Char2Chowla.Part2.signZ2 (tr (Θ * x)) =
        if Lstar Yt = uTilde then (Fintype.card E : ℤ) else 0 := by
      rw [Char2Chowla.Part2.sum_signZ2_mul tr htr_ne Θ, show (Θ = 0) ↔ (Lstar Yt = uTilde) from
        add_eq_zero_iff_E (Lstar Yt) uTilde]
    linarith
  simp_rw [hinner]
  by_cases hperp : ∀ η ∈ V, tr (uTilde * η) = 0
  · simp only [eq_true hperp, ↓reduceIte]
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    ring
  · simp only [eq_false hperp, ↓reduceIte, sub_zero]
    have hall0 : ∀ t : E,
        Lstar (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) + wTilde * t ^ (2 * N)) ≠ uTilde := by
      intro t hEq
      apply hperp
      intro η hη
      rw [← hEq]
      have h0 := tr_mul_linAdj_subspace_eq_zero tr htr_sq V
        (Char2Chowla.Part19a.rt2 (ℓ0 / D ^ 2) * t ^ (3 * N) + wTilde * t ^ (2 * N)) hη
      rwa [hdim] at h0
    rw [Finset.sum_eq_zero (fun t _ => ite_eq_right_of_eq_false _ _ (eq_false (hall0 t))), mul_zero]

/-- **Lemma `lem:post-shear(iv)` (integrality and `g_P^{(d)} ∈ {0, ..., 2^{d+1}}`)**. -/
theorem lem_post_shear_integrality (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D : E) (hD : D ≠ 0) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d)
    (s : E → E) (hs_add : ∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂) (u v : E) :
    ∃ m : ℕ, m ≤ 2 ^ (d + 1) ∧ |walshHyper tr σ D V s u v| = (m : ℤ) * (Fintype.card E : ℤ) := by
  obtain ⟨c, _, hc⟩ := exists_linearized_interpolant d V hdim s hs_add
  rw [lem_post_shear_closed_form tr htr_sq htr_ne σ D hD V hdim hd s c hc u v]
  set wTilde := u * σ ^ 2 + v + subspaceCoeffs V 0 * c (d - 1) ^ 2 / D ^ 2
  set uTilde := u + linAdjEval d c (u * σ ^ 2 + v)
  by_cases hperp : ∀ η ∈ V, tr (uTilde * η) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hperp)]
    have hγ : subspaceCoeffs V 0 / D ^ 2 ≠ 0 :=
      div_ne_zero (subspaceCoeffs_zero_ne_zero V) (pow_ne_zero 2 hD)
    have hle := card_linAdj_cubic_le_three_pow V hdim (subspaceCoeffs V 0 / D ^ 2) wTilde uTilde hγ
    set k := (Finset.univ.filter (fun t : E =>
      linAdjEval (d + 1) (subspaceCoeffs V)
        (Char2Chowla.Part19a.rt2 (subspaceCoeffs V 0 / D ^ 2) * t ^ (3 * 2 ^ d) +
          wTilde * t ^ (2 * 2 ^ d)) = uTilde)).card
    refine ⟨Int.natAbs ((k : ℤ) - ((2 ^ d : ℕ) : ℤ)), ?_, ?_⟩
    · have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ']
      have hk : k ≤ 3 * 2 ^ d := by simpa only [k] using hle
      omega
    · rw [abs_mul, abs_mul, Char2Chowla.Part2.abs_signZ2, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), Int.natCast_natAbs, mul_comm]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hperp)]
    exact ⟨0, Nat.zero_le _, by simp⟩

/-- **Lemma `lem:post-shear(iv)` (uniform `L^∞` bound `sup |χ̂_P^V| ≤ 2^{d+1} q_P`)**. -/
theorem lem_post_shear_linf (tr : E →+ ZMod 2)
    (htr_sq : ∀ z : E, tr (z ^ 2) = tr z) (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D : E) (hD : D ≠ 0) (V : Submodule (ZMod 2) E) {d : ℕ}
    (hdim : Module.finrank (ZMod 2) V = d) (hd : 1 ≤ d)
    (s : E → E) (hs_add : ∀ η₁ ∈ V, ∀ η₂ ∈ V, s (η₁ + η₂) = s η₁ + s η₂) (u v : E) :
    |walshHyper tr σ D V s u v| ≤ (2 ^ (d + 1) : ℤ) * (Fintype.card E : ℤ) := by
  obtain ⟨m, hm, heq⟩ := lem_post_shear_integrality tr htr_sq htr_ne σ D hD V hdim hd s hs_add u v
  rw [heq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Nat.cast_nonneg _)

end PostShear

end Char2Chowla.Part22a2
