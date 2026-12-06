import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part23a1EvenOrder2sCosetCollapse
import Char2Chowla.Part23b1GoodFibreAndMasterTwoTerm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset BigOperators

namespace Char2Chowla.Part23b2

/-!
# Part 23b2: Unconditional Theorem 1.3(i)–(ii) over `(ZMod 2)[X]`

This module derives from `Part23b1.master_2s_q0_weighted_two_term_bound`:

* `even_coset_invariant_sum_decomp_nonzero` — exact coset decomposition on the `F₁ ≠ 0` bulk for
  any even-branch coset-invariant subset `A ⊆ F_{m, d}(𝔽₂)`.
* `family_Fmd_subfamily_card_exact` & `family_Fmd_subfamily_density_exact` — exact cardinality
  `2^{2m + 1 - K}` and density `2^{1 - K}` of `F_{m, m - K}(𝔽₂)` inside `M_{2m}(𝔽₂)`.
* `theorem_1_3_ii_two_term` & `theorem_1_3_ii_single_term` — unconditional Theorem 1.3(ii).
* `theorem_1_3_i_exponential_saving` & `theorem_1_3_i_two_thirds` — unconditional Theorem 1.3(i).
-/

private lemma even_coset_monic_helper {m : ℕ} {F₁ : (ZMod 2)[X]} (hF₁ : F₁ ≠ 0)
    (he : F₁.natDegree < m)
    (R : Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    (R.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1)).Monic ∧
    (R.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1)).natDegree = m := by
  have hFm := Part17a.monic_of_ne_zero hF₁
  have hXp : (Polynomial.X : (ZMod 2)[X]) ^ (m - F₁.natDegree) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hFXm := hFm.mul (Polynomial.monic_X_pow (m - F₁.natDegree))
  have hFXdeg : (F₁ * Polynomial.X ^ (m - F₁.natDegree)).natDegree = m := by
    rw [Polynomial.natDegree_mul hF₁ hXp, Polynomial.natDegree_X_pow]; omega
  have hsmall : (F₁ * Q.1 + R.1).degree < (F₁ * Polynomial.X ^ (m - F₁.natDegree)).degree := by
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hF₁ hXp), hFXdeg]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rcases eq_or_ne Q.1 0 with hQ0 | hQ0
      · rw [hQ0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
      · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hF₁,
          Polynomial.degree_eq_natDegree hQ0, ← Nat.cast_add]
        have hQlt := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) Q.2
        exact_mod_cast (by omega : F₁.natDegree + Q.1.natDegree < m)
    · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp R.2) (by exact_mod_cast le_of_lt he)
  have heq : R.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q.1) =
      F₁ * Polynomial.X ^ (m - F₁.natDegree) + (F₁ * Q.1 + R.1) := by ring
  rw [heq]
  exact ⟨hFXm.add_of_left hsmall, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsmall, hFXdeg]⟩

private lemma even_coset_bij_helper {m : ℕ} {F₁ : (ZMod 2)[X]} (hF₁ : F₁ ≠ 0)
    (he : F₁.natDegree < m) :
    Function.Bijective
      (fun p : Polynomial.degreeLT (ZMod 2) F₁.natDegree ×
          Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) =>
        (⟨p.1.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + p.2.1),
          even_coset_monic_helper hF₁ he p.1 p.2⟩ : Part7.MonicDeg m)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨R₁, Q₁⟩ ⟨R₂, Q₂⟩ hEq
    have hv : R₁.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q₁.1) =
        R₂.1 + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + Q₂.1) := congrArg Subtype.val hEq
    have hsub : R₁.1 - R₂.1 = F₁ * (Q₂.1 - Q₁.1) := by linear_combination hv
    have hQeq : Q₁ = Q₂ := by
      apply Subtype.ext; by_contra hne
      have hsubQ : Q₂.1 - Q₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      rcases Nat.eq_zero_or_pos F₁.natDegree with h0 | hpos
      · have hR1 : R₁.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := h0 ▸ R₁.2
        have hR2 : R₂.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := h0 ▸ R₂.2
        rw [Part23b1.eq_zero_of_mem_degreeLT_zero hR1, Part23b1.eq_zero_of_mem_degreeLT_zero hR2,
          sub_self] at hsub
        exact hsubQ ((mul_eq_zero.mp hsub.symm).resolve_left hF₁)
      · have hdegL : (R₁.1 - R₂.1).natDegree < F₁.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
            (max_lt (Part23b1.natDegree_lt_of_mem_degreeLT hpos R₁.2)
              (Part23b1.natDegree_lt_of_mem_degreeLT hpos R₂.2))
        have hdegR := Polynomial.natDegree_mul hF₁ hsubQ
        rw [hsub, hdegR] at hdegL; omega
    subst hQeq
    exact Prod.ext (Subtype.ext (by linear_combination hv)) rfl
  · rw [Fintype.card_prod, Part23b1.card_degreeLT_zmod2, Part23b1.card_degreeLT_zmod2,
      Part7.card_monic_deg_zmod2, ← pow_add, show F₁.natDegree + (m - F₁.natDegree) = m by omega]

/-- Exact coset decomposition on the `F₁ ≠ 0` bulk for any even-branch coset-invariant subset
`A ⊆ F_{m, d}(𝔽₂)`, separating the trivial `F₁ = 0` slice (bounded by `2^m`). -/
theorem even_coset_invariant_sum_decomp_nonzero
    (s m d : ℕ) (hd : d < m) (h : Fin (2 * s) → (ZMod 2)[X])
    (A : Finset (Part7.FamilyFmd m d)) (hA : Part23b1.IsEvenCosetInvariant m d A) :
    ∃ w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ,
      (∀ F₁ R c, |w F₁ R c| ≤ 1) ∧
      |(∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ))| ≤
        (2 : ℝ) ^ m +
        |∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
          ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
              w F₁.1 R.1 (Q.1.coeff 0) *
                ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)| := by
  classical
  let w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ := fun F₁ R _ =>
    if hF : F₁ ∈ Polynomial.degreeLT (ZMod 2) (d + 1) ∧ F₁ ≠ 0 ∧
        R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree then
      have he : F₁.natDegree < m := by have := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) hF.1; omega
      let F₀0 : Part7.MonicDeg m := ⟨R + F₁ * (Polynomial.X ^ (m - F₁.natDegree) + 0),
        even_coset_monic_helper hF.2.1 he ⟨R, hF.2.2⟩ 0⟩
      if Part7.fmdEquiv m d (F₀0, ⟨F₁, hF.1⟩) ∈ A then 1 else 0
    else 0
  refine ⟨w, fun F₁ R c => by dsimp only [w]; split_ifs <;> norm_num, ?_⟩
  have hstep1 :
      (∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)) =
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
        ∑ F₀ : Part7.MonicDeg m,
          (if Part7.fmdEquiv m d (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2) : ℤ) : ℝ) := by
    have hA_eq : (∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)) =
        ∑ F : Part7.FamilyFmd m d,
          if F ∈ A then ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ) else 0 := by
      rw [← Finset.sum_filter]; congr 1; ext F; simp
    have h1 : (∑ F : Part7.FamilyFmd m d,
          if F ∈ A then ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ) else 0) =
        ∑ p : Part7.MonicDeg m × Polynomial.degreeLT (ZMod 2) (d + 1),
          if Part7.fmdEquiv m d p ∈ A then
            ((∏ j : Fin (2 * s), Part7.muZMod2 ((Part7.fmdEquiv m d p).1 + (h j) ^ 2) : ℤ) : ℝ)
          else 0 :=
      (Fintype.sum_equiv (Part7.fmdEquiv m d) _ _ (fun _ => rfl)).symm
    rw [hA_eq, h1, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun F₁ _ => Finset.sum_congr rfl fun F₀ _ => ?_
    by_cases hmem : Part7.fmdEquiv m d (F₀, F₁) ∈ A
    · rw [ite_eq_left hmem, ite_eq_left hmem, one_mul]; rfl
    · rw [ite_eq_right hmem, ite_eq_right hmem, zero_mul]
  have hnonzero_eq : ∀ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1), F₁.1 ≠ 0 →
      (∑ F₀ : Part7.MonicDeg m,
        (if Part7.fmdEquiv m d (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
          ((∏ j : Fin (2 * s), Part7.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2) : ℤ) : ℝ)) =
      ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
        ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
          w F₁.1 R.1 (Q.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ) := by
    intro F₁ hF₁
    have he : F₁.1.natDegree < m := by have := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) F₁.2; omega
    let eCos := Equiv.ofBijective _ (even_coset_bij_helper hF₁ he)
    rw [← Fintype.sum_equiv eCos _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun Q _ => ?_
    congr 1; dsimp only [w]; rw [dite_eq_left ⟨F₁.2, hF₁, R.2⟩]
    have hiff : Part7.fmdEquiv m d (eCos (R, Q), F₁) ∈ A ↔
        Part7.fmdEquiv m d (⟨R.1 + F₁.1 * (Polynomial.X ^ (m - F₁.1.natDegree) + 0),
          even_coset_monic_helper hF₁ he R 0⟩, ⟨F₁.1, F₁.2⟩) ∈ A := by
      refine hA _ _ F₁ ⟨Q.1, ?_⟩
      change (R.1 + F₁.1 * (Polynomial.X ^ (m - F₁.1.natDegree) + Q.1)) -
        (R.1 + F₁.1 * (Polynomial.X ^ (m - F₁.1.natDegree) + 0)) = F₁.1 * Q.1; ring
    simp [hiff]
  have hzero_rhs : ∀ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1), F₁.1 = 0 →
      (∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
        ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
          w F₁.1 R.1 (Q.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ)) = 0 := by
    intro F₁ hF₁
    refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun Q _ => ?_
    have hw0 : w F₁.1 R.1 (Q.1.coeff 0) = 0 := by dsimp only [w]; rw [dite_eq_right (fun hc => hc.2.1 hF₁)]
    rw [hw0, zero_mul]
  rw [hstep1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Polynomial.degreeLT (ZMod 2) (d + 1)))]
  have hrest_eq :
      (∑ F₁ ∈ Finset.univ.erase (0 : Polynomial.degreeLT (ZMod 2) (d + 1)),
        ∑ F₀ : Part7.MonicDeg m,
          (if Part7.fmdEquiv m d (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + (h j) ^ 2) : ℤ) : ℝ)) =
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) (d + 1),
        ∑ R : Polynomial.degreeLT (ZMod 2) F₁.1.natDegree,
          ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.1.natDegree),
            w F₁.1 R.1 (Q.1.coeff 0) *
              ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁.1 R.1 Q.1 + (h j) ^ 2) : ℤ) : ℝ) := by
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Polynomial.degreeLT (ZMod 2) (d + 1))),
      hzero_rhs 0 rfl, zero_add]
    exact Finset.sum_congr rfl fun F₁ hF₁ =>
      (hnonzero_eq F₁ (fun h0 => (Finset.mem_erase.mp hF₁).1 (Subtype.ext h0))).symm
  rw [hrest_eq]
  refine (abs_add_le _ _).trans (add_le_add ?_ (le_refl _))
  calc |∑ F₀ : Part7.MonicDeg m, _|
      ≤ ∑ F₀ : Part7.MonicDeg m,
          |(if Part7.fmdEquiv m d (F₀, 0) ∈ A then (1 : ℝ) else 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (F₀.1 ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 + (h j) ^ 2) : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _F₀ : Part7.MonicDeg m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun F₀ _ => ?_
        rw [abs_mul]
        have h1 : |(if Part7.fmdEquiv m d (F₀, 0) ∈ A then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
        have h2 : |((∏ j : Fin (2 * s), Part7.muZMod2 (F₀.1 ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 + (h j) ^ 2) : ℤ) : ℝ)| ≤ 1 := by
          have hZ : |∏ j : Fin (2 * s), Part7.muZMod2 (F₀.1 ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 + (h j) ^ 2)| ≤ 1 := by
            rw [Finset.abs_prod]
            calc (∏ j : Fin (2 * s), |Part7.muZMod2 (F₀.1 ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 + (h j) ^ 2)|)
                ≤ ∏ _j : Fin (2 * s), (1 : ℤ) :=
                  Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
                    by_cases hsq : Squarefree (F₀.1 ^ 2 + Polynomial.X * (0 : (ZMod 2)[X]) ^ 2 + (h j) ^ 2)
                    · rw [Part7.mu_eq_pow_factors _ hsq]; simp
                    · rw [Part7.mu_of_not_squarefree _ hsq]; simp
              _ = 1 := by simp
          rw [← Int.cast_abs]; exact_mod_cast hZ
        exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    _ = (2 : ℝ) ^ m := by
        simp only [Finset.sum_const, Finset.card_univ, Part7.card_monic_deg_zmod2, nsmul_eq_mul, mul_one]
        push_cast; rfl

/-- **Theorem 1.3(ii), exact cardinality**: `|F_{m, m - K}(𝔽₂)| = 2^{2m + 1 - K}` for `1 ≤ K ≤ m`. -/
theorem family_Fmd_subfamily_card_exact (m K : ℕ) (hK1 : 1 ≤ K) (hKm : K ≤ m) :
    Fintype.card (Part7.FamilyFmd m (m - K)) = 2 ^ (2 * m + 1 - K) := by
  rw [Part7.family_Fmd_card_exact m (m - K) (by omega)]
  congr 1; omega

/-- **Theorem 1.3(ii), exact density inside `M_{2m}(𝔽₂)`**:
`|F_{m, m - K}(𝔽₂)| / |M_{2m}(𝔽₂)| = 2^{1 - K}` for `1 ≤ K ≤ m`. -/
theorem family_Fmd_subfamily_density_exact (m K : ℕ) (hK1 : 1 ≤ K) (hKm : K ≤ m) :
    (Fintype.card (Part7.FamilyFmd m (m - K)) : ℝ) / (Fintype.card (Part7.MonicDeg (2 * m)) : ℝ) =
      (2 : ℝ) ^ (1 - (K : ℤ)) := by
  rw [family_Fmd_subfamily_card_exact m K hK1 hKm, Part7.card_monic_deg_zmod2]
  push_cast
  have h1 : (2 : ℝ) ^ (2 * m + 1 - K) = (2 : ℝ) ^ ((2 * m + 1 - K : ℕ) : ℤ) := (zpow_natCast _ _).symm
  have h2 : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ ((2 * m : ℕ) : ℤ) := (zpow_natCast _ _).symm
  rw [h1, h2, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

/-- **Unconditional Theorem 1.3(ii) (two-term bound)** over `(ZMod 2)[X]`. -/
theorem theorem_1_3_ii_two_term
    (s : ℕ) (hs : 1 ≤ s) (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m K : ℕ), 1 ≤ K → K ≤ m →
      ∀ (A : Finset (Part7.FamilyFmd m (m - K))), Part23b1.IsEvenCosetInvariant m (m - K) A →
        (1 / (Fintype.card (Part7.FamilyFmd m (m - K)) : ℝ)) *
          |∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
          C * ((m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) +
               (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-(K : ℝ) / 2)) := by
  set C1 : ℝ := 1 + (2 : ℝ) ^ ((Part23a1.Hmax h : ℝ) / 2) +
    8 * (2 : ℝ) ^ (((Part23a1.shiftDelta h).natDegree : ℝ) / 2)
  set C2 : ℝ := 4 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h).natDegree : ℝ) / 2) *
    Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)
  refine ⟨max C1 C2, lt_of_lt_of_le (by positivity : (0 : ℝ) < C1) (le_max_left _ _), ?_⟩
  intro m K hK1 hKm A hA
  let d := m - K
  have hd : d < m := by omega
  have hcard : (Fintype.card (Part7.FamilyFmd m d) : ℝ) = (2 : ℝ) ^ (m + d + 1) := by
    rw [Part7.family_Fmd_card_exact m d hd]; push_cast; rfl
  rw [show (Fintype.card (Part7.FamilyFmd m (m - K)) : ℝ) = (2 : ℝ) ^ (m + d + 1) from hcard]
  obtain ⟨w, hw, hdec⟩ := even_coset_invariant_sum_decomp_nonzero s m d hd h A hA
  have hmas := Part23b1.master_2s_q0_weighted_two_term_bound s m d hs hd h hinj w hw
  have hzero_term : (1 / (2 : ℝ) ^ (m + d + 1)) * (2 : ℝ) ^ m ≤
      (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    have hpow : (1 / (2 : ℝ) ^ (m + d + 1)) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) := by
      rw [one_div, ← Real.rpow_natCast (2 : ℝ) (m + d + 1), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_; push_cast; linarith
    have hp : 0 ≤ (2 : ℝ) ^ (-((d : ℝ) - (m : ℝ) / 2)) := by positivity
    nlinarith
  have hd_cast : (d : ℝ) - (m : ℝ) / 2 = (m : ℝ) / 2 - (K : ℝ) := by
    have hd_sub : (d : ℝ) = (m : ℝ) - (K : ℝ) := Nat.cast_sub hKm
    linarith
  have hmd_cast : ((m - d : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast (by omega : m - d = K)
  have hbound : (1 / (2 : ℝ) ^ (m + d + 1)) *
      |∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
      C1 * ((m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ)))) +
      C2 * ((m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-(K : ℝ) / 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hdec (by positivity : 0 ≤ 1 / (2 : ℝ) ^ (m + d + 1))
    rw [mul_add] at h1
    refine h1.trans ?_
    have hcomb := add_le_add hzero_term hmas
    rw [hd_cast, hmd_cast] at hcomb
    exact hcomb.trans_eq (by dsimp only [C1, C2]; ring)
  refine hbound.trans ?_
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left C1 C2) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right C1 C2) (by positivity))

/-- **Unconditional Theorem 1.3(ii) (restricted single-term bound on `1 ≤ K ≤ m / 3`)**. -/
theorem theorem_1_3_ii_single_term
    (s : ℕ) (hs : 1 ≤ s) (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m K : ℕ), 1 ≤ K → 3 * K ≤ m →
      ∀ (A : Finset (Part7.FamilyFmd m (m - K))), Part23b1.IsEvenCosetInvariant m (m - K) A →
        (1 / (Fintype.card (Part7.FamilyFmd m (m - K)) : ℝ)) *
          |∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
          C * (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(K : ℝ) / 2) := by
  obtain ⟨C0, hC0, htwo⟩ := theorem_1_3_ii_two_term s hs h hinj
  refine ⟨2 * C0, by positivity, ?_⟩
  intro m K hK1 h3K A hA
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h1 := htwo m K hK1 (by omega) A hA
  have hexp1 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ Part23b1.Cexp s := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hm1 (Part23b1.two_le_Cexp s)
  have hexp2 : (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) ≤ (m : ℝ) ^ Part23b1.Cexp s :=
    Real.rpow_le_rpow_of_exponent_le hm1 (Part23b1.sqrt_six_sub_one_le_Cexp s)
  have hpow : (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : (3 * K : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3K
    linarith
  refine h1.trans ?_
  have ht1 := mul_le_mul hexp1 hpow (by positivity) (by positivity)
  have ht2 := mul_le_mul_of_nonneg_right hexp2 (by positivity : 0 ≤ (2 : ℝ) ^ (-(K : ℝ) / 2))
  calc C0 * _ ≤ C0 * ((m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(K : ℝ) / 2) +
          (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(K : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC0.le
    _ = 2 * C0 * (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(K : ℝ) / 2) := by ring

/-- **Unconditional Theorem 1.3(i) (exponential saving on `F_{m, ⌊θ m⌋}(𝔽₂)`)**. -/
theorem theorem_1_3_i_exponential_saving
    (s : ℕ) (hs : 1 ≤ s) (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h)
    (θ : ℝ) (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m →
      ∀ (A : Finset (Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊)),
        Part23b1.IsEvenCosetInvariant m ⌊θ * (m : ℝ)⌋₊ A →
        (1 / (Fintype.card (Part7.FamilyFmd m ⌊θ * (m : ℝ)⌋₊) : ℝ)) *
          |∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
          C * (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
  obtain ⟨C0, hC0, htwo⟩ := theorem_1_3_ii_two_term s hs h hinj
  refine ⟨3 * C0, by positivity, ?_⟩
  intro m hm A hA
  let d := ⌊θ * (m : ℝ)⌋₊
  have hd_lt : d < m := by
    have h1 : (d : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
    have h2 : θ * (m : ℝ) < (m : ℝ) := by
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      nlinarith
    exact_mod_cast (lt_of_le_of_lt h1 h2)
  let K := m - d
  have hdmK : d = m - K := by omega
  have hcast : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (B : Finset (Part7.FamilyFmd m d₁)),
      (1 / (Fintype.card (Part7.FamilyFmd m d₁) : ℝ)) *
        |∑ F ∈ B, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)| =
      (1 / (Fintype.card (Part7.FamilyFmd m d₂) : ℝ)) *
        |∑ F ∈ (hd ▸ B), ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)| := by
    rintro d₁ _ rfl B; rfl
  have hcast_inv : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (B : Finset (Part7.FamilyFmd m d₁)),
      Part23b1.IsEvenCosetInvariant m d₁ B → Part23b1.IsEvenCosetInvariant m d₂ (hd ▸ B) := by
    rintro d₁ _ rfl B hB; exact hB
  have h1 := htwo m K (by omega) (by omega) (hdmK ▸ A) (hcast_inv d (m - K) hdmK A hA)
  rw [hcast d (m - K) hdmK A]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hexp1 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ Part23b1.Cexp s := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hm1 (Part23b1.two_le_Cexp s)
  have hexp2 : (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) ≤ (m : ℝ) ^ Part23b1.Cexp s :=
    Real.rpow_le_rpow_of_exponent_le hm1 (Part23b1.sqrt_six_sub_one_le_Cexp s)
  have hd_lo : θ * (m : ℝ) - 1 < (d : ℝ) := by linarith [Nat.lt_floor_add_one (θ * (m : ℝ))]
  have hd_hi : (d : ℝ) ≤ θ * (m : ℝ) := Nat.floor_le (by positivity)
  have hK_cast : (K : ℝ) = (m : ℝ) - (d : ℝ) := by exact_mod_cast Nat.cast_sub (le_of_lt hd_lt)
  have hpow1 : (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) ≤ 2 * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
    have h2eq : 2 * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) =
        (2 : ℝ) ^ (1 + -Part23b1.deltaTheta θ * (m : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2eq]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hδ : Part23b1.deltaTheta θ ≤ θ - 1 / 2 := min_le_left _ _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith
  have hpow2 : (2 : ℝ) ^ (-(K : ℝ) / 2) ≤ (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hδ : Part23b1.deltaTheta θ ≤ (1 - θ) / 2 := min_le_right _ _
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith
  refine h1.trans ?_
  have ht1 : (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) ≤
      2 * ((m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ))) := by
    calc _ ≤ (m : ℝ) ^ Part23b1.Cexp s * (2 * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ))) :=
          mul_le_mul hexp1 hpow1 (by positivity) (by positivity)
      _ = _ := by ring
  have ht2 := mul_le_mul hexp2 hpow2 (by positivity) (by positivity)
  calc C0 * _ ≤ C0 * (2 * ((m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ))) +
          (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC0.le
    _ = 3 * C0 * (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by ring

/-- **Theorem 1.3(i) at `θ = 2/3`**: unconditional `O(m^{C_s} · 2^{-m/6})` exponential saving. -/
theorem theorem_1_3_i_two_thirds
    (s : ℕ) (hs : 1 ≤ s) (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m →
      ∀ (A : Finset (Part7.FamilyFmd m ⌊((2 : ℝ) / 3) * (m : ℝ)⌋₊)),
        Part23b1.IsEvenCosetInvariant m ⌊((2 : ℝ) / 3) * (m : ℝ)⌋₊ A →
        (1 / (Fintype.card (Part7.FamilyFmd m ⌊((2 : ℝ) / 3) * (m : ℝ)⌋₊) : ℝ)) *
          |∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
          C * (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(m : ℝ) / 6) := by
  obtain ⟨C, hC, hmain⟩ := theorem_1_3_i_exponential_saving s hs h hinj (2 / 3) (by norm_num) (by norm_num)
  refine ⟨C, hC, fun m hm A hA => ?_⟩
  have hδ : Part23b1.deltaTheta (2 / 3) = 1 / 6 := by unfold Part23b1.deltaTheta; norm_num
  have hbound := hmain m hm A hA
  rw [hδ] at hbound
  exact hbound.trans_eq (by congr 1; congr 1; ring)

end Char2Chowla.Part23b2
