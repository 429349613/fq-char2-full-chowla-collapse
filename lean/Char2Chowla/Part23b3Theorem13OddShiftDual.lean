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

namespace Char2Chowla.Part23b3

/-!
# Part 23b3: Unconditional Theorem 1.3(iii) — Odd-Shift Dual `F_{m, d}^{odd}(𝔽₂)`

This module formalizes the odd-degree dual family
`F_{m, d}^{odd}(𝔽₂) = {F₀² + X F₁² : deg F₀ ≤ d, F₁ ∈ M_m(𝔽₂)}`
and unconditionally proves Theorem 1.3(iii) for odd shifts `h_j^{odd} = X · h̃_j²` and any
odd-coset-invariant subset `A^{odd} ⊆ F_{m, d}^{odd}(𝔽₂)` (membership depends only on
`(F₀, F₁ mod F₀)`).
-/

/-! ## 1. The odd-degree dual family `F_{m, d}^{odd}(𝔽₂)` and odd coset predicate -/

private lemma zmod2_add_sq_poly (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)
  calc (p + q) ^ 2 = p ^ 2 + q ^ 2 + 2 * (p * q) := by ring
    _ = p ^ 2 + q ^ 2 := by rw [h2, zero_mul, add_zero]

/-- The odd-degree dual Frobenius-split family
`F_{m, d}^{odd}(𝔽₂) = {F₀² + X F₁² : deg F₀ ≤ d, F₁ ∈ M_m(𝔽₂)}`. -/
def FamilyFmdOdd (m d : ℕ) : Type :=
  {F : (ZMod 2)[X] // ∃ p : Polynomial.degreeLT (ZMod 2) (d + 1) × Part7.MonicDeg m,
    F = p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2}

/-- Forward Frobenius-splitting map for `F_{m, d}^{odd}(𝔽₂)`. -/
noncomputable def fmdOddToFun (m d : ℕ)
    (p : Polynomial.degreeLT (ZMod 2) (d + 1) × Part7.MonicDeg m) : FamilyFmdOdd m d :=
  ⟨p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2, ⟨p, rfl⟩⟩

/-- Frobenius-splitting bijection `degreeLT (d + 1) × M_m(𝔽₂) ≃ F_{m, d}^{odd}(𝔽₂)`. -/
noncomputable def fmdOddEquiv (m d : ℕ) :
    Polynomial.degreeLT (ZMod 2) (d + 1) × Part7.MonicDeg m ≃ FamilyFmdOdd m d where
  toFun := fmdOddToFun m d
  invFun F := Classical.choose F.2
  left_inv p := by
    have hq : p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 =
        (Classical.choose (fmdOddToFun m d p).2).1.1 ^ 2 +
          Polynomial.X * (Classical.choose (fmdOddToFun m d p).2).2.1 ^ 2 :=
      Classical.choose_spec (fmdOddToFun m d p).2
    have huniq := Part7.frobenius_split_unique hq
    exact Prod.ext (Subtype.ext huniq.1.symm) (Subtype.ext huniq.2.symm)
  right_inv F := Subtype.ext (Classical.choose_spec F.2).symm

noncomputable instance instFintypeFamilyFmdOdd (m d : ℕ) : Fintype (FamilyFmdOdd m d) :=
  Fintype.ofEquiv _ (fmdOddEquiv m d)

/-- Exact cardinality `|F_{m, d}^{odd}(𝔽₂)| = 2^{m + d + 1}`. -/
theorem family_FmdOdd_card_exact (m d : ℕ) :
    Fintype.card (FamilyFmdOdd m d) = 2 ^ (m + d + 1) := by
  rw [← Fintype.card_congr (fmdOddEquiv m d), Fintype.card_prod,
    Part23b1.card_degreeLT_zmod2, Part7.card_monic_deg_zmod2, ← pow_add]
  congr 1; omega

/-- Exact density of `F_{m, m - K}^{odd}(𝔽₂)` inside `M_{2m + 1}(𝔽₂)`: `2^{-K}`. -/
theorem family_FmdOdd_subfamily_density_exact (m K : ℕ) (hK : K ≤ m) :
    (Fintype.card (FamilyFmdOdd m (m - K)) : ℝ) /
      (Fintype.card (Part7.MonicDeg (2 * m + 1)) : ℝ) = (2 : ℝ) ^ (-(K : ℤ)) := by
  rw [family_FmdOdd_card_exact, Part7.card_monic_deg_zmod2]
  push_cast
  have h1 : (2 : ℝ) ^ (m + (m - K) + 1) = (2 : ℝ) ^ ((m + (m - K) + 1 : ℕ) : ℤ) :=
    (zpow_natCast _ _).symm
  have h2 : (2 : ℝ) ^ (2 * m + 1) = (2 : ℝ) ^ ((2 * m + 1 : ℕ) : ℤ) :=
    (zpow_natCast _ _).symm
  rw [h1, h2, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

/-- **Canonical odd coset-invariance predicate** (Theorem 1.3(iii)):
membership of `F = F₀² + X F₁² ∈ F_{m, d}^{odd}(𝔽₂)` in `A` depends solely on
`(F₀, F₁ mod F₀)`. -/
def IsOddCosetInvariant (m d : ℕ) (A : Finset (FamilyFmdOdd m d)) : Prop :=
  ∀ (F₀ : Polynomial.degreeLT (ZMod 2) (d + 1)) (F₁ F₁' : Part7.MonicDeg m),
    F₀.1 ∣ (F₁.1 - F₁'.1) →
      (fmdOddEquiv m d (F₀, F₁) ∈ A ↔ fmdOddEquiv m d (F₀, F₁') ∈ A)

/-- The full odd family `F_{m, d}^{odd}(𝔽₂)` is odd-coset-invariant. -/
theorem isOddCosetInvariant_univ (m d : ℕ) :
    IsOddCosetInvariant m d (Finset.univ : Finset (FamilyFmdOdd m d)) :=
  fun _ _ _ _ => by simp

open Classical in
/-- Any simultaneously squarefree odd-shift subfamily is odd-coset-invariant. -/
theorem isOddCosetInvariant_admissible (m d L : ℕ) (h_tilde : Fin L → (ZMod 2)[X]) :
    IsOddCosetInvariant m d
      ((Finset.univ : Finset (FamilyFmdOdd m d)).filter
        (fun F => ∀ j : Fin L, Squarefree (F.1 + Polynomial.X * (h_tilde j) ^ 2))) := by
  intro F₀ F₁ F₁' hdvd
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hsq : ∀ (G : Part7.MonicDeg m) (j : Fin L),
      Squarefree ((fmdOddEquiv m d (F₀, G)).1 + Polynomial.X * (h_tilde j) ^ 2) ↔
        IsCoprime F₀.1 (G.1 + h_tilde j) := by
    intro G j
    have heq : (fmdOddEquiv m d (F₀, G)).1 + Polynomial.X * (h_tilde j) ^ 2 =
        Part7.cosetPoly (G.1 + h_tilde j) F₀.1 0 := by
      change F₀.1 ^ 2 + Polynomial.X * G.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2 =
        (F₀.1 + (G.1 + h_tilde j) * 0) ^ 2 + Polynomial.X * (G.1 + h_tilde j) ^ 2
      rw [mul_zero, add_zero, zmod2_add_sq_poly]; ring
    rw [heq]
    constructor
    · intro hsf; by_contra hnc
      have hz := Part7.coset_mobius_product_eq_zero_of_not_coprime (G.1 + h_tilde j) F₀.1 0 0 (Or.inl hnc)
      have h0 : Part7.cosetPoly (G.1 + h_tilde j) F₀.1 0 + (0 : (ZMod 2)[X]) ^ 2 =
          Part7.cosetPoly (G.1 + h_tilde j) F₀.1 0 := by simp
      rw [h0] at hz
      have hmu0 := mul_self_eq_zero.mp hz
      rw [Part7.mu_eq_pow_factors _ hsf] at hmu0
      exact pow_ne_zero _ (by decide) hmu0
    · intro hc
      exact (Part7.coset_mobius_product_pm_one (G.1 + h_tilde j) F₀.1 0 0 hc (by simpa using hc)).1
  have hiff : ∀ j : Fin L,
      IsCoprime F₀.1 (F₁.1 + h_tilde j) ↔ IsCoprime F₀.1 (F₁'.1 + h_tilde j) := by
    intro j; obtain ⟨q, hq⟩ := hdvd
    constructor
    · rintro ⟨u, v, huv⟩; refine ⟨u + v * q, v, ?_⟩
      have h1 : F₁.1 = F₁'.1 + F₀.1 * q := by linear_combination hq
      rw [h1] at huv; linear_combination huv
    · rintro ⟨u, v, huv⟩; refine ⟨u - v * q, v, ?_⟩
      have h1 : F₁'.1 = F₁.1 - F₀.1 * q := by linear_combination -hq
      rw [h1] at huv; linear_combination huv
  exact ⟨fun H j => (hsq F₁' j).mpr ((hiff j).mp ((hsq F₁ j).mp (H j))),
    fun H j => (hsq F₁ j).mpr ((hiff j).mpr ((hsq F₁' j).mp (H j)))⟩

/-! ## 2. Exact `X`-duality Möbius identities -/

/-- If `X ∤ G`, then `μ(X · G) = -μ(G)` in `(ZMod 2)[X]`. -/
theorem muZMod2_X_mul_eq_neg {G : (ZMod 2)[X]} (hX : ¬ Polynomial.X ∣ G) :
    Part7.muZMod2 (Polynomial.X * G) = -Part7.muZMod2 G := by
  have hrel : IsRelPrime (Polynomial.X : (ZMod 2)[X]) G :=
    (Polynomial.irreducible_X.isRelPrime_iff_not_dvd).mpr hX
  rw [Part7.mu_mul_coprime Polynomial.X G hrel,
    Part7.mu_irreducible Polynomial.X Polynomial.irreducible_X]; ring

/-- Multiplying an even-size `2s`-tuple of `X`-coprime polynomials by `X` preserves their
Möbius product (`μ(X)^{2s} = (-1)^{2s} = 1`). -/
theorem muZMod2_X_mul_prod_even (s : ℕ) (G : Fin (2 * s) → (ZMod 2)[X])
    (hX : ∀ j : Fin (2 * s), ¬ Polynomial.X ∣ G j) :
    (∏ j : Fin (2 * s), Part7.muZMod2 (Polynomial.X * G j)) =
      ∏ j : Fin (2 * s), Part7.muZMod2 (G j) := by
  have hterm : ∀ j : Fin (2 * s),
      Part7.muZMod2 (Polynomial.X * G j) = (-1 : ℤ) * Part7.muZMod2 (G j) := fun j => by
    rw [muZMod2_X_mul_eq_neg (hX j)]; ring
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]

private lemma X_dvd_frob_iff (A B : (ZMod 2)[X]) :
    Polynomial.X ∣ A ^ 2 + Polynomial.X * B ^ 2 ↔ Polynomial.X ∣ A := by
  rw [Polynomial.X_dvd_iff, Polynomial.X_dvd_iff, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero,
    add_zero, sq, Polynomial.mul_coeff_zero]
  have hz : ∀ c : ZMod 2, c * c = 0 ↔ c = 0 := by decide
  exact hz (A.coeff 0)

/-! ## 3. Exact duality decomposition into multiplication (`X ∤ F₀`) and division (`X ∣ F₀`) branches -/

private lemma coset_monic_helper {n : ℕ} {S : (ZMod 2)[X]} (hS : S ≠ 0) (he : S.natDegree < n)
    (R : Polynomial.degreeLT (ZMod 2) S.natDegree)
    (Q : Polynomial.degreeLT (ZMod 2) (n - S.natDegree)) :
    (R.1 + S * (Polynomial.X ^ (n - S.natDegree) + Q.1)).Monic ∧
    (R.1 + S * (Polynomial.X ^ (n - S.natDegree) + Q.1)).natDegree = n := by
  have hSm := Part17a.monic_of_ne_zero hS
  have hXp : (Polynomial.X : (ZMod 2)[X]) ^ (n - S.natDegree) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hSXm := hSm.mul (Polynomial.monic_X_pow (n - S.natDegree))
  have hSXdeg : (S * Polynomial.X ^ (n - S.natDegree)).natDegree = n := by
    rw [Polynomial.natDegree_mul hS hXp, Polynomial.natDegree_X_pow]; omega
  have hsmall : (S * Q.1 + R.1).degree < (S * Polynomial.X ^ (n - S.natDegree)).degree := by
    rw [Polynomial.degree_eq_natDegree (mul_ne_zero hS hXp), hSXdeg]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · rcases eq_or_ne Q.1 0 with hQ0 | hQ0
      · rw [hQ0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
      · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hS,
          Polynomial.degree_eq_natDegree hQ0, ← Nat.cast_add]
        have hQlt := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) Q.2
        exact_mod_cast (by omega : S.natDegree + Q.1.natDegree < n)
    · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp R.2) (by exact_mod_cast le_of_lt he)
  have heq : R.1 + S * (Polynomial.X ^ (n - S.natDegree) + Q.1) =
      S * Polynomial.X ^ (n - S.natDegree) + (S * Q.1 + R.1) := by ring
  rw [heq]
  exact ⟨hSXm.add_of_left hsmall, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hsmall, hSXdeg]⟩

private lemma coset_bij_helper {n : ℕ} {S : (ZMod 2)[X]} (hS : S ≠ 0) (he : S.natDegree < n) :
    Function.Bijective
      (fun p : Polynomial.degreeLT (ZMod 2) S.natDegree × Polynomial.degreeLT (ZMod 2) (n - S.natDegree) =>
        (⟨p.1.1 + S * (Polynomial.X ^ (n - S.natDegree) + p.2.1),
          coset_monic_helper hS he p.1 p.2⟩ : Part7.MonicDeg n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨R₁, Q₁⟩ ⟨R₂, Q₂⟩ hEq
    have hv : R₁.1 + S * (Polynomial.X ^ (n - S.natDegree) + Q₁.1) =
        R₂.1 + S * (Polynomial.X ^ (n - S.natDegree) + Q₂.1) := congrArg Subtype.val hEq
    have hsub : R₁.1 - R₂.1 = S * (Q₂.1 - Q₁.1) := by linear_combination hv
    have hQeq : Q₁ = Q₂ := by
      apply Subtype.ext; by_contra hne
      have hsubQ : Q₂.1 - Q₁.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      rcases Nat.eq_zero_or_pos S.natDegree with h0 | hpos
      · have hR1 : R₁.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := h0 ▸ R₁.2
        have hR2 : R₂.1 ∈ Polynomial.degreeLT (ZMod 2) 0 := h0 ▸ R₂.2
        rw [Part23b1.eq_zero_of_mem_degreeLT_zero hR1, Part23b1.eq_zero_of_mem_degreeLT_zero hR2,
          sub_self] at hsub
        exact hsubQ ((mul_eq_zero.mp hsub.symm).resolve_left hS)
      · have hdegL : (R₁.1 - R₂.1).natDegree < S.natDegree :=
          lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _)
            (max_lt (Part23b1.natDegree_lt_of_mem_degreeLT hpos R₁.2)
              (Part23b1.natDegree_lt_of_mem_degreeLT hpos R₂.2))
        have hdegR := Polynomial.natDegree_mul hS hsubQ
        rw [hsub, hdegR] at hdegL; omega
    subst hQeq
    exact Prod.ext (Subtype.ext (by linear_combination hv)) rfl
  · rw [Fintype.card_prod, Part23b1.card_degreeLT_zmod2, Part23b1.card_degreeLT_zmod2,
      Part7.card_monic_deg_zmod2, ← pow_add, show S.natDegree + (n - S.natDegree) = n by omega]

open Classical in
private noncomputable def divX (P : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if h : Polynomial.X ∣ P then Classical.choose h else 0

private lemma X_mul_divX {P : (ZMod 2)[X]} (h : Polynomial.X ∣ P) :
    Polynomial.X * divX P = P := by
  unfold divX
  rw [dite_eq_left h]
  exact (Classical.choose_spec h).symm

open Classical in
/-- Weight function for the `X ∤ F₀` multiplication branch. -/
private noncomputable def mulBranchWeight (m d : ℕ) (hd : d < m)
    (A : Finset (FamilyFmdOdd m d)) (S R : (ZMod 2)[X]) (c : ZMod 2) : ℝ :=
  if hS : S ∈ Polynomial.degreeLT (ZMod 2) (d + 1) ∧ ¬ Polynomial.X ∣ S ∧
      R ∈ Polynomial.degreeLT (ZMod 2) S.natDegree ∧ (R + S * Polynomial.C c).coeff 0 = 0 then
    have hSne : S ≠ 0 := fun h0 => hS.2.1 (h0 ▸ dvd_zero _)
    have he : S.natDegree < m + 1 := by have := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) hS.1; omega
    have hU_m := coset_monic_helper hSne he ⟨R, hS.2.2.1⟩
      ⟨Polynomial.C c, Part23b1.mem_degreeLT_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)⟩
    let U := R + S * (Polynomial.X ^ (m + 1 - S.natDegree) + Polynomial.C c)
    have hXU : Polynomial.X ∣ U := by
      rw [Polynomial.X_dvd_iff]
      have hrew : U = (R + S * Polynomial.C c) + S * Polynomial.X ^ (m + 1 - S.natDegree) := by
        dsimp only [U]; ring
      rw [hrew, Polynomial.coeff_add, hS.2.2.2, zero_add, Polynomial.coeff_mul_X_pow']
      simp [show ¬ (m + 1 - S.natDegree ≤ 0) by omega]
    let F₁0 : Part7.MonicDeg m := ⟨divX U, by
      have hXG : Polynomial.X * divX U = U := X_mul_divX hXU
      have hGne : divX U ≠ 0 := by intro h0; rw [h0, mul_zero] at hXG; exact hU_m.1.ne_zero hXG.symm
      have hGdeg : (divX U).natDegree = m := by
        have := congrArg Polynomial.natDegree hXG
        rw [hU_m.2, Polynomial.natDegree_mul Polynomial.X_ne_zero hGne, Polynomial.natDegree_X] at this; omega
      exact ⟨Part17a.monic_of_ne_zero hGne, hGdeg⟩⟩
    if fmdOddEquiv m d (⟨S, hS.1⟩, F₁0) ∈ A then 1 else 0
  else 0

open Classical in
/-- Per-`F₀` identity (`X ∤ F₀`) for the multiplication branch. -/
private lemma odd_dual_mul_branch_fixed_F0
    (s m d : ℕ) (hd : d < m) (h_tilde : Fin (2 * s) → (ZMod 2)[X])
    (A : Finset (FamilyFmdOdd m d)) (hA : IsOddCosetInvariant m d A)
    (F₀ : Polynomial.degreeLT (ZMod 2) (d + 1)) (hXF₀ : ¬ Polynomial.X ∣ F₀.1) :
    (∑ F₁ : Part7.MonicDeg m,
      (if fmdOddEquiv m d (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
        ((∏ j : Fin (2 * s), Part7.muZMod2
            (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)) =
    ∑ R : Polynomial.degreeLT (ZMod 2) F₀.1.natDegree,
      ∑ Q : Polynomial.degreeLT (ZMod 2) (m + 1 - F₀.1.natDegree),
        mulBranchWeight m d hd A F₀.1 R.1 (Q.1.coeff 0) *
          ((∏ j : Fin (2 * s), Part7.muZMod2
              (Part7.cosetPolyMonic (m + 1) F₀.1 R.1 Q.1 + (Polynomial.X * h_tilde j) ^ 2) : ℤ) : ℝ) := by
  have hF₀ne : F₀.1 ≠ 0 := fun h0 => hXF₀ (h0 ▸ dvd_zero _)
  have he : F₀.1.natDegree < m + 1 := by have := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) F₀.2; omega
  let mulX : Part7.MonicDeg m → Part7.MonicDeg (m + 1) := fun F₁ =>
    ⟨Polynomial.X * F₁.1, Polynomial.monic_X.mul F₁.2.1, by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero F₁.2.1.ne_zero, Polynomial.natDegree_X, F₁.2.2]; omega⟩
  have hmulX_inj : Function.Injective mulX := fun a b h =>
    Subtype.ext (mul_left_cancel₀ Polynomial.X_ne_zero (congrArg Subtype.val h))
  let eCos := Equiv.ofBijective _ (coset_bij_helper hF₀ne he)
  have hrhs_U :
      (∑ R : Polynomial.degreeLT (ZMod 2) F₀.1.natDegree,
        ∑ Q : Polynomial.degreeLT (ZMod 2) (m + 1 - F₀.1.natDegree),
          mulBranchWeight m d hd A F₀.1 R.1 (Q.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2
                (Part7.cosetPolyMonic (m + 1) F₀.1 R.1 Q.1 + (Polynomial.X * h_tilde j) ^ 2) : ℤ) : ℝ)) =
      ∑ U : Part7.MonicDeg (m + 1),
        (if U.1.coeff 0 = 0 then
          (if h : ∃ F₁ : Part7.MonicDeg m, mulX F₁ = U then
            (if fmdOddEquiv m d (F₀, Classical.choose h) ∈ A then (1 : ℝ) else 0) else 0) *
          ((∏ j : Fin (2 * s), Part7.muZMod2
              (U.1 ^ 2 + Polynomial.X * F₀.1 ^ 2 + (Polynomial.X * h_tilde j) ^ 2) : ℤ) : ℝ)
        else 0) := by
    have hpair :
        (∑ R : Polynomial.degreeLT (ZMod 2) F₀.1.natDegree,
          ∑ Q : Polynomial.degreeLT (ZMod 2) (m + 1 - F₀.1.natDegree),
            mulBranchWeight m d hd A F₀.1 R.1 (Q.1.coeff 0) *
              ((∏ j : Fin (2 * s), Part7.muZMod2
                  (Part7.cosetPolyMonic (m + 1) F₀.1 R.1 Q.1 + (Polynomial.X * h_tilde j) ^ 2) : ℤ) : ℝ)) =
        ∑ p : Polynomial.degreeLT (ZMod 2) F₀.1.natDegree ×
            Polynomial.degreeLT (ZMod 2) (m + 1 - F₀.1.natDegree),
          mulBranchWeight m d hd A F₀.1 p.1.1 (p.2.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2
                (Part7.cosetPolyMonic (m + 1) F₀.1 p.1.1 p.2.1 + (Polynomial.X * h_tilde j) ^ 2) : ℤ) : ℝ) :=
      (Fintype.sum_prod_type (fun p : Polynomial.degreeLT (ZMod 2) F₀.1.natDegree ×
          Polynomial.degreeLT (ZMod 2) (m + 1 - F₀.1.natDegree) =>
        mulBranchWeight m d hd A F₀.1 p.1.1 (p.2.1.coeff 0) *
          ((∏ j : Fin (2 * s), Part7.muZMod2
              (Part7.cosetPolyMonic (m + 1) F₀.1 p.1.1 p.2.1 + (Polynomial.X * h_tilde j) ^ 2) : ℤ) : ℝ))).symm
    rw [hpair]
    refine Fintype.sum_equiv eCos _ _ ?_
    rintro ⟨R, Q⟩
    let U := eCos (R, Q)
    have hUcoeff : U.1.coeff 0 = (R.1 + F₀.1 * Polynomial.C (Q.1.coeff 0)).coeff 0 := by
      change (R.1 + F₀.1 * (Polynomial.X ^ (m + 1 - F₀.1.natDegree) + Q.1)).coeff 0 = _
      have hrew : R.1 + F₀.1 * (Polynomial.X ^ (m + 1 - F₀.1.natDegree) + Q.1) =
          R.1 + F₀.1 * Q.1 + F₀.1 * Polynomial.X ^ (m + 1 - F₀.1.natDegree) := by ring
      rw [hrew, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
        ite_eq_right (by omega : ¬ (m + 1 - F₀.1.natDegree ≤ 0)), add_zero,
        Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.mul_coeff_zero,
        Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero]
    by_cases hU0 : U.1.coeff 0 = 0
    · rw [ite_eq_left hU0]
      have hRc0 : (R.1 + F₀.1 * Polynomial.C (Q.1.coeff 0)).coeff 0 = 0 := hUcoeff ▸ hU0
      have hex : ∃ F₁ : Part7.MonicDeg m, mulX F₁ = U := by
        obtain ⟨G, hG⟩ := Polynomial.X_dvd_iff.mpr hU0
        have hGne : G ≠ 0 := by intro h0; rw [h0, mul_zero] at hG; exact U.2.1.ne_zero hG
        refine ⟨⟨G, Part17a.monic_of_ne_zero hGne, ?_⟩, Subtype.ext hG.symm⟩
        have := congrArg Polynomial.natDegree hG
        rw [U.2.2, Polynomial.natDegree_mul Polynomial.X_ne_zero hGne, Polynomial.natDegree_X] at this; omega
      rw [dite_eq_left hex]; congr 1
      unfold mulBranchWeight; rw [dite_eq_left ⟨F₀.2, hXF₀, R.2, hRc0⟩]
      let U0 := R.1 + F₀.1 * (Polynomial.X ^ (m + 1 - F₀.1.natDegree) + Polynomial.C (Q.1.coeff 0))
      have hU0_m := coset_monic_helper hF₀ne he R
        ⟨Polynomial.C (Q.1.coeff 0), Part23b1.mem_degreeLT_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)⟩
      have hXU0 : Polynomial.X ∣ U0 := by
        rw [Polynomial.X_dvd_iff]
        have hrew : U0 = (R.1 + F₀.1 * Polynomial.C (Q.1.coeff 0)) + F₀.1 * Polynomial.X ^ (m + 1 - F₀.1.natDegree) := by
          dsimp only [U0]; ring
        rw [hrew, Polynomial.coeff_add, hRc0, zero_add, Polynomial.coeff_mul_X_pow',
          ite_eq_right (by omega : ¬ (m + 1 - F₀.1.natDegree ≤ 0))]
      have hF10_m : (divX U0).Monic ∧ (divX U0).natDegree = m := by
        have hXG : Polynomial.X * divX U0 = U0 := X_mul_divX hXU0
        have hGne : divX U0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hXG; exact hU0_m.1.ne_zero hXG.symm
        have hGdeg : (divX U0).natDegree = m := by
          have := congrArg Polynomial.natDegree hXG
          rw [hU0_m.2, Polynomial.natDegree_mul Polynomial.X_ne_zero hGne, Polynomial.natDegree_X] at this; omega
        exact ⟨Part17a.monic_of_ne_zero hGne, hGdeg⟩
      have hF1_eq : F₀.1 ∣ (Classical.choose hex).1 - divX U0 := by
        have hXcop : IsRelPrime F₀.1 Polynomial.X :=
          ((Polynomial.irreducible_X.isRelPrime_iff_not_dvd).mpr hXF₀).symm
        refine hXcop.dvd_of_dvd_mul_left ?_
        have h1 : Polynomial.X * (Classical.choose hex).1 = U.1 :=
          congrArg Subtype.val (Classical.choose_spec hex)
        have h2 : Polynomial.X * divX U0 = U0 := X_mul_divX hXU0
        rw [mul_sub, h1, h2]
        refine ⟨Q.1 - Polynomial.C (Q.1.coeff 0), ?_⟩
        change (R.1 + F₀.1 * (Polynomial.X ^ (m + 1 - F₀.1.natDegree) + Q.1)) -
          (R.1 + F₀.1 * (Polynomial.X ^ (m + 1 - F₀.1.natDegree) + Polynomial.C (Q.1.coeff 0))) = _; ring
      have hiff := hA F₀ (Classical.choose hex) ⟨divX U0, hF10_m⟩ hF1_eq
      by_cases hmem : fmdOddEquiv m d (F₀, Classical.choose hex) ∈ A
      · rw [ite_eq_left (hiff.mp hmem), ite_eq_left hmem]
      · rw [ite_eq_right (fun h => hmem (hiff.mpr h)), ite_eq_right hmem]
    · rw [ite_eq_right hU0]
      have hw0 : mulBranchWeight m d hd A F₀.1 R.1 (Q.1.coeff 0) = 0 := by
        unfold mulBranchWeight; rw [dite_eq_right (fun hc => hU0 (hUcoeff.trans hc.2.2.2))]
      rw [hw0, zero_mul]
  rw [hrhs_U, ← Finset.sum_filter]
  refine Finset.sum_bij (fun F₁ _ => mulX F₁)
    (fun F₁ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Polynomial.coeff_X_mul_zero F₁.1⟩)
    (fun _ _ _ _ h => hmulX_inj h) ?_ ?_
  · intro U hU
    obtain ⟨G, hG⟩ := Polynomial.X_dvd_iff.mpr (Finset.mem_filter.mp hU).2
    have hGne : G ≠ 0 := by intro h0; rw [h0, mul_zero] at hG; exact U.2.1.ne_zero hG
    refine ⟨⟨G, Part17a.monic_of_ne_zero hGne, ?_⟩, Finset.mem_univ _, Subtype.ext hG.symm⟩
    have := congrArg Polynomial.natDegree hG
    rw [U.2.2, Polynomial.natDegree_mul Polynomial.X_ne_zero hGne, Polynomial.natDegree_X] at this; omega
  · intro F₁ _
    have hex : ∃ F₁' : Part7.MonicDeg m, mulX F₁' = mulX F₁ := ⟨F₁, rfl⟩
    have hch : Classical.choose hex = F₁ := hmulX_inj (Classical.choose_spec hex)
    rw [dite_eq_left hex, hch]
    have hXcop : ∀ j : Fin (2 * s), ¬ Polynomial.X ∣ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) := by
      intro j
      have hrew : F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2 =
          F₀.1 ^ 2 + Polynomial.X * (F₁.1 + h_tilde j) ^ 2 := by rw [zmod2_add_sq_poly]; ring
      rw [hrew, X_dvd_frob_iff]; exact hXF₀
    have hprod_eq :
        (∏ j : Fin (2 * s), Part7.muZMod2
            (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2)) =
        ∏ j : Fin (2 * s), Part7.muZMod2
            ((mulX F₁).1 ^ 2 + Polynomial.X * F₀.1 ^ 2 + (Polynomial.X * h_tilde j) ^ 2) := by
      refine (muZMod2_X_mul_prod_even s _ hXcop).symm.trans (Finset.prod_congr rfl fun j _ => ?_)
      congr 1; dsimp only [mulX]; ring
    rw [hprod_eq]

open Classical in
/-- **Exact `X ∤ F₀` multiplication-branch reduction**: reduces the `X ∤ F₀` sub-sum of an
odd-coset-invariant subset `A ⊆ F_{m, d}^{odd}` to a `Q(0)`-weighted sum on `F_{m + 1, d}` with
shifts `X · h̃_j`. -/
theorem odd_dual_mul_branch_decomp
    (s m d : ℕ) (hd : d < m) (h_tilde : Fin (2 * s) → (ZMod 2)[X])
    (A : Finset (FamilyFmdOdd m d)) (hA : IsOddCosetInvariant m d A) :
    ∃ w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ,
      (∀ S R c, |w S R c| ≤ 1) ∧
      (∑ F₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
          (fun F₀ => ¬ Polynomial.X ∣ F₀.1),
        ∑ F₁ : Part7.MonicDeg m,
          (if fmdOddEquiv m d (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2
                (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)) =
      ∑ S : Polynomial.degreeLT (ZMod 2) (d + 1),
        ∑ R : Polynomial.degreeLT (ZMod 2) S.1.natDegree,
          ∑ Q : Polynomial.degreeLT (ZMod 2) (m + 1 - S.1.natDegree),
            w S.1 R.1 (Q.1.coeff 0) *
              ((∏ j : Fin (2 * s), Part7.muZMod2
                  (Part7.cosetPolyMonic (m + 1) S.1 R.1 Q.1 + (Polynomial.X * h_tilde j) ^ 2) : ℤ) : ℝ) := by
  refine ⟨mulBranchWeight m d hd A, fun S R c => by
    unfold mulBranchWeight
    by_cases hS : S ∈ Polynomial.degreeLT (ZMod 2) (d + 1) ∧ ¬ Polynomial.X ∣ S ∧
        R ∈ Polynomial.degreeLT (ZMod 2) S.natDegree ∧ (R + S * Polynomial.C c).coeff 0 = 0
    · rw [dite_eq_left hS]; dsimp only; split_ifs <;> norm_num
    · rw [dite_eq_right hS]; norm_num, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun F₀ _ => ?_
  by_cases hXF₀ : ¬ Polynomial.X ∣ F₀.1
  · rw [ite_eq_left hXF₀]
    exact odd_dual_mul_branch_fixed_F0 s m d hd h_tilde A hA F₀ hXF₀
  · rw [ite_eq_right hXF₀]; symm
    refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun Q _ => ?_
    have hw0 : mulBranchWeight m d hd A F₀.1 R.1 (Q.1.coeff 0) = 0 := by
      unfold mulBranchWeight; rw [dite_eq_right (fun hc => hc.2.1 (not_not.mp hXF₀))]
    rw [hw0, zero_mul]

open Classical in
/-- **Exact `X ∣ F₀` division-branch reduction (for `d ≥ 1`)**: reduces the `X ∣ F₀, F₀ ≠ 0`
sub-sum of an odd-coset-invariant subset `A ⊆ F_{m, d}^{odd}` to a `Q(0)`-weighted sum on
`F_{m, d - 1}` with shifts `h̃_j`. -/
theorem odd_dual_div_branch_decomp
    (s m d : ℕ) (hd1 : 1 ≤ d) (hd : d < m) (h_tilde : Fin (2 * s) → (ZMod 2)[X])
    (A : Finset (FamilyFmdOdd m d)) (hA : IsOddCosetInvariant m d A) :
    ∃ w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ,
      (∀ G₀ R c, |w G₀ R c| ≤ 1) ∧
      (∑ F₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (d + 1))).filter
          (fun F₀ => Polynomial.X ∣ F₀.1 ∧ F₀.1 ≠ 0),
        ∑ F₁ : Part7.MonicDeg m,
          (if fmdOddEquiv m d (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2
                (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)) =
      ∑ G₀ : Polynomial.degreeLT (ZMod 2) d,
        ∑ R : Polynomial.degreeLT (ZMod 2) G₀.1.natDegree,
          ∑ Q : Polynomial.degreeLT (ZMod 2) (m - G₀.1.natDegree),
            w G₀.1 R.1 (Q.1.coeff 0) *
              ((∏ j : Fin (2 * s), Part7.muZMod2
                  (Part7.cosetPolyMonic m G₀.1 R.1 Q.1 + (h_tilde j) ^ 2) : ℤ) : ℝ) := by
  let w : (ZMod 2)[X] → (ZMod 2)[X] → ZMod 2 → ℝ := fun G₀ R c =>
    if hG : G₀ ∈ Polynomial.degreeLT (ZMod 2) d ∧ G₀ ≠ 0 ∧
        R ∈ Polynomial.degreeLT (ZMod 2) G₀.natDegree ∧
        (∀ j : Fin (2 * s), (R + G₀ * Polynomial.C c + h_tilde j).coeff 0 ≠ 0) then
      have he : G₀.natDegree < m := by have := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) hG.1; omega
      have hXG : Polynomial.X * G₀ ∈ Polynomial.degreeLT (ZMod 2) (d + 1) :=
        Part23b1.mem_degreeLT_of_natDegree_lt (by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hG.2.1, Polynomial.natDegree_X]
          have := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) hG.1; omega)
      let F₁0 : Part7.MonicDeg m := ⟨R + G₀ * (Polynomial.X ^ (m - G₀.natDegree) + Polynomial.C c),
        coset_monic_helper hG.2.1 he ⟨R, hG.2.2.1⟩
          ⟨Polynomial.C c, Part23b1.mem_degreeLT_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)⟩⟩
      if fmdOddEquiv m d (⟨Polynomial.X * G₀, hXG⟩, F₁0) ∈ A then 1 else 0
    else 0
  refine ⟨w, fun G₀ R c => by dsimp only [w]; split_ifs <;> norm_num, ?_⟩
  have hzero_G0 : ∀ G₀ : Polynomial.degreeLT (ZMod 2) d, G₀.1 = 0 →
      (∑ R : Polynomial.degreeLT (ZMod 2) G₀.1.natDegree,
        ∑ Q : Polynomial.degreeLT (ZMod 2) (m - G₀.1.natDegree),
          w G₀.1 R.1 (Q.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m G₀.1 R.1 Q.1 + (h_tilde j) ^ 2) : ℤ) : ℝ)) = 0 := by
    intro G₀ hG₀
    refine Finset.sum_eq_zero fun R _ => Finset.sum_eq_zero fun Q _ => ?_
    have hw0 : w G₀.1 R.1 (Q.1.coeff 0) = 0 := by dsimp only [w]; rw [dite_eq_right (fun hc => hc.2.1 hG₀)]
    rw [hw0, zero_mul]
  rw [← Finset.add_sum_erase (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) d)) _ (Finset.mem_univ 0),
    hzero_G0 0 rfl, zero_add]
  symm
  let mapX : Polynomial.degreeLT (ZMod 2) d → Polynomial.degreeLT (ZMod 2) (d + 1) := fun G₀ =>
    ⟨Polynomial.X * G₀.1, by
      rcases eq_or_ne G₀.1 0 with h0 | hne
      · rw [h0, mul_zero]; exact Submodule.zero_mem _
      · exact Part23b1.mem_degreeLT_of_natDegree_lt (by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hne, Polynomial.natDegree_X]
          have := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) G₀.2; omega)⟩
  refine Finset.sum_bij (fun G₀ _ => mapX G₀)
    (fun G₀ hG₀ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨G₀.1, rfl⟩,
      mul_ne_zero Polynomial.X_ne_zero (fun h0 => (Finset.mem_erase.mp hG₀).1 (Subtype.ext h0))⟩)
    (fun _ _ _ _ hEq => Subtype.ext (mul_left_cancel₀ Polynomial.X_ne_zero (congrArg Subtype.val hEq)))
    (fun F₀ hF₀ => by
      obtain ⟨⟨G, hG⟩, hne⟩ := (Finset.mem_filter.mp hF₀).2
      have hGne : G ≠ 0 := by intro h0; rw [h0, mul_zero] at hG; exact hne hG
      have hGmem : G ∈ Polynomial.degreeLT (ZMod 2) d := Part23b1.mem_degreeLT_of_natDegree_lt (by
        have hFdeg := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) F₀.2
        rw [hG, Polynomial.natDegree_mul Polynomial.X_ne_zero hGne, Polynomial.natDegree_X] at hFdeg; omega)
      exact ⟨⟨G, hGmem⟩, Finset.mem_erase.mpr ⟨fun h0 => hGne (congrArg Subtype.val h0), Finset.mem_univ _⟩,
        Subtype.ext hG.symm⟩)
    (fun G₀ hG₀ => by
      have hGne : G₀.1 ≠ 0 := fun h0 => (Finset.mem_erase.mp hG₀).1 (Subtype.ext h0)
      have he : G₀.1.natDegree < m := by have := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) G₀.2; omega
      let eCos := Equiv.ofBijective _ (coset_bij_helper hGne he)
      have hpair :
          (∑ R : Polynomial.degreeLT (ZMod 2) G₀.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - G₀.1.natDegree),
              w G₀.1 R.1 (Q.1.coeff 0) *
                ((∏ j : Fin (2 * s), Part7.muZMod2
                    (Part7.cosetPolyMonic m G₀.1 R.1 Q.1 + (h_tilde j) ^ 2) : ℤ) : ℝ)) =
          ∑ p : Polynomial.degreeLT (ZMod 2) G₀.1.natDegree ×
              Polynomial.degreeLT (ZMod 2) (m - G₀.1.natDegree),
            w G₀.1 p.1.1 (p.2.1.coeff 0) *
              ((∏ j : Fin (2 * s), Part7.muZMod2
                  (Part7.cosetPolyMonic m G₀.1 p.1.1 p.2.1 + (h_tilde j) ^ 2) : ℤ) : ℝ) :=
        (Fintype.sum_prod_type (fun p : Polynomial.degreeLT (ZMod 2) G₀.1.natDegree ×
            Polynomial.degreeLT (ZMod 2) (m - G₀.1.natDegree) =>
          w G₀.1 p.1.1 (p.2.1.coeff 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2
                (Part7.cosetPolyMonic m G₀.1 p.1.1 p.2.1 + (h_tilde j) ^ 2) : ℤ) : ℝ))).symm
      rw [hpair]
      refine Fintype.sum_equiv eCos _ _ ?_
      rintro ⟨R, Q⟩
      let F₁ := eCos (R, Q)
      have hF1_c0 : ∀ j : Fin (2 * s),
          (F₁.1 + h_tilde j).coeff 0 = (R.1 + G₀.1 * Polynomial.C (Q.1.coeff 0) + h_tilde j).coeff 0 := fun j => by
        have hrew : F₁.1 + h_tilde j =
            (R.1 + G₀.1 * Q.1 + h_tilde j) + G₀.1 * Polynomial.X ^ (m - G₀.1.natDegree) := by
          change R.1 + G₀.1 * (Polynomial.X ^ (m - G₀.1.natDegree) + Q.1) + h_tilde j = _; ring
        rw [hrew, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow',
          ite_eq_right (by omega : ¬ (m - G₀.1.natDegree ≤ 0)), add_zero]
        simp [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero]
      by_cases hgood : ∀ j : Fin (2 * s), (R.1 + G₀.1 * Polynomial.C (Q.1.coeff 0) + h_tilde j).coeff 0 ≠ 0
      · have hF1_val : F₁.1 = R.1 + G₀.1 * (Polynomial.X ^ (m - G₀.1.natDegree) + Q.1) := rfl
        have hprod_eq :
            (∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m G₀.1 R.1 Q.1 + (h_tilde j) ^ 2)) =
            ∏ j : Fin (2 * s), Part7.muZMod2
              ((Polynomial.X * G₀.1) ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) := by
          have hXcop : ∀ j : Fin (2 * s), ¬ Polynomial.X ∣ (Part7.cosetPolyMonic m G₀.1 R.1 Q.1 + (h_tilde j) ^ 2) := by
            intro j
            have hrew : Part7.cosetPolyMonic m G₀.1 R.1 Q.1 + (h_tilde j) ^ 2 =
                (F₁.1 + h_tilde j) ^ 2 + Polynomial.X * G₀.1 ^ 2 := by
              rw [zmod2_add_sq_poly, hF1_val]; unfold Part7.cosetPolyMonic; ring
            rw [hrew, X_dvd_frob_iff, Polynomial.X_dvd_iff, hF1_c0 j]; exact hgood j
          refine (muZMod2_X_mul_prod_even s _ hXcop).symm.trans (Finset.prod_congr rfl fun j _ => ?_)
          congr 1; unfold Part7.cosetPolyMonic; rw [hF1_val]; ring
        rw [hprod_eq]; congr 1; dsimp only [w]; rw [dite_eq_left ⟨G₀.2, hGne, R.2, hgood⟩]
        have hX_dvd_Q : Polynomial.X ∣ Polynomial.C (Q.1.coeff 0) - Q.1 :=
          Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self])
        have hXG_dvd : Polynomial.X * G₀.1 ∣
            (R.1 + G₀.1 * (Polynomial.X ^ (m - G₀.1.natDegree) + Polynomial.C (Q.1.coeff 0))) - F₁.1 := by
          obtain ⟨q, hq⟩ := hX_dvd_Q
          refine ⟨q, ?_⟩
          rw [hF1_val]
          calc _ = G₀.1 * (Polynomial.C (Q.1.coeff 0) - Q.1) := by ring
            _ = G₀.1 * (Polynomial.X * q) := by rw [hq]
            _ = Polynomial.X * G₀.1 * q := by ring
        have hF10_m := coset_monic_helper hGne he R
          ⟨Polynomial.C (Q.1.coeff 0), Part23b1.mem_degreeLT_of_natDegree_lt (by rw [Polynomial.natDegree_C]; omega)⟩
        have hiff := hA (mapX G₀) ⟨R.1 + G₀.1 * (Polynomial.X ^ (m - G₀.1.natDegree) + Polynomial.C (Q.1.coeff 0)), hF10_m⟩ F₁ hXG_dvd
        by_cases hmem : fmdOddEquiv m d (mapX G₀, F₁) ∈ A
        · rw [ite_eq_left (hiff.mpr hmem), ite_eq_left hmem]
        · rw [ite_eq_right (fun h => hmem (hiff.mp h)), ite_eq_right hmem]
      · have hw0 : w G₀.1 R.1 (Q.1.coeff 0) = 0 := by dsimp only [w]; rw [dite_eq_right (fun hc => hgood hc.2.2.2)]
        rw [hw0, zero_mul]
        push Not at hgood; obtain ⟨j, hj⟩ := hgood
        have hprod0 : (∏ i : Fin (2 * s), Part7.muZMod2
            ((Polynomial.X * G₀.1) ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde i) ^ 2)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j) (Part7.mu_of_not_squarefree _ fun hsq => ?_)
          obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr ((hF1_c0 j).trans hj)
          have hX2 : Polynomial.X * Polynomial.X ∣
              (Polynomial.X * G₀.1) ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2 := by
            refine ⟨G₀.1 ^ 2 + Polynomial.X * q ^ 2, ?_⟩
            have hsq' : F₁.1 ^ 2 + (h_tilde j) ^ 2 = Polynomial.X ^ 2 * q ^ 2 := by
              rw [← zmod2_add_sq_poly, hq, mul_pow]
            linear_combination Polynomial.X * hsq'
          exact Polynomial.irreducible_X.not_isUnit (hsq Polynomial.X hX2)
        rw [hprod0]; simp)

/-! ## 4. Unconditional Theorem 1.3(iii): two-term, single-term, and exponential saving -/

open Classical in
/-- Branch-1 (`X ∤ F₀`) bound via `F_{m+1, d}` with shifts `X · h̃_j`. -/
private lemma odd_dual_mul_branch_bound
    (s m K : ℕ) (hs : 1 ≤ s) (hK1 : 1 ≤ K) (hKm : K ≤ m)
    (h_tilde : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h_tilde)
    (A : Finset (FamilyFmdOdd m (m - K))) (hA : IsOddCosetInvariant m (m - K) A) :
    let h_mul : Fin (2 * s) → (ZMod 2)[X] := fun j => Polynomial.X * h_tilde j
    let C1_mul : ℝ := (2 : ℝ) ^ ((Part23a1.Hmax h_mul : ℝ) / 2) +
      8 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_mul).natDegree : ℝ) / 2)
    let C2_mul : ℝ := 4 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_mul).natDegree : ℝ) / 2) *
      Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)
    (1 / (2 : ℝ) ^ (m + (m - K) + 1)) *
      |∑ F₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m - K + 1))).filter
          (fun F₀ => ¬ Polynomial.X ∣ F₀.1),
        ∑ F₁ : Part7.MonicDeg m,
          (if fmdOddEquiv m (m - K) (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2
                (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| ≤
      8 * Real.sqrt 2 * C1_mul * (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) +
      2 * (2 : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * C2_mul *
        (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-(K : ℝ) / 2) := by
  dsimp only
  let d := m - K
  let h_mul : Fin (2 * s) → (ZMod 2)[X] := fun j => Polynomial.X * h_tilde j
  have hinj_mul : Function.Injective h_mul := fun _ _ hij => hinj (mul_left_cancel₀ Polynomial.X_ne_zero hij)
  let C1_mul : ℝ := (2 : ℝ) ^ ((Part23a1.Hmax h_mul : ℝ) / 2) +
    8 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_mul).natDegree : ℝ) / 2)
  let C2_mul : ℝ := 4 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_mul).natDegree : ℝ) / 2) *
    Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)
  obtain ⟨w1, hw1, hdec1⟩ := odd_dual_mul_branch_decomp s m d (by omega) h_tilde A hA
  have hmas1 := Part23b1.master_2s_q0_weighted_two_term_bound s (m + 1) d hs (by omega) h_mul hinj_mul w1 hw1
  have hrat : (1 / (2 : ℝ) ^ (m + d + 1)) = 2 * (1 / (2 : ℝ) ^ ((m + 1) + d + 1)) := by
    rw [show (m + 1) + d + 1 = (m + d + 1) + 1 by omega, pow_succ]; ring
  rw [hdec1, hrat, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hmas1 (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [mul_add]; refine add_le_add ?_ ?_
  · have hm1_sq : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      push_cast; nlinarith
    have hpow1 : (2 : ℝ) ^ (-((d : ℝ) - ((m + 1 : ℕ) : ℝ) / 2)) =
        Real.sqrt 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1
      have hd_sub : (d : ℝ) = (m : ℝ) - (K : ℝ) := Nat.cast_sub hKm
      push_cast; linarith
    rw [hpow1]
    calc 2 * (C1_mul * ((m + 1 : ℕ) : ℝ) ^ 2 * (Real.sqrt 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ)))))
        ≤ 2 * (C1_mul * (4 * (m : ℝ) ^ 2) * (Real.sqrt 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))))) := by gcongr
      _ = 8 * Real.sqrt 2 * C1_mul * (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) := by ring
  · have hexp_nn : 0 ≤ Real.sqrt (6 * (s : ℝ)) - 1 := by
      have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ 6 * (s : ℝ))]
    have hm1_pow : ((m + 1 : ℕ) : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) ≤
        (2 : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ hexp_nn
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      push_cast; linarith
    have hpow2 : (2 : ℝ) ^ (-((m + 1 - d : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hKle : ((K : ℕ) : ℝ) ≤ ((m + 1 - d : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ m + 1 - d)
      linarith
    calc 2 * (C2_mul * ((m + 1 : ℕ) : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-((m + 1 - d : ℕ) : ℝ) / 2))
        ≤ 2 * (C2_mul * ((2 : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1)) *
            (2 : ℝ) ^ (-(K : ℝ) / 2)) := by gcongr
      _ = _ := by ring

open Classical in
/-- Branch-2 (`X ∣ F₀ ∧ F₀ ≠ 0`) bound via `F_{m, d - 1}` with shifts `h̃_j`. -/
private lemma odd_dual_div_branch_bound
    (s m K : ℕ) (hs : 1 ≤ s) (hK1 : 1 ≤ K) (hKm : K ≤ m)
    (h_tilde : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h_tilde)
    (A : Finset (FamilyFmdOdd m (m - K))) (hA : IsOddCosetInvariant m (m - K) A) :
    let C1_div : ℝ := (2 : ℝ) ^ ((Part23a1.Hmax h_tilde : ℝ) / 2) +
      8 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_tilde).natDegree : ℝ) / 2)
    let C2_div : ℝ := 4 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_tilde).natDegree : ℝ) / 2) *
      Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)
    (1 / (2 : ℝ) ^ (m + (m - K) + 1)) *
      |∑ F₀ ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (m - K + 1))).filter
          (fun F₀ => Polynomial.X ∣ F₀.1 ∧ F₀.1 ≠ 0),
        ∑ F₁ : Part7.MonicDeg m,
          (if fmdOddEquiv m (m - K) (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
            ((∏ j : Fin (2 * s), Part7.muZMod2
                (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| ≤
      C1_div * (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) +
      C2_div * (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-(K : ℝ) / 2) := by
  dsimp only
  let d := m - K
  let C1_div : ℝ := (2 : ℝ) ^ ((Part23a1.Hmax h_tilde : ℝ) / 2) +
    8 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_tilde).natDegree : ℝ) / 2)
  let C2_div : ℝ := 4 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_tilde).natDegree : ℝ) / 2) *
    Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)
  by_cases hd0 : d = 0
  · have hemp : Finset.univ.filter (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => Polynomial.X ∣ F₀.1 ∧ F₀.1 ≠ 0) = ∅ := by
      ext F₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨⟨G, hG⟩, hne⟩
      have hGne : G ≠ 0 := by intro h0; rw [h0, mul_zero] at hG; exact hne hG
      have hdeg : F₀.1.natDegree < 1 := by
        have hlt := Part23b1.natDegree_lt_of_mem_degreeLT (by omega) F₀.2
        omega
      rw [hG, Polynomial.natDegree_mul Polynomial.X_ne_zero hGne, Polynomial.natDegree_X] at hdeg; omega
    rw [hemp, Finset.sum_empty, abs_zero, mul_zero]; positivity
  · have hd1 : 1 ≤ d := by omega
    obtain ⟨w2, hw2, hdec2⟩ := odd_dual_div_branch_decomp s m d hd1 (by omega) h_tilde A hA
    have hmas2 := Part23b1.master_2s_q0_weighted_two_term_bound s m (d - 1) hs (by omega) h_tilde hinj w2 hw2
    have hsum_cast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂),
        (∑ G₀ : Polynomial.degreeLT (ZMod 2) n₁,
          ∑ R : Polynomial.degreeLT (ZMod 2) G₀.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - G₀.1.natDegree),
              w2 G₀.1 R.1 (Q.1.coeff 0) *
                ((∏ j : Fin (2 * s), Part7.muZMod2
                    (Part7.cosetPolyMonic m G₀.1 R.1 Q.1 + (h_tilde j) ^ 2) : ℤ) : ℝ)) =
        ∑ G₀ : Polynomial.degreeLT (ZMod 2) n₂,
          ∑ R : Polynomial.degreeLT (ZMod 2) G₀.1.natDegree,
            ∑ Q : Polynomial.degreeLT (ZMod 2) (m - G₀.1.natDegree),
              w2 G₀.1 R.1 (Q.1.coeff 0) *
                ((∏ j : Fin (2 * s), Part7.muZMod2
                    (Part7.cosetPolyMonic m G₀.1 R.1 Q.1 + (h_tilde j) ^ 2) : ℤ) : ℝ) := by
      rintro n₁ _ rfl; rfl
    rw [hsum_cast (d - 1 + 1) d (by omega)] at hmas2
    have hrat : (1 / (2 : ℝ) ^ (m + d + 1)) = (1 / 2) * (1 / (2 : ℝ) ^ (m + (d - 1) + 1)) := by
      rw [show m + d + 1 = (m + (d - 1) + 1) + 1 by omega, pow_succ]; ring
    rw [hdec2, hrat, mul_assoc]
    refine (mul_le_mul_of_nonneg_left hmas2 (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
    rw [mul_add]; refine add_le_add ?_ ?_
    · have hpow1 : (2 : ℝ) ^ (-(((d - 1 : ℕ) : ℝ) - (m : ℝ) / 2)) =
          2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) := by
        have h2eq : 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) =
            (2 : ℝ) ^ (1 + -((m : ℝ) / 2 - (K : ℝ))) := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        rw [h2eq]; congr 1
        have h' : (((d - 1) + K + 1 : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast (by omega : (d - 1) + K + 1 = m)
        push_cast at h'; linarith
      rw [hpow1]; linarith
    · have hpow2 : (2 : ℝ) ^ (-((m - (d - 1) : ℕ) : ℝ) / 2) ≤ (2 : ℝ) ^ (-(K : ℝ) / 2) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hKle : ((K : ℕ) : ℝ) ≤ ((m - (d - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ m - (d - 1))
        linarith
      have hhalf : (1 / 2 : ℝ) * (C2_div * (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) *
          (2 : ℝ) ^ (-((m - (d - 1) : ℕ) : ℝ) / 2)) ≤
          1 * (C2_div * (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-(K : ℝ) / 2)) :=
        mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hpow2 (by positivity))
          (by positivity) zero_le_one
      linarith

/-- **Unconditional Theorem 1.3(iii) (two-term bound on `F_{m, m - K}^{odd}(𝔽₂)`)**. -/
theorem theorem_1_3_iii_odd_dual_two_term
    (s : ℕ) (hs : 1 ≤ s) (h_tilde : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h_tilde) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m K : ℕ), 1 ≤ K → K ≤ m →
      ∀ (A : Finset (FamilyFmdOdd m (m - K))), IsOddCosetInvariant m (m - K) A →
        (1 / (Fintype.card (FamilyFmdOdd m (m - K)) : ℝ)) *
          |∑ F ∈ A, ((∏ j : Fin (2 * s),
              Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| ≤
          C * ((m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) +
               (m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-(K : ℝ) / 2)) := by
  classical
  let h_mul : Fin (2 * s) → (ZMod 2)[X] := fun j => Polynomial.X * h_tilde j
  set C1_mul : ℝ := (2 : ℝ) ^ ((Part23a1.Hmax h_mul : ℝ) / 2) +
    8 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_mul).natDegree : ℝ) / 2)
  set C2_mul : ℝ := 4 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_mul).natDegree : ℝ) / 2) *
    Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)
  set C1_div : ℝ := (2 : ℝ) ^ ((Part23a1.Hmax h_tilde : ℝ) / 2) +
    8 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_tilde).natDegree : ℝ) / 2)
  set C2_div : ℝ := 4 * Real.sqrt 2 * (2 : ℝ) ^ (((Part23a1.shiftDelta h_tilde).natDegree : ℝ) / 2) *
    Real.exp (Real.sqrt (6 * (s : ℝ)) - 1)
  set C_t1 : ℝ := 1 + 8 * Real.sqrt 2 * C1_mul + C1_div
  set C_t2 : ℝ := 2 * (2 : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * C2_mul + C2_div
  refine ⟨max C_t1 C_t2, lt_of_lt_of_le (by positivity : (0 : ℝ) < C_t1) (le_max_left _ _), ?_⟩
  intro m K hK1 hKm A hA
  let d := m - K
  have hcard : (Fintype.card (FamilyFmdOdd m d) : ℝ) = (2 : ℝ) ^ (m + d + 1) := by
    rw [family_FmdOdd_card_exact]; push_cast; rfl
  rw [show (Fintype.card (FamilyFmdOdd m (m - K)) : ℝ) = (2 : ℝ) ^ (m + d + 1) from hcard]
  let inner : Polynomial.degreeLT (ZMod 2) (d + 1) → ℝ := fun F₀ =>
    ∑ F₁ : Part7.MonicDeg m,
      (if fmdOddEquiv m d (F₀, F₁) ∈ A then (1 : ℝ) else 0) *
        ((∏ j : Fin (2 * s), Part7.muZMod2
            (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)
  have hsum_eq :
      (∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)) =
      inner 0 +
      (∑ F₀ ∈ Finset.univ.filter (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => ¬ Polynomial.X ∣ F₀.1), inner F₀) +
      (∑ F₀ ∈ Finset.univ.filter (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => Polynomial.X ∣ F₀.1 ∧ F₀.1 ≠ 0), inner F₀) := by
    have h1 : (∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)) =
        ∑ F₀ : Polynomial.degreeLT (ZMod 2) (d + 1), inner F₀ := by
      have hA_eq : (∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)) =
          ∑ F : FamilyFmdOdd m d,
            if F ∈ A then ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ) else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext F; simp
      have heq1 : (∑ F : FamilyFmdOdd m d,
            if F ∈ A then ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ) else 0) =
          ∑ p : Polynomial.degreeLT (ZMod 2) (d + 1) × Part7.MonicDeg m,
            if fmdOddEquiv m d p ∈ A then
              ((∏ j : Fin (2 * s), Part7.muZMod2 ((fmdOddEquiv m d p).1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)
            else 0 :=
        (Fintype.sum_equiv (fmdOddEquiv m d) _ _ (fun _ => rfl)).symm
      rw [hA_eq, heq1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun F₀ _ => Finset.sum_congr rfl fun F₁ _ => ?_
      by_cases hmem : fmdOddEquiv m d (F₀, F₁) ∈ A
      · rw [ite_eq_left hmem, ite_eq_left hmem, one_mul]; rfl
      · rw [ite_eq_right hmem, ite_eq_right hmem, zero_mul]
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => ¬ Polynomial.X ∣ F₀.1) inner]
    have hXsplit : (∑ F₀ ∈ Finset.univ.filter (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => ¬ ¬ Polynomial.X ∣ F₀.1), inner F₀) =
        inner 0 + ∑ F₀ ∈ Finset.univ.filter (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => Polynomial.X ∣ F₀.1 ∧ F₀.1 ≠ 0), inner F₀ := by
      have h0mem : (0 : Polynomial.degreeLT (ZMod 2) (d + 1)) ∈
          Finset.univ.filter (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => ¬ ¬ Polynomial.X ∣ F₀.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr (dvd_zero _)⟩
      rw [← Finset.add_sum_erase _ _ h0mem]; congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext F₀; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      exact ⟨fun ⟨hne, hd⟩ => ⟨hd, fun h0 => hne (Subtype.ext h0)⟩, fun ⟨hd, hne⟩ => ⟨fun h0 => hne (congrArg Subtype.val h0), hd⟩⟩
    rw [hXsplit]; ring
  have hP0 : (1 / (2 : ℝ) ^ (m + d + 1)) * |inner 0| ≤
      (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) := by
    have hi0 : |inner 0| ≤ (2 : ℝ) ^ m := by
      calc |inner 0| ≤ ∑ F₁ : Part7.MonicDeg m,
            |(if fmdOddEquiv m d (0, F₁) ∈ A then (1 : ℝ) else 0) *
              ((∏ j : Fin (2 * s), Part7.muZMod2 ((0 : (ZMod 2)[X]) ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _F₁ : Part7.MonicDeg m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun F₁ _ => ?_; rw [abs_mul]
            have h1 : |(if fmdOddEquiv m d (0, F₁) ∈ A then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
            have h2 : |((∏ j : Fin (2 * s), Part7.muZMod2 ((0 : (ZMod 2)[X]) ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| ≤ 1 := by
              have hZ : |∏ j : Fin (2 * s), Part7.muZMod2 ((0 : (ZMod 2)[X]) ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2)| ≤ 1 := by
                rw [Finset.abs_prod]
                calc (∏ j : Fin (2 * s), |Part7.muZMod2 ((0 : (ZMod 2)[X]) ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2)|)
                    ≤ ∏ _j : Fin (2 * s), (1 : ℤ) :=
                      Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => by
                        by_cases hsq : Squarefree ((0 : (ZMod 2)[X]) ^ 2 + Polynomial.X * F₁.1 ^ 2 + Polynomial.X * (h_tilde j) ^ 2)
                        · rw [Part7.mu_eq_pow_factors _ hsq]; simp
                        · rw [Part7.mu_of_not_squarefree _ hsq]; simp
                  _ = 1 := by simp
              rw [← Int.cast_abs]; exact_mod_cast hZ
            exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        _ = (2 : ℝ) ^ m := by simp [Part7.card_monic_deg_zmod2]
    have hpow : (1 / (2 : ℝ) ^ (m + d + 1)) * (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) := by
      rw [one_div, ← Real.rpow_natCast (2 : ℝ) (m + d + 1), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hd_sub : (d : ℝ) = (m : ℝ) - (K : ℝ) := Nat.cast_sub hKm
      push_cast; linarith
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    have hp : 0 ≤ (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) := by positivity
    calc _ ≤ (1 / (2 : ℝ) ^ (m + d + 1)) * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left hi0 (by positivity)
      _ ≤ (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) := hpow
      _ ≤ (m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ))) := by nlinarith
  have hP1 := odd_dual_mul_branch_bound s m K hs hK1 hKm h_tilde hinj A hA
  have hP2 := odd_dual_div_branch_bound s m K hs hK1 hKm h_tilde hinj A hA
  have htri : |∑ F ∈ A, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| ≤
      |inner 0| +
      |∑ F₀ ∈ Finset.univ.filter (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => ¬ Polynomial.X ∣ F₀.1), inner F₀| +
      |∑ F₀ ∈ Finset.univ.filter (fun F₀ : Polynomial.degreeLT (ZMod 2) (d + 1) => Polynomial.X ∣ F₀.1 ∧ F₀.1 ≠ 0), inner F₀| := by
    rw [hsum_eq]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
  have hcomb := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 / (2 : ℝ) ^ (m + d + 1))
  rw [mul_add, mul_add] at hcomb
  refine hcomb.trans ?_
  have hsum_le : (1 / (2 : ℝ) ^ (m + d + 1)) * |inner 0| + _ + _ ≤
      C_t1 * ((m : ℝ) ^ 2 * (2 : ℝ) ^ (-((m : ℝ) / 2 - (K : ℝ)))) +
      C_t2 * ((m : ℝ) ^ (Real.sqrt (6 * (s : ℝ)) - 1) * (2 : ℝ) ^ (-(K : ℝ) / 2)) :=
    (add_le_add (add_le_add hP0 hP1) hP2).trans_eq (by dsimp only [C_t1, C_t2, C1_mul, C2_mul, C1_div, C2_div]; ring)
  refine hsum_le.trans ?_
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left C_t1 C_t2) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right C_t1 C_t2) (by positivity))

/-- **Unconditional Theorem 1.3(iii) (restricted single-term bound on `1 ≤ K ≤ m / 3`)**. -/
theorem theorem_1_3_iii_odd_dual_single_term
    (s : ℕ) (hs : 1 ≤ s) (h_tilde : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h_tilde) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m K : ℕ), 1 ≤ K → 3 * K ≤ m →
      ∀ (A : Finset (FamilyFmdOdd m (m - K))), IsOddCosetInvariant m (m - K) A →
        (1 / (Fintype.card (FamilyFmdOdd m (m - K)) : ℝ)) *
          |∑ F ∈ A, ((∏ j : Fin (2 * s),
              Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| ≤
          C * (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(K : ℝ) / 2) := by
  obtain ⟨C0, hC0, htwo⟩ := theorem_1_3_iii_odd_dual_two_term s hs h_tilde hinj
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
    have h3KR : (3 * K : ℝ) ≤ (m : ℝ) := by exact_mod_cast h3K
    linarith
  refine h1.trans ?_
  have ht1 := mul_le_mul hexp1 hpow (by positivity) (by positivity)
  have ht2 := mul_le_mul_of_nonneg_right hexp2 (by positivity : 0 ≤ (2 : ℝ) ^ (-(K : ℝ) / 2))
  calc C0 * _ ≤ C0 * ((m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(K : ℝ) / 2) +
          (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(K : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) hC0.le
    _ = 2 * C0 * (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-(K : ℝ) / 2) := by ring

/-- **Unconditional Theorem 1.3(iii) (exponential saving on `F_{m, ⌊θ m⌋}^{odd}(𝔽₂)`)**. -/
theorem theorem_1_3_iii_odd_dual_exponential_saving
    (s : ℕ) (hs : 1 ≤ s) (h_tilde : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h_tilde)
    (θ : ℝ) (hθ1 : (1 : ℝ) / 2 < θ) (hθ2 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m →
      ∀ (A : Finset (FamilyFmdOdd m ⌊θ * (m : ℝ)⌋₊)),
        IsOddCosetInvariant m ⌊θ * (m : ℝ)⌋₊ A →
        (1 / (Fintype.card (FamilyFmdOdd m ⌊θ * (m : ℝ)⌋₊) : ℝ)) *
          |∑ F ∈ A, ((∏ j : Fin (2 * s),
              Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| ≤
          C * (m : ℝ) ^ Part23b1.Cexp s * (2 : ℝ) ^ (-Part23b1.deltaTheta θ * (m : ℝ)) := by
  obtain ⟨C0, hC0, htwo⟩ := theorem_1_3_iii_odd_dual_two_term s hs h_tilde hinj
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
  have hcast : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (B : Finset (FamilyFmdOdd m d₁)),
      (1 / (Fintype.card (FamilyFmdOdd m d₁) : ℝ)) *
        |∑ F ∈ B, ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| =
      (1 / (Fintype.card (FamilyFmdOdd m d₂) : ℝ)) *
        |∑ F ∈ (hd ▸ B), ((∏ j : Fin (2 * s), Part7.muZMod2 (F.1 + Polynomial.X * (h_tilde j) ^ 2) : ℤ) : ℝ)| := by
    rintro d₁ _ rfl B; rfl
  have hcast_inv : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (B : Finset (FamilyFmdOdd m d₁)),
      IsOddCosetInvariant m d₁ B → IsOddCosetInvariant m d₂ (hd ▸ B) := by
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
  have hK_cast : (K : ℝ) = (m : ℝ) - (d : ℝ) := Nat.cast_sub (le_of_lt hd_lt)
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

end Char2Chowla.Part23b3
