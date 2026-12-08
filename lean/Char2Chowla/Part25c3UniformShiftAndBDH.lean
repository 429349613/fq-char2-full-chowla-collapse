/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c3CUniformRegimes
import Char2Chowla.Part25c2PointwiseAPChowla

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25c3: Shift-Uniform Large-Shift Walsh `L^∞` & Full-Level `ϑ_BDH = 1` BDH Theorem

Completes Crown Jewel C3:
1. `lem_uniform_large_shift_walsh_linfty`: for ALL `L ≥ 1`, ALL `r : ℕ`, ALL `n ≥ 1`, ALL
   injective shift tuples `shifts : Fin (L * 2 ^ r) → (ZMod 2)[X]` with `deg (shifts i) < n`,
   and ALL additive Walsh characters `γ : (ZMod 2)[X] →+ ZMod 2`,
   `|walshCoeff shifts n γ| ≤ C(L, r) / n` with `C(L, r)` COMPLETELY INDEPENDENT of `shifts`.
2. `bdhVariance`, `meanSqProdMu`, `monicDivisorCount`, `shiftCorr`, and
   `bdh_variance_exact_identity`: exact characteristic-2 Barban–Davenport–Halberstam variance
   expansion `V_BDH(n, D) = 2^{D - n} E[f²] + 2^{-n} ∑_{H ≠ 0} τ_D(H) C_f(H)`.
3. `thm_bdh_level_one`: full-level `ϑ_BDH = 1` Barban–Davenport–Halberstam theorem
   `bdhVariance h n D ≤ C * (2^{D - n} + 1 / n)` for ALL `1 ≤ D < n`.
-/

namespace Char2Chowla.Part25c3

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24b2C
open Char2Chowla.Part25b2A
open Char2Chowla.Part25b2
open Char2Chowla.Part25c3A
open Char2Chowla.Part25c3B
open Char2Chowla.Part25c3C
open scoped Classical

/-! ## §1. Shift-Uniform Odd & Even Walsh `L^∞` Bounds (`lem_uniform_large_shift_walsh_linfty`) -/

private theorem abs_prod_mu_le_one_u {M : ℕ} (h : Fin M → (ZMod 2)[X]) (F : (ZMod 2)[X]) :
    |((∏ i : Fin M, Char2Chowla.Part5.muZMod2 (F + h i) : ℤ) : ℝ)| ≤ 1 := by
  have h1 : |∏ i : Fin M, Char2Chowla.Part5.muZMod2 (F + h i)| ≤ 1 := by
    have aux : ∀ s : Finset (Fin M), |∏ i ∈ s, Char2Chowla.Part5.muZMod2 (F + h i)| ≤ 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, abs_mul]; have := abs_muZMod2_le_one (F + h a)
        nlinarith [abs_nonneg (Char2Chowla.Part5.muZMod2 (F + h a)), abs_nonneg (∏ i ∈ s, Char2Chowla.Part5.muZMod2 (F + h i))]
    exact aux Finset.univ
  exact_mod_cast h1

private theorem abs_walshCoeff_le_one_u {M n : ℕ} (h : Fin M → (ZMod 2)[X]) (γ : (ZMod 2)[X] →+ ZMod 2) :
    |walshCoeff h n γ| ≤ 1 := by
  unfold walshCoeff; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
  calc (1 / (2 : ℝ) ^ n) * |∑ F : MonicDeg n, Part25b2A.boolPhase γ F.1 * ((∏ i : Fin M, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)|
      ≤ (1 / (2 : ℝ) ^ n) * ∑ _F : MonicDeg n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F _ => by
          rw [abs_mul, abs_boolPhase, one_mul]; exact abs_prod_mu_le_one_u h F.1))) (by positivity)
    _ = 1 := by simp [card_monic_deg_zmod2]

private theorem geom_sum_two_pow_neg_mul_sq_u (N : ℕ) :
    ∑ K ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2 ≤ 6 := by
  have aux : ∀ n : ℕ, ∑ K ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2 =
      6 - (1 / 2 : ℝ) ^ n * ((n : ℝ) ^ 2 + 4 * (n : ℝ) + 6) := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; rw [pow_succ]; ring
  rw [aux N]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N * ((N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) by positivity]

private theorem walshCoeff_odd_le_fibreAvg {M m : ℕ} (h : Fin M → (ZMod 2)[X]) (γ : (ZMod 2)[X] →+ ZMod 2) :
    |walshCoeff h (2 * m + 1) γ| ≤
      (1 / (2 : ℝ) ^ m) * ∑ F₁ : MonicDeg m, |oddTwistedFibreSum h m F₁.1 γ| / (2 : ℝ) ^ (m + 1) := by
  have hbij : (∑ F : MonicDeg (2 * m + 1), Part25b2A.boolPhase γ F.1 * ((∏ i : Fin M, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)) =
      ∑ F₁ : MonicDeg m, oddTwistedFibreSum h m F₁.1 γ := by
    unfold oddTwistedFibreSum; rw [← Fintype.sum_prod_type']; symm
    refine Finset.sum_bij (fun p _ => ⟨p.2.1 ^ 2 + Polynomial.X * p.1.1 ^ 2, by
        have hXm : (Polynomial.X * p.1.1 ^ 2).Monic := Polynomial.monic_X.mul (p.1.2.1.pow 2)
        have hXd : (Polynomial.X * p.1.1 ^ 2).natDegree = 2 * m + 1 := by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 p.1.2.1.ne_zero),
            Polynomial.natDegree_X, Polynomial.natDegree_pow, p.1.2.2]; ring
        have hlt : (p.2.1 ^ 2).degree < (Polynomial.X * p.1.1 ^ 2).degree := by
          by_cases h0 : p.2.1 = 0
          · rw [h0]; simp [Polynomial.degree_eq_natDegree hXm.ne_zero]
          · have hp2 : p.2.1.natDegree < m + 1 := by
              have := Polynomial.mem_degreeLT.mp p.2.2; rw [Polynomial.degree_eq_natDegree h0] at this; exact WithBot.coe_lt_coe.mp this
            rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0), Polynomial.natDegree_pow, Polynomial.degree_eq_natDegree hXm.ne_zero, hXd]
            exact_mod_cast (by omega : 2 * p.2.1.natDegree < 2 * m + 1)
        exact ⟨hXm.add_of_right hlt, by rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt), hXd]⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq => by
        obtain ⟨h1, h2⟩ := Char2Chowla.Part5.frobenius_split_unique (F := 0) (congrArg Subtype.val heq)
        exact Prod.ext (Subtype.ext h2) (Subtype.ext h1))
      (fun F _ => by
        have hF := Char2Chowla.Part5.frobenius_split_exists F.1
        have hdeg0 : Char2Chowla.Part5.split0 F.1 ∈ Polynomial.degreeLT (ZMod 2) (m + 1) := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split0_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        have hne1 : Char2Chowla.Part5.split1 F.1 ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by decide), mul_zero, add_zero] at hF
          have hle : (Char2Chowla.Part5.split0 F.1).natDegree ≤ m := by
            by_cases h0' : Char2Chowla.Part5.split0 F.1 = 0
            · rw [h0', Polynomial.natDegree_zero]; omega
            · have := Polynomial.mem_degreeLT.mp hdeg0; rw [Polynomial.degree_eq_natDegree h0'] at this
              have : (Char2Chowla.Part5.split0 F.1).natDegree < m + 1 := WithBot.coe_lt_coe.mp this; omega
          have hd := congrArg Polynomial.natDegree hF; rw [F.2.2, Polynomial.natDegree_pow] at hd; omega
        have hd1 : (Char2Chowla.Part5.split1 F.1).natDegree = m := by
          have hle1 : (Char2Chowla.Part5.split1 F.1).natDegree ≤ m := by
            by_contra hgt; push Not at hgt
            have hnz : (Char2Chowla.Part5.split1 F.1).coeff (Char2Chowla.Part5.split1 F.1).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne1
            rw [Char2Chowla.Part17d.coeff_split1_eq] at hnz; exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega))
          have hge1 : m ≤ (Char2Chowla.Part5.split1 F.1).natDegree := by
            have hlc : F.1.coeff (2 * m + 1) = 1 := by simpa [F.2.2] using F.2.1.coeff_natDegree
            exact Polynomial.le_natDegree_of_ne_zero (by rw [Char2Chowla.Part17d.coeff_split1_eq, hlc]; decide)
          omega
        exact ⟨(⟨Char2Chowla.Part5.split1 F.1, monic_of_ne_zero hne1, hd1⟩, ⟨Char2Chowla.Part5.split0 F.1, hdeg0⟩),
          Finset.mem_univ _, Subtype.ext hF.symm⟩)
      (fun _ _ => rfl)
  unfold walshCoeff; rw [hbij, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 * m + 1))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun F₁ _ => by rw [show 2 * m + 1 = m + (m + 1) by ring, pow_add]; ring)

private theorem walshCoeff_even_le_fibreAvg {M m : ℕ} (h : Fin M → (ZMod 2)[X]) (γ : (ZMod 2)[X] →+ ZMod 2) :
    |walshCoeff h (2 * m) γ| ≤
      (1 / (2 : ℝ) ^ m) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, |evenTwistedFibreSum h m F₁.1 γ| / (2 : ℝ) ^ m := by
  have hbij : (∑ F : MonicDeg (2 * m), Part25b2A.boolPhase γ F.1 * ((∏ i : Fin M, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)) =
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) m, evenTwistedFibreSum h m F₁.1 γ := by
    unfold evenTwistedFibreSum; rw [← Fintype.sum_prod_type']; symm
    refine Finset.sum_bij (fun p _ => ⟨p.2.1 ^ 2 + Polynomial.X * p.1.1 ^ 2, by
        have h0m : (p.2.1 ^ 2).Monic := p.2.2.1.pow 2
        have h0d : (p.2.1 ^ 2).natDegree = 2 * m := by rw [Polynomial.natDegree_pow, p.2.2.2]
        have hlt : (Polynomial.X * p.1.1 ^ 2).degree < (p.2.1 ^ 2).degree := by
          by_cases h0 : p.1.1 = 0
          · rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, Polynomial.degree_zero,
              Polynomial.degree_eq_natDegree h0m.ne_zero]
            exact WithBot.bot_lt_coe _
          · have hp1 : p.1.1.natDegree < m := by
              have := Polynomial.mem_degreeLT.mp p.1.2; rw [Polynomial.degree_eq_natDegree h0] at this; exact WithBot.coe_lt_coe.mp this
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h0)),
              Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h0), Polynomial.natDegree_X, Polynomial.natDegree_pow,
              Polynomial.degree_eq_natDegree h0m.ne_zero, h0d]
            exact_mod_cast (by omega : 1 + 2 * p.1.1.natDegree < 2 * m)
        exact ⟨h0m.add_of_left hlt, by rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt), h0d]⟩⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq => by
        obtain ⟨h1, h2⟩ := Char2Chowla.Part5.frobenius_split_unique (F := 0) (congrArg Subtype.val heq)
        exact Prod.ext (Subtype.ext h2) (Subtype.ext h1))
      (fun F _ => by
        have hF := Char2Chowla.Part5.frobenius_split_exists F.1
        have hdeg1 : Char2Chowla.Part5.split1 F.1 ∈ Polynomial.degreeLT (ZMod 2) m := by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split1_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        have hne0 : Char2Chowla.Part5.split0 F.1 ≠ 0 := fun h0 => by
          rw [h0, zero_pow (by decide), zero_add] at hF
          by_cases h1 : Char2Chowla.Part5.split1 F.1 = 0
          · rw [h1, zero_pow (by decide), mul_zero] at hF; exact F.2.1.ne_zero hF
          · have hd := congrArg Polynomial.natDegree hF
            rw [F.2.2, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd; omega
        have hd0 : (Char2Chowla.Part5.split0 F.1).natDegree = m := by
          have hle0 : (Char2Chowla.Part5.split0 F.1).natDegree ≤ m := by
            by_contra hgt; push Not at hgt
            have hnz : (Char2Chowla.Part5.split0 F.1).coeff (Char2Chowla.Part5.split0 F.1).natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne0
            rw [Char2Chowla.Part17d.coeff_split0_eq] at hnz; exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega))
          have hge0 : m ≤ (Char2Chowla.Part5.split0 F.1).natDegree := by
            have hlc : F.1.coeff (2 * m) = 1 := by simpa [F.2.2] using F.2.1.coeff_natDegree
            exact Polynomial.le_natDegree_of_ne_zero (by rw [Char2Chowla.Part17d.coeff_split0_eq, hlc]; decide)
          omega
        exact ⟨(⟨Char2Chowla.Part5.split1 F.1, hdeg1⟩, ⟨Char2Chowla.Part5.split0 F.1, monic_of_ne_zero hne0, hd0⟩),
          Finset.mem_univ _, Subtype.ext hF.symm⟩)
      (fun _ _ => rfl)
  unfold walshCoeff; rw [hbij, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 * m))]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun F₁ _ => by rw [show 2 * m = m + m by ring, pow_add]; ring)

private noncomputable def validFibrePairs (V : Finset (ZMod 2)[X]) (m Kmax : ℕ) :
    Finset ((ZMod 2)[X] × ℕ) :=
  (V ×ˢ Finset.Icc 1 Kmax).filter (fun p => ∀ v ∈ V, (p.1 + v).natDegree ≠ m - p.2)

private theorem mem_validFibrePairs {V : Finset (ZMod 2)[X]} {m Kmax : ℕ}
    {p : (ZMod 2)[X] × ℕ} :
    p ∈ validFibrePairs V m Kmax ↔
      (p.1 ∈ V ∧ p.2 ∈ Finset.Icc 1 Kmax) ∧ ∀ v ∈ V, (p.1 + v).natDegree ≠ m - p.2 := by
  simp only [validFibrePairs, Finset.mem_filter, Finset.mem_product]

private theorem sum_biUnion_le_sum_nn {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    (∑ b ∈ s.biUnion t, f b) ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith only [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f), hnn, ih]

private theorem unif_even_good_cover {M m Kmax : ℕ} {h : Fin M → (ZMod 2)[X]}
    (hM : 1 ≤ M) (hKmax_lt : Kmax < m) (hv_lt : ∀ v ∈ fibreShifts h, v.natDegree < m)
    (fTerm : (ZMod 2)[X] → ℝ) (hf_nn : ∀ F₁, 0 ≤ fTerm F₁) :
    let V := fibreShifts h
    let Good := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter
      (fun F₁ => ∀ v ∈ V, ¬ ((F₁.1 + v).degree < ((m - Kmax : ℕ) : WithBot ℕ)))
    let ValidPairs := validFibrePairs V m Kmax
    (1 / (2 : ℝ) ^ m) * ∑ F₁ ∈ Good, fTerm F₁.1 ≤
      ∑ p ∈ ValidPairs, (1 / 2 : ℝ) ^ p.2 * ((1 / (2 : ℝ) ^ (m - p.2)) * ∑ G : MonicDeg (m - p.2), fTerm (G.1 + p.1)) := by
  intro V Good ValidPairs
  let sliceImg : (ZMod 2)[X] × ℕ → Finset (Polynomial.degreeLT (ZMod 2) m) := fun p =>
    if hp : p.1 ∈ V ∧ 1 ≤ p.2 ∧ p.2 ≤ Kmax then
      (Finset.univ : Finset (MonicDeg (m - p.2))).image (fun G => ⟨G.1 + p.1, by
        rw [Polynomial.mem_degreeLT]; refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
        · rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]; exact_mod_cast (by omega : m - p.2 < m)
        · exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hv_lt p.1 hp.1))⟩)
    else ∅
  have hGood_cov : Good ⊆ ValidPairs.biUnion sliceImg := fun F₁ hF₁ => by
    have hge : ∀ v ∈ V, ¬ ((F₁.1 + v).degree < ((m - Kmax : ℕ) : WithBot ℕ)) := (Finset.mem_filter.mp hF₁).2
    have hVne : V.Nonempty := ⟨Char2Chowla.Part5.split1 (h ⟨0, hM⟩), Finset.mem_image.mpr ⟨⟨0, hM⟩, Finset.mem_univ _, rfl⟩⟩
    obtain ⟨v₀, hv₀, hv₀_min⟩ := Finset.exists_min_image V (fun v => (F₁.1 + v).natDegree) hVne
    have hF1v_props : ∀ v ∈ V, F₁.1 + v ≠ 0 ∧ m - Kmax ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree < m := fun v hv => by
      have h0 : F₁.1 + v ≠ 0 := fun hz => hge v hv (by rw [hz, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)
      have hlo : m - Kmax ≤ (F₁.1 + v).natDegree := by
        by_contra hlt; push Not at hlt; exact hge v hv (by rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast hlt)
      have hhi : (F₁.1 + v).natDegree < m := by
        have hlt := lt_of_le_of_lt (Polynomial.degree_add_le F₁.1 v) (max_lt (Polynomial.mem_degreeLT.mp F₁.2)
          (lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hv_lt v hv))))
        rw [Polynomial.degree_eq_natDegree h0] at hlt; exact WithBot.coe_lt_coe.mp hlt
      exact ⟨h0, hlo, hhi⟩
    set K := m - (F₁.1 + v₀).natDegree
    have hK_Icc : K ∈ Finset.Icc 1 Kmax := Finset.mem_Icc.mpr ⟨by have := (hF1v_props v₀ hv₀).2.2; omega, by have := (hF1v_props v₀ hv₀).2.1; omega⟩
    have hK_deg : m - K = (F₁.1 + v₀).natDegree := by have := (hF1v_props v₀ hv₀).2.2; dsimp only [K]; omega
    have hvalid : (v₀, K) ∈ ValidPairs := by
      refine mem_validFibrePairs.mpr ⟨⟨hv₀, hK_Icc⟩, fun v hv heq => ?_⟩
      change (v₀ + v).natDegree = m - K at heq
      have hmin := hv₀_min v hv
      have hne0 : v₀ + v ≠ 0 := fun h0 => by rw [h0, Polynomial.natDegree_zero] at heq; have := (hF1v_props v₀ hv₀).2.1; omega
      have hsum : F₁.1 + v = (F₁.1 + v₀) + (v₀ + v) := by linear_combination -v₀ * Char2Chowla.Part17d.two_eq_zero_poly
      have hlt : (F₁.1 + v).natDegree < m - K := by
        rw [Polynomial.natDegree_lt_iff_degree_lt (hF1v_props v hv).1, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
        rw [hsum, Polynomial.coeff_add]
        by_cases hke : k = m - K
        · subst k
          have c1 : (F₁.1 + v₀).coeff (m - K) = 1 := by rw [hK_deg]; exact (monic_of_ne_zero (hF1v_props v₀ hv₀).1).coeff_natDegree
          have c2 : (v₀ + v).coeff (m - K) = 1 := by rw [← heq]; exact (monic_of_ne_zero hne0).coeff_natDegree
          rw [c1, c2]; decide
        · have hkl : m - K < k := lt_of_le_of_ne hk (Ne.symm hke)
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hK_deg ▸ hkl),
            Polynomial.coeff_eq_zero_of_natDegree_lt (heq.symm ▸ hkl), add_zero]
      omega
    refine Finset.mem_biUnion.mpr ⟨(v₀, K), hvalid, ?_⟩
    dsimp only [sliceImg]; rw [dite_eq_left ⟨hv₀, (Finset.mem_Icc.mp hK_Icc).1, (Finset.mem_Icc.mp hK_Icc).2⟩]
    refine Finset.mem_image.mpr ⟨⟨F₁.1 + v₀, monic_of_ne_zero (hF1v_props v₀ hv₀).1, hK_deg.symm⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only; rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
  have h1 : (∑ F₁ ∈ Good, fTerm F₁.1) ≤ ∑ p ∈ ValidPairs, ∑ F₁ ∈ sliceImg p, fTerm F₁.1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hGood_cov (fun F₁ _ _ => hf_nn F₁.1)).trans
      (sum_biUnion_le_sum_nn ValidPairs sliceImg (fun F₁ => fTerm F₁.1) (fun F₁ => hf_nn F₁.1))
  have h2 : ∀ p ∈ ValidPairs, (∑ F₁ ∈ sliceImg p, fTerm F₁.1) ≤ ∑ G : MonicDeg (m - p.2), fTerm (G.1 + p.1) := fun p hp => by
    have hm := (mem_validFibrePairs.mp hp).1; have hI := Finset.mem_Icc.mp hm.2
    dsimp only [sliceImg]; rw [dite_eq_left ⟨hm.1, hI.1, hI.2⟩]
    apply le_of_eq
    rw [Finset.sum_image]
    intro G₁ _ G₂ _ heq
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val heq))
  calc (1 / (2 : ℝ) ^ m) * ∑ F₁ ∈ Good, fTerm F₁.1
      ≤ (1 / (2 : ℝ) ^ m) * ∑ p ∈ ValidPairs, ∑ G : MonicDeg (m - p.2), fTerm (G.1 + p.1) :=
        mul_le_mul_of_nonneg_left (h1.trans (Finset.sum_le_sum h2)) (by positivity)
    _ = ∑ p ∈ ValidPairs, (1 / 2 : ℝ) ^ p.2 * ((1 / (2 : ℝ) ^ (m - p.2)) * ∑ G : MonicDeg (m - p.2), fTerm (G.1 + p.1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun p hp => ?_)
        have hI := Finset.mem_Icc.mp (mem_validFibrePairs.mp hp).1.2
        rw [_root_.one_div_pow, ← mul_assoc, one_div_mul_one_div, ← pow_add, Nat.add_sub_of_le (by omega)]

private theorem unif_even_large_m_bound {M m j₀ hstar D₀ : ℕ} {h : Fin M → (ZMod 2)[X]}
    (hM : 1 ≤ M) (hinj : Function.Injective h) (hm100 : 100 * M + 1000 ≤ m)
    (hdeg : ∀ i : Fin M, (h i).natDegree < 2 * m)
    (hj0_ge : 32 * (7 * M + 2) ≤ j₀) (hj0_cap : (2 * M + 1) * j₀ ≤ m / 20)
    (hhs : 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1) ≤ hstar)
    (hD0_H1 : D₀ + j₀ ≤ 8 * m / 10) (hj0_D0 : j₀ ≤ D₀) (hR_sum : M * hstar + M * D₀ ≤ m / 20)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * M + 2) + 8 : ℕ) : ℤ)))
    (hbad_le : 2 * (M : ℝ) ^ 4 * ((m : ℝ) + 1) * (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ 1 / (m : ℝ))
    (h2hs : (2 : ℝ) ^ (-((hstar / 2 : ℕ) : ℤ)) ≤ 1 / (m : ℝ))
    (h2H1 : (2 : ℝ) ^ (-(((8 * m / 10) / 4 : ℕ) : ℤ)) ≤ 1 / (m : ℝ))
    (hrk : (2 : ℝ) ^ ((2 : ℝ) * (j₀ : ℝ) + 10) * (2 : ℝ) ^ (-((D₀ : ℝ) / (2 * (j₀ : ℝ)))) ≤ 1 / (m : ℝ))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * M + 2) + 8 : ℕ) : ℤ)))
    (hlog6 : ((Nat.log 2 (m + 2) + 1 : ℕ) : ℝ) ^ 6 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ))
    (γ : (ZMod 2)[X] →+ ZMod 2) :
    let Csqf : ℝ := 16 * (2 * Real.sqrt 2 - 1) / (Real.sqrt 2 - 1) ^ 2
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * M + 1) * (M : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * M + 1) * (M : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * M + 2) * (M : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * M + 2) * (M : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * M + 2) : ℕ) : ℝ)))⁻¹
    let Csl : ℝ := (M : ℝ) * (2 * Csqf ^ 2 + 1) + 1 + 12 * (M : ℝ) + 60 + 28311552 * Real.exp 3 * (M : ℝ) ^ 2 +
      2 * Ctail + 4 + 16 * (M : ℝ) * C3fac * Ggeom + 40 * C4bfac * Ggeom
    |walshCoeff h (2 * m) γ| ≤ ((M : ℝ) + 6 * (M : ℝ) * Csl) / (m : ℝ) := by
  intro Csqf Ctail C3fac C4bfac Ggeom Csl
  set V := fibreShifts h
  set Kmax := Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1
  have hKmax_le : 4 * Kmax ≤ m / 20 := by have : hstar ≤ M * hstar := Nat.le_mul_of_pos_left hstar hM; omega
  have hv_lt : ∀ v ∈ V, v.natDegree < m := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have h1 := hdeg i; by_contra hgt; push Not at hgt
    have hnz : (Char2Chowla.Part5.split1 (h i)).coeff (Char2Chowla.Part5.split1 (h i)).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz, Polynomial.natDegree_zero] at hgt; omega)
    rw [Char2Chowla.Part17d.coeff_split1_eq] at hnz; exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
  let fTerm : (ZMod 2)[X] → ℝ := fun F₁ => |evenTwistedFibreSum h m F₁ γ| / (2 : ℝ) ^ m
  have hfTerm1 : ∀ F₁, 0 ≤ fTerm F₁ ∧ fTerm F₁ ≤ 1 := fun F₁ => ⟨by positivity, by
    dsimp only [fTerm]; rw [div_le_one (by positivity)]
    calc |evenTwistedFibreSum h m F₁ γ| ≤ ∑ _F₀ : MonicDeg m, (1 : ℝ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₀ _ => by
            rw [abs_mul, abs_boolPhase, one_mul]; exact abs_prod_mu_le_one_u h _))
      _ = (2 : ℝ) ^ m := by simp [card_monic_deg_zmod2]⟩
  set Tail := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => ∃ v ∈ V, (F₁.1 + v).degree < ((m - Kmax : ℕ) : WithBot ℕ))
  set Good := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => ∀ v ∈ V, ¬ ((F₁.1 + v).degree < ((m - Kmax : ℕ) : WithBot ℕ)))
  have hpart : (∑ F₁ : Polynomial.degreeLT (ZMod 2) m, fTerm F₁.1) = (∑ F₁ ∈ Tail, fTerm F₁.1) + ∑ F₁ ∈ Good, fTerm F₁.1 := by
    have hGeq : Good = (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => ¬ (∃ v ∈ V, (F₁.1 + v).degree < ((m - Kmax : ℕ) : WithBot ℕ))) := by
      ext F₁; simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    rw [hGeq]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hTail_card : Tail.card ≤ M * 2 ^ (m - Kmax) := by
    have hcov : Tail ⊆ V.biUnion (fun v => (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => (F₁.1 + v).degree < ((m - Kmax : ℕ) : WithBot ℕ))) := fun F₁ hF₁ => by
      obtain ⟨v, hv, hlt⟩ := (Finset.mem_filter.mp hF₁).2
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    calc Tail.card ≤ ∑ v ∈ V, ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) m)).filter (fun F₁ => (F₁.1 + v).degree < ((m - Kmax : ℕ) : WithBot ℕ))).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ V, 2 ^ (m - Kmax) := Finset.sum_le_sum (fun v _ => by
          let g : Polynomial.degreeLT (ZMod 2) m → Polynomial.degreeLT (ZMod 2) (m - Kmax) := fun F₁ =>
            ⟨if h : (F₁.1 + v).degree < ((m - Kmax : ℕ) : WithBot ℕ) then F₁.1 + v else 0, by
              split_ifs with hlt; · exact Polynomial.mem_degreeLT.mpr hlt
              · exact Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)⟩
          refine (Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun x hx y hy heq => by
            have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hy).2
            have hv' := congrArg Subtype.val heq; dsimp only [g] at hv'; rw [dite_eq_left h1, dite_eq_left h2] at hv'
            exact Subtype.ext (add_right_cancel hv'))).trans_eq (card_degreeLT_zmod2 _))
      _ = V.card * 2 ^ (m - Kmax) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M * 2 ^ (m - Kmax) := Nat.mul_le_mul_right _ (fibreShifts_card_le h)
  have hTail_le : (1 / (2 : ℝ) ^ m) * ∑ F₁ ∈ Tail, fTerm F₁.1 ≤ (M : ℝ) / (m : ℝ) := by
    have h2K : (2 : ℝ) ^ (-(Kmax : ℤ)) ≤ 1 / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      rw [_root_.zpow_neg, zpow_natCast, one_div]; refine inv_anti₀ hm_pos ?_
      rw [← Real.rpow_natCast, ← Real.log_le_log_iff hm_pos (Real.rpow_pos_of_pos (by norm_num) _), Real.log_rpow (by norm_num)]
      have hge := Nat.le_ceil (Real.log (m : ℝ) / Real.log 2)
      rw [div_le_iff₀ hlog2_pos] at hge; dsimp only [Kmax]; push_cast; linarith
    calc _ ≤ (1 / (2 : ℝ) ^ m) * (Tail.card : ℝ) := mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (fun F₁ _ => (hfTerm1 F₁.1).2)).trans_eq (by simp)) (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ m) * ((M : ℝ) * (2 : ℝ) ^ (m - Kmax)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hTail_card) (by positivity)
      _ = (M : ℝ) * (2 : ℝ) ^ (-(Kmax : ℤ)) := by
          rw [_root_.zpow_neg, zpow_natCast, one_div_mul_eq_div, div_eq_iff (by positivity : (2 : ℝ) ^ m ≠ 0)]
          have : (2 : ℝ) ^ (m - Kmax) * (2 : ℝ) ^ Kmax = (2 : ℝ) ^ m := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
          field_simp; linarith
      _ ≤ (M : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left h2K (Nat.cast_nonneg M)
      _ = (M : ℝ) / (m : ℝ) := by ring
  let ValidPairs := validFibrePairs V m Kmax
  have hGood_sum := unif_even_good_cover hM (by omega : Kmax < m) hv_lt fTerm (fun F₁ => (hfTerm1 F₁).1)
  have hper_pair : ∀ p ∈ ValidPairs,
      (1 / (2 : ℝ) ^ (m - p.2)) * ∑ G : MonicDeg (m - p.2), fTerm (G.1 + p.1) ≤ Csl * ((p.2 : ℝ) ^ 2 / (m : ℝ)) := fun p hp => by
    have hpm := mem_validFibrePairs.mp hp; have hpr := hpm.1; have hI := Finset.mem_Icc.mp hpr.2
    have hw : ∀ v ∈ V, (p.1 + v).natDegree ≤ m ∧ (p.1 + v).natDegree ≠ m - p.2 := fun v hv =>
      ⟨((Polynomial.natDegree_add_le p.1 v).trans (max_le (hv_lt p.1 hpr.1).le (hv_lt v hv).le)), hpm.2 v hv⟩
    have hmb_gap : (2 * M + 1) * (m - (m - (2 * p.2 - 1))) ≤ m / 10 := by
      have h1 : m - (m - (2 * p.2 - 1)) ≤ 2 * Kmax := by omega
      have h2 : (2 * M + 1) * (2 * Kmax) ≤ 3 * M * (2 * Kmax) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 3 * M * (2 * Kmax) ≤ 2 * (M * hstar) := by
        have : 6 * Kmax ≤ 2 * hstar := by omega
        calc 3 * M * (2 * Kmax) = M * (6 * Kmax) := by ring
          _ ≤ M * (2 * hstar) := Nat.mul_le_mul_left M this
          _ = 2 * (M * hstar) := by ring
      have h4 : (2 * M + 1) * (m - (m - (2 * p.2 - 1))) ≤ (2 * M + 1) * (2 * Kmax) := Nat.mul_le_mul_left _ h1
      omega
    have h2H1' : (2 : ℝ) ^ (-(((m - p.2) / 4 : ℕ) : ℤ)) ≤ 1 / (m : ℝ) :=
      (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h2H1
    exact unif_slice_L1 (m_box := m - (2 * p.2 - 1)) (K := p.2) hM hpr.1 (fun i => by have := hdeg i; omega) (by omega)
      hI.1 (by omega) (by omega) (by omega) (by omega) (by omega) hmb_gap (by omega) hj0_ge hj0_cap (by omega) hj0_D0 (by omega) hw
      h2j0 hbad_le h2hs h2H1' hrk h2gap hlog6 (fun G => fTerm (G.1 + p.1)) (fun G => hfTerm1 _) (fun G Sp => by
        refine unif_even_fibre_avg_le_vdc (m := m) (K := p.2) hinj hI.1 (by omega) hdeg ?_ Sp γ
        intro v hv
        have hlt : (p.1 + v).natDegree < m :=
          (Polynomial.natDegree_add_le p.1 v).trans_lt (max_lt (hv_lt p.1 hpr.1) (hv_lt v hv))
        have hmono := monicDeg_add_monic_and_degree_le (m := m - 1) G (by omega)
          ⟨Nat.le_pred_of_lt hlt, (hw v hv).2⟩
        have hdeg_lower : m - p.2 ≤ (G.1 + (p.1 + v)).natDegree := by
          rcases lt_or_gt_of_ne (hw v hv).2 with hlo | hhi
          · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [G.2.2]; exact hlo), G.2.2]
          · rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (by rw [G.2.2]; exact hhi)]
            exact hhi.le
        rw [add_assoc]
        exact ⟨hmono.1, hdeg_lower, hmono.2.trans_lt (by omega)⟩)
  have hCsl_nn : 0 ≤ Csl := by
    have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
      have hlt' : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * M + 2) : ℕ) : ℝ)) < 1 := by
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
      linarith)
    dsimp only [Csl, Ctail, C3fac, C4bfac]; positivity
  have hGood_le : (1 / (2 : ℝ) ^ m) * ∑ F₁ ∈ Good, fTerm F₁.1 ≤ 6 * (M : ℝ) * Csl / (m : ℝ) := by
    calc _ ≤ ∑ p ∈ ValidPairs, (1 / 2 : ℝ) ^ p.2 * (Csl * ((p.2 : ℝ) ^ 2 / (m : ℝ))) :=
            hGood_sum.trans (Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hper_pair p hp) (by positivity)))
      _ ≤ ∑ p ∈ V ×ˢ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ p.2 * (Csl * ((p.2 : ℝ) ^ 2 / (m : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hp => Finset.mem_product.mpr (mem_validFibrePairs.mp hp).1) (fun _ _ _ => by positivity)
      _ = (V.card : ℝ) * (Csl / (m : ℝ)) * ∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2 := by
            rw [Finset.sum_product]; simp_rw [show ∀ K : ℕ, (1 / 2 : ℝ) ^ K * (Csl * ((K : ℝ) ^ 2 / (m : ℝ))) =
              (Csl / (m : ℝ)) * ((1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2) by intro; ring, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (M : ℝ) * (Csl / (m : ℝ)) * 6 := mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast fibreShifts_card_le h) (by positivity))
            (geom_sum_two_pow_neg_mul_sq_u Kmax) (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = 6 * (M : ℝ) * Csl / (m : ℝ) := by ring
  have hfib := walshCoeff_even_le_fibreAvg (m := m) h γ
  rw [hpart, mul_add] at hfib
  rw [add_div]
  exact hfib.trans (add_le_add hTail_le hGood_le)

/-- **Five-pillar shift-uniformity (Crown Jewel C3)**: `‖(Δ_{H'} f_h)^hat‖_{ℓ^∞} ≪_{L, r} 1 / n`
UNIFORMLY over all injective shift tuples `shifts : Fin (L * 2^r) → (ZMod 2)[X]` with `deg < n`. -/
theorem lem_uniform_large_shift_walsh_linfty (L r : ℕ) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      ∀ shifts : Fin (L * 2 ^ r) → (ZMod 2)[X], Function.Injective shifts →
        (∀ i, (shifts i).natDegree < n) →
        ∀ γ : (ZMod 2)[X] →+ ZMod 2,
          |Part25b2.walshCoeff shifts n γ| ≤ C / (n : ℝ) := by
  set M := L * 2 ^ r
  have hM : 1 ≤ M := Nat.mul_pos hL (Nat.pos_of_ne_zero (pow_ne_zero r (by decide)))
  obtain ⟨M₀, hM₀_ge, hparams⟩ := unif_exists_large_m_params M hM
  let Csqf : ℝ := 16 * (2 * Real.sqrt 2 - 1) / (Real.sqrt 2 - 1) ^ 2
  let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * M + 1) * (M : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * M + 1) * (M : ℝ) + 4
  let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * M + 2) * (M : ℝ)
  let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * M + 2) * (M : ℝ)) ^ 2
  let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * M + 2) : ℕ) : ℝ)))⁻¹
  let Csl : ℝ := (M : ℝ) * (2 * Csqf ^ 2 + 1) + 1 + 12 * (M : ℝ) + 60 + 28311552 * Real.exp 3 * (M : ℝ) ^ 2 +
    2 * Ctail + 4 + 16 * (M : ℝ) * C3fac * Ggeom + 40 * C4bfac * Ggeom
  have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
    have hlt' : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * M + 2) : ℕ) : ℝ)) < 1 := by
      rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
    linarith)
  have hCsl_nn : 0 ≤ Csl := by dsimp only [Csl, Ctail, C3fac, C4bfac]; positivity
  set C : ℝ := (2 * M₀ + 4 : ℕ) + 3 * ((M : ℝ) + 6 * (M : ℝ) * Csl)
  refine ⟨C, by dsimp only [C]; positivity, fun n hn1 shifts hinj hdeg γ => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  by_cases hsmall : n < 2 * M₀ + 2
  · refine (abs_walshCoeff_le_one_u shifts γ).trans ?_
    rw [le_div_iff₀ hn_pos, one_mul]
    have h1 : (n : ℝ) ≤ ((2 * M₀ + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * M₀ + 4)
    dsimp only [C]; linarith [show (0 : ℝ) ≤ 3 * ((M : ℝ) + 6 * (M : ℝ) * Csl) by positivity]
  · push Not at hsmall
    set m := n / 2
    have hmM₀ : M₀ ≤ m := by dsimp only [m]; omega
    obtain ⟨j₀, hstar, D₀, hj0_ge, hj0_cap, hhs, hD0_H1, hj0_D0, hR_sum, h2j0, hbad_le, h2hs, h2H1, hrk, h2gap, hlog6⟩ := hparams m hmM₀
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have h2m : n = 2 * m := by dsimp only [m]; omega
      rw [h2m] at hdeg ⊢
      have hev := unif_even_large_m_bound hM hinj (by omega) hdeg hj0_ge hj0_cap hhs hD0_H1 hj0_D0 hR_sum
        h2j0 hbad_le h2hs h2H1 hrk h2gap hlog6 γ
      refine hev.trans ?_
      change ((M : ℝ) + 6 * (M : ℝ) * Csl) / (m : ℝ) ≤ C / ((2 * m : ℕ) : ℝ)
      rw [show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; ring, div_le_div_iff₀ hm_pos (mul_pos (by norm_num) hm_pos)]
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hm_pos.le
      dsimp only [C]
      linarith only [show (0 : ℝ) ≤ (M : ℝ) + 6 * (M : ℝ) * Csl by positivity,
        Nat.cast_nonneg (α := ℝ) (2 * M₀ + 4)]
    · have h2m1 : n = 2 * m + 1 := by dsimp only [m]; omega
      rw [h2m1] at hdeg ⊢
      set v₀ := Char2Chowla.Part5.split1 (shifts ⟨0, hM⟩)
      have hv₀ : v₀ ∈ fibreShifts shifts := Finset.mem_image.mpr ⟨⟨0, hM⟩, Finset.mem_univ _, rfl⟩
      have hv_lt : ∀ v ∈ fibreShifts shifts, v.natDegree < m := fun v hv => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        have h1 := hdeg i; by_contra hgt; push Not at hgt
        have hnz : (Char2Chowla.Part5.split1 (shifts i)).coeff (Char2Chowla.Part5.split1 (shifts i)).natDegree ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by rw [hz, Polynomial.natDegree_zero] at hgt; omega)
        rw [Char2Chowla.Part17d.coeff_split1_eq] at hnz; exact hnz (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      have hshift_eq : (∑ F₁ : MonicDeg m, |oddTwistedFibreSum shifts m F₁.1 γ| / (2 : ℝ) ^ (m + 1)) =
          ∑ G : MonicDeg m, |oddTwistedFibreSum shifts m (G.1 + v₀) γ| / (2 : ℝ) ^ (m + 1) := by
        symm; refine Finset.sum_bij (fun G _ => ⟨G.1 + v₀, G.2.1.add_of_left (by
            rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]
            exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hv_lt v₀ hv₀))),
            by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [G.2.2]; exact hv_lt v₀ hv₀), G.2.2]⟩)
          (fun _ _ => Finset.mem_univ _) (fun G₁ _ G₂ _ heq => Subtype.ext (add_right_cancel (congrArg Subtype.val heq)))
          (fun F₁ _ => ⟨⟨F₁.1 + v₀, F₁.2.1.add_of_left (by
              rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
              exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hv_lt v₀ hv₀))),
              by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hv_lt v₀ hv₀), F₁.2.2]⟩,
            Finset.mem_univ _, Subtype.ext (by dsimp only; rw [add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero])⟩)
          (fun _ _ => rfl)
      have hw : ∀ v ∈ fibreShifts shifts, (v₀ + v).natDegree ≤ m ∧ (v₀ + v).natDegree ≠ m := fun v hv => by
        have hlt := (Polynomial.natDegree_add_le v₀ v).trans_lt (max_lt (hv_lt v₀ hv₀) (hv_lt v hv))
        exact ⟨hlt.le, hlt.ne⟩
      have h2H1' : (2 : ℝ) ^ (-((m / 4 : ℕ) : ℤ)) ≤ 1 / (m : ℝ) := (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans h2H1
      have hodd_sl := unif_slice_L1 (m_box := m + 1) (K := 1) hM hv₀ hdeg (by omega) le_rfl (by omega) le_rfl (by omega)
        (by omega) le_rfl (by simp) (by omega) hj0_ge hj0_cap (by omega) hj0_D0 (by omega) hw h2j0 hbad_le h2hs h2H1' hrk h2gap hlog6
        (fun G => |oddTwistedFibreSum shifts m (G.1 + v₀) γ| / (2 : ℝ) ^ (m + 1))
        (fun G => ⟨by positivity, by
          rw [div_le_one (by positivity)]
          calc |oddTwistedFibreSum shifts m (G.1 + v₀) γ| ≤ ∑ _F₀ : Polynomial.degreeLT (ZMod 2) (m + 1), (1 : ℝ) :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₀ _ => by
                  rw [abs_mul, abs_boolPhase, one_mul]; exact abs_prod_mu_le_one_u shifts _))
            _ = (2 : ℝ) ^ (m + 1) := by simp [card_degreeLT_zmod2]⟩)
        (fun G Sp => unif_odd_fibre_avg_le_vdc hinj (by omega) hdeg
          (F₁ := ⟨G.1 + v₀, G.2.1.add_of_left (by
              rw [Polynomial.degree_eq_natDegree G.2.1.ne_zero, G.2.2]
              exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr (hv_lt v₀ hv₀))),
              by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [G.2.2]; exact hv_lt v₀ hv₀), G.2.2]⟩) Sp γ)
      have hodd_bd : |walshCoeff shifts (2 * m + 1) γ| ≤ Csl / (m : ℝ) := by
        have h1 := walshCoeff_odd_le_fibreAvg (m := m) shifts γ; rw [hshift_eq] at h1
        exact h1.trans (hodd_sl.trans_eq (by ring))
      refine hodd_bd.trans ?_
      change Csl / (m : ℝ) ≤ C / ((2 * m + 1 : ℕ) : ℝ)
      rw [div_le_div_iff₀ hm_pos (by positivity)]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hMC : Csl ≤ (M : ℝ) * Csl := by simpa using mul_le_mul_of_nonneg_right hM1 hCsl_nn
      have hC : 3 * Csl ≤ C := by
        dsimp only [C]
        linarith only [hMC, hCsl_nn, hM1, Nat.cast_nonneg (α := ℝ) (2 * M₀ + 4)]
      calc Csl * ((2 * m + 1 : ℕ) : ℝ) ≤ Csl * (3 * (m : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hCsl_nn
            push_cast
            linarith only [hm1]
        _ = (3 * Csl) * (m : ℝ) := by ring
        _ ≤ C * (m : ℝ) := mul_le_mul_of_nonneg_right hC hm_pos.le

/-! ## §2. Exact BDH Variance Expansion & Full-Level `ϑ_BDH = 1` Theorem -/

/-- Shifted Möbius product `f_h(F) = ∏_{i : Fin L} μ(F + h_i)` cast to `ℝ`. -/
noncomputable def prodMu {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F : (ZMod 2)[X]) : ℝ :=
  ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F + h i) : ℤ) : ℝ)

/-- Mean square `E_{F ∈ M_n}[f_h(F)²]`. -/
noncomputable def meanSqProdMu {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, (prodMu h F.1) ^ 2

/-- Number of monic divisors of degree `D` dividing `H`: `τ_D(H) = #{Q ∈ M_D : Q ∣ H}`. -/
noncomputable def monicDivisorCount (D : ℕ) (H : (ZMod 2)[X]) : ℕ :=
  ((Finset.univ : Finset (MonicDeg D)).filter (fun Q => Q.1 ∣ H)).card

/-- Shift autocorrelation `C_f(H) = 2^{-n} ∑_{F ∈ M_n} f_h(F) f_h(F + H)`. -/
noncomputable def shiftCorr {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) (H : (ZMod 2)[X]) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, prodMu h F.1 * prodMu h (F.1 + H)

/-- Barban–Davenport–Halberstam variance at level `D`:
`V_BDH(n, D) = 2^{-2n} ∑_{Q ∈ M_D} ∑_{a ∈ V_D} (∑_{F ∈ M_n, Q ∣ F - a} f_h(F))²`. -/
noncomputable def bdhVariance {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n D : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ (2 * n)) * ∑ Q : MonicDeg D, ∑ a : Polynomial.degreeLT (ZMod 2) D,
    (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), prodMu h F.1) ^ 2

/-- **Exact BDH Variance Expansion**:
`V_BDH(n, D) = 2^{D - n} E[f²] + 2^{-n} ∑_{H ∈ V_n \ {0}} τ_D(H) C_f(H)`. -/
theorem bdh_variance_exact_identity {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n D : ℕ) (hD : D ≤ n) :
    bdhVariance h n D =
      (2 : ℝ) ^ ((D : ℤ) - n) * meanSqProdMu h n +
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val |>.erase 0,
        (monicDivisorCount D H : ℝ) * shiftCorr h n H := by
  have _ := hD
  have hQ_inner : ∀ Q : MonicDeg D,
      (∑ a : Polynomial.degreeLT (ZMod 2) D,
        (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), prodMu h F.1) ^ 2) =
      ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 + F₂.1) then prodMu h F₁.1 * prodMu h F₂.1 else 0 := fun Q => by
    have hsq : ∀ a : Polynomial.degreeLT (ZMod 2) D,
        (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), prodMu h F.1) ^ 2 =
        ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 - a.1) ∧ Q.1 ∣ (F₂.1 - a.1) then prodMu h F₁.1 * prodMu h F₂.1 else 0 := fun a => by
      rw [sq, Finset.sum_mul]
      calc _ = ∑ F₁ ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)),
              ∑ F₂ ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => Q.1 ∣ (F.1 - a.1)), prodMu h F₁.1 * prodMu h F₂.1 :=
            Finset.sum_congr rfl (fun _ _ => Finset.mul_sum _ _ _)
        _ = ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, if Q.1 ∣ (F₁.1 - a.1) ∧ Q.1 ∣ (F₂.1 - a.1) then prodMu h F₁.1 * prodMu h F₂.1 else 0 := by
            rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
            by_cases h1 : Q.1 ∣ (F₁.1 - a.1)
            · rw [ite_eq_left h1, Finset.sum_filter]; refine Finset.sum_congr rfl (fun F₂ _ => by simp [h1])
            · rw [ite_eq_right h1]; symm; exact Finset.sum_eq_zero (fun F₂ _ => by simp [h1])
    simp_rw [hsq]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₂ _ => ?_)
    let a₁ : Polynomial.degreeLT (ZMod 2) D := ⟨F₁.1 %ₘ Q.1, by
      rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt F₁.1 Q.2.1
      rwa [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2] at this⟩
    have ha₁_iff : ∀ a : Polynomial.degreeLT (ZMod 2) D, Q.1 ∣ (F₁.1 - a.1) ↔ a = a₁ := fun a => by
      constructor
      · intro hd; apply Subtype.ext; dsimp only [a₁]
        have h1 : (F₁.1 - a.1) %ₘ Q.1 = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr hd
        have ha_mod : a.1 %ₘ Q.1 = a.1 := (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr (by
          rw [Polynomial.degree_eq_natDegree Q.2.1.ne_zero, Q.2.2]; exact Polynomial.mem_degreeLT.mp a.2)
        rw [Polynomial.sub_modByMonic, ha_mod, sub_eq_zero] at h1; exact h1.symm
      · rintro rfl; dsimp only [a₁]
        rw [← Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1, Polynomial.sub_modByMonic,
          (Polynomial.modByMonic_eq_self_iff Q.2.1).mpr (Polynomial.degree_modByMonic_lt F₁.1 Q.2.1),
          sub_self]
    by_cases h12 : Q.1 ∣ (F₁.1 + F₂.1)
    · rw [ite_eq_left h12, Finset.sum_eq_single a₁]
      · have h1 : Q.1 ∣ (F₁.1 - a₁.1) := (ha₁_iff a₁).mpr rfl
        have h2 : Q.1 ∣ (F₂.1 - a₁.1) := by
          have : F₂.1 - a₁.1 = (F₁.1 - a₁.1) + (F₁.1 + F₂.1) := by
            rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]
            linear_combination -F₁.1 * Char2Chowla.Part17d.two_eq_zero_poly
          rw [this]; exact dvd_add h1 h12
        rw [ite_eq_left ⟨h1, h2⟩]
      · intro a _ hne; rw [ite_eq_right (fun hm => hne ((ha₁_iff a).mp hm.1))]
      · intro h; exact absurd (Finset.mem_univ a₁) h
    · rw [ite_eq_right h12]; refine Finset.sum_eq_zero (fun a _ => ite_eq_right (fun hm => h12 ?_))
      have : F₁.1 + F₂.1 = (F₁.1 - a.1) + (F₂.1 - a.1) := by
        rw [Char2Chowla.Part17c.char2_sub_eq_add, Char2Chowla.Part17c.char2_sub_eq_add]
        linear_combination -a.1 * Char2Chowla.Part17d.two_eq_zero_poly
      rw [this]; exact dvd_add hm.1 hm.2
  have hdiag_off : ∀ F₁ : MonicDeg n,
      (∑ F₂ : MonicDeg n, (monicDivisorCount D (F₁.1 + F₂.1) : ℝ) * (prodMu h F₁.1 * prodMu h F₂.1)) =
      (2 : ℝ) ^ D * (prodMu h F₁.1) ^ 2 +
      ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
        (monicDivisorCount D H : ℝ) * (prodMu h F₁.1 * prodMu h (F₁.1 + H)) := fun F₁ => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F₁)]
    congr 1
    · rw [Char2Chowla.Part17d.add_self_eq_zero_poly, sq]
      have h0 : monicDivisorCount D 0 = 2 ^ D := by
        unfold monicDivisorCount; simp [card_monic_deg_zmod2]
      rw [h0]; push_cast; rfl
    · refine Finset.sum_bij (fun F₂ _ => F₁.1 + F₂.1) ?_ ?_ ?_ ?_
      · intro F₂ hF₂; have hne : F₂ ≠ F₁ := (Finset.mem_erase.mp hF₂).1
        have h0 : F₁.1 + F₂.1 ≠ 0 := fun hz => hne (Subtype.ext (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp hz).symm)
        have hlt : (F₁.1 + F₂.1).natDegree < n := by
          rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
          rw [Polynomial.coeff_add]
          by_cases hke : k = n
          · subst k; have c1 : F₁.1.coeff n = 1 := by simpa [F₁.2.2] using F₁.2.1.coeff_natDegree
            have c2 : F₂.1.coeff n = 1 := by simpa [F₂.2.2] using F₂.2.1.coeff_natDegree
            rw [c1, c2]; decide
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₁.2.2]; omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F₂.2.2]; omega), add_zero]
        refine Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ⟨⟨F₁.1 + F₂.1, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h0]; exact_mod_cast hlt⟩, Finset.mem_univ _, rfl⟩⟩
      · intro a _ b _ heq; exact Subtype.ext (add_left_cancel heq)
      · intro H hH; have hm := Finset.mem_erase.mp hH; obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp hm.2
        have hF2m : (F₁.1 + H'.1).Monic := F₁.2.1.add_of_left (by
          rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]; exact Polynomial.mem_degreeLT.mp H'.2)
        have hF2d : (F₁.1 + H'.1).natDegree = n := by
          rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt (by
            rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]; exact Polynomial.mem_degreeLT.mp H'.2)), F₁.2.2]
        refine ⟨⟨F₁.1 + H'.1, hF2m, hF2d⟩, Finset.mem_erase.mpr ⟨fun heq => hm.1 (by
          have := congrArg Subtype.val heq; dsimp only at this
          have := add_left_cancel (this.trans (add_zero F₁.1).symm); exact this), Finset.mem_univ _⟩,
          by dsimp only; rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]⟩
      · intro F₂ _; congr 2; rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
  unfold bdhVariance meanSqProdMu shiftCorr
  simp_rw [hQ_inner]
  have hswap : (∑ Q : MonicDeg D, ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n,
      if Q.1 ∣ (F₁.1 + F₂.1) then prodMu h F₁.1 * prodMu h F₂.1 else 0) =
      ∑ F₁ : MonicDeg n, ∑ F₂ : MonicDeg n, (monicDivisorCount D (F₁.1 + F₂.1) : ℝ) * (prodMu h F₁.1 * prodMu h F₂.1) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun F₂ _ => ?_)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
  rw [hswap]; simp_rw [hdiag_off]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have hfactor : (∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
      ∑ F₁ : MonicDeg n, (monicDivisorCount D H : ℝ) * (prodMu h F₁.1 * prodMu h (F₁.1 + H))) =
      ∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
        (monicDivisorCount D H : ℝ) * ∑ F₁ : MonicDeg n, prodMu h F₁.1 * prodMu h (F₁.1 + H) :=
    Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
  rw [hfactor, mul_add]
  congr 1
  · have hpow : (1 / (2 : ℝ) ^ (2 * n)) * (2 : ℝ) ^ D = (2 : ℝ) ^ ((D : ℤ) - n) * (1 / (2 : ℝ) ^ n) := by
      rw [one_div, one_div, ← zpow_natCast (2 : ℝ) (2 * n), ← _root_.zpow_neg, ← zpow_natCast (2 : ℝ) D,
        ← zpow_natCast (2 : ℝ) n, ← _root_.zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
    rw [← mul_assoc, hpow, mul_assoc]
  · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun H _ => ?_)
    rw [_root_.zpow_neg, zpow_natCast, one_div, show (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← pow_add]; congr 1; omega]
    ring

private theorem sum_monicDivisorCount_le {n D : ℕ} (hD : D ≤ n) :
    (∑ H ∈ ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0,
      monicDivisorCount D H) ≤ 2 ^ n := by
  set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0
  have hswap : (∑ H ∈ Vn0, monicDivisorCount D H) =
      ∑ Q : MonicDeg D, (Vn0.filter (fun H => Q.1 ∣ H)).card := by
    unfold monicDivisorCount; simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  have hper : ∀ Q : MonicDeg D, (Vn0.filter (fun H => Q.1 ∣ H)).card ≤ 2 ^ (n - D) := fun Q => by
    let f : (ZMod 2)[X] → Polynomial.degreeLT (ZMod 2) (n - D) := fun H =>
      ⟨if h : H ∈ Vn0 ∧ Q.1 ∣ H then H /ₘ Q.1 else 0, by
        split_ifs with hm
        · rw [Polynomial.mem_degreeLT]
          by_cases hq0 : H /ₘ Q.1 = 0
          · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · have hH0 : H ≠ 0 := (Finset.mem_erase.mp hm.1).1
            obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm.1).2
            have hHlt : H'.1.natDegree < n := by
              have := Polynomial.mem_degreeLT.mp H'.2; rw [Polynomial.degree_eq_natDegree hH0] at this; exact WithBot.coe_lt_coe.mp this
            have hdiv := Polynomial.natDegree_divByMonic H'.1 Q.2.1
            have hDle := Q.2.1.natDegree_le_of_dvd hH0 hm.2
            rw [Q.2.2] at hDle hdiv
            rw [Polynomial.degree_eq_natDegree hq0]
            have hq_lt : (H'.1 /ₘ Q.1).natDegree < n - D := by rw [hdiv]; omega
            exact_mod_cast hq_lt
        · exact Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)⟩
    refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun H₁ h1 H₂ h2 heq => by
      have m1 := Finset.mem_filter.mp h1; have m2 := Finset.mem_filter.mp h2
      have hq := congrArg Subtype.val heq; dsimp only [f] at hq
      rw [dite_eq_left m1, dite_eq_left m2] at hq
      have d1 := Polynomial.modByMonic_add_div H₁ Q.1; rw [(Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr m1.2, zero_add] at d1
      have d2 := Polynomial.modByMonic_add_div H₂ Q.1; rw [(Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr m2.2, zero_add] at d2
      rw [← d1, ← d2, hq])).trans_eq (card_degreeLT_zmod2 _)
  calc (∑ Q : MonicDeg D, (Vn0.filter (fun H => Q.1 ∣ H)).card) ≤ ∑ _Q : MonicDeg D, 2 ^ (n - D) := Finset.sum_le_sum (fun Q _ => hper Q)
    _ = 2 ^ D * 2 ^ (n - D) := by simp [card_monic_deg_zmod2]
    _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hD]

/-- **Theorem (Full-Level `ϑ_BDH = 1` Barban–Davenport–Halberstam)**:
for ALL `L ≥ 1`, ALL injective `h : Fin L → (ZMod 2)[X]`, and ALL `1 ≤ D < n`,
`bdhVariance h n D ≤ C * (2^{D - n} + 1 / n)`. -/
theorem thm_bdh_level_one (L : ℕ) (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n D : ℕ, 1 ≤ D → D < n →
      bdhVariance h n D ≤ C * ((2 : ℝ) ^ ((D : ℤ) - n) + 1 / (n : ℝ)) := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lem_uniform_large_shift_walsh_linfty L 1 hL
  set Hmax : ℕ := Finset.univ.sup (fun i : Fin L => (h i).natDegree)
  set C : ℝ := ((Hmax + 2 : ℕ) : ℝ) + 1 + (L : ℝ) ^ 2 + C₁
  refine ⟨C, by dsimp only [C]; positivity, fun n D hD1 hDn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hmean_le : meanSqProdMu h n ≤ 1 := by
    unfold meanSqProdMu
    calc (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, (prodMu h F.1) ^ 2
        ≤ (1 / (2 : ℝ) ^ n) * ∑ _F : MonicDeg n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F _ => by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_prod_mu_le_one_u h F.1))) (by positivity)
      _ = 1 := by simp [card_monic_deg_zmod2]
  have hsc_le1 : ∀ H : (ZMod 2)[X], |shiftCorr h n H| ≤ 1 := fun H => by
    unfold shiftCorr; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
    calc _ ≤ (1 / (2 : ℝ) ^ n) * ∑ _F : MonicDeg n, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F _ => by
            rw [abs_mul]; unfold prodMu
            exact (mul_le_mul (abs_prod_mu_le_one_u h F.1) (abs_prod_mu_le_one_u h (F.1 + H))
              (abs_nonneg _) zero_le_one).trans_eq (mul_one _)))) (by positivity)
      _ = 1 := by simp [card_monic_deg_zmod2]
  rw [bdh_variance_exact_identity h n D hDn.le]
  set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0
  have hdiag : (2 : ℝ) ^ ((D : ℤ) - n) * meanSqProdMu h n ≤ (2 : ℝ) ^ ((D : ℤ) - n) := by
    exact (mul_le_mul_of_nonneg_left hmean_le (by positivity)).trans_eq (mul_one _)
  by_cases hsmall : n ≤ Hmax
  · have hoff : (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ) * shiftCorr h n H ≤ 1 := by
      calc _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H _ =>
              (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hsc_le1 H)) (Nat.cast_nonneg _)).trans_eq (mul_one _))) (by positivity)
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_left (by exact_mod_cast sum_monicDivisorCount_le hDn.le) (by positivity)
        _ = 1 := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have h1_le : (1 : ℝ) ≤ ((Hmax + 2 : ℕ) : ℝ) * (1 / (n : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hn_pos, one_mul]; exact_mod_cast (by omega : n ≤ Hmax + 2)
    have hC1_ge : (1 : ℝ) ≤ C := by dsimp only [C]; linarith [show (0 : ℝ) ≤ ((Hmax + 2 : ℕ) : ℝ) + (L : ℝ) ^ 2 + C₁ by positivity]
    have hCH : ((Hmax + 2 : ℕ) : ℝ) ≤ C := by dsimp only [C]; linarith [show (0 : ℝ) ≤ 1 + (L : ℝ) ^ 2 + C₁ by positivity]
    rw [mul_add]; exact add_le_add (hdiag.trans (le_mul_of_one_le_left (by positivity) hC1_ge))
      (hoff.trans (h1_le.trans (mul_le_mul_of_nonneg_right hCH (by positivity))))
  · push Not at hsmall
    let mkShifts : (ZMod 2)[X] → Fin (L * 2 ^ 1) → (ZMod 2)[X] := fun H i =>
      if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H
    set BadH := Vn0.filter (fun H => ¬ Function.Injective (mkShifts H))
    set GoodH := Vn0.filter (fun H => Function.Injective (mkShifts H))
    have hsplitH : (∑ H ∈ Vn0, (monicDivisorCount D H : ℝ) * shiftCorr h n H) =
        (∑ H ∈ BadH, (monicDivisorCount D H : ℝ) * shiftCorr h n H) +
        ∑ H ∈ GoodH, (monicDivisorCount D H : ℝ) * shiftCorr h n H := by
      rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hBad_card : BadH.card ≤ L ^ 2 := by
      have hsub : BadH ⊆ (Finset.univ ×ˢ Finset.univ : Finset (Fin L × Fin L)).image (fun p => h p.1 + h p.2) := by
        intro H hH; have hni := (Finset.mem_filter.mp hH).2
        unfold Function.Injective at hni; push Not at hni; obtain ⟨i, j, hij, hne⟩ := hni
        dsimp only [mkShifts] at hij
        by_cases hi : i.1 < L <;> by_cases hj : j.1 < L
        · rw [dite_eq_left hi, dite_eq_left hj] at hij
          exfalso; exact hne (Fin.ext (congrArg (fun a : Fin L => a.val) (hinj hij)))
        · rw [dite_eq_left hi, dite_eq_right hj] at hij
          refine Finset.mem_image.mpr ⟨(⟨i.1, hi⟩, ⟨j.1 - L, by omega⟩), Finset.mem_univ _, ?_⟩
          change h ⟨i.1, hi⟩ + h ⟨j.1 - L, by omega⟩ = H
          linear_combination hij + h ⟨j.1 - L, by omega⟩ * Char2Chowla.Part17d.two_eq_zero_poly
        · rw [dite_eq_right hi, dite_eq_left hj] at hij
          refine Finset.mem_image.mpr ⟨(⟨i.1 - L, by omega⟩, ⟨j.1, hj⟩), Finset.mem_univ _, ?_⟩
          change h ⟨i.1 - L, by omega⟩ + h ⟨j.1, hj⟩ = H
          linear_combination -hij + h ⟨i.1 - L, by omega⟩ * Char2Chowla.Part17d.two_eq_zero_poly
        · rw [dite_eq_right hi, dite_eq_right hj] at hij
          exfalso
          have hv := congrArg (fun a : Fin L => a.val) (hinj (add_right_cancel hij))
          change i.val - L = j.val - L at hv
          exact hne (Fin.ext (by omega))
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [sq]))
    have hBad_le : (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ BadH, (monicDivisorCount D H : ℝ) * shiftCorr h n H ≤
        (L : ℝ) ^ 2 * (2 : ℝ) ^ ((D : ℤ) - n) := by
      have hdiv_le : ∀ H, (monicDivisorCount D H : ℝ) ≤ (2 : ℝ) ^ D := fun H => by
        unfold monicDivisorCount
        have h1 := (Finset.card_le_univ ((Finset.univ : Finset (MonicDeg D)).filter (fun Q => Q.1 ∣ H))).trans_eq
          (card_monic_deg_zmod2 D)
        exact_mod_cast h1
      calc _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ _H ∈ BadH, (2 : ℝ) ^ D :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H _ =>
              ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hsc_le1 H)) (Nat.cast_nonneg _)).trans_eq (mul_one _)).trans (hdiv_le H))) (by positivity)
        _ = (BadH.card : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) ^ 2 * (2 : ℝ) ^ ((D : ℤ) - n) := by
            have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ D = (2 : ℝ) ^ ((D : ℤ) - n) := by
              rw [← zpow_natCast (2 : ℝ) D, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
            rw [hpow]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBad_card) (by positivity)
    have hGood_le : (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCount D H : ℝ) * shiftCorr h n H ≤ C₁ / (n : ℝ) := by
      have hper : ∀ H ∈ GoodH, |shiftCorr h n H| ≤ C₁ / (n : ℝ) := fun H hH => by
        have hm := Finset.mem_filter.mp hH
        obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm.1).2
        have hHlt : H'.1.natDegree < n := by
          by_cases h0 : H'.1 = 0; · rw [h0, Polynomial.natDegree_zero]; omega
          · have := Polynomial.mem_degreeLT.mp H'.2; rw [Polynomial.degree_eq_natDegree h0] at this; exact WithBot.coe_lt_coe.mp this
        have hdeg_sh : ∀ i : Fin (L * 2 ^ 1), (mkShifts H'.1 i).natDegree < n := fun i => by
          dsimp only [mkShifts]; split_ifs with hi
          · exact lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin L => (h j).natDegree) (Finset.mem_univ (⟨i.1, hi⟩ : Fin L))) hsmall
          · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt
              (lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin L => (h j).natDegree) (Finset.mem_univ (⟨i.1 - L, by omega⟩ : Fin L))) hsmall) hHlt)
        have hsc_eq : shiftCorr h n H'.1 = walshCoeff (mkShifts H'.1) n 0 := by
          unfold shiftCorr walshCoeff prodMu Part25b2.boolPhase Part25b2A.boolPhase
          congr 1; refine Finset.sum_congr rfl (fun F _ => ?_)
          simp only [AddMonoidHom.zero_apply, ↓reduceIte, one_mul]
          rw [← Int.cast_mul]; congr 1
          have hprod_eq : (∏ i : Fin (L * 2 ^ 1), Char2Chowla.Part5.muZMod2 (F.1 + mkShifts H'.1 i)) =
              (∏ j : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h j)) * (∏ j : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + H'.1 + h j)) := by
            let e : Fin L ⊕ Fin L ≃ Fin (L * 2 ^ 1) :=
              { toFun := fun x => match x with | Sum.inl j => ⟨j.1, by omega⟩ | Sum.inr j => ⟨L + j.1, by omega⟩
                invFun := fun i => if hi : i.1 < L then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - L, by omega⟩
                left_inv := fun x => by rcases x with j | j <;> simp [j.2]
                right_inv := fun i => by
                  dsimp only; split_ifs with hi
                  · ext; rfl
                  · ext; dsimp only; omega }
            rw [← Equiv.prod_comp e (fun i => Char2Chowla.Part5.muZMod2 (F.1 + mkShifts H'.1 i)),
              Fintype.prod_sum_type]
            congr 1
            · refine Finset.prod_congr rfl (fun j _ => by
                simp only [e, mkShifts, Equiv.coe_fn_mk, j.2, ↓reduceDIte, Fin.eta])
            · refine Finset.prod_congr rfl (fun j _ => by
                simp only [e, mkShifts, Equiv.coe_fn_mk]
                rw [dite_eq_right (show ¬ (L + j.1 < L) by omega)]
                have hj : (⟨L + j.1 - L, by omega⟩ : Fin L) = j := Fin.ext (by simp)
                rw [hj]; congr 1; ring)
          exact hprod_eq.symm
        rw [hsc_eq]; exact hC₁ n hn1 (mkShifts H'.1) hm.2 hdeg_sh 0
      calc _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCount D H : ℝ) * (C₁ / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H hH =>
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hper H hH)) (Nat.cast_nonneg _))) (by positivity)
        _ = ((2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCount D H : ℝ)) * (C₁ / (n : ℝ)) := by rw [← Finset.sum_mul]; ring
        _ ≤ ((2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ)) * (C₁ / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)) (by positivity)) (by positivity)
        _ ≤ ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) * (C₁ / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast sum_monicDivisorCount_le hDn.le) (by positivity)) (by positivity)
        _ = C₁ / (n : ℝ) := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hsplitH, mul_add]
    have hC_ge1 : (1 + (L : ℝ) ^ 2) ≤ C := by dsimp only [C]; linarith [show (0 : ℝ) ≤ ((Hmax + 2 : ℕ) : ℝ) + C₁ by positivity]
    have hC_ge2 : C₁ ≤ C := by dsimp only [C]; linarith [show (0 : ℝ) ≤ ((Hmax + 2 : ℕ) : ℝ) + 1 + (L : ℝ) ^ 2 by positivity]
    have hcomb1 : (2 : ℝ) ^ ((D : ℤ) - n) + (L : ℝ) ^ 2 * (2 : ℝ) ^ ((D : ℤ) - n) ≤ C * (2 : ℝ) ^ ((D : ℤ) - n) := by
      have : (2 : ℝ) ^ ((D : ℤ) - n) + (L : ℝ) ^ 2 * (2 : ℝ) ^ ((D : ℤ) - n) = (1 + (L : ℝ) ^ 2) * (2 : ℝ) ^ ((D : ℤ) - n) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hC_ge1 (by positivity)
    have hcomb2 : C₁ / (n : ℝ) ≤ C * (1 / (n : ℝ)) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right hC_ge2 hn_pos.le
    rw [mul_add]; linarith only [hdiag, hBad_le, hGood_le, hcomb1, hcomb2]

end Char2Chowla.Part25c3

