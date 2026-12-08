/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25b2ZeroExtraStepQuadSarnak
import Char2Chowla.Part25c3UniformShiftAndBDH
import Char2Chowla.Part25d1GowersNormAndParsevalLift

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 25d2: Inductive `U^2`-Parseval Lift for Gowers `U^s` Uniformity of `μ`

Formalizes Crown Jewel D uniformity over `(ZMod 2)[X]` (all `s ≥ 2`, all distinct shifts `h`):
1. `muOnVn` and `prodMuOnVn`: restrictions of `μ` and `∏_i μ(· + h_i)` to `MonicDeg n ≃ V_n`.
2. `thm_shifted_prod_gowers_us`: `‖f_h‖_{U^s} ≪_{s, h} n^{-2^{-(s-1)}}` for ALL `s ≥ 2`, ALL `L ≥ 1`,
   and ALL injective `h : Fin L → (ZMod 2)[X]`.
3. `thm_mu_gowers_us_uniformity`: `‖μ‖_{U^s} ≪_s n^{-2^{-(s-1)}}` for ALL `s ≥ 2`.

Every declaration is `≤ 120` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part25d2

open Polynomial Finset
open Char2Chowla.Part25b2
open Char2Chowla.Part25c3
open Char2Chowla.Part25d1
open scoped Classical

/-! ## §1. Restrictions to `V_n = degreeLT (ZMod 2) n` & Group Properties -/

/-- Möbius function evaluated on `MonicDeg n` via the bijection `g ↦ X^n + g`. -/
noncomputable def muOnVn (n : ℕ) (g : Polynomial.degreeLT (ZMod 2) n) : ℝ :=
  (Char2Chowla.Part5.muZMod2 (Polynomial.X ^ n + g.1) : ℝ)

/-- Shifted-product Möbius function evaluated on `MonicDeg n` via `g ↦ X^n + g`. -/
noncomputable def prodMuOnVn {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ)
    (g : Polynomial.degreeLT (ZMod 2) n) : ℝ :=
  ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (Polynomial.X ^ n + g.1 + h i) : ℤ) : ℝ)

theorem degreeLT_add_self (n : ℕ) (g : Polynomial.degreeLT (ZMod 2) n) : g + g = 0 :=
  Subtype.ext (Char2Chowla.Part17d.add_self_eq_zero_poly g.1)

private theorem abs_finset_prod_le_one_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem abs_prodMuOnVn_le_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ)
    (g : Polynomial.degreeLT (ZMod 2) n) : |prodMuOnVn h n g| ≤ 1 := by
  unfold prodMuOnVn
  have h1 : |∏ i : Fin L, Char2Chowla.Part5.muZMod2 (Polynomial.X ^ n + g.1 + h i)| ≤ 1 := by
    have hgen : ∀ s : Finset (Fin L),
        |∏ i ∈ s, Char2Chowla.Part5.muZMod2 (Polynomial.X ^ n + g.1 + h i)| ≤ 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, abs_mul]
        have ha1 := Char2Chowla.Part17a.abs_muZMod2_le_one (Polynomial.X ^ n + g.1 + h a)
        nlinarith [abs_nonneg (Char2Chowla.Part5.muZMod2 (Polynomial.X ^ n + g.1 + h a)),
          abs_nonneg (∏ i ∈ s, Char2Chowla.Part5.muZMod2 (Polynomial.X ^ n + g.1 + h i))]
    exact hgen Finset.univ
  exact_mod_cast h1

private theorem gowersNormPow_two_le_one {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf : ∀ x, |f x| ≤ 1) : gowersNormPow 2 f ≤ 1 := by
  unfold gowersNormPow
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hprod : ∀ x : G, ∀ H : Fin 2 → G,
      (∏ ω : Fin 2 → Bool, f (x + ∑ i : Fin 2, if ω i then H i else 0)) ≤ 1 := fun x H => by
    refine (le_abs_self _).trans ?_
    exact abs_finset_prod_le_one_real Finset.univ _ (fun _ _ => hf _)
  calc _ ≤ (1 / (Fintype.card G : ℝ) ^ (2 + 1)) * ∑ _x : G, ∑ _H : Fin 2 → G, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun H _ => hprod x H)))
          (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; field_simp [hGpos.ne']

/-- Extend a character `γ : degreeLT n →+ ZMod 2` to `(ZMod 2)[X] →+ ZMod 2` via `F ↦ γ (F %ₘ X^n)`. -/
private noncomputable def extendCharFromDegreeLT (n : ℕ)
    (γ : Polynomial.degreeLT (ZMod 2) n →+ ZMod 2) : (ZMod 2)[X] →+ ZMod 2 where
  toFun F := γ ⟨F %ₘ Polynomial.X ^ n, by
    rw [Polynomial.mem_degreeLT]
    have := Polynomial.degree_modByMonic_lt F (Polynomial.monic_X_pow n)
    rwa [Polynomial.degree_X_pow] at this⟩
  map_zero' := by
    have h0 : (⟨(0 : (ZMod 2)[X]) %ₘ Polynomial.X ^ n, by
      rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt (0 : (ZMod 2)[X]) (Polynomial.monic_X_pow n)
      rwa [Polynomial.degree_X_pow] at this⟩ : Polynomial.degreeLT (ZMod 2) n) = 0 := Subtype.ext (by simp)
    rw [h0, map_zero]
  map_add' F₁ F₂ := by
    have hadd : (⟨(F₁ + F₂) %ₘ Polynomial.X ^ n, by
      rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt (F₁ + F₂) (Polynomial.monic_X_pow n)
      rwa [Polynomial.degree_X_pow] at this⟩ : Polynomial.degreeLT (ZMod 2) n) =
      ⟨F₁ %ₘ Polynomial.X ^ n, by
        rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt F₁ (Polynomial.monic_X_pow n)
        rwa [Polynomial.degree_X_pow] at this⟩ +
      ⟨F₂ %ₘ Polynomial.X ^ n, by
        rw [Polynomial.mem_degreeLT]; have := Polynomial.degree_modByMonic_lt F₂ (Polynomial.monic_X_pow n)
        rwa [Polynomial.degree_X_pow] at this⟩ := Subtype.ext (Polynomial.add_modByMonic F₁ F₂)
    rw [hadd, map_add]

private theorem extendChar_eval_monic {n : ℕ} (γ : Polynomial.degreeLT (ZMod 2) n →+ ZMod 2)
    (g : Polynomial.degreeLT (ZMod 2) n) :
    extendCharFromDegreeLT n γ (Polynomial.X ^ n + g.1) = γ g := by
  dsimp only [extendCharFromDegreeLT, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr 1; apply Subtype.ext
  have hX0 : (Polynomial.X ^ n : (ZMod 2)[X]) %ₘ Polynomial.X ^ n = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow n)).mpr dvd_rfl
  dsimp only
  rw [Polynomial.add_modByMonic, hX0, zero_add,
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow n)).mpr
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp g.2)]

/-! ## §2. Shift-Collision Density for `(H' : Fin r → V_n)` -/

private noncomputable def finBoolEquiv (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → Bool) :=
  ((Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))).symm

/-- Flattened shift tuple `(i, ω) ↦ h i + ∑_j (if ω j then H' j else 0)` indexed by `Fin (L * 2^r)`. -/
private noncomputable def flatShifts {L r n : ℕ} (h : Fin L → (ZMod 2)[X])
    (H' : Fin r → Polynomial.degreeLT (ZMod 2) n) : Fin (L * 2 ^ r) → (ZMod 2)[X] :=
  let e1 : Fin (L * 2 ^ r) ≃ Fin L × Fin (2 ^ r) := finProdFinEquiv.symm
  let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv r
  fun idx =>
    let p := e1 idx
    h p.1 + ∑ j : Fin r, if e2 p.2 j then (H' j).1 else 0

/-- Density of `H' : Fin r → V_n` for which `flatShifts h H'` fails to be injective is `≤ L^2 * 2^r / 2^n`. -/
private theorem bad_shift_tuple_density_le {L r n : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) :
    (((Finset.univ : Finset (Fin r → Polynomial.degreeLT (ZMod 2) n)).filter
      (fun H' => ¬ Function.Injective (flatShifts h H'))).card : ℝ) /
      ((2 : ℝ) ^ n) ^ r ≤ ((L * L * 2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  let G := Polynomial.degreeLT (ZMod 2) n
  have hGcard : Fintype.card G = 2 ^ n := Char2Chowla.Part16.card_degreeLT_zmod2 n
  set Masks := (Finset.univ : Finset (Fin r → Bool)).filter (fun ν => ∃ j : Fin r, ν j = true)
  set Pairs := (Finset.univ : Finset (Fin L × Fin L))
  let BadSlice : (Fin L × Fin L) → (Fin r → Bool) → Finset (Fin r → G) := fun p ν =>
    Finset.univ.filter (fun H' => (∑ j : Fin r, if ν j then (H' j).1 else 0) = h p.1 + h p.2)
  have hcov : (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShifts h H')) ⊆
      Pairs.biUnion (fun p => Masks.biUnion (fun ν => BadSlice p ν)) := by
    intro H' hH'
    have hnot := (Finset.mem_filter.mp hH').2
    unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨idx₁, idx₂, heq, hne⟩ := hnot
    let e1 : Fin (L * 2 ^ r) ≃ Fin L × Fin (2 ^ r) := finProdFinEquiv.symm
    let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv r
    set p₁ := e1 idx₁; set p₂ := e1 idx₂
    set ω₁ := e2 p₁.2; set ω₂ := e2 p₂.2
    have hω_ne : ω₁ ≠ ω₂ := by
      intro hω; apply hne
      have hp2 : p₁.2 = p₂.2 := e2.injective hω
      dsimp only [flatShifts] at heq
      have h1 : h p₁.1 = h p₂.1 := by
        have hsum_eq : (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) = ∑ j : Fin r, if ω₂ j then (H' j).1 else 0 := by
          rw [hω]
        change h p₁.1 + (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) =
          h p₂.1 + (∑ j : Fin r, if ω₂ j then (H' j).1 else 0) at heq
        rw [hsum_eq] at heq; exact add_right_cancel heq
      exact e1.injective (Prod.ext (hinj h1) hp2)
    let ν : Fin r → Bool := fun j => xor (ω₁ j) (ω₂ j)
    have hν_nz : ∃ j : Fin r, ν j = true := by
      by_contra hall; push Not at hall; apply hω_ne; funext j
      have hj := hall j; dsimp only [ν] at hj
      cases h1 : ω₁ j <;> cases h2 : ω₂ j <;> simp_all
    refine Finset.mem_biUnion.mpr ⟨(p₁.1, p₂.1), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hν_nz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
    have hsum_xor : (∑ j : Fin r, if ν j then (H' j).1 else 0) =
        (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) + ∑ j : Fin r, if ω₂ j then (H' j).1 else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [ν]
      have hxor_ite : ∀ (b₁ b₂ : Bool) (x : (ZMod 2)[X]),
          (if xor b₁ b₂ then x else 0) = (if b₁ then x else 0) + (if b₂ then x else 0) := by
        intro b₁ b₂ x; cases b₁ <;> cases b₂ <;> simp [Char2Chowla.Part17d.add_self_eq_zero_poly]
      exact hxor_ite (ω₁ j) (ω₂ j) (H' j).1
    rw [hsum_xor]
    change h p₁.1 + (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) =
      h p₂.1 + (∑ j : Fin r, if ω₂ j then (H' j).1 else 0) at heq
    calc (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) + (∑ j : Fin r, if ω₂ j then (H' j).1 else 0)
        = (h p₁.1 + ∑ j : Fin r, if ω₁ j then (H' j).1 else 0) +
          (h p₂.1 + ∑ j : Fin r, if ω₂ j then (H' j).1 else 0) + (h p₁.1 + h p₂.1) := by
            calc _ = (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) + (∑ j : Fin r, if ω₂ j then (H' j).1 else 0) +
                ((h p₁.1 + h p₁.1) + (h p₂.1 + h p₂.1)) := by simp [Char2Chowla.Part17d.add_self_eq_zero_poly]
              _ = _ := by ring
      _ = h p₁.1 + h p₂.1 := by rw [heq, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
  have hslice_card : ∀ p ∈ Pairs, ∀ ν ∈ Masks, (BadSlice p ν).card * 2 ^ n ≤ (2 ^ n) ^ r := by
    intro p _ ν hν
    obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp hν).2
    let rest : (Fin r → G) → (Fin r → G) := fun H' => Function.update H' j₀ 0
    have hinj_rest : Set.InjOn rest (BadSlice p ν) := by
      intro H₁ h1 H₂ h2 heq
      have h1e := (Finset.mem_filter.mp h1).2; have h2e := (Finset.mem_filter.mp h2).2
      funext j
      by_cases hj : j = j₀
      · subst j
        have hdiff : (H₁ j₀).1 = (H₂ j₀).1 := by
          have hsplit : ∀ H' : Fin r → G, (∑ i : Fin r, if ν i then (H' i).1 else 0) =
              (H' j₀).1 + ∑ i ∈ Finset.univ.erase j₀, if ν i then (H' i).1 else 0 := fun H' => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), hj₀]; simp
          have h1' := hsplit H₁; have h2' := hsplit H₂
          have hrest_eq : (∑ i ∈ Finset.univ.erase j₀, if ν i then (H₁ i).1 else 0) =
              ∑ i ∈ Finset.univ.erase j₀, if ν i then (H₂ i).1 else 0 :=
            Finset.sum_congr rfl (fun i hi => by
              have hne : i ≠ j₀ := (Finset.mem_erase.mp hi).1
              have := congrFun heq i; simp [rest, hne] at this; rw [this])
          rw [h1e] at h1'; rw [h2e] at h2'; rw [hrest_eq] at h1'
          exact add_right_cancel (h1'.symm.trans h2')
        exact Subtype.ext hdiff
      · have := congrFun heq j; simpa [rest, Function.update, hj] using this
    have hcard_img : ((BadSlice p ν).image rest).card * 2 ^ n ≤ (2 ^ n) ^ r := by
      have hmul : ((BadSlice p ν).image rest).card * Fintype.card G ≤ Fintype.card (Fin r → G) := by
        have hsub0 : (BadSlice p ν).image rest ⊆ (Finset.univ : Finset (Fin r → G)).filter (fun H => H j₀ = 0) := by
          intro H hH; obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp hH
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rest]⟩
        have hcard0 : ((Finset.univ : Finset (Fin r → G)).filter (fun H => H j₀ = 0)).card * Fintype.card G =
            Fintype.card (Fin r → G) := by
          rw [← Finset.card_univ, ← Finset.card_product]
          refine Finset.card_bij (fun q _ => Function.update q.1 j₀ q.2) (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
            have ha1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
            have ha2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
            have hb : b₁ = b₂ := by have := congrFun heq j₀; simpa using this
            have ha : a₁ = a₂ := by
              funext i; by_cases hi : i = j₀
              · subst i; dsimp only at ha1 ha2; rw [ha1, ha2]
              · have := congrFun heq i; simpa [Function.update, hi] using this
            exact Prod.ext ha hb
          · intro H _
            exact ⟨(Function.update H j₀ 0, H j₀),
              Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Finset.mem_univ _⟩,
              by funext i; by_cases hi : i = j₀ <;> simp [Function.update, hi]⟩
        exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub0)).trans_eq hcard0
      simpa only [Fintype.card_fun, Fintype.card_fin, hGcard] using hmul
    rwa [Finset.card_image_of_injOn hinj_rest] at hcard_img
  have hnat : ((Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShifts h H'))).card * 2 ^ n ≤
      (L * L * 2 ^ r) * (2 ^ n) ^ r := by
    have h1 : ((Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShifts h H'))).card ≤
        ∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card :=
      ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
    calc _ ≤ (∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card) * 2 ^ n := Nat.mul_le_mul_right _ h1
      _ = ∑ p ∈ Pairs, ∑ ν ∈ Masks, (BadSlice p ν).card * 2 ^ n := by simp_rw [Finset.sum_mul]
      _ ≤ ∑ _p ∈ Pairs, ∑ _ν ∈ Masks, (2 ^ n) ^ r :=
          Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun ν hν => hslice_card p hp ν hν))
      _ = Pairs.card * Masks.card * (2 ^ n) ^ r := by simp [mul_assoc]
      _ ≤ (L * L * 2 ^ r) * (2 ^ n) ^ r := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ ?_)
          · simp [Pairs]
          · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast hnat

/-! ## §3. Headline Gowers `U^s` Uniformity Theorems -/

private theorem gowers_u2_iterDelta_good_le {L r n : ℕ} {h : Fin L → (ZMod 2)[X]}
    (H' : Fin r → Polynomial.degreeLT (ZMod 2) n) (_hHinj : Function.Injective (flatShifts h H'))
    (_hdeg_all : ∀ idx : Fin (L * 2 ^ r), (flatShifts h H' idx).natDegree < n)
    {C₁ : ℝ} (_hC₁pos : 0 < C₁) (hn1 : 1 ≤ n)
    (hC₁ : ∀ γ : (ZMod 2)[X] →+ ZMod 2, |walshCoeff (flatShifts h H') n γ| ≤ C₁ / (n : ℝ)) :
    gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤ C₁ ^ 2 / (n : ℝ) ^ 2 := by
  let G := Polynomial.degreeLT (ZMod 2) n
  have hGcard : (Fintype.card G : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast Char2Chowla.Part16.card_degreeLT_zmod2 n
  have hlinf : walshLinfty (iterDelta H' (prodMuOnVn h n)) ≤ C₁ / (n : ℝ) := by
    unfold walshLinfty
    refine Finset.sup'_le _ _ (fun γ _ => ?_)
    have hcoeff_eq : walshHat (iterDelta H' (prodMuOnVn h n)) γ =
        walshCoeff (flatShifts h H') n (extendCharFromDegreeLT n γ) := by
      unfold walshHat walshCoeff; rw [hGcard]; congr 1
      refine Finset.sum_bij (fun g _ => ⟨Polynomial.X ^ n + g.1, by
          have hlt : g.1.degree < ((Polynomial.X : (ZMod 2)[X]) ^ n).degree := by
            rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp g.2
          have hnat : g.1.natDegree < n := by
            by_cases h0 : g.1 = 0
            · rw [h0, Polynomial.natDegree_zero]; omega
            · have := Polynomial.mem_degreeLT.mp g.2; rw [Polynomial.degree_eq_natDegree h0] at this
              exact WithBot.coe_lt_coe.mp this
          exact ⟨(Polynomial.monic_X_pow n).add_of_left hlt, by
            rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; exact hnat),
              Polynomial.natDegree_X_pow]⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Subtype.ext (add_left_cancel (congrArg Subtype.val hab)))
        (fun F _ => ⟨⟨F.1 + Polynomial.X ^ n, by
            rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro k hk
            rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
            by_cases hkn : k = n
            · subst hkn; simp [← F.2.2, F.2.1.coeff_natDegree, CharTwo.add_self_eq_zero]
            · rw [ite_eq_right hkn, add_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)]⟩,
          Finset.mem_univ _, Subtype.ext (by
            calc Polynomial.X ^ n + (F.1 + Polynomial.X ^ n) = F.1 + (Polynomial.X ^ n + Polynomial.X ^ n) := by ring
              _ = F.1 := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero])⟩)
        (fun g _ => ?_)
      dsimp only; congr 1
      · unfold walshSign boolPhase Part25b2A.boolPhase; rw [extendChar_eval_monic]
      · unfold iterDelta prodMuOnVn
        rw [Int.cast_prod]
        let e1 : Fin L × Fin (2 ^ r) ≃ Fin (L * 2 ^ r) := finProdFinEquiv
        let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv r
        rw [← Equiv.prod_comp e1, Fintype.prod_prod_type, Finset.prod_comm]
        rw [← Equiv.prod_comp e2]
        refine Finset.prod_congr rfl (fun k _ => ?_)
        rw [Int.cast_prod]; refine Finset.prod_congr rfl (fun i _ => ?_)
        congr 2; simp only [flatShifts, e1, e2, Equiv.symm_apply_apply]
        have hadd : (g + ∑ j : Fin r, if e2 k j then H' j else 0).1 =
            g.1 + ∑ j : Fin r, if e2 k j then (H' j).1 else 0 := by
          rw [AddSubmonoid.coe_add]
          congr 1
          change (Polynomial.degreeLT (ZMod 2) n).subtype (∑ j : Fin r, if e2 k j then H' j else 0) = _
          rw [map_sum]
          exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)
        rw [hadd]; dsimp only [e2]; ring
    rw [hcoeff_eq]; exact hC₁ (extendCharFromDegreeLT n γ)
  have hL2 : (1 / (Fintype.card G : ℝ)) * ∑ g : G, (iterDelta H' (prodMuOnVn h n) g) ^ 2 ≤ 1 := by
    calc _ ≤ (1 / (Fintype.card G : ℝ)) * ∑ _g : G, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ => by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by
              unfold iterDelta
              exact abs_finset_prod_le_one_real Finset.univ _ (fun _ _ => abs_prodMuOnVn_le_one h n _))))
            (by positivity)
      _ = 1 := by simp [hGcard]
  calc gowersNormPow 2 (iterDelta H' (prodMuOnVn h n))
      ≤ (walshLinfty (iterDelta H' (prodMuOnVn h n))) ^ 2 *
          ((1 / (Fintype.card G : ℝ)) * ∑ g : G, (iterDelta H' (prodMuOnVn h n) g) ^ 2) :=
        u2_parseval_linfty_bound (degreeLT_add_self n) _
    _ ≤ (C₁ / (n : ℝ)) ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (walshLinfty_nonneg _) hlinf 2) hL2
        (by positivity) (by positivity)
    _ = C₁ ^ 2 / (n : ℝ) ^ 2 := by ring

/-- **Shifted-product Gowers `U^s` uniformity**: `‖f_h‖_{U^s} ≪_{s, h} n^{-2^{-(s-1)}}`
for ALL `s ≥ 2`, ALL `L ≥ 1`, and ALL injective `h : Fin L → (ZMod 2)[X]`. -/
theorem thm_shifted_prod_gowers_us (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (gowersNormPow s (prodMuOnVn h n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
        C * (n : ℝ) ^ (-((1 : ℝ) / (2 ^ (s - 1) : ℝ))) := by
  set r := s - 2
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lem_uniform_large_shift_walsh_linfty L r hL
  set Hmax : ℕ := Finset.univ.sup (fun i : Fin L => (h i).natDegree)
  set N₀ : ℕ := max (Hmax + 1) 4
  set Kpow : ℝ := (N₀ : ℝ) ^ 2 + ((L * L * 2 ^ r : ℕ) : ℝ) * 4 + C₁ ^ 2
  have hKpos : 0 < Kpow := by positivity
  refine ⟨Kpow ^ ((1 : ℝ) / (2 ^ s : ℝ)), Real.rpow_pos_of_pos hKpos _, fun n hn1 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpow_le : gowersNormPow s (prodMuOnVn h n) ≤ Kpow / (n : ℝ) ^ 2 := by
    by_cases hsmall : n < N₀
    · have htriv : gowersNormPow s (prodMuOnVn h n) ≤ 1 := by
        rw [gowers_inductive_u2_identity s hs]
        calc _ ≤ (1 / (Fintype.card (Polynomial.degreeLT (ZMod 2) n) : ℝ) ^ r) *
                ∑ _H' : Fin r → Polynomial.degreeLT (ZMod 2) n, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H' _ =>
                gowersNormPow_two_le_one (fun g => by
                  unfold iterDelta
                  exact abs_finset_prod_le_one_real Finset.univ _ (fun _ _ => abs_prodMuOnVn_le_one h n _))))
                (by positivity)
          _ = 1 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
              rw [Nat.cast_pow]; field_simp
      refine htriv.trans ?_
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      have hnle : (n : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_of_lt hsmall) 2
      dsimp only [Kpow]; linarith [sq_nonneg C₁, show (0 : ℝ) ≤ ((L * L * 2 ^ r : ℕ) : ℝ) * 4 by positivity]
    · push Not at hsmall
      rw [gowers_inductive_u2_identity s hs]
      let G := Polynomial.degreeLT (ZMod 2) n
      have hGcard : (Fintype.card G : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast Char2Chowla.Part16.card_degreeLT_zmod2 n
      rw [hGcard]
      set Bad := (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShifts h H'))
      set Good := (Finset.univ : Finset (Fin r → G)).filter (fun H' => Function.Injective (flatShifts h H'))
      have hpart : (∑ H' : Fin r → G, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n))) =
          (∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n))) +
          (∑ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n))) := by
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun H' => Function.Injective (flatShifts h H')) _).symm
      rw [hpart, mul_add]
      have hBad_b : (1 / ((2 : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤
          ((L * L * 2 ^ r : ℕ) : ℝ) * 4 / (n : ℝ) ^ 2 := by
        have h1 : (1 / ((2 : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤
            (Bad.card : ℝ) / ((2 : ℝ) ^ n) ^ r := by
          rw [one_div_mul_eq_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc _ ≤ ∑ _H' ∈ Bad, (1 : ℝ) := Finset.sum_le_sum (fun H' _ =>
                gowersNormPow_two_le_one (fun g => by
                  unfold iterDelta
                  exact abs_finset_prod_le_one_real Finset.univ _ (fun _ _ => abs_prodMuOnVn_le_one h n _)))
            _ = (Bad.card : ℝ) := by simp
        have h2 := bad_shift_tuple_density_le (r := r) (n := n) hinj
        have h2n_ge : (n : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
          have hnat : ∀ k : ℕ, k ^ 2 ≤ 4 * 2 ^ k := fun k => by
            induction k with
            | zero => norm_num
            | succ k ih =>
              cases k with
              | zero => norm_num
              | succ m =>
                cases m with
                | zero => norm_num
                | succ l =>
                  cases l with
                  | zero => norm_num
                  | succ t =>
                    have hstep : (t + 4) * (t + 4) ≤ 2 * ((t + 3) * (t + 3)) := by
                      have : 2 * ((t + 3) * (t + 3)) = (t + 4) * (t + 4) + (t * t + 4 * t + 2) := by ring
                      omega
                    calc (t + 1 + 1 + 1 + 1) ^ 2 = (t + 4) * (t + 4) := by ring
                      _ ≤ 2 * ((t + 3) * (t + 3)) := hstep
                      _ = 2 * (t + 1 + 1 + 1) ^ 2 := by ring
                      _ ≤ 2 * (4 * 2 ^ (t + 1 + 1 + 1)) := Nat.mul_le_mul_left 2 ih
                      _ = 4 * 2 ^ (t + 1 + 1 + 1 + 1) := by rw [pow_succ]; ring
          exact_mod_cast hnat n
        have hinv : 1 / (2 : ℝ) ^ n ≤ 4 / (n : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (pow_pos hn_pos 2)]; linarith
        calc _ ≤ ((L * L * 2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ n := h1.trans h2
          _ = ((L * L * 2 ^ r : ℕ) : ℝ) * (1 / (2 : ℝ) ^ n) := by ring
          _ ≤ ((L * L * 2 ^ r : ℕ) : ℝ) * (4 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = ((L * L * 2 ^ r : ℕ) : ℝ) * 4 / (n : ℝ) ^ 2 := by ring
      have hGood_b : (1 / ((2 : ℝ) ^ n) ^ r) * ∑ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤
          C₁ ^ 2 / (n : ℝ) ^ 2 := by
        have hpt : ∀ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤ C₁ ^ 2 / (n : ℝ) ^ 2 := fun H' hH' => by
          have hHinj := (Finset.mem_filter.mp hH').2
          have hdeg_all : ∀ idx : Fin (L * 2 ^ r), (flatShifts h H' idx).natDegree < n := fun idx => by
            dsimp only [flatShifts]; set p := finProdFinEquiv.symm idx
            have hh : (h p.1).natDegree < n := by
              have hle : (h p.1).natDegree ≤ Hmax := Finset.le_sup (f := fun i : Fin L => (h i).natDegree) (Finset.mem_univ p.1)
              have hN0 : Hmax + 1 ≤ N₀ := le_max_left _ _
              omega
            have hsum_mem : (∑ j : Fin r, if (finBoolEquiv r) p.2 j then (H' j).1 else 0) ∈
                Polynomial.degreeLT (ZMod 2) n :=
              Submodule.sum_mem _ (fun j _ => by split_ifs; exact (H' j).2; exact Submodule.zero_mem _)
            have hsum_lt : (∑ j : Fin r, if (finBoolEquiv r) p.2 j then (H' j).1 else 0).natDegree < n := by
              by_cases h0 : (∑ j : Fin r, if (finBoolEquiv r) p.2 j then (H' j).1 else 0) = 0
              · rw [h0, Polynomial.natDegree_zero]; omega
              · have := Polynomial.mem_degreeLT.mp hsum_mem; rw [Polynomial.degree_eq_natDegree h0] at this
                exact WithBot.coe_lt_coe.mp this
            exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt hh hsum_lt)
          exact gowers_u2_iterDelta_good_le H' hHinj hdeg_all hC₁pos hn1 (hC₁ n hn1 (flatShifts h H') hHinj hdeg_all)
        calc _ ≤ (1 / ((2 : ℝ) ^ n) ^ r) * ∑ _H' ∈ Good, (C₁ ^ 2 / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
          _ = ((Good.card : ℝ) / ((2 : ℝ) ^ n) ^ r) * (C₁ ^ 2 / (n : ℝ) ^ 2) := by simp; ring
          _ ≤ 1 * (C₁ ^ 2 / (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_right (by
              rw [div_le_one (by positivity)]
              have hle : Good.card ≤ Fintype.card (Fin r → G) := Finset.card_le_univ _
              rw [Fintype.card_fun, Fintype.card_fin] at hle
              have hleR : (Good.card : ℝ) ≤ (Fintype.card G : ℝ) ^ r := by exact_mod_cast hle
              rwa [hGcard] at hleR) (by positivity)
          _ = C₁ ^ 2 / (n : ℝ) ^ 2 := one_mul _
      calc _ ≤ ((L * L * 2 ^ r : ℕ) : ℝ) * 4 / (n : ℝ) ^ 2 + C₁ ^ 2 / (n : ℝ) ^ 2 := add_le_add hBad_b hGood_b
        _ ≤ Kpow / (n : ℝ) ^ 2 := by
            rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
            dsimp only [Kpow]; linarith [sq_nonneg (N₀ : ℝ)]
  have hgnn : 0 ≤ gowersNormPow s (prodMuOnVn h n) := by
    rw [gowers_inductive_u2_identity s hs]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun H' _ => by
      rw [gowers_u2_eq_sum_walshHat_pow_four (degreeLT_add_self n)]
      exact Finset.sum_nonneg (fun _ _ => by positivity)))
  have hroot := Real.rpow_le_rpow hgnn hpow_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ s : ℝ))
  refine hroot.trans_eq ?_
  rw [div_eq_mul_inv, Real.mul_rpow hKpos.le (by positivity)]
  congr 1
  rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), ← Real.rpow_natCast (n : ℝ) 2,
    ← Real.rpow_mul hn_pos.le]
  congr 1
  have h2s : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ, mul_comm]
  rw [h2s]; push_cast; field_simp

/-- **Theorem (Inductive `U²`-Parseval Lift for Gowers `U^s`)**:
`‖μ‖_{U^s(V_n)} ≪_s n^{-2^{-(s-1)}}` for ALL `s ≥ 2` and ALL `n ≥ 1`. -/
theorem thm_mu_gowers_us_uniformity (s : ℕ) (hs : 2 ≤ s) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n →
      (gowersNormPow s (muOnVn n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
        C * (n : ℝ) ^ (-((1 : ℝ) / (2 ^ (s - 1) : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := thm_shifted_prod_gowers_us s 1 hs le_rfl (fun _ => 0) (fun a b _ => Subsingleton.elim a b)
  refine ⟨C, hCpos, fun n hn => ?_⟩
  have heq : prodMuOnVn (fun _ : Fin 1 => (0 : (ZMod 2)[X])) n = muOnVn n := by
    ext g; simp [prodMuOnVn, muOnVn]
  rw [← heq]; exact hC n hn

end Char2Chowla.Part25d2
