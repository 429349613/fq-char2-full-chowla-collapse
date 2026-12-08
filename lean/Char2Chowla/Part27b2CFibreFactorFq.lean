/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27b2BSelbergAndRegime2Fq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 27b2C: Arbitrary-Shift Multi-Fibre Double-Frobenius CRT Factorization over `K[X]`

Author: nap

For **every** characteristic-2 finite field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = qK K`),
every `L ≥ 1`, and every injective shift tuple `h : Fin L → K[X]`, this module:
1. Groups `h i = u_i² + X v_i²` by distinct fibre shifts `v ∈ fibreShiftsK h` and even-part
   pole shifts `u ∈ uShiftsAtK h v`, defining the monic discriminant `badShiftPolyK h`.
2. Defines the canonical squarefull-part local character `chiSingleHcanK`, proves its periodicity
   under `sqfullPartK M`, and establishes the single-factor and multi-fibre CRT splittings
   (`single_crt_split_of_sign_K`, `multi_fibre_crt_split_K`).
3. Partitions `MonicDegK K m` into `q^(2K - 1)` Frobenius sub-boxes (including the `c⁻¹`-scaled
   form for arbitrary nonzero leading coefficients `c : Kˣ` of `F₁` on even slices).

Every declaration is `≤ 155` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part27b2C

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2B
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Shift Grouping (`fibreShiftsK`, `uShiftsAtK`, `badShiftPolyK`) -/

/-- Distinct odd-part fibre shifts `v = split1K (h i)` for `i : Fin L`. -/
noncomputable def fibreShiftsK {L : ℕ} (h : Fin L → K[X]) : Finset K[X] :=
  Finset.univ.image (fun i => split1K (h i))

/-- Even-part pole shifts `u = split0K (h i)` lying on fibre `v`. -/
noncomputable def uShiftsAtK {L : ℕ} (h : Fin L → K[X]) (v : K[X]) : Finset K[X] :=
  (Finset.univ.filter (fun i => split1K (h i) = v)).image (fun i => split0K (h i))

/-- Maximum degree of `split0K (h i)` and `split1K (h i)` across all `i : Fin L`. -/
noncomputable def shiftMaxDegK {L : ℕ} (h : Fin L → K[X]) : ℕ :=
  Finset.univ.sup (fun i => max (split0K (h i)).natDegree (split1K (h i)).natDegree)

/-- Explicit monicization `C (p.leadingCoeff⁻¹) * p`, avoiding `NormalizationMonoid`
instance diamonds on `K[X]`. -/
private noncomputable def monicizeK (p : K[X]) : K[X] :=
  Polynomial.C p.leadingCoeff⁻¹ * p

omit [Fintype K] [CharP K 2] in
private theorem monicizeK_monic {p : K[X]} (hp : p ≠ 0) : (monicizeK p).Monic := by
  unfold monicizeK Polynomial.Monic
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hp)]

omit [Fintype K] [CharP K 2] in
private theorem dvd_monicizeK (p : K[X]) : p ∣ monicizeK p :=
  ⟨Polynomial.C p.leadingCoeff⁻¹, mul_comm _ _⟩

/-- Monic bad-shift discriminant polynomial: product of monicized nonzero `v₁ + v₂`
(`v₁ ≠ v₂ ∈ fibreShiftsK h`) and monicized nonzero `u₁ + u₂` (`u₁ ≠ u₂ ∈ uShiftsAtK h v`). -/
noncomputable def badShiftPolyK {L : ℕ} (h : Fin L → K[X]) : K[X] :=
  (∏ p ∈ (fibreShiftsK h ×ˢ fibreShiftsK h).filter (fun p => p.1 ≠ p.2), monicizeK (p.1 + p.2)) *
    ∏ v ∈ fibreShiftsK h,
      ∏ p ∈ (uShiftsAtK h v ×ˢ uShiftsAtK h v).filter (fun p => p.1 ≠ p.2), monicizeK (p.1 + p.2)

theorem fibreShiftsK_card_pos {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) :
    1 ≤ (fibreShiftsK h).card := by
  have hmem : split1K (h ⟨0, by omega⟩) ∈ fibreShiftsK h :=
    Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  exact Finset.card_pos.mpr ⟨_, hmem⟩

theorem fibreShiftsK_card_le {L : ℕ} (h : Fin L → K[X]) :
    (fibreShiftsK h).card ≤ L := by
  unfold fibreShiftsK
  simpa using (Finset.card_image_le (f := fun i => split1K (h i)) (s := Finset.univ))

theorem uShiftsAtK_card_pos {L : ℕ} {h : Fin L → K[X]} {v : K[X]}
    (hv : v ∈ fibreShiftsK h) : 1 ≤ (uShiftsAtK h v).card := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
  exact Finset.card_pos.mpr ⟨split0K (h i),
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩⟩

theorem uShiftsAtK_card_le {L : ℕ} (h : Fin L → K[X]) (v : K[X]) :
    (uShiftsAtK h v).card ≤ L := by
  calc (uShiftsAtK h v).card
      ≤ (Finset.univ.filter (fun i : Fin L => split1K (h i) = v)).card := Finset.card_image_le
    _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = L := by simp

theorem splitK_deg_le_shiftMaxDegK {L : ℕ} (h : Fin L → K[X]) (i : Fin L) :
    (split0K (h i)).natDegree ≤ shiftMaxDegK h ∧
    (split1K (h i)).natDegree ≤ shiftMaxDegK h := by
  have hle : max (split0K (h i)).natDegree (split1K (h i)).natDegree ≤ shiftMaxDegK h :=
    Finset.le_sup (f := fun j => max (split0K (h j)).natDegree (split1K (h j)).natDegree)
      (Finset.mem_univ i)
  exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩

theorem badShiftPolyK_monic {L : ℕ} (h : Fin L → K[X]) : (badShiftPolyK h).Monic := by
  unfold badShiftPolyK
  refine (Polynomial.monic_prod_of_monic _ _ (fun p hp => ?_)).mul
    (Polynomial.monic_prod_of_monic _ _ (fun v _ =>
      Polynomial.monic_prod_of_monic _ _ (fun p hp => ?_)))
  · exact monicizeK_monic (fun h0 =>
      (Finset.mem_filter.mp hp).2 ((add_eq_zero_iff_eq_polyK).mp h0))
  · exact monicizeK_monic (fun h0 =>
      (Finset.mem_filter.mp hp).2 ((add_eq_zero_iff_eq_polyK).mp h0))

theorem badShiftPolyK_ne_zero {L : ℕ} (h : Fin L → K[X]) : badShiftPolyK h ≠ 0 :=
  (badShiftPolyK_monic h).ne_zero

theorem dvd_badShiftPolyK_of_ne_fibre {L : ℕ} {h : Fin L → K[X]} {v₁ v₂ : K[X]}
    (hv₁ : v₁ ∈ fibreShiftsK h) (hv₂ : v₂ ∈ fibreShiftsK h) (hne : v₁ ≠ v₂) :
    v₁ + v₂ ∣ badShiftPolyK h := by
  unfold badShiftPolyK
  refine dvd_mul_of_dvd_left (dvd_trans (dvd_monicizeK (v₁ + v₂)) ?_) _
  refine Finset.dvd_prod_of_mem (fun p : K[X] × K[X] => monicizeK (p.1 + p.2)) (a := (v₁, v₂)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv₁, hv₂⟩, hne⟩

theorem dvd_badShiftPolyK_of_ne_uShift {L : ℕ} {h : Fin L → K[X]} {v u₁ u₂ : K[X]}
    (hv : v ∈ fibreShiftsK h) (hu₁ : u₁ ∈ uShiftsAtK h v) (hu₂ : u₂ ∈ uShiftsAtK h v)
    (hne : u₁ ≠ u₂) : u₁ + u₂ ∣ badShiftPolyK h := by
  unfold badShiftPolyK
  refine dvd_mul_of_dvd_right (dvd_trans (dvd_trans (dvd_monicizeK (u₁ + u₂)) ?_)
    (Finset.dvd_prod_of_mem (fun w =>
      ∏ p ∈ (uShiftsAtK h w ×ˢ uShiftsAtK h w).filter (fun p => p.1 ≠ p.2), monicizeK (p.1 + p.2))
      hv)) _
  refine Finset.dvd_prod_of_mem (fun p : K[X] × K[X] => monicizeK (p.1 + p.2)) (a := (u₁, u₂)) ?_
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu₁, hu₂⟩, hne⟩

/-- Grouping the `L`-fold Möbius product by distinct fibre shifts `v ∈ fibreShiftsK h`. -/
theorem prod_muK_eq_prod_fibres {L : ℕ} {h : Fin L → K[X]}
    (hinj : Function.Injective h) (F₀ F₁ : K[X]) :
    (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) =
      ∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v,
        muK ((F₀ + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin L)), split1K (h i) ∈ fibreShiftsK h :=
    fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps]
  refine Finset.prod_congr rfl (fun v _ => ?_)
  unfold uShiftsAtK
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl (fun i hi => ?_)
    have hv : split1K (h i) = v := (Finset.mem_filter.mp hi).2
    congr 1
    rw [← hv, CharTwo.add_sq, CharTwo.add_sq]
    have hsp := (frobenius_split_exists_K (h i)).symm
    calc F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h i
        = F₀ ^ 2 + Polynomial.X * F₁ ^ 2 +
            (split0K (h i) ^ 2 + Polynomial.X * split1K (h i) ^ 2) := by conv_lhs => rw [← hsp]
      _ = _ := by ring
  · intro i hi j hj heq
    dsimp only at heq
    have hv1 : split1K (h i) = v := (Finset.mem_filter.mp hi).2
    have hv2 : split1K (h j) = v := (Finset.mem_filter.mp hj).2
    apply hinj
    rw [frobenius_split_exists_K (h i), frobenius_split_exists_K (h j), heq, hv1, hv2]

/-! ## §2. Squarefull-Part Local Character `chiSingleHcanK` & Single-Factor CRT Split -/

/-- Squarefull-part sum of local CRT components of `phiDFK M F₀ W`. -/
noncomputable def phiHK (M F₀ W : K[X]) : K :=
  ∑ P ∈ (irredSuppK M).filter (fun P => 2 ≤ multK M P), phiPK M F₀ W P

/-- Canonical inverse of `G` modulo `H²` when `IsCoprime G H`. -/
noncomputable def invHsqK (H G : K[X]) : K[X] :=
  bezoutCofK G (H ^ 2)

omit [Fintype K] [CharP K 2] in
theorem invHsqK_spec {H G : K[X]} (hcop : IsCoprime G H) :
    H ^ 2 ∣ G * invHsqK H G - 1 :=
  bezoutCofK_spec (hcop.pow_right (n := 2))

private theorem phiHK_congr {M G₁ G₂ W₁ W₂ : K[X]}
    (hG : (sqfullPartK M) ^ 2 ∣ G₁ - G₂) (hW : (sqfullPartK M) ^ 2 ∣ W₁ - W₂) :
    phiHK M G₁ W₁ = phiHK M G₂ W₂ := by
  set H := sqfullPartK M
  have hdvd_der : H ^ 2 ∣ G₁.derivative - G₂.derivative := by
    obtain ⟨Q, hQ⟩ := hG
    have h1 : (G₁ - G₂).derivative = H ^ 2 * Q.derivative := by
      rw [hQ, Polynomial.derivative_mul, sq H, Polynomial.derivative_mul, mul_comm H.derivative H,
        add_self_polyK, zero_mul, zero_add]
    rw [Polynomial.derivative_sub] at h1
    exact ⟨Q.derivative, h1⟩
  have hS1 : H ^ 2 ∣ (split1K G₁) ^ 2 - (split1K G₂) ^ 2 := by
    rwa [← derivative_eq_split1K_sq G₁, ← derivative_eq_split1K_sq G₂]
  have hS2 : H ^ 2 ∣ (split1K G₁) ^ 4 - (split1K G₂) ^ 4 := by
    have heq : (split1K G₁) ^ 4 - (split1K G₂) ^ 4 =
        ((split1K G₁) ^ 2 - (split1K G₂) ^ 2) * ((split1K G₁) ^ 2 + (split1K G₂) ^ 2) := by ring
    rw [heq]; exact dvd_mul_of_dvd_left hS1 _
  have hW2 : H ^ 2 ∣ W₁ ^ 2 - W₂ ^ 2 := by
    have heq : W₁ ^ 2 - W₂ ^ 2 = (W₁ - W₂) * (W₁ + W₂) := by ring
    rw [heq]; exact dvd_mul_of_dvd_left hW _
  have hmul_sub : ∀ a₁ a₂ b₁ b₂ : K[X], H ^ 2 ∣ a₁ - a₂ → H ^ 2 ∣ b₁ - b₂ →
      H ^ 2 ∣ a₁ * b₁ - a₂ * b₂ := fun a₁ a₂ b₁ b₂ ha hb => by
    rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  have hN1 : H ^ 2 ∣ numDF1K M G₁ W₁ - numDF1K M G₂ W₂ := by
    unfold numDF1K
    refine hmul_sub _ _ _ _ (hmul_sub _ _ _ _ (by
      rw [← mul_sub]; exact dvd_mul_of_dvd_right hS1 _) (by
      rw [show (split1K G₁ ^ 4 + Polynomial.X * split1K M ^ 4) -
          (split1K G₂ ^ 4 + Polynomial.X * split1K M ^ 4) = split1K G₁ ^ 4 - split1K G₂ ^ 4 by ring]
      exact hS2)) hW
  have hN2 : H ^ 2 ∣ numDF2K M G₁ W₁ - numDF2K M G₂ W₂ := by
    unfold numDF2K
    rw [show (Polynomial.X ^ 2 * split1K M ^ 2 * (split1K G₁ ^ 4 + Polynomial.X * split1K M ^ 4) * W₁ ^ 2 +
          Polynomial.X * split1K M ^ 2 * split1K G₁ ^ 2 * W₁) -
        (Polynomial.X ^ 2 * split1K M ^ 2 * (split1K G₂ ^ 4 + Polynomial.X * split1K M ^ 4) * W₂ ^ 2 +
          Polynomial.X * split1K M ^ 2 * split1K G₂ ^ 2 * W₂) =
        (Polynomial.X ^ 2 * split1K M ^ 2 * ((split1K G₁ ^ 4 + Polynomial.X * split1K M ^ 4) * W₁ ^ 2 -
          (split1K G₂ ^ 4 + Polynomial.X * split1K M ^ 4) * W₂ ^ 2)) +
        (Polynomial.X * split1K M ^ 2 * (split1K G₁ ^ 2 * W₁ - split1K G₂ ^ 2 * W₂)) by ring]
    refine dvd_add (dvd_mul_of_dvd_right (hmul_sub _ _ _ _ (by
      rw [show (split1K G₁ ^ 4 + Polynomial.X * split1K M ^ 4) -
          (split1K G₂ ^ 4 + Polynomial.X * split1K M ^ 4) = split1K G₁ ^ 4 - split1K G₂ ^ 4 by ring]
      exact hS2) hW2) _) (dvd_mul_of_dvd_right (hmul_sub _ _ _ _ hS1 hW) _)
  unfold phiHK
  refine Finset.sum_congr rfl (fun P hP => ?_)
  have hPdvdH : P ^ multK M P ∣ H := Finset.dvd_prod_of_mem _ hP
  have hP1 : crtFactor1K M P ∣ H ^ 2 := by
    unfold crtFactor1K; rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hPdvdH 2
  have hP2 : crtFactor2K M P ∣ H ^ 2 := dvd_trans hPdvdH ⟨H, sq H⟩
  unfold phiPK
  refine congrArg₂ (· + ·) ?_ ?_
  · exact resInfK_eq_of_dvd_sub (dvd_trans hP1 (by rw [← sub_mul]; exact dvd_mul_of_dvd_left hN1 _))
  · exact resInfK_eq_of_dvd_sub (dvd_trans hP2 (by rw [← sub_mul]; exact dvd_mul_of_dvd_left hN2 _))

/-- Canonical squarefull-part local character for a single factor `(M, u)` on `x = (a, b)`. -/
noncomputable def chiSingleHcanK (M u : K[X]) (x : K[X] × K[X]) : ℤ :=
  let H := sqfullPartK M
  let G := frobNormMapK x + u
  if IsCoprime G H then Char2Chowla.Part1.signZ2 (trK (phiHK M G (invHsqK H G))) else 0

theorem abs_chiSingleHcanK_le_one (M u : K[X]) (x : K[X] × K[X]) :
    |chiSingleHcanK M u x| ≤ 1 := by
  unfold chiSingleHcanK; dsimp only; split_ifs
  · rw [abs_signZ2_K]
  · simp

omit [Fintype K] [CharP K 2] in
private theorem isCoprime_of_dvd_sub_K {A B H : K[X]} (hdvd : H ∣ A - B) :
    IsCoprime A H ↔ IsCoprime B H := by
  obtain ⟨k, hk⟩ := hdvd
  constructor
  · rintro ⟨u, v, huv⟩
    exact ⟨u, v + u * k, by linear_combination huv - u * hk⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨u, v - u * k, by linear_combination huv + u * hk⟩

/-- `chiSingleHcanK M u` is periodic under any shift `δ` divisible by `sqfullPartK M` in BOTH coordinates. -/
theorem chiSingleHcanK_periodic {M u R : K[X]} (hHR : sqfullPartK M ∣ R)
    (x δ : K[X] × K[X]) (h1 : R ∣ δ.1) (h2 : R ∣ δ.2) :
    chiSingleHcanK M u (x + δ) = chiSingleHcanK M u x := by
  set H := sqfullPartK M
  have hH1 : H ∣ δ.1 := dvd_trans hHR h1
  have hH2 : H ∣ δ.2 := dvd_trans hHR h2
  have hHsq : H ^ 2 ∣ (frobNormMapK (x + δ) + u) - (frobNormMapK x + u) := by
    rw [frobNormMapK_add]
    have heq : frobNormMapK x + frobNormMapK δ + u - (frobNormMapK x + u) =
        δ.1 ^ 2 + Polynomial.X * δ.2 ^ 2 := by unfold frobNormMapK; ring
    rw [heq]; exact dvd_add (pow_dvd_pow_of_dvd hH1 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hH2 2) _)
  have hcop_iff : IsCoprime (frobNormMapK (x + δ) + u) H ↔ IsCoprime (frobNormMapK x + u) H :=
    isCoprime_of_dvd_sub_K (dvd_trans ⟨H, sq H⟩ hHsq)
  unfold chiSingleHcanK; dsimp only
  by_cases hc : IsCoprime (frobNormMapK x + u) H
  · have hc' : IsCoprime (frobNormMapK (x + δ) + u) H := hcop_iff.mpr hc
    rw [ite_eq_left hc', ite_eq_left hc]
    have hWdiff : H ^ 2 ∣ invHsqK H (frobNormMapK (x + δ) + u) - invHsqK H (frobNormMapK x + u) := by
      refine (hc.pow_right (n := 2)).symm.dvd_of_dvd_mul_left ?_
      have heq : (frobNormMapK x + u) *
          (invHsqK H (frobNormMapK (x + δ) + u) - invHsqK H (frobNormMapK x + u)) =
          ((frobNormMapK (x + δ) + u) * invHsqK H (frobNormMapK (x + δ) + u) - 1) -
          ((frobNormMapK x + u) * invHsqK H (frobNormMapK x + u) - 1) -
          ((frobNormMapK (x + δ) + u) - (frobNormMapK x + u)) *
            invHsqK H (frobNormMapK (x + δ) + u) := by ring
      rw [heq]
      exact dvd_sub (dvd_sub (invHsqK_spec hc') (invHsqK_spec hc)) (dvd_mul_of_dvd_left hHsq _)
    exact congrArg (fun a => Char2Chowla.Part1.signZ2 (trK a)) (phiHK_congr hHsq hWdiff)
  · rw [ite_eq_right (fun h => hc (hcop_iff.mp h)), ite_eq_right hc]

/-- Merging singleton-pole `chiMultiPK M {u} P` across nonempty `u ∈ U` gives `chiMultiPK M U P`. -/
theorem prod_chiMultiPK_singleton (M : K[X]) {U : Finset K[X]} (hU : U.Nonempty)
    (P : K[X]) (x : K[X] × K[X]) :
    (∏ u ∈ U, chiMultiPK M {u} P x) = chiMultiPK M U P x := by
  unfold chiMultiPK
  split_ifs with hIrr
  · let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    unfold chiMultiPKaux
    by_cases hp : poleCoordK P x ∈ poleSetK P U
    · rw [ite_eq_left hp]
      obtain ⟨u, huU, hueq⟩ := Finset.mem_image.mp hp
      refine Finset.prod_eq_zero huU ?_
      rw [ite_eq_left (by simp [poleSetK, hueq])]
    · rw [ite_eq_right hp]
      have hne : ∀ u ∈ U, poleCoordK P x ∉ poleSetK P {u} := fun u hu hmem => by
        have hmem' : poleCoordK P x = etaLocalK P u := by simpa [poleSetK] using hmem
        exact hp (Finset.mem_image.mpr ⟨u, hu, hmem'.symm⟩)
      rw [Finset.prod_congr rfl (fun u hu => by rw [ite_eq_right (hne u hu), Finset.sum_singleton]),
        prod_signZ2_K]
  · obtain ⟨u₀, hu₀⟩ := hU
    exact Finset.prod_eq_zero hu₀ rfl

omit [Fintype K] [CharP K 2] in
private theorem exists_mem_irredSuppK_sqfreePartK_dvd {M G : K[X]} (hMm : M.Monic)
    (hcopH : IsCoprime G (sqfullPartK M)) (hncop : ¬ IsCoprime G M) :
    ∃ P, Irreducible P ∧ P ∈ irredSuppK (sqfreePartK M) ∧ P ∣ G := by
  have hncopS : ¬ IsCoprime G (sqfreePartK M) := fun hc =>
    hncop (by rw [monic_eq_sqfreePartK_mul_sqfullPartK hMm]; exact hc.mul_right hcopH)
  by_contra hall; push Not at hall
  apply hncopS
  unfold sqfreePartK
  refine IsCoprime.prod_right (fun P hP => ?_)
  have hPm := (Finset.mem_filter.mp hP).1
  have hIrr := irreducible_of_mem_irredSuppK hPm
  have hPsq : P ∈ irredSuppK (sqfreePartK M) := mem_irredSuppK_sqfreePartK.mpr (Finset.mem_filter.mp hP)
  exact (hIrr.coprime_iff_not_dvd.mpr (hall P hIrr hPsq)).symm

/-- Single-factor canonical CRT split on the coprime/non-coprime locus over `K[X]`. -/
theorem single_crt_split_of_sign_K {M u : K[X]} (hMm : M.Monic)
    (x : K[X] × K[X]) (ε : ℤ)
    (hcop_eq : ∀ W : K[X], IsCoprime (frobNormMapK x + u) M → M ^ 2 ∣ (frobNormMapK x + u) * W - 1 →
      muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * M ^ 2) =
        ε * Char2Chowla.Part1.signZ2 (trK (phiDFK M (frobNormMapK x + u) W))) :
    muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * M ^ 2) =
      ε * chiSingleHcanK M u x *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {u} P x := by
  set G := frobNormMapK x + u
  set H := sqfullPartK M
  have hMsplit := monic_eq_sqfreePartK_mul_sqfullPartK hMm
  by_cases hcop : IsCoprime G M
  · set W := bezoutCofK G (M ^ 2)
    have hW : M ^ 2 ∣ G * W - 1 := bezoutCofK_spec (hcop.pow_right (n := 2))
    rw [hcop_eq W hcop hW]
    have hcopH : IsCoprime G H := by
      obtain ⟨a, b, hab⟩ := hcop
      exact ⟨a, b * sqfreePartK M, by rw [hMsplit] at hab; linear_combination hab⟩
    have hHsq : H ^ 2 ∣ M ^ 2 := ⟨(sqfreePartK M) ^ 2, by
      have hsq := congrArg (· ^ 2) hMsplit
      rw [mul_pow, mul_comm] at hsq; exact hsq⟩
    have hHval : chiSingleHcanK M u x = Char2Chowla.Part1.signZ2 (trK (phiHK M G W)) := by
      unfold chiSingleHcanK; dsimp only; rw [ite_eq_left hcopH]
      have hWdiff : H ^ 2 ∣ invHsqK H G - W :=
        (hcopH.pow_right (n := 2)).symm.dvd_of_dvd_mul_left (by
          rw [show G * (invHsqK H G - W) = (G * invHsqK H G - 1) - (G * W - 1) by ring]
          exact dvd_sub (invHsqK_spec hcopH) (dvd_trans hHsq hW))
      rw [phiHK_congr (by rw [sub_self]; exact dvd_zero _) hWdiff]
    have hPval : ∀ P ∈ irredSuppK (sqfreePartK M),
        chiMultiPK M {u} P x = Char2Chowla.Part1.signZ2 (trK (phiPK M G W P)) := by
      intro P hPmem
      have hIrrP := irreducible_of_mem_irredSuppK hPmem
      have hPmon := monic_of_mem_irredSuppK hPmem
      have hPrime := prime_of_mem_irredSuppK hPmem
      have hP1 : P ∣ M := (dvd_iff_multK_pos hPmon hPrime hMm.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hPmem).1)
      have hnd : ¬ (P ∣ G) := fun ⟨s, hs⟩ => by
        obtain ⟨a, b, hab⟩ := hcop; obtain ⟨t, ht⟩ := hP1
        exact hPrime.not_dvd_one ⟨a * s + b * t, by rw [hs, ht] at hab; linear_combination -hab⟩
      let _ : Fact (Irreducible P) := ⟨hIrrP⟩
      let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      have hnotpole : poleCoordK P x ∉ poleSetK P {u} := by
        simp only [poleSetK, Finset.image_singleton, Finset.mem_singleton]
        intro heq
        have h0 : poleCoordK P (x + splitPairK u) = 0 := by
          rw [poleCoordK_add, heq]; exact CharTwo.add_self_eq_zero _
        have hdvd := (poleCoordK_eq_zero_iff P _).mp h0
        rw [frobNormMapK_add, frobNormMapK_splitPairK] at hdvd; exact hnd hdvd
      unfold chiMultiPK; rw [dite_eq_left hIrrP]; unfold chiMultiPKaux
      rw [ite_eq_right hnotpole, Finset.sum_singleton]
      have hspG : split0K G = x.1 + split0K u ∧ split1K G = x.2 + split1K u := by
        have h1 : (split0K G) ^ 2 + Polynomial.X * (split1K G) ^ 2 =
            (x.1 + split0K u) ^ 2 + Polynomial.X * (x.2 + split1K u) ^ 2 := by
          rw [← frobenius_split_exists_K G, CharTwo.add_sq, CharTwo.add_sq]
          dsimp only [G]; unfold frobNormMapK
          conv_lhs => rw [frobenius_split_exists_K u]
          ring
        exact frobenius_split_unique_K h1
      rw [trK_phiPK_eq_localPhiSimpleK hMm hPmem hPmon hW, hspG.1, hspG.2]
    have hsplit_sum : phiDFK M G W = phiHK M G W + ∑ P ∈ irredSuppK (sqfreePartK M), phiPK M G W P := by
      rw [phiDFK_crt_split hMm]
      have hpart : irredSuppK M =
          (irredSuppK M).filter (fun P => 2 ≤ multK M P) ∪ irredSuppK (sqfreePartK M) := by
        ext P; simp only [Finset.mem_union, Finset.mem_filter, mem_irredSuppK_sqfreePartK]
        constructor
        · intro hP; have hp := multK_pos_of_mem_irredSuppK hP
          by_cases h1 : multK M P = 1
          · exact Or.inr ⟨hP, h1⟩
          · exact Or.inl ⟨hP, by omega⟩
        · rintro (⟨hP, _⟩ | ⟨hP, _⟩) <;> exact hP
      have hdisj : Disjoint ((irredSuppK M).filter (fun P => 2 ≤ multK M P)) (irredSuppK (sqfreePartK M)) := by
        rw [Finset.disjoint_left]; intro P h1 h2
        have a := (Finset.mem_filter.mp h1).2; have b := (mem_irredSuppK_sqfreePartK.mp h2).2; omega
      rw [hpart, Finset.sum_union hdisj]; rfl
    rw [hHval, Finset.prod_congr rfl hPval, prod_signZ2_K, mul_assoc, ← Char2Chowla.Part1.signZ2_add,
      ← map_sum, ← map_add, ← hsplit_sum]
  · have hnsf : ¬ Squarefree (G ^ 2 + Polynomial.X * M ^ 2) := fun hsf =>
      hcop ((frobenius_split_squarefree_iff_isCoprime_K G M).mp hsf)
    rw [show muK (G ^ 2 + Polynomial.X * M ^ 2) = 0 by unfold muK; rw [ite_eq_right hnsf]]
    symm
    by_cases hcopH : IsCoprime G H
    · obtain ⟨P, hIrrP, hPmem, hdvd⟩ := exists_mem_irredSuppK_sqfreePartK_dvd hMm hcopH hcop
      have hchi0 : chiMultiPK M {u} P x = 0 := by
        unfold chiMultiPK; rw [dite_eq_left hIrrP]; unfold chiMultiPKaux
        let _ : Fact (Irreducible P) := ⟨hIrrP⟩
        let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
        let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
        have hpc : poleCoordK P x = etaLocalK P u := by
          have h0 : poleCoordK P (x + splitPairK u) = 0 :=
            (poleCoordK_eq_zero_iff P _).mpr (by rw [frobNormMapK_add, frobNormMapK_splitPairK]; exact hdvd)
          rw [poleCoordK_add] at h0
          exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp h0
        rw [ite_eq_left (by simp only [poleSetK, Finset.image_singleton, Finset.mem_singleton]; exact hpc)]
      rw [Finset.prod_eq_zero hPmem hchi0, mul_zero]
    · unfold chiSingleHcanK; dsimp only; rw [ite_eq_right hcopH, mul_zero, zero_mul]

/-! ## §3. Multi-Fibre CRT Factorization over `K[X]` -/

omit [Fintype K] [CharP K 2] in
private theorem list_prod_monic_of_forall_K {Bs : List K[X]}
    (hBs_mon : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih =>
    exact (hBs_mon B List.mem_cons_self).mul (ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)))

omit [Fintype K] [CharP K 2] in
private theorem list_prod_isCoprime_of_forall_K {Bs : List K[X]} {M : K[X]}
    (hBsM : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih =>
    exact (hBsM B List.mem_cons_self).mul_left (ih (fun Q hQ => hBsM Q (List.mem_cons_of_mem B hQ)))

private theorem chiProdK_mul (Mof : K[X] → K[X]) (Uof : K[X] → Finset K[X]) {A B : K[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK Mof Uof (A * B) x = chiProdK Mof Uof A x * chiProdK Mof Uof B x := by
  unfold chiProdK
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSuppK hPA; have hPm := monic_of_mem_irredSuppK hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPr hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos hPm hPr hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (mul_ne_zero hA hB),
      mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨hPm, hPirr, h1⟩
      · exact Or.inr ⟨hPm, hPirr, h2⟩
    · rintro (⟨hPm, hPirr, h1⟩ | ⟨hPm, hPirr, h2⟩)
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

private theorem abs_finset_prod_le_one_int_K {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

private theorem chiProdK_list_prod (Mof : K[X] → K[X]) (Uof : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK Mof Uof Bs.prod x = (Bs.map (fun B => chiProdK Mof Uof B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK]
    have h1 : irredSuppK (1 : K[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_of_forall_K (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_of_forall_K (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_mul Mof Uof hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

private theorem multi_fibre_nonR_prod_eq_K {L : ℕ} {h : Fin L → K[X]}
    {F₁ R Qstar : K[X]} {Bs : List K[X]}
    (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    (hbadR : badShiftPolyK h ∣ R)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hQmon : Qstar.Monic)
    (hBs_pw : Bs.Pairwise IsCoprime) (hBsR : ∀ B ∈ Bs, IsCoprime B R)
    (hQR : IsCoprime Qstar R) (hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar)
    (hcover : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (F₁ + v)),
      P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar)
    (hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
      ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v)))
    (x : K[X] × K[X]) :
    let vOf : K[X] → K[X] := fun P =>
      if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))
      then Classical.choose hex else 0
    let Mof : K[X] → K[X] := fun P => F₁ + vOf P
    let Uof : K[X] → Finset K[X] := fun P => uShiftsAtK h (vOf P)
    (∏ v ∈ fibreShiftsK h,
      ∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiPK (F₁ + v) (uShiftsAtK h v) P x) =
      (Bs.map (fun B => chiProdK Mof Uof B x)).prod * chiProdK Mof Uof Qstar x := by
  intro vOf Mof Uof
  have hBpm := list_prod_monic_of_forall_K hBs_mon
  have hcop_all : IsCoprime (Bs.prod * Qstar) R := (list_prod_isCoprime_of_forall_K hBsR).mul_left hQR
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPolyK h) → ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h,
      P ∣ F₁ + v₁ → P ∣ F₁ + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁ + v₁) + (F₁ + v₂) := by
      calc v₁ + v₂ = (F₁ + F₁) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
        _ = (F₁ + v₁) + (F₁ + v₂) := by ring
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hne))
  have hdisj : ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h, v₁ ≠ v₂ →
      Disjoint ((irredSuppK (sqfreePartK (F₁ + v₁))).filter (fun P => ¬ (P ∣ R)))
               ((irredSuppK (sqfreePartK (F₁ + v₂))).filter (fun P => ¬ (P ∣ R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hPpr := prime_of_mem_irredSuppK (Finset.mem_filter.mp h1).1
    have hPmon := monic_of_mem_irredSuppK (Finset.mem_filter.mp h1).1
    have hd1 : P ∣ F₁ + v₁ := (dvd_iff_multK_pos hPmon hPpr (hM_pos v₁ hv₁).1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h1).1).1)
    have hd2 : P ∣ F₁ + v₂ := (dvd_iff_multK_pos hPmon hPpr (hM_pos v₂ hv₂).1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h2).1).1)
    exact hne (hv_uniq P (fun hdb => (Finset.mem_filter.mp h1).2 (dvd_trans hdb hbadR)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShiftsK h).biUnion (fun v =>
      (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => ¬ (P ∣ R))) =
      irredSuppK (Bs.prod * Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hdvd : P ∣ Bs.prod * Qstar := by
        rcases hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact (mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
    · intro hP
      obtain ⟨v, hv, hPmem⟩ := hsub P hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShiftsK h, ∀ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter
      (fun P => ¬ (P ∣ R)), vOf P = v := by
    intro v hv P hP
    have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + w)) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    have hveq : vOf P = Classical.choose hex := by dsimp only [vOf]; rw [dite_eq_left hex]
    rw [hveq]
    have hPpr := prime_of_mem_irredSuppK hm.1; have hPmon := monic_of_mem_irredSuppK hm.1
    exact hv_uniq P (fun hdb => hm.2 (dvd_trans hdb hbadR)) (Classical.choose hex) hspec.1 v hv
      ((dvd_iff_multK_pos hPmon hPpr (hM_pos _ hspec.1).1.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hspec.2).1))
      ((dvd_iff_multK_pos hPmon hPpr (hM_pos v hv).1.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hm.1).1))
  have h1 : (∏ v ∈ fibreShiftsK h,
      ∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiPK (F₁ + v) (uShiftsAtK h v) P x) = chiProdK Mof Uof (Bs.prod * Qstar) x := by
    unfold chiProdK
    rw [← hunion, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
      dsimp only [Mof, Uof]; rw [hv_eq v hv P hP]))
  rw [h1, chiProdK_mul Mof Uof hBpm.ne_zero hQmon.ne_zero (list_prod_isCoprime_of_forall_K hBsQ),
    chiProdK_list_prod Mof Uof x hBs_mon hBs_pw]

private noncomputable def multiFibreRK {L : ℕ} (h : Fin L → K[X]) (F₁ R : K[X])
    (x : K[X] × K[X]) : ℤ :=
  ∏ v ∈ fibreShiftsK h,
    (∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁ + v) u x) *
    (∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P ∣ R),
      chiMultiPK (F₁ + v) (uShiftsAtK h v) P x)

private theorem abs_multiFibreRK_le_one {L : ℕ} (h : Fin L → K[X]) (F₁ R : K[X])
    (x : K[X] × K[X]) : |multiFibreRK h F₁ R x| ≤ 1 := by
  unfold multiFibreRK
  refine abs_finset_prod_le_one_int_K (fibreShiftsK h) _ (fun v _ => ?_)
  rw [abs_mul]
  set SR := (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P ∣ R)
  have h1 := abs_finset_prod_le_one_int_K (uShiftsAtK h v) (fun u => chiSingleHcanK (F₁ + v) u x)
    (fun u _ => abs_chiSingleHcanK_le_one _ _ _)
  have h2 := abs_finset_prod_le_one_int_K SR (fun P => chiMultiPK (F₁ + v) (uShiftsAtK h v) P x)
    (fun P _ => abs_chiMultiPK_le_one _ _ _ _)
  nlinarith [abs_nonneg (∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁ + v) u x),
    abs_nonneg (∏ P ∈ SR, chiMultiPK (F₁ + v) (uShiftsAtK h v) P x)]

omit [Fintype K] [CharP K 2] in
private theorem modByMonic_eq_of_dvd_sub_K {P a b : K[X]} (hPm : P.Monic) (hdvd : P ∣ a - b) :
    a %ₘ P = b %ₘ P := by
  have h1 := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr hdvd
  rw [Polynomial.sub_modByMonic, sub_eq_zero] at h1
  exact h1

private theorem multiFibreRK_periodic {L : ℕ} {h : Fin L → K[X]} {F₁ R : K[X]}
    (hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v) ∣ R)
    (x δ : K[X] × K[X]) (h1 : R ∣ δ.1) (h2 : R ∣ δ.2) :
    multiFibreRK h F₁ R (x + δ) = multiFibreRK h F₁ R x := by
  have hsub1 : (x + δ).1 - x.1 = δ.1 := add_sub_cancel_left x.1 δ.1
  have hsub2 : (x + δ).2 - x.2 = δ.2 := add_sub_cancel_left x.2 δ.2
  unfold multiFibreRK; refine Finset.prod_congr rfl (fun v hv => congrArg₂ (· * ·) ?_ ?_)
  · exact Finset.prod_congr rfl (fun u _ => chiSingleHcanK_periodic (hsqfR v hv) x δ h1 h2)
  · refine Finset.prod_congr rfl (fun P hP => ?_)
    have hPR := (Finset.mem_filter.mp hP).2
    have hPmon := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    rw [chiMultiPK_modByMonic _ _ hPmon, chiMultiPK_modByMonic _ _ hPmon x]
    exact congrArg (chiMultiPK (F₁ + v) (uShiftsAtK h v) P) (Prod.ext
      (modByMonic_eq_of_dvd_sub_K hPmon (hsub1.symm ▸ dvd_trans hPR h1))
      (modByMonic_eq_of_dvd_sub_K hPmon (hsub2.symm ▸ dvd_trans hPR h2)))

/-- **Multi-fibre CRT factorization over `K[X]`**: splits `∏ i, muK ((F₀ + u_i)² + X (F₁ + v_i)²)`
into `ε * fR x * (∏ B ∈ Bs, chiProdK Mof Uof B x) * chiProdK Mof Uof Qstar x` for any admissible
coprime partition `(R, Bs, Qstar)` of the fibre moduli. -/
theorem multi_fibre_crt_split_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {F₁ : K[X]} (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {Sbox : Finset (K[X] × K[X])}
    (εof : K[X] → K[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ Sbox, ∀ v ∈ fibreShiftsK h, ∀ u ∈ uShiftsAtK h v,
      muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcanK (F₁ + v) u x *
          ∏ P ∈ irredSuppK (sqfreePartK (F₁ + v)), chiMultiPK (F₁ + v) {u} P x)
    {R Qstar : K[X]} {Bs : List K[X]}
    (hbadR : badShiftPolyK h ∣ R)
    (hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (F₁ + v) ∣ R)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hQmon : Qstar.Monic)
    (hBs_pw : Bs.Pairwise IsCoprime) (hBsR : ∀ B ∈ Bs, IsCoprime B R)
    (hQR : IsCoprime Qstar R) (hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar)
    (hcover : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (F₁ + v)),
      P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar)
    (hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
      ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))) :
    let vOf : K[X] → K[X] := fun P =>
      if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))
      then Classical.choose hex else 0
    let Mof : K[X] → K[X] := fun P => F₁ + vOf P
    let Uof : K[X] → Finset K[X] := fun P => uShiftsAtK h (vOf P)
    ∃ (ε : ℤ) (fR : (K[X] × K[X]) → ℤ),
      |ε| = 1 ∧ (∀ x, |fR x| ≤ 1) ∧
      (∀ x δ, R ∣ δ.1 → R ∣ δ.2 → fR (x + δ) = fR x) ∧
      (∀ P ∈ irredSuppK (Bs.prod * Qstar),
        P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ 1 ≤ (Uof P).card ∧ (Uof P).card ≤ L ∧
        (∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂))) ∧
      (∀ x ∈ Sbox,
        (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) =
          ε * fR x * (Bs.map (fun B => chiProdK Mof Uof B x)).prod * chiProdK Mof Uof Qstar x) := by
  intro vOf Mof Uof
  have hBpm := list_prod_monic_of_forall_K hBs_mon
  have hcop_all : IsCoprime (Bs.prod * Qstar) R := (list_prod_isCoprime_of_forall_K hBsR).mul_left hQR
  have hPnb_of_mem : ∀ P ∈ irredSuppK (Bs.prod * Qstar), ¬ (P ∣ badShiftPolyK h) := by
    intro P hP hd
    have hPpr := prime_of_mem_irredSuppK hP
    have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
    exact hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd (dvd_trans hd hbadR))
  let ε : ℤ := ∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, εof v u
  have hε1 : |ε| = 1 := by
    unfold ε; rw [Finset.abs_prod]
    exact Finset.prod_eq_one (fun v _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun u _ => hε_abs v u))
  have hloc : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
      P ∣ Mof P ∧ ¬ (P ^ 2 ∣ Mof P) ∧ 1 ≤ (Uof P).card ∧ (Uof P).card ≤ L ∧
      (∀ u₁ ∈ Uof P, ∀ u₂ ∈ Uof P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) := by
    intro P hP
    have hex := hsub P hP
    have hspec : vOf P ∈ fibreShiftsK h ∧ P ∈ irredSuppK (sqfreePartK (F₁ + vOf P)) := by
      dsimp only [vOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
    have hM0 := (hM_pos (vOf P) hspec.1).1.ne_zero
    have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
    refine ⟨(dvd_iff_multK_pos hPmon hPpr hM0).mpr (multK_pos_of_mem_irredSuppK hmem.1),
      fun hsq => ?_, uShiftsAtK_card_pos hspec.1, uShiftsAtK_card_le h (vOf P),
      fun u₁ hu₁ u₂ hu₂ hne hd =>
        hPnb_of_mem P hP (dvd_trans hd (dvd_badShiftPolyK_of_ne_uShift hspec.1 hu₁ hu₂ hne))⟩
    have hm1 : multK (Mof P) P = 1 := hmem.2
    have hm2 : 2 ≤ multK (Mof P) P := (pow_dvd_iff_multK_le hPmon hPpr hM0 2).mp hsq
    omega
  refine ⟨ε, multiFibreRK h F₁ R, hε1, abs_multiFibreRK_le_one h F₁ R,
    multiFibreRK_periodic hsqfR, hloc, fun x hx => ?_⟩
  rw [prod_muK_eq_prod_fibres hinj]
  have hfib_eq : ∀ v ∈ fibreShiftsK h,
      (∏ u ∈ uShiftsAtK h v, muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2)) =
      (∏ u ∈ uShiftsAtK h v, εof v u) * (∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁ + v) u x) *
      (∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P ∣ R),
        chiMultiPK (F₁ + v) (uShiftsAtK h v) P x) *
      (∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiPK (F₁ + v) (uShiftsAtK h v) P x) := fun v hv => by
    rw [Finset.prod_congr rfl (fun u hu => hsingle x hx v hv u hu), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, Finset.prod_comm,
      Finset.prod_congr rfl (fun P _ => prod_chiMultiPK_singleton (F₁ + v)
        (Finset.card_pos.mp (uShiftsAtK_card_pos hv)) P x),
      ← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (F₁ + v))) (fun P => P ∣ R)]
    simp only [mul_assoc]
  rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib,
    multi_fibre_nonR_prod_eq_K hM_pos hbadR hBs_mon hQmon hBs_pw hBsR hQR hBsQ hcover hsub x]
  have hfR_eq : multiFibreRK h F₁ R x =
      (∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, chiSingleHcanK (F₁ + v) u x) *
      (∏ v ∈ fibreShiftsK h, ∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => P ∣ R),
        chiMultiPK (F₁ + v) (uShiftsAtK h v) P x) := by
    unfold multiFibreRK; rw [Finset.prod_mul_distrib]
  have hε_eq : ε = ∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, εof v u := rfl
  rw [hfR_eq, ← hε_eq]; simp only [mul_assoc]; rfl

/-! ## §4. Even Sub-Box Partitioning (`MonicDegK K m` into `q^(2K-1)` Scaled Sub-Boxes) -/

private theorem sum_degreeLT_eq_subBoxK_scaled {α β : ℕ}
    [Fintype (Polynomial.degreeLT K (α + β))] (hcase : α = β ∨ α = β + 1)
    {c : K} (hc : c ≠ 0) (base : K[X]) (g : K[X] → ℤ) :
    (∑ rem : Polynomial.degreeLT K (α + β), g (Polynomial.C c⁻¹ * (base + rem.1))) =
      ∑ x ∈ subBoxK α β (splitPairK (Polynomial.C c⁻¹ * base)), g (frobNormMapK x) := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  refine Finset.sum_bij (fun rem _ => splitPairK (Polynomial.C c⁻¹ * base) +
      splitPairK (Polynomial.C c⁻¹ * rem.1)) ?_ ?_ ?_ ?_
  · intro rem _
    have hrm_sc : Polynomial.C c⁻¹ * rem.1 ∈ Polynomial.degreeLT K (α + β) := by
      by_cases h0 : rem.1 = 0
      · rw [h0, mul_zero]; exact Submodule.zero_mem _
      · exact mem_degreeLTK_of_natDegree_lt (by
          rw [Polynomial.natDegree_C_mul hcinv]; exact natDegree_lt_of_mem_degreeLTK rem.2 h0)
    have hmem0 : splitPairK (Polynomial.C c⁻¹ * rem.1) ∈ subBoxK α β 0 :=
      (mem_subBoxK_zero_iff_frobNormMapK_mem hcase _).mpr (by rw [frobNormMapK_splitPairK]; exact hrm_sc)
    rw [mem_subBoxK_iff] at hmem0 ⊢
    have h1 : (splitPairK (Polynomial.C c⁻¹ * base) + splitPairK (Polynomial.C c⁻¹ * rem.1)).1 +
        (splitPairK (Polynomial.C c⁻¹ * base)).1 = (splitPairK (Polynomial.C c⁻¹ * rem.1)).1 := by
      simp only [Prod.fst_add]
      calc _ = (splitPairK (Polynomial.C c⁻¹ * rem.1)).1 +
            ((splitPairK (Polynomial.C c⁻¹ * base)).1 + (splitPairK (Polynomial.C c⁻¹ * base)).1) := by ring
        _ = _ := by rw [add_self_polyK, add_zero]
    have h2 : (splitPairK (Polynomial.C c⁻¹ * base) + splitPairK (Polynomial.C c⁻¹ * rem.1)).2 +
        (splitPairK (Polynomial.C c⁻¹ * base)).2 = (splitPairK (Polynomial.C c⁻¹ * rem.1)).2 := by
      simp only [Prod.snd_add]
      calc _ = (splitPairK (Polynomial.C c⁻¹ * rem.1)).2 +
            ((splitPairK (Polynomial.C c⁻¹ * base)).2 + (splitPairK (Polynomial.C c⁻¹ * base)).2) := by ring
        _ = _ := by rw [add_self_polyK, add_zero]
    simpa only [h1, h2, Prod.fst_zero, Prod.snd_zero, add_zero] using hmem0
  · intro r₁ _ r₂ _ heq
    have hsp := add_left_cancel heq
    have hmul : Polynomial.C c⁻¹ * r₁.1 = Polynomial.C c⁻¹ * r₂.1 := by
      rw [← frobNormMapK_splitPairK (Polynomial.C c⁻¹ * r₁.1),
        ← frobNormMapK_splitPairK (Polynomial.C c⁻¹ * r₂.1), hsp]
    exact Subtype.ext (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcinv) hmul)
  · intro x hx
    rw [mem_subBoxK_iff] at hx
    set δp : K[X] × K[X] := (x.1 + (splitPairK (Polynomial.C c⁻¹ * base)).1,
      x.2 + (splitPairK (Polynomial.C c⁻¹ * base)).2)
    have hδ0 : δp ∈ subBoxK α β 0 := by rw [mem_subBoxK_iff]; simpa [δp] using hx
    have hrem_sc : frobNormMapK δp ∈ Polynomial.degreeLT K (α + β) :=
      (mem_subBoxK_zero_iff_frobNormMapK_mem hcase δp).mp hδ0
    have hrem_m : Polynomial.C c * frobNormMapK δp ∈ Polynomial.degreeLT K (α + β) := by
      by_cases h0 : frobNormMapK δp = 0
      · rw [h0, mul_zero]; exact Submodule.zero_mem _
      · exact mem_degreeLTK_of_natDegree_lt (by
          rw [Polynomial.natDegree_C_mul hc]; exact natDegree_lt_of_mem_degreeLTK hrem_sc h0)
    refine ⟨⟨Polynomial.C c * frobNormMapK δp, hrem_m⟩, Finset.mem_univ _, ?_⟩
    have hcan : Polynomial.C c⁻¹ * (Polynomial.C c * frobNormMapK δp) = frobNormMapK δp := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [hcan, splitPairK_frobNormMapK]
    apply Prod.ext
    · simp only [Prod.fst_add, δp]
      calc _ = x.1 + ((splitPairK (Polynomial.C c⁻¹ * base)).1 +
            (splitPairK (Polynomial.C c⁻¹ * base)).1) := by ring
        _ = x.1 := by rw [add_self_polyK, add_zero]
    · simp only [Prod.snd_add, δp]
      calc _ = x.2 + ((splitPairK (Polynomial.C c⁻¹ * base)).2 +
            (splitPairK (Polynomial.C c⁻¹ * base)).2) := by ring
        _ = x.2 := by rw [add_self_polyK, add_zero]
  · intro rem _
    rw [frobNormMapK_add, frobNormMapK_splitPairK, frobNormMapK_splitPairK, mul_add]

/-- Partition `MonicDegK K m` into `q^(2K-1)` Frobenius sub-boxes scaled by `c⁻¹` (`c ≠ 0`),
with `α = (m - 2K + 2) / 2` and `β = (m - 2K + 1) / 2` (`α + β = m - (2K - 1)`). -/
theorem abs_sum_monicDegK_le_subBox_avg_scaled {m Kcod : ℕ} (hK1 : 1 ≤ Kcod) (hKm : 2 * Kcod ≤ m)
    {c : K} (hc : c ≠ 0) (g : K[X] → ℤ) (B : ℝ)
    (hsub : ∀ F₀_base : MonicDegK K m,
      (|∑ x ∈ subBoxK ((m - (2 * Kcod - 1) + 1) / 2) ((m - (2 * Kcod - 1)) / 2)
          (splitPairK (Polynomial.C c⁻¹ * F₀_base.1)),
          g (frobNormMapK x)| : ℝ) ≤ B * (qK K : ℝ) ^ (m - (2 * Kcod - 1))) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (|∑ F₀ : MonicDegK K m, g (Polynomial.C c⁻¹ * F₀.1)| : ℝ) / (qK K : ℝ) ^ m ≤ B := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (MonicDegK K (2 * Kcod - 1)) := fintypeMonicDegK K (2 * Kcod - 1)
  set α := (m - (2 * Kcod - 1) + 1) / 2
  set β := (m - (2 * Kcod - 1)) / 2
  let _ : Fintype (Polynomial.degreeLT K (α + β)) := fintypeDegreeLTK K (α + β)
  have hαβ : α + β = m - (2 * Kcod - 1) := by dsimp only [α, β]; omega
  have hαβ_lt : α + β < m := by omega
  let mkF₀ : MonicDegK K (2 * Kcod - 1) × Polynomial.degreeLT K (α + β) → MonicDegK K m := fun p =>
    ⟨p.1.1 * Polynomial.X ^ (α + β) + p.2.1, by
      have hm1 : (p.1.1 * Polynomial.X ^ (α + β)).Monic := p.1.2.1.mul (Polynomial.monic_X_pow _)
      have hd1 : (p.1.1 * Polynomial.X ^ (α + β)).natDegree = m := by
        rw [Polynomial.natDegree_mul p.1.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
          Polynomial.natDegree_X_pow, p.1.2.2]; omega
      have hlt : p.2.1.degree < (p.1.1 * Polynomial.X ^ (α + β)).degree := by
        rw [Polynomial.degree_eq_natDegree hm1.ne_zero, hd1]
        exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2.2) (WithBot.coe_le_coe.mpr (le_of_lt hαβ_lt))
      have hnat_lt : p.2.1.natDegree < m := by
        by_cases h0 : p.2.1 = 0
        · rw [h0, Polynomial.natDegree_zero]; omega
        · exact lt_trans (natDegree_lt_of_mem_degreeLTK p.2.2 h0) hαβ_lt
      exact ⟨hm1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hd1]; exact hnat_lt), hd1]⟩⟩
  have hbij : (∑ F₀ : MonicDegK K m, g (Polynomial.C c⁻¹ * F₀.1)) =
      ∑ top : MonicDegK K (2 * Kcod - 1),
        ∑ rem : Polynomial.degreeLT K (α + β), g (Polynomial.C c⁻¹ * (mkF₀ (top, rem)).1) := by
    rw [← Fintype.sum_prod_type']
    symm; refine Finset.sum_bij (fun p _ => mkF₀ p) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro ⟨t₁, r₁⟩ _ ⟨t₂, r₂⟩ _ heq
      have hval : t₁.1 * Polynomial.X ^ (α + β) + r₁.1 = t₂.1 * Polynomial.X ^ (α + β) + r₂.1 :=
        congrArg Subtype.val heq
      have hrem : r₁.1 = r₂.1 := by
        have hmod : ∀ (t : K[X]) (r : Polynomial.degreeLT K (α + β)),
            (t * Polynomial.X ^ (α + β) + r.1) %ₘ Polynomial.X ^ (α + β) = r.1 := fun t r => by
          rw [Polynomial.add_modByMonic,
            (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr (dvd_mul_left _ _),
            zero_add, (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr
              (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp r.2)]
        rw [← hmod t₁.1 r₁, ← hmod t₂.1 r₂, hval]
      have htop : t₁.1 = t₂.1 := mul_right_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero)
        (by rw [hrem] at hval; exact add_right_cancel hval)
      exact Prod.ext (Subtype.ext htop) (Subtype.ext hrem)
    · intro F₀ _
      set t := F₀.1 /ₘ Polynomial.X ^ (α + β); set r := F₀.1 %ₘ Polynomial.X ^ (α + β)
      have hdiv : r + Polynomial.X ^ (α + β) * t = F₀.1 := Polynomial.modByMonic_add_div F₀.1 (Polynomial.X ^ (α + β))
      have hrm : r ∈ Polynomial.degreeLT K (α + β) := by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt F₀.1 (Polynomial.monic_X_pow (α + β))
        rwa [Polynomial.degree_X_pow] at this
      have ht0 : t ≠ 0 := fun h0 => by
        rw [h0, mul_zero, add_zero] at hdiv
        have hlt := natDegree_lt_of_mem_degreeLTK (hdiv ▸ hrm) F₀.2.1.ne_zero
        rw [F₀.2.2] at hlt; omega
      have hlt_rt : r.degree < (Polynomial.X ^ (α + β) * t).degree := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ht0),
          Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow]
        exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp hrm) (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
      have htd : t.natDegree = 2 * Kcod - 1 := by
        have hd : F₀.1.natDegree = (Polynomial.X ^ (α + β) * t).natDegree := by
          rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt_rt)]
        rw [F₀.2.2, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0,
          Polynomial.natDegree_X_pow] at hd; omega
      have htm : t.Monic := by
        have hlc : (Polynomial.X ^ (α + β) * t).leadingCoeff = F₀.1.leadingCoeff := by
          rw [← hdiv, Polynomial.leadingCoeff_add_of_degree_lt hlt_rt]
        rw [Polynomial.leadingCoeff_mul, (Polynomial.monic_X_pow (α + β)).leadingCoeff, one_mul,
          F₀.2.1.leadingCoeff] at hlc
        exact hlc
      refine ⟨(⟨t, htm, htd⟩, ⟨r, hrm⟩), Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only [mkF₀]; rw [mul_comm, add_comm]; exact hdiv
  have hbox_eq : ∀ top : MonicDegK K (2 * Kcod - 1),
      (∑ rem : Polynomial.degreeLT K (α + β), g (Polynomial.C c⁻¹ * (mkF₀ (top, rem)).1)) =
        ∑ x ∈ subBoxK α β (splitPairK (Polynomial.C c⁻¹ * (mkF₀ (top, 0)).1)), g (frobNormMapK x) := fun top => by
    have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
    have hbase : (mkF₀ (top, 0)).1 = top.1 * Polynomial.X ^ (α + β) := by dsimp only [mkF₀]; simp
    rw [hbase]
    exact sum_degreeLT_eq_subBoxK_scaled hcase hc (top.1 * Polynomial.X ^ (α + β)) g
  have hbijR : (∑ F₀ : MonicDegK K m, (g (Polynomial.C c⁻¹ * F₀.1) : ℝ)) =
      ∑ top : MonicDegK K (2 * Kcod - 1),
        ∑ rem : Polynomial.degreeLT K (α + β), (g (Polynomial.C c⁻¹ * (mkF₀ (top, rem)).1) : ℝ) := by
    exact_mod_cast hbij
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  rw [hbijR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc |∑ top : MonicDegK K (2 * Kcod - 1),
          ∑ rem : Polynomial.degreeLT K (α + β), (g (Polynomial.C c⁻¹ * (mkF₀ (top, rem)).1) : ℝ)|
      ≤ ∑ top : MonicDegK K (2 * Kcod - 1),
          |∑ rem : Polynomial.degreeLT K (α + β), (g (Polynomial.C c⁻¹ * (mkF₀ (top, rem)).1) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _top : MonicDegK K (2 * Kcod - 1), B * (qK K : ℝ) ^ (m - (2 * Kcod - 1)) :=
        Finset.sum_le_sum (fun top _ => by
          have hbR : (∑ rem : Polynomial.degreeLT K (α + β), (g (Polynomial.C c⁻¹ * (mkF₀ (top, rem)).1) : ℝ)) =
              ∑ x ∈ subBoxK α β (splitPairK (Polynomial.C c⁻¹ * (mkF₀ (top, 0)).1)), (g (frobNormMapK x) : ℝ) := by
            exact_mod_cast hbox_eq top
          rw [hbR]; exact hsub (mkF₀ (top, 0)))
    _ = B * (qK K : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, card_monicDegK, nsmul_eq_mul]
        push_cast; rw [mul_comm _ (B * _), mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

end Char2Chowla.Part27b2C
