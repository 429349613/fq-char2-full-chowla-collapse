import Char2Chowla.Part31c1DilatedStep1Fq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Copyright (c) 2026 CappuChira. MIT License.
-- Dilated Step 2 T-dual Gram L2 O(1 / m^4) bounds over finite fields K of characteristic 2.

namespace Char2Chowla.Part31c2

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS
open Char2Chowla.Part27b2D
open Char2Chowla.Part29a
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open Char2Chowla.Part29d
open Char2Chowla.Part31a
open Char2Chowla.Part31b
open Char2Chowla.Part31c1
open scoped Classical

section DilatedStep2

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Dilated Gram Inner Products & Cross-GCD Bad Modulus -/

/-- Dilated even-degree Gram inner product over `G₁ ∈ degreeLT K m`. -/
noncomputable def dilGramInnerEvenK {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) (G₀ G₀' : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  ∑ G₁ : Polynomial.degreeLT K m,
    (∏ i : Fin L, muK ((c i * G₀ + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)) *
    (∏ i : Fin L, muK ((c i * G₀' + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2))

/-- Dilated odd-degree Gram inner product over `G₁ ∈ MonicDegK K m`. -/
noncomputable def dilGramInnerOddK {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) (G₀ G₀' : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ G₁ : MonicDegK K m,
    (∏ i : Fin L, muK ((c i * G₀ + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)) *
    (∏ i : Fin L, muK ((c i * G₀' + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2))

/-- Cross-side GCD bad modulus for the coprime parts of `c i * G₀ + u_i` and `c j * G₀' + u_j`. -/
noncomputable def dilCrossGcdPolyK {L : ℕ} (c a : Fin L → K[X]) (G₀ G₀' : K[X]) : K[X] :=
  ∏ p ∈ ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L))),
    let g := EuclideanDomain.gcd (copPartPolyK (c p.1) (split0K (a p.1)) G₀)
      (copPartPolyK (c p.2) (split0K (a p.2)) G₀')
    if g = 0 then 1 else monicizePolyK g

theorem dilCrossGcdPolyK_monic {L : ℕ} (c a : Fin L → K[X]) (G₀ G₀' : K[X]) :
    (dilCrossGcdPolyK c a G₀ G₀').Monic := by
  unfold dilCrossGcdPolyK
  refine Polynomial.monic_prod_of_monic _ _ (fun p _ => ?_)
  dsimp only; split_ifs with h0
  · exact Polynomial.monic_one
  · exact monicizePolyK_monic h0

theorem dilCrossGcdPolyK_natDegree_le {L D_cr : ℕ} {c a : Fin L → K[X]} {G₀ G₀' : K[X]}
    (hncr : ¬ HasBadDilCrossGcdK c a D_cr G₀ G₀') :
    (dilCrossGcdPolyK c a G₀ G₀').natDegree ≤ L ^ 2 * D_cr := by
  unfold HasBadDilCrossGcdK at hncr; push Not at hncr
  unfold dilCrossGcdPolyK
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun p _ => by
    dsimp only
    split_ifs with h0
    · exact Polynomial.monic_one
    · exact monicizePolyK_monic h0)]
  calc _ ≤ ∑ _p ∈ ((Finset.univ : Finset (Fin L)) ×ˢ (Finset.univ : Finset (Fin L))), D_cr :=
        Finset.sum_le_sum (fun p _ => by
          dsimp only
          split_ifs with h0
          · simp
          · exact hncr p.1 p.2)
    _ = L ^ 2 * D_cr := by simp [sq]

/-- Conductor indexed by `j : Fin (2 * L)`: first `L` entries use `G₀`, last `L` entries use `G₀'`. -/
noncomputable def dilTwoSideCondK {L : ℕ} (c a : Fin L → K[X]) (G₀ G₀' : K[X]) (j : Fin (2 * L)) : K[X] :=
  let i : Fin L := ⟨j.1 % L, Nat.mod_lt j.1 (by have := j.2; omega)⟩
  c i * (if j.1 < L then G₀ else G₀') + split0K (a i)

/-- Full Step 2 bad modulus combining `dilBaseBadModK`, `dilCrossGcdPolyK`, and all `2 * L` squarefull & smooth parts. -/
noncomputable def dilStep2BadModK {L : ℕ} (c a : Fin L → K[X]) (s_c : K) (G₀ G₀' : K[X]) (j₂ : ℕ) : K[X] :=
  dilBaseBadModK c a * dilCrossGcdPolyK c a G₀ G₀' *
  (∏ j : Fin (2 * L), sqfullPartK (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j)) *
  (∏ j : Fin (2 * L), j0SmoothSqfK j₂ (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j))

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_le_one_31c2 {L : ℕ} (f : Fin L → K[X]) :
    |∏ i : Fin L, muK (f i)| ≤ 1 := by
  have aux : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.prod_insert hx, abs_mul]
      have h1 : |muK (f x)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f x)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact aux Finset.univ

theorem abs_dilGramInnerEvenK_div_le_one {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) (G₀ G₀' : K[X]) :
    |(dilGramInnerEvenK c a m G₀ G₀' : ℝ)| / (qK K : ℝ) ^ m ≤ 1 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  rw [div_le_one (by positivity), ← Int.cast_abs]
  have h1 : |dilGramInnerEvenK c a m G₀ G₀'| ≤ (qK K : ℤ) ^ m := by
    unfold dilGramInnerEvenK
    calc _ ≤ ∑ _G₁ : Polynomial.degreeLT K m, (1 : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun G₁ _ => by
            rw [abs_mul]
            have hA := abs_prod_muK_le_one_31c2 (fun i => (c i * G₀ + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)
            have hB := abs_prod_muK_le_one_31c2 (fun i => (c i * G₀' + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)
            nlinarith [abs_nonneg (∏ i : Fin L, muK ((c i * G₀ + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)),
              abs_nonneg (∏ i : Fin L, muK ((c i * G₀' + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2))]))
      _ = (qK K : ℤ) ^ m := by simp [card_degreeLTK]
  exact_mod_cast h1

theorem abs_dilGramInnerOddK_div_le_one {L : ℕ} (c a : Fin L → K[X]) (m : ℕ) (G₀ G₀' : K[X]) :
    |(dilGramInnerOddK c a m G₀ G₀' : ℝ)| / (qK K : ℝ) ^ m ≤ 1 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  rw [div_le_one (by positivity), ← Int.cast_abs]
  have h1 : |dilGramInnerOddK c a m G₀ G₀'| ≤ (qK K : ℤ) ^ m := by
    unfold dilGramInnerOddK
    calc _ ≤ ∑ _G₁ : MonicDegK K m, (1 : ℤ) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun G₁ _ => by
            rw [abs_mul]
            have hA := abs_prod_muK_le_one_31c2 (fun i => (c i * G₀ + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)
            have hB := abs_prod_muK_le_one_31c2 (fun i => (c i * G₀' + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)
            nlinarith [abs_nonneg (∏ i : Fin L, muK ((c i * G₀ + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)),
              abs_nonneg (∏ i : Fin L, muK ((c i * G₀' + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2))]))
      _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
  exact_mod_cast h1

/-! ## §2. Step 2 T-Dual Compatibility & Pole Separation -/

/-- Unified T-dual compatibility and pole separation across all `2 * L` conductors (handling `X ∣ G_j` vs `X ∤ G_j` simultaneously). -/
theorem dil_step2_compat_and_sep {L : ℕ} {c a : Fin L → K[X]}
    (hc : ∀ i, (c i).Monic)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    {s_c : K} (hsc : s_c ≠ 0) (G₀ G₀' G₁_base : K[X])
    (hGne : ∀ j : Fin (2 * L), dilTwoSideCondK c a G₀ G₀' j ≠ 0)
    {R : K[X]} (hBaseR : dilBaseBadModK c a ∣ R) (hCrossR : dilCrossGcdPolyK c a G₀ G₀' ∣ R)
    {P : K[X]} (_hPm : P.Monic) (hIrr : Irreducible P) (hPnR : ¬ (P ∣ R))
    {j₁ j₂ : Fin (2 * L)}
    (hP1 : P ∣ tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₁))
    (hP2 : P ∣ tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₂)) :
    let idx : Fin (2 * L) → Fin L := fun j => ⟨j.1 % L, Nat.mod_lt j.1 (by have := j.2; omega)⟩
    let s : Fin (2 * L) → K[X] := fun j =>
      if Polynomial.X ∣ dilTwoSideCondK c a G₀ G₀' j
      then Polynomial.C s_c⁻¹ * Polynomial.X * c (idx j)
      else Polynomial.C s_c⁻¹ * Polynomial.X ^ 2 * c (idx j)
    let b : Fin (2 * L) → K[X] := fun j =>
      if Polynomial.X ∣ dilTwoSideCondK c a G₀ G₀' j
      then Polynomial.C s_c⁻¹ * (c (idx j) * G₁_base + split1K (a (idx j)))
      else Polynomial.C s_c⁻¹ * Polynomial.X * (c (idx j) * G₁_base + split1K (a (idx j)))
    (let _ : Fact (Irreducible P) := ⟨hIrr⟩
     let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
     let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
     dLocalK P (tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₁)) * etaLocalK P (s j₂) =
       dLocalK P (tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₂)) * etaLocalK P (s j₁)) ∧
    (j₁ ≠ j₂ → ¬ (P ∣ s j₂ * b j₁ + s j₁ * b j₂)) := by
  intro idx s b
  have hPpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hPnX : ¬ (P ∣ Polynomial.X) := fun hPX => by
    have hXR : Polynomial.X ∣ R := dvd_trans (by unfold dilBaseBadModK; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) hBaseR
    exact hPnR (dvd_trans hPX hXR)
  have huC : IsUnit (Polynomial.C s_c⁻¹) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hsc))
  have hP_dvd_G : ∀ j : Fin (2 * L), P ∣ tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j) →
      P ∣ dilTwoSideCondK c a G₀ G₀' j := fun j hPj => by
    have h1 : P ∣ Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j := by
      rw [C_inv_mul_eq_tdualModK s_c]; exact dvd_mul_of_dvd_right hPj _
    exact huC.dvd_mul_left.mp h1
  have hPG1 := hP_dvd_G j₁ hP1
  have hPG2 := hP_dvd_G j₂ hP2
  have hP_dvd_cop : ∀ j : Fin (2 * L), P ∣ dilTwoSideCondK c a G₀ G₀' j →
      P ∣ copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀ else G₀') := fun j hPj => by
    change P ∣ c (idx j) * (if j.1 < L then G₀ else G₀') + split0K (a (idx j)) at hPj
    rw [dil_eq_gcd_mul_copPart (hc (idx j)) (split0K (a (idx j))) _] at hPj
    have hgp := dilGcdK_props (hc (idx j)) (split0K (a (idx j)))
    have hPn_g : ¬ (P ∣ dilGcdK (c (idx j)) (split0K (a (idx j)))) := fun hdg => by
      have hcR : c (idx j) ∣ R := dvd_trans (by
        unfold dilBaseBadModK
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ (idx j))) _) _) _) hBaseR
      exact hPnR (dvd_trans (dvd_trans hdg hgp.2.1) hcR)
    exact (hPpr.dvd_or_dvd hPj).resolve_left hPn_g
  have hsame_side : (j₁.1 < L) ↔ (j₂.1 < L) := by
    by_contra hdiff
    have hcross_pair : ∀ (ja jb : Fin (2 * L)), ja.1 < L → ¬ (jb.1 < L) →
        P ∣ dilTwoSideCondK c a G₀ G₀' ja → P ∣ dilTwoSideCondK c a G₀ G₀' jb → False := fun ja jb ha hb hPa hPb => by
      have hca := hP_dvd_cop ja hPa; rw [ite_eq_left ha] at hca
      have hcb := hP_dvd_cop jb hPb; rw [ite_eq_right hb] at hcb
      set g := EuclideanDomain.gcd (copPartPolyK (c (idx ja)) (split0K (a (idx ja))) G₀)
        (copPartPolyK (c (idx jb)) (split0K (a (idx jb))) G₀')
      have hPg : P ∣ g := EuclideanDomain.dvd_gcd hca hcb
      have hg0 : g ≠ 0 := fun h0 => by
        have hcop0 : copPartPolyK (c (idx ja)) (split0K (a (idx ja))) G₀ = 0 := by
          have := EuclideanDomain.gcd_eq_zero_iff.mp h0; exact this.1
        have hfac := dil_eq_gcd_mul_copPart (hc (idx ja)) (split0K (a (idx ja))) G₀
        have hGa : dilTwoSideCondK c a G₀ G₀' ja = 0 := by
          change c (idx ja) * (if ja.1 < L then G₀ else G₀') + split0K (a (idx ja)) = 0
          rw [ite_eq_left ha, hfac, hcop0, mul_zero]
        exact hGne ja hGa
      have hPd_cr : P ∣ dilCrossGcdPolyK c a G₀ G₀' := by
        unfold dilCrossGcdPolyK
        refine dvd_trans (dvd_trans hPg (dvd_monicizePolyK g)) ?_
        have := Finset.dvd_prod_of_mem
          (f := fun p : Fin L × Fin L =>
            let g' := EuclideanDomain.gcd (copPartPolyK (c p.1) (split0K (a p.1)) G₀)
              (copPartPolyK (c p.2) (split0K (a p.2)) G₀')
            if g' = 0 then 1 else monicizePolyK g')
          (a := (idx ja, idx jb)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        change (if g = 0 then 1 else monicizePolyK g) ∣ _ at this
        rwa [ite_eq_right hg0] at this
      exact hPnR (dvd_trans hPd_cr hCrossR)
    by_cases h1 : j₁.1 < L
    · exact hcross_pair j₁ j₂ h1 (fun h2 => hdiff ⟨fun _ => h2, fun _ => h1⟩) hPG1 hPG2
    · have h2 : j₂.1 < L := by by_contra h2; exact hdiff ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      exact hcross_pair j₂ j₁ h2 h1 hPG2 hPG1
  set Gside := if j₁.1 < L then G₀ else G₀'
  have hG1_eq : dilTwoSideCondK c a G₀ G₀' j₁ = c (idx j₁) * Gside + split0K (a (idx j₁)) := rfl
  have hG2_eq : dilTwoSideCondK c a G₀ G₀' j₂ = c (idx j₂) * Gside + split0K (a (idx j₂)) := by
    unfold dilTwoSideCondK; dsimp only [Gside, idx]
    by_cases h1 : j₁.1 < L
    · rw [ite_eq_left h1, ite_eq_left (hsame_side.mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hsame_side.mpr h2))]
  have hcu_zero : c (idx j₂) * split0K (a (idx j₁)) + c (idx j₁) * split0K (a (idx j₂)) = 0 := by
    by_contra hne
    have hsum : c (idx j₂) * split0K (a (idx j₁)) + c (idx j₁) * split0K (a (idx j₂)) =
        c (idx j₂) * dilTwoSideCondK c a G₀ G₀' j₁ + c (idx j₁) * dilTwoSideCondK c a G₀ G₀' j₂ := by
      rw [hG1_eq, hG2_eq]
      have h2p : (2 : K[X]) = 0 := two_eq_zero_polyK
      linear_combination -(c (idx j₁) * c (idx j₂) * Gside) * h2p
    have hPd : P ∣ c (idx j₂) * split0K (a (idx j₁)) + c (idx j₁) * split0K (a (idx j₂)) :=
      hsum ▸ dvd_add (dvd_mul_of_dvd_right hPG1 _) (dvd_mul_of_dvd_right hPG2 _)
    have hd_base : c (idx j₂) * split0K (a (idx j₁)) + c (idx j₁) * split0K (a (idx j₂)) ∣ dilBaseBadModK c a := by
      unfold dilBaseBadModK
      refine dvd_mul_of_dvd_right (dvd_trans (dvd_monicizePolyK _) ?_) _
      exact Finset.dvd_prod_of_mem (a := (idx j₁, idx j₂)) _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩)
    exact hPnR (dvd_trans (dvd_trans hPd hd_base) hBaseR)
  have hG_rel : c (idx j₂) * dilTwoSideCondK c a G₀ G₀' j₁ = c (idx j₁) * dilTwoSideCondK c a G₀ G₀' j₂ := by
    rw [hG1_eq, hG2_eq]
    have heq := add_eq_zero_iff_eq_polyK.mp hcu_zero
    calc c (idx j₂) * (c (idx j₁) * Gside + split0K (a (idx j₁)))
        = c (idx j₁) * c (idx j₂) * Gside + c (idx j₂) * split0K (a (idx j₁)) := by ring
      _ = c (idx j₁) * c (idx j₂) * Gside + c (idx j₁) * split0K (a (idx j₂)) := by rw [heq]
      _ = c (idx j₁) * (c (idx j₂) * Gside + split0K (a (idx j₂))) := by ring
  let e : Fin (2 * L) → K[X] := fun j => if Polynomial.X ∣ dilTwoSideCondK c a G₀ G₀' j then Polynomial.X else 1
  let f : Fin (2 * L) → K[X] := fun j => if Polynomial.X ∣ dilTwoSideCondK c a G₀ G₀' j then 1 else Polynomial.X
  have hef : ∀ j, e j * f j = Polynomial.X := fun j => by dsimp only [e, f]; split_ifs <;> ring
  have hs_eq : ∀ j, s j = Polynomial.C s_c⁻¹ * Polynomial.X * f j * c (idx j) := fun j => by
    dsimp only [s, f]; split_ifs <;> ring
  have hb_eq : ∀ j, b j = Polynomial.C s_c⁻¹ * f j * (c (idx j) * G₁_base + split1K (a (idx j))) := fun j => by
    dsimp only [b, f]; split_ifs <;> ring
  refine ⟨?_, fun hne12 hdvd => ?_⟩
  · let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    have he_ne : ∀ j, etaLocalK P (e j) ≠ 0 := fun j => by
      dsimp only [e]; split_ifs
      · intro h0
        have h1 : (etaLocalK P Polynomial.X) ^ 2 = AdjoinRoot.mk P Polynomial.X := etaLocalK_sq P Polynomial.X
        rw [h0, zero_pow (by decide)] at h1
        exact hPnX ((AdjoinRoot.mk_eq_zero (f := P)).mp h1.symm)
      · intro h0
        have h1 : (etaLocalK P 1) ^ 2 = 1 := by rw [etaLocalK_sq, map_one]
        rw [h0, zero_pow (by decide)] at h1
        exact zero_ne_one h1
    have hCG_eq : ∀ j, Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j =
        e j * tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j) := fun j => C_inv_mul_eq_tdualModK s_c
    have hd1 : dLocalK P (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₁) =
        etaLocalK P (e j₁) * dLocalK P (tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₁)) := by
      rw [hCG_eq j₁]; exact dLocalK_mul_of_dvd hP1
    have hd2 : dLocalK P (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₂) =
        etaLocalK P (e j₂) * dLocalK P (tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₂)) := by
      rw [hCG_eq j₂]; exact dLocalK_mul_of_dvd hP2
    have hP_CG1 : P ∣ Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₁ := dvd_mul_of_dvd_right hPG1 _
    have hP_CG2 : P ∣ Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₂ := dvd_mul_of_dvd_right hPG2 _
    have hdl : etaLocalK P (c (idx j₂)) * dLocalK P (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₁) =
        etaLocalK P (c (idx j₁)) * dLocalK P (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₂) := by
      rw [← dLocalK_mul_of_dvd (s := c (idx j₂)) hP_CG1, ← dLocalK_mul_of_dvd (s := c (idx j₁)) hP_CG2]
      congr 1
      calc c (idx j₂) * (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₁)
          = Polynomial.C s_c⁻¹ * (c (idx j₂) * dilTwoSideCondK c a G₀ G₀' j₁) := by ring
        _ = Polynomial.C s_c⁻¹ * (c (idx j₁) * dilTwoSideCondK c a G₀ G₀' j₂) := by rw [hG_rel]
        _ = _ := by ring
    apply mul_left_cancel₀ (mul_ne_zero (he_ne j₁) (he_ne j₂))
    rw [hs_eq j₁, hs_eq j₂]
    simp only [etaLocalK_mul]
    have hef1 : etaLocalK P (e j₁) * etaLocalK P (f j₁) = etaLocalK P Polynomial.X := by
      rw [← etaLocalK_mul, hef j₁]
    have hef2 : etaLocalK P (e j₂) * etaLocalK P (f j₂) = etaLocalK P Polynomial.X := by
      rw [← etaLocalK_mul, hef j₂]
    calc (etaLocalK P (e j₁) * etaLocalK P (e j₂)) *
            (dLocalK P (tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₁)) *
              (etaLocalK P (Polynomial.C s_c⁻¹) * etaLocalK P Polynomial.X * etaLocalK P (f j₂) * etaLocalK P (c (idx j₂))))
        = etaLocalK P (Polynomial.C s_c⁻¹) * etaLocalK P Polynomial.X *
            (etaLocalK P (e j₂) * etaLocalK P (f j₂)) *
            (etaLocalK P (c (idx j₂)) * (etaLocalK P (e j₁) * dLocalK P (tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₁)))) := by ring
      _ = etaLocalK P (Polynomial.C s_c⁻¹) * etaLocalK P Polynomial.X * etaLocalK P Polynomial.X *
            (etaLocalK P (c (idx j₂)) * dLocalK P (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₁)) := by rw [hef2, ← hd1]
      _ = etaLocalK P (Polynomial.C s_c⁻¹) * etaLocalK P Polynomial.X * etaLocalK P Polynomial.X *
            (etaLocalK P (c (idx j₁)) * dLocalK P (Polynomial.C s_c⁻¹ * dilTwoSideCondK c a G₀ G₀' j₂)) := by rw [hdl]
      _ = etaLocalK P (Polynomial.C s_c⁻¹) * etaLocalK P Polynomial.X *
            (etaLocalK P (e j₁) * etaLocalK P (f j₁)) *
            (etaLocalK P (c (idx j₁)) * (etaLocalK P (e j₂) * dLocalK P (tdualModK s_c (dilTwoSideCondK c a G₀ G₀' j₂)))) := by rw [hef1, hd2]
      _ = _ := by ring
  · have hidx_ne : idx j₁ ≠ idx j₂ := fun heq => by
      apply hne12; apply Fin.ext
      have hm : j₁.1 % L = j₂.1 % L := congrArg Fin.val heq
      by_cases h1 : j₁.1 < L
      · have h2 : j₂.1 < L := hsame_side.mp h1
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm; exact hm
      · have h2 : ¬ (j₂.1 < L) := fun h => h1 (hsame_side.mpr h)
        have hm1 : j₁.1 % L = j₁.1 - L := by
          have : j₁.1 = L + (j₁.1 - L) := by omega
          conv_lhs => rw [this, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        have hm2 : j₂.1 % L = j₂.1 - L := by
          have : j₂.1 = L + (j₂.1 - L) := by omega
          conv_lhs => rw [this, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        omega
    have hcv_ne : c (idx j₂) * split1K (a (idx j₁)) + c (idx j₁) * split1K (a (idx j₂)) ≠ 0 := fun h0 => by
      apply hndeg (idx j₁) (idx j₂) hidx_ne
      have hsp1 := frobenius_split_exists_K (a (idx j₁))
      have hsp2 := frobenius_split_exists_K (a (idx j₂))
      have hsq : (c (idx j₂)) ^ 2 * a (idx j₁) + (c (idx j₁)) ^ 2 * a (idx j₂) =
          (c (idx j₂) * split0K (a (idx j₁)) + c (idx j₁) * split0K (a (idx j₂))) ^ 2 +
          Polynomial.X * (c (idx j₂) * split1K (a (idx j₁)) + c (idx j₁) * split1K (a (idx j₂))) ^ 2 := by
        rw [CharTwo.add_sq, CharTwo.add_sq]
        conv_lhs => rw [hsp1, hsp2]
        ring
      rw [hsq, hcu_zero, h0]; simp
    have halg : s j₂ * b j₁ + s j₁ * b j₂ =
        Polynomial.C (s_c⁻¹ ^ 2) * (Polynomial.X * f j₁ * f j₂) *
        (c (idx j₂) * split1K (a (idx j₁)) + c (idx j₁) * split1K (a (idx j₂))) := by
      rw [hs_eq j₁, hs_eq j₂, hb_eq j₁, hb_eq j₂, map_pow]
      have h2p : (2 : K[X]) = 0 := two_eq_zero_polyK
      linear_combination (Polynomial.C s_c⁻¹ ^ 2 * Polynomial.X * f j₁ * f j₂ * c (idx j₁) * c (idx j₂) * G₁_base) * h2p
    rw [halg, mul_assoc] at hdvd
    have huC2 : IsUnit (Polynomial.C (s_c⁻¹ ^ 2)) :=
      Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (inv_ne_zero hsc)))
    have hPf : ∀ j, ¬ (P ∣ f j) := fun j => by
      dsimp only [f]
      split_ifs
      · exact hPpr.not_dvd_one
      · exact hPnX
    have hPnd_xf : ¬ (P ∣ Polynomial.X * f j₁ * f j₂) := fun hd => by
      rcases hPpr.dvd_or_dvd hd with h1 | h2
      · rcases hPpr.dvd_or_dvd h1 with hX | hf1
        · exact hPnX hX
        · exact hPf j₁ hf1
      · exact hPf j₂ h2
    have hP_prod : P ∣ (Polynomial.X * f j₁ * f j₂) * (c (idx j₂) * split1K (a (idx j₁)) + c (idx j₁) * split1K (a (idx j₂))) :=
      huC2.dvd_mul_left.mp hdvd
    have hPcv : P ∣ c (idx j₂) * split1K (a (idx j₁)) + c (idx j₁) * split1K (a (idx j₂)) :=
      (hPpr.dvd_or_dvd hP_prod).resolve_left hPnd_xf
    have hd_base : c (idx j₂) * split1K (a (idx j₁)) + c (idx j₁) * split1K (a (idx j₂)) ∣ dilBaseBadModK c a := by
      unfold dilBaseBadModK
      refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (dvd_monicizePolyK _) ?_) _) _
      exact Finset.dvd_prod_of_mem (a := (idx j₁, idx j₂)) _
        (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hcv_ne⟩)
    exact hPnR (dvd_trans (dvd_trans hPcv hd_base) hBaseR)

/-! ## §3. Good-Pair Gram Inner Product `O(1 / m^4)` Bounds (Even & Odd) -/

set_option maxHeartbeats 800000 in
/-- **Dilated Step 2 Even Good-Pair Gram Inner Product `O(1 / m^4)` Bound** over `K[X]`. -/
theorem dil_good_pair_gram_even_le_pow {L E₂ m k H_a j₂ K_gap D_cr hstar D₀ : ℕ}
    {c a : Fin L → K[X]} (hL : 1 ≤ L)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    (hm49 : 49 ≤ m) (hmH : H_a + 1 < m) (hkm : k ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L ^ 2 * D_cr + 2 * L * (2 * k + hstar) + 2 * L * (k + D₀) ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (k + 1 + j₂) ≤ m + k)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {G₀ G₀' : MonicDegK K m}
    (hgood0 : ¬ isBadDilColEvenK c a m j₂ K_gap hstar D₀ k G₀.1)
    (hgood1 : ¬ isBadDilColEvenK c a m j₂ K_gap hstar D₀ k G₀'.1)
    (hncr : ¬ HasBadDilCrossGcdK c a D_cr G₀.1 G₀'.1) :
    |(dilGramInnerEvenK c a m G₀.1 G₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (Polynomial.degreeLT K 1) := fintypeDegreeLTK K 1
  let _ : Fintype (Polynomial.degreeLT K (m - 1)) := fintypeDegreeLTK K (m - 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadDilColEvenK isBadDilBandsK at hgood0 hgood1; push Not at hgood0 hgood1
  have hsp_le : ∀ i, (split0K (a i)).natDegree ≤ H_a ∧ (split1K (a i)).natDegree ≤ H_a := fun i => by
    have h0 : (split0K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases hz : split0K (a i) = 0; · simp [hz]
      · have hle : 2 * (split0K (a i)).natDegree ≤ (a i).natDegree := by
          have hc0 : (a i).coeff (2 * (split0K (a i)).natDegree) ≠ 0 := by
            have := coeff_split0K (a i) (split0K (a i)).natDegree; intro h; rw [h, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr hz this
          exact Polynomial.le_natDegree_of_ne_zero hc0
        omega
    have h1 : (split1K (a i)).natDegree ≤ (a i).natDegree := by
      by_cases hz : split1K (a i) = 0; · simp [hz]
      · have hle : 2 * (split1K (a i)).natDegree + 1 ≤ (a i).natDegree := by
          have hc1 : (a i).coeff (2 * (split1K (a i)).natDegree + 1) ≠ 0 := by
            have := coeff_split1K (a i) (split1K (a i)).natDegree; intro h; rw [h, map_zero] at this
            exact Polynomial.leadingCoeff_ne_zero.mpr hz this
          exact Polynomial.le_natDegree_of_ne_zero hc1
        omega
    exact ⟨h0.trans (ha i), h1.trans (ha i)⟩
  let idx : Fin (2 * L) → Fin L := fun j => ⟨j.1 % L, Nat.mod_lt j.1 (by omega)⟩
  let Gj : Fin (2 * L) → K[X] := dilTwoSideCondK c a G₀.1 G₀'.1
  let M : Fin (2 * L) → K[X] := fun j => tdualModK 1 (Gj j)
  have hGj_props : ∀ j : Fin (2 * L), (Gj j).Monic ∧ (Gj j).natDegree = (c (idx j)).natDegree + m := fun j => by
    dsimp only [Gj, dilTwoSideCondK, idx]
    have hside : (if j.1 < L then G₀.1 else G₀'.1).Monic ∧ (if j.1 < L then G₀.1 else G₀'.1).natDegree = m := by
      split_ifs
      · exact G₀.2
      · exact G₀'.2
    have hcm := (hc (idx j)).1
    have hCGm : (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1)).Monic := hcm.mul hside.1
    have hCGd : (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1)).natDegree = (c (idx j)).natDegree + m := by
      rw [Polynomial.natDegree_mul hcm.ne_zero hside.1.ne_zero, hside.2]
    have hlt : (split0K (a (idx j))).natDegree < (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1)).natDegree := by
      have := (hsp_le (idx j)).1; omega
    have hlt_deg : (split0K (a (idx j))).degree < (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1)).degree := by
      rw [Polynomial.degree_eq_natDegree hCGm.ne_zero]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt)
    exact ⟨hCGm.add_of_left hlt_deg, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hCGd]⟩
  have hM_props : ∀ j : Fin (2 * L), (M j).Monic ∧
      (M j).natDegree = if Polynomial.X ∣ Gj j then (c (idx j)).natDegree + m - 1 else (c (idx j)).natDegree + m := fun j =>
    ⟨tdualModK_monic one_ne_zero (hGj_props j).1.leadingCoeff, by
      rw [tdualModK_natDegree one_ne_zero (hGj_props j).1.leadingCoeff, (hGj_props j).2]⟩
  set R := dilStep2BadModK c a 1 G₀.1 G₀'.1 j₂
  have hBase := dilBaseBadModK_props hc ha
  have hCrossM := dilCrossGcdPolyK_monic c a G₀.1 G₀'.1
  have hCrossD := dilCrossGcdPolyK_natDegree_le hncr
  have hRmon : R.Monic := by
    unfold R dilStep2BadModK
    exact ((hBase.1.mul hCrossM).mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ (fun _ _ =>
        Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)))
  have hRdeg : R.natDegree ≤ (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L ^ 2 * D_cr +
      2 * L * (2 * k + hstar) + 2 * L * (k + D₀) := by
    unfold R dilStep2BadModK; simp only [inv_one, map_one, one_mul]
    have h1 : (∏ j : Fin (2 * L), sqfullPartK (Gj j)).natDegree ≤ 2 * L * (2 * k + hstar) := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _j : Fin (2 * L), (2 * k + hstar) := Finset.sum_le_sum (fun j _ => by
            have hfac := dil_eq_gcd_mul_copPart (hc (idx j)).1 (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1)
            have hgp := dilGcdK_props (hc (idx j)).1 (split0K (a (idx j)))
            have hcop0 : copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1) ≠ 0 := fun h0 =>
              (hGj_props j).1.ne_zero (by change c (idx j) * _ + _ = 0; rw [hfac, h0, mul_zero])
            have hsq := sqfullPartK_mul_natDegree_le hgp.1.ne_zero hcop0
            rw [← hfac] at hsq
            have hgd : (sqfullPartK (copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1))).natDegree ≤ hstar := by
              split_ifs
              · exact (hgood0 (idx j)).1
              · exact (hgood1 (idx j)).1
            have := hgp.2.2.2.1; have := (hc (idx j)).2
            change (sqfullPartK (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)))).natDegree ≤ _
            omega)
        _ = 2 * L * (2 * k + hstar) := by simp
    have h2 : (∏ j : Fin (2 * L), j0SmoothSqfK j₂ (Gj j)).natDegree ≤ 2 * L * (k + D₀) := by
      have hmon_sm : ∀ j : Fin (2 * L), (j0SmoothSqfK j₂ (Gj j)).Monic := fun j =>
        Polynomial.monic_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => hmon_sm j)]
      calc _ ≤ ∑ _j : Fin (2 * L), (k + D₀) := Finset.sum_le_sum (fun j _ => by
            have hfac := dil_eq_gcd_mul_copPart (hc (idx j)).1 (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1)
            have hgp := dilGcdK_props (hc (idx j)).1 (split0K (a (idx j)))
            have hcop0 : copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1) ≠ 0 := fun h0 =>
              (hGj_props j).1.ne_zero (by change c (idx j) * _ + _ = 0; rw [hfac, h0, mul_zero])
            have hsm := j0SmoothSqfK_mul_natDegree_le (j₀ := j₂) hgp.1.ne_zero hcop0
            rw [← hfac] at hsm
            have hgd : (j0SmoothSqfK j₂ (copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1))).natDegree ≤ D₀ := by
              split_ifs
              · exact (hgood0 (idx j)).2.1
              · exact (hgood1 (idx j)).2.1
            have := hgp.2.2.2.1; have := (hc (idx j)).2
            change (j0SmoothSqfK j₂ (c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j)))).natDegree ≤ _
            omega)
        _ = 2 * L * (k + D₀) := by simp
    have hm1 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a * dilCrossGcdPolyK c a G₀.1 G₀'.1 *
      ∏ j : Fin (2 * L), sqfullPartK (Gj j)) (q := ∏ j : Fin (2 * L), j0SmoothSqfK j₂ (Gj j))
    have hm2 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a * dilCrossGcdPolyK c a G₀.1 G₀'.1)
      (q := ∏ j : Fin (2 * L), sqfullPartK (Gj j))
    have hm3 := Polynomial.natDegree_mul_le (p := dilBaseBadModK c a) (q := dilCrossGcdPolyK c a G₀.1 G₀'.1)
    have := hBase.2.1
    change (dilBaseBadModK c a * dilCrossGcdPolyK c a G₀.1 G₀'.1 *
      (∏ j : Fin (2 * L), sqfullPartK (Gj j)) * (∏ j : Fin (2 * L), j0SmoothSqfK j₂ (Gj j))).natDegree ≤ _
    omega
  have hBaseR : dilBaseBadModK c a ∣ R := by
    unfold R dilStep2BadModK; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hCrossR : dilCrossGcdPolyK c a G₀.1 G₀'.1 ∣ R := by
    unfold R dilStep2BadModK; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hsqfR : ∀ j : Fin (2 * L), sqfullPartK (M j) ∣ R := fun j => by
    have h1 := sqfullPartK_tdualModK_dvd (G := Gj j) one_ne_zero (hGj_props j).1.ne_zero
    refine dvd_trans h1 ?_
    unfold R dilStep2BadModK
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _
  have hsmallR : ∀ j : Fin (2 * L), ∀ P ∈ irredSuppK (sqfreePartK (M j)), P.natDegree ≤ j₂ → P ∣ R := fun j P hP hPle => by
    by_cases hPX : P = Polynomial.X
    · subst hPX; exact dvd_trans hBase.2.2.1 hBaseR
    · have hP' : P ∈ irredSuppK (sqfreePartK (Polynomial.C (1 : K)⁻¹ * Gj j)) :=
        (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X one_ne_zero (hGj_props j).1.ne_zero hPX).mp hP
      unfold R dilStep2BadModK
      refine dvd_mul_of_dvd_right (dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))) _
      unfold j0SmoothSqfK; exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hP', hPle⟩)
  set S_lp := (Finset.univ.biUnion (fun j : Fin (2 * L) => irredSuppK (sqfreePartK (M j)))).filter
    (fun P => j₂ < P.natDegree ∧ ¬ (P ∣ R))
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1; exact monic_of_mem_irredSuppK hPm
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1; exact prime_of_mem_irredSuppK hPm
  have hP_in_cop : ∀ (j : Fin (2 * L)) {P : K[X]}, P ∈ irredSuppK (sqfreePartK (M j)) → ¬ (P ∣ R) →
      P ∈ irredSuppK (copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1)) :=
    fun j P hP hPnR => by
      have hPm := monic_of_mem_irredSuppK hP; have hPpr := prime_of_mem_irredSuppK hP
      have hPdM : P ∣ M j := ((mem_irredSuppK_iff (hM_props j).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
      have hPdG : P ∣ Gj j := by
        have h1 : P ∣ Polynomial.C (1 : K)⁻¹ * Gj j := by rw [C_inv_mul_eq_tdualModK 1]; exact dvd_mul_of_dvd_right hPdM _
        simpa using h1
      have hfac := dil_eq_gcd_mul_copPart (hc (idx j)).1 (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1)
      have hgp := dilGcdK_props (hc (idx j)).1 (split0K (a (idx j)))
      have hcop0 : copPartPolyK (c (idx j)) (split0K (a (idx j))) (if j.1 < L then G₀.1 else G₀'.1) ≠ 0 := fun h0 =>
        (hGj_props j).1.ne_zero (by change c (idx j) * _ + _ = 0; rw [hfac, h0, mul_zero])
      change P ∣ c (idx j) * _ + _ at hPdG; rw [hfac] at hPdG
      have hPnd_g : ¬ (P ∣ dilGcdK (c (idx j)) (split0K (a (idx j)))) := fun hdg =>
        hPnR (dvd_trans (dvd_trans (dvd_trans hdg hgp.2.1) (hBase.2.2.2.1 (idx j))) hBaseR)
      exact (mem_irredSuppK_iff hcop0).mpr ⟨hPm, hPpr.irreducible, (hPpr.dvd_or_dvd hPdG).resolve_left hPnd_g⟩
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m + k := fun P hP => by
    obtain ⟨j, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hPd := ((mem_irredSuppK_iff (hM_props j).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hPm).1).2.2
    have hle := Polynomial.natDegree_le_of_dvd hPd (hM_props j).1.ne_zero
    rw [(hM_props j).2] at hle; have := (hc (idx j)).2; split_ifs at hle <;> omega
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m - 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m + k) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨j, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    have hcop := hP_in_cop j hPm (Finset.mem_filter.mp hP).2.2
    by_cases hs : j.1 < L
    · rw [ite_eq_left hs] at hcop; have := (hgood0 (idx j)).2.2.1 P hcop h1; omega
    · rw [ite_eq_right hs] at hcop; have := (hgood1 (idx j)).2.2.1 P hcop h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m - 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ ((m - 1) + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨j, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
      have hcop := hP_in_cop j hPm (Finset.mem_filter.mp hP).2.2
      by_cases hs : j.1 < L
      · rw [ite_eq_left hs] at hcop; have := (hgood0 (idx j)).2.2.2 P hcop h1; omega
      · rw [ite_eq_right hs] at hcop; have := (hgood1 (idx j)).2.2.2 P hcop h1; omega
  have hS_sum_ge : ((m - 1) + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    let j0 : Fin (2 * L) := ⟨0, by omega⟩
    have h1 := largePrimes_sum_ge_of_one_conductor (M₀ := M j0) (R := R) (S_lp := S_lp)
      (hM_props j0).1 hRmon (hsqfR j0) (fun P hP => by
        by_cases hPR : P ∣ R
        · exact Or.inl hPR
        · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨j0, Finset.mem_univ j0, hP⟩, ?_, hPR⟩)
          by_contra hle; push Not at hle; exact hPR (hsmallR j0 P hP hle))
    have hMd := (hM_props j0).2
    have hMd_ge : m - 1 ≤ (M j0).natDegree := by split_ifs at hMd <;> omega
    omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m - 1) (K_gap := K_gap) (m := m + k)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ m - 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ (2 * L) * (m + k) := by
    have h1 : (∑ P ∈ S_lp, P.natDegree) ≤ ∑ j : Fin (2 * L), ∑ P ∈ irredSuppK (sqfreePartK (M j)), P.natDegree := by
      refine (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ?_
      have aux : ∀ s : Finset (Fin (2 * L)), (∑ P ∈ s.biUnion (fun j => irredSuppK (sqfreePartK (M j))), P.natDegree) ≤
          ∑ j ∈ s, ∑ P ∈ irredSuppK (sqfreePartK (M j)), P.natDegree := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert x s hx ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert hx]
          exact ((Nat.le_add_right _ _).trans_eq Finset.sum_union_inter).trans (Nat.add_le_add_left ih _)
      exact aux Finset.univ
    refine h1.trans ?_
    calc _ ≤ ∑ j : Fin (2 * L), (M j).natDegree := Finset.sum_le_sum (fun j _ => by
          have hdvd : (∏ P ∈ irredSuppK (sqfreePartK (M j)), P) ∣ M j := by
            have h1' : (∏ P ∈ irredSuppK (sqfreePartK (M j)), P) = sqfreePartK (M j) := by
              have hU_eq : irredSuppK (sqfreePartK (M j)) = (irredSuppK (M j)).filter (fun P => multK (M j) P = 1) := by
                ext P; simp only [Finset.mem_filter]; exact mem_irredSuppK_sqfreePartK
              rw [hU_eq]; rfl
            rw [h1']; exact ⟨sqfullPartK (M j), monic_eq_sqfreePartK_mul_sqfullPartK (hM_props j).1⟩
          have hle := Polynomial.natDegree_le_of_dvd hdvd (hM_props j).1.ne_zero
          rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hle)
      _ ≤ ∑ _j : Fin (2 * L), (m + k) := Finset.sum_le_sum (fun j _ => by
          rw [(hM_props j).2]; have := (hc (idx j)).2; split_ifs <;> omega)
      _ = (2 * L) * (m + k) := by simp
  have hS_sum_le_4Lm : (∑ P ∈ S_lp, P.natDegree) ≤ (4 * L) * m := hS_sum_le.trans (by nlinarith)
  set α := (m - 1 + 1) / 2; set β := (m - 1) / 2
  have hαβ : α + β = m - 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  -- Split `G₁ ∈ degreeLT K m` as `G₁_base + X * frobNormMapK x` (`G₁_base ∈ degreeLT K 1`, `x ∈ subBoxK α β 0`)
  have hdecomp : dilGramInnerEvenK c a m G₀.1 G₀'.1 =
      ∑ G₁_base : Polynomial.degreeLT K 1, ∑ x ∈ subBoxK α β 0,
        (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
        (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) := by
    unfold dilGramInnerEvenK
    have hbij : (∑ G₁ : Polynomial.degreeLT K m,
        (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)) *
        (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2))) =
      ∑ p : Polynomial.degreeLT K 1 × Polynomial.degreeLT K (m - 1),
        (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (p.1.1 + Polynomial.X * p.2.1) + split1K (a i)) ^ 2)) *
        (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (p.1.1 + Polynomial.X * p.2.1) + split1K (a i)) ^ 2)) := by
      symm
      refine Finset.sum_bij (fun p _ => ⟨p.1.1 + Polynomial.X * p.2.1, by
        have h1m : (1 : ℕ) ≤ m := by omega
        refine Submodule.add_mem _ (Polynomial.mem_degreeLT.mpr (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.1.2)
          (WithBot.coe_le_coe.mpr h1m))) ?_
        by_cases h0 : p.2.1 = 0
        · rw [h0, mul_zero]; exact Polynomial.mem_degreeLT.mpr (by simp)
        · exact mem_degreeLTK_of_natDegree_lt (by
            rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
            have := natDegree_lt_of_mem_degreeLTK p.2.2 h0; omega)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ _ p₂ _ heq => by
          have hval : p₁.1.1 + Polynomial.X * p₁.2.1 = p₂.1.1 + Polynomial.X * p₂.2.1 := congrArg Subtype.val heq
          have h0 : p₁.1.1.coeff 0 = p₂.1.1.coeff 0 := by
            have := congrArg (fun f : K[X] => f.coeff 0) hval
            simpa [Polynomial.coeff_X_mul_zero] using this
          have h1eq : p₁.1 = p₂.1 := Subtype.ext (by
            ext d
            cases d with
            | zero => exact h0
            | succ d =>
              have h1d : (1 : ℕ) ≤ d + 1 := by omega
              rw [Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p₁.1.2) (WithBot.coe_le_coe.mpr h1d)),
                Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p₂.1.2) (WithBot.coe_le_coe.mpr h1d))])
          have h2eq : p₁.2 = p₂.2 := Subtype.ext (mul_left_cancel₀ Polynomial.X_ne_zero (add_left_cancel (h1eq ▸ hval)))
          exact Prod.ext h1eq h2eq)
        (fun G₁ _ => by
          set c0 : K[X] := Polynomial.C (G₁.1.coeff 0)
          set q : K[X] := G₁.1 /ₘ Polynomial.X
          have hdiv : c0 + Polynomial.X * q = G₁.1 := by
            have hmod : G₁.1 %ₘ Polynomial.X = c0 := by
              rw [Polynomial.modByMonic_X]; simp [c0, Polynomial.eval_eq_sum_range, Polynomial.coeff_zero_eq_eval_zero]
            have h := Polynomial.modByMonic_add_div G₁.1 Polynomial.X
            rw [hmod] at h; exact h
          have hc0m : c0 ∈ Polynomial.degreeLT K 1 := Polynomial.mem_degreeLT.mpr (lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (by decide)))
          have hqm : q ∈ Polynomial.degreeLT K (m - 1) := by
            by_cases hq0 : q = 0
            · rw [hq0]; exact Polynomial.mem_degreeLT.mpr (by simp)
            · have hG10 : G₁.1 ≠ 0 := fun h0 => hq0 (by simp [q, h0])
              have hlt := natDegree_lt_of_mem_degreeLTK G₁.2 hG10
              have hXq : (Polynomial.X * q).natDegree ≤ G₁.1.natDegree := by
                have h := congrArg Polynomial.natDegree (show Polynomial.X * q = G₁.1 - c0 by linear_combination hdiv)
                rw [h]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le le_rfl (by
                  rw [Polynomial.natDegree_C]; exact Nat.zero_le _))
              rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X] at hXq
              exact mem_degreeLTK_of_natDegree_lt (by omega)
          exact ⟨(⟨c0, hc0m⟩, ⟨q, hqm⟩), Finset.mem_univ _, Subtype.ext hdiv⟩)
        (fun _ _ => rfl)
    rw [hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun G₁_base _ => ?_)
    symm
    refine Finset.sum_bij (fun x hx => ⟨frobNormMapK x, by rwa [← hαβ, ← mem_subBoxK_zero_iff_frobNormMapK_mem hbal]⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ _ x₂ _ heq => frobNormMapK_injective (congrArg Subtype.val heq))
      (fun rem _ => ⟨splitPairK rem.1,
        (mem_subBoxK_zero_iff_frobNormMapK_mem hbal _).mpr (by rw [frobNormMapK_splitPairK, hαβ]; exact rem.2),
        Subtype.ext (frobNormMapK_splitPairK rem.1)⟩)
      (fun _ _ => rfl)
  -- Bound each `G₁_base` slice uniformly by `vdcPowConst (4 * L) (2 * L) (4 * L) / m^4 * q^{m - 1}`
  have hslice : ∀ G₁_base : Polynomial.degreeLT K 1,
      |(∑ x ∈ subBoxK α β 0,
        (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
        (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) : ℝ)| /
        (qK K : ℝ) ^ (m - 1) ≤ vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := fun G₁_base => by
    have hCnn : 0 ≤ vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
      unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    by_cases hkill : ∃ j : Fin (2 * L), Polynomial.X ∣ Gj j ∧ Polynomial.X ∣ c (idx j) * G₁_base.1 + split1K (a (idx j))
    · obtain ⟨j, hXG, hXw⟩ := hkill
      have hzero : ∀ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
          (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) = 0 := fun x _ => by
        have hXtot : Polynomial.X ∣ c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j)) := by
          rw [show c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j)) =
            (c (idx j) * G₁_base.1 + split1K (a (idx j))) + Polynomial.X * (c (idx j) * frobNormMapK x) by ring]
          exact dvd_add hXw (dvd_mul_right _ _)
        have hmu0 : muK ((c (idx j) * (if j.1 < L then G₀.1 else G₀'.1) + split0K (a (idx j))) ^ 2 +
            Polynomial.X * (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) ^ 2) = 0 := by
          have h1 := muK_tdual_star_dvd_K (G := Gj j) (F₁ := c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x))
            (w := split1K (a (idx j))) hXG one_ne_zero
          rw [ite_eq_left hXtot] at h1; exact h1
        by_cases hs : j.1 < L
        · rw [ite_eq_left hs] at hmu0
          exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (idx j)) hmu0) _
        · rw [ite_eq_right hs] at hmu0
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (idx j)) hmu0)
      have hsum0 : (∑ x ∈ subBoxK α β 0,
          ((∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
          (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) : ℝ)) = 0 := by
        refine Finset.sum_eq_zero (fun x hx => by exact_mod_cast hzero x hx)
      rw [hsum0, abs_zero, zero_div]; exact hCnn
    · push Not at hkill
      let s : Fin (2 * L) → K[X] := fun j =>
        if Polynomial.X ∣ Gj j then Polynomial.X * c (idx j) else Polynomial.X ^ 2 * c (idx j)
      let b : Fin (2 * L) → K[X] := fun j =>
        if Polynomial.X ∣ Gj j then c (idx j) * G₁_base.1 + split1K (a (idx j))
        else Polynomial.X * (c (idx j) * G₁_base.1 + split1K (a (idx j)))
      have hterm_eq : ∀ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
          (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) =
          ∏ j : Fin (2 * L), muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) := fun x _ => by
        have hsplit2L : ∀ f : Fin (2 * L) → ℤ,
            (∏ j : Fin (2 * L), f j) =
              (∏ i : Fin L, f ⟨i.1, by omega⟩) * (∏ i : Fin L, f ⟨i.1 + L, by omega⟩) := fun f => by
          have hdisj : Disjoint (Finset.univ.image (fun i : Fin L => (⟨i.1, by omega⟩ : Fin (2 * L))))
              (Finset.univ.image (fun i : Fin L => (⟨i.1 + L, by omega⟩ : Fin (2 * L)))) := by
            rw [Finset.disjoint_left]; intro y hy1 hy2
            obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hy1
            obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp hy2
            have := congrArg Fin.val heq; dsimp only at this; omega
          have hunion : (Finset.univ : Finset (Fin (2 * L))) =
              Finset.univ.image (fun i : Fin L => (⟨i.1, by omega⟩ : Fin (2 * L))) ∪
              Finset.univ.image (fun i : Fin L => (⟨i.1 + L, by omega⟩ : Fin (2 * L))) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff, true_and]
            by_cases hj : j.1 < L
            · exact Or.inl ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
            · exact Or.inr ⟨⟨j.1 - L, by omega⟩, Fin.ext (by dsimp only; omega)⟩
          rw [hunion, Finset.prod_union hdisj]
          congr 1
          · exact Finset.prod_image (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          · exact Finset.prod_image (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
        have hfactor : ∀ j : Fin (2 * L),
            muK ((Gj j) ^ 2 + Polynomial.X * (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) ^ 2) =
            - muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) := fun j => by
          by_cases hXG : Polynomial.X ∣ Gj j
          · have hXn : ¬ (Polynomial.X ∣ c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) := fun hd => by
              apply hkill j hXG
              have heq : c (idx j) * G₁_base.1 + split1K (a (idx j)) =
                  (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) -
                  Polynomial.X * (c (idx j) * frobNormMapK x) := by ring
              rw [heq]; exact dvd_sub hd (dvd_mul_right _ _)
            have h1 := muK_tdual_star_dvd_K (G := Gj j) (F₁ := c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x))
              (w := split1K (a (idx j))) hXG one_ne_zero
            rw [ite_eq_right hXn, map_one, one_mul, one_mul] at h1
            refine h1.trans (congrArg Neg.neg (congrArg muK ?_))
            dsimp only [s, b, M, tdualModK]; rw [ite_eq_left hXG, ite_eq_left hXG, ite_eq_left hXG, inv_one, map_one, one_mul]; ring
          · have h1 := muK_tdual_sharp_K (G := Gj j) (F₁ := c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x))
              (w := split1K (a (idx j))) hXG one_ne_zero
            rw [map_one, one_mul, one_mul] at h1
            refine h1.trans (congrArg Neg.neg (congrArg muK ?_))
            dsimp only [s, b, M, tdualModK]; rw [ite_eq_right hXG, ite_eq_right hXG, ite_eq_right hXG, inv_one, map_one, one_mul]; ring
        have hLHS_eq : (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
            (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) =
            ∏ j : Fin (2 * L), muK ((Gj j) ^ 2 + Polynomial.X * (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) ^ 2) := by
          rw [hsplit2L]
          refine congrArg₂ HMul.hMul ?_ ?_
          · refine Finset.prod_congr rfl (fun i _ => ?_)
            have hmod : idx ⟨i.1, by omega⟩ = i := Fin.ext (Nat.mod_eq_of_lt i.2)
            have hG : Gj ⟨i.1, by omega⟩ = c i * G₀.1 + split0K (a i) := by
              change c (idx ⟨i.1, by omega⟩) * (if i.1 < L then G₀.1 else G₀'.1) + split0K (a (idx ⟨i.1, by omega⟩)) = _
              rw [hmod, ite_eq_left i.2]
            rw [hG, hmod]
          · refine Finset.prod_congr rfl (fun i _ => ?_)
            have hmod : idx ⟨i.1 + L, by omega⟩ = i := Fin.ext (by
              dsimp only [idx]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2])
            have hG : Gj ⟨i.1 + L, by omega⟩ = c i * G₀'.1 + split0K (a i) := by
              change c (idx ⟨i.1 + L, by omega⟩) * (if i.1 + L < L then G₀.1 else G₀'.1) + split0K (a (idx ⟨i.1 + L, by omega⟩)) = _
              rw [hmod, ite_eq_right (by omega)]
            rw [hG, hmod]
        rw [hLHS_eq]
        calc (∏ j : Fin (2 * L), muK ((Gj j) ^ 2 + Polynomial.X * (c (idx j) * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a (idx j))) ^ 2))
            = ∏ j : Fin (2 * L), (-1 : ℤ) * muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) :=
              Finset.prod_congr rfl (fun j _ => by rw [hfactor j]; ring)
          _ = (-1 : ℤ) ^ (2 * L) * ∏ j : Fin (2 * L), muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ = ∏ j : Fin (2 * L), muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) := by
              rw [pow_mul]; norm_num
      let sys : DilatedSubBoxSystemK K :=
        { J := 2 * L
          hJ := by omega
          α := α
          β := β
          hbal := hbal
          j₀ := j₂
          M := M
          s := s
          b := b
          ε := fun j => oddInfSignK K (M j).natDegree
          hMm := fun j => (hM_props j).1
          hε := fun j => by unfold oddInfSignK; exact abs_signZ2_31 _
          hsingle := fun x hx j => by
            have hfn : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1) := by
              rw [← hαβ]; exact (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx
            have hG1b_deg : G₁_base.1.natDegree = 0 := by
              by_cases hz : G₁_base.1 = 0; · simp [hz]
              · have := natDegree_lt_of_mem_degreeLTK G₁_base.2 hz; omega
            have hAdeg : (s j * frobNormMapK x + b j).natDegree ≤ (M j).natDegree := by
              rw [(hM_props j).2]
              dsimp only [s, b]; split_ifs
              · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                · by_cases hx0 : frobNormMapK x = 0
                  · rw [hx0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
                  · have hlt := natDegree_lt_of_mem_degreeLTK hfn hx0
                    exact Polynomial.natDegree_mul_le.trans (by
                      have := Polynomial.natDegree_mul_le (p := Polynomial.X) (q := c (idx j))
                      rw [Polynomial.natDegree_X] at this; omega)
                · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by have := (hsp_le (idx j)).2; omega))
                  exact Polynomial.natDegree_mul_le.trans (by rw [hG1b_deg]; omega)
              · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
                · by_cases hx0 : frobNormMapK x = 0
                  · rw [hx0, mul_zero, Polynomial.natDegree_zero]; exact Nat.zero_le _
                  · have hlt := natDegree_lt_of_mem_degreeLTK hfn hx0
                    exact Polynomial.natDegree_mul_le.trans (by
                      have := Polynomial.natDegree_mul_le (p := Polynomial.X ^ 2) (q := c (idx j))
                      rw [Polynomial.natDegree_X_pow] at this; omega)
                · exact Polynomial.natDegree_mul_le.trans (by
                    rw [Polynomial.natDegree_X]
                    have hadd : (c (idx j) * G₁_base.1 + split1K (a (idx j))).natDegree ≤ (c (idx j)).natDegree + m - 1 :=
                      (Polynomial.natDegree_add_le _ _).trans
                        (max_le (Polynomial.natDegree_mul_le.trans (by rw [hG1b_deg]; omega)) (by have := (hsp_le (idx j)).2; omega))
                    omega)
            have hMpos : 1 ≤ (M j).natDegree := by rw [(hM_props j).2]; split_ifs <;> omega
            have h1 := single_crt_split_of_sign_K (M := M j) (u := 0) (hM_props j).1
              (splitPairK (s j * frobNormMapK x + b j)) (oddInfSignK K (M j).natDegree)
              (fun W hcop hW => by
                rw [frobNormMapK_splitPairK, add_zero] at hcop hW ⊢
                exact muK_frob_single_odd hMpos hAdeg (hM_props j).1 rfl hcop hW)
            simpa only [frobNormMapK_splitPairK, add_zero, chiDilMulPK] using h1
          R := R
          hRm := hRmon
          hRdeg := by omega
          hsqfR := hsqfR
          hPR_s := fun j P _ hIrr hPnR hPs => by
            have hPpr := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
            have hPnX : ¬ (P ∣ Polynomial.X) := fun hX => hPnR (dvd_trans hX (dvd_trans hBase.2.2.1 hBaseR))
            have hPnc : ¬ (P ∣ c (idx j)) := fun hc' => hPnR (dvd_trans hc' (dvd_trans (hBase.2.2.2.1 (idx j)) hBaseR))
            dsimp only [s] at hPs; split_ifs at hPs
            · rcases hPpr.dvd_or_dvd hPs with hX | hc'; exact hPnX hX; exact hPnc hc'
            · rcases hPpr.dvd_or_dvd hPs with hX2 | hc'; exact hPnX (hPpr.dvd_of_dvd_pow hX2); exact hPnc hc'
          hcompat := fun P hIrr hPm hPnR j₁ j₂ h1 h2 => by
            have hP1 : P ∣ M j₁ := ((mem_irredSuppK_iff (hM_props j₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h1).1).2.2
            have hP2 : P ∣ M j₂ := ((mem_irredSuppK_iff (hM_props j₂).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h2).1).2.2
            have hres := (dil_step2_compat_and_sep (fun i => (hc i).1) hndeg one_ne_zero G₀.1 G₀'.1 G₁_base.1
              (fun j => (hGj_props j).1.ne_zero) hBaseR hCrossR hPm hIrr hPnR hP1 hP2).1
            simpa only [inv_one, map_one, one_mul] using hres
          hsep := fun P hPm hIrr hPnR j₁ j₂ hne h1 h2 => by
            have hP1 : P ∣ M j₁ := ((mem_irredSuppK_iff (hM_props j₁).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h1).1).2.2
            have hP2 : P ∣ M j₂ := ((mem_irredSuppK_iff (hM_props j₂).1.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp h2).1).2.2
            have hres := (dil_step2_compat_and_sep (fun i => (hc i).1) hndeg one_ne_zero G₀.1 G₀'.1 G₁_base.1
              (fun j => (hGj_props j).1.ne_zero) hBaseR hCrossR hPm hIrr hPnR hP1 hP2).2 hne
            simpa only [inv_one, map_one, one_mul] using hres
          T := T
          hTsub := hTsub
          hTge := by rwa [hαβ]
          hTlt := by rwa [hαβ]
          hT1 := hT1
          hrest_cap := by rwa [hαβ] }
      have ht_le : sys.Bs.length ≤ 4 * L := by
        change (greedyBinPackK (α + β - j₂) (S_lp \ T).toList).length ≤ 4 * L
        rw [hαβ]
        have h1 := card_greedyBinPackK_le_two_mul_M (m := m + k) (mBox := m - 1) (j₀ := j₂) (M_cnt := 2 * L)
          (by omega) hTsub (by omega) hS_mon hS_sum_le hTge (by
            have hsub : (m + k) - (m - 1) + j₂ = k + 1 + j₂ := by omega
            rw [hsub]; simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
        exact h1.trans_eq (by ring)
      have hsumB : (∑ r : Fin sys.Bs.length, (irredSuppK (sys.Bs[r.1])).card) ≤ (4 * L) * m :=
        (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le_4Lm
      have hQirred : irredSuppK sys.Qstar = T :=
        prod_monic_primes_irredSuppK_eq_31b T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
      have hQdeg : sys.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
        Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
      have hωm : (irredSuppK sys.Qstar).card ≤ (4 * L) * m := by
        rw [hQirred]
        calc T.card = ∑ _P ∈ T, 1 := by simp
          _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
          _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
          _ ≤ (4 * L) * m := hS_sum_le_4Lm
      have hRterm : (qK K : ℝ) ^ (-((α + β - 2 * R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
        refine le_trans ?_ hqmb16
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
      have hbr : ((irredSuppK sys.Qstar).card ≤ 2 ∧ K_gap ≤ (α + β) - sys.Qstar.natDegree ∧
            (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
          (48 ≤ α + β ∧ (α + β) / 6 - 1 ≤ (α + β) - sys.Qstar.natDegree ∧
            ((2 : ℝ) ^ (3 * (4 * L) + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
            (qK K : ℝ) ^ (-(((α + β) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
        rcases hTcase with ⟨hTc, hTgap⟩ | hT56
        · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg, hαβ]; omega, hqK⟩
        · exact Or.inr ⟨by omega, by rw [hQdeg, hαβ]; omega,
            by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16,
            by rw [hαβ]; exact hqmb16⟩
      have hmain := dilated_subbox_avg_le_pow (K := K) (t_max := 4 * L) (M_cnt := 4 * L) (A := 4)
        (E_A := E₂) (m := m) (K_gap := K_gap) sys hsmallR (by omega) (by omega) ht_le
        (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
        hsumB hωm hqj2 hRterm hbr
      have hsum_eq : (∑ x ∈ subBoxK α β 0,
          ((∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
          (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) : ℝ)) =
          ∑ x ∈ subBoxK α β 0, ((∏ j : Fin (2 * L), muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) : ℤ) : ℝ) := by
        refine Finset.sum_congr rfl (fun x hx => by exact_mod_cast hterm_eq x hx)
      rw [hsum_eq, ← hαβ]; exact hmain
  rw [hdecomp, Int.cast_sum]
  calc |(∑ G₁_base : Polynomial.degreeLT K 1,
          ((∑ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
            (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) : ℤ) : ℝ))| / (qK K : ℝ) ^ m
      ≤ (∑ G₁_base : Polynomial.degreeLT K 1,
          |(∑ x ∈ subBoxK α β 0,
            ((∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) *
            (∏ i : Fin L, muK ((c i * G₀'.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * (G₁_base.1 + Polynomial.X * frobNormMapK x) + split1K (a i)) ^ 2)) : ℝ))|) / (qK K : ℝ) ^ m := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        simpa only [Int.cast_sum, Int.cast_mul] using Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ _G₁_base : Polynomial.degreeLT K 1, (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ (m - 1)) / (qK K : ℝ) ^ m := by
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum (fun G₁_base _ => ?_)) (by positivity)
        have hs := hslice G₁_base; rwa [div_le_iff₀ (by positivity)] at hs
    _ = vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, card_degreeLTK, pow_one, nsmul_eq_mul]
        have hqm : (qK K : ℝ) ^ m = (qK K : ℝ) * (qK K : ℝ) ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        rw [hqm]; field_simp [hqpos.ne']


/-- **Dilated Even Gram `L²` Bound** given a cross-GCD bad-pair density `B_cross / m^4`. -/
theorem dil_gram_l2_even_le_pow {L E₂ m k H_a j₂ K_gap D_cr hstar D₀ : ℕ}
    {c a : Fin L → K[X]} (hL : 1 ≤ L)
    (hc : ∀ i, (c i).Monic ∧ (c i).natDegree ≤ k)
    (ha : ∀ i, (a i).natDegree ≤ H_a)
    (hndeg : ∀ i j, i ≠ j → (c j) ^ 2 * a i + (c i) ^ 2 * a j ≠ 0)
    (hm49 : 49 ≤ m) (hmH : H_a + 1 < m) (hkm : k ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : (1 + L * k + 2 * L ^ 2 * (k + H_a)) + L ^ 2 * D_cr + 2 * L * (2 * k + hstar) + 2 * L * (k + D₀) ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (k + 1 + j₂) ≤ m + k)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * ((2 * L : ℕ) : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {B_cross : ℝ}
    (hcross_dens :
      letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
      (((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
          (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤
        B_cross / (m : ℝ) ^ 4) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
    let S₀ : Finset (MonicDegK K m) := Finset.univ
    let E₀ := S₀.filter (fun G₀ => isBadDilColEvenK c a m j₂ K_gap hstar D₀ k G₀.1)
    let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
      fun G₁ G₀ => ∏ i : Fin L, muK ((c i * G₀.1 + split0K (a i)) ^ 2 + Polynomial.X * (c i * G₁.1 + split1K (a i)) ^ 2)
    (∑ G₁ ∈ S₁, (∑ G₀ ∈ S₀ \ E₀, (M G₁ G₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (B_cross + vdcPowConst (4 * L) (2 * L) (4 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set G₀set := S₀ \ E₀
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  rw [gram_l2_expand_eq S₁ G₀set M, hS₁card, hS₀card]
  have hinner_eq : ∀ G₀ G₀' : MonicDegK K m,
      (∑ G₁ ∈ S₁, (M G₁ G₀ : ℝ) * (M G₁ G₀' : ℝ)) = (dilGramInnerEvenK c a m G₀.1 G₀'.1 : ℝ) := fun G₀ G₀' => by
    unfold dilGramInnerEvenK M; rw [Int.cast_sum]; refine Finset.sum_congr rfl (fun G₁ _ => by rw [Int.cast_mul])
  simp_rw [hinner_eq]; rw [← Finset.sum_product']
  set Pbad := (G₀set ×ˢ G₀set).filter (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)
  set Pgood := (G₀set ×ˢ G₀set).filter (fun p => ¬ HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)
  rw [(Finset.sum_filter_add_sum_filter_not (G₀set ×ˢ G₀set)
    (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)
    (fun p => (dilGramInnerEvenK c a m p.1.1 p.2.1 : ℝ))).symm, add_div]
  have hbad_le : (∑ p ∈ Pbad, (dilGramInnerEvenK c a m p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ B_cross / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (dilGramInnerEvenK c a m p.1.1 p.2.1 : ℝ)) ≤ (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ p ∈ Pbad, |(dilGramInnerEvenK c a m p.1.1 p.2.1 : ℝ)| := Finset.sum_le_sum (fun p _ => le_abs_self _)
        _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have := abs_dilGramInnerEvenK_div_le_one c a m p.1.1 p.2.1; rwa [div_le_one (by positivity)] at this)
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1) := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ ((((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
            (fun p => HasBadDilCrossGcdK c a D_cr p.1.1 p.2.1)).card : ℝ)) / ((qK K : ℝ) ^ m) ^ 2 :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
      _ ≤ B_cross / (m : ℝ) ^ 4 := hcross_dens
  have hgood_le : (∑ p ∈ Pgood, (dilGramInnerEvenK c a m p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (dilGramInnerEvenK c a m p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      have hg1 : ¬ isBadDilColEvenK c a m j₂ K_gap hstar D₀ k p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadDilColEvenK c a m j₂ K_gap hstar D₀ k p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have havg := dil_good_pair_gram_even_le_pow hL hc ha hndeg hm49 hmH hkm hK1 hjK hKm hE hR_sum
        hpack_fit hqj2 hqK hW16 hqmb16 hg1 hg2 hncr
      rw [div_le_iff₀ (by positivity)] at havg; exact (le_abs_self _).trans havg
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ m) ^ 2 := by
      have h1 : Pgood.card ≤ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).card := Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_monicDegK, ← sq] at h1; exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := by
      unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2) * (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ B_cross / (m : ℝ) ^ 4 + vdcPowConst (4 * L) (2 * L) (4 * L) / (m : ℝ) ^ 4 := add_le_add hbad_le hgood_le
    _ = (B_cross + vdcPowConst (4 * L) (2 * L) (4 * L)) / (m : ℝ) ^ 4 := by ring


end DilatedStep2

end Char2Chowla.Part31c2
