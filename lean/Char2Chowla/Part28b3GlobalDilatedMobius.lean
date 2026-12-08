/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part25c2FAPSliceAndBijections
import Char2Chowla.Part28b2DilatedAPVdC

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 28b3: Global Dilated-Shift Möbius Chowla Over `(ZMod 2)[X]`

Author: nap

Closes the **Global Dilated-Shift Möbius Chowla Theorem** for all `L ≥ 1`, arbitrary injective
shifts `h : Fin L → (ZMod 2)[X]`, and arbitrary compatible monic dilation tuples `d : Fin L → (ZMod 2)[X]`
with `3 * deg(tupleLcm d) ≤ n / 2`:
1. `dilatedApFibreL1` and `dilatedApCorr` on the CRT progression `D^2 ∣ F - r`.
2. Odd and even Frobenius-norm coset bijections (`dilated_ap_odd_fibre_avg_le_vdc`,
   `dilated_ap_even_fibre_avg_le_vdc`) plugging directly into `Part25c2F.ap_unified_slice_L1`
   with `S = Q_fn = D = tupleLcm d`.
3. Headline theorems:
   - `thm_global_dilated_ap_chowla`: uniform `O_{L,h}((deg D + 1) / n)` bound on `dilatedApFibreL1`.
   - `thm_global_dilated_ap_chowla_corr`: uniform `O_{L,h}((deg D + 1) / n)` bound on `|dilatedApCorr|`.
   - `thm_global_dilated_mobius_explicit`: explicit `G ∈ MonicDeg (n - 2 * deg D)` correlation bound
     for `∏ i, μ((D /ₘ d i)^2 * G + (r + h i) /ₘ (d i)^2)`.

Every declaration is `≤ 160` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part28b3

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part24a1
open Char2Chowla.Part24b1A
open Char2Chowla.Part24b1
open Char2Chowla.Part24b2A
open Char2Chowla.Part24b2B2
open Char2Chowla.Part24b2C
open Char2Chowla.Part24b2CR
open Char2Chowla.Part24b2CS
open Char2Chowla.Part25a2
open Char2Chowla.Part25c1
open Char2Chowla.Part25c2ASub
open Char2Chowla.Part25c2A
open Char2Chowla.Part25c2B
open Char2Chowla.Part25c2C
open Char2Chowla.Part25c2D2
open Char2Chowla.Part25c2E
open Char2Chowla.Part25c2F
open Char2Chowla.Part28a1
open Char2Chowla.Part28b1
open Char2Chowla.Part28b2
open scoped Classical

/-! ## §1. Square-Modulus Frobenius Split Identities & `dilatedApFibreL1` -/

/-- For any polynomial `D`, `D^2 ∣ F - r` iff `D ∣ split0 F + split0 r` and `D ∣ split1 F + split1 r`. -/
theorem sq_dvd_sub_iff_split (D F r : (ZMod 2)[X]) :
    D ^ 2 ∣ (F - r) ↔
      D ∣ (Char2Chowla.Part5.split0 F + Char2Chowla.Part5.split0 r) ∧
      D ∣ (Char2Chowla.Part5.split1 F + Char2Chowla.Part5.split1 r) := by
  have heq : F - r = (Char2Chowla.Part5.split0 F + Char2Chowla.Part5.split0 r) ^ 2 +
      Polynomial.X * (Char2Chowla.Part5.split1 F + Char2Chowla.Part5.split1 r) ^ 2 := by
    rw [Char2Chowla.Part17c.char2_sub_eq_add, CharTwo.add_sq, CharTwo.add_sq]
    conv_lhs => rw [Char2Chowla.Part5.frobenius_split_exists F, Char2Chowla.Part5.frobenius_split_exists r]
    ring
  rw [heq]; exact sq_dvd_frobNorm_iff D _ _

/-- Exact dilated Frobenius quotient identity: if `d_i` is monic and divides `F₀ + split0 (h i)` and
`F₁ + split1 (h i)`, then `(F₀^2 + X * F₁^2 + h i) /ₘ d_i^2 = ((F₀ + split0 (h i)) /ₘ d_i)^2 + X * ((F₁ + split1 (h i)) /ₘ d_i)^2`. -/
theorem dilated_div_eq_frob {d_i F₀ F₁ hi : (ZMod 2)[X]} (hdm : d_i.Monic)
    (h0 : d_i ∣ F₀ + Char2Chowla.Part5.split0 hi) (h1 : d_i ∣ F₁ + Char2Chowla.Part5.split1 hi) :
    (F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + hi) /ₘ (d_i ^ 2) =
      ((F₀ + Char2Chowla.Part5.split0 hi) /ₘ d_i) ^ 2 +
        Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 hi) /ₘ d_i) ^ 2 := by
  have hdiv0 := Polynomial.modByMonic_add_div (F₀ + Char2Chowla.Part5.split0 hi) d_i
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr h0, zero_add] at hdiv0
  have hdiv1 := Polynomial.modByMonic_add_div (F₁ + Char2Chowla.Part5.split1 hi) d_i
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr h1, zero_add] at hdiv1
  have hsum : F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + hi =
      d_i ^ 2 * (((F₀ + Char2Chowla.Part5.split0 hi) /ₘ d_i) ^ 2 +
        Polynomial.X * ((F₁ + Char2Chowla.Part5.split1 hi) /ₘ d_i) ^ 2) := by
    have hsp : F₀ ^ 2 + Polynomial.X * F₁ ^ 2 + hi =
        (F₀ + Char2Chowla.Part5.split0 hi) ^ 2 + Polynomial.X * (F₁ + Char2Chowla.Part5.split1 hi) ^ 2 := by
      rw [CharTwo.add_sq, CharTwo.add_sq]
      conv_lhs => rw [Char2Chowla.Part5.frobenius_split_exists hi]
      ring
    rw [hsp, mul_add, ← mul_pow, hdiv0, ← mul_assoc, mul_comm (d_i ^ 2), mul_assoc, ← mul_pow, hdiv1]
  rw [hsum, Polynomial.mul_divByMonic_cancel_left _ (hdm.pow 2)]

/-- Dilated AP fibre `L¹` average over `{F ∈ MonicDeg n : D^2 ∣ F - r}` sliced by `F₁ = split1 F`. -/
noncomputable def dilatedApFibreL1 {L : ℕ} (h d : Fin L → (ZMod 2)[X]) (n : ℕ) (D r : (ZMod 2)[X]) : ℝ :=
  (1 / (2 : ℝ) ^ (n - (D ^ 2).natDegree)) *
    ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))|

/-- Dilated AP correlation average over `{F ∈ MonicDeg n : D^2 ∣ F - r}`. -/
noncomputable def dilatedApCorr {L : ℕ} (h d : Fin L → (ZMod 2)[X]) (n : ℕ) (D r : (ZMod 2)[X]) : ℝ :=
  (1 / (2 : ℝ) ^ (n - (D ^ 2).natDegree)) *
    ∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r)),
      ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)

theorem dilatedApFibreL1_nonneg {L : ℕ} (h d : Fin L → (ZMod 2)[X]) (n : ℕ) (D r : (ZMod 2)[X]) :
    0 ≤ dilatedApFibreL1 h d n D r :=
  mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))

private theorem abs_prod_dilated_mu_le_one {L : ℕ} (h d : Fin L → (ZMod 2)[X]) (F : (ZMod 2)[X]) :
    |((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]; exact_mod_cast (by
    have aux : ∀ s : Finset (Fin L), |∏ i ∈ s, Char2Chowla.Part5.muZMod2 ((F + h i) /ₘ (d i) ^ 2)| ≤ 1 := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.prod_insert hx, abs_mul]
        have h1 : |Char2Chowla.Part5.muZMod2 ((F + h x) /ₘ (d x) ^ 2)| ≤ 1 := by
          unfold Char2Chowla.Part5.muZMod2; simp only [UniqueFactorizationMonoid.moebius]; split_ifs <;> simp
        nlinarith [abs_nonneg (Char2Chowla.Part5.muZMod2 ((F + h x) /ₘ (d x) ^ 2)),
          abs_nonneg (∏ i ∈ s, Char2Chowla.Part5.muZMod2 ((F + h i) /ₘ (d i) ^ 2))]
    exact aux Finset.univ : |∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F + h i) /ₘ (d i) ^ 2)| ≤ 1)

theorem abs_dilatedApCorr_le_dilatedApFibreL1 {L : ℕ} (h d : Fin L → (ZMod 2)[X])
    (n : ℕ) (D r : (ZMod 2)[X]) :
    |dilatedApCorr h d n D r| ≤ dilatedApFibreL1 h d n D r := by
  unfold dilatedApCorr dilatedApFibreL1
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (n - (D ^ 2).natDegree))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpart : (∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r)),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)) =
      ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
        ∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) := by
    rw [← Finset.sum_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr (fun F h1 h2 =>
      hxy (Subtype.ext ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))))]
    refine Finset.sum_congr (by
      ext F; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]; constructor
      · intro hD
        have hlt : (Char2Chowla.Part5.split1 F.1).degree < ((n / 2 + 1 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split1_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        exact ⟨⟨Char2Chowla.Part5.split1 F.1, Polynomial.mem_degreeLT.mpr hlt⟩, hD, rfl⟩
      · rintro ⟨_, hD, _⟩; exact hD) (fun _ _ => rfl)
  rw [hpart]; exact Finset.abs_sum_le_sum_abs _ _

theorem dilatedApFibreL1_le_one {L : ℕ} (h d : Fin L → (ZMod 2)[X]) {n : ℕ} {D r : (ZMod 2)[X]}
    (hD : D.Monic) (hDn : 2 * D.natDegree ≤ n) : dilatedApFibreL1 h d n D r ≤ 1 := by
  have hD2m : (D ^ 2).Monic := hD.pow 2
  have hD2n : (D ^ 2).natDegree ≤ n := by rw [Polynomial.natDegree_pow]; omega
  unfold dilatedApFibreL1
  have hterm : ∀ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| ≤
      (((Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card : ℝ) := fun F₁ =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun F _ => abs_prod_dilated_mu_le_one h d F.1)).trans_eq (by simp))
  have hpart : (∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
      ((Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card) =
      ((Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r))).card := by
    rw [← Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_left.mpr (fun F h1 h2 =>
      hxy (Subtype.ext ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))))]
    refine congrArg Finset.card (by
      ext F; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]; constructor
      · rintro ⟨_, hD1, _⟩; exact hD1
      · intro hD1
        have hlt : (Char2Chowla.Part5.split1 F.1).degree < ((n / 2 + 1 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split1_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        exact ⟨⟨Char2Chowla.Part5.split1 F.1, Polynomial.mem_degreeLT.mpr hlt⟩, hD1, rfl⟩)
  have hcard_ap : ((Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r))).card = 2 ^ (n - (D ^ 2).natDegree) := by
    have hrew : ((Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r))) =
        (Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (r + 1 * F.1)) := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul]
      rw [Char2Chowla.Part17c.char2_sub_eq_add, add_comm]
    rw [hrew]; exact card_monicDeg_ap_dvd (dG := n) (c := r) (S' := 1) hD2m isCoprime_one_right hD2n
  calc dilatedApFibreL1 h d n D r
      ≤ (1 / (2 : ℝ) ^ (n - (D ^ 2).natDegree)) * ∑ F₁ : Polynomial.degreeLT (ZMod 2) (n / 2 + 1),
          (((Finset.univ : Finset (MonicDeg n)).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F₁ _ => hterm F₁)) (by positivity)
    _ = (1 / (2 : ℝ) ^ (n - (D ^ 2).natDegree)) * ((2 ^ (n - (D ^ 2).natDegree) : ℕ) : ℝ) := by rw [← Nat.cast_sum, hpart, hcard_ap]
    _ = 1 := by push_cast; field_simp

/-! ## §2. Odd & Even Dilated Fibre Coset Bijections -/

private theorem split01_frob_sum (A B : (ZMod 2)[X]) :
    Char2Chowla.Part5.split0 (A ^ 2 + Polynomial.X * B ^ 2) = A ∧
    Char2Chowla.Part5.split1 (A ^ 2 + Polynomial.X * B ^ 2) = B :=
  Char2Chowla.Part5.frobenius_split_unique (F := A ^ 2 + Polynomial.X * B ^ 2)
    (Char2Chowla.Part5.frobenius_split_exists (A ^ 2 + Polynomial.X * B ^ 2)).symm

private theorem divByMonic_monic_deg_of_dvd {A d_i : (ZMod 2)[X]} (hA : A.Monic) (hd : d_i.Monic)
    (hdvd : d_i ∣ A) :
    (A /ₘ d_i).Monic ∧ (A /ₘ d_i).natDegree = A.natDegree - d_i.natDegree := by
  have hdiv := Polynomial.modByMonic_add_div A d_i
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hd).mpr hdvd, zero_add] at hdiv
  have hq0 : A /ₘ d_i ≠ 0 := fun h0 => hA.ne_zero (by rw [← hdiv, h0, mul_zero])
  have hdeg := congrArg Polynomial.natDegree hdiv
  rw [Polynomial.natDegree_mul hd.ne_zero hq0] at hdeg
  exact ⟨monic_of_ne_zero hq0, by omega⟩

private theorem divByMonic_natDegree_le_of_dvd {A d_i : (ZMod 2)[X]} (hd : d_i.Monic)
    (hdvd : d_i ∣ A) {M : ℕ} (hAM : A.natDegree ≤ M) :
    (A /ₘ d_i).natDegree ≤ M - d_i.natDegree := by
  by_cases hq0 : A /ₘ d_i = 0
  · rw [hq0, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have hdiv := Polynomial.modByMonic_add_div A d_i
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hd).mpr hdvd, zero_add] at hdiv
    have hdeg := congrArg Polynomial.natDegree hdiv
    rw [Polynomial.natDegree_mul hd.ne_zero hq0] at hdeg; omega

private theorem dilated_ap_odd_fibre_avg_le_vdc {L m j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (d i).Monic)
    {r : (ZMod 2)[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i)
    (hm : shiftMaxDeg h + 1 ≤ m) (hD_le : 2 * (tupleLcm d).natDegree + 2 ≤ m)
    {F₁ : MonicDeg m} (hDF1 : tupleLcm d ∣ (F₁.1 + Char2Chowla.Part5.split1 r))
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁.1 (m + 1) j₀) :
    |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter
        (fun F => (tupleLcm d) ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| /
      (2 : ℝ) ^ (m + 1 - (tupleLcm d).natDegree) ≤ apSplitVdCRhs Sp := by
  let D := tupleLcm d; have hDm := tupleLcm_monic d
  have hD_le' : 2 * D.natDegree + 2 ≤ m := hD_le
  let α := (m + 1 + 1) / 2; let β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  let a0 := Char2Chowla.Part5.split0 r %ₘ D
  have ha0_mod : D ∣ (a0 + Char2Chowla.Part5.split0 r) := by
    have hdiv := Polynomial.modByMonic_add_div (Char2Chowla.Part5.split0 r) D
    refine ⟨Char2Chowla.Part5.split0 r /ₘ D, ?_⟩
    have h1 : a0 + Char2Chowla.Part5.split0 r = (a0 + a0) + D * (Char2Chowla.Part5.split0 r /ₘ D) := by
      dsimp only [a0]; linear_combination -hdiv
    rwa [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add] at h1
  have ha0_lt : a0.degree < ((m + 1 : ℕ) : WithBot ℕ) :=
    lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hDm)
      (by rw [Polynomial.degree_eq_natDegree hDm.ne_zero]; exact_mod_cast (by omega : D.natDegree ≤ m + 1))
  have hr_sp : ∀ i, d i ∣ Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 (h i) ∧
      d i ∣ Char2Chowla.Part5.split1 r + Char2Chowla.Part5.split1 (h i) := fun i =>
    (sq_dvd_sub_iff_split (d i) r (h i)).mp (by rw [Char2Chowla.Part17c.char2_sub_eq_add]; exact hr i)
  have hx0_dvd : ∀ i, d i ∣ frobNormMap (splitPair a0) + Char2Chowla.Part5.split0 (h i) := fun i => by
    rw [frobNormMap_splitPair]
    have hsum : a0 + Char2Chowla.Part5.split0 (h i) =
        (a0 + Char2Chowla.Part5.split0 r) + (Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 (h i)) := by
      calc _ = (a0 + Char2Chowla.Part5.split0 (h i)) + (Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 r) := by
            rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [hsum]; exact dvd_add (dvd_trans (dvd_tupleLcm hd i) ha0_mod) (hr_sp i).1
  have hF1_dvd : ∀ i, d i ∣ F₁.1 + Char2Chowla.Part5.split1 (h i) := fun i => by
    have hsum : F₁.1 + Char2Chowla.Part5.split1 (h i) =
        (F₁.1 + Char2Chowla.Part5.split1 r) + (Char2Chowla.Part5.split1 r + Char2Chowla.Part5.split1 (h i)) := by
      calc _ = (F₁.1 + Char2Chowla.Part5.split1 (h i)) + (Char2Chowla.Part5.split1 r + Char2Chowla.Part5.split1 r) := by
            rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [hsum]; exact dvd_add (dvd_trans (dvd_tupleLcm hd i) hDF1) (hr_sp i).2
  have hsum_eq : (∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter
        (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)) =
      ∑ g : GAP α β D, ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
        (((frobNormMap (splitPair a0 + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
          Polynomial.X * ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2) : ℤ) : ℝ) := by
    symm
    refine Finset.sum_bij (fun g _ => ⟨(a0 + frobNormMap (gboxVal g.1)) ^ 2 + Polynomial.X * F₁.1 ^ 2, by
      have hg_lt : (frobNormMap (gboxVal g.1)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal g.1)).mp
          (Finset.mem_image.mpr ⟨g.1, Finset.mem_univ _, by simp [gboxVal]⟩)
        rwa [hαβ, Polynomial.mem_degreeLT] at hm'
      have h0_lt : ((a0 + frobNormMap (gboxVal g.1)) ^ 2).degree < (Polynomial.X * F₁.1 ^ 2).degree := by
        have hF0_lt := lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha0_lt hg_lt)
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero)),
          Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero),
          Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]
        by_cases h0 : a0 + frobNormMap (gboxVal g.1) = 0
        · rw [h0, zero_pow (by decide), Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree h0] at hF0_lt
          have h1 : (a0 + frobNormMap (gboxVal g.1)).natDegree < m + 1 := WithBot.coe_lt_coe.mp hF0_lt
          rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0), Polynomial.natDegree_pow]; exact_mod_cast (by omega : 2 * _ < 1 + 2 * m)
      have hX1m : (Polynomial.X * F₁.1 ^ 2).Monic := Polynomial.monic_X.mul (F₁.2.1.pow 2)
      exact ⟨hX1m.add_of_right h0_lt, by
        rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt h0_lt),
          Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero),
          Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]; omega⟩⟩) ?_ ?_ ?_ ?_
    · intro g _
      have hs0 := (split01_frob_sum (a0 + frobNormMap (gboxVal g.1)) F₁.1).1
      have hs1 := (split01_frob_sum (a0 + frobNormMap (gboxVal g.1)) F₁.1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sq_dvd_sub_iff_split D _ r).mpr ⟨?_, by rw [hs1]; exact hDF1⟩, hs1⟩
      rw [hs0, show a0 + frobNormMap (gboxVal g.1) + Char2Chowla.Part5.split0 r =
        (a0 + Char2Chowla.Part5.split0 r) + frobNormMap (gboxVal g.1) by ring]
      exact dvd_add ha0_mod g.2
    · intro g₁ _ g₂ _ heq
      have hF0 := congrArg Char2Chowla.Part5.split0 (congrArg Subtype.val heq)
      rw [(split01_frob_sum _ _).1, (split01_frob_sum _ _).1] at hF0
      have hp := frobNormMap_injective (add_left_cancel hF0)
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp)))
    · intro F hF
      have ⟨hD2, hF1eq⟩ := (Finset.mem_filter.mp hF).2
      have hD0 := ((sq_dvd_sub_iff_split D F.1 r).mp hD2).1
      set H := Char2Chowla.Part5.split0 F.1 + a0
      have hDH : D ∣ H := by
        have : H = (Char2Chowla.Part5.split0 F.1 + Char2Chowla.Part5.split0 r) + (a0 + Char2Chowla.Part5.split0 r) := by
          dsimp only [H]
          calc _ = (Char2Chowla.Part5.split0 F.1 + a0) + (Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 r) := by
                rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
            _ = _ := by ring
        rw [this]; exact dvd_add hD0 ha0_mod
      have hF0_lt : (Char2Chowla.Part5.split0 F.1).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
        rw [Char2Chowla.Part17d.coeff_split0_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
      have hsp_sub := (mem_subBox_zero_iff_frobNormMap_mem hbal (splitPair H)).mpr (by
        rw [hαβ, frobNormMap_splitPair, Polynomial.mem_degreeLT]; exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hF0_lt ha0_lt))
      obtain ⟨δ, _, hδeq⟩ := Finset.mem_image.mp hsp_sub
      have hδval : gboxVal δ = splitPair H := by simpa only [gboxVal, Prod.fst_zero, Prod.snd_zero, zero_add] using hδeq
      refine ⟨⟨δ, show D ∣ frobNormMap (gboxVal δ) by rw [hδval, frobNormMap_splitPair]; exact hDH⟩, Finset.mem_univ _, Subtype.ext ?_⟩
      dsimp only; rw [hδval, frobNormMap_splitPair, show a0 + H = Char2Chowla.Part5.split0 F.1 by
        dsimp only [H]; rw [← add_assoc, add_comm a0, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero],
        ← hF1eq]; exact (Char2Chowla.Part5.frobenius_split_exists F.1).symm
    · intro g _; refine congrArg (Int.cast (R := ℝ)) (Finset.prod_congr rfl (fun i _ => ?_))
      have hgd : d i ∣ (a0 + frobNormMap (gboxVal g.1)) + Char2Chowla.Part5.split0 (h i) := by
        have h1 := hx0_dvd i; rw [frobNormMap_splitPair] at h1
        rw [show a0 + frobNormMap (gboxVal g.1) + Char2Chowla.Part5.split0 (h i) =
          (a0 + Char2Chowla.Part5.split0 (h i)) + frobNormMap (gboxVal g.1) by ring]
        exact dvd_add h1 (dvd_trans (dvd_tupleLcm hd i) g.2)
      rw [dilated_div_eq_frob (hd i) hgd (hF1_dvd i), frobNormMap_add, frobNormMap_splitPair]
  rw [hsum_eq]
  have hF1v : ∀ i : Fin L, (F₁.1 + Char2Chowla.Part5.split1 (h i)).Monic ∧ (F₁.1 + Char2Chowla.Part5.split1 (h i)).natDegree = m := fun i => by
    have hvd : (Char2Chowla.Part5.split1 (h i)).natDegree < m := lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  have hMi_md : ∀ i : Fin L, ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree = m - (d i).natDegree := fun i => by
    have h1 := divByMonic_monic_deg_of_dvd (hF1v i).1 (hd i) (hF1_dvd i); rwa [(hF1v i).2] at h1
  have hdi_le : ∀ i : Fin L, (d i).natDegree ≤ D.natDegree := fun i =>
    Polynomial.natDegree_le_of_dvd (dvd_tupleLcm hd i) hDm.ne_zero
  refine dilated_ap_coset_avg_le_vdc hinj hd hF1_dvd
    (fun i => ⟨(hMi_md i).1, by rw [(hMi_md i).2]; have := hdi_le i; omega⟩)
    (splitPair a0) hx0_dvd (fun i => oddInfSign (m - (d i).natDegree))
    (fun i => by unfold oddInfSign; split_ifs <;> simp) (fun g i => ?_) Sp
  have hgd : d i ∣ frobNormMap (splitPair a0 + gboxVal g.1) + Char2Chowla.Part5.split0 (h i) := by
    rw [frobNormMap_add, show frobNormMap (splitPair a0) + frobNormMap (gboxVal g.1) + Char2Chowla.Part5.split0 (h i) =
      (frobNormMap (splitPair a0) + Char2Chowla.Part5.split0 (h i)) + frobNormMap (gboxVal g.1) by ring]
    exact dvd_add (hx0_dvd i) (dvd_trans (dvd_tupleLcm hd i) g.2)
  have hle_m : (frobNormMap (splitPair a0 + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)).natDegree ≤ m := by
    rw [frobNormMap_add, frobNormMap_splitPair]
    have hud := (split_deg_le_shiftMaxDeg h i).1
    have hg_lt : (frobNormMap (gboxVal g.1)).degree < ((m + 1 : ℕ) : WithBot ℕ) := by
      have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal g.1)).mp
        (Finset.mem_image.mpr ⟨g.1, Finset.mem_univ _, by simp [gboxVal]⟩)
      rwa [hαβ, Polynomial.mem_degreeLT] at hm'
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    have hlt' := lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ha0_lt hg_lt)
    by_cases h0 : a0 + frobNormMap (gboxVal g.1) = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.degree_eq_natDegree h0] at hlt'; have h1 : (a0 + frobNormMap (gboxVal g.1)).natDegree < m + 1 := WithBot.coe_lt_coe.mp hlt'; omega
  have hAi_le : ((frobNormMap (splitPair a0 + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i).natDegree ≤ m - (d i).natDegree :=
    divByMonic_natDegree_le_of_dvd (hd i) hgd hle_m
  have hcr := single_crt_split_of_sign (u := 0) (hMi_md i).1 (by rw [(hMi_md i).2]; have := hdi_le i; omega)
    (splitPair ((frobNormMap (splitPair a0 + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i))
    (oddInfSign (m - (d i).natDegree))
    (fun W hcop hW => by
      rw [frobNormMap_splitPair, add_zero] at hcop hW ⊢
      exact muZMod2_frob_single_odd (by have := hdi_le i; omega) hAi_le (hMi_md i).1 (hMi_md i).2 hcop hW)
  simpa only [frobNormMap_splitPair, add_zero, chiDilSingleP] using hcr

private noncomputable def dilatedEvenBaseOf (D r : (ZMod 2)[X]) {m K : ℕ}
    (top : MonicDeg (2 * K - 1)) : (ZMod 2)[X] :=
  top.1 * Polynomial.X ^ (m - (2 * K - 1)) +
    ((top.1 * Polynomial.X ^ (m - (2 * K - 1)) + Char2Chowla.Part5.split0 r) %ₘ D)

private theorem dilatedEvenBaseOf_props {D r : (ZMod 2)[X]} (hD : D.Monic) {m K : ℕ}
    (hKm : 2 * K ≤ m) (hD_le : D.natDegree ≤ m - (2 * K - 1)) (top : MonicDeg (2 * K - 1)) :
    (dilatedEvenBaseOf D r (m := m) top).Monic ∧
    (dilatedEvenBaseOf D r (m := m) top).natDegree = m ∧
    D ∣ (dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 r) := by
  set m_box := m - (2 * K - 1)
  set rem := (top.1 * Polynomial.X ^ m_box + Char2Chowla.Part5.split0 r) %ₘ D
  have htX_m : (top.1 * Polynomial.X ^ m_box).Monic := top.2.1.mul (Polynomial.monic_X_pow m_box)
  have htX_d : (top.1 * Polynomial.X ^ m_box).natDegree = m := by
    rw [Polynomial.natDegree_mul top.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow, top.2.2]; omega
  have hrem_lt : rem.degree < (top.1 * Polynomial.X ^ m_box).degree := by
    rw [Polynomial.degree_eq_natDegree htX_m.ne_zero, htX_d]
    exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hD)
      (by rw [Polynomial.degree_eq_natDegree hD.ne_zero]; exact_mod_cast (by omega : D.natDegree ≤ m))
  have hdiv := Polynomial.modByMonic_add_div (top.1 * Polynomial.X ^ m_box + Char2Chowla.Part5.split0 r) D
  refine ⟨htX_m.add_of_left hrem_lt, by unfold dilatedEvenBaseOf; rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hrem_lt)]; exact htX_d, ?_⟩
  refine ⟨(top.1 * Polynomial.X ^ m_box + Char2Chowla.Part5.split0 r) /ₘ D, ?_⟩
  unfold dilatedEvenBaseOf
  have h1 : top.1 * Polynomial.X ^ m_box + rem + Char2Chowla.Part5.split0 r =
      (rem + rem) + D * ((top.1 * Polynomial.X ^ m_box + Char2Chowla.Part5.split0 r) /ₘ D) := by
    linear_combination -hdiv
  rwa [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add] at h1

private theorem dilated_ap_even_fibre_sum_eq {L m K : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hd : ∀ i, (d i).Monic) {r : (ZMod 2)[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i)
    (hK1 : 1 ≤ K) (hKm : 2 * K ≤ m) (hD_le : (tupleLcm d).natDegree ≤ m - (2 * K - 1))
    {F₁ : MonicDeg (m - K)} (hDF1 : tupleLcm d ∣ (F₁.1 + Char2Chowla.Part5.split1 r)) :
    let D := tupleLcm d; let m_box := m - (2 * K - 1)
    (∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter
        (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)) =
      ∑ top : MonicDeg (2 * K - 1), ∑ g : GAP ((m_box + 1) / 2) (m_box / 2) D,
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
          (((frobNormMap (splitPair (dilatedEvenBaseOf D r (m := m) top) + gboxVal g.1) +
            Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
            Polynomial.X * ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2) : ℤ) : ℝ) := by
  intro D m_box
  have hDm := tupleLcm_monic d; let α := (m_box + 1) / 2; let β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  rw [← Fintype.sum_prod_type']; symm
  refine Finset.sum_bij (fun p _ => ⟨(dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)) ^ 2 + Polynomial.X * F₁.1 ^ 2, by
    have hb := dilatedEvenBaseOf_props hDm hKm hD_le (r := r) p.1
    have hg_lt : (frobNormMap (gboxVal p.2.1)).degree < (m_box : WithBot ℕ) := by
      have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal p.2.1)).mp (Finset.mem_image.mpr ⟨p.2.1, Finset.mem_univ _, by simp [gboxVal]⟩)
      rwa [hαβ, Polynomial.mem_degreeLT] at hm'
    have hlt_m : (frobNormMap (gboxVal p.2.1)).degree < (dilatedEvenBaseOf D r (m := m) p.1).degree := by
      rw [Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2.1]
      exact lt_of_lt_of_le hg_lt (by exact_mod_cast Nat.sub_le m (2 * K - 1))
    have hF0_m := hb.1.add_of_left hlt_m
    have hF0_d : (dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)).natDegree = m := by
      rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hlt_m)]; exact hb.2.1
    have hX1_lt : (Polynomial.X * F₁.1 ^ 2).degree < ((dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)) ^ 2).degree := by
      rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hF0_m.ne_zero), Polynomial.natDegree_pow, hF0_d,
        Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero)),
        Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero), Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]
      exact_mod_cast (by omega : 1 + 2 * (m - K) < 2 * m)
    exact ⟨(hF0_m.pow 2).add_of_left hX1_lt, by
      rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hX1_lt), Polynomial.natDegree_pow, hF0_d]⟩⟩) ?_ ?_ ?_ ?_
  · intro p _
    have hs0 := (split01_frob_sum (dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)) F₁.1).1
    have hs1 := (split01_frob_sum (dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)) F₁.1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (sq_dvd_sub_iff_split D _ r).mpr ⟨?_, by rw [hs1]; exact hDF1⟩, hs1⟩
    rw [hs0, show dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1) + Char2Chowla.Part5.split0 r =
      (dilatedEvenBaseOf D r (m := m) p.1 + Char2Chowla.Part5.split0 r) + frobNormMap (gboxVal p.2.1) by ring]
    exact dvd_add (dilatedEvenBaseOf_props hDm hKm hD_le p.1).2.2 p.2.2
  · intro p₁ _ p₂ _ heq
    have hF0 := congrArg Char2Chowla.Part5.split0 (congrArg Subtype.val heq)
    rw [(split01_frob_sum _ _).1, (split01_frob_sum _ _).1] at hF0
    have hdiv_eq : ∀ p : MonicDeg (2 * K - 1) × GAP α β D, (dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)) /ₘ Polynomial.X ^ m_box = p.1.1 := fun p => by
      set rem := ((p.1.1 * Polynomial.X ^ m_box + Char2Chowla.Part5.split0 r) %ₘ D) + frobNormMap (gboxVal p.2.1)
      have hg_lt : (frobNormMap (gboxVal p.2.1)).degree < (m_box : WithBot ℕ) := by
        have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal p.2.1)).mp (Finset.mem_image.mpr ⟨p.2.1, Finset.mem_univ _, by simp [gboxVal]⟩)
        rwa [hαβ, Polynomial.mem_degreeLT] at hm'
      have hrem_lt : rem.degree < ((Polynomial.X : (ZMod 2)[X]) ^ m_box).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt
          (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hDm) (by rw [Polynomial.degree_eq_natDegree hDm.ne_zero]; exact_mod_cast hD_le)) hg_lt)
      have hdm := Polynomial.modByMonic_add_div (Polynomial.X ^ m_box * p.1.1 + rem) (Polynomial.X ^ m_box)
      have hmod : (Polynomial.X ^ m_box * p.1.1 + rem) %ₘ Polynomial.X ^ m_box = rem := by
        rw [Polynomial.add_modByMonic, (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow _)).mpr (dvd_mul_right _ _), zero_add,
          (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow _)).mpr hrem_lt]
      have hrew : dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1) = Polynomial.X ^ m_box * p.1.1 + rem := by
        unfold dilatedEvenBaseOf; dsimp only [m_box, rem]; ring
      rw [hrew]; rw [hmod] at hdm; exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) (add_left_cancel (hdm.trans (add_comm _ _)))
    have htop : p₁.1 = p₂.1 := Subtype.ext (by rw [← hdiv_eq p₁, ← hdiv_eq p₂, hF0])
    have hg : p₁.2 = p₂.2 := by
      rw [htop] at hF0; have hp := frobNormMap_injective (add_left_cancel hF0)
      exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp)))
    exact Prod.ext htop hg
  · intro F hF
    have ⟨hD2, hF1eq⟩ := (Finset.mem_filter.mp hF).2
    have hD0 := ((sq_dvd_sub_iff_split D F.1 r).mp hD2).1
    set F₀ := Char2Chowla.Part5.split0 F.1
    have hF0_md : F₀.Monic ∧ F₀.natDegree = m := by
      have hsp := Char2Chowla.Part5.frobenius_split_exists F.1
      have hX1_lt : (Polynomial.X * F₁.1 ^ 2).degree < ((2 * m : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero)),
          Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero), Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]
        exact_mod_cast (by omega : 1 + 2 * (m - K) < 2 * m)
      have hF0_0 : F₀ ≠ 0 := fun h0 => by
        dsimp only [F₀] at h0; rw [h0, zero_pow (by decide), zero_add, hF1eq] at hsp
        have hFd : F.1.degree = ((2 * m : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
        rw [hsp] at hFd; exact absurd hFd (ne_of_lt hX1_lt)
      have hF0_d : F₀.natDegree = m := by
        have h1 : (F₀ ^ 2).degree = ((2 * m : ℕ) : WithBot ℕ) := by
          have hFd : F.1.degree = ((2 * m : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
          rw [hsp, hF1eq] at hFd
          by_contra hne; have hlt2 : (F₀ ^ 2).degree ≠ (Polynomial.X * F₁.1 ^ 2).degree := by
            rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hF0_0), Polynomial.natDegree_pow,
              Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero)),
              Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 F₁.2.1.ne_zero), Polynomial.natDegree_X, Polynomial.natDegree_pow, F₁.2.2]
            intro heq; have h2 : 2 * F₀.natDegree = 1 + 2 * (m - K) := by exact_mod_cast heq
            omega
          rcases lt_or_gt_of_ne hlt2 with hlt' | hgt'
          · rw [Polynomial.degree_add_eq_right_of_degree_lt hlt'] at hFd; exact absurd hFd (ne_of_lt hX1_lt)
          · rw [Polynomial.degree_add_eq_left_of_degree_lt hgt'] at hFd; exact hne hFd
        rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hF0_0), Polynomial.natDegree_pow] at h1
        have h2 : 2 * F₀.natDegree = 2 * m := by exact_mod_cast h1
        omega
      exact ⟨monic_of_ne_zero hF0_0, hF0_d⟩
    set t := F₀ /ₘ Polynomial.X ^ m_box; set r0 := F₀ %ₘ Polynomial.X ^ m_box
    have hdiv := Polynomial.modByMonic_add_div F₀ (Polynomial.X ^ m_box)
    have hr0_lt : r0.degree < (m_box : WithBot ℕ) := by
      have := Polynomial.degree_modByMonic_lt F₀ (Polynomial.monic_X_pow m_box); rwa [Polynomial.degree_X_pow] at this
    have ht0 : t ≠ 0 := fun h0 => by
      dsimp only [t] at h0; rw [h0, mul_zero, add_zero] at hdiv
      change r0 = F₀ at hdiv; rw [hdiv, Polynomial.degree_eq_natDegree hF0_md.1.ne_zero, hF0_md.2] at hr0_lt
      have hltm : m < m_box := WithBot.coe_lt_coe.mp hr0_lt; omega
    have htd : t.natDegree = 2 * K - 1 := by
      have hlt : r0.degree < (Polynomial.X ^ m_box * t).degree := by
        rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) ht0),
          Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow]
        exact lt_of_lt_of_le hr0_lt (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _))
      have hd' : F₀.natDegree = (Polynomial.X ^ m_box * t).natDegree := by
        rw [← hdiv, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt hlt)]
      rw [hF0_md.2, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) ht0, Polynomial.natDegree_X_pow] at hd'; omega
    let top : MonicDeg (2 * K - 1) := ⟨t, monic_of_ne_zero ht0, htd⟩
    set H := F₀ + dilatedEvenBaseOf D r (m := m) top
    have hDH : D ∣ H := by
      have : H = (F₀ + Char2Chowla.Part5.split0 r) + (dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 r) := by
        dsimp only [H]
        calc _ = (F₀ + dilatedEvenBaseOf D r (m := m) top) + (Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 r) := by
              rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = _ := by ring
      rw [this]; exact dvd_add hD0 (dilatedEvenBaseOf_props hDm hKm hD_le top).2.2
    have hH_lt : H.degree < (m_box : WithBot ℕ) := by
      have hH_eq : H = r0 + ((t * Polynomial.X ^ m_box + Char2Chowla.Part5.split0 r) %ₘ D) := by
        dsimp only [H, top]; unfold dilatedEvenBaseOf
        have : F₀ = r0 + t * Polynomial.X ^ m_box := by rw [mul_comm]; exact hdiv.symm
        rw [this]; calc _ = (t * Polynomial.X ^ m_box + t * Polynomial.X ^ m_box) + (r0 + (t * Polynomial.X ^ m_box + Char2Chowla.Part5.split0 r) %ₘ D) := by ring
          _ = _ := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
      rw [hH_eq]; exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt hr0_lt
        (lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hDm) (by rw [Polynomial.degree_eq_natDegree hDm.ne_zero]; exact_mod_cast hD_le)))
    have hsp_sub := (mem_subBox_zero_iff_frobNormMap_mem hbal (splitPair H)).mpr (by rw [hαβ, frobNormMap_splitPair, Polynomial.mem_degreeLT]; exact hH_lt)
    obtain ⟨δ, _, hδeq⟩ := Finset.mem_image.mp hsp_sub
    have hδval : gboxVal δ = splitPair H := by simpa only [gboxVal, Prod.fst_zero, Prod.snd_zero, zero_add] using hδeq
    refine ⟨(top, ⟨δ, show D ∣ frobNormMap (gboxVal δ) by rw [hδval, frobNormMap_splitPair]; exact hDH⟩), Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only; rw [hδval, frobNormMap_splitPair, show dilatedEvenBaseOf D r (m := m) top + H = F₀ by
      dsimp only [H]; rw [← add_assoc, add_comm (dilatedEvenBaseOf D r (m := m) top), add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero],
      ← hF1eq]; exact (Char2Chowla.Part5.frobenius_split_exists F.1).symm
  · intro p _; refine congrArg (Int.cast (R := ℝ)) (Finset.prod_congr rfl (fun i _ => ?_))
    have hr_sp := (sq_dvd_sub_iff_split (d i) r (h i)).mp (by rw [Char2Chowla.Part17c.char2_sub_eq_add]; exact hr i)
    have hF1_d : d i ∣ F₁.1 + Char2Chowla.Part5.split1 (h i) := by
      have hsum : F₁.1 + Char2Chowla.Part5.split1 (h i) =
          (F₁.1 + Char2Chowla.Part5.split1 r) + (Char2Chowla.Part5.split1 r + Char2Chowla.Part5.split1 (h i)) := by
        calc _ = (F₁.1 + Char2Chowla.Part5.split1 (h i)) + (Char2Chowla.Part5.split1 r + Char2Chowla.Part5.split1 r) := by
              rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = _ := by ring
      rw [hsum]; exact dvd_add (dvd_trans (dvd_tupleLcm hd i) hDF1) hr_sp.2
    have hF0_d : d i ∣ (dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)) + Char2Chowla.Part5.split0 (h i) := by
      have hbase := dvd_trans (dvd_tupleLcm hd i) (dilatedEvenBaseOf_props hDm hKm hD_le (r := r) p.1).2.2
      have hsum : (dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)) + Char2Chowla.Part5.split0 (h i) =
          ((dilatedEvenBaseOf D r (m := m) p.1 + Char2Chowla.Part5.split0 r) +
           (Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 (h i))) + frobNormMap (gboxVal p.2.1) := by
        calc _ = ((dilatedEvenBaseOf D r (m := m) p.1 + frobNormMap (gboxVal p.2.1)) + Char2Chowla.Part5.split0 (h i)) +
              (Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 r) := by
                rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = _ := by ring
      rw [hsum]; exact dvd_add (dvd_add hbase hr_sp.1) (dvd_trans (dvd_tupleLcm hd i) p.2.2)
    rw [dilated_div_eq_frob (hd i) hF0_d hF1_d, frobNormMap_add, frobNormMap_splitPair]

private theorem dilated_ap_even_fibre_avg_le_vdc {L m K j₀ : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (d i).Monic)
    {r : (ZMod 2)[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i)
    (hK1 : 1 ≤ K) (hKm : 2 * K + 2 + shiftMaxDeg h + (tupleLcm d).natDegree ≤ m)
    (hD_le : (tupleLcm d).natDegree ≤ m - (2 * K - 1))
    {F₁ : MonicDeg (m - K)} (hDF1 : tupleLcm d ∣ (F₁.1 + Char2Chowla.Part5.split1 r))
    (Sp : APAdmissibleSplit h (tupleLcm d) F₁.1 (m - (2 * K - 1)) j₀) :
    |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter
        (fun F => (tupleLcm d) ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| /
      (2 : ℝ) ^ (m - (tupleLcm d).natDegree) ≤ apSplitVdCRhs Sp := by
  let D := tupleLcm d; have hDm := tupleLcm_monic d; let m_box := m - (2 * K - 1)
  have hKm' : 2 * K + 2 + shiftMaxDeg h + D.natDegree ≤ m := hKm
  have hD_le' : D.natDegree ≤ m - (2 * K - 1) := hD_le
  let α := (m_box + 1) / 2; let β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  rw [dilated_ap_even_fibre_sum_eq hd hr hK1 (by omega) hD_le hDF1]
  have hdi_le : ∀ i : Fin L, (d i).natDegree ≤ D.natDegree := fun i =>
    Polynomial.natDegree_le_of_dvd (dvd_tupleLcm hd i) hDm.ne_zero
  have hr_sp : ∀ i, d i ∣ Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 (h i) ∧
      d i ∣ Char2Chowla.Part5.split1 r + Char2Chowla.Part5.split1 (h i) := fun i =>
    (sq_dvd_sub_iff_split (d i) r (h i)).mp (by rw [Char2Chowla.Part17c.char2_sub_eq_add]; exact hr i)
  have hF1_dvd : ∀ i, d i ∣ F₁.1 + Char2Chowla.Part5.split1 (h i) := fun i => by
    have hsum : F₁.1 + Char2Chowla.Part5.split1 (h i) =
        (F₁.1 + Char2Chowla.Part5.split1 r) + (Char2Chowla.Part5.split1 r + Char2Chowla.Part5.split1 (h i)) := by
      calc _ = (F₁.1 + Char2Chowla.Part5.split1 (h i)) + (Char2Chowla.Part5.split1 r + Char2Chowla.Part5.split1 r) := by
            rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [hsum]; exact dvd_add (dvd_trans (dvd_tupleLcm hd i) hDF1) (hr_sp i).2
  have hF1v : ∀ i : Fin L, (F₁.1 + Char2Chowla.Part5.split1 (h i)).Monic ∧ (F₁.1 + Char2Chowla.Part5.split1 (h i)).natDegree = m - K := fun i => by
    have hvd : (Char2Chowla.Part5.split1 (h i)).natDegree < m - K := lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).2 (by omega)
    have hlt : (Char2Chowla.Part5.split1 (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt, by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  have hMi_md : ∀ i : Fin L, ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i).Monic ∧
      ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i).natDegree = m - K - (d i).natDegree := fun i => by
    have h1 := divByMonic_monic_deg_of_dvd (hF1v i).1 (hd i) (hF1_dvd i); rwa [(hF1v i).2] at h1
  have hper_top : ∀ top : MonicDeg (2 * K - 1),
      |(∑ g : GAP α β D, ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
        (((frobNormMap (splitPair (dilatedEvenBaseOf D r (m := m) top) + gboxVal g.1) +
          Char2Chowla.Part5.split0 (h i)) /ₘ d i) ^ 2 +
          Polynomial.X * ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i) ^ 2) : ℤ) : ℝ))| ≤
      apSplitVdCRhs Sp * (2 : ℝ) ^ (m_box - D.natDegree) := fun top => by
    rw [← div_le_iff₀ (by positivity)]
    have hb := dilatedEvenBaseOf_props hDm (by omega) hD_le (r := r) top
    have hx0_dvd : ∀ i, d i ∣ frobNormMap (splitPair (dilatedEvenBaseOf D r (m := m) top)) + Char2Chowla.Part5.split0 (h i) := fun i => by
      rw [frobNormMap_splitPair]
      have hsum : dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i) =
          (dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 r) +
            (Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 (h i)) := by
        calc _ = (dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i)) +
              (Char2Chowla.Part5.split0 r + Char2Chowla.Part5.split0 r) := by
                rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
          _ = _ := by ring
      rw [hsum]; exact dvd_add (dvd_trans (dvd_tupleLcm hd i) hb.2.2) (hr_sp i).1
    refine dilated_ap_coset_avg_le_vdc hinj hd hF1_dvd
      (fun i => ⟨(hMi_md i).1, by rw [(hMi_md i).2]; have := hdi_le i; omega⟩)
      (splitPair (dilatedEvenBaseOf D r (m := m) top)) hx0_dvd
      (fun i => evenInfSign ((dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i)) /ₘ d i)
        ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i))
      (fun i => by unfold evenInfSign; split_ifs <;> norm_num) (fun g i => ?_) Sp
    have hdeg_u : (Char2Chowla.Part5.split0 (h i)).natDegree < m := lt_of_le_of_lt (split_deg_le_shiftMaxDeg h i).1 (by omega)
    have hFb_m : (dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i)).Monic := hb.1.add_of_left (by
      rw [Polynomial.degree_eq_natDegree hb.1.ne_zero, hb.2.1]; exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg_u))
    have hFb_d : (dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hb.2.1]; exact hdeg_u), hb.2.1]
    have hbase_d : d i ∣ dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i) := by
      have := hx0_dvd i; rwa [frobNormMap_splitPair] at this
    have hAi_base := divByMonic_monic_deg_of_dvd hFb_m (hd i) hbase_d
    rw [hFb_d] at hAi_base
    have hδ_dvd : d i ∣ frobNormMap (gboxVal g.1) := dvd_trans (dvd_tupleLcm hd i) g.2
    have hAi_split : (frobNormMap (splitPair (dilatedEvenBaseOf D r (m := m) top) + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i =
        (dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i)) /ₘ d i + frobNormMap (gboxVal g.1) /ₘ d i := by
      have h1 := Polynomial.modByMonic_add_div (dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i)) (d i)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr hbase_d, zero_add] at h1
      have h2 := Polynomial.modByMonic_add_div (frobNormMap (gboxVal g.1)) (d i)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hd i)).mpr hδ_dvd, zero_add] at h2
      have hsum : frobNormMap (splitPair (dilatedEvenBaseOf D r (m := m) top) + gboxVal g.1) + Char2Chowla.Part5.split0 (h i) =
          d i * ((dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i)) /ₘ d i + frobNormMap (gboxVal g.1) /ₘ d i) := by
        rw [frobNormMap_add, frobNormMap_splitPair, mul_add, h1, h2]; ring
      rw [hsum, Polynomial.mul_divByMonic_cancel_left _ (hd i)]
    have hg_le : (frobNormMap (gboxVal g.1)).natDegree ≤ m_box - 1 := by
      have hm' := (mem_subBox_zero_iff_frobNormMap_mem hbal (gboxVal g.1)).mp (Finset.mem_image.mpr ⟨g.1, Finset.mem_univ _, by simp [gboxVal]⟩)
      rw [hαβ, Polynomial.mem_degreeLT] at hm'
      by_cases h0 : frobNormMap (gboxVal g.1) = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · rw [Polynomial.degree_eq_natDegree h0] at hm'; have h1 : (frobNormMap (gboxVal g.1)).natDegree < m_box := WithBot.coe_lt_coe.mp hm'; omega
    have hδ_le : (frobNormMap (gboxVal g.1) /ₘ d i).natDegree ≤ m_box - 1 - (d i).natDegree :=
      divByMonic_natDegree_le_of_dvd (hd i) hδ_dvd hg_le
    have hcr := single_crt_split_of_sign (u := 0) (hMi_md i).1 (by rw [(hMi_md i).2]; have := hdi_le i; omega)
      (splitPair ((frobNormMap (splitPair (dilatedEvenBaseOf D r (m := m) top) + gboxVal g.1) + Char2Chowla.Part5.split0 (h i)) /ₘ d i))
      (evenInfSign ((dilatedEvenBaseOf D r (m := m) top + Char2Chowla.Part5.split0 (h i)) /ₘ d i)
        ((F₁.1 + Char2Chowla.Part5.split1 (h i)) /ₘ d i))
      (fun W hcop hW => by
        rw [frobNormMap_splitPair, add_zero, hAi_split] at hcop hW ⊢
        exact muZMod2_frob_single_even hAi_base.1 hAi_base.2 (hMi_md i).1
          (by rw [(hMi_md i).2]; have := hdi_le i; omega)
          (by rw [(hMi_md i).2]; have := hdi_le i; omega)
          (by rw [(hMi_md i).2]; have := hdi_le i; dsimp only [m_box] at hδ_le; omega) hcop hW)
    simpa only [frobNormMap_splitPair, add_zero, chiDilSingleP] using hcr
  rw [div_le_iff₀ (by positivity)]
  calc |∑ top : MonicDeg (2 * K - 1), ∑ g : GAP α β D, _|
      ≤ ∑ top : MonicDeg (2 * K - 1), |∑ g : GAP α β D, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _top : MonicDeg (2 * K - 1), apSplitVdCRhs Sp * (2 : ℝ) ^ (m_box - D.natDegree) := Finset.sum_le_sum (fun top _ => hper_top top)
    _ = apSplitVdCRhs Sp * (2 : ℝ) ^ (m - D.natDegree) := by
        rw [Finset.sum_const, Finset.card_univ, card_monic_deg_zmod2, nsmul_eq_mul]; push_cast
        rw [mul_comm _ (apSplitVdCRhs Sp * _), mul_assoc, ← pow_add]; congr 2; dsimp only [m_box]; omega

/-! ## §3. Odd & Even Slice Assembly via `Part25c2F.ap_unified_slice_L1` -/

private theorem dvd_mod_add_iff_b3 {S a x : (ZMod 2)[X]} (_hSm : S.Monic) :
    S ∣ (x + a) ↔ S ∣ (x + a %ₘ S) := by
  have hdiv := Polynomial.modByMonic_add_div a S
  have hmod : a + a %ₘ S = S * (a /ₘ S) := by
    have h1 : a + a %ₘ S = (a %ₘ S + a %ₘ S) + S * (a /ₘ S) := by linear_combination -hdiv
    rwa [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add] at h1
  constructor
  · intro ⟨q, hq⟩; refine ⟨q + a /ₘ S, ?_⟩
    have h1 : x + a %ₘ S = (x + a) + (a + a %ₘ S) := by
      calc _ = (x + a %ₘ S) + (a + a) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [h1, hq, hmod]; ring
  · intro ⟨q, hq⟩; refine ⟨q + a /ₘ S, ?_⟩
    have h1 : x + a = (x + a %ₘ S) + (a + a %ₘ S) := by
      calc _ = (x + a) + (a %ₘ S + a %ₘ S) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [h1, hq, hmod]; ring

private theorem card_degreeLT_ap_le_b3 {M : ℕ} {D c : (ZMod 2)[X]} (hDm : D.Monic) (hDM : D.natDegree ≤ M) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M)).filter (fun F₀ => D ∣ (F₀.1 + c))).card ≤ 2 ^ (M - D.natDegree) := by
  set a0 := c %ₘ D
  have ha0_lt : a0.degree < (M : WithBot ℕ) :=
    lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hDm) (by rw [Polynomial.degree_eq_natDegree hDm.ne_zero]; exact_mod_cast hDM)
  have hinj : Set.InjOn (fun F₀ : Polynomial.degreeLT (ZMod 2) M => (F₀.1 + a0) /ₘ D)
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M)).filter (fun F₀ => D ∣ (F₀.1 + c))) := fun x hx y hy heq => by
    have hxD := (dvd_mod_add_iff_b3 hDm).mp (Finset.mem_filter.mp hx).2
    have hyD := (dvd_mod_add_iff_b3 hDm).mp (Finset.mem_filter.mp hy).2
    have hdx := Polynomial.modByMonic_add_div (x.1 + a0) D; rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hxD, zero_add] at hdx
    have hdy := Polynomial.modByMonic_add_div (y.1 + a0) D; rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hyD, zero_add] at hdy
    dsimp only at heq; exact Subtype.ext (add_right_cancel (by rw [← hdx, ← hdy, heq]))
  have hmaps : Set.MapsTo (fun F₀ : Polynomial.degreeLT (ZMod 2) M => (F₀.1 + a0) /ₘ D)
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) M)).filter (fun F₀ => D ∣ (F₀.1 + c)))
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (M - D.natDegree))).image Subtype.val) := fun x hx => by
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨(x.1 + a0) /ₘ D, ?_⟩, Finset.mem_univ _, rfl⟩)
    rw [Polynomial.mem_degreeLT]; by_cases h0 : (x.1 + a0) /ₘ D = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · have hxD := (dvd_mod_add_iff_b3 hDm).mp (Finset.mem_filter.mp hx).2
      have hdx := Polynomial.modByMonic_add_div (x.1 + a0) D; rw [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hxD, zero_add] at hdx
      have hlt : (x.1 + a0).degree < (M : WithBot ℕ) := lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (Polynomial.mem_degreeLT.mp x.2) ha0_lt)
      rw [← hdx, Polynomial.degree_eq_natDegree (mul_ne_zero hDm.ne_zero h0), Polynomial.natDegree_mul hDm.ne_zero h0] at hlt
      have h1 : D.natDegree + ((x.1 + a0) /ₘ D).natDegree < M := WithBot.coe_lt_coe.mp hlt
      rw [Polynomial.degree_eq_natDegree h0]; exact_mod_cast (by omega : ((x.1 + a0) /ₘ D).natDegree < M - D.natDegree)
  exact (Finset.card_le_card_of_injOn _ hmaps hinj).trans (Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_degreeLT_zmod2]))

private theorem dilated_ap_odd_rew_L1 {L m : ℕ} (h d : Fin L → (ZMod 2)[X]) {D r : (ZMod 2)[X]}
    (hDm : D.Monic) (hD_lt : D.natDegree < m) :
    let dG := m - D.natDegree; let a₁ := Char2Chowla.Part5.split1 r %ₘ D
    dilatedApFibreL1 h d (2 * m + 1) D r = (1 / (2 : ℝ) ^ dG) * ∑ G : MonicDeg dG,
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter
          (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1),
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| /
        (2 : ℝ) ^ (m + 1 - D.natDegree) := by
  intro dG a₁
  have hD2d : (D ^ 2).natDegree = 2 * D.natDegree := Polynomial.natDegree_pow D 2
  have ha1_lt : a₁.natDegree < D.natDegree + dG := by
    by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; dsimp only [dG]; omega
    · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 r) hDm
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hDm.ne_zero] at hlt
      have : a₁.natDegree < D.natDegree := WithBot.coe_lt_coe.mp hlt; dsimp only [dG]; omega
  unfold dilatedApFibreL1
  have hpow : (2 : ℝ) ^ (2 * m + 1 - (D ^ 2).natDegree) = (2 : ℝ) ^ dG * (2 : ℝ) ^ (m + 1 - D.natDegree) := by
    rw [← pow_add, hD2d]; congr 1; dsimp only [dG]; omega
  rw [hpow, show (1 : ℝ) / ((2 : ℝ) ^ dG * (2 : ℝ) ^ (m + 1 - D.natDegree)) =
      (1 / (2 : ℝ) ^ dG) * (1 / (2 : ℝ) ^ (m + 1 - D.natDegree)) by ring, mul_assoc, Finset.mul_sum]; congr 1
  have hsupp : ∀ F₁ : Polynomial.degreeLT (ZMod 2) ((2 * m + 1) / 2 + 1),
      (¬ (F₁.1.Monic ∧ F₁.1.natDegree = m ∧ D ∣ (F₁.1 + Char2Chowla.Part5.split1 r))) →
      (1 / (2 : ℝ) ^ (m + 1 - D.natDegree)) *
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter
            (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| = 0 := fun F₁ hbad => by
    have hemp : (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
      have ⟨hD2, hF1eq⟩ := (Finset.mem_filter.mp hF).2
      have hD1 := ((sq_dvd_sub_iff_split D F.1 r).mp hD2).2; rw [hF1eq] at hD1
      have hsp := Char2Chowla.Part5.frobenius_split_exists F.1
      have h1 : F₁.1 ≠ 0 := fun h0 => by
        rw [hF1eq, h0, zero_pow (by decide), mul_zero, add_zero] at hsp
        have hz : Char2Chowla.Part5.split0 F.1 ≠ 0 := fun h' => F.2.1.ne_zero (by rw [hsp, h', zero_pow (by decide)])
        have hd' := F.2.2; rw [hsp, Polynomial.natDegree_pow] at hd'; omega
      have hd' : F₁.1.natDegree = m := by
        have hne : ((Char2Chowla.Part5.split0 F.1) ^ 2).degree ≠ (Polynomial.X * F₁.1 ^ 2).degree := by
          by_cases hz : Char2Chowla.Part5.split0 F.1 = 0
          · rw [hz, zero_pow (by decide), Polynomial.degree_zero, Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1))]; exact WithBot.bot_ne_coe
          · rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hz), Polynomial.natDegree_pow,
              Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1)),
              Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow]
            intro heq; have h2 : 2 * (Char2Chowla.Part5.split0 F.1).natDegree = 1 + 2 * F₁.1.natDegree := by exact_mod_cast heq
            omega
        have hFd : F.1.degree = ((2 * m + 1 : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
        rw [hsp, hF1eq] at hFd
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · rw [Polynomial.degree_add_eq_right_of_degree_lt hlt', Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1)),
            Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow] at hFd
          have h2 : 1 + 2 * F₁.1.natDegree = 2 * m + 1 := by exact_mod_cast hFd
          omega
        · rw [Polynomial.degree_add_eq_left_of_degree_lt hgt'] at hFd
          have hz : Char2Chowla.Part5.split0 F.1 ≠ 0 := fun h0 => by
            rw [h0, zero_pow (by decide), Polynomial.degree_zero] at hFd; exact WithBot.bot_ne_coe hFd
          rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 hz), Polynomial.natDegree_pow] at hFd
          have h2 : 2 * (Char2Chowla.Part5.split0 F.1).natDegree = 2 * m + 1 := by exact_mod_cast hFd
          omega
      exact hbad ⟨monic_of_ne_zero h1, hd', hD1⟩
    rw [hemp, Finset.sum_empty, abs_zero, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun F₁ => F₁.1.Monic ∧ F₁.1.natDegree = m ∧ D ∣ (F₁.1 + Char2Chowla.Part5.split1 r))
    (fun F₁ _ hne => by by_contra hbad; exact hne (hsupp F₁ hbad))]
  symm; refine Finset.sum_bij (fun G _ => ⟨a₁ + D * G.1, by
    have hMd := ap_monic_deg_of_lt hDm ha1_lt G
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]
    exact_mod_cast (by dsimp only [dG]; omega : D.natDegree + dG < (2 * m + 1) / 2 + 1)⟩) ?_ ?_ ?_ ?_
  · intro G _; have hMd := ap_monic_deg_of_lt hDm ha1_lt G
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMd.1, by dsimp only [dG] at *; omega, (dvd_mod_add_iff_b3 hDm).mpr ?_⟩
    rw [show a₁ + D * G.1 + a₁ = (a₁ + a₁) + D * G.1 by ring, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]; exact dvd_mul_right D G.1
  · intro G₁ _ G₂ _ heq; exact Subtype.ext (mul_left_cancel₀ hDm.ne_zero (add_left_cancel (congrArg Subtype.val heq)))
  · intro F₁ hF₁; obtain ⟨_, hF1d, hDF1⟩ := (Finset.mem_filter.mp hF₁).2
    obtain ⟨G, hG⟩ := (dvd_mod_add_iff_b3 hDm).mp hDF1
    have hG0 : G ≠ 0 := fun h0 => by rw [h0, mul_zero] at hG; rw [Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp hG] at hF1d; dsimp only [dG, a₁] at *; omega
    have hGd : G.natDegree = dG := by
      have hd' : (F₁.1 + a₁).natDegree = m := by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hF1d]; dsimp only [dG] at *; omega), hF1d]
      rw [hG, Polynomial.natDegree_mul hDm.ne_zero hG0] at hd'; dsimp only [dG] at *; omega
    refine ⟨⟨G, monic_of_ne_zero hG0, hGd⟩, Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only; rw [← hG, ← add_assoc, add_comm a₁, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
  · intro G _; rw [one_div_mul_eq_div]

private theorem dilated_ap_odd_case_bound {L m : ℕ} (hL : 1 ≤ L) {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (d i).Monic)
    {r : (ZMod 2)[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i)
    {M₀ j₀ hstar D₀ : ℕ} (hmM : M₀ ≤ m) (hM0_ge : 400 * L + 400 + 4 * shiftMaxDeg h + 40 * (badShiftPoly h).natDegree ≤ M₀)
    (hD_le : 100 * L * (tupleLcm d).natDegree ≤ m)
    (hj0_ge : 32 * (7 * L + 5) ≤ j₀) (hjh_D0 : j₀ + hstar ≤ D₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2hs : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk : (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (hlog20 : ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ)) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 5) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
    dilatedApFibreL1 h d (2 * m + 1) (tupleLcm d) r ≤
      ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
        2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom) *
      (((tupleLcm d).natDegree + 1 : ℕ) : ℝ) / (m : ℝ) := by
  intro V Csqf Creg2 Ctail C3fac C4bfac Ggeom
  let D := tupleLcm d; have hDm := tupleLcm_monic d
  have hD_deg_eq : D.natDegree = (tupleLcm d).natDegree := rfl
  have hD_lin : 100 * D.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hD_le
  set dG := m - D.natDegree; set a₁ := Char2Chowla.Part5.split1 r %ₘ D
  have ha1_lt : a₁.natDegree < D.natDegree + dG := by
    by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; omega
    · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 r) hDm
      rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hDm.ne_zero] at hlt
      have : a₁.natDegree < D.natDegree := WithBot.coe_lt_coe.mp hlt; omega
  have hlt_v : ∀ v ∈ V, (a₁ + v).natDegree < D.natDegree + dG := fun v hv => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ha1_lt (by have := (split_deg_le_shiftMaxDeg h i).2; omega))
  rw [dilated_ap_odd_rew_L1 h d hDm (by omega)]
  have havg1 : ∀ G : MonicDeg dG,
      0 ≤ |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter
            (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m + 1 - D.natDegree) ∧
      |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m + 1))).filter
            (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m + 1 - D.natDegree) ≤ 1 := fun G => by
    refine ⟨by positivity, ?_⟩; rw [div_le_one (by positivity)]
    have hcard_le : ((Finset.univ : Finset (MonicDeg (2 * m + 1))).filter
        (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1)).card ≤ 2 ^ (m + 1 - D.natDegree) := by
      let f : MonicDeg (2 * m + 1) → Polynomial.degreeLT (ZMod 2) (m + 1) := fun F =>
        ⟨Char2Chowla.Part5.split0 F.1, by
          rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [Char2Chowla.Part17d.coeff_split0_eq]; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)⟩
      refine (Finset.card_le_card_of_injOn f (fun F hF => by
        have hm' := (Finset.mem_filter.mp hF).2
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((sq_dvd_sub_iff_split D F.1 r).mp hm'.1).1⟩))
        (fun F₁ h1 F₂ h2 heq => Subtype.ext (by
          have h0eq : Char2Chowla.Part5.split0 F₁.1 = Char2Chowla.Part5.split0 F₂.1 := congrArg Subtype.val heq
          rw [Char2Chowla.Part5.frobenius_split_exists F₁.1, Char2Chowla.Part5.frobenius_split_exists F₂.1,
            h0eq, (Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]))).trans
        (card_degreeLT_ap_le_b3 hDm (by omega))
    have hcardR : (((Finset.univ : Finset (MonicDeg (2 * m + 1))).filter
        (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1)).card : ℝ) ≤ (2 : ℝ) ^ (m + 1 - D.natDegree) := by
      exact_mod_cast hcard_le
    exact (Finset.abs_sum_le_sum_abs _ _).trans (((Finset.sum_le_sum (fun F _ => abs_prod_dilated_mu_le_one h d F.1)).trans_eq (by simp)).trans hcardR)
  have hbd := ap_unified_slice_L1 (m_box := m + 1) (K := 1) hL hDm hDm le_rfl hlt_v (by omega) hD_le le_rfl (by omega)
    (by omega) (by omega) (by omega) (by simp) (by omega) (by omega)
    hj0_ge hjh_D0 hj0_cap hR_sum h2j0 h2hs hrk h2gap hlog20
    _ havg1 (fun G Sp => by
      have hMd := ap_monic_deg_of_lt hDm ha1_lt G
      have hDF1 : D ∣ (a₁ + D * G.1 + Char2Chowla.Part5.split1 r) := (dvd_mod_add_iff_b3 hDm).mpr (by
        rw [show a₁ + D * G.1 + a₁ = (a₁ + a₁) + D * G.1 by ring, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]; exact dvd_mul_right D G.1)
      exact dilated_ap_odd_fibre_avg_le_vdc hinj hd hr (by omega) (by omega)
        (F₁ := ⟨a₁ + D * G.1, hMd.1, by rw [hMd.2]; dsimp only [D, dG]; omega⟩) hDF1 Sp)
  refine hbd.trans_eq ?_; dsimp only [Csqf, Creg2, Ctail, C3fac, C4bfac, Ggeom, D]; ring

private theorem geom_sum_two_pow_neg_mul_sq_b3 (N : ℕ) :
    ∑ K ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2 ≤ 6 := by
  have aux : ∀ n : ℕ, ∑ K ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2 =
      6 - (1 / 2 : ℝ) ^ n * ((n : ℝ) ^ 2 + 4 * (n : ℝ) + 6) := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; rw [pow_succ]; ring
  rw [aux N]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N * ((N : ℝ) ^ 2 + 4 * (N : ℝ) + 6) by positivity]

private theorem dilated_even_fTerm_le_one {L m : ℕ} (h d : Fin L → (ZMod 2)[X]) {D r : (ZMod 2)[X]}
    (hDm : D.Monic) (hD_le : D.natDegree ≤ m) (F₁ : Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1)) :
    |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - D.natDegree) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have hcard : ((Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card ≤ 2 ^ (m - D.natDegree) := by
    let g : MonicDeg (2 * m) → MonicDeg m := fun F => ⟨Char2Chowla.Part5.split0 F.1, by
      have hsp := Char2Chowla.Part5.frobenius_split_exists F.1
      have h0_ne : Char2Chowla.Part5.split0 F.1 ≠ 0 := fun h0 => by
        rw [h0, zero_pow (by decide), zero_add] at hsp
        have h1 : Char2Chowla.Part5.split1 F.1 ≠ 0 := fun hz => F.2.1.ne_zero (by rw [hsp, hz, zero_pow (by decide), mul_zero])
        have hd' := F.2.2; rw [hsp, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow] at hd'; omega
      have hd' : (Char2Chowla.Part5.split0 F.1).natDegree = m := by
        have hne_deg : ((Char2Chowla.Part5.split0 F.1) ^ 2).degree ≠ (Polynomial.X * (Char2Chowla.Part5.split1 F.1) ^ 2).degree := by
          by_cases h1 : Char2Chowla.Part5.split1 F.1 = 0
          · rw [h1, zero_pow (by decide), mul_zero, Polynomial.degree_zero, Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0_ne)]; exact WithBot.coe_ne_bot
          · rw [Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0_ne), Polynomial.natDegree_pow,
              Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1)),
              Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow]
            intro heq; have h2 : 2 * (Char2Chowla.Part5.split0 F.1).natDegree = 1 + 2 * (Char2Chowla.Part5.split1 F.1).natDegree := by exact_mod_cast heq
            omega
        have hFd : F.1.degree = ((2 * m : ℕ) : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2]
        rw [hsp] at hFd
        rcases lt_or_gt_of_ne hne_deg with hlt' | hgt'
        · rw [Polynomial.degree_add_eq_right_of_degree_lt hlt'] at hFd
          have h1 : Char2Chowla.Part5.split1 F.1 ≠ 0 := fun hz => by rw [hz, zero_pow (by decide), mul_zero, Polynomial.degree_zero] at hFd; exact WithBot.bot_ne_coe hFd
          rw [Polynomial.degree_eq_natDegree (mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 h1)),
            Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 h1), Polynomial.natDegree_X, Polynomial.natDegree_pow] at hFd
          have h2 : 1 + 2 * (Char2Chowla.Part5.split1 F.1).natDegree = 2 * m := by exact_mod_cast hFd
          omega
        · rw [Polynomial.degree_add_eq_left_of_degree_lt hgt', Polynomial.degree_eq_natDegree (pow_ne_zero 2 h0_ne), Polynomial.natDegree_pow] at hFd
          have h2 : 2 * (Char2Chowla.Part5.split0 F.1).natDegree = 2 * m := by exact_mod_cast hFd
          omega
      exact ⟨monic_of_ne_zero h0_ne, hd'⟩⟩
    exact (Finset.card_le_card_of_injOn g (fun F hF => by
      have hm' := (Finset.mem_filter.mp hF).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have h2 := ((sq_dvd_sub_iff_split D F.1 r).mp hm'.1).1
      rw [add_comm] at h2; simpa using h2)
      (fun x hx y hy heq => Subtype.ext (by
        have h0eq : Char2Chowla.Part5.split0 x.1 = Char2Chowla.Part5.split0 y.1 := congrArg Subtype.val heq
        rw [Char2Chowla.Part5.frobenius_split_exists x.1, Char2Chowla.Part5.frobenius_split_exists y.1,
          h0eq, (Finset.mem_filter.mp hx).2.2, (Finset.mem_filter.mp hy).2.2]))).trans_eq
      (card_monicDeg_ap_dvd (dG := m) hDm isCoprime_one_right hD_le)
  have hcardR : (((Finset.univ : Finset (MonicDeg (2 * m))).filter
      (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1)).card : ℝ) ≤ (2 : ℝ) ^ (m - D.natDegree) := by exact_mod_cast hcard
  exact (Finset.abs_sum_le_sum_abs _ _).trans (((Finset.sum_le_sum (fun F _ => abs_prod_dilated_mu_le_one h d F.1)).trans_eq (by simp)).trans hcardR)

private theorem dilated_ap_even_rew_split {L m Kmax : ℕ} (h d : Fin L → (ZMod 2)[X]) {D r : (ZMod 2)[X]}
    (hDm : D.Monic) (hKmax_lt : D.natDegree + Kmax < m) :
    let a₁ := Char2Chowla.Part5.split1 r %ₘ D
    dilatedApFibreL1 h d (2 * m) D r ≤ (1 / 2 : ℝ) ^ Kmax +
      ∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K - D.natDegree)) *
        ∑ G : MonicDeg (m - K - D.natDegree),
          |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter
              (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1),
              ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - D.natDegree)) := by
  intro a₁
  have hD2d : (D ^ 2).natDegree = 2 * D.natDegree := Polynomial.natDegree_pow D 2
  let fTerm : Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1) → ℝ := fun F₁ =>
    |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1),
        ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - D.natDegree)
  set GoodF1 := (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1))).filter
    (fun F₁ => F₁.1.degree < (m : WithBot ℕ) ∧ D ∣ (F₁.1 + Char2Chowla.Part5.split1 r))
  have hL1_eq : dilatedApFibreL1 h d (2 * m) D r = (1 / (2 : ℝ) ^ (m - D.natDegree)) * ∑ F₁ ∈ GoodF1, fTerm F₁ := by
    unfold dilatedApFibreL1
    have hpow : (2 : ℝ) ^ (2 * m - (D ^ 2).natDegree) = (2 : ℝ) ^ (m - D.natDegree) * (2 : ℝ) ^ (m - D.natDegree) := by
      rw [← pow_add, hD2d]; congr 1; omega
    rw [hpow, show (1 : ℝ) / ((2 : ℝ) ^ (m - D.natDegree) * (2 : ℝ) ^ (m - D.natDegree)) =
        (1 / (2 : ℝ) ^ (m - D.natDegree)) * (1 / (2 : ℝ) ^ (m - D.natDegree)) by ring, mul_assoc, Finset.mul_sum]; congr 1
    rw [← Finset.sum_filter_of_ne (p := fun F₁ : Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1) =>
      F₁.1.degree < (m : WithBot ℕ) ∧ D ∣ (F₁.1 + Char2Chowla.Part5.split1 r)) (fun F₁ _ hne => by
      by_contra hbad; apply hne
      have hemp : (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = F₁.1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro F hF
        have ⟨hD2, hF1eq⟩ := (Finset.mem_filter.mp hF).2
        have hD1 := ((sq_dvd_sub_iff_split D F.1 r).mp hD2).2; rw [hF1eq] at hD1
        have hltm : F₁.1.degree < (m : WithBot ℕ) := by
          rw [Polynomial.degree_lt_iff_coeff_zero]; intro j hj
          rw [← hF1eq, Char2Chowla.Part17d.coeff_split1_eq]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [F.2.2]; omega)
        exact hbad ⟨hltm, hD1⟩
      rw [hemp, Finset.sum_empty, abs_zero, mul_zero])]
    exact Finset.sum_congr rfl (fun F₁ _ => by dsimp only [fTerm]; rw [one_div_mul_eq_div])
  set TailF1 := GoodF1.filter (fun F₁ => F₁.1.degree < ((m - Kmax : ℕ) : WithBot ℕ))
  set MainF1 := GoodF1.filter (fun F₁ => ¬ F₁.1.degree < ((m - Kmax : ℕ) : WithBot ℕ))
  have hTail_card : TailF1.card ≤ 2 ^ (m - Kmax - D.natDegree) := by
    refine (Finset.card_le_card_of_injOn
      (f := fun F₁ : Polynomial.degreeLT (ZMod 2) (2 * m / 2 + 1) =>
        (⟨if h : F₁.1.degree < ((m - Kmax : ℕ) : WithBot ℕ) then F₁.1 else 0, by
          split_ifs with hlt; · exact Polynomial.mem_degreeLT.mpr hlt
          · exact Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)⟩ : Polynomial.degreeLT (ZMod 2) (m - Kmax)))
      (fun x hx => by
        have hm' := Finset.mem_filter.mp hx
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        dsimp only; rw [dite_eq_left hm'.2]; exact (Finset.mem_filter.mp hm'.1).2.2)
      (fun x hx y hy heq => by
        have h1 := (Finset.mem_filter.mp hx).2; have h2 := (Finset.mem_filter.mp hy).2
        have hv := congrArg Subtype.val heq; dsimp only at hv; rw [dite_eq_left h1, dite_eq_left h2] at hv; exact Subtype.ext hv)).trans
      (card_degreeLT_ap_le_b3 hDm (by omega))
  have hTail_le : (1 / (2 : ℝ) ^ (m - D.natDegree)) * ∑ F₁ ∈ TailF1, fTerm F₁ ≤ (1 / 2 : ℝ) ^ Kmax := by
    calc _ ≤ (1 / (2 : ℝ) ^ (m - D.natDegree)) * (TailF1.card : ℝ) := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum (fun F₁ _ => dilated_even_fTerm_le_one h d hDm (by omega) F₁)).trans_eq (by simp)) (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ (m - D.natDegree)) * (2 : ℝ) ^ (m - Kmax - D.natDegree) := mul_le_mul_of_nonneg_left (by exact_mod_cast hTail_card) (by positivity)
      _ = (1 / 2 : ℝ) ^ Kmax := by
          rw [_root_.one_div_pow, one_div_mul_eq_div, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]; congr 1; omega
  have hMain_eq : (1 / (2 : ℝ) ^ (m - D.natDegree)) * ∑ F₁ ∈ MainF1, fTerm F₁ =
      ∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * ((1 / (2 : ℝ) ^ (m - K - D.natDegree)) *
        ∑ G : MonicDeg (m - K - D.natDegree),
          |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1),
              ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - D.natDegree)) := by
    have hbij : ∑ F₁ ∈ MainF1, fTerm F₁ = ∑ K ∈ Finset.Icc 1 Kmax, ∑ G : MonicDeg (m - K - D.natDegree),
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - D.natDegree) := by
      have hsig := Finset.sum_sigma (Finset.Icc 1 Kmax) (fun K => (Finset.univ : Finset (MonicDeg (m - K - D.natDegree))))
        (fun p => |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * p.2.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - D.natDegree))
      rw [← hsig]; symm
      refine Finset.sum_bij (fun p hp => ⟨a₁ + D * p.2.1, by
        have hK := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
        have ha1_lt : a₁.natDegree < D.natDegree + (m - p.1 - D.natDegree) := by
          by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; omega
          · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 r) hDm
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hDm.ne_zero] at hlt
            have : a₁.natDegree < D.natDegree := WithBot.coe_lt_coe.mp hlt; omega
        have hMd := ap_monic_deg_of_lt hDm ha1_lt p.2
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]; exact_mod_cast (by omega : D.natDegree + (m - p.1 - D.natDegree) < 2 * m / 2 + 1)⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro p hp
        have hK := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
        have ha1_lt : a₁.natDegree < D.natDegree + (m - p.1 - D.natDegree) := by
          by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; omega
          · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 r) hDm
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hDm.ne_zero] at hlt
            have : a₁.natDegree < D.natDegree := WithBot.coe_lt_coe.mp hlt; omega
        have hMd := ap_monic_deg_of_lt hDm ha1_lt p.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (dvd_mod_add_iff_b3 hDm).mpr ?_⟩, ?_⟩
        · rw [Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]; exact_mod_cast (by omega : D.natDegree + (m - p.1 - D.natDegree) < m)
        · rw [show a₁ + D * p.2.1 + a₁ = (a₁ + a₁) + D * p.2.1 by ring, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]; exact dvd_mul_right D p.2.1
        · rw [Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]; push Not; exact_mod_cast (by omega : m - Kmax ≤ D.natDegree + (m - p.1 - D.natDegree))
      · intro p₁ hp₁ p₂ hp₂ heq
        have hK1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1; have hK2 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
        have hGeq : p₁.2.1 = p₂.2.1 := mul_left_cancel₀ hDm.ne_zero (add_left_cancel (congrArg Subtype.val heq))
        have hKd : m - p₁.1 - D.natDegree = m - p₂.1 - D.natDegree := by rw [← p₁.2.2.2, ← p₂.2.2.2, hGeq]
        have hKeq : p₁.1 = p₂.1 := by omega
        cases p₁; cases p₂; dsimp only at hKeq hGeq; subst hKeq; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hGeq))
      · intro F₁ hF₁
        have hm' := Finset.mem_filter.mp hF₁; have hg := Finset.mem_filter.mp hm'.1
        have hF1_0 : F₁.1 ≠ 0 := fun h0 => hm'.2 (by rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)
        have hge : m - Kmax ≤ F₁.1.natDegree := by
          have hnot := hm'.2; rw [Polynomial.degree_eq_natDegree hF1_0] at hnot; push Not at hnot; exact WithBot.coe_le_coe.mp hnot
        have hlt : F₁.1.natDegree < m := by have h := hg.2.1; rw [Polynomial.degree_eq_natDegree hF1_0] at h; exact WithBot.coe_lt_coe.mp h
        set K := m - F₁.1.natDegree
        obtain ⟨G, hG⟩ := (dvd_mod_add_iff_b3 hDm).mp hg.2.2
        have ha1_lt' : a₁.natDegree < F₁.1.natDegree := by
          by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; omega
          · have hlt' := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 r) hDm
            rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hDm.ne_zero] at hlt'
            have : a₁.natDegree < D.natDegree := WithBot.coe_lt_coe.mp hlt'; omega
        have hG0 : G ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at hG
          exact lt_irrefl _ (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp hG ▸ ha1_lt')
        have hGd : G.natDegree = m - K - D.natDegree := by
          have hd' : (F₁.1 + a₁).natDegree = F₁.1.natDegree := Polynomial.natDegree_add_eq_left_of_natDegree_lt ha1_lt'
          rw [hG, Polynomial.natDegree_mul hDm.ne_zero hG0] at hd'; dsimp only [K]; omega
        refine ⟨⟨K, ⟨G, monic_of_ne_zero hG0, hGd⟩⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only [K]; omega, by dsimp only [K]; omega⟩, Finset.mem_univ _⟩, Subtype.ext ?_⟩
        dsimp only; rw [← hG, ← add_assoc, add_comm a₁, add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    rw [hbij, Finset.mul_sum]; refine Finset.sum_congr rfl (fun K hK => ?_)
    have hKm := Finset.mem_Icc.mp hK
    have hpow : (1 / (2 : ℝ) ^ (m - D.natDegree)) = (1 / 2 : ℝ) ^ K * (1 / (2 : ℝ) ^ (m - K - D.natDegree)) := by
      rw [_root_.one_div_pow, one_div_mul_one_div, ← pow_add]; congr 2; omega
    rw [hpow, mul_assoc]
  rw [hL1_eq, ← Finset.sum_filter_add_sum_filter_not GoodF1 (fun F₁ => F₁.1.degree < ((m - Kmax : ℕ) : WithBot ℕ)), mul_add, hMain_eq]
  exact add_le_add hTail_le le_rfl

private theorem dilated_ap_even_case_bound {L m : ℕ} (hL : 1 ≤ L) {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hd : ∀ i, (d i).Monic)
    {r : (ZMod 2)[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i)
    {M₀ j₀ hstar D₀ : ℕ} (hmM : M₀ ≤ m) (hM0_ge : 400 * L + 400 + 4 * shiftMaxDeg h + 40 * (badShiftPoly h).natDegree ≤ M₀)
    (hD_le : 100 * L * (tupleLcm d).natDegree ≤ m)
    (hj0_ge : 32 * (7 * L + 5) ≤ j₀) (hjh_D0 : j₀ + hstar ≤ D₀) (hj0_cap : (2 * L + 1) * j₀ ≤ m / 20)
    (hR_sum : (badShiftPoly h).natDegree + L * hstar + L * D₀ ≤ m / 12)
    (h2j0 : (2 : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (h2hs : (2 : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2)
    (hrk : (2 : ℝ) ^ (-(1 / (2 * (j₀ : ℝ))) * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (2 : ℝ) ^ (1 / (2 * (j₀ : ℝ)) * (j₀ : ℝ))) ≤ 1 / (m : ℝ))
    (h2gap : (2 : ℝ) ^ (-((m / 20 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-((2 ^ (6 * L + 6) + 8 : ℕ) : ℤ)))
    (hlog20 : ((Nat.log 2 (j₀ + 2) + 1 : ℕ) : ℝ) ^ 20 * ((j₀ + 1 : ℕ) : ℝ) ^ 2 ≤ (m : ℝ))
    (hhstar_def : hstar = 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1)) :
    let V := fibreShifts h
    let Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    let Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
      64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)
    let Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
    let C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 5) * (L : ℝ)
    let C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
    let Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
    dilatedApFibreL1 h d (2 * m) (tupleLcm d) r ≤
      (6 * ((L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
        2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom) + 1) *
      (((tupleLcm d).natDegree + 1 : ℕ) : ℝ) / (m : ℝ) := by
  intro V Csqf Creg2 Ctail C3fac C4bfac Ggeom
  let D := tupleLcm d; have hDm := tupleLcm_monic d; set a₁ := Char2Chowla.Part5.split1 r %ₘ D
  have hD_deg_eq : D.natDegree = (tupleLcm d).natDegree := rfl
  have hD_lin : 100 * D.natDegree ≤ m := (Nat.mul_le_mul_right _ (by omega : 100 ≤ 100 * L)).trans hD_le
  set Kmax := Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1
  have hKmax_le : 4 * Kmax = hstar := by dsimp only [Kmax]; omega
  have hhs_le : hstar ≤ m / 12 := le_trans (Nat.le_mul_of_pos_left _ hL) (by omega)
  have h2Kmax : (1 / 2 : ℝ) ^ Kmax ≤ 1 / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [_root_.one_div_pow, one_div, one_div]; refine inv_anti₀ hm_pos ?_
    rw [← Real.rpow_natCast (2 : ℝ), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    conv_lhs => rw [← Real.exp_log hm_pos]
    refine Real.exp_le_exp.mpr ?_
    have hKge : Real.log (m : ℝ) / Real.log 2 ≤ (Kmax : ℝ) := by dsimp only [Kmax]; push_cast; linarith [Nat.le_ceil (Real.log (m : ℝ) / Real.log 2)]
    rw [div_le_iff₀ hlog2] at hKge; linarith only [hKge]
  set Cslice : ℝ := (L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
    2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom
  have hCslice_nn : 0 ≤ Cslice := by
    have hR2nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have _ := eulerFacSq_nonneg (p.1 + p.2); positivity)
    have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
      have hlt' : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) < 1 := by
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
      linarith only [hlt'])
    dsimp only [Cslice, Ctail, C3fac, C4bfac]
    have h1 : 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) := by positivity
    have h2 : 0 ≤ 4 * (L : ℝ) * (1 + 2 ^ (6 * L + 5) * (L : ℝ)) * Ggeom := mul_nonneg (by positivity) hGnn
    have h3 : 0 ≤ 25 * (1 + (2 ^ (6 * L + 5) * (L : ℝ)) ^ 2) * Ggeom := mul_nonneg (by positivity) hGnn
    linarith only [h1, h2, h3, hR2nn, show (0 : ℝ) ≤ 20004 * (L : ℝ) + 40000 + 2 * (2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4) + 4 by positivity]
  have hslice_bd : ∀ K ∈ Finset.Icc 1 Kmax,
      ((1 / (2 : ℝ) ^ (m - K - D.natDegree)) * ∑ G : MonicDeg (m - K - D.natDegree),
        |(∑ F ∈ (Finset.univ : Finset (MonicDeg (2 * m))).filter (fun F => D ^ 2 ∣ (F.1 - r) ∧ Char2Chowla.Part5.split1 F.1 = a₁ + D * G.1),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F.1 + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ))| / (2 : ℝ) ^ (m - D.natDegree)) ≤
      Cslice * (((D.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ)) := fun K hK => by
    have hKm := Finset.mem_Icc.mp hK; set dG := m - K - D.natDegree
    have ha1_lt : a₁.natDegree < D.natDegree + dG := by
      by_cases h0 : a₁ = 0; · rw [h0, Polynomial.natDegree_zero]; omega
      · have hlt := Polynomial.degree_modByMonic_lt (Char2Chowla.Part5.split1 r) hDm
        rw [Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hDm.ne_zero] at hlt
        have : a₁.natDegree < D.natDegree := WithBot.coe_lt_coe.mp hlt; omega
    have hlt_v : ∀ v ∈ V, (a₁ + v).natDegree < D.natDegree + dG := fun v hv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt ha1_lt (by have := (split_deg_le_shiftMaxDeg h i).2; omega))
    have hmb_gap : (2 * L + 1) * (m - (m - (2 * K - 1))) ≤ m / 10 := by
      have hhs_24 : 2 * (L * hstar) ≤ m / 12 := by
        have hLD : L * hstar ≤ L * D₀ := Nat.mul_le_mul_left L (by omega); omega
      have h1 : m - (m - (2 * K - 1)) ≤ 2 * K := by omega
      have h2 := Nat.mul_le_mul_left (2 * L + 1) h1
      have h3 : (2 * L + 1) * (2 * K) ≤ 6 * (L * K) := by nlinarith only [hL]
      have h4 : 4 * (L * K) ≤ L * hstar := by nlinarith only [hKm.2, hKmax_le]
      omega
    exact ap_unified_slice_L1 (m_box := m - (2 * K - 1)) (K := K) hL hDm hDm le_rfl hlt_v
      (by omega) hD_le hKm.1 (by omega) (by omega) (by omega) (by omega) hmb_gap (by omega) (by omega)
      hj0_ge hjh_D0 hj0_cap hR_sum h2j0 h2hs hrk h2gap hlog20
      _ (fun G => ⟨by positivity, dilated_even_fTerm_le_one h d hDm (by omega) ⟨a₁ + D * G.1, by
        have hMd := ap_monic_deg_of_lt hDm ha1_lt G
        rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hMd.1.ne_zero, hMd.2]; exact_mod_cast (by omega : D.natDegree + dG < 2 * m / 2 + 1)⟩⟩)
      (fun G Sp => by
        have hMd := ap_monic_deg_of_lt hDm ha1_lt G
        have hDF1 : D ∣ (a₁ + D * G.1 + Char2Chowla.Part5.split1 r) := (dvd_mod_add_iff_b3 hDm).mpr (by
          rw [show a₁ + D * G.1 + a₁ = (a₁ + a₁) + D * G.1 by ring, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]; exact dvd_mul_right D G.1)
        exact dilated_ap_even_fibre_avg_le_vdc hinj hd hr hKm.1 (by omega) (by omega)
          (F₁ := ⟨a₁ + D * G.1, hMd.1, by rw [hMd.2]; dsimp only [D, dG]; omega⟩) hDF1 Sp)
  calc dilatedApFibreL1 h d (2 * m) D r
      ≤ (1 / 2 : ℝ) ^ Kmax + ∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * (Cslice * (((D.natDegree + 1 : ℕ) : ℝ) * (K : ℝ) ^ 2 / (m : ℝ))) :=
        (dilated_ap_even_rew_split h d hDm (by omega)).trans
          (add_le_add le_rfl (Finset.sum_le_sum (fun K hK => mul_le_mul_of_nonneg_left (hslice_bd K hK) (by positivity))))
    _ ≤ (((D.natDegree + 1 : ℕ) : ℝ)) / (m : ℝ) + 6 * Cslice * (((D.natDegree + 1 : ℕ) : ℝ) / (m : ℝ)) := by
        refine add_le_add (h2Kmax.trans (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos _) (by positivity))) ?_
        calc _ = (∑ K ∈ Finset.Icc 1 Kmax, (1 / 2 : ℝ) ^ K * (K : ℝ) ^ 2) * (Cslice * (((D.natDegree + 1 : ℕ) : ℝ) / (m : ℝ))) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun K _ => by ring)
          _ ≤ 6 * (Cslice * (((D.natDegree + 1 : ℕ) : ℝ) / (m : ℝ))) :=
              mul_le_mul_of_nonneg_right (geom_sum_two_pow_neg_mul_sq_b3 Kmax) (mul_nonneg hCslice_nn (by positivity))
          _ = _ := by ring
    _ = _ := by ring

/-! ## §4. Headline Theorems: Global Dilated-Shift Möbius Chowla -/

/-- **Theorem (Global Dilated-Shift AP Möbius Chowla — Fibre `L¹` Form)**:
for ALL `L ≥ 1`, injective `h : Fin L → (ZMod 2)[X]`, ALL `n ≥ 1`, ALL compatible tuples `d`
with `3 * deg(tupleLcm d) ≤ n / 2`, and ALL CRT witnesses `r` (`∀ i, (d i)^2 ∣ r + h i`):
`dilatedApFibreL1 h d n (tupleLcm d) r ≤ C * ((deg(tupleLcm d) + 1) / n)`. -/
theorem thm_global_dilated_ap_chowla (L : ℕ) (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ d : Fin L → (ZMod 2)[X],
      isCompatibleTuple h d →
      3 * (tupleLcm d).natDegree ≤ n / 2 →
      ∀ r : (ZMod 2)[X], (∀ i, (d i) ^ 2 ∣ r + h i) →
        dilatedApFibreL1 h d n (tupleLcm d) r ≤
          C * (((tupleLcm d).natDegree + 1 : ℝ) / (n : ℝ)) := by
  set V := fibreShifts h; set H_max := shiftMaxDeg h; set D_bad := (badShiftPoly h).natDegree
  obtain ⟨M₀, hM0_ge, hM0_spec⟩ := ap_exists_large_m_params L D_bad H_max hL
  set Csqf : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  set Creg2 : ℝ := ∑ p ∈ (V ×ˢ V).filter (fun p => p.1 ≠ p.2),
    64 * Real.exp 3 * (2 : ℝ) ^ (2 * (p.1 + p.2).natDegree + 1) * eulerFacSq (p.1 + p.2)
  set Ctail : ℝ := 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4
  set C3fac : ℝ := 1 + (2 : ℝ) ^ (6 * L + 5) * (L : ℝ)
  set C4bfac : ℝ := 1 + ((2 : ℝ) ^ (6 * L + 5) * (L : ℝ)) ^ 2
  set Ggeom : ℝ := (1 - (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)))⁻¹
  set Cslice : ℝ := (L : ℝ) * (2 * Csqf ^ 2 + 1) + 20004 * (L : ℝ) + 40000 + 9 ^ 5 * 4096 * Creg2 +
    2 * Ctail + 4 + 4 * (L : ℝ) * C3fac * Ggeom + 25 * C4bfac * Ggeom
  set C : ℝ := 3 * (6 * Cslice + 1) + 300 * (L : ℝ) + 3 * (M₀ : ℝ) + 10
  have hCslice_nn : 0 ≤ Cslice := by
    have hR2nn : 0 ≤ Creg2 := Finset.sum_nonneg (fun p _ => by have _ := eulerFacSq_nonneg (p.1 + p.2); positivity)
    have hGnn : 0 ≤ Ggeom := inv_nonneg.mpr (by
      have hlt' : (2 : ℝ) ^ (-(1 : ℝ) / ((2 ^ (6 * L + 5) : ℕ) : ℝ)) < 1 := by
        rw [neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by positivity))
      linarith only [hlt'])
    dsimp only [Cslice, Ctail, C3fac, C4bfac]
    have h1 : 0 ≤ (L : ℝ) * (2 * Csqf ^ 2 + 1) := by positivity
    have h2 : 0 ≤ 4 * (L : ℝ) * (1 + 2 ^ (6 * L + 5) * (L : ℝ)) * Ggeom := mul_nonneg (by positivity) hGnn
    have h3 : 0 ≤ 25 * (1 + (2 ^ (6 * L + 5) * (L : ℝ)) ^ 2) * Ggeom := mul_nonneg (by positivity) hGnn
    linarith only [h1, h2, h3, hR2nn, show (0 : ℝ) ≤ 20004 * (L : ℝ) + 40000 + 2 * (2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) ^ 2 + 2 * (2 : ℝ) ^ (6 * L + 4) * (L : ℝ) + 4) + 4 by positivity]
  have hCpos : 0 < C := by dsimp only [C]; linarith only [hCslice_nn, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) M₀]
  refine ⟨C, hCpos, fun n hn d hcomp hD3 r hr => ?_⟩
  set m := n / 2; let D := tupleLcm d; have hDm := tupleLcm_monic d
  by_cases htriv : m < M₀ ∨ m < 100 * L * D.natDegree
  · refine (dilatedApFibreL1_le_one h d hDm (by omega)).trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [mul_div_assoc', one_le_div hn_pos]
    have hD1 : (1 : ℝ) ≤ (D.natDegree : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D.natDegree]
    rcases htriv with hm_sm | hm_D
    · have hn_le : (n : ℝ) ≤ 3 * (M₀ : ℝ) + 2 := by exact_mod_cast (by omega : n ≤ 3 * M₀ + 2)
      nlinarith only [hn_le, hD1, hCslice_nn, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) M₀]
    · have hn_le : (n : ℝ) ≤ 300 * (L : ℝ) * ((D.natDegree : ℝ) + 1) + 2 := by
        have h1 : n ≤ 300 * L * (D.natDegree + 1) + 2 := by
          have hm1 : n ≤ 2 * m + 1 := by omega
          have hm2 : 2 * m ≤ 200 * L * D.natDegree := by linarith [hm_D]
          have hm3 : 200 * L * D.natDegree ≤ 300 * L * (D.natDegree + 1) := by
            have : 200 * D.natDegree ≤ 300 * (D.natDegree + 1) := by omega
            calc 200 * L * D.natDegree = L * (200 * D.natDegree) := by ring
              _ ≤ L * (300 * (D.natDegree + 1)) := Nat.mul_le_mul_left L this
              _ = 300 * L * (D.natDegree + 1) := by ring
          omega
        exact_mod_cast h1
      nlinarith only [hn_le, hD1, hCslice_nn, Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) M₀]
  · push Not at htriv
    obtain ⟨hj0_ge, hjh_D0, hj0_cap, hR_sum, h2j0, h2hs, hrk, h2gap, hlog20⟩ := hM0_spec m htriv.1
    have hn_le_3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hscale : (6 * Cslice + 1) * ((D.natDegree + 1 : ℕ) : ℝ) / (m : ℝ) ≤
        C * (((D.natDegree : ℝ) + 1) / (n : ℝ)) := by
      rw [mul_div_assoc', div_le_div_iff₀ hm_pos hn_pos]; push_cast
      have h1 : 3 * (6 * Cslice + 1) ≤ C := by dsimp only [C]; linarith only [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) M₀]
      calc (6 * Cslice + 1) * ((D.natDegree : ℝ) + 1) * (n : ℝ)
          ≤ (6 * Cslice + 1) * ((D.natDegree : ℝ) + 1) * (3 * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hn_le_3m (mul_nonneg (by linarith) (by positivity))
        _ = 3 * (6 * Cslice + 1) * ((D.natDegree : ℝ) + 1) * (m : ℝ) := by ring
        _ ≤ C * ((D.natDegree : ℝ) + 1) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hm_pos.le
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hkm : k = m := by omega
      subst hkm; have heq : n = 2 * m := by omega
      rw [heq]
      refine (dilated_ap_even_case_bound hL hinj hcomp.1 hr htriv.1 hM0_ge htriv.2 hj0_ge hjh_D0 hj0_cap hR_sum h2j0 h2hs hrk h2gap hlog20 rfl).trans ?_
      rw [← heq]; exact hscale
    · have hkm : k = m := by omega
      subst hkm; have heq : n = 2 * m + 1 := by omega
      rw [heq]
      have hodd := dilated_ap_odd_case_bound hL hinj hcomp.1 hr htriv.1 hM0_ge htriv.2 hj0_ge hjh_D0 hj0_cap hR_sum h2j0 h2hs hrk h2gap hlog20
      have hle6 : Cslice * ((D.natDegree + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (6 * Cslice + 1) * ((D.natDegree + 1 : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith only [hCslice_nn, Nat.cast_nonneg (α := ℝ) (D.natDegree + 1)]) hm_pos.le
      refine (hodd.trans hle6).trans ?_
      rw [← heq]; exact hscale

/-- **Corollary (Global Dilated-Shift AP Möbius Chowla — Ordinary Correlation Form)**. -/
theorem thm_global_dilated_ap_chowla_corr (L : ℕ) (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ d : Fin L → (ZMod 2)[X],
      isCompatibleTuple h d →
      3 * (tupleLcm d).natDegree ≤ n / 2 →
      ∀ r : (ZMod 2)[X], (∀ i, (d i) ^ 2 ∣ r + h i) →
        |dilatedApCorr h d n (tupleLcm d) r| ≤
          C * (((tupleLcm d).natDegree + 1 : ℝ) / (n : ℝ)) := by
  obtain ⟨C, hCpos, hbd⟩ := thm_global_dilated_ap_chowla L hL h hinj
  exact ⟨C, hCpos, fun n hn d hcomp hD3 r hr =>
    (abs_dilatedApCorr_le_dilatedApFibreL1 h d n (tupleLcm d) r).trans (hbd n hn d hcomp hD3 r hr)⟩

/-- **Explicit Dilated-Shift Möbius Correlation Form** over `G ∈ MonicDeg (n - 2 * deg D)`:
`|2^{-(n - 2k)} ∑_{G} ∏_i μ((D /ₘ d i)^2 * G + (r + h i) /ₘ (d i)^2)| ≤ C * ((k + 1) / n)`. -/
theorem thm_global_dilated_mobius_explicit (L : ℕ) (hL : 1 ≤ L) (h : Fin L → (ZMod 2)[X])
    (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ d : Fin L → (ZMod 2)[X],
      isCompatibleTuple h d →
      3 * (tupleLcm d).natDegree ≤ n / 2 →
      ∀ r : (ZMod 2)[X], (∀ i, (d i) ^ 2 ∣ r + h i) →
        r.degree < ((tupleLcm d) ^ 2).degree →
        |(1 / (2 : ℝ) ^ (n - 2 * (tupleLcm d).natDegree)) *
          ∑ G : MonicDeg (n - 2 * (tupleLcm d).natDegree),
            ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
              ((tupleLcm d /ₘ d i) ^ 2 * G.1 + (r + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ)| ≤
          C * (((tupleLcm d).natDegree + 1 : ℝ) / (n : ℝ)) := by
  obtain ⟨C, hCpos, hbd⟩ := thm_global_dilated_ap_chowla_corr L hL h hinj
  refine ⟨C, hCpos, fun n hn d hcomp hD3 r hr hrdeg => ?_⟩
  let D := tupleLcm d; have hDm := tupleLcm_monic d
  have hD3' : 3 * D.natDegree ≤ n / 2 := hD3
  have hD2m : (D ^ 2).Monic := hDm.pow 2
  have hD2d : (D ^ 2).natDegree = 2 * D.natDegree := Polynomial.natDegree_pow D 2
  have heq : (1 / (2 : ℝ) ^ (n - 2 * D.natDegree)) *
        ∑ G : MonicDeg (n - 2 * D.natDegree),
          ((∏ i : Fin L, Char2Chowla.Part5.muZMod2
            ((D /ₘ d i) ^ 2 * G.1 + (r + h i) /ₘ (d i) ^ 2) : ℤ) : ℝ) =
      dilatedApCorr h d n D r := by
    unfold dilatedApCorr; rw [hD2d]; congr 1
    refine Finset.sum_bij (fun G _ => ⟨D ^ 2 * G.1 + r, by
      have hDGm : (D ^ 2 * G.1).Monic := hD2m.mul G.2.1
      have hDGd : (D ^ 2 * G.1).natDegree = n := by
        rw [Polynomial.natDegree_mul hD2m.ne_zero G.2.1.ne_zero, hD2d, G.2.2]; omega
      have hrlt : r.degree < (D ^ 2 * G.1).degree := by
        rw [Polynomial.degree_eq_natDegree hDGm.ne_zero, hDGd]
        exact lt_of_lt_of_le hrdeg (by rw [Polynomial.degree_eq_natDegree hD2m.ne_zero, hD2d]; exact_mod_cast (by omega : 2 * D.natDegree ≤ n))
      exact ⟨hDGm.add_of_left hrlt, by rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hrlt)]; exact hDGd⟩⟩) ?_ ?_ ?_ ?_
    · intro G _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [add_sub_cancel_right]; exact dvd_mul_right (D ^ 2) G.1
    · intro G₁ _ G₂ _ heq'; exact Subtype.ext (mul_left_cancel₀ hD2m.ne_zero (add_right_cancel (congrArg Subtype.val heq')))
    · intro F hF
      obtain ⟨G, hG⟩ := (Finset.mem_filter.mp hF).2
      have hFeq : F.1 = D ^ 2 * G + r := by
        have h1 : F.1 - r = D ^ 2 * G := hG
        linear_combination h1
      have hG0 : G ≠ 0 := fun h0 => by
        rw [h0, mul_zero, zero_add] at hFeq
        have : F.1.degree < (D ^ 2).degree := hFeq ▸ hrdeg
        rw [Polynomial.degree_eq_natDegree F.2.1.ne_zero, F.2.2, Polynomial.degree_eq_natDegree hD2m.ne_zero, hD2d] at this
        have hlt : n < 2 * D.natDegree := WithBot.coe_lt_coe.mp this; omega
      have hDG_gt : r.degree < (D ^ 2 * G).degree := by
        refine lt_of_lt_of_le hrdeg ?_
        rw [Polynomial.degree_eq_natDegree hD2m.ne_zero, Polynomial.degree_eq_natDegree (mul_ne_zero hD2m.ne_zero hG0),
          Polynomial.natDegree_mul hD2m.ne_zero hG0]; exact_mod_cast Nat.le_add_right _ _
      have hGd : G.natDegree = n - 2 * D.natDegree := by
        have hd' : F.1.natDegree = (D ^ 2 * G).natDegree := by
          rw [hFeq, Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_left_of_degree_lt hDG_gt)]
        rw [F.2.2, Polynomial.natDegree_mul hD2m.ne_zero hG0, hD2d] at hd'; omega
      exact ⟨⟨G, monic_of_ne_zero hG0, hGd⟩, Finset.mem_univ _, Subtype.ext hFeq.symm⟩
    · intro G _; refine congrArg (Int.cast (R := ℝ)) (Finset.prod_congr rfl (fun i _ => congrArg Char2Chowla.Part5.muZMod2 ?_))
      have h1 := Polynomial.modByMonic_add_div D (d i)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hcomp.1 i)).mpr (dvd_tupleLcm hcomp.1 i), zero_add] at h1
      have h2 := Polynomial.modByMonic_add_div (r + h i) ((d i) ^ 2)
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd ((hcomp.1 i).pow 2)).mpr (hr i), zero_add] at h2
      have hmul : D ^ 2 * G.1 + r + h i = (d i) ^ 2 * ((D /ₘ d i) ^ 2 * G.1 + (r + h i) /ₘ (d i) ^ 2) := by
        rw [mul_add, h2, ← mul_assoc, ← mul_pow, h1]; ring
      rw [hmul, Polynomial.mul_divByMonic_cancel_left _ ((hcomp.1 i).pow 2)]
  rw [heq]; exact hbd n hn d hcomp hD3 r hr

end Char2Chowla.Part28b3
