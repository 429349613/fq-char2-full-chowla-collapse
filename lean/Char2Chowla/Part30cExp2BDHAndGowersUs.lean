/-
Released under the MIT license.
Depends on upstream `CappuChira/fq-char2-full-chowla-collapse` (MIT license).
-/
import Char2Chowla.Part30bUniformMovingShiftFq
import Char2Chowla.Part25c3UniformShiftAndBDH
import Char2Chowla.Part25d3PolyGenVonNeumann

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 30c: Exponent-2 Level-1 BDH Variance, All-Order Gowers `U^s` Exponent Doubling & Generalized von Neumann / ANF Sarnak over `𝔽₂[X]`

Lifts `Part30b`'s uniform moving-shift exponent-2 Walsh `L^∞` theorem
(`cor_exp2_uniform_moving_shift_walsh_linfty_ZMod2`) through `Part25c3`, `Part25d1`, `Part25d2`,
and `Part25d3` to prove:

1. **Bridge (`§1`)**: `muK_eq_muZMod2`, `walshCoeff_eq_fullSpaceWalshCorrK_ZMod2`, and
   `lem_exp2_uniform_large_shift_walsh_linfty_ZMod2` upgrading `Part25c3.lem_uniform_large_shift_walsh_linfty`
   from `O(1 / n)` to `O((log n)^2 / n^2)`.
2. **Exponent-2 Level-1 Barban–Davenport–Halberstam Variance (`§2`)**:
   - `thm_exp2_level1_bdh_variance_explicit_main_ZMod2`:
     `bdhVariance h n D ≤ (1 + L^2) * 2^{D - n} + C * (log n)^2 / n^2` (`1 ≤ D < n`).
   - `thm_exp2_level1_bdh_variance_ZMod2`:
     `bdhVariance h n D ≤ C * (2^{D - n} + (log n)^2 / n^2)` (`1 ≤ D < n`), upgrading
     `Part25c3.thm_bdh_level_one`.
   - `cor_exp2_level1_bdh_variance_mu_ZMod2`: single-Möbius `L = 1` specialization with exact
     diagonal constant `1`: `bdhVariance ![0] n D ≤ 2^{D - n} + C * (log n)^2 / n^2`.
3. **All-Order `s ≥ 2` Gowers `U^s` Exponent Doubling (`§3`)**:
   - Moving-shift uniform `2^s`-th power and root-extracted forms
     (`thm_exp2_uniform_moving_shift_gowers_Us_pow_ZMod2`, `thm_exp2_uniform_moving_shift_gowers_Us_ZMod2`).
   - Fixed-shift-tuple shifted-product forms (`thm_exp2_shifted_prod_gowers_Us_pow_ZMod2`,
     `thm_exp2_shifted_prod_gowers_Us_ZMod2`).
   - Single-Möbius headline theorems (`thm_exp2_gowers_Us_pow_ZMod2`, `thm_exp2_gowers_Us_ZMod2`):
     `‖μ‖_{U^s(V_n)}^{2^s} ≤ C_s * ((log n) / n)^4` and
     `‖μ‖_{U^s(V_n)} ≤ C_s * ((log n) / n)^{1 / 2^{s - 2}}` for all `s ≥ 2`, `n ≥ 2`
     (doubling the exponent of `Part25d2.thm_mu_gowers_us_uniformity` from `1 / 2^{s - 1}` to
     `1 / 2^{s - 2}`).
4. **Generalized von Neumann & All-Degree `d ≥ 1` Polynomial-Phase (ANF) Sarnak Exponent Doubling (`§4`)**:
   - `thm_exp2_finite_complexity_configs_ZMod2`: upgrades `Part25d3.cor_mu_finite_complexity_configs`
     from `O_Ψ(n^{-1 / 2^s})` to `O_Ψ(((log n) / n)^{1 / 2^{s - 1}})` for all complexity `s ≥ 1`.
   - `thm_exp2_poly_sarnak_all_deg_ZMod2` and `thm_exp2_shifted_prod_poly_sarnak_all_deg_ZMod2`:
     for every ANF degree `d ≥ 1`, upgrades the `U^{d+1}`-controlled Sarnak rate from
     `O(n^{-1 / 2^d})` to `O(((log n) / n)^{1 / 2^{d - 1}})` uniformly over all
     `Φ : (ZMod 2)[X] → ZMod 2` with `ANFDegreeLe d Φ`.

Every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Char2Chowla.Part30c

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part16
open Char2Chowla.Part25b1
open Char2Chowla.Part25b2
open Char2Chowla.Part25c3
open Char2Chowla.Part25d1
open Char2Chowla.Part25d2
open Char2Chowla.Part25d3
open Char2Chowla.Part27a1
open Char2Chowla.Part30a
open Char2Chowla.Part30b
open scoped Classical

/-! ## §1. Bridge between `Part30b` (`ZMod 2`) and `Part25b2`/`Part25c3` -/

private theorem muK_eq_pow_factors_of_squarefree {K : Type*} [Field K] {F : K[X]}
    (hF : Squarefree F) :
    muK F = (-1 : ℤ) ^ (UniqueFactorizationMonoid.factors F).card := by
  simp only [muK, hF, ↓reduceIte]
  have hF0 : F ≠ 0 := hF.ne_zero
  have hcard : ∀ {s t : Multiset K[X]}, Multiset.Rel Associated s t → s.card = t.card := by
    intro s t h; induction h with
    | zero => rfl
    | cons _ _ ih => simp [ih]
  congr 1
  exact hcard (UniqueFactorizationMonoid.factors_unique
    (fun p hp => UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp)
    (fun p hp => UniqueFactorizationMonoid.irreducible_of_factor p hp)
    ((UniqueFactorizationMonoid.prod_normalizedFactors hF0).trans
      (UniqueFactorizationMonoid.factors_prod hF0).symm))

/-- Exact pointwise equality between `Part27a1.muK` (specialized to `ZMod 2`) and `Part5.muZMod2`. -/
theorem muK_eq_muZMod2 (F : (ZMod 2)[X]) :
    muK F = Char2Chowla.Part5.muZMod2 F := by
  by_cases hsf : Squarefree F
  · rw [muK_eq_pow_factors_of_squarefree hsf, Char2Chowla.Part5.mu_eq_pow_factors F hsf]
  · rw [muK_of_not_squarefree hsf, Char2Chowla.Part5.mu_of_not_squarefree F hsf]

/-- Cast equality between `Part1.signZ2` and `Part25b2A.boolPhase`. -/
theorem signZ2_cast_eq_boolPhase {V : Type*} (Φ : V → ZMod 2) (x : V) :
    (signZ2 (Φ x) : ℝ) = Part25b2A.boolPhase Φ x := by
  unfold signZ2 Part25b2A.boolPhase
  split_ifs <;> norm_num

/-- Exact identity `Part25b2.walshCoeff h n γ = fullSpaceWalshCorrK (ZMod 2) h n γ`. -/
theorem walshCoeff_eq_fullSpaceWalshCorrK_ZMod2 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ)
    (γ : (ZMod 2)[X] →+ ZMod 2) :
    Part25b2.walshCoeff h n γ = fullSpaceWalshCorrK (ZMod 2) h n γ := by
  unfold Part25b2.walshCoeff fullSpaceWalshCorrK fullSpacePhaseCorrK
  have hq : (qK (ZMod 2) : ℝ) = (2 : ℝ) := by simp [qK, ZMod.card]
  rw [hq]
  congr 1
  rw [Int.cast_sum]
  refine Finset.sum_congr (by ext x; simp) (fun F _ => ?_)
  rw [Int.cast_mul, signZ2_cast_eq_boolPhase, mul_comm]
  congr 2
  refine Finset.prod_congr rfl (fun i _ => (muK_eq_muZMod2 _).symm)

/-- **Uniform Moving-Shift Exponent-2 Walsh `L^∞` Bridge**:
Upgrades `Part25c3.lem_uniform_large_shift_walsh_linfty` from `O(1 / n)` to
`O((log n)^2 / n^2)` for all `L ≥ 1`, `r : ℕ`, `n ≥ 2`, all injective
`shifts : Fin (L * 2^r) → (ZMod 2)[X]` with `deg < n`, and all `γ : (ZMod 2)[X] →+ ZMod 2`. -/
theorem lem_exp2_uniform_large_shift_walsh_linfty_ZMod2 (L r : ℕ) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∀ shifts : Fin (L * 2 ^ r) → (ZMod 2)[X], Function.Injective shifts →
        (∀ i, (shifts i).natDegree < n) →
        ∀ γ : (ZMod 2)[X] →+ ZMod 2,
          |Part25b2.walshCoeff shifts n γ| ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  have hM : 1 ≤ L * 2 ^ r := Nat.mul_pos hL (Nat.pos_of_ne_zero (pow_ne_zero r (by decide)))
  obtain ⟨C, hCpos, hC⟩ := cor_exp2_uniform_moving_shift_walsh_linfty_ZMod2 (L := L * 2 ^ r) hM
  refine ⟨C, hCpos, fun n hn shifts hinj hdeg γ => ?_⟩
  rw [walshCoeff_eq_fullSpaceWalshCorrK_ZMod2]
  exact hC n hn shifts hinj hdeg γ

/-! ## §2. Exponent-2 Level-1 Barban–Davenport–Halberstam (BDH) Variance over `𝔽₂[X]` -/

private theorem sum_monicDivisorCount_le_30c {n D : ℕ} (hD : D ≤ n) :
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
              have := Polynomial.mem_degreeLT.mp H'.2
              rw [Polynomial.degree_eq_natDegree hH0] at this
              exact WithBot.coe_lt_coe.mp this
            have hdiv := Polynomial.natDegree_divByMonic H'.1 Q.2.1
            have hDle := Q.2.1.natDegree_le_of_dvd hH0 hm.2
            rw [Q.2.2] at hDle hdiv
            rw [Polynomial.degree_eq_natDegree hq0]
            exact_mod_cast (show (H'.1 /ₘ Q.1).natDegree < n - D by rw [hdiv]; omega)
        · exact Polynomial.mem_degreeLT.mpr (by rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _)⟩
    refine (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun H₁ h1 H₂ h2 heq => by
        have m1 := Finset.mem_filter.mp h1; have m2 := Finset.mem_filter.mp h2
        have hq := congrArg Subtype.val heq; dsimp only [f] at hq
        rw [dite_eq_left m1, dite_eq_left m2] at hq
        have d1 := Polynomial.modByMonic_add_div H₁ Q.1
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr m1.2, zero_add] at d1
        have d2 := Polynomial.modByMonic_add_div H₂ Q.1
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd Q.2.1).mpr m2.2, zero_add] at d2
        rw [← d1, ← d2, hq])).trans_eq (card_degreeLT_zmod2 _)
  calc (∑ Q : MonicDeg D, (Vn0.filter (fun H => Q.1 ∣ H)).card)
      ≤ ∑ _Q : MonicDeg D, 2 ^ (n - D) := Finset.sum_le_sum (fun Q _ => hper Q)
    _ = 2 ^ D * 2 ^ (n - D) := by simp [card_monic_deg_zmod2]
    _ = 2 ^ n := by rw [← pow_add, Nat.add_sub_of_le hD]

private theorem meanSqProdMu_le_one_30c {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ) :
    meanSqProdMu h n ≤ 1 := by
  unfold meanSqProdMu
  calc (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n, (prodMu h F.1) ^ 2
      ≤ (1 / (2 : ℝ) ^ n) * ∑ _F : MonicDeg n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun F _ => by
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (Part25b2.abs_prod_mu_le_one (fun i => F.1 + h i))))
          (by positivity)
    _ = 1 := by simp [card_monic_deg_zmod2]

private theorem abs_shiftCorr_le_one_30c {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ)
    (H : (ZMod 2)[X]) : |shiftCorr h n H| ≤ 1 := by
  unfold shiftCorr
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ n)]
  calc _ ≤ (1 / (2 : ℝ) ^ n) * ∑ _F : MonicDeg n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F _ => by
          rw [abs_mul]; unfold prodMu
          exact (mul_le_mul (Part25b2.abs_prod_mu_le_one (fun i => F.1 + h i))
            (Part25b2.abs_prod_mu_le_one (fun i => F.1 + H + h i))
            (abs_nonneg _) zero_le_one).trans_eq (mul_one _)))) (by positivity)
    _ = 1 := by simp [card_monic_deg_zmod2]

private theorem shiftCorr_eq_walshCoeff_zero_30c {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ)
    (H : (ZMod 2)[X]) :
    shiftCorr h n H =
      Part25b2.walshCoeff (fun i : Fin (L * 2 ^ 1) =>
        if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H) n 0 := by
  unfold shiftCorr Part25b2.walshCoeff prodMu Part25b2.boolPhase Part25b2A.boolPhase
  congr 1
  refine Finset.sum_congr rfl (fun F _ => ?_)
  simp only [AddMonoidHom.zero_apply, ↓reduceIte, one_mul]
  rw [← Int.cast_mul]; congr 1
  let e : Fin L ⊕ Fin L ≃ Fin (L * 2 ^ 1) :=
    { toFun := fun x => match x with | Sum.inl j => ⟨j.1, by omega⟩ | Sum.inr j => ⟨L + j.1, by omega⟩
      invFun := fun i => if hi : i.1 < L then Sum.inl ⟨i.1, hi⟩ else Sum.inr ⟨i.1 - L, by omega⟩
      left_inv := fun x => by rcases x with j | j <;> simp [j.2]
      right_inv := fun i => by
        dsimp only; split_ifs with hi
        · ext; rfl
        · ext; dsimp only; omega }
  symm
  rw [← Equiv.prod_comp e (fun i : Fin (L * 2 ^ 1) =>
      Char2Chowla.Part5.muZMod2 (F.1 + if hi : i.1 < L then h ⟨i.1, hi⟩ else h ⟨i.1 - L, by omega⟩ + H)),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl (fun j _ => by
      simp only [e, Equiv.coe_fn_mk, j.2, ↓reduceDIte, Fin.eta])
  · refine Finset.prod_congr rfl (fun j _ => by
      simp only [e, Equiv.coe_fn_mk]
      rw [dite_eq_right (show ¬ (L + j.1 < L) by omega)]
      have hj : (⟨L + j.1 - L, by omega⟩ : Fin L) = j := Fin.ext (by simp)
      rw [hj]; congr 1; ring)

/-- **Exponent-2 Level-1 BDH Variance (Explicit Main-Term Constant)**:
For all `L ≥ 1` and injective `h : Fin L → (ZMod 2)[X]`, there exists `C > 0` such that
for all `1 ≤ D < n`:
`bdhVariance h n D ≤ (1 + L^2) * 2^{D - n} + C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_level1_bdh_variance_explicit_main_ZMod2 (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n D : ℕ, 1 ≤ D → D < n →
      bdhVariance h n D ≤
        (1 + (L : ℝ) ^ 2) * (2 : ℝ) ^ ((D : ℤ) - n) +
        C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lem_exp2_uniform_large_shift_walsh_linfty_ZMod2 L 1 hL
  set Hmax : ℕ := Finset.univ.sup (fun i : Fin L => (h i).natDegree)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_small : ℝ := ((Hmax + 2 : ℕ) : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := C_small + C₁
  refine ⟨C, by dsimp only [C, C_small]; positivity, fun n D hD1 hDn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [bdh_variance_exact_identity h n D hDn.le]
  set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0
  have hdiag : (2 : ℝ) ^ ((D : ℤ) - n) * meanSqProdMu h n ≤ (2 : ℝ) ^ ((D : ℤ) - n) :=
    (mul_le_mul_of_nonneg_left (meanSqProdMu_le_one_30c h n) (by positivity)).trans_eq (mul_one _)
  by_cases hsmall : n ≤ Hmax
  · have hoff : (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ) * shiftCorr h n H ≤ 1 := by
      calc _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H _ =>
              (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_shiftCorr_le_one_30c h n H))
                (Nat.cast_nonneg _)).trans_eq (mul_one _))) (by positivity)
        _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast sum_monicDivisorCount_le_30c hDn.le) (by positivity)
        _ = 1 := by rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have h1_le : (1 : ℝ) ≤ C_small * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      have hsq_n : (n : ℝ) ^ 2 ≤ ((Hmax + 2 : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ hn_pos.le (by exact_mod_cast (by omega : n ≤ Hmax + 2)) 2
      have hsq_l : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
      dsimp only [C_small]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
      exact mul_le_mul hsq_n hsq_l (sq_nonneg _) (sq_nonneg _)
    have hdiag_le : (2 : ℝ) ^ ((D : ℤ) - n) ≤ (1 + (L : ℝ) ^ 2) * (2 : ℝ) ^ ((D : ℤ) - n) :=
      le_mul_of_one_le_left (by positivity) (by nlinarith)
    have hCs_le : C_small ≤ C := by dsimp only [C]; linarith
    have hoff_le : (1 : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
      h1_le.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCs_le (sq_nonneg _)) (sq_nonneg _))
    linarith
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
              ((mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_shiftCorr_le_one_30c h n H))
                (Nat.cast_nonneg _)).trans_eq (mul_one _)).trans (hdiv_le H))) (by positivity)
        _ = (BadH.card : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (L : ℝ) ^ 2 * (2 : ℝ) ^ ((D : ℤ) - n) := by
            have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ D = (2 : ℝ) ^ ((D : ℤ) - n) := by
              rw [← zpow_natCast (2 : ℝ) D, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
            rw [hpow]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hBad_card) (by positivity)
    have hGood_le : (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCount D H : ℝ) * shiftCorr h n H ≤
        C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      have hper : ∀ H ∈ GoodH, |shiftCorr h n H| ≤ C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := fun H hH => by
        have hm := Finset.mem_filter.mp hH
        obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm.1).2
        have hHlt : H'.1.natDegree < n := by
          by_cases h0 : H'.1 = 0
          · rw [h0, Polynomial.natDegree_zero]; omega
          · have := Polynomial.mem_degreeLT.mp H'.2
            rw [Polynomial.degree_eq_natDegree h0] at this
            exact WithBot.coe_lt_coe.mp this
        have hdeg_sh : ∀ i : Fin (L * 2 ^ 1), (mkShifts H'.1 i).natDegree < n := fun i => by
          dsimp only [mkShifts]; split_ifs with hi
          · exact lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin L => (h j).natDegree)
              (Finset.mem_univ (⟨i.1, hi⟩ : Fin L))) hsmall
          · exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt
              (lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin L => (h j).natDegree)
                (Finset.mem_univ (⟨i.1 - L, by omega⟩ : Fin L))) hsmall) hHlt)
        rw [shiftCorr_eq_walshCoeff_zero_30c h n H'.1]
        exact hC₁ n hn2 (mkShifts H'.1) hm.2 hdeg_sh 0
      calc _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCount D H : ℝ) *
                (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H hH =>
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hper H hH)) (Nat.cast_nonneg _))) (by positivity)
        _ = ((2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ GoodH, (monicDivisorCount D H : ℝ)) *
              (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by rw [← Finset.sum_mul]; ring
        _ ≤ ((2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ)) *
              (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
              (by positivity)) (by positivity)
        _ ≤ ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) * (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (by exact_mod_cast sum_monicDivisorCount_le_30c hDn.le) (by positivity)) (by positivity)
        _ = C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
            rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
    rw [hsplitH, mul_add]
    have hC1_le : C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by dsimp only [C, C_small]; linarith [show (0 : ℝ) ≤ ((Hmax + 2 : ℕ) : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity])
        (sq_nonneg _)) (sq_nonneg _)
    linarith only [hdiag, hBad_le, hGood_le, hC1_le]

/-- **HEADLINE THEOREM (Exponent-2 Level-1 Barban–Davenport–Halberstam Variance over `𝔽₂[X]`)**:
Exact upgrade of `Part25c3.thm_bdh_level_one` from `O(1 / n)` to `O((log n)^2 / n^2)`:
for all `L ≥ 1`, all injective `h : Fin L → (ZMod 2)[X]`, and all `1 ≤ D < n`:
`bdhVariance h n D ≤ C * (2^{D - n} + (Real.log n)^2 / n^2)`. -/
theorem thm_exp2_level1_bdh_variance_ZMod2 (L : ℕ) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n D : ℕ, 1 ≤ D → D < n →
      bdhVariance h n D ≤ C * ((2 : ℝ) ^ ((D : ℤ) - n) + (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := thm_exp2_level1_bdh_variance_explicit_main_ZMod2 L hL h hinj
  refine ⟨max (1 + (L : ℝ) ^ 2) C₀, by positivity, fun n D hD1 hDn => ?_⟩
  have h1 := hC₀ n D hD1 hDn
  rw [mul_add]
  exact h1.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **COROLLARY (Single-Möbius Exponent-2 Level-1 BDH Variance with Exact Diagonal Constant `1`)**:
For `μ` itself (`L = 1`, `h = ![0]`), there are zero shift collisions (`BadH = ∅`), giving
`bdhVariance (fun _ : Fin 1 => 0) n D ≤ 2^{D - n} + C * (Real.log n)^2 / n^2` for all `1 ≤ D < n`. -/
theorem cor_exp2_level1_bdh_variance_mu_ZMod2 :
    ∃ C > 0, ∀ n D : ℕ, 1 ≤ D → D < n →
      bdhVariance (fun _ : Fin 1 => (0 : (ZMod 2)[X])) n D ≤
        (2 : ℝ) ^ ((D : ℤ) - n) + C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lem_exp2_uniform_large_shift_walsh_linfty_ZMod2 1 1 le_rfl
  refine ⟨C₁, hC₁pos, fun n D hD1 hDn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  let h0 : Fin 1 → (ZMod 2)[X] := fun _ => 0
  rw [bdh_variance_exact_identity h0 n D hDn.le]
  set Vn0 := ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) n)).image Subtype.val).erase 0
  have hdiag : (2 : ℝ) ^ ((D : ℤ) - n) * meanSqProdMu h0 n ≤ (2 : ℝ) ^ ((D : ℤ) - n) :=
    (mul_le_mul_of_nonneg_left (meanSqProdMu_le_one_30c h0 n) (by positivity)).trans_eq (mul_one _)
  have hper : ∀ H ∈ Vn0, |shiftCorr h0 n H| ≤ C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := fun H hH => by
    have hHne : H ≠ 0 := (Finset.mem_erase.mp hH).1
    obtain ⟨H', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hH).2
    have hHlt : H'.1.natDegree < n := by
      have := Polynomial.mem_degreeLT.mp H'.2
      rw [Polynomial.degree_eq_natDegree hHne] at this
      exact WithBot.coe_lt_coe.mp this
    let sh : Fin (1 * 2 ^ 1) → (ZMod 2)[X] := fun i =>
      if hi : i.1 < 1 then h0 ⟨i.1, hi⟩ else h0 ⟨i.1 - 1, by omega⟩ + H'.1
    have hsh_inj : Function.Injective sh := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exfalso; dsimp only [sh, h0] at hij; simp only [zero_add] at hij; exact hHne hij.symm
      · exfalso; dsimp only [sh, h0] at hij; simp only [zero_add] at hij; exact hHne hij
      · rfl
    have hsh_deg : ∀ i : Fin (1 * 2 ^ 1), (sh i).natDegree < n := fun i => by
      fin_cases i
      · simp [sh, h0]; omega
      · simpa [sh, h0] using hHlt
    rw [shiftCorr_eq_walshCoeff_zero_30c h0 n H'.1]
    exact hC₁ n hn2 sh hsh_inj hsh_deg 0
  have hoff : (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ) * shiftCorr h0 n H ≤
      C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
    calc _ ≤ (2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ) *
              (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H hH =>
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hper H hH)) (Nat.cast_nonneg _))) (by positivity)
      _ = ((2 : ℝ) ^ (-(n : ℤ)) * ∑ H ∈ Vn0, (monicDivisorCount D H : ℝ)) *
            (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) := by rw [← Finset.sum_mul]; ring
      _ ≤ ((2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ n) * (C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by exact_mod_cast sum_monicDivisorCount_le_30c hDn.le) (by positivity)) (by positivity)
      _ = C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
          rw [_root_.zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity), one_mul]
  exact add_le_add hdiag hoff

/-! ## §3. All-Order `s ≥ 2` Gowers `U^s` Exponent Doubling over `𝔽₂[X]` -/

private theorem abs_finset_prod_le_one_30c {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    exact (mul_le_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem abs_prodMuOnVn_le_one_30c {L : ℕ} (h : Fin L → (ZMod 2)[X]) (n : ℕ)
    (g : Polynomial.degreeLT (ZMod 2) n) : |prodMuOnVn h n g| ≤ 1 := by
  unfold prodMuOnVn
  exact Part25b2.abs_prod_mu_le_one (fun i => Polynomial.X ^ n + g.1 + h i)

private theorem gowersNormPow_two_le_one_30c {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf : ∀ x, |f x| ≤ 1) : gowersNormPow 2 f ≤ 1 := by
  unfold gowersNormPow
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  have hprod : ∀ x : G, ∀ H : Fin 2 → G,
      (∏ ω : Fin 2 → Bool, f (x + ∑ i : Fin 2, if ω i then H i else 0)) ≤ 1 := fun x H =>
    (le_abs_self _).trans (abs_finset_prod_le_one_30c Finset.univ _ (fun _ _ => hf _))
  calc _ ≤ (1 / (Fintype.card G : ℝ) ^ (2 + 1)) * ∑ _x : G, ∑ _H : Fin 2 → G, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun H _ => hprod x H)))
          (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
        push_cast; field_simp [hGpos.ne']

private theorem gowersNormPow_prodMuOnVn_le_one_30c {L s : ℕ} (hs : 2 ≤ s)
    (h : Fin L → (ZMod 2)[X]) (n : ℕ) :
    gowersNormPow s (prodMuOnVn h n) ≤ 1 := by
  rw [gowers_inductive_u2_identity s hs]
  calc _ ≤ (1 / (Fintype.card (Polynomial.degreeLT (ZMod 2) n) : ℝ) ^ (s - 2)) *
          ∑ _H' : Fin (s - 2) → Polynomial.degreeLT (ZMod 2) n, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun H' _ =>
          gowersNormPow_two_le_one_30c (fun g => by
            unfold iterDelta
            exact abs_finset_prod_le_one_30c Finset.univ _ (fun _ _ => abs_prodMuOnVn_le_one_30c h n _))))
          (by positivity)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
        rw [Nat.cast_pow]; field_simp

private noncomputable def extendCharFromDegreeLT_30c (n : ℕ)
    (γ : Polynomial.degreeLT (ZMod 2) n →+ ZMod 2) : (ZMod 2)[X] →+ ZMod 2 where
  toFun F := γ ⟨F %ₘ Polynomial.X ^ n, by
    rw [Polynomial.mem_degreeLT]
    have := Polynomial.degree_modByMonic_lt F (Polynomial.monic_X_pow n)
    rwa [Polynomial.degree_X_pow] at this⟩
  map_zero' := by
    have h0 : (⟨(0 : (ZMod 2)[X]) %ₘ Polynomial.X ^ n, by
      rw [Polynomial.mem_degreeLT]
      have := Polynomial.degree_modByMonic_lt (0 : (ZMod 2)[X]) (Polynomial.monic_X_pow n)
      rwa [Polynomial.degree_X_pow] at this⟩ : Polynomial.degreeLT (ZMod 2) n) = 0 := Subtype.ext (by simp)
    rw [h0, map_zero]
  map_add' F₁ F₂ := by
    have hadd : (⟨(F₁ + F₂) %ₘ Polynomial.X ^ n, by
      rw [Polynomial.mem_degreeLT]
      have := Polynomial.degree_modByMonic_lt (F₁ + F₂) (Polynomial.monic_X_pow n)
      rwa [Polynomial.degree_X_pow] at this⟩ : Polynomial.degreeLT (ZMod 2) n) =
      ⟨F₁ %ₘ Polynomial.X ^ n, by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt F₁ (Polynomial.monic_X_pow n)
        rwa [Polynomial.degree_X_pow] at this⟩ +
      ⟨F₂ %ₘ Polynomial.X ^ n, by
        rw [Polynomial.mem_degreeLT]
        have := Polynomial.degree_modByMonic_lt F₂ (Polynomial.monic_X_pow n)
        rwa [Polynomial.degree_X_pow] at this⟩ := Subtype.ext (Polynomial.add_modByMonic F₁ F₂)
    rw [hadd, map_add]

private theorem extendChar_eval_monic_30c {n : ℕ} (γ : Polynomial.degreeLT (ZMod 2) n →+ ZMod 2)
    (g : Polynomial.degreeLT (ZMod 2) n) :
    extendCharFromDegreeLT_30c n γ (Polynomial.X ^ n + g.1) = γ g := by
  dsimp only [extendCharFromDegreeLT_30c, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr 1; apply Subtype.ext
  have hX0 : (Polynomial.X ^ n : (ZMod 2)[X]) %ₘ Polynomial.X ^ n = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow n)).mpr dvd_rfl
  dsimp only
  rw [Polynomial.add_modByMonic, hX0, zero_add,
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow n)).mpr
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.mem_degreeLT.mp g.2)]

private noncomputable def finBoolEquiv_30c (r : ℕ) : Fin (2 ^ r) ≃ (Fin r → Bool) :=
  ((Fintype.equivFin (Fin r → Bool)).trans (finCongr (by simp))).symm

private noncomputable def flatShifts_30c {L r n : ℕ} (h : Fin L → (ZMod 2)[X])
    (H' : Fin r → Polynomial.degreeLT (ZMod 2) n) : Fin (L * 2 ^ r) → (ZMod 2)[X] :=
  let e1 : Fin (L * 2 ^ r) ≃ Fin L × Fin (2 ^ r) := finProdFinEquiv.symm
  let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_30c r
  fun idx =>
    let p := e1 idx
    h p.1 + ∑ j : Fin r, if e2 p.2 j then (H' j).1 else 0

private theorem bad_shift_tuple_density_le_30c {L r n : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) :
    (((Finset.univ : Finset (Fin r → Polynomial.degreeLT (ZMod 2) n)).filter
      (fun H' => ¬ Function.Injective (flatShifts_30c h H'))).card : ℝ) /
      ((2 : ℝ) ^ n) ^ r ≤ ((L * L * 2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ n := by
  let G := Polynomial.degreeLT (ZMod 2) n
  have hGcard : Fintype.card G = 2 ^ n := Char2Chowla.Part16.card_degreeLT_zmod2 n
  set Masks := (Finset.univ : Finset (Fin r → Bool)).filter (fun ν => ∃ j : Fin r, ν j = true)
  set Pairs := (Finset.univ : Finset (Fin L × Fin L))
  let BadSlice : (Fin L × Fin L) → (Fin r → Bool) → Finset (Fin r → G) := fun p ν =>
    Finset.univ.filter (fun H' => (∑ j : Fin r, if ν j then (H' j).1 else 0) = h p.1 + h p.2)
  have hcov : (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShifts_30c h H')) ⊆
      Pairs.biUnion (fun p => Masks.biUnion (fun ν => BadSlice p ν)) := by
    intro H' hH'
    have hnot := (Finset.mem_filter.mp hH').2
    unfold Function.Injective at hnot; push Not at hnot
    obtain ⟨idx₁, idx₂, heq, hne⟩ := hnot
    let e1 : Fin (L * 2 ^ r) ≃ Fin L × Fin (2 ^ r) := finProdFinEquiv.symm
    let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_30c r
    set p₁ := e1 idx₁; set p₂ := e1 idx₂
    set ω₁ := e2 p₁.2; set ω₂ := e2 p₂.2
    have hω_ne : ω₁ ≠ ω₂ := by
      intro hω; apply hne
      have hp2 : p₁.2 = p₂.2 := e2.injective hω
      dsimp only [flatShifts_30c] at heq
      have h1 : h p₁.1 = h p₂.1 := by
        have hsum_eq : (∑ j : Fin r, if ω₁ j then (H' j).1 else 0) =
            ∑ j : Fin r, if ω₂ j then (H' j).1 else 0 := by rw [hω]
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
  have hnat : ((Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShifts_30c h H'))).card * 2 ^ n ≤
      (L * L * 2 ^ r) * (2 ^ n) ^ r := by
    have h1 : ((Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShifts_30c h H'))).card ≤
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

private theorem gowers_u2_iterDelta_good_le_30c {L r n : ℕ} {h : Fin L → (ZMod 2)[X]}
    (H' : Fin r → Polynomial.degreeLT (ZMod 2) n) {B : ℝ} (hB_nn : 0 ≤ B) (hn1 : 1 ≤ n)
    (hB : ∀ γ : (ZMod 2)[X] →+ ZMod 2, |Part25b2.walshCoeff (flatShifts_30c h H') n γ| ≤ B) :
    gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤ B ^ 2 := by
  let G := Polynomial.degreeLT (ZMod 2) n
  have hGcard : (Fintype.card G : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast Char2Chowla.Part16.card_degreeLT_zmod2 n
  have hlinf : walshLinfty (iterDelta H' (prodMuOnVn h n)) ≤ B := by
    unfold walshLinfty
    refine Finset.sup'_le _ _ (fun γ _ => ?_)
    have hcoeff_eq : walshHat (iterDelta H' (prodMuOnVn h n)) γ =
        Part25b2.walshCoeff (flatShifts_30c h H') n (extendCharFromDegreeLT_30c n γ) := by
      unfold walshHat Part25b2.walshCoeff; rw [hGcard]; congr 1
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
      · unfold walshSign Part25b2.boolPhase Part25b2A.boolPhase; rw [extendChar_eval_monic_30c]
      · unfold iterDelta prodMuOnVn
        rw [Int.cast_prod]
        let e1 : Fin L × Fin (2 ^ r) ≃ Fin (L * 2 ^ r) := finProdFinEquiv
        let e2 : Fin (2 ^ r) ≃ (Fin r → Bool) := finBoolEquiv_30c r
        rw [← Equiv.prod_comp e1, Fintype.prod_prod_type, Finset.prod_comm]
        rw [← Equiv.prod_comp e2]
        refine Finset.prod_congr rfl (fun k _ => ?_)
        rw [Int.cast_prod]; refine Finset.prod_congr rfl (fun i _ => ?_)
        congr 2; simp only [flatShifts_30c, e1, e2, Equiv.symm_apply_apply]
        have hadd : (g + ∑ j : Fin r, if e2 k j then H' j else 0).1 =
            g.1 + ∑ j : Fin r, if e2 k j then (H' j).1 else 0 := by
          rw [AddSubmonoid.coe_add]
          congr 1
          change (Polynomial.degreeLT (ZMod 2) n).subtype (∑ j : Fin r, if e2 k j then H' j else 0) = _
          rw [map_sum]
          exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> rfl)
        rw [hadd]; dsimp only [e2]; ring
    rw [hcoeff_eq]; exact hB (extendCharFromDegreeLT_30c n γ)
  have hL2 : (1 / (Fintype.card G : ℝ)) * ∑ g : G, (iterDelta H' (prodMuOnVn h n) g) ^ 2 ≤ 1 := by
    calc _ ≤ (1 / (Fintype.card G : ℝ)) * ∑ _g : G, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun g _ => by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (by
              unfold iterDelta
              exact abs_finset_prod_le_one_30c Finset.univ _ (fun _ _ => abs_prodMuOnVn_le_one_30c h n _))))
            (by positivity)
      _ = 1 := by simp [hGcard]
  have _ := hB_nn
  calc gowersNormPow 2 (iterDelta H' (prodMuOnVn h n))
      ≤ (walshLinfty (iterDelta H' (prodMuOnVn h n))) ^ 2 *
          ((1 / (Fintype.card G : ℝ)) * ∑ g : G, (iterDelta H' (prodMuOnVn h n) g) ^ 2) :=
        u2_parseval_linfty_bound (degreeLT_add_self n) _
    _ ≤ B ^ 2 * 1 := mul_le_mul (pow_le_pow_left₀ (walshLinfty_nonneg _) hlinf 2) hL2
        (by positivity) (by positivity)
    _ = B ^ 2 := mul_one _

private theorem pow_four_le_21_mul_two_pow (k : ℕ) : k ^ 4 ≤ 21 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ k1 =>
      cases k1 with
      | zero => norm_num
      | succ k2 =>
        cases k2 with
        | zero => norm_num
        | succ k3 =>
          cases k3 with
          | zero => norm_num
          | succ k4 =>
            cases k4 with
            | zero => norm_num
            | succ k5 =>
              cases k5 with
              | zero => norm_num
              | succ t =>
                have hstep : (t + 7) ^ 4 ≤ 2 * (t + 6) ^ 4 := by
                  have hdiff : 2 * (t + 6) ^ 4 =
                      (t + 7) ^ 4 + (t ^ 4 + 20 * t ^ 3 + 138 * t ^ 2 + 356 * t + 191) := by ring
                  omega
                calc (t + 1 + 1 + 1 + 1 + 1 + 1 + 1) ^ 4 = (t + 7) ^ 4 := by ring
                  _ ≤ 2 * (t + 6) ^ 4 := hstep
                  _ = 2 * (t + 1 + 1 + 1 + 1 + 1 + 1) ^ 4 := by ring
                  _ ≤ 2 * (21 * 2 ^ (t + 1 + 1 + 1 + 1 + 1 + 1)) := Nat.mul_le_mul_left 2 ih
                  _ = 21 * 2 ^ (t + 1 + 1 + 1 + 1 + 1 + 1 + 1) := by rw [pow_succ]; ring

private theorem inv_two_pow_le_log_div_pow_four {n : ℕ} (hn2 : 2 ≤ n) :
    1 / (2 : ℝ) ^ n ≤ (21 / (Real.log 2) ^ 4) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hnat : (n : ℝ) ^ 4 ≤ 21 * (2 : ℝ) ^ n := by exact_mod_cast pow_four_le_21_mul_two_pow n
  have hpow4 : (Real.log 2) ^ 4 ≤ (Real.log (n : ℝ)) ^ 4 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 4
  have h1 : 1 / (2 : ℝ) ^ n ≤ 21 / (n : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos hn_pos 4)]; linarith
  have h2 : (21 : ℝ) / (n : ℝ) ^ 4 ≤ (21 / (Real.log 2) ^ 4) * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4) := by
    rw [show (21 / (Real.log 2) ^ 4) * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 4) =
        (21 / (n : ℝ) ^ 4) * ((Real.log (n : ℝ)) ^ 4 / (Real.log 2) ^ 4) by ring]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div (pow_pos hlog2_pos 4)).mpr hpow4)
  rw [div_pow]
  exact h1.trans h2

/-- Root-extraction helper turning a `2^s`-th power Gowers `U^s` bound `K * ((log n)/n)^4`
into `K^{1 / 2^s} * ((log n) / n)^{1 / 2^{s - 2}}`. -/
private theorem gowers_root_extract_30c {s n : ℕ} (hs : 2 ≤ s) (hn2 : 2 ≤ n)
    {G : Type*} [AddCommGroup G] [Fintype G] {f : G → ℝ} {K : ℝ} (hKpos : 0 < K)
    (hpow : gowersNormPow s f ≤ K * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) :
    (gowersNormPow s f) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
      K ^ ((1 : ℝ) / (2 ^ s : ℝ)) *
        ((Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / (2 ^ (s - 2) : ℝ)) := by
  have hgnn : 0 ≤ gowersNormPow s f := gowersNormPow_nonneg s (by omega) f
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlogn_pos.le hn_pos.le
  have hroot := Real.rpow_le_rpow hgnn hpow (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ s : ℝ))
  refine hroot.trans_eq ?_
  rw [Real.mul_rpow hKpos.le (pow_nonneg hq_nn 4)]
  congr 1
  rw [← Real.rpow_natCast (Real.log (n : ℝ) / (n : ℝ)) 4, ← Real.rpow_mul hq_nn]
  congr 1
  have h2s : (2 : ℝ) ^ s = 4 * (2 : ℝ) ^ (s - 2) := by
    conv_lhs => rw [show s = (s - 2) + 2 by omega, pow_add]
    norm_num; ring
  rw [h2s]; push_cast; field_simp

/-- **Uniform Moving-Shift All-Order Gowers `U^s` Bound (`2^s`-th Power Form)**:
For every `s ≥ 2` and `L ≥ 1`, there exists `C = C(s, L) > 0` **completely independent of `h`**
such that for all `n ≥ 2` and all injective `h : Fin L → (ZMod 2)[X]` with `∀ i, (h i).natDegree < n`:
`gowersNormPow s (prodMuOnVn h n) ≤ C * ((Real.log n) / n)^4`. -/
theorem thm_exp2_uniform_moving_shift_gowers_Us_pow_ZMod2 (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin L → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        gowersNormPow s (prodMuOnVn h n) ≤ C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
  set r := s - 2
  obtain ⟨C₁, hC₁pos, hC₁⟩ := lem_exp2_uniform_large_shift_walsh_linfty_ZMod2 L r hL
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set Kpow : ℝ := ((L * L * 2 ^ r : ℕ) : ℝ) * (21 / (Real.log 2) ^ 4) + C₁ ^ 2
  refine ⟨Kpow, by dsimp only [Kpow]; positivity, fun n hn2 h hinj hdeg => ?_⟩
  rw [gowers_inductive_u2_identity s hs]
  let G := Polynomial.degreeLT (ZMod 2) n
  have hGcard : (Fintype.card G : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast Char2Chowla.Part16.card_degreeLT_zmod2 n
  rw [hGcard]
  set Bad := (Finset.univ : Finset (Fin r → G)).filter (fun H' => ¬ Function.Injective (flatShifts_30c h H'))
  set Good := (Finset.univ : Finset (Fin r → G)).filter (fun H' => Function.Injective (flatShifts_30c h H'))
  have hpart : (∑ H' : Fin r → G, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n))) =
      (∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n))) +
      (∑ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n))) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun H' => Function.Injective (flatShifts_30c h H')) _).symm
  rw [hpart, mul_add]
  have hBad_b : (1 / ((2 : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤
      (((L * L * 2 ^ r : ℕ) : ℝ) * (21 / (Real.log 2) ^ 4)) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
    have h1 : (1 / ((2 : ℝ) ^ n) ^ r) * ∑ H' ∈ Bad, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤
        (Bad.card : ℝ) / ((2 : ℝ) ^ n) ^ r := by
      rw [one_div_mul_eq_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc _ ≤ ∑ _H' ∈ Bad, (1 : ℝ) := Finset.sum_le_sum (fun H' _ =>
            gowersNormPow_two_le_one_30c (fun g => by
              unfold iterDelta
              exact abs_finset_prod_le_one_30c Finset.univ _ (fun _ _ => abs_prodMuOnVn_le_one_30c h n _)))
        _ = (Bad.card : ℝ) := by simp
    have h2 := bad_shift_tuple_density_le_30c (r := r) (n := n) hinj
    have hinv := inv_two_pow_le_log_div_pow_four hn2
    calc _ ≤ ((L * L * 2 ^ r : ℕ) : ℝ) / (2 : ℝ) ^ n := h1.trans h2
      _ = ((L * L * 2 ^ r : ℕ) : ℝ) * (1 / (2 : ℝ) ^ n) := by ring
      _ ≤ ((L * L * 2 ^ r : ℕ) : ℝ) * ((21 / (Real.log 2) ^ 4) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (((L * L * 2 ^ r : ℕ) : ℝ) * (21 / (Real.log 2) ^ 4)) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by ring
  have hGood_b : (1 / ((2 : ℝ) ^ n) ^ r) * ∑ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤
      C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
    have hB_nn : 0 ≤ C₁ * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by positivity
    have hpt : ∀ H' ∈ Good, gowersNormPow 2 (iterDelta H' (prodMuOnVn h n)) ≤
        C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := fun H' hH' => by
      have hHinj := (Finset.mem_filter.mp hH').2
      have hdeg_all : ∀ idx : Fin (L * 2 ^ r), (flatShifts_30c h H' idx).natDegree < n := fun idx => by
        dsimp only [flatShifts_30c]; set p := finProdFinEquiv.symm idx
        have hsum_mem : (∑ j : Fin r, if (finBoolEquiv_30c r) p.2 j then (H' j).1 else 0) ∈
            Polynomial.degreeLT (ZMod 2) n :=
          Submodule.sum_mem _ (fun j _ => by split_ifs; exact (H' j).2; exact Submodule.zero_mem _)
        have hsum_lt : (∑ j : Fin r, if (finBoolEquiv_30c r) p.2 j then (H' j).1 else 0).natDegree < n := by
          by_cases h0 : (∑ j : Fin r, if (finBoolEquiv_30c r) p.2 j then (H' j).1 else 0) = 0
          · rw [h0, Polynomial.natDegree_zero]; omega
          · have := Polynomial.mem_degreeLT.mp hsum_mem; rw [Polynomial.degree_eq_natDegree h0] at this
            exact WithBot.coe_lt_coe.mp this
        exact (Polynomial.natDegree_add_le _ _).trans_lt (max_lt (hdeg p.1) hsum_lt)
      refine (gowers_u2_iterDelta_good_le_30c H' hB_nn (by omega)
        (hC₁ n hn2 (flatShifts_30c h H') hHinj hdeg_all)).trans_eq ?_
      ring
    calc _ ≤ (1 / ((2 : ℝ) ^ n) ^ r) * ∑ _H' ∈ Good, (C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
      _ = ((Good.card : ℝ) / ((2 : ℝ) ^ n) ^ r) * (C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) := by simp; ring
      _ ≤ 1 * (C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4) := mul_le_mul_of_nonneg_right (by
          rw [div_le_one (by positivity)]
          have hle : Good.card ≤ Fintype.card (Fin r → G) := Finset.card_le_univ _
          rw [Fintype.card_fun, Fintype.card_fin] at hle
          have hleR : (Good.card : ℝ) ≤ (Fintype.card G : ℝ) ^ r := by exact_mod_cast hle
          rwa [hGcard] at hleR) (by positivity)
      _ = C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := one_mul _
  calc _ ≤ (((L * L * 2 ^ r : ℕ) : ℝ) * (21 / (Real.log 2) ^ 4)) * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 +
          C₁ ^ 2 * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := add_le_add hBad_b hGood_b
    _ = Kpow * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by dsimp only [Kpow]; ring

/-- **Uniform Moving-Shift All-Order Gowers `U^s` Bound (Root-Extracted `gowersNorm` Form)**:
For every `s ≥ 2` and `L ≥ 1`, there exists `C = C(s, L) > 0` **completely independent of `h`**
such that for all `n ≥ 2` and all injective `h : Fin L → (ZMod 2)[X]` with `∀ i, (h i).natDegree < n`:
`‖f_h‖_{U^s(V_n)} ≤ C * ((Real.log n) / n)^{1 / 2^{s - 2}}`. -/
theorem thm_exp2_uniform_moving_shift_gowers_Us_ZMod2 (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin L → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
        (gowersNormPow s (prodMuOnVn h n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
          C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / (2 ^ (s - 2) : ℝ)) := by
  obtain ⟨K, hKpos, hK⟩ := thm_exp2_uniform_moving_shift_gowers_Us_pow_ZMod2 s L hs hL
  exact ⟨K ^ ((1 : ℝ) / (2 ^ s : ℝ)), Real.rpow_pos_of_pos hKpos _,
    fun n hn2 h hinj hdeg => gowers_root_extract_30c hs hn2 hKpos (hK n hn2 h hinj hdeg)⟩

/-- **Shifted-Product All-Order Gowers `U^s` Exponent Doubling (`2^s`-th Power Form)**:
Fixed injective shift tuple `h : Fin L → (ZMod 2)[X]`, valid for all `s ≥ 2`, `n ≥ 2`. -/
theorem thm_exp2_shifted_prod_gowers_Us_pow_ZMod2 (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      gowersNormPow s (prodMuOnVn h n) ≤ C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
  obtain ⟨K₀, hK₀pos, hK₀⟩ := thm_exp2_uniform_moving_shift_gowers_Us_pow_ZMod2 s L hs hL
  set Hmax : ℕ := Finset.univ.sup (fun i : Fin L => (h i).natDegree)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K_small : ℝ := ((Hmax + 2 : ℕ) : ℝ) ^ 4 / (Real.log 2) ^ 4
  set K : ℝ := K_small + K₀
  refine ⟨K, by dsimp only [K, K_small]; positivity, fun n hn2 => ?_⟩
  by_cases hsmall : n ≤ Hmax
  · have htriv := gowersNormPow_prodMuOnVn_le_one_30c hs h n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
    have h1_le : (1 : ℝ) ≤ K_small * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hn_pos 4), one_mul]
      have h4n : (n : ℝ) ^ 4 ≤ ((Hmax + 2 : ℕ) : ℝ) ^ 4 :=
        pow_le_pow_left₀ hn_pos.le (by exact_mod_cast (by omega : n ≤ Hmax + 2)) 4
      have h4l : (Real.log 2) ^ 4 ≤ (Real.log (n : ℝ)) ^ 4 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 4
      dsimp only [K_small]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 4)]
      exact mul_le_mul h4n h4l (by positivity) (by positivity)
    exact htriv.trans (h1_le.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [K]; linarith) (by positivity)))
  · push Not at hsmall
    have hdeg : ∀ i : Fin L, (h i).natDegree < n := fun i =>
      lt_of_le_of_lt (Finset.le_sup (f := fun j : Fin L => (h j).natDegree) (Finset.mem_univ i)) hsmall
    exact (hK₀ n hn2 h hinj hdeg).trans (mul_le_mul_of_nonneg_right
      (by dsimp only [K, K_small]; linarith [show (0 : ℝ) ≤ ((Hmax + 2 : ℕ) : ℝ) ^ 4 / (Real.log 2) ^ 4 by positivity])
      (by positivity))

/-- **Shifted-Product All-Order Gowers `U^s` Exponent Doubling (Root-Extracted Form)**:
Upgrades `Part25d2.thm_shifted_prod_gowers_us` from `O(n^{-1 / 2^{s - 1}})` to
`O(((Real.log n) / n)^{1 / 2^{s - 2}})` for all `s ≥ 2`, `L ≥ 1`, injective `h`, `n ≥ 2`. -/
theorem thm_exp2_shifted_prod_gowers_Us_ZMod2 (s L : ℕ) (hs : 2 ≤ s) (hL : 1 ≤ L)
    (h : Fin L → (ZMod 2)[X]) (hinj : Function.Injective h) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      (gowersNormPow s (prodMuOnVn h n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
        C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / (2 ^ (s - 2) : ℝ)) := by
  obtain ⟨K, hKpos, hK⟩ := thm_exp2_shifted_prod_gowers_Us_pow_ZMod2 s L hs hL h hinj
  exact ⟨K ^ ((1 : ℝ) / (2 ^ s : ℝ)), Real.rpow_pos_of_pos hKpos _,
    fun n hn2 => gowers_root_extract_30c hs hn2 hKpos (hK n hn2)⟩

/-- **HEADLINE THEOREM (All-Order Gowers `U^s` Exponent Doubling for `μ`, `2^s`-th Power Form)**:
For every `s ≥ 2`, there exists `C > 0` such that for all `n ≥ 2`:
`gowersNormPow s (muOnVn n) ≤ C * ((Real.log n) / n)^4`. -/
theorem thm_exp2_gowers_Us_pow_ZMod2 (s : ℕ) (hs : 2 ≤ s) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      gowersNormPow s (muOnVn n) ≤ C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ 4 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_gowers_Us_pow_ZMod2 s 1 hs le_rfl
  refine ⟨C, hCpos, fun n hn2 => ?_⟩
  have heq : prodMuOnVn (fun _ : Fin 1 => (0 : (ZMod 2)[X])) n = muOnVn n := by
    ext g; simp [prodMuOnVn, muOnVn]
  rw [← heq]
  exact hC n hn2 (fun _ => 0) (fun a b _ => Subsingleton.elim a b) (fun _ => by simp; omega)

/-- **HEADLINE THEOREM (All-Order Gowers `U^s` Exponent Doubling for `μ`, Root-Extracted Form)**:
Exact upgrade of `Part25d2.thm_mu_gowers_us_uniformity` doubling the exponent for EVERY `s ≥ 2`:
`‖μ‖_{U^s(V_n)} ≤ C_s * ((Real.log n) / n)^{1 / 2^{s - 2}}` for all `n ≥ 2`. -/
theorem thm_exp2_gowers_Us_ZMod2 (s : ℕ) (hs : 2 ≤ s) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      (gowersNormPow s (muOnVn n)) ^ ((1 : ℝ) / (2 ^ s : ℝ)) ≤
        C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / (2 ^ (s - 2) : ℝ)) := by
  obtain ⟨K, hKpos, hK⟩ := thm_exp2_gowers_Us_pow_ZMod2 s hs
  exact ⟨K ^ ((1 : ℝ) / (2 ^ s : ℝ)), Real.rpow_pos_of_pos hKpos _,
    fun n hn2 => gowers_root_extract_30c hs hn2 hKpos (hK n hn2)⟩

/-! ## §4. Generalized von Neumann & All-Degree `d ≥ 1` Polynomial-Phase (ANF) Sarnak Exponent Doubling -/

/-- Simple comparison `Real.log (n + D) / (n + D) ≤ (1 + Real.log (D + 1) / Real.log 2) * (Real.log n / n)`
for all `n ≥ 2` and `D : ℕ`. -/
private theorem log_div_shift_le {n : ℕ} (hn2 : 2 ≤ n) (D : ℕ) :
    Real.log ((n + D : ℕ) : ℝ) / ((n + D : ℕ) : ℝ) ≤
      (1 + Real.log ((D + 1 : ℕ) : ℝ) / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hD1_pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
  have hlogD1_nn : 0 ≤ Real.log ((D + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D + 1))
  have hnD_le : ((n + D : ℕ) : ℝ) ≤ (n : ℝ) * ((D + 1 : ℕ) : ℝ) := by
    have hnat : n + D ≤ n * (D + 1) := by nlinarith
    exact_mod_cast hnat
  have hlog_le : Real.log ((n + D : ℕ) : ℝ) ≤
      (1 + Real.log ((D + 1 : ℕ) : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
    have h1 : Real.log ((n + D : ℕ) : ℝ) ≤ Real.log ((n : ℝ) * ((D + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) hnD_le
    rw [Real.log_mul hn_pos.ne' hD1_pos.ne'] at h1
    have h2 : Real.log ((D + 1 : ℕ) : ℝ) ≤ (Real.log ((D + 1 : ℕ) : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogn_ge hlogD1_nn
    linarith
  calc Real.log ((n + D : ℕ) : ℝ) / ((n + D : ℕ) : ℝ)
      ≤ Real.log ((n + D : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + D)))
          hn_pos (by exact_mod_cast Nat.le_add_right n D)
    _ ≤ ((1 + Real.log ((D + 1 : ℕ) : ℝ) / Real.log 2) * Real.log (n : ℝ)) / (n : ℝ) :=
        div_le_div_of_nonneg_right hlog_le hn_pos.le
    _ = (1 + Real.log ((D + 1 : ℕ) : ℝ) / Real.log 2) * (Real.log (n : ℝ) / (n : ℝ)) := by ring

/-- **HEADLINE THEOREM (Exponent-Doubled Generalized von Neumann for Finite-Complexity `μ` Configurations)**:
Upgrades `Part25d3.cor_mu_finite_complexity_configs` for every Cauchy–Schwarz complexity `s ≥ 1`
and polynomial affine system `Ψ` from `O_Ψ(n^{-1 / 2^s})` to
`O_Ψ(((Real.log n) / n)^{1 / 2^{s - 1}})` for all `n ≥ 2`. -/
theorem thm_exp2_finite_complexity_configs_ZMod2 {t d s : ℕ} (hs : 1 ≤ s)
    (Ψ : PolyAffineSystem t d) (hcomp : HasCSComplexityLe Ψ s) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤
        C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / (2 ^ (s - 1) : ℝ)) := by
  obtain ⟨N0, K, hKpos, hGvN⟩ := thm_poly_generalized_von_neumann hs Ψ hcomp
  obtain ⟨Cμ, hCμ_pos, hCμ⟩ := thm_exp2_gowers_Us_ZMod2 (s + 1) (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α : ℝ := (1 : ℝ) / (2 ^ (s - 1) : ℝ)
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  set D := sysDegShift Ψ
  set M_sh : ℝ := 1 + Real.log ((D + 1 : ℕ) : ℝ) / Real.log 2
  have hM_sh_pos : 0 < M_sh := by
    have hnn : 0 ≤ Real.log ((D + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D + 1))
    dsimp only [M_sh]; positivity
  set C_small : ℝ := ((max N0 2 : ℕ) : ℝ) / Real.log 2
  set C : ℝ := K * Cμ * M_sh ^ α + C_small
  refine ⟨C, by dsimp only [C, C_small]; positivity, fun n hn2 => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn2)
  have hq_pos : 0 < Real.log (n : ℝ) / (n : ℝ) := div_pos (lt_of_lt_of_le hlog2_pos hlogn_ge) hn_pos
  have hq_le1 : Real.log (n : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]
    have h := Real.log_le_sub_one_of_pos hn_pos
    linarith
  by_cases hsmall : n < N0
  · have htriv : |linearConfigAvg Ψ n (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))| ≤ 1 := by
      unfold linearConfigAvg; rw [abs_mul, abs_of_pos (by positivity)]
      calc _ ≤ (1 / ((2 : ℝ) ^ n) ^ d) * ∑ _y : Fin d → Polynomial.degreeLT (ZMod 2) n, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun y _ => by
              exact abs_finset_prod_le_one_30c Finset.univ _
                (fun i _ => by dsimp only; exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one _)))) (by positivity)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Char2Chowla.Part16.card_degreeLT_zmod2, nsmul_eq_mul, mul_one]
            push_cast; field_simp
    have hpow_ge : Real.log (n : ℝ) / (n : ℝ) ≤ (Real.log (n : ℝ) / (n : ℝ)) ^ α := by
      conv_lhs => rw [← Real.rpow_one (Real.log (n : ℝ) / (n : ℝ))]
      exact Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hα_le1
    have h1_le : (1 : ℝ) ≤ C_small * (Real.log (n : ℝ) / (n : ℝ)) := by
      dsimp only [C_small]
      rw [div_mul_div_comm, one_le_div (mul_pos hlog2_pos hn_pos), mul_comm (Real.log 2) (n : ℝ)]
      exact mul_le_mul (by exact_mod_cast le_trans (le_of_lt hsmall) (le_max_left N0 2))
        hlogn_ge hlog2_pos.le (by positivity)
    have hCs_le : C_small ≤ C := by dsimp only [C]; linarith [show 0 < K * Cμ * M_sh ^ α by positivity]
    exact htriv.trans (h1_le.trans ((mul_le_mul_of_nonneg_left hpow_ge (by dsimp only [C_small]; positivity)).trans
      (mul_le_mul_of_nonneg_right hCs_le (by positivity))))
  · push Not at hsmall
    have h1 := hGvN n hsmall (fun _ x => (Char2Chowla.Part5.muZMod2 x : ℝ))
      (fun _ x => by exact_mod_cast Char2Chowla.Part17a.abs_muZMod2_le_one x)
    have h2 := hCμ (n + D) (by omega)
    have hmu_eq : (fun g : Polynomial.degreeLT (ZMod 2) (n + D) =>
        (Char2Chowla.Part5.muZMod2 (Polynomial.X ^ (n + D) + g.1) : ℝ)) =
        muOnVn (n + D) := rfl
    rw [hmu_eq] at h1
    have hshift_rpow : (Real.log ((n + D : ℕ) : ℝ) / ((n + D : ℕ) : ℝ)) ^ α ≤
        M_sh ^ α * (Real.log (n : ℝ) / (n : ℝ)) ^ α := by
      rw [← Real.mul_rpow hM_sh_pos.le hq_pos.le]
      exact Real.rpow_le_rpow
        (div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n + D))) (by positivity))
        (log_div_shift_le hn2 D) hα_pos.le
    have hexp_eq : (s + 1) - 2 = s - 1 := by omega
    rw [hexp_eq] at h2
    calc _ ≤ K * (Cμ * (Real.log ((n + D : ℕ) : ℝ) / ((n + D : ℕ) : ℝ)) ^ α) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hKpos.le)
      _ = (K * Cμ) * (Real.log ((n + D : ℕ) : ℝ) / ((n + D : ℕ) : ℝ)) ^ α := by ring
      _ ≤ (K * Cμ) * (M_sh ^ α * (Real.log (n : ℝ) / (n : ℝ)) ^ α) :=
          mul_le_mul_of_nonneg_left hshift_rpow (by positivity)
      _ = (K * Cμ * M_sh ^ α) * (Real.log (n : ℝ) / (n : ℝ)) ^ α := by ring
      _ ≤ C * (Real.log (n : ℝ) / (n : ℝ)) ^ α :=
          mul_le_mul_of_nonneg_right (by dsimp only [C, C_small]; linarith [show (0 : ℝ) ≤ ((max N0 2 : ℕ) : ℝ) / Real.log 2 by positivity])
            (by positivity)

/-- **Degree-`d` Boolean ANF Phase Invariance of `U^{d+1}`**:
Multiplying `f : G → ℝ` by `(-1)^{Φ(x)}` for any `Φ : G → ZMod 2` satisfying `ANFDegreeLe d Φ`
leaves `gowersNormPow (d + 1)` identically unchanged. -/
theorem gowersNormPow_anf_phase_invariant {G : Type*} [AddCommGroup G] [Fintype G]
    (d : ℕ) (Φ : G → ZMod 2) (hΦ : ANFDegreeLe d Φ) (f : G → ℝ) :
    gowersNormPow (d + 1) (fun x => Part25b2A.boolPhase Φ x * f x) = gowersNormPow (d + 1) f := by
  unfold gowersNormPow
  congr 1
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun H _ => ?_))
  rw [Finset.prod_mul_distrib]
  have hprod_eq : ∀ (S : Finset (Fin (d + 1) → Bool)) (g : (Fin (d + 1) → Bool) → ZMod 2),
      (∏ ω ∈ S, Part25b2A.boolPhase g ω) = walshSign (∑ ω ∈ S, g ω) := fun S g => by
    induction S using Finset.induction_on with
    | empty => simp [walshSign_zero]
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, walshSign_add, ih]; rfl
  have hphase_one :
      (∏ ω : Fin (d + 1) → Bool,
        Part25b2A.boolPhase Φ (x + ∑ i : Fin (d + 1), if ω i then H i else 0)) = 1 := by
    change (∏ ω : Fin (d + 1) → Bool,
      Part25b2A.boolPhase (fun ω => Φ (x + ∑ i : Fin (d + 1), if ω i then H i else 0)) ω) = 1
    rw [hprod_eq Finset.univ _, hΦ H x, walshSign_zero]
  rw [hphase_one, one_mul]

/-- **Mean-Value Domination by Gowers `U^k`** (`k ≥ 1`):
`|(1 / |G|) ∑_{x ∈ G} g x|^{2^k} ≤ gowersNormPow k g` on any finite additive abelian group `G`. -/
theorem abs_avg_pow_le_gowersNormPow {G : Type*} [AddCommGroup G] [Fintype G]
    (k : ℕ) (hk : 1 ≤ k) (g : G → ℝ) :
    |(1 / (Fintype.card G : ℝ)) * ∑ x : G, g x| ^ (2 ^ k) ≤ gowersNormPow k g := by
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨0⟩
  let fs : (Fin k → Bool) → G → ℝ := fun ω => if ω = (fun _ => false) then g else (fun _ => 1)
  have hinner : gowersInner k fs = (1 / (Fintype.card G : ℝ)) * ∑ x : G, g x := by
    unfold gowersInner
    have hprod_pt : ∀ (x : G) (H : Fin k → G),
        (∏ ω : Fin k → Bool, fs ω (x + ∑ i : Fin k, if ω i then H i else 0)) = g x := fun x H => by
      rw [Finset.prod_eq_single (fun _ : Fin k => false)]
      · simp [fs]
      · intro ω _ hne; simp [fs, hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hprod_pt, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    push_cast; field_simp [hGpos.ne']; ring
  have h1norm : gowersNormPow k (fun _ : G => (1 : ℝ)) = 1 := by
    unfold gowersNormPow
    simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; field_simp [hGpos.ne']; ring
  have hprod_norm : (∏ ω : Fin k → Bool, gowersNormPow k (fs ω)) = gowersNormPow k g := by
    rw [Finset.prod_eq_single (fun _ : Fin k => false)]
    · simp [fs]
    · intro ω _ hne; simp [fs, hne, h1norm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hcs := gowers_cauchy_schwarz k hk fs
  rwa [hinner, hprod_norm] at hcs

/-- Monic-degree-`n` sum equals `degreeLT n` sum via `g ↦ X^n + g`. -/
private theorem sum_monicDeg_eq_sum_degreeLT_30c (n : ℕ) (hn1 : 1 ≤ n) (φ : (ZMod 2)[X] → ℝ) :
    (∑ F : MonicDeg n, φ F.1) = ∑ g : Polynomial.degreeLT (ZMod 2) n, φ (Polynomial.X ^ n + g.1) := by
  symm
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
    (fun _ _ => rfl)

/-- **Uniform Moving-Shift All-Degree `d ≥ 1` Polynomial-Phase (ANF) Sarnak Exponent Doubling**:
For every ANF degree `d ≥ 1` and `L ≥ 1`, there exists `C = C(d, L) > 0` **completely independent
of `h` and `Φ`** such that for all `n ≥ 2`, all injective `h : Fin L → (ZMod 2)[X]` with
`∀ i, (h i).natDegree < n`, and all `Φ : (ZMod 2)[X] → ZMod 2` with `ANFDegreeLe d Φ`:
`|(1 / 2^n) ∑_{F ∈ MonicDeg n} (-1)^{Φ(F)} ∏ μ(F + h_i)| ≤ C * ((Real.log n) / n)^{1 / 2^{d - 1}}`. -/
theorem thm_exp2_shifted_prod_poly_sarnak_all_deg_ZMod2 (d L : ℕ) (hd : 1 ≤ d) (hL : 1 ≤ L) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∀ h : Fin L → (ZMod 2)[X], Function.Injective h → (∀ i, (h i).natDegree < n) →
      ∀ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe d Φ →
        |(1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n,
            Part25b2A.boolPhase Φ F.1 * ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ)| ≤
          C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / (2 ^ (d - 1) : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_gowers_Us_ZMod2 (d + 1) L (by omega) hL
  refine ⟨C, hCpos, fun n hn2 h hinj hdeg Φ hΦ => ?_⟩
  let G := Polynomial.degreeLT (ZMod 2) n
  have hGcard : (Fintype.card G : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast Char2Chowla.Part16.card_degreeLT_zmod2 n
  let Φn : G → ZMod 2 := fun g => Φ (Polynomial.X ^ n + g.1)
  have hΦn : ANFDegreeLe d Φn := by
    have htr : ANFDegreeLe d (fun p : (ZMod 2)[X] => Φ (p + Polynomial.X ^ n)) :=
      Part25b1.anf_comp_add_const hΦ (Polynomial.X ^ n)
    have hcomp := Part25b1.anf_comp_addHom (Polynomial.degreeLT (ZMod 2) n).subtype.toAddMonoidHom htr
    have heq : ((fun p : (ZMod 2)[X] => Φ (p + Polynomial.X ^ n)) ∘
        (Polynomial.degreeLT (ZMod 2) n).subtype.toAddMonoidHom) = Φn := by
      funext g; dsimp only [Function.comp_apply, Φn]; congr 1; exact add_comm g.1 (Polynomial.X ^ n)
    rwa [heq] at hcomp
  have hsum_eq : (1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n,
        Part25b2A.boolPhase Φ F.1 * ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F.1 + h i) : ℤ) : ℝ) =
      (1 / (Fintype.card G : ℝ)) * ∑ g : G, Part25b2A.boolPhase Φn g * prodMuOnVn h n g := by
    rw [hGcard, sum_monicDeg_eq_sum_degreeLT_30c n (by omega)
      (fun F => Part25b2A.boolPhase Φ F * ((∏ i : Fin L, Char2Chowla.Part5.muZMod2 (F + h i) : ℤ) : ℝ))]
    rfl
  rw [hsum_eq]
  have havg := abs_avg_pow_le_gowersNormPow (d + 1) (by omega)
    (fun g : G => Part25b2A.boolPhase Φn g * prodMuOnVn h n g)
  rw [gowersNormPow_anf_phase_invariant d Φn hΦn (prodMuOnVn h n)] at havg
  have hroot := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) havg
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (2 ^ (d + 1) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_pow, Nat.cast_ofNat,
    mul_one_div_cancel (by positivity : (2 : ℝ) ^ (d + 1) ≠ 0), Real.rpow_one] at hroot
  have hU := hC n hn2 h hinj hdeg
  have hexp : (d + 1) - 2 = d - 1 := by omega
  rw [hexp] at hU
  exact hroot.trans hU

/-- **HEADLINE THEOREM (All-Degree `d ≥ 1` Polynomial-Phase / ANF Sarnak Exponent Doubling for `μ`)**:
For every degree `d ≥ 1`, there exists `C = C(d) > 0` such that for all `n ≥ 2` and ALL Boolean
polynomial phases `Φ : (ZMod 2)[X] → ZMod 2` of ANF degree `≤ d` (`ANFDegreeLe d Φ`):
`|(1 / 2^n) ∑_{F ∈ MonicDeg n} (-1)^{Φ(F)} μ(F)| ≤ C * ((Real.log n) / n)^{1 / 2^{d - 1}}`,
doubling the `U^{d+1}` Sarnak exponent from `1 / 2^d` to `1 / 2^{d - 1}`. -/
theorem thm_exp2_poly_sarnak_all_deg_ZMod2 (d : ℕ) (hd : 1 ≤ d) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      ∀ Φ : (ZMod 2)[X] → ZMod 2, ANFDegreeLe d Φ →
        |(1 / (2 : ℝ) ^ n) * ∑ F : MonicDeg n,
            Part25b2A.boolPhase Φ F.1 * (Char2Chowla.Part5.muZMod2 F.1 : ℝ)| ≤
          C * ((Real.log (n : ℝ)) / (n : ℝ)) ^ ((1 : ℝ) / (2 ^ (d - 1) : ℝ)) := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_shifted_prod_poly_sarnak_all_deg_ZMod2 d 1 hd le_rfl
  refine ⟨C, hCpos, fun n hn2 Φ hΦ => ?_⟩
  have h := hC n hn2 (fun _ => 0) (fun a b _ => Subsingleton.elim a b) (fun _ => by simp; omega) Φ hΦ
  simpa only [Fin.prod_univ_one, add_zero] using h

end Char2Chowla.Part30c
