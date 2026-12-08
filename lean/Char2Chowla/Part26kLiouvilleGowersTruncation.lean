/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26fLiouvilleVonNeumann
import Char2Chowla.Part26jGowersAffineSupport
import Char2Chowla.Part25d2UniformGowersUs

/-! # Square-divisor truncation of the Liouville Gowers norms -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part25d1 (gowersNormPow)
open Char2Chowla.Part25d2 (muOnVn)
open Char2Chowla.Part16 (MonicDeg)
open Char2Chowla.Part5 (muZMod2)
open scoped Classical

local notation "A₂" => (ZMod 2)[X]
private noncomputable abbrev CoeffSpace (n : ℕ) := Polynomial.degreeLT (ZMod 2) n

private theorem monic_add_coeff {n : ℕ} (g : CoeffSpace n) :
    (X ^ n + g.1).Monic ∧ (X ^ n + g.1).natDegree = n ∧ X ^ n + g.1 ≠ 0 := by
  have hlt : g.1.degree < (X ^ n : A₂).degree := by
    rw [Polynomial.degree_X_pow]
    exact Polynomial.mem_degreeLT.mp g.2
  have hm : (X ^ n + g.1).Monic := (Polynomial.monic_X_pow n).add_of_left hlt
  exact ⟨hm, by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow],
    hm.ne_zero⟩

/-- Multiplication by a fixed square embeds the smaller coefficient space. -/
noncomputable def squareMulHom {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d) :
    CoeffSpace (n - 2 * d) →+ CoeffSpace n where
  toFun y := ⟨D.1 ^ 2 * y.1, by
    rw [Polynomial.mem_degreeLT]
    by_cases hy : y.1 = 0
    · rw [hy, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hlt := Polynomial.mem_degreeLT.mp y.2
      rw [Polynomial.degree_eq_natDegree hy] at hlt
      have hnat : y.1.natDegree < n - 2 * d := WithBot.coe_lt_coe.mp hlt
      have hdeg : (D.1 ^ 2 * y.1).natDegree < n := by
        rw [Polynomial.natDegree_mul (pow_ne_zero 2 D.2.1.ne_zero) hy,
          Polynomial.natDegree_pow, D.2.2]
        omega
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero 2 D.2.1.ne_zero) hy)]
      exact WithBot.coe_lt_coe.mpr hdeg⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by
    apply Subtype.ext
    change D.1 ^ 2 * (x.1 + y.1) = D.1 ^ 2 * x.1 + D.1 ^ 2 * y.1
    simp only [mul_add]

theorem squareMulHom_injective {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d) :
    Function.Injective (squareMulHom hd D) := by
  intro u v h
  have h1 : D.1 ^ 2 * u.1 = D.1 ^ 2 * v.1 := congrArg Subtype.val h
  exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 D.2.1.ne_zero) h1)

theorem monicAff_base_mem {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d) :
    X ^ n + D.1 ^ 2 * X ^ (n - 2 * d) ∈ CoeffSpace n := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro k hk
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_mul_X_pow']
  have hD2 : (D.1 ^ 2).natDegree = 2 * d := by rw [Polynomial.natDegree_pow, D.2.2]
  by_cases hkn : k = n
  · rw [hkn, ite_eq_left rfl, ite_eq_left (by omega : n - 2 * d ≤ n), Nat.sub_sub_self hd, ← hD2,
      Polynomial.coeff_natDegree, (D.2.1.pow 2).leadingCoeff, CharTwo.add_self_eq_zero]
  · rw [ite_eq_right hkn, zero_add, ite_eq_left (by omega : n - 2 * d ≤ k),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- The affine class `X^n + D²·(X^{n-2d} + V_{n-2d})` of square multiples of `D`. -/
noncomputable def monicAff {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d)
    (y : CoeffSpace (n - 2 * d)) : CoeffSpace n :=
  (⟨X ^ n + D.1 ^ 2 * X ^ (n - 2 * d), monicAff_base_mem hd D⟩ : CoeffSpace n) +
    squareMulHom hd D y

private theorem monicAff_val {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d)
    (y : CoeffSpace (n - 2 * d)) :
    (monicAff hd D y).1 = X ^ n + D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * y.1 := rfl

private theorem char2_three (a b c : A₂) : a + b + c + a = b + c := by
  calc a + b + c + a = (a + b) + (c + a) := by rw [add_assoc (a + b) c a]
    _ = (a + b) + (a + c) := by rw [add_comm c a]
    _ = (a + a) + (b + c) := by abel
    _ = b + c := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]

theorem monicAff_injective {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d) :
    Function.Injective (monicAff hd D) := by
  intro u v h
  have h1 : D.1 ^ 2 * u.1 = D.1 ^ 2 * v.1 := by
    have h2 : (monicAff hd D u).1 = (monicAff hd D v).1 := congrArg Subtype.val h
    rw [monicAff_val, monicAff_val] at h2
    exact add_left_cancel h2
  exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero 2 D.2.1.ne_zero) h1)

private theorem exists_monicAff_of_dvd {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d)
    (g : CoeffSpace n) (hdiv : D.1 ^ 2 ∣ X ^ n + g.1) : ∃ y, monicAff hd D y = g := by
  obtain ⟨Q, hQ⟩ := hdiv
  have hmul : D.1 ^ 2 * (Q + X ^ (n - 2 * d)) = g.1 + (X ^ n + D.1 ^ 2 * X ^ (n - 2 * d)) := by
    calc D.1 ^ 2 * (Q + X ^ (n - 2 * d)) = D.1 ^ 2 * Q + D.1 ^ 2 * X ^ (n - 2 * d) :=
          mul_add _ _ _
      _ = (X ^ n + g.1) + D.1 ^ 2 * X ^ (n - 2 * d) := by rw [hQ]
      _ = g.1 + (X ^ n + D.1 ^ 2 * X ^ (n - 2 * d)) := by ring
  have hmem : D.1 ^ 2 * (Q + X ^ (n - 2 * d)) ∈ CoeffSpace n := by
    rw [hmul]
    exact add_mem g.2 (monicAff_base_mem hd D)
  have hy : Q + X ^ (n - 2 * d) ∈ CoeffSpace (n - 2 * d) := by
    rw [Polynomial.mem_degreeLT]
    by_cases h0 : Q + X ^ (n - 2 * d) = 0
    · rw [h0, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hlt := Polynomial.mem_degreeLT.mp hmem
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero (pow_ne_zero 2 D.2.1.ne_zero) h0)] at hlt
      have hdeg : (D.1 ^ 2 * (Q + X ^ (n - 2 * d))).natDegree < n := WithBot.coe_lt_coe.mp hlt
      rw [Polynomial.natDegree_mul (pow_ne_zero 2 D.2.1.ne_zero) h0, Polynomial.natDegree_pow,
        D.2.2] at hdeg
      rw [Polynomial.degree_eq_natDegree h0]
      exact WithBot.coe_lt_coe.mpr
        (show (Q + X ^ (n - 2 * d)).natDegree < n - 2 * d by omega)
  refine ⟨⟨Q + X ^ (n - 2 * d), hy⟩, ?_⟩
  apply Subtype.ext
  show X ^ n + D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * (Q + X ^ (n - 2 * d)) = g.1
  calc X ^ n + D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * (Q + X ^ (n - 2 * d))
      = X ^ n + D.1 ^ 2 * Q + (D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * X ^ (n - 2 * d)) := by
        ring
    _ = X ^ n + D.1 ^ 2 * Q := by
        rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
    _ = X ^ n + (X ^ n + g.1) := by rw [hQ]
    _ = g.1 := by rw [← add_assoc, Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]

/-- The square-multiple term equals the Möbius quotient on its affine class. -/
private theorem extend_monicAff_eq {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d)
    (g : CoeffSpace n) :
    Function.extend (monicAff hd D) (muOnVn (n - 2 * d)) 0 g =
      if D.1 ^ 2 ∣ X ^ n + g.1 then (muZMod2 ((X ^ n + g.1) /ₘ D.1 ^ 2) : ℝ) else 0 := by
  by_cases hdiv : D.1 ^ 2 ∣ X ^ n + g.1
  · rw [ite_eq_left hdiv]
    obtain ⟨y, hy⟩ := exists_monicAff_of_dvd hd D g hdiv
    obtain ⟨Q, hQ⟩ := hdiv
    have hext := Function.Injective.extend_apply (monicAff_injective hd D)
      (muOnVn (n - 2 * d)) 0 y
    rw [hy] at hext
    rw [hext]
    have hsum : X ^ (n - 2 * d) + y.1 = Q := by
      apply mul_left_cancel₀ (pow_ne_zero 2 D.2.1.ne_zero)
      have h1 : X ^ n + D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * y.1 = g.1 := by
        rw [← monicAff_val hd D y, hy]
      calc D.1 ^ 2 * (X ^ (n - 2 * d) + y.1)
          = D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * y.1 := mul_add _ _ _
        _ = (X ^ n + D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * y.1) + X ^ n :=
            (char2_three _ _ _).symm
        _ = g.1 + X ^ n := by rw [h1]
        _ = X ^ n + g.1 := add_comm _ _
        _ = D.1 ^ 2 * Q := hQ
    show (muZMod2 (X ^ (n - 2 * d) + y.1) : ℝ) = (muZMod2 ((X ^ n + g.1) /ₘ D.1 ^ 2) : ℝ)
    rw [hsum, hQ, mul_divByMonic_cancel_left Q (D.2.1.pow 2)]
  · rw [ite_eq_right hdiv]
    refine Function.extend_apply' (f := monicAff hd D) (muOnVn (n - 2 * d)) 0 g ?_
    rintro ⟨y, hy⟩
    apply hdiv
    refine ⟨X ^ (n - 2 * d) + y.1, ?_⟩
    have h1 : X ^ n + D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * y.1 = g.1 := by
      rw [← monicAff_val hd D y, hy]
    calc X ^ n + g.1 = X ^ n + (X ^ n + D.1 ^ 2 * X ^ (n - 2 * d) + D.1 ^ 2 * y.1) := by
          rw [h1]
      _ = D.1 ^ 2 * (X ^ (n - 2 * d) + y.1) := by
          rw [← add_assoc (X ^ n) (X ^ n + D.1 ^ 2 * X ^ (n - 2 * d)) (D.1 ^ 2 * y.1),
            ← add_assoc (X ^ n) (X ^ n) (D.1 ^ 2 * X ^ (n - 2 * d)),
            Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add, mul_add]

private theorem card_coeff_square_dvd_le {n d : ℕ} (hd : 2 * d ≤ n) (D : MonicDeg d) :
    (Finset.univ.filter (fun g : CoeffSpace n => D.1 ^ 2 ∣ X ^ n + g.1)).card ≤
      2 ^ (n - 2 * d) := by
  have hsub : Finset.univ.filter (fun g : CoeffSpace n => D.1 ^ 2 ∣ X ^ n + g.1) ⊆
      (Finset.univ : Finset (CoeffSpace (n - 2 * d))).image (monicAff hd D) := by
    intro g hg
    obtain ⟨y, hy⟩ := exists_monicAff_of_dvd hd D g (Finset.mem_filter.mp hg).2
    exact Finset.mem_image.mpr ⟨y, Finset.mem_univ y, hy⟩
  calc _ ≤ ((Finset.univ : Finset (CoeffSpace (n - 2 * d))).image (monicAff hd D)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (CoeffSpace (n - 2 * d))).card := Finset.card_image_le
    _ = 2 ^ (n - 2 * d) := Char2Chowla.Part16.card_degreeLT_zmod2 _

/-- The Liouville function with the square-divisor sum cut off at degree `R`. -/
noncomputable def lambdaTrunc (n R : ℕ) (g : CoeffSpace n) : ℝ :=
  ∑ D ∈ (squareDivisorRoots (X ^ n + g.1)).filter (fun D => D.natDegree ≤ R),
    (muZMod2 ((X ^ n + g.1) /ₘ D ^ 2) : ℝ)

/-- The truncated function is the sum of the square-multiple terms. -/
theorem lambdaTrunc_eq_sum_extend {n R : ℕ} (hR : 2 * R ≤ n) (g : CoeffSpace n) :
    lambdaTrunc n R g = ∑ d : Fin (R + 1), ∑ D : MonicDeg d.1,
      Function.extend (monicAff (by have := d.2; omega) D) (muOnVn (n - 2 * d.1)) 0 g := by
  have hF := (monic_add_coeff g).2.2
  let AllR : Finset A₂ := (Finset.range (R + 1)).biUnion
    (fun d => (Finset.univ : Finset (MonicDeg d)).map ⟨Subtype.val, Subtype.val_injective⟩)
  have hdisj : ∀ d ∈ Finset.range (R + 1), ∀ d' ∈ Finset.range (R + 1), d ≠ d' →
      Disjoint ((Finset.univ : Finset (MonicDeg d)).map ⟨Subtype.val, Subtype.val_injective⟩)
        ((Finset.univ : Finset (MonicDeg d')).map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro d _ d' _ hdd'
    rw [Finset.disjoint_left]
    intro D hD hD'
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hD hD'
    obtain ⟨E, rfl⟩ := hD
    obtain ⟨E', hE'⟩ := hD'
    exact hdd' (E.2.2.symm.trans ((congrArg Polynomial.natDegree hE').symm.trans E'.2.2))
  have hset : (squareDivisorRoots (X ^ n + g.1)).filter (fun D => D.natDegree ≤ R) =
      AllR.filter (fun D => D ^ 2 ∣ X ^ n + g.1) := by
    ext D
    simp only [Finset.mem_filter, AllR, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, mem_squareDivisorRoots hF]
    constructor
    · rintro ⟨⟨hDm, hdvd⟩, hdeg⟩
      exact ⟨⟨D.natDegree, by omega, ⟨D, hDm, rfl⟩, rfl⟩, hdvd⟩
    · rintro ⟨⟨d, hd, D', rfl⟩, hdvd⟩
      exact ⟨⟨D'.2.1, hdvd⟩, by omega⟩
  have hsum : (∑ D ∈ (squareDivisorRoots (X ^ n + g.1)).filter (fun D => D.natDegree ≤ R),
      (muZMod2 ((X ^ n + g.1) /ₘ D ^ 2) : ℝ)) =
      ∑ d ∈ Finset.range (R + 1), ∑ D : MonicDeg d,
        if D.1 ^ 2 ∣ X ^ n + g.1 then (muZMod2 ((X ^ n + g.1) /ₘ D.1 ^ 2) : ℝ) else 0 := by
    rw [hset]
    conv_lhs => rw [Finset.sum_filter]
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_map]
    rfl
  unfold lambdaTrunc
  rw [hsum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun D _ => ?_
  exact (extend_monicAff_eq _ D g).symm

private theorem lambdaTrunc_eq_cutoff {n R : ℕ} (g : CoeffSpace n) :
    lambdaTrunc n R g =
      if (frobeniusSquareRoot (X ^ n + g.1)).natDegree ≤ R then lambdaOnVn n g else 0 := by
  unfold lambdaTrunc lambdaOnVn
  exact_mod_cast sum_mu_squareDivisors_cutoff (monic_add_coeff g).2.2 R

/-- The cutoff tail has mean absolute value at most `2^{-R}`. -/
theorem lambda_tail_mean_abs_le {n R : ℕ} (hR : 2 * R ≤ n) :
    (1 / (Fintype.card (CoeffSpace n) : ℝ)) *
      ∑ g : CoeffSpace n, |lambdaOnVn n g - lambdaTrunc n R g| ≤ 1 / (2 : ℝ) ^ R := by
  have hcard : (Fintype.card (CoeffSpace n) : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast Char2Chowla.Part16.card_degreeLT_zmod2 n
  have hpt : ∀ g : CoeffSpace n, |lambdaOnVn n g - lambdaTrunc n R g| ≤
      ∑ d ∈ Finset.Icc (R + 1) (n / 2), ∑ D : MonicDeg d,
        if D.1 ^ 2 ∣ X ^ n + g.1 then (1 : ℝ) else 0 := by
    intro g
    have hF := monic_add_coeff g
    by_cases h : (frobeniusSquareRoot (X ^ n + g.1)).natDegree ≤ R
    · rw [lambdaTrunc_eq_cutoff, ite_eq_left h, sub_self, abs_zero]
      exact Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun D _ => by split_ifs <;> norm_num
    · rw [lambdaTrunc_eq_cutoff, ite_eq_right h, sub_zero]
      have habs : |lambdaOnVn n g| = 1 := by
        unfold lambdaOnVn
        exact_mod_cast abs_lambda_of_ne_zero hF.2.2
      rw [habs]
      have hdvd : (frobeniusSquareRoot (X ^ n + g.1)) ^ 2 ∣ X ^ n + g.1 :=
        (square_dvd_iff_dvd_frobeniusSquareRoot _ _).mpr dvd_rfl
      have hdeg : 2 * (frobeniusSquareRoot (X ^ n + g.1)).natDegree ≤ n := by
        have hd := Polynomial.natDegree_le_of_dvd hdvd hF.2.2
        rw [Polynomial.natDegree_pow, hF.2.1] at hd
        omega
      have hIcc : (frobeniusSquareRoot (X ^ n + g.1)).natDegree ∈ Finset.Icc (R + 1) (n / 2) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      let E : MonicDeg (frobeniusSquareRoot (X ^ n + g.1)).natDegree :=
        ⟨frobeniusSquareRoot (X ^ n + g.1), monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF.2.2), rfl⟩
      have hsingle : (1 : ℝ) ≤ ∑ D : MonicDeg (frobeniusSquareRoot (X ^ n + g.1)).natDegree,
          if D.1 ^ 2 ∣ X ^ n + g.1 then (1 : ℝ) else 0 := by
        have h1 := Finset.single_le_sum
          (f := fun D : MonicDeg (frobeniusSquareRoot (X ^ n + g.1)).natDegree =>
            if D.1 ^ 2 ∣ X ^ n + g.1 then (1 : ℝ) else 0)
          (fun D _ => by split_ifs <;> norm_num) (Finset.mem_univ E)
        have h1' : (if (frobeniusSquareRoot (X ^ n + g.1)) ^ 2 ∣ X ^ n + g.1 then (1 : ℝ) else 0) ≤
            ∑ D : MonicDeg (frobeniusSquareRoot (X ^ n + g.1)).natDegree,
              if D.1 ^ 2 ∣ X ^ n + g.1 then (1 : ℝ) else 0 := h1
        rwa [ite_eq_left hdvd] at h1'
      have hsum2 := Finset.single_le_sum
        (f := fun d => ∑ D : MonicDeg d, if D.1 ^ 2 ∣ X ^ n + g.1 then (1 : ℝ) else 0)
        (fun d _ => Finset.sum_nonneg fun D _ => by split_ifs <;> norm_num) hIcc
      exact hsingle.trans hsum2
  calc (1 / (Fintype.card (CoeffSpace n) : ℝ)) *
        ∑ g : CoeffSpace n, |lambdaOnVn n g - lambdaTrunc n R g|
      ≤ (1 / (Fintype.card (CoeffSpace n) : ℝ)) * ∑ g : CoeffSpace n,
          ∑ d ∈ Finset.Icc (R + 1) (n / 2), ∑ D : MonicDeg d,
            if D.1 ^ 2 ∣ X ^ n + g.1 then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hpt g) (by positivity)
    _ = (1 / (2 : ℝ) ^ n) * ∑ d ∈ Finset.Icc (R + 1) (n / 2), ∑ D : MonicDeg d,
          ∑ g : CoeffSpace n, (if D.1 ^ 2 ∣ X ^ n + g.1 then (1 : ℝ) else 0) := by
        rw [hcard, ← Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_comm]
    _ = (1 / (2 : ℝ) ^ n) * ∑ d ∈ Finset.Icc (R + 1) (n / 2), ∑ D : MonicDeg d,
          ((Finset.univ.filter (fun g : CoeffSpace n => D.1 ^ 2 ∣ X ^ n + g.1)).card : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun D _ => ?_
        rw [← Finset.sum_filter]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (2 : ℝ) ^ n) * ∑ d ∈ Finset.Icc (R + 1) (n / 2), ∑ _D : MonicDeg d,
          (2 : ℝ) ^ (n - 2 * d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun D _ => ?_
        have hd' : 2 * d ≤ n := by have := (Finset.mem_Icc.mp hd).2; omega
        exact_mod_cast card_coeff_square_dvd_le hd' D
    _ = ∑ d ∈ Finset.Icc (R + 1) (n / 2), (1 / 2 : ℝ) ^ d := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd' : 2 * d ≤ n := by have := (Finset.mem_Icc.mp hd).2; omega
        simp only [Finset.sum_const, Finset.card_univ, Char2Chowla.Part5.card_monic_deg_zmod2,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hpow : (2 : ℝ) ^ d * (2 : ℝ) ^ (n - 2 * d) = (2 : ℝ) ^ (n - d) := by
          rw [← pow_add, show d + (n - 2 * d) = n - d by omega]
        have h2 : (2 : ℝ) ^ (n - d) = (2 : ℝ) ^ n / (2 : ℝ) ^ d := by
          rw [eq_div_iff (by positivity), ← pow_add, Nat.sub_add_cancel (by omega : d ≤ n)]
        rw [hpow, h2]
        simp only [one_div, inv_pow]
        field_simp
    _ ≤ 1 / (2 : ℝ) ^ R := by
        set K := n / 2
        have hsplit : (∑ d ∈ Finset.Icc (R + 1) K, (1 / 2 : ℝ) ^ d) =
            (∑ d ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ d) -
              ∑ d ∈ Finset.range (R + 1), (1 / 2 : ℝ) ^ d := by
          have h1 := (Finset.sum_range_add_sum_Ico (fun d => (1 / 2 : ℝ) ^ d)
            (by omega : R + 1 ≤ K + 1)).symm
          have h2 : Finset.Ico (R + 1) (K + 1) = Finset.Icc (R + 1) K := by
            ext d
            simp only [Finset.mem_Ico, Finset.mem_Icc]
            omega
          rw [h1, h2]
          ring
        rw [hsplit]
        have hA : (∑ d ∈ Finset.range (K + 1), (1 / 2 : ℝ) ^ d) ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
            div_le_iff_of_neg (by norm_num : (1 / 2 : ℝ) - 1 < 0)]
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
          linarith
        have hB : (∑ d ∈ Finset.range (R + 1), (1 / 2 : ℝ) ^ d) = 2 - 1 / (2 : ℝ) ^ R := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hpow : (1 / 2 : ℝ) ^ (R + 1) = (1 / 2 : ℝ) ^ R / 2 := by rw [pow_succ]; ring
          have hinv : (1 / 2 : ℝ) ^ R = 1 / (2 : ℝ) ^ R := by rw [one_div, inv_pow, one_div]
          rw [hpow, hinv]
          ring
        linarith

/-- The Gowers power of the cutoff tail is at most `2^{-R}`. -/
theorem lambda_gowers_tail_le (s : ℕ) {n R : ℕ} (hR : 2 * R ≤ n) :
    gowersNormPow s (fun g => lambdaOnVn n g - lambdaTrunc n R g) ≤ 1 / (2 : ℝ) ^ R := by
  have habs : ∀ g : CoeffSpace n, |lambdaOnVn n g - lambdaTrunc n R g| ≤ 1 := by
    intro g
    by_cases h : (frobeniusSquareRoot (X ^ n + g.1)).natDegree ≤ R
    · rw [lambdaTrunc_eq_cutoff, ite_eq_left h, sub_self, abs_zero]
      norm_num
    · rw [lambdaTrunc_eq_cutoff, ite_eq_right h, sub_zero]
      unfold lambdaOnVn
      exact_mod_cast abs_lambda_le_one _
  exact (gowers_power_le_mean_abs s _ habs).trans (lambda_tail_mean_abs_le hR)

end Char2Chowla.Part26
