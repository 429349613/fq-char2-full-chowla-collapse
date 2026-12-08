/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26kLiouvilleGowersTruncation

/-! # All-order Gowers uniformity of the Liouville function -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part25d1 (gowersNormPow)
open Char2Chowla.Part25d2 (muOnVn)
open Char2Chowla.Part16 (MonicDeg)
open scoped Classical

local notation "A₂" => (ZMod 2)[X]
private noncomputable abbrev CoeffSpace (n : ℕ) := Polynomial.degreeLT (ZMod 2) n

private theorem rpow_inv_pow {x : ℝ} (hx : 0 ≤ x) (s : ℕ) :
    (x ^ (1 / (2 : ℝ) ^ s)) ^ (2 ^ s) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hc : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by norm_cast
  rw [hc, one_div_mul_cancel (a := (2 : ℝ) ^ s) (by positivity), Real.rpow_one]

private theorem rpow_pow_rpow {x : ℝ} (hx : 0 ≤ x) (y : ℝ) (s : ℕ) :
    (x ^ y) ^ (2 ^ s) = x ^ (y * ((2 ^ s : ℕ) : ℝ)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

/-- Ratio `2·2^{-2(s+1)/2^s}` of the square-divisor geometric series at Gowers order `s`. -/
noncomputable def squareRatio (s : ℕ) : ℝ :=
  2 * ((2 : ℝ) ^ (-(2 * ((s : ℝ) + 1)))) ^ (1 / (2 : ℝ) ^ s)

private theorem sq_pow_mul {s d : ℕ} :
    (2 : ℝ) ^ (-(2 * (d : ℝ) * ((s : ℝ) + 1))) =
      ((2 : ℝ) ^ (-(2 * ((s : ℝ) + 1)))) ^ (d : ℝ) := by
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

private theorem sq_pow_mul' {s d : ℕ} :
    ((2 : ℝ) ^ (-(2 * (d : ℝ) * ((s : ℝ) + 1)))) ^ (1 / (2 : ℝ) ^ s) =
      (((2 : ℝ) ^ (-(2 * ((s : ℝ) + 1)))) ^ (1 / (2 : ℝ) ^ s)) ^ d := by
  have hx : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * ((s : ℝ) + 1))) := by positivity
  rw [sq_pow_mul, ← Real.rpow_mul hx,
    ← Real.rpow_natCast (((2 : ℝ) ^ (-(2 * ((s : ℝ) + 1)))) ^ (1 / (2 : ℝ) ^ s)) d,
    ← Real.rpow_mul hx (1 / (2 : ℝ) ^ s) (d : ℝ)]
  congr 1
  ring

private theorem squareRatio_pow {s d : ℕ} :
    (2 : ℝ) ^ d * ((2 : ℝ) ^ (-(2 * (d : ℝ) * ((s : ℝ) + 1)))) ^ (1 / (2 : ℝ) ^ s) =
      (squareRatio s) ^ d := by
  rw [sq_pow_mul', ← mul_pow]
  rfl

/-- The square-divisor truncation up to degree `R` has Gowers `U^s` power bounded by
the geometric series of the square-multiple densities. -/
theorem liouville_gowers_trunc_bound {s : ℕ} (hs : 3 ≤ s) :
    ∃ K > 0, ∀ n R : ℕ, 4 * R + 4 ≤ n →
      gowersNormPow s (lambdaTrunc n R) ≤
        K * (∑ d ∈ Finset.range (R + 1), (squareRatio s) ^ d) ^ (2 ^ s) / (n : ℝ) ^ 2 := by
  obtain ⟨Cμ, hCμ, hmu⟩ := Char2Chowla.Part25d2.thm_mu_gowers_us_uniformity s (by omega)
  refine ⟨Cμ ^ (2 ^ s) * 4, by positivity, fun n R hR => ?_⟩
  let K : ℝ := Cμ ^ (2 ^ s) * 4 / (n : ℝ) ^ 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let B : ℕ → ℝ := fun d =>
    ((2 : ℝ) ^ (-(2 * (d : ℝ) * ((s : ℝ) + 1))) * K) ^ (1 / (2 : ℝ) ^ s)
  have hterm : ∀ (d : ℕ) (hd : 4 * d + 4 ≤ n) (D : MonicDeg d),
      gowersNormPow s (Function.extend (monicAff (by omega) D) (muOnVn (n - 2 * d)) 0) ≤
        B d ^ (2 ^ s) := by
    intro d hd D
    have hcard : (Fintype.card (CoeffSpace (n - 2 * d)) : ℝ) /
        (Fintype.card (CoeffSpace n) : ℝ) = (2 : ℝ) ^ (-(2 * (d : ℝ))) := by
      rw [Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2]
      push_cast
      simp only [← Real.rpow_natCast]
      rw [div_eq_iff (by positivity), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hsub : ((n - 2 * d : ℕ) : ℝ) = (n : ℝ) - 2 * (d : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        norm_cast
      rw [hsub]
      ring
    have hpow : ((Fintype.card (CoeffSpace (n - 2 * d)) : ℝ) /
        Fintype.card (CoeffSpace n)) ^ (s + 1) =
        (2 : ℝ) ^ (-(2 * (d : ℝ) * ((s : ℝ) + 1))) := by
      rw [hcard, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have hm : gowersNormPow s (muOnVn (n - 2 * d)) ≤ K := by
      have h1 : gowersNormPow s (muOnVn (n - 2 * d)) ≤
          (Cμ * ((n - 2 * d : ℕ) : ℝ) ^ (-(1 / (2 : ℝ) ^ (s - 1)))) ^ (2 ^ s) := by
        have h0 := pow_le_pow_left₀ (Real.rpow_nonneg
          (Char2Chowla.Part25d3.gowersNormPow_nonneg s (by omega) _) _)
          (hmu (n - 2 * d) (by omega)) (2 ^ s)
        rwa [rpow_inv_pow (Char2Chowla.Part25d3.gowersNormPow_nonneg s (by omega) _) s] at h0
      have hexp : -(1 / (2 : ℝ) ^ (s - 1)) * ((2 ^ s : ℕ) : ℝ) = -2 := by
        have h2 : (2 : ℝ) ^ (s - 1) * 2 = ((2 ^ s : ℕ) : ℝ) := by
          rw [← pow_succ]
          norm_cast
          congr 1
          omega
        rw [← h2]
        calc -(1 / (2 : ℝ) ^ (s - 1)) * ((2 : ℝ) ^ (s - 1) * 2)
            = -((1 / (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (s - 1)) * 2) := by ring
          _ = -2 := by
              rw [one_div_mul_cancel (a := (2 : ℝ) ^ (s - 1)) (by positivity)]
              ring
      have h2 : (Cμ * ((n - 2 * d : ℕ) : ℝ) ^ (-(1 / (2 : ℝ) ^ (s - 1)))) ^ (2 ^ s) =
          Cμ ^ (2 ^ s) / ((n - 2 * d : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, rpow_pow_rpow (Nat.cast_nonneg (n - 2 * d)) _ s, hexp,
          Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two, div_eq_mul_inv]
      have hmn : (n : ℝ) / 2 ≤ ((n - 2 * d : ℕ) : ℝ) := by
        have h4 : (4 * (d : ℝ) + 4) ≤ (n : ℝ) := by
          exact_mod_cast (show 4 * d + 4 ≤ n by omega)
        rw [Nat.cast_sub (by omega : 2 * d ≤ n)]
        push_cast
        linarith [h4, Nat.cast_nonneg (α := ℝ) d]
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hnd0 : (0 : ℝ) < ((n - 2 * d : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n - 2 * d by omega)
      have h3 : Cμ ^ (2 ^ s) / ((n - 2 * d : ℕ) : ℝ) ^ 2 ≤ K := by
        dsimp only [K]
        rw [div_le_div_iff₀ (pow_pos hnd0 2) (pow_pos hn0 2)]
        have hsq : (n : ℝ) ^ 2 / 4 ≤ ((n - 2 * d : ℕ) : ℝ) ^ 2 := by
          have h := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) hmn
          rw [show (n : ℝ) / 2 * ((n : ℝ) / 2) = (n : ℝ) ^ 2 / 4 by ring,
            ← sq ((n - 2 * d : ℕ) : ℝ)] at h
          exact h
        calc Cμ ^ (2 ^ s) * (n : ℝ) ^ 2 = 4 * (Cμ ^ (2 ^ s) * ((n : ℝ) ^ 2 / 4)) := by ring
          _ ≤ 4 * (Cμ ^ (2 ^ s) * ((n - 2 * d : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
                (by norm_num)
          _ = Cμ ^ (2 ^ s) * 4 * ((n - 2 * d : ℕ) : ℝ) ^ 2 := by ring
      exact h1.trans (h2.le.trans h3)
    have hB : B d ^ (2 ^ s) =
        (2 : ℝ) ^ (-(2 * (d : ℝ) * ((s : ℝ) + 1))) * K := by
      dsimp only [B]
      rw [rpow_inv_pow (mul_nonneg (by positivity) hK) s]
    calc gowersNormPow s
          (Function.extend (monicAff (by omega) D) (muOnVn (n - 2 * d)) 0)
        = ((Fintype.card (CoeffSpace (n - 2 * d)) : ℝ) / Fintype.card (CoeffSpace n)) ^ (s + 1) *
            gowersNormPow s (muOnVn (n - 2 * d)) :=
          gowers_power_extend_affine s (squareMulHom (by omega) D)
            (squareMulHom_injective (by omega) D)
            (⟨X ^ n + D.1 ^ 2 * X ^ (n - 2 * d), monicAff_base_mem (by omega) D⟩ : CoeffSpace n)
            (muOnVn (n - 2 * d))
      _ ≤ (2 : ℝ) ^ (-(2 * (d : ℝ) * ((s : ℝ) + 1))) * K := by
          rw [hpow]
          exact mul_le_mul_of_nonneg_left hm (by positivity)
      _ = B d ^ (2 ^ s) := hB.symm
  have hsum_le : gowersNormPow s (fun x => ∑ i : Σ d : Fin (R + 1), MonicDeg d.1,
      Function.extend (monicAff (by have := i.1.2; omega) i.2) (muOnVn (n - 2 * i.1.1)) 0 x) ≤
      (∑ i : Σ d : Fin (R + 1), MonicDeg d.1, B i.1.1) ^ (2 ^ s) :=
    gowers_power_sum_le s (by omega) _ _
      (fun i => Real.rpow_nonneg (mul_nonneg (by positivity) hK) _)
      (fun i => hterm i.1.1 (by have := i.1.2; omega) i.2)
  have hfun : lambdaTrunc n R = fun x => ∑ i : Σ d : Fin (R + 1), MonicDeg d.1,
      Function.extend (monicAff (by have := i.1.2; omega) i.2) (muOnVn (n - 2 * i.1.1)) 0 x := by
    funext g
    rw [lambdaTrunc_eq_sum_extend (by omega) g, Fintype.sum_sigma]
  rw [hfun]
  refine hsum_le.trans ?_
  have hBd : ∀ d : ℕ, (2 : ℝ) ^ d * B d =
      K ^ (1 / (2 : ℝ) ^ s) * (squareRatio s) ^ d := by
    intro d
    dsimp only [B]
    rw [Real.mul_rpow (by positivity) hK, ← mul_assoc, squareRatio_pow, mul_comm]
  have hSig : (∑ i : Σ d : Fin (R + 1), MonicDeg d.1, B i.1.1) =
      K ^ (1 / (2 : ℝ) ^ s) * ∑ d ∈ Finset.range (R + 1), (squareRatio s) ^ d := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Char2Chowla.Part5.card_monic_deg_zmod2,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact hBd d
  rw [hSig, mul_pow, rpow_inv_pow hK s]
  calc K * (∑ d ∈ Finset.range (R + 1), (squareRatio s) ^ d) ^ (2 ^ s)
      = (Cμ ^ (2 ^ s) * 4 / (n : ℝ) ^ 2) *
          (∑ d ∈ Finset.range (R + 1), (squareRatio s) ^ d) ^ (2 ^ s) := rfl
    _ ≤ Cμ ^ (2 ^ s) * 4 * (∑ d ∈ Finset.range (R + 1), (squareRatio s) ^ d) ^ (2 ^ s) /
          (n : ℝ) ^ 2 := by rw [div_mul_eq_mul_div]

end Char2Chowla.Part26
