/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26lLiouvilleGowersUs
import Mathlib.Data.Nat.Log

/-! # All-order Gowers uniformity of the Liouville function: final bounds -/

namespace Char2Chowla.Part26

open Char2Chowla.Part25d1 (gowersNormPow)
open scoped Classical

private theorem eight_log_le : ∀ n : ℕ, 64 ≤ n → 8 * Nat.log 2 n + 4 ≤ n := by
  intro n
  refine Nat.strong_induction_on n (fun n ih hn => ?_)
  by_cases h : n < 128
  · have hlog : Nat.log 2 n ≤ 6 := by
      have h1 : n < 2 ^ (6 + 1) := by
        have h2 : 2 ^ (6 + 1) = 128 := by norm_num
        omega
      have h3 := Nat.log_lt_of_lt_pow (b := 2) (x := 6 + 1) (y := n) (by omega) h1
      omega
    omega
  · have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
      have h1 := Nat.log_div_base 2 n
      have h2 : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) (by omega)
      omega
    have h3 := ih (n / 2) (by omega) (by omega)
    omega

private theorem lt_two_pow_log_succ (n : ℕ) : n < 2 ^ (Nat.log 2 n + 1) := by
  by_contra! h
  have h1 : Nat.log 2 (2 ^ (Nat.log 2 n + 1)) ≤ Nat.log 2 n := Nat.log_mono_right h
  rw [Nat.log_pow (by norm_num)] at h1
  omega

private theorem sq_le_four_mul_two_pow_two_log (n : ℕ) :
    (n : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * Nat.log 2 n) := by
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.log 2 n * 2 := by
    have hn : n ≤ 2 ^ Nat.log 2 n * 2 := by
      have hn' := lt_two_pow_log_succ n
      rw [pow_succ] at hn'
      omega
    exact_mod_cast hn
  have h2 : (n : ℝ) ^ 2 ≤ ((2 : ℝ) ^ Nat.log 2 n * 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h3 : ((2 : ℝ) ^ Nat.log 2 n * 2) ^ 2 = 4 * (2 : ℝ) ^ (2 * Nat.log 2 n) := by
    calc _ = 4 * ((2 : ℝ) ^ Nat.log 2 n) ^ 2 := by ring
      _ = 4 * (2 : ℝ) ^ (2 * Nat.log 2 n) := by rw [← pow_mul]; ring
  linarith

private theorem rpow_inv_pow' {x : ℝ} (hx : 0 ≤ x) (s : ℕ) :
    (x ^ (1 / (2 : ℝ) ^ s)) ^ (2 ^ s) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hc : ((2 ^ s : ℕ) : ℝ) = (2 : ℝ) ^ s := by norm_cast
  rw [hc, one_div_mul_cancel (a := (2 : ℝ) ^ s) (by positivity), Real.rpow_one]

private theorem gowers_power_add_le {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (hs : 1 ≤ s)
    (f g : G → ℝ) :
    gowersNormPow s (fun x => f x + g x) ≤
      2 ^ (2 ^ s - 1) * (gowersNormPow s f + gowersNormPow s g) := by
  let B : Bool → ℝ := fun b => if b then (gowersNormPow s f) ^ (1 / (2 : ℝ) ^ s)
    else (gowersNormPow s g) ^ (1 / (2 : ℝ) ^ s)
  have h := gowers_power_sum_le s hs (fun b : Bool => if b then f else g) B
    (fun b => by cases b <;> simp only [B, ↓reduceIte, Bool.false_eq_true] <;>
      exact Real.rpow_nonneg (Char2Chowla.Part25d3.gowersNormPow_nonneg s hs _) _)
    (fun b => by
      cases b
      · simp only [B, ↓reduceIte, Bool.false_eq_true]
        exact (rpow_inv_pow' (Char2Chowla.Part25d3.gowersNormPow_nonneg s hs g) s).ge
      · simp only [B, ↓reduceIte]
        exact (rpow_inv_pow' (Char2Chowla.Part25d3.gowersNormPow_nonneg s hs f) s).ge)
  have hfun : (fun x => f x + g x) = (fun x => ∑ b : Bool, if b then f x else g x) := by
    funext x
    simp
  rw [hfun]
  refine h.trans ?_
  have hB : (∑ b : Bool, B b) = (gowersNormPow s f) ^ (1 / (2 : ℝ) ^ s) +
      (gowersNormPow s g) ^ (1 / (2 : ℝ) ^ s) := by
    simp [B]
  rw [hB]
  calc _ ≤ 2 ^ (2 ^ s - 1) * (((gowersNormPow s f) ^ (1 / (2 : ℝ) ^ s)) ^ (2 ^ s) +
        ((gowersNormPow s g) ^ (1 / (2 : ℝ) ^ s)) ^ (2 ^ s)) :=
      add_pow_le (Real.rpow_nonneg (Char2Chowla.Part25d3.gowersNormPow_nonneg s hs f) _)
        (Real.rpow_nonneg (Char2Chowla.Part25d3.gowersNormPow_nonneg s hs g) _) (2 ^ s)
    _ = 2 ^ (2 ^ s - 1) * (gowersNormPow s f + gowersNormPow s g) := by
      rw [rpow_inv_pow' (Char2Chowla.Part25d3.gowersNormPow_nonneg s hs f) s,
        rpow_inv_pow' (Char2Chowla.Part25d3.gowersNormPow_nonneg s hs g) s]

private theorem squareRatio_three : squareRatio 3 = 1 := by
  unfold squareRatio
  have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
  rw [h8, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  have h2 : -(2 * ((3 : ℝ) + 1)) * (1 / 8) = -1 := by norm_num
  rw [h2, Real.rpow_neg_one, inv_eq_one_div]
  norm_num

private theorem six_le_pow_sub {s : ℕ} (hs : 4 ≤ s) : 6 ≤ 2 ^ s - 2 * s - 2 := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have h := ih hk
      rw [pow_succ]
      omega
    · have hk3 : k = 3 := by omega
      subst hk3
      norm_num

private theorem squareRatio_pow_two {s : ℕ} (hs : 4 ≤ s) :
    squareRatio s ^ (2 ^ s) = (2 : ℝ) ^ (2 ^ s - 2 * s - 2) := by
  unfold squareRatio
  have hx : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * ((s : ℝ) + 1))) := by positivity
  rw [mul_pow, rpow_inv_pow' hx s, ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast]
  congr 1
  have hle : 2 * s + 2 ≤ 2 ^ s := by have := six_le_pow_sub hs; omega
  have ha1 : ((2 ^ s - 2 * s - 2 : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) - 2 * (s : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_mul]
    norm_num
  rw [ha1]
  ring
/-- Gowers `U^3` uniformity of the Liouville function: the `U^3` power is
`O((log n)^8 / n^2)`. -/
theorem liouville_gowers_u3 :
    ∃ C > 0, ∀ n : ℕ, 64 ≤ n →
      gowersNormPow 3 (lambdaOnVn n) ≤ C * ((Nat.log 2 n : ℝ) + 1) ^ 8 / (n : ℝ) ^ 2 := by
  obtain ⟨K, hK, htrunc⟩ := liouville_gowers_trunc_bound (s := 3) (by norm_num)
  refine ⟨2 ^ 7 * (K * 3 ^ 8 + 4), by positivity, fun n hn => ?_⟩
  set L := Nat.log 2 n with hL
  have hR : 4 * (2 * L) + 4 ≤ n := by
    have h2 := eight_log_le n hn
    rw [← hL] at h2
    omega
  have htr : gowersNormPow 3 (lambdaTrunc n (2 * L)) ≤
      K * ((2 * L : ℝ) + 1) ^ 8 / (n : ℝ) ^ 2 := by
    have hsum : (∑ d ∈ Finset.range (2 * L + 1), (squareRatio 3) ^ d) =
        ((2 * L + 1 : ℕ) : ℝ) := by
      simp [squareRatio_three]
    calc gowersNormPow 3 (lambdaTrunc n (2 * L))
        ≤ K * (∑ d ∈ Finset.range (2 * L + 1), (squareRatio 3) ^ d) ^ (2 ^ 3) / (n : ℝ) ^ 2 :=
          htrunc n (2 * L) hR
      _ = K * ((2 * L : ℝ) + 1) ^ 8 / (n : ℝ) ^ 2 := by rw [hsum]; push_cast; ring
  have htail : gowersNormPow 3 (fun g => lambdaOnVn n g - lambdaTrunc n (2 * L) g) ≤
      4 / (n : ℝ) ^ 2 := by
    refine (lambda_gowers_tail_le 3 (by omega)).trans ?_
    have hsq := sq_le_four_mul_two_pow_two_log n
    rw [← hL] at hsq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hsplit : lambdaOnVn n = fun g =>
      lambdaTrunc n (2 * L) g + (lambdaOnVn n g - lambdaTrunc n (2 * L) g) := by
    funext g
    ring
  rw [hsplit]
  have hcomb := gowers_power_add_le 3 (by norm_num) (lambdaTrunc n (2 * L))
    (fun g => lambdaOnVn n g - lambdaTrunc n (2 * L) g)
  have h8 : (2 : ℝ) ^ (2 ^ 3 - 1) = 128 := by norm_num
  rw [h8] at hcomb
  refine hcomb.trans ?_
  have h1 : K * (2 * (L : ℝ) + 1) ^ 8 / (n : ℝ) ^ 2 + 4 / (n : ℝ) ^ 2 =
      (K * (2 * (L : ℝ) + 1) ^ 8 + 4) / (n : ℝ) ^ 2 := by ring
  have h2 : (K * (2 * (L : ℝ) + 1) ^ 8 + 4) / (n : ℝ) ^ 2 ≤
      (K * 3 ^ 8 + 4) * ((L : ℝ) + 1) ^ 8 / (n : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hL' : 2 * (L : ℝ) + 1 ≤ 3 * ((L : ℝ) + 1) := by linarith
    have hL8 : (2 * (L : ℝ) + 1) ^ 8 ≤ 3 ^ 8 * ((L : ℝ) + 1) ^ 8 := by
      calc (2 * (L : ℝ) + 1) ^ 8 ≤ (3 * ((L : ℝ) + 1)) ^ 8 :=
            pow_le_pow_left₀ (by positivity) hL' 8
        _ = 3 ^ 8 * ((L : ℝ) + 1) ^ 8 := mul_pow _ _ 8
    have hK8 : K * (2 * (L : ℝ) + 1) ^ 8 ≤ K * (3 ^ 8 * ((L : ℝ) + 1) ^ 8) :=
      mul_le_mul_of_nonneg_left hL8 hK.le
    have h4 : (4 : ℝ) ≤ 4 * ((L : ℝ) + 1) ^ 8 := by
      have h5 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 8 := by
        exact_mod_cast Nat.one_le_pow 8 (L + 1) (by omega)
      linarith
    calc K * (2 * (L : ℝ) + 1) ^ 8 + 4
        ≤ K * (3 ^ 8 * ((L : ℝ) + 1) ^ 8) + 4 * ((L : ℝ) + 1) ^ 8 := add_le_add hK8 h4
      _ = (K * 3 ^ 8 + 4) * ((L : ℝ) + 1) ^ 8 := by ring
  calc 128 * (gowersNormPow 3 (lambdaTrunc n (2 * L)) +
        gowersNormPow 3 (fun g => lambdaOnVn n g - lambdaTrunc n (2 * L) g))
      ≤ 128 * ((K * 3 ^ 8 + 4) * ((L : ℝ) + 1) ^ 8 / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left ((add_le_add htr htail).trans (h1.le.trans h2)) (by norm_num)
    _ = 2 ^ 7 * (K * 3 ^ 8 + 4) * ((L : ℝ) + 1) ^ 8 / (n : ℝ) ^ 2 := by ring
/-- Gowers `U^s` uniformity of the Liouville function for `s ≥ 4`:
`(‖λ‖_{U^s})^{2^s - 2s - 1} ≪ n^{-2}`. -/
theorem liouville_gowers_us {s : ℕ} (hs : 4 ≤ s) :
    ∃ C > 0, ∀ n : ℕ, 64 ≤ n →
      (gowersNormPow s (lambdaOnVn n)) ^ (2 ^ s - 2 * s - 1) ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨K, hK, htrunc⟩ := liouville_gowers_trunc_bound (s := s) (by omega)
  set p := 2 ^ s
  set a := 2 ^ s - 2 * s - 2
  set c := 2 ^ s - 2 * s - 1
  have ha : 6 ≤ a := six_le_pow_sub hs
  have hc : a + 1 = c := by omega
  have hcpos : 0 < c := by omega
  have hrpow : squareRatio s ^ p = (2 : ℝ) ^ a := squareRatio_pow_two hs
  have hr0 : 0 ≤ squareRatio s := by unfold squareRatio; positivity
  have hr1 : 1 < squareRatio s := by
    by_contra! h
    have h1 : squareRatio s ^ p ≤ 1 := pow_le_one₀ hr0 h (n := p)
    rw [hrpow] at h1
    have h2 : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ a := pow_le_pow_right₀ (by norm_num) ha
    linarith [show (1 : ℝ) < (2 : ℝ) ^ 6 by norm_num]
  let C₁ : ℝ := 2 ^ (p - 1) * (K * (2 : ℝ) ^ a / (squareRatio s - 1) ^ p + 1)
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁ ^ c * (4 * (2 : ℝ) ^ (c - 1)), by positivity, fun n hn => ?_⟩
  set L := Nat.log 2 n with hL
  set R := 2 * L / c
  have hR : 4 * R + 4 ≤ n := by
    have h1 : R ≤ 2 * L := Nat.div_le_self (2 * L) c
    have h2 := eight_log_le n hn
    rw [← hL] at h2
    omega
  have htr : gowersNormPow s (lambdaTrunc n R) ≤
      K * ((2 : ℝ) ^ (a * (R + 1)) / (squareRatio s - 1) ^ p) / (n : ℝ) ^ 2 := by
    have h := htrunc n R hR
    have hG : (∑ d ∈ Finset.range (R + 1), (squareRatio s) ^ d) ≤
        (squareRatio s) ^ (R + 1) / (squareRatio s - 1) := by
      rw [geom_sum_eq (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hGp : (∑ d ∈ Finset.range (R + 1), (squareRatio s) ^ d) ^ p ≤
        (2 : ℝ) ^ (a * (R + 1)) / (squareRatio s - 1) ^ p := by
      calc _ ≤ ((squareRatio s) ^ (R + 1) / (squareRatio s - 1)) ^ p :=
            pow_le_pow_left₀ (by positivity) hG p
        _ = ((squareRatio s) ^ (R + 1)) ^ p / (squareRatio s - 1) ^ p := div_pow _ _ p
        _ = (2 : ℝ) ^ (a * (R + 1)) / (squareRatio s - 1) ^ p := by
            rw [← pow_mul, show (R + 1) * p = p * (R + 1) by ring, pow_mul, hrpow, ← pow_mul]
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGp hK.le) (by positivity))
  have hmain : K * ((2 : ℝ) ^ (a * (R + 1)) / (squareRatio s - 1) ^ p) / (n : ℝ) ^ 2 ≤
      K * ((2 : ℝ) ^ a / (2 : ℝ) ^ R) / (squareRatio s - 1) ^ p := by
    have hq : (2 : ℝ) ^ (a * (R + 1)) / (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ a / (2 : ℝ) ^ R := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hexp : a * (R + 1) + R ≤ a + 2 * L := by
        have h1 : (a + 1) * R ≤ 2 * L := by
          have h2 : c * R ≤ 2 * L := Nat.mul_div_le (2 * L) c
          rw [← hc] at h2
          exact h2
        have h2 : a * (R + 1) + R = (a + 1) * R + a := by ring
        omega
      have h2 : (2 : ℝ) ^ (a * (R + 1) + R) ≤ (2 : ℝ) ^ (a + 2 * L) :=
        pow_le_pow_right₀ (by norm_num) hexp
      rw [pow_add, pow_add] at h2
      have h3 : (2 : ℝ) ^ (2 * L) ≤ (n : ℝ) ^ 2 := by
        have hL : (2 : ℝ) ^ L ≤ (n : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        calc (2 : ℝ) ^ (2 * L) = ((2 : ℝ) ^ L) ^ 2 := by rw [← pow_mul]; ring
          _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
      have h4 : (2 : ℝ) ^ a * (2 : ℝ) ^ (2 * L) ≤ (2 : ℝ) ^ a * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    calc K * ((2 : ℝ) ^ (a * (R + 1)) / (squareRatio s - 1) ^ p) / (n : ℝ) ^ 2
        = K * ((2 : ℝ) ^ (a * (R + 1)) / (n : ℝ) ^ 2) / (squareRatio s - 1) ^ p := by ring
      _ ≤ K * ((2 : ℝ) ^ a / (2 : ℝ) ^ R) / (squareRatio s - 1) ^ p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq hK.le) (by positivity)
  have htail : gowersNormPow s (fun g => lambdaOnVn n g - lambdaTrunc n R g) ≤
      1 / (2 : ℝ) ^ R := lambda_gowers_tail_le s (by omega)
  have hsplit : lambdaOnVn n = fun g =>
      lambdaTrunc n R g + (lambdaOnVn n g - lambdaTrunc n R g) := by
    funext g
    ring
  have hpow : gowersNormPow s (lambdaOnVn n) ≤ C₁ / (2 : ℝ) ^ R := by
    rw [hsplit]
    have hcomb := gowers_power_add_le s (by omega) (lambdaTrunc n R)
      (fun g => lambdaOnVn n g - lambdaTrunc n R g)
    refine hcomb.trans ?_
    have hsum : gowersNormPow s (lambdaTrunc n R) +
        gowersNormPow s (fun g => lambdaOnVn n g - lambdaTrunc n R g) ≤
        (K * (2 : ℝ) ^ a / (squareRatio s - 1) ^ p + 1) / (2 : ℝ) ^ R := by
      refine (add_le_add (htr.trans hmain) htail).trans ?_
      have h1 : K * ((2 : ℝ) ^ a / (2 : ℝ) ^ R) / (squareRatio s - 1) ^ p + 1 / (2 : ℝ) ^ R =
          (K * (2 : ℝ) ^ a / (squareRatio s - 1) ^ p + 1) / (2 : ℝ) ^ R := by ring
      exact h1.le
    calc 2 ^ (p - 1) * (gowersNormPow s (lambdaTrunc n R) +
          gowersNormPow s (fun g => lambdaOnVn n g - lambdaTrunc n R g))
        ≤ 2 ^ (p - 1) * ((K * (2 : ℝ) ^ a / (squareRatio s - 1) ^ p + 1) / (2 : ℝ) ^ R) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C₁ / (2 : ℝ) ^ R := by dsimp only [C₁]; ring
  have hpc : (gowersNormPow s (lambdaOnVn n)) ^ c ≤ C₁ ^ c / (2 : ℝ) ^ (R * c) := by
    have h1 := pow_le_pow_left₀ (Char2Chowla.Part25d3.gowersNormPow_nonneg s (by omega) _) hpow c
    rwa [div_pow, ← pow_mul] at h1
  have htail2 : 1 / (2 : ℝ) ^ (R * c) ≤ 4 * (2 : ℝ) ^ (c - 1) / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmod : 2 * L ≤ R * c + (c - 1) := by
      have h1 : c * R + (2 * L) % c = 2 * L := Nat.div_add_mod (2 * L) c
      have h2 : (2 * L) % c < c := Nat.mod_lt (2 * L) hcpos
      have h3 : R * c = c * R := mul_comm R c
      omega
    have h2 : (2 : ℝ) ^ (2 * L) ≤ (2 : ℝ) ^ (R * c + (c - 1)) :=
      pow_le_pow_right₀ (by norm_num) hmod
    rw [pow_add] at h2
    have hsq := sq_le_four_mul_two_pow_two_log n
    rw [← hL] at hsq
    linarith
  calc (gowersNormPow s (lambdaOnVn n)) ^ c
      ≤ C₁ ^ c / (2 : ℝ) ^ (R * c) := hpc
    _ = C₁ ^ c * (1 / (2 : ℝ) ^ (R * c)) := by ring
    _ ≤ C₁ ^ c * (4 * (2 : ℝ) ^ (c - 1) / (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left htail2 (by positivity)
    _ = C₁ ^ c * (4 * (2 : ℝ) ^ (c - 1)) / (n : ℝ) ^ 2 := by ring

/-- All-order Gowers uniformity of the Liouville function: for every `s ≥ 3` the
`U^s` norm decays polynomially in `n`. -/
theorem liouville_gowers_all_orders (s : ℕ) (hs : 3 ≤ s) :
    ∃ C > 0, ∀ n : ℕ, 64 ≤ n →
      (gowersNormPow s (lambdaOnVn n)) ^ (2 ^ s - 2 * s - 1) ≤
        C * ((Nat.log 2 n : ℝ) + 1) ^ 8 / (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hinv : ∀ n : ℕ, 64 ≤ n → 1 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) ^ (3 / 2 : ℝ) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hle : (n : ℝ) ^ (-2 : ℝ) ≤ (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
    rw [Real.rpow_neg (by positivity), Real.rpow_two, Real.rpow_neg (by positivity)] at hle
    simpa only [one_div] using hle
  by_cases hs4 : 4 ≤ s
  · obtain ⟨C, hC, h⟩ := liouville_gowers_us hs4
    refine ⟨C, hC, fun n hn => ?_⟩
    have h2 := hinv n hn
    have h3 : (1 : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) ^ 8 := by
      exact_mod_cast Nat.one_le_pow 8 (Nat.log 2 n + 1) (by omega)
    calc (gowersNormPow s (lambdaOnVn n)) ^ (2 ^ s - 2 * s - 1) ≤ C / (n : ℝ) ^ 2 := h n hn
      _ = C * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ C * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 hC.le
      _ ≤ C * ((Nat.log 2 n : ℝ) + 1) ^ 8 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) := by
          have h4 := mul_le_mul_of_nonneg_right h3
            (show (0 : ℝ) ≤ C * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) by positivity)
          linarith
      _ = C * ((Nat.log 2 n : ℝ) + 1) ^ 8 / (n : ℝ) ^ (3 / 2 : ℝ) := by ring
  · have hs3 : s = 3 := by omega
    subst hs3
    obtain ⟨C, hC, h⟩ := liouville_gowers_u3
    refine ⟨C, hC, fun n hn => ?_⟩
    have h2 := hinv n hn
    calc (gowersNormPow 3 (lambdaOnVn n)) ^ (2 ^ 3 - 2 * 3 - 1)
        = gowersNormPow 3 (lambdaOnVn n) := by norm_num
      _ ≤ C * ((Nat.log 2 n : ℝ) + 1) ^ 8 / (n : ℝ) ^ 2 := h n hn
      _ = C * ((Nat.log 2 n : ℝ) + 1) ^ 8 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ C * ((Nat.log 2 n : ℝ) + 1) ^ 8 * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C * ((Nat.log 2 n : ℝ) + 1) ^ 8 / (n : ℝ) ^ (3 / 2 : ℝ) := by ring

end Char2Chowla.Part26
