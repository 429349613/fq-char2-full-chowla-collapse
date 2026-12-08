/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26bLiouvilleTransport
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Weighted Liouville sums on monic polynomials -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part5 (muZMod2)

local notation "A₂" => (ZMod 2)[X]
private abbrev Monics (n : ℕ) := {p : A₂ // p.Monic ∧ p.natDegree = n}

private theorem squareQuotient_mul {F D : A₂} (hD : D.Monic) (hdiv : D ^ 2 ∣ F) :
    D ^ 2 * (F /ₘ D ^ 2) = F := by
  have h := modByMonic_add_div F (D ^ 2)
  rwa [(modByMonic_eq_zero_iff_dvd (hD.pow 2)).mpr hdiv, zero_add] at h

private theorem monicPair_heq {n k l : ℕ} (h : k = l)
    {x : Monics k × Monics (n - 2 * k)} {y : Monics l × Monics (n - 2 * l)}
    (h1 : x.1.1 = y.1.1) (h2 : x.2.1 = y.2.1) : HEq x y := by
  subst l
  exact heq_of_eq (Prod.ext (Subtype.ext h1) (Subtype.ext h2))

private noncomputable def squarePairsEquiv (n : ℕ) :
    (Σ F : Monics n, ↑(squareDivisorRoots F.1)) ≃
      (Σ k : Fin (n / 2 + 1), Monics k × Monics (n - 2 * (k : ℕ))) where
  toFun pair := by
    rcases pair with ⟨F, D⟩
    have hD := ((mem_squareDivisorRoots F.2.1.ne_zero).mp D.2).1
    let Q := F.1 /ₘ D.1 ^ 2
    have hFQ : F.1 = D.1 ^ 2 * Q :=
      (squareQuotient_mul hD ((mem_squareDivisorRoots F.2.1.ne_zero).mp D.2).2).symm
    have hQ : Q.Monic := monic_of_ne_zero (fun h => F.2.1.ne_zero (by simp [hFQ, h]))
    have hdeg : n = 2 * D.1.natDegree + Q.natDegree := by
      calc
        n = F.1.natDegree := F.2.2.symm
        _ = (D.1 ^ 2 * Q).natDegree := congrArg natDegree hFQ
        _ = _ := by rw [natDegree_mul (pow_ne_zero _ hD.ne_zero) hQ.ne_zero, natDegree_pow]
    refine ⟨⟨D.1.natDegree, by omega⟩, ⟨D.1, hD, rfl⟩, ⟨Q, hQ, ?_⟩⟩
    change Q.natDegree = n - 2 * D.1.natDegree
    omega
  invFun pair := by
    rcases pair with ⟨k, D, Q⟩
    have hM := (D.2.1.pow 2).mul Q.2.1
    refine ⟨⟨D.1 ^ 2 * Q.1, hM, ?_⟩, D.1,
      (mem_squareDivisorRoots hM.ne_zero).mpr ⟨D.2.1, dvd_mul_right _ _⟩⟩
    rw [natDegree_mul (pow_ne_zero _ D.2.1.ne_zero) Q.2.1.ne_zero, natDegree_pow, D.2.2, Q.2.2]
    have hk := k.isLt
    omega
  left_inv pair := by
    rcases pair with ⟨F, D⟩
    obtain ⟨hm, hd⟩ := (mem_squareDivisorRoots F.2.1.ne_zero).mp D.2
    have hF := squareQuotient_mul hm hd
    apply Sigma.subtype_ext
    · exact Subtype.ext hF
    · rfl
  right_inv pair := by
    rcases pair with ⟨k, D, Q⟩
    have hk : D.1.natDegree = (k : ℕ) := D.2.2
    have hk' : (⟨D.1.natDegree, by omega⟩ : Fin (n / 2 + 1)) = k := Fin.ext hk
    apply Sigma.ext hk'
    exact monicPair_heq (n := n) hk rfl (mul_divByMonic_cancel_left Q.1 (D.2.1.pow 2))

/-- The monic weighted sum transports to square dilations of the weight on
each smaller monic-degree space. -/
theorem weighted_lambda_sum_eq {R : Type*} [CommRing R] (n : ℕ) (w : A₂ → R) :
    (∑ F : Monics n, w F.1 * (lambdaZMod2 F.1 : R)) =
      ∑ k : Fin (n / 2 + 1), ∑ D : Monics k, ∑ Q : Monics (n - 2 * (k : ℕ)),
        w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : R) := by
  classical
  calc
    _ = ∑ F : Monics n, ∑ D : ↑(squareDivisorRoots F.1),
        w F.1 * (muZMod2 (F.1 /ₘ D.1 ^ 2) : R) := by
      apply Finset.sum_congr rfl
      intro F _
      rw [lambda_eq_sum_mu_squareDivisors F.2.1.ne_zero, Int.cast_sum, Finset.mul_sum]
      exact (Finset.sum_coe_sort _ _).symm
    _ = ∑ P : Σ F : Monics n, ↑(squareDivisorRoots F.1),
        w P.1.1 * (muZMod2 (P.1.1 /ₘ P.2.1 ^ 2) : R) := by rw [Fintype.sum_sigma]
    _ = ∑ P : Σ k : Fin (n / 2 + 1), Monics k × Monics (n - 2 * (k : ℕ)),
        w (P.2.1.1 ^ 2 * P.2.2.1) * (muZMod2 P.2.2.1 : R) := by
      symm
      refine Fintype.sum_equiv (squarePairsEquiv n).symm _ _ ?_
      rintro ⟨k, D, Q⟩
      change _ = w (D.1 ^ 2 * Q.1) * (muZMod2 ((D.1 ^ 2 * Q.1) /ₘ D.1 ^ 2) : R)
      rw [mul_divByMonic_cancel_left Q.1 (D.2.1.pow 2)]
    _ = _ := by simp only [Fintype.sum_sigma, Fintype.sum_prod_type]

private theorem geom_linear_sum (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 + 2 * (k : ℝ)) / 2 ^ k) =
      6 - (4 * (N : ℝ) + 6) / 2 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, pow_succ]
    field_simp
    ring

private theorem single_degree_mu_transfer (n k : ℕ) (hk : 2 * k ≤ n) {C : ℝ}
    (hC : 0 ≤ C) (w : A₂ → ℝ)
    (hmu : ∀ D : Monics k,
      |∑ Q : Monics (n - 2 * k), w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| ≤
        C * (2 : ℝ) ^ (n - 2 * k) / ((n - 2 * k : ℕ) + 1 : ℝ)) :
    |∑ D : Monics k, ∑ Q : Monics (n - 2 * k), w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| ≤
      (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) * ((1 + 2 * (k : ℝ)) / 2 ^ k) := by
  set m := n - 2 * k
  have hmn : m + 2 * k = n := Nat.sub_add_cancel hk
  have hmnR : (m : ℝ) + 2 * (k : ℝ) = (n : ℝ) := by exact_mod_cast hmn
  have hratio : (1 : ℝ) / ((m : ℝ) + 1) ≤ (1 + 2 * (k : ℝ)) / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) k)]
  have hpow : (2 : ℝ) ^ m * 2 ^ k * 2 ^ k = 2 ^ n := by
    rw [← pow_add, ← pow_add, show m + k + k = n by omega]
  calc
    _ ≤ ∑ D : Monics k,
        |∑ Q : Monics m, w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Monics k, C * (2 : ℝ) ^ m / ((m : ℝ) + 1) := by
      refine Finset.sum_le_sum fun D _ => ?_
      simpa only [m, Nat.cast_add, Nat.cast_one] using hmu D
    _ = (2 : ℝ) ^ k * (C * (2 : ℝ) ^ m / ((m : ℝ) + 1)) := by
      simp [Finset.sum_const, Char2Chowla.Part5.card_monic_deg_zmod2, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (C * (2 : ℝ) ^ m * ((1 + 2 * (k : ℝ)) / ((n : ℝ) + 1))) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hratio (by positivity)) (by positivity)
    _ = _ := by
      rw [← hpow]
      field_simp

/-- A uniform reciprocal-degree bound for the Möbius sums against all square
pullbacks of a weight gives a reciprocal-degree bound for its Liouville sum. -/
theorem weighted_lambda_reciprocal_transfer {C : ℝ} (hC : 0 ≤ C) (w : A₂ → ℝ)
    (hmu : ∀ k m : ℕ, ∀ D : Monics k,
      |∑ Q : Monics m, w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| ≤
        C * (2 : ℝ) ^ m / ((m : ℝ) + 1)) (n : ℕ) :
    |∑ F : Monics n, w F.1 * (lambdaZMod2 F.1 : ℝ)| ≤
      6 * C * (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
  rw [weighted_lambda_sum_eq]
  calc
    _ ≤ ∑ k : Fin (n / 2 + 1),
        |∑ D : Monics k, ∑ Q : Monics (n - 2 * (k : ℕ)),
          w (D.1 ^ 2 * Q.1) * (muZMod2 Q.1 : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n / 2 + 1),
        (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) * ((1 + 2 * ((k : ℕ) : ℝ)) / 2 ^ (k : ℕ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk := k.isLt
      exact single_degree_mu_transfer n k (by omega) hC w (by
        intro D
        simpa only [Nat.cast_add, Nat.cast_one] using hmu k (n - 2 * (k : ℕ)) D)
    _ = (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range (n / 2 + 1), (1 + 2 * (k : ℝ)) / 2 ^ k := by
      rw [Finset.mul_sum]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) * ((1 + 2 * (k : ℝ)) / 2 ^ k)) _
    _ ≤ (C * (2 : ℝ) ^ n / ((n : ℝ) + 1)) * 6 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [geom_linear_sum]
      exact sub_le_self _ (by positivity)
    _ = _ := by ring

end Char2Chowla.Part26
