/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reciprocal-degree bounds under polynomial times geometric weights -/

namespace Char2Chowla.Part26

private theorem summable_succ_pow_mul_geom (p : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ p * q ^ k) := by
  have h := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one p (r := q) (by
      simpa only [Real.norm_eq_abs, abs_of_pos hq] using hq1))
  convert h.mul_left q⁻¹ using 1
  funext k
  simp only [Nat.cast_add, Nat.cast_one, pow_succ q]
  field_simp

/-- Polynomial growth in the lcm degree can be summed against any strictly
geometric density loss while retaining the reciprocal-degree bound. -/
theorem crt_geometric_reciprocal_sum (p : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ C > 0, ∀ n : ℕ,
      (∑ k ∈ Finset.range (n / 2 + 1),
        (((k : ℝ) + 1) ^ p * q ^ k) / (((n - 2 * k : ℕ) : ℝ) + 1)) ≤
        C / ((n : ℝ) + 1) := by
  let a : ℕ → ℝ := fun k => 2 * (((k : ℝ) + 1) ^ (p + 1) * q ^ k)
  have ha : Summable a := (summable_succ_pow_mul_geom (p + 1) hq hq1).mul_left 2
  have ha0 (k : ℕ) : 0 ≤ a k := by dsimp only [a]; positivity
  have hs : 0 ≤ ∑' k, a k := by
    simpa using ha.sum_le_tsum (∅ : Finset ℕ) (fun k _ => ha0 k)
  refine ⟨(∑' k, a k) + 1, by linarith, fun n => ?_⟩
  calc
    _ ≤ ∑ k ∈ Finset.range (n / 2 + 1), a k / ((n : ℝ) + 1) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk' := Finset.mem_range.mp hk
      have heq : (n - 2 * k : ℕ) + 2 * k = n := Nat.sub_add_cancel (by omega)
      have hcast : ((n - 2 * k : ℕ) : ℝ) + 2 * (k : ℝ) = (n : ℝ) := by exact_mod_cast heq
      have hr : (1 : ℝ) / (((n - 2 * k : ℕ) : ℝ) + 1) ≤
          (2 * ((k : ℝ) + 1)) / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n - 2 * k))
          (Nat.cast_nonneg (α := ℝ) k)]
      calc
        _ ≤ (((k : ℝ) + 1) ^ p * q ^ k) * ((2 * ((k : ℝ) + 1)) / ((n : ℝ) + 1)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hr (by positivity)
        _ = _ := by dsimp [a]; rw [pow_succ]; ring
    _ = (∑ k ∈ Finset.range (n / 2 + 1), a k) / ((n : ℝ) + 1) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (ha.sum_le_tsum _ (fun k _ => ha0 k)).trans (le_add_of_nonneg_right zero_le_one)

end Char2Chowla.Part26
