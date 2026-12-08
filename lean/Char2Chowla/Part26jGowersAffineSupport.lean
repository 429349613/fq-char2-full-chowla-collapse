/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part25d3PolyGenVonNeumann
import Mathlib.Algebra.Order.Monoid.Defs

/-! # Gowers norms under zero extension from an affine class -/

namespace Char2Chowla.Part26

open Char2Chowla.Part25d1 (gowersNormPow)
open Char2Chowla.Part25d3 (gowersInner gowers_cauchy_schwarz)

private def vertex {G : Type*} [AddCommGroup G] {s : ℕ}
    (z : G × (Fin s → G)) (ω : Fin s → Bool) : G :=
  z.1 + ∑ i, if ω i then z.2 i else 0

private def affineCube {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {s : ℕ} (j : H →+ G) (a : G) (z : H × (Fin s → H)) : G × (Fin s → G) :=
  (a + j z.1, fun i => j (z.2 i))

private theorem affineCube_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {s : ℕ} (j : H →+ G) (hj : Function.Injective j) (a : G) :
    Function.Injective (affineCube (s := s) j a) := by
  intro x y h
  exact Prod.ext (hj (add_left_cancel (congrArg Prod.fst h)))
    (funext fun i => hj (congrArg (fun w => w.2 i) h))

private theorem vertex_affineCube {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {s : ℕ} (j : H →+ G) (a : G) (z : H × (Fin s → H)) (ω : Fin s → Bool) :
    vertex (affineCube j a z) ω = a + j (vertex z ω) := by
  simp only [vertex, affineCube, map_add, map_sum, add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ω i <;> simp

private theorem affineCube_exists_of_all_vertices {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {s : ℕ} (j : H →+ G) (a : G)
    (z : G × (Fin s → G)) (h : ∀ ω, ∃ y, a + j y = vertex z ω) :
    ∃ z', affineCube j a z' = z := by
  classical
  obtain ⟨b, hb⟩ := h (fun _ => false)
  have hb' : a + j b = z.1 := by simpa [vertex] using hb
  have hstep (i : Fin s) : ∃ v, j v = z.2 i := by
    obtain ⟨c, hc⟩ := h (fun t => decide (t = i))
    have hc' : a + j c = z.1 + z.2 i := by
      simpa [vertex] using hc
    refine ⟨c - b, ?_⟩
    calc
      j (c - b) = (a + j c) - (a + j b) := by rw [map_sub]; abel
      _ = z.2 i := by rw [hc', hb']; abel
  choose v hv using hstep
  exact ⟨(b, v), Prod.ext hb' (funext hv)⟩

/-- A cube can contribute to a function supported on an affine image exactly
when its base and all increments belong to the corresponding affine cube space. -/
theorem gowers_power_extend_affine {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Fintype G] [Fintype H] (s : ℕ) (j : H →+ G) (hj : Function.Injective j)
    (a : G) (f : H → ℝ) :
    gowersNormPow s (Function.extend (fun y => a + j y) f 0) =
      ((Fintype.card H : ℝ) / Fintype.card G) ^ (s + 1) * gowersNormPow s f := by
  classical
  let F := Function.extend (fun y => a + j y) f 0
  let L := affineCube (s := s) j a
  let T := (Finset.univ : Finset (H × (Fin s → H))).image L
  let A : G × (Fin s → G) → ℝ := fun z => ∏ ω : Fin s → Bool, F (vertex z ω)
  have hzero (z : G × (Fin s → G)) (hz : z ∉ T) : A z = 0 := by
    have hsome : ∃ ω : Fin s → Bool, ¬ ∃ y, a + j y = vertex z ω := by
      by_contra! hall
      obtain ⟨z', hz'⟩ := affineCube_exists_of_all_vertices j a z hall
      exact hz (Finset.mem_image.mpr ⟨z', Finset.mem_univ _, hz'⟩)
    obtain ⟨ω, hω⟩ := hsome
    apply Finset.prod_eq_zero (Finset.mem_univ ω)
    exact Function.extend_apply' (f := fun y : H => a + j y) f 0 _ hω
  have hsum : (∑ z : G × (Fin s → G), A z) =
      ∑ z : H × (Fin s → H), ∏ ω : Fin s → Bool, f (vertex z ω) := by
    calc
      _ = ∑ z ∈ T, A z := (Finset.sum_subset (Finset.subset_univ T) (fun z _ hz => hzero z hz)).symm
      _ = _ := by
        unfold T
        rw [Finset.sum_image (affineCube_injective j hj a).injOn]
        refine Finset.sum_congr rfl fun z _ => Finset.prod_congr rfl fun ω _ => ?_
        rw [vertex_affineCube j a z ω]
        exact (show Function.Injective (fun y : H => a + j y) from
          fun _ _ h => hj (add_left_cancel h)).extend_apply f 0 _
  have hsum' : (∑ z : H × (Fin s → H), ∏ ω : Fin s → Bool, f (vertex z ω)) =
      ∑ x : H, ∑ H' : Fin s → H,
        ∏ ω : Fin s → Bool, f (x + ∑ i : Fin s, if ω i then H' i else 0) :=
    Fintype.sum_prod_type' (fun x (H' : Fin s → H) =>
      ∏ ω : Fin s → Bool, f (x + ∑ i : Fin s, if ω i then H' i else 0))
  have hcard : (∑ x : G, ∑ H' : Fin s → G,
      ∏ ω : Fin s → Bool, F (x + ∑ i : Fin s, if ω i then H' i else 0)) =
      ∑ z : G × (Fin s → G), A z :=
    (Fintype.sum_prod_type' (fun x (H' : Fin s → G) =>
      ∏ ω : Fin s → Bool, F (x + ∑ i : Fin s, if ω i then H' i else 0))).symm
  unfold gowersNormPow
  change (1 / (Fintype.card G : ℝ) ^ (s + 1)) *
      (∑ x : G, ∑ H' : Fin s → G,
        ∏ ω : Fin s → Bool, F (x + ∑ i : Fin s, if ω i then H' i else 0)) = _
  rw [hcard, hsum, hsum', div_pow]
  have hH : (Fintype.card H : ℝ) ≠ 0 := by positivity
  have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
  field_simp

/-- A bounded function's Gowers power is at most its mean absolute value. -/
theorem gowers_power_le_mean_abs {G : Type*} [AddCommGroup G] [Fintype G]
    (s : ℕ) (f : G → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    gowersNormPow s f ≤ (1 / (Fintype.card G : ℝ)) * ∑ x, |f x| := by
  classical
  let ω₀ : Fin s → Bool := fun _ => false
  have hprod (x : G) (H : Fin s → G) :
      (∏ ω : Fin s → Bool, f (vertex (x, H) ω)) ≤ |f x| := by
    calc
      _ ≤ |∏ ω : Fin s → Bool, f (vertex (x, H) ω)| := le_abs_self _
      _ = ∏ ω : Fin s → Bool, |f (vertex (x, H) ω)| := Finset.abs_prod _ _
      _ = |f x| * ∏ ω ∈ Finset.univ.erase ω₀, |f (vertex (x, H) ω)| := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ω₀)]
        simp [vertex, ω₀]
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => hf _)) (abs_nonneg (f x))
  unfold gowersNormPow
  calc
    _ ≤ (1 / (Fintype.card G : ℝ) ^ (s + 1)) *
        ∑ x : G, ∑ _ : Fin s → G, |f x| := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun H _ => hprod x H) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum, pow_succ]
      have hG : (Fintype.card G : ℝ) ≠ 0 := by positivity
      field_simp

/-- If each summand's Gowers power is bounded by \(B_i^{2^s}\), the sum's
Gowers power is bounded by \((\sum_i B_i)^{2^s}\). -/
theorem gowers_power_sum_le {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    (s : ℕ) (hs : 1 ≤ s) (f : ι → G → ℝ) (B : ι → ℝ)
    (hB : ∀ i, 0 ≤ B i) (hf : ∀ i, gowersNormPow s (f i) ≤ B i ^ (2 ^ s)) :
    gowersNormPow s (fun x => ∑ i, f i x) ≤ (∑ i, B i) ^ (2 ^ s) := by
  classical
  let W := Fin s → Bool
  have hcard : Fintype.card W = 2 ^ s := by simp [W]
  have hexpand : gowersNormPow s (fun x => ∑ i, f i x) =
      ∑ r : W → ι, gowersInner s (fun ω => f (r ω)) := by
    unfold gowersNormPow gowersInner
    have h1 : ∀ x : G, ∀ H : Fin s → G,
        (∏ ω : Fin s → Bool, ∑ i : ι, f i (x + ∑ j, if ω j then H j else 0)) =
        ∑ r : W → ι, ∏ ω : Fin s → Bool, f (r ω) (x + ∑ j, if ω j then H j else 0) :=
      fun x H => Fintype.prod_sum (fun (ω : Fin s → Bool) (i : ι) =>
        f i (x + ∑ j, if ω j then H j else 0))
    simp_rw [h1]
    simp_rw [← Finset.mul_sum]
    congr 1
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    exact Finset.sum_comm
  rw [hexpand]
  calc
    _ ≤ ∑ r : W → ι, ∏ ω : W, B (r ω) := by
      refine Finset.sum_le_sum fun r _ => (le_abs_self _).trans ?_
      apply le_of_pow_le_pow_left₀ (by positivity : (2 : ℕ) ^ s ≠ 0)
        (Finset.prod_nonneg fun ω _ => hB (r ω))
      rw [← Finset.prod_pow]
      exact (gowers_cauchy_schwarz s hs _).trans
        (Finset.prod_le_prod₀ (fun ω _ => Char2Chowla.Part25d3.gowersNormPow_nonneg s hs _)
          (fun ω _ => hf (r ω)))
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : W) i => B i)]
      simp [hcard]

end Char2Chowla.Part26
