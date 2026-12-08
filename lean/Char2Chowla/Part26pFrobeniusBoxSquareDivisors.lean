/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26iFrobeniusBoxTransport

/-! # Square divisors on Frobenius boxes

Structural core for the Frobenius-box restriction `D² ∣ F` used by the
short-interval and anisotropic box estimates: a square divisor of a Frobenius
form `u² + X v²` is exactly a common divisor of the two coordinates, and the
coordinate constraint has exact density `2^{-deg D}` in every degree cutoff.
These are the reindexing identities; they do not by themselves give a
quantitative Liouville bound on a box. -/

namespace Char2Chowla.Part26

open Polynomial Finset
open Char2Chowla.Part5 (split0 split1 frobenius_split_exists frobenius_split_unique)
open scoped Classical

local notation "A₂" => (ZMod 2)[X]

/-- A square divisor of a Frobenius form splits into both coordinates. -/
theorem square_dvd_frobenius_form_iff (D u v : A₂) :
    D ^ 2 ∣ u ^ 2 + X * v ^ 2 ↔ D ∣ u ∧ D ∣ v := by
  constructor
  · rintro ⟨w, hw⟩
    have hw2 : D ^ 2 * w = D ^ 2 * (split0 w ^ 2 + X * split1 w ^ 2) :=
      congrArg (D ^ 2 * ·) (frobenius_split_exists w)
    have hw' : u ^ 2 + X * v ^ 2 = (D * split0 w) ^ 2 + X * (D * split1 w) ^ 2 := by
      calc u ^ 2 + X * v ^ 2 = D ^ 2 * w := hw
        _ = D ^ 2 * (split0 w ^ 2 + X * split1 w ^ 2) := hw2
        _ = (D * split0 w) ^ 2 + X * (D * split1 w) ^ 2 := by ring
    obtain ⟨hu, hv⟩ := frobenius_split_unique (F := u ^ 2 + X * v ^ 2) hw'
    exact ⟨⟨split0 w, hu⟩, ⟨split1 w, hv⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a ^ 2 + X * b ^ 2, by ring⟩

/-- A square divisor of a polynomial is exactly a common divisor of its two
Frobenius coordinates. -/
theorem square_dvd_iff_dvd_splits (D F : A₂) :
    D ^ 2 ∣ F ↔ D ∣ split0 F ∧ D ∣ split1 F := by
  conv_lhs => rw [frobenius_split_exists F]
  exact square_dvd_frobenius_form_iff D (split0 F) (split1 F)

/-- Exact density of the multiples of `D` in a degree cutoff. -/
theorem card_degreeLT_dvd {D : A₂} (hD : D.Monic) {H : ℕ} (hDH : D.natDegree ≤ H) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) H)).filter
      (fun u : Polynomial.degreeLT (ZMod 2) H => D ∣ u.1)).card =
      2 ^ (H - D.natDegree) := by
  have hcard : (Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (H - D.natDegree))).card =
      2 ^ (H - D.natDegree) := by
    rw [Finset.card_univ, Char2Chowla.Part16.card_degreeLT_zmod2]
  rw [← hcard]
  refine Finset.card_bij
    (fun (u : Polynomial.degreeLT (ZMod 2) H) hu =>
      (⟨u.1 /ₘ D, ?_⟩ : Polynomial.degreeLT (ZMod 2) (H - D.natDegree))) ?_ ?_ ?_
  · have h : D ∣ u.1 := (Finset.mem_filter.mp hu).2
    rw [Polynomial.mem_degreeLT]
    by_cases hH0 : u.1 = 0
    · rw [hH0, Polynomial.zero_divByMonic, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hlt : u.1.natDegree < H := by
        have h1 := Polynomial.mem_degreeLT.mp u.2
        rw [Polynomial.degree_eq_natDegree hH0] at h1
        exact WithBot.coe_lt_coe.mp h1
      have hq0 : u.1 /ₘ D ≠ 0 := by
        intro hq
        have hd := Polynomial.modByMonic_add_div u.1 D
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd hD).mpr h, zero_add, hq, mul_zero] at hd
        exact hH0 hd.symm
      have hdeg : (u.1 /ₘ D).natDegree < H - D.natDegree := by
        rw [Polynomial.natDegree_divByMonic u.1 hD]
        have hle := Polynomial.natDegree_le_of_dvd h hH0
        omega
      rw [Polynomial.degree_eq_natDegree hq0]
      exact WithBot.coe_lt_coe.mpr hdeg
  · intro u _
    exact Finset.mem_univ _
  · intro u₁ hu₁ u₂ hu₂ h
    have h1 : D ∣ u₁.1 := (Finset.mem_filter.mp hu₁).2
    have h2 : D ∣ u₂.1 := (Finset.mem_filter.mp hu₂).2
    have h' : u₁.1 /ₘ D = u₂.1 /ₘ D := congrArg Subtype.val h
    have d1 := Polynomial.modByMonic_add_div u₁.1 D
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hD).mpr h1, zero_add] at d1
    have d2 := Polynomial.modByMonic_add_div u₂.1 D
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd hD).mpr h2, zero_add] at d2
    exact Subtype.ext (by rw [← d1, ← d2, h'])
  · intro w _
    refine ⟨⟨D * w.1, ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_mul_right D w.1⟩,
      Subtype.ext (Polynomial.mul_divByMonic_cancel_left w.1 hD)⟩
    rw [Polynomial.mem_degreeLT]
    by_cases hw0 : w.1 = 0
    · rw [hw0, mul_zero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · have hlt : w.1.natDegree < H - D.natDegree := by
        have h1 := Polynomial.mem_degreeLT.mp w.2
        rw [Polynomial.degree_eq_natDegree hw0] at h1
        exact WithBot.coe_lt_coe.mp h1
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hD.ne_zero hw0),
        Polynomial.natDegree_mul hD.ne_zero hw0]
      have hdeg : D.natDegree + w.1.natDegree < H := by
        have hle : D.natDegree + w.1.natDegree < D.natDegree + (H - D.natDegree) :=
          Nat.add_lt_add_left hlt D.natDegree
        rw [Nat.add_sub_of_le hDH] at hle
        exact hle
      exact WithBot.coe_lt_coe.mpr hdeg

/-- **Exact density of the square-divisor constraint on a Frobenius box.**
Among the pairs `(u, v)` with `deg u < H₀`, `deg v < H₁`, the Frobenius forms
`u² + X v²` divisible by `D²` have density `2^{-2 deg D}`. -/
theorem card_frobenius_box_square_dvd {D : A₂} (hD : D.Monic) {H₀ H₁ : ℕ}
    (h₀ : D.natDegree ≤ H₀) (h₁ : D.natDegree ≤ H₁) :
    ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) H₀ × Polynomial.degreeLT (ZMod 2) H₁)).filter
      (fun p : Polynomial.degreeLT (ZMod 2) H₀ × Polynomial.degreeLT (ZMod 2) H₁ =>
        D ^ 2 ∣ p.1.1 ^ 2 + X * p.2.1 ^ 2)).card =
      2 ^ (H₀ + H₁ - 2 * D.natDegree) := by
  have hfeq : ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) H₀ × Polynomial.degreeLT (ZMod 2) H₁)).filter
      (fun p : Polynomial.degreeLT (ZMod 2) H₀ × Polynomial.degreeLT (ZMod 2) H₁ =>
        D ^ 2 ∣ p.1.1 ^ 2 + X * p.2.1 ^ 2)) =
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) H₀)).filter
        (fun u : Polynomial.degreeLT (ZMod 2) H₀ => D ∣ u.1)) ×ˢ
      ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) H₁)).filter
        (fun v : Polynomial.degreeLT (ZMod 2) H₁ => D ∣ v.1)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    exact square_dvd_frobenius_form_iff D p.1.1 p.2.1
  have hsub : (H₀ - D.natDegree) + (H₁ - D.natDegree) = H₀ + H₁ - 2 * D.natDegree := by
    have e0 : H₀ - D.natDegree + D.natDegree = H₀ := Nat.sub_add_cancel h₀
    have e1 : H₁ - D.natDegree + D.natDegree = H₁ := Nat.sub_add_cancel h₁
    have e2 : (H₀ - D.natDegree) + (H₁ - D.natDegree) + 2 * D.natDegree = H₀ + H₁ := by
      calc (H₀ - D.natDegree) + (H₁ - D.natDegree) + 2 * D.natDegree
          = ((H₀ - D.natDegree) + D.natDegree) + ((H₁ - D.natDegree) + D.natDegree) := by ring
        _ = H₀ + H₁ := by rw [e0, e1]
    calc (H₀ - D.natDegree) + (H₁ - D.natDegree)
        = ((H₀ - D.natDegree) + (H₁ - D.natDegree) + 2 * D.natDegree) - 2 * D.natDegree :=
          (Nat.add_sub_cancel _ _).symm
      _ = H₀ + H₁ - 2 * D.natDegree := by rw [e2]
  rw [hfeq, Finset.card_product, card_degreeLT_dvd hD h₀, card_degreeLT_dvd hD h₁, ← pow_add, hsub]

end Char2Chowla.Part26
