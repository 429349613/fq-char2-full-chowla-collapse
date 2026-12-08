/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26bLiouvilleTransport
import Char2Chowla.Part16EndToEndFullSpaceChowla

/-! # Exact division on the two free coordinates of a Frobenius box -/

namespace Char2Chowla.Part26

open Polynomial

local notation "A₂" => (ZMod 2)[X]
private noncomputable abbrev CoeffBox (n : ℕ) := Polynomial.degreeLT (ZMod 2) n

private theorem degree_affine_mul_lt {D r q : A₂} (hD : D.Monic)
    (hr : r.degree < D.degree) {H : ℕ} (hDH : D.natDegree ≤ H) :
    (D * q + r).degree < H ↔ q.degree < (H - D.natDegree : ℕ) := by
  by_cases hq : q = 0
  · subst q
    have hrH : r.degree < H := by
      rw [degree_eq_natDegree hD.ne_zero] at hr
      exact hr.trans_le (by exact_mod_cast hDH)
    simp [hrH]
  have hlt : r.degree < (D * q).degree := by
    rw [degree_mul, degree_eq_natDegree hq]
    exact hr.trans_le (le_add_of_nonneg_right (by exact_mod_cast Nat.zero_le q.natDegree))
  rw [degree_add_eq_left_of_degree_lt hlt, degree_eq_natDegree (mul_ne_zero hD.ne_zero hq),
    natDegree_mul hD.ne_zero hq, degree_eq_natDegree hq]
  constructor
  · intro h
    have hn : D.natDegree + q.natDegree < H := by exact_mod_cast h
    exact_mod_cast (show q.natDegree < H - D.natDegree by omega)
  · intro h
    have hn : q.natDegree < H - D.natDegree := by exact_mod_cast h
    exact_mod_cast (show D.natDegree + q.natDegree < H by omega)

/-- Each residue class modulo D in a degree cutoff has a full quotient box
of dimension H - deg D, including when that dimension is zero. -/
noncomputable def degreeLTClassEquiv {D r : A₂} (hD : D.Monic)
    (hr : r.degree < D.degree) {H : ℕ} (hDH : D.natDegree ≤ H) :
    CoeffBox (H - D.natDegree) ≃ {F : CoeffBox H // F.1 %ₘ D = r} where
  toFun q :=
    ⟨⟨D * q.1 + r, Polynomial.mem_degreeLT.mpr
      ((degree_affine_mul_lt hD hr hDH).mpr (Polynomial.mem_degreeLT.mp q.2))⟩,
      (div_modByMonic_unique q.1 r hD ⟨add_comm _ _, hr⟩).2⟩
  invFun F := by
    have heq : D * (F.1.1 /ₘ D) + r = F.1.1 := by
      calc
        _ = F.1.1 %ₘ D + D * (F.1.1 /ₘ D) := by rw [F.2, add_comm]
        _ = _ := modByMonic_add_div _ _
    refine ⟨F.1.1 /ₘ D, Polynomial.mem_degreeLT.mpr ?_⟩
    apply (degree_affine_mul_lt hD hr hDH).mp
    rw [heq]
    exact Polynomial.mem_degreeLT.mp F.1.2
  left_inv q := Subtype.ext (div_modByMonic_unique q.1 r hD ⟨add_comm _ _, hr⟩).1
  right_inv F := by
    apply Subtype.ext
    apply Subtype.ext
    change D * (F.1.1 /ₘ D) + r = F.1.1
    exact (calc
      _ = F.1.1 %ₘ D + D * (F.1.1 /ₘ D) := by rw [F.2, add_comm]
      _ = _ := modByMonic_add_div _ _)

/-- Exact density of the pair of residue constraints for a square divisor on
an anisotropic Frobenius box, when D fits in both free coordinates. -/
theorem card_frobenius_box_square_class {D r₀ r₁ : A₂} (hD : D.Monic)
    (hr₀ : r₀.degree < D.degree) (hr₁ : r₁.degree < D.degree)
    {H₀ H₁ : ℕ} (h₀ : D.natDegree ≤ H₀) (h₁ : D.natDegree ≤ H₁) :
    Nat.card ({F : CoeffBox H₀ // F.1 %ₘ D = r₀} × {F : CoeffBox H₁ // F.1 %ₘ D = r₁}) =
      2 ^ (H₀ + H₁ - 2 * D.natDegree) := by
  have e := (degreeLTClassEquiv hD hr₀ h₀).prodCongr (degreeLTClassEquiv hD hr₁ h₁)
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Char2Chowla.Part16.card_degreeLT_zmod2, Char2Chowla.Part16.card_degreeLT_zmod2, ← pow_add]
  congr 1
  omega

end Char2Chowla.Part26
