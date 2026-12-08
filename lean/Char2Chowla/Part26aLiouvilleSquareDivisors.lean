/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part4FullSpaceL1
import Char2Chowla.Part5Char2PolyBridge

/-! # The Liouville function and the Frobenius square part -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part5 (muZMod2 split0 split1)

local notation "A₂" => (ZMod 2)[X]

private theorem scalar_eq_one : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide

theorem monic_of_ne_zero {F : A₂} (hF : F ≠ 0) : F.Monic :=
  scalar_eq_one F.leadingCoeff (leadingCoeff_ne_zero.mpr hF)

private theorem unit_eq_one {F : A₂} (hF : IsUnit F) : F = 1 := by
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hF
  simp [scalar_eq_one c hc.ne_zero]

/-- The sign of the number of prime factors counted with multiplicity. -/
noncomputable def lambdaZMod2 (F : A₂) : ℤ :=
  if F = 0 then 0 else (-1) ^ (UniqueFactorizationMonoid.factors F).card

@[simp] theorem lambda_zero : lambdaZMod2 0 = 0 := by simp [lambdaZMod2]

theorem lambda_mul (F G : A₂) : lambdaZMod2 (F * G) = lambdaZMod2 F * lambdaZMod2 G := by
  by_cases hF : F = 0
  · simp [hF]
  by_cases hG : G = 0
  · simp [hG]
  have h := Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_mul hF hG)
  simp only [lambdaZMod2, mul_ne_zero hF hG, hF, hG, ite_false]
  rw [h, Multiset.card_add, pow_add]

theorem abs_lambda_of_ne_zero {F : A₂} (hF : F ≠ 0) : |lambdaZMod2 F| = 1 := by
  simp [lambdaZMod2, hF, abs_pow]

theorem abs_lambda_le_one (F : A₂) : |lambdaZMod2 F| ≤ 1 := by
  by_cases hF : F = 0
  · simp [hF]
  · rw [abs_lambda_of_ne_zero hF]

theorem lambda_mul_sq {D : A₂} (hD : D ≠ 0) (F : A₂) :
    lambdaZMod2 (D ^ 2 * F) = lambdaZMod2 F := by
  rw [lambda_mul, pow_two D, lambda_mul, ← pow_two (lambdaZMod2 D),
    ← sq_abs (lambdaZMod2 D), abs_lambda_of_ne_zero hD]
  simp

theorem lambda_eq_mu_of_squarefree {F : A₂} (hF : Squarefree F) :
    lambdaZMod2 F = muZMod2 F := by
  rw [lambdaZMod2, ite_eq_right hF.ne_zero, Char2Chowla.Part5.mu_eq_pow_factors _ hF]

/-- Monic square root of the largest square dividing a nonzero polynomial. -/
noncomputable def frobeniusSquareRoot (F : A₂) : A₂ :=
  EuclideanDomain.gcd (split0 F) (split1 F)

theorem frobeniusSquareRoot_ne_zero {F : A₂} (hF : F ≠ 0) :
    frobeniusSquareRoot F ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := EuclideanDomain.gcd_eq_zero_iff.mp h
  exact hF (by simpa [h0, h1] using Char2Chowla.Part5.frobenius_split_exists F)

theorem square_dvd_iff_dvd_frobeniusSquareRoot (D F : A₂) :
    D ^ 2 ∣ F ↔ D ∣ frobeniusSquareRoot F := by
  constructor
  · rintro ⟨Q, hQ⟩
    have h : (split0 F) ^ 2 + X * (split1 F) ^ 2 =
        (D * split0 Q) ^ 2 + X * (D * split1 Q) ^ 2 := by
      calc
        _ = F := (Char2Chowla.Part5.frobenius_split_exists F).symm
        _ = D ^ 2 * Q := hQ
        _ = D ^ 2 * ((split0 Q) ^ 2 + X * (split1 Q) ^ 2) :=
          congrArg (D ^ 2 * ·) (Char2Chowla.Part5.frobenius_split_exists Q)
        _ = _ := by ring
    obtain ⟨ha, hb⟩ := Char2Chowla.Part5.frobenius_split_unique (F := F) h
    exact EuclideanDomain.dvd_gcd ⟨_, ha⟩ ⟨_, hb⟩
  · intro h
    obtain ⟨a, ha⟩ := h.trans (EuclideanDomain.gcd_dvd_left (split0 F) (split1 F))
    obtain ⟨b, hb⟩ := h.trans (EuclideanDomain.gcd_dvd_right (split0 F) (split1 F))
    refine ⟨a ^ 2 + X * b ^ 2, ?_⟩
    calc
      F = (split0 F) ^ 2 + X * (split1 F) ^ 2 := Char2Chowla.Part5.frobenius_split_exists F
      _ = _ := by rw [ha, hb]; ring

theorem exists_frobenius_square_part {F : A₂} (hF : F ≠ 0) :
    ∃ a b : A₂, split0 F = frobeniusSquareRoot F * a ∧
      split1 F = frobeniusSquareRoot F * b ∧ IsCoprime a b ∧
      F = frobeniusSquareRoot F ^ 2 * (a ^ 2 + X * b ^ 2) := by
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left (split0 F) (split1 F)
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right (split0 F) (split1 F)
  change split0 F = frobeniusSquareRoot F * a at ha
  change split1 F = frobeniusSquareRoot F * b at hb
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · let u := EuclideanDomain.gcdA (split0 F) (split1 F)
    let v := EuclideanDomain.gcdB (split0 F) (split1 F)
    refine ⟨u, v, mul_left_cancel₀ (frobeniusSquareRoot_ne_zero hF) ?_⟩
    calc
      frobeniusSquareRoot F * (u * a + v * b) = split0 F * u + split1 F * v := by
        rw [ha, hb]
        ring
      _ = frobeniusSquareRoot F := (EuclideanDomain.gcd_eq_gcd_ab _ _).symm
      _ = frobeniusSquareRoot F * 1 := (mul_one _).symm
  · calc
      F = (split0 F) ^ 2 + X * (split1 F) ^ 2 := Char2Chowla.Part5.frobenius_split_exists F
      _ = _ := by rw [ha, hb]; ring

theorem squarefree_frobenius_quotient {F : A₂} (hF : F ≠ 0) :
    Squarefree (F /ₘ frobeniusSquareRoot F ^ 2) := by
  obtain ⟨a, b, _, _, hab, hf⟩ := exists_frobenius_square_part hF
  have hquot : F /ₘ frobeniusSquareRoot F ^ 2 = a ^ 2 + X * b ^ 2 := by
    exact (congrArg (· /ₘ frobeniusSquareRoot F ^ 2) hf).trans
      (mul_divByMonic_cancel_left _ ((monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF)).pow 2))
  rw [hquot]
  exact (Char2Chowla.Part4.char2_frobenius_split_squarefree_iff_isCoprime a b).mpr hab

theorem lambda_eq_mu_frobenius_quotient {F : A₂} (hF : F ≠ 0) :
    lambdaZMod2 F = muZMod2 (F /ₘ frobeniusSquareRoot F ^ 2) := by
  obtain ⟨a, b, _, _, hab, hf⟩ := exists_frobenius_square_part hF
  have hquot : F /ₘ frobeniusSquareRoot F ^ 2 = a ^ 2 + X * b ^ 2 := by
    exact (congrArg (· /ₘ frobeniusSquareRoot F ^ 2) hf).trans
      (mul_divByMonic_cancel_left _ ((monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF)).pow 2))
  rw [hquot, ← lambda_eq_mu_of_squarefree
    ((Char2Chowla.Part4.char2_frobenius_split_squarefree_iff_isCoprime a b).mpr hab)]
  conv_lhs => rw [hf]
  exact lambda_mul_sq (frobeniusSquareRoot_ne_zero hF) _

/-- All monic square divisors of a nonzero polynomial, represented by their roots. -/
noncomputable def squareDivisorRoots (F : A₂) : Finset A₂ := by
  classical
  exact ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (F.natDegree / 2 + 1))).image
    Subtype.val).filter (fun D => D.Monic ∧ D ^ 2 ∣ F)

theorem mem_squareDivisorRoots {F D : A₂} (hF : F ≠ 0) :
    D ∈ squareDivisorRoots F ↔ D.Monic ∧ D ^ 2 ∣ F := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have hdeg := natDegree_le_of_dvd h.2 hF
  rw [natDegree_pow] at hdeg
  have hD : D ∈ Polynomial.degreeLT (ZMod 2) (F.natDegree / 2 + 1) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree h.1.ne_zero]
    exact_mod_cast (show D.natDegree < F.natDegree / 2 + 1 by omega)
  exact Finset.mem_image.mpr ⟨⟨D, hD⟩, Finset.mem_univ _, rfl⟩

theorem squarefree_square_divisor_quotient_eq {F D : A₂} (hF : F ≠ 0)
    (hD : D.Monic) (hdiv : D ^ 2 ∣ F) (hs : Squarefree (F /ₘ D ^ 2)) :
    D = frobeniusSquareRoot F := by
  obtain ⟨K, hK⟩ := (square_dvd_iff_dvd_frobeniusSquareRoot D F).mp hdiv
  obtain ⟨a, b, _, _, _, heq⟩ := exists_frobenius_square_part hF
  have hmul : F = D ^ 2 * (K ^ 2 * (a ^ 2 + X * b ^ 2)) := by
    calc
      F = frobeniusSquareRoot F ^ 2 * (a ^ 2 + X * b ^ 2) := heq
      _ = _ := by rw [hK]; ring
  have hquot : F /ₘ D ^ 2 = K ^ 2 * (a ^ 2 + X * b ^ 2) := by
    rw [hmul, mul_divByMonic_cancel_left _ (hD.pow 2)]
  have hunit : IsUnit K := hs K ⟨_, by rw [hquot, pow_two]⟩
  have h1 : K = 1 := unit_eq_one hunit
  simp [hK, h1]

/-- Square-divisor convolution, with precisely one squarefree quotient. -/
theorem lambda_eq_sum_mu_squareDivisors {F : A₂} (hF : F ≠ 0) :
    lambdaZMod2 F = ∑ D ∈ squareDivisorRoots F, muZMod2 (F /ₘ D ^ 2) := by
  classical
  have hDmem := (mem_squareDivisorRoots hF).mpr
    ⟨monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF),
      (square_dvd_iff_dvd_frobeniusSquareRoot _ _).mpr dvd_rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hDmem]
  · exact lambda_eq_mu_frobenius_quotient hF
  · intro D hmem hne
    obtain ⟨hDm, hdiv⟩ := (mem_squareDivisorRoots hF).mp hmem
    exact Char2Chowla.Part5.mu_of_not_squarefree _ (fun hs =>
      hne (squarefree_square_divisor_quotient_eq hF hDm hdiv hs))

/-- Cutting off the square-divisor sum either keeps the Liouville sign or gives
zero, according to whether the entire Frobenius square root was retained. -/
theorem sum_mu_squareDivisors_cutoff {F : A₂} (hF : F ≠ 0) (R : ℕ) :
    (∑ D ∈ (squareDivisorRoots F).filter (fun D => D.natDegree ≤ R),
      muZMod2 (F /ₘ D ^ 2)) =
      if (frobeniusSquareRoot F).natDegree ≤ R then lambdaZMod2 F else 0 := by
  classical
  by_cases hR : (frobeniusSquareRoot F).natDegree ≤ R
  · rw [ite_eq_left hR]
    have hmem := (mem_squareDivisorRoots hF).mpr
      ⟨monic_of_ne_zero (frobeniusSquareRoot_ne_zero hF),
        (square_dvd_iff_dvd_frobeniusSquareRoot _ _).mpr dvd_rfl⟩
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_filter.mpr ⟨hmem, hR⟩)]
    · exact (lambda_eq_mu_frobenius_quotient hF).symm
    · intro D hD hne
      obtain ⟨hm, hd⟩ := (mem_squareDivisorRoots hF).mp (Finset.mem_filter.mp hD).1
      exact Char2Chowla.Part5.mu_of_not_squarefree _ (fun hs =>
        hne (squarefree_square_divisor_quotient_eq hF hm hd hs))
  · rw [ite_eq_right hR]
    refine Finset.sum_eq_zero fun D hD => Char2Chowla.Part5.mu_of_not_squarefree _ ?_
    intro hs
    obtain ⟨hm, hd⟩ := (mem_squareDivisorRoots hF).mp (Finset.mem_filter.mp hD).1
    have heq := squarefree_square_divisor_quotient_eq hF hm hd hs
    exact hR (heq ▸ (Finset.mem_filter.mp hD).2)

end Char2Chowla.Part26
