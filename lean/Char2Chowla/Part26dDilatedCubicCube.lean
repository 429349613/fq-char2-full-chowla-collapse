/- Copyright (c) 2026 nap. Released under the Apache 2.0 license. -/
import Char2Chowla.Part26bLiouvilleTransport
import Char2Chowla.Part24b2CFibreFactorization

/-! # The local Frobenius-norm cube with different square slopes -/

namespace Char2Chowla.Part26

open Polynomial
open Char2Chowla.Part24a1
open Char2Chowla.Part5 (muZMod2 split0 split1)
open Char2Chowla.Part24b2C (chiSingleHcan chiSingleHcan_periodic single_crt_split_of_sign
  oddInfSign evenInfSign muZMod2_frob_single_odd muZMod2_frob_single_even)
open scoped Classical

local notation "A₂" => (ZMod 2)[X]

noncomputable def normMulPair (c : A₂) : A₂ × A₂ →+ A₂ × A₂ where
  toFun x := (split0 c * x.1 + X * split1 c * x.2, split1 c * x.1 + split0 c * x.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, mul_add] <;> ring

theorem frobNormMap_normMulPair (c : A₂) (x : A₂ × A₂) :
    frobNormMap (normMulPair c x) = c * frobNormMap x := by
  change (split0 c * x.1 + X * split1 c * x.2) ^ 2 +
    X * (split1 c * x.1 + split0 c * x.2) ^ 2 = c * (x.1 ^ 2 + X * x.2 ^ 2)
  conv_rhs => rw [Char2Chowla.Part5.frobenius_split_exists c]
  rw [CharTwo.add_sq, CharTwo.add_sq]
  ring

private theorem deltaList_affine {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (l : G →+ H) (a : H) (ds : List G) (f : H → ℤ) (x : G) :
    deltaList ds (fun y => f (l y + a)) x = deltaList (ds.map l) f (l x + a) := by
  induction ds generalizing f with
  | nil => rfl
  | cons δ ds ih =>
    have h : deltaOne δ (fun y => f (l y + a)) = fun y => deltaOne (l δ) f (l y + a) := by
      funext y
      simp [deltaOne, map_add, add_right_comm]
    rw [deltaList_cons, h, ih, List.map_cons, deltaList_cons]

/-- Three shifts in the same Frobenius-norm kernel remove the phase of a
product of local factors, even when the factors have different dilations
and different vertical moduli. -/
theorem dilated_local_three_step_cube {ι : Type*} (S : Finset ι) (c a M : ι → A₂)
    {P : A₂} (hP : Irreducible P) (x δ₁ δ₂ δ₃ : A₂ × A₂)
    (h₁ : P ∣ frobNormMap δ₁) (h₂ : P ∣ frobNormMap δ₂) (h₃ : P ∣ frobNormMap δ₃) :
    deltaList [δ₁, δ₂, δ₃]
      (fun y => ∏ i ∈ S, chiMultiP (M i) {0} P (normMulPair (c i) y + splitPair (a i))) x =
        ∏ i ∈ S, if ¬ P ∣ c i * frobNormMap x + a i then 1 else 0 := by
  classical
  rw [deltaList_finset_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [deltaList_affine]
  have hpreserve (δ : A₂ × A₂) (hδ : P ∣ frobNormMap δ) :
      P ∣ frobNormMap (normMulPair (c i) δ) := by
    rw [frobNormMap_normMulPair]
    exact dvd_mul_of_dvd_right hδ _
  simp only [List.map_cons, List.map_nil]
  rw [lem_3step_cubic_annihilation_local_plain hP
    (hpreserve δ₁ h₁) (hpreserve δ₂ h₂) (hpreserve δ₃ h₃)]
  simp [frobNormMap_add, frobNormMap_normMulPair, frobNormMap_splitPair]

/-- The odd-degree Möbius factorization uses inner norm multiplication by
the square root of the original slope. -/
theorem dilated_mu_odd_factorization {m : ℕ} (hm : 1 ≤ m)
    (c u M : A₂) (x : A₂ × A₂) (hM : M.Monic) (hdM : M.natDegree = m)
    (hA : (c * frobNormMap x + u).natDegree ≤ m) :
    muZMod2 ((c * frobNormMap x + u) ^ 2 + X * M ^ 2) =
      oddInfSign m * chiSingleHcan M 0 (normMulPair c x + splitPair u) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart M),
          chiMultiP M {0} P (normMulPair c x + splitPair u) := by
  let y := normMulPair c x + splitPair u
  have hy : frobNormMap y + 0 = c * frobNormMap x + u := by
    simp [y, frobNormMap_add, frobNormMap_normMulPair, frobNormMap_splitPair]
  have h := single_crt_split_of_sign (u := 0) hM (by omega) y (oddInfSign m)
  rw [hy] at h
  exact h fun W hcop hW => muZMod2_frob_single_odd hm hA hM hdM hcop hW

/-- The even-degree factorization holds with the infinity-place degree
inequality applied to the dilated increment. -/
theorem dilated_mu_even_factorization {m : ℕ}
    (c A M : A₂) (x : A₂ × A₂) (hA : A.Monic) (hdA : A.natDegree = m)
    (hM : M.Monic) (hdM : 1 ≤ M.natDegree) (hdm : M.natDegree < m)
    (hdelta : m + (c * frobNormMap x).natDegree ≤ 2 * M.natDegree) :
    muZMod2 ((A + c * frobNormMap x) ^ 2 + X * M ^ 2) =
      evenInfSign A M * chiSingleHcan M 0 (normMulPair c x + splitPair A) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart M),
          chiMultiP M {0} P (normMulPair c x + splitPair A) := by
  let y := normMulPair c x + splitPair A
  have hy : frobNormMap y + 0 = A + c * frobNormMap x := by
    simp [y, frobNormMap_add, frobNormMap_normMulPair, frobNormMap_splitPair, add_comm]
  have h := single_crt_split_of_sign (u := 0) hM hdM y (evenInfSign A M)
  rw [hy] at h
  exact h fun W hcop hW => muZMod2_frob_single_even hA hdA hM hdM hdm hdelta hcop hW

/-- The repeated-prime phase stays periodic after the inner norm multiplication. -/
theorem dilated_periodic_factor {M R : A₂} (hR : Char2Chowla.Part17a.sqfullPart M ∣ R)
    (c u : A₂) (x δ : A₂ × A₂) (h₀ : R ∣ δ.1) (h₁ : R ∣ δ.2) :
    chiSingleHcan M 0 (normMulPair c (x + δ) + splitPair u) =
      chiSingleHcan M 0 (normMulPair c x + splitPair u) := by
  rw [map_add, add_right_comm (normMulPair c x)]
  apply chiSingleHcan_periodic hR
  · exact dvd_add (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _)
  · exact dvd_add (dvd_mul_of_dvd_right h₀ _) (dvd_mul_of_dvd_right h₁ _)

/-- Outside the lcm primes, vertical collisions after CRT are controlled by
the same shift differences as before CRT. -/
theorem crt_vertical_cross_identity {D d e c c' r h k a a' : A₂}
    (hd : D = d * c) (he : D = e * c')
    (ha : r + h = d ^ 2 * a) (ha' : r + k = e ^ 2 * a') :
    (d * e) * (c' * split1 a + c * split1 a') = D * (split1 h + split1 k) := by
  have split_mul (u v : A₂) : split1 (u ^ 2 * v) = u * split1 v := by
    have h := (split_square_affine u v 0).2
    have h0 : split1 (0 : A₂) = 0 := by
      have hz := splitPair_frobNormMap (0 : A₂ × A₂)
      rw [frobNormMap_zero] at hz
      exact congrArg Prod.snd hz
    simpa [h0] using h
  have split_add (u v : A₂) : split1 (u + v) = split1 u + split1 v :=
    congrArg Prod.snd (splitPair_add u v)
  have hb : d * split1 a = split1 r + split1 h := by
    rw [← split_mul, ← ha, split_add]
  have hb' : e * split1 a' = split1 r + split1 k := by
    rw [← split_mul, ← ha', split_add]
  calc
    _ = (e * c') * (d * split1 a) + (d * c) * (e * split1 a') := by ring
    _ = D * ((split1 r + split1 h) + (split1 r + split1 k)) := by
      rw [← hd, ← he, hb, hb']
      ring
    _ = _ := by
      have hz : (split1 r + split1 h) + (split1 r + split1 k) =
          (split1 r + split1 r) + (split1 h + split1 k) := by abel
      rw [hz, CharTwo.add_self_eq_zero, zero_add]

/-- CRT changes the vertical collision primes only at primes of the lcm. -/
theorem dvd_vertical_shift_difference_of_dilated_collision
    {P D d e c c' r h k a a' B : A₂} (hP : Prime P) (hPD : ¬ P ∣ D)
    (hd : D = d * c) (he : D = e * c') (ha : r + h = d ^ 2 * a)
    (ha' : r + k = e ^ 2 * a')
    (h₀ : P ∣ c * B + split1 a) (h₁ : P ∣ c' * B + split1 a') :
    P ∣ split1 h + split1 k := by
  have hdvd := dvd_add (dvd_mul_of_dvd_right h₀ c') (dvd_mul_of_dvd_right h₁ c)
  have heq : c' * (c * B + split1 a) + c * (c' * B + split1 a') =
      c' * split1 a + c * split1 a' := by
    calc
      _ = (c' * c * B + c' * c * B) + (c' * split1 a + c * split1 a') := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, zero_add]
  rw [heq] at hdvd
  have hprod := dvd_mul_of_dvd_right hdvd (d * e)
  rw [crt_vertical_cross_identity hd he ha ha'] at hprod
  exact (hP.dvd_mul.mp hprod).resolve_left hPD

end Char2Chowla.Part26
