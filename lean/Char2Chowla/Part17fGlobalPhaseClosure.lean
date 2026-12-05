import Char2Chowla.Part2DoubleFrobenius
import Char2Chowla.Part4FullSpaceL1
import Char2Chowla.Part5Char2PolyBridge
import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part12DoubleFrobeniusAndCRTPlancherel
import Char2Chowla.Part15aMod8HenselAndInfCancel
import Char2Chowla.Part15bFinitePlaceEulerCollapse
import Char2Chowla.Part15cEulerFactorBridge
import Char2Chowla.Part16EndToEndFullSpaceChowla
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase
import Char2Chowla.Part17cDoubleFrobeniusGlobalBridge
import Char2Chowla.Part17dRegionIIIRegionIVAndFullSpaceUnconditional

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 17f: Global Double-Frobenius Closure (Wave 98-A)

This module closes the three remaining Fruit 1 Double-Frobenius targets over `(ZMod 2)[X]`.

1. `phiP_eq_localPhiSimple`: the local CRT piece `Part17c.phiP F₁ F₀ W P` at a simple prime
   `P ∥ F₁` equals the pure-cube local phase `Part17c.localPhiSimple`.
2. `finTrace_eq_phiDF` and `muZMod2_prod_eq_phiDF`: `Part15b.finTrace F₁ R V q` is
   `Part17c.phiDF F₁ F₀ W` for `F₀ = R + F₁ q` and `W = V + F₁ q V²`, and consequently
   `μ(F₀² + X F₁²) · μ(F₀² + X F₁² + h₀²) = signZ2 (phiDF F₁ F₀ W + phiDF F₁ (F₀ + h₀) Wh)`.
3. `exists_double_frob_crt_factorization`: the unconditional proof of
   `Part17d.DoubleFrobCRTFactorizationProp`.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Char2Chowla.Part17f

open Polynomial Finset

/-! ## 0. Elementary helpers -/

theorem two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero ((ZMod 2)[X]) 2

/-- If `B` is coprime to `A` and divides `A * C`, then it divides `C`. -/
theorem dvd_of_isCoprime_dvd_mul {A B C : (ZMod 2)[X]} (h : IsCoprime A B)
    (hd : B ∣ A * C) : B ∣ C := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨k, hk⟩ := hd
  refine ⟨u * k + v * C, ?_⟩
  calc C = C * (u * A + v * B) := by rw [huv, mul_one]
    _ = u * (A * C) + v * B * C := by ring
    _ = u * (B * k) + v * B * C := by rw [hk]
    _ = B * (u * k + v * C) := by ring

/-- The key degree-shift identity: `resInf (M · N') (M²) = resInf N' M` for monic `M`. -/
theorem resInf_mul_of_dvd {M : (ZMod 2)[X]} (hM : M.Monic) (h1 : 1 ≤ M.natDegree)
    (N' : (ZMod 2)[X]) :
    Char2Chowla.Part11.resInf (M * N') (M ^ 2) = Char2Chowla.Part11.resInf N' M := by
  have hQd : (N' %ₘ M).natDegree < M.natDegree :=
    Polynomial.natDegree_modByMonic_lt N' hM
      (Char2Chowla.Part11.ne_one_of_one_le_natDegree h1)
  have hM2m : (M ^ 2).Monic := hM.pow 2
  have hM2d : (M ^ 2).natDegree = 2 * M.natDegree := hM.natDegree_pow 2
  have hdvd : M ^ 2 ∣ (M * N') - M * (N' %ₘ M) := by
    refine ⟨N' /ₘ M, ?_⟩
    have hsplit : N' %ₘ M + M * (N' /ₘ M) = N' := modByMonic_add_div N' M
    have hsub : N' - N' %ₘ M = M * (N' /ₘ M) := by linear_combination -hsplit
    calc M * N' - M * (N' %ₘ M) = M * (N' - N' %ₘ M) := by ring
      _ = M * (M * (N' /ₘ M)) := by rw [hsub]
      _ = M ^ 2 * (N' /ₘ M) := by ring
  have hres : Char2Chowla.Part11.resInf (M * N') (M ^ 2) =
      Char2Chowla.Part11.resInf (M * (N' %ₘ M)) (M ^ 2) :=
    Char2Chowla.Part17b.resInf_eq_of_dvd_sub hM2m (by omega) hdvd
  have hMQd : (M * (N' %ₘ M)).natDegree < (M ^ 2).natDegree := by
    rw [hM2d]
    calc (M * (N' %ₘ M)).natDegree ≤ M.natDegree + (N' %ₘ M).natDegree := natDegree_mul_le
      _ < M.natDegree + M.natDegree := by omega
      _ = 2 * M.natDegree := by ring
  rw [hres, Char2Chowla.Part11.resInf_eq_coeff (by omega),
    Char2Chowla.Part11.modByMonic_eq_self_of_natDegree_lt hM2m hMQd,
    Char2Chowla.Part11.resInf_eq_coeff h1]
  have hidx : (M ^ 2).natDegree - 1 = M.natDegree + (M.natDegree - 1) := by omega
  have hcm : (M * (N' %ₘ M)).coeff (M.natDegree + (M.natDegree - 1)) =
      M.coeff M.natDegree * (N' %ₘ M).coeff (M.natDegree - 1) :=
    Char2Chowla.Part11.coeff_mul_of_le M (N' %ₘ M) le_rfl (by omega)
  rw [hidx, hcm, hM.coeff_natDegree, one_mul]

theorem two_mul_eq_zero (p : (ZMod 2)[X]) : 2 * p = 0 := by
  rw [two_eq_zero_poly, zero_mul]

theorem sq_add_three {R : Type*} [CommRing R] [CharP R 2] (a b c : R) :
    (a + b + c) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [CharTwo.add_sq, CharTwo.add_sq]

/-! ## 1. `finTrace = phiDF` -/

/-- With `W := V + F₁ q V²`, the pair `(F₀, W) = (R + F₁ q, W)` is again a `F₁²`-inverse
pair. -/
theorem sq_dvd_mul_W_sub_one {F₁ R V q : (ZMod 2)[X]} (hV : F₁ ^ 2 ∣ R * V - 1) :
    F₁ ^ 2 ∣ (R + F₁ * q) * (V + F₁ * q * V ^ 2) - 1 := by
  obtain ⟨c, hc⟩ := hV
  refine ⟨c * (1 + F₁ * q * V) + q ^ 2 * V ^ 2, ?_⟩
  calc (R + F₁ * q) * (V + F₁ * q * V ^ 2) - 1
      = (R * V - 1) * (1 + F₁ * q * V) + F₁ ^ 2 * q ^ 2 * V ^ 2 := by
        linear_combination two_mul_eq_zero (F₁ * q * V)
    _ = F₁ ^ 2 * (c * (1 + F₁ * q * V)) + F₁ ^ 2 * q ^ 2 * V ^ 2 := by rw [hc]; ring
    _ = F₁ ^ 2 * (c * (1 + F₁ * q * V) + q ^ 2 * V ^ 2) := by ring

/-- **The finite-place Euler trace is the global Double-Frobenius phase.**  For `F₀ = R + F₁ q`
and `W = V + F₁ q V²`, `Part15b.finTrace F₁ R V q = Part17c.phiDF F₁ F₀ W`. -/
theorem finTrace_eq_phiDF {F₁ R V q : (ZMod 2)[X]} (hF₁ : F₁.Monic)
    (hd1 : 1 ≤ F₁.natDegree) (hV : F₁ ^ 2 ∣ R * V - 1) :
    Char2Chowla.Part15b.finTrace F₁ R V q =
      Char2Chowla.Part17c.phiDF F₁ (R + F₁ * q) (V + F₁ * q * V ^ 2) := by
  set F₀ := R + F₁ * q
  set W := V + F₁ * q * V ^ 2
  set B := Char2Chowla.Part5.split1 F₀
  set D := Char2Chowla.Part5.split1 F₁
  set dR := Polynomial.derivative R
  set dF := Polynomial.derivative F₁
  set dq := Polynomial.derivative q
  have hB2 : B ^ 2 = dR + dF * q + F₁ * dq := by
    have hsp : F₀ = (Char2Chowla.Part5.split0 F₀) ^ 2 + Polynomial.X * B ^ 2 :=
      Char2Chowla.Part5.frobenius_split_exists F₀
    have h2 : Polynomial.derivative F₀ = B ^ 2 := by
      rw [hsp]
      exact Char2Chowla.Part2.double_frobenius_derivative _ _
    have h3 : Polynomial.derivative F₀ = dR + dF * q + F₁ * dq := by
      change Polynomial.derivative (R + F₁ * q) = dR + dF * q + F₁ * dq
      rw [derivative_add, derivative_mul]
      ring
    rw [← h2, h3]
  have hD2 : D ^ 2 = dF := by
    have hsp : F₁ = (Char2Chowla.Part5.split0 F₁) ^ 2 + Polynomial.X * D ^ 2 :=
      Char2Chowla.Part5.frobenius_split_exists F₁
    have h2 : Polynomial.derivative F₁ = D ^ 2 := by
      rw [hsp]
      exact Char2Chowla.Part2.double_frobenius_derivative _ _
    exact h2.symm
  set B2 := dR + dF * q + F₁ * dq
  set S := B2 ^ 2 + Polynomial.X * dF ^ 2
  set Sfin := dR ^ 2 + Polynomial.X * dF ^ 2 + dF ^ 2 * q ^ 2
  set Gq := R * dR + R * dF * q + F₁ * (R * dq + dR * q + dF * q ^ 2 + Polynomial.X * dF)
  set C := Polynomial.X ^ 2 * S * dF * V ^ 2
  have hS' : B ^ 4 + Polynomial.X * D ^ 4 = S := by
    have e1 : B ^ 4 = B2 ^ 2 := by rw [show B ^ 4 = (B ^ 2) ^ 2 by ring, hB2]
    have e2 : D ^ 4 = dF ^ 2 := by rw [show D ^ 4 = (D ^ 2) ^ 2 by ring, hD2]
    rw [e1, e2]
  have hS : Sfin = S + F₁ ^ 2 * dq ^ 2 := by
    dsimp only [Sfin, S, B2]
    rw [sq_add_three, mul_pow, mul_pow]
    linear_combination -(two_mul_eq_zero (F₁ ^ 2 * dq ^ 2))
  have hG : Gq = F₀ * B2 + Polynomial.X * F₁ * dF + F₁ ^ 2 * q * dq := by
    dsimp only [Gq, F₀, B2]
    linear_combination -(two_mul_eq_zero (F₁ ^ 2 * q * dq))
  have hW2 : W ^ 2 - V ^ 2 = F₁ ^ 2 * q ^ 2 * V ^ 4 := by
    dsimp only [W]
    linear_combination two_mul_eq_zero (F₁ * q * V ^ 3)
  have hB2W : B2 * W - (dR + dF * q) * V =
      F₁ * ((dR + dF * q) * q * V ^ 2 + dq * V + F₁ * dq * q * V ^ 2) := by
    dsimp only [B2, W]
    ring
  -- the first (modulus `F₁²`) correction
  have hdvd1 : F₁ ^ 2 ∣ (Polynomial.X * V ^ 2 * Sfin * Gq) -
      (Polynomial.X * B2 * S * W + F₁ * C) := by
    have hfac : (Polynomial.X * V ^ 2 * Sfin * Gq) -
        (Polynomial.X * B2 * S * W + F₁ * C) =
        Polynomial.X * (V ^ 2 * (Sfin * Gq - S * (F₀ * B2 + Polynomial.X * F₁ * dF)) +
          S * B2 * (V ^ 2 * F₀ - W)) := by
      dsimp only [C, F₀, W, S, B2, Sfin, Gq]
      ring
    obtain ⟨k₁, hk₁⟩ : F₁ ^ 2 ∣ Sfin * Gq - S * (F₀ * B2 + Polynomial.X * F₁ * dF) := by
      refine ⟨dq ^ 2 * (F₀ * B2 + Polynomial.X * F₁ * dF) + (S + F₁ ^ 2 * dq ^ 2) * q * dq, ?_⟩
      rw [hS, hG]
      dsimp only [F₀, B2, S, Sfin, Gq]
      ring
    obtain ⟨c, hc⟩ := hV
    have hk₂ : V ^ 2 * F₀ - W = F₁ ^ 2 * (V * c) := by
      dsimp only [F₀, W]
      calc V ^ 2 * (R + F₁ * q) - (V + F₁ * q * V ^ 2) = V * (R * V - 1) := by ring
        _ = V * (F₁ ^ 2 * c) := by rw [← hc]
        _ = F₁ ^ 2 * (V * c) := by ring
    rw [hfac]
    refine ⟨Polynomial.X * (V ^ 2 * k₁ + S * B2 * V * c), ?_⟩
    rw [hk₁, hk₂]
    ring
  -- the second (modulus `F₁`) correction
  have hdvd2 : F₁ ∣ (Polynomial.X ^ 2 * dF * S * W ^ 2 + Polynomial.X * dF * B2 * W) -
      (dF * Polynomial.X * (dR + dF * q) * V + C) := by
    have hfac2 : (Polynomial.X ^ 2 * dF * S * W ^ 2 + Polynomial.X * dF * B2 * W) -
        (dF * Polynomial.X * (dR + dF * q) * V + C) =
        Polynomial.X ^ 2 * dF * S * (W ^ 2 - V ^ 2) +
          Polynomial.X * dF * (B2 * W - (dR + dF * q) * V) := by
      dsimp only [C]
      ring
    rw [hfac2, hW2, hB2W]
    refine ⟨Polynomial.X ^ 2 * dF * S * F₁ * q ^ 2 * V ^ 4 +
      Polynomial.X * dF * ((dR + dF * q) * q * V ^ 2 + dq * V + F₁ * dq * q * V ^ 2), ?_⟩
    ring
  have hfin : Char2Chowla.Part15b.finTrace F₁ R V q =
      Char2Chowla.Part11.resInf (Polynomial.X * V ^ 2 * Sfin * Gq) (F₁ ^ 2) +
        Char2Chowla.Part11.resInf (dF * Polynomial.X * (dR + dF * q) * V) F₁ := rfl
  have hphi : Char2Chowla.Part17c.phiDF F₁ F₀ W =
      Char2Chowla.Part11.resInf (Polynomial.X * B2 * S * W) (F₁ ^ 2) +
        Char2Chowla.Part11.resInf
          (Polynomial.X ^ 2 * dF * S * W ^ 2 + Polynomial.X * dF * B2 * W) F₁ := by
    unfold Char2Chowla.Part17c.phiDF
    dsimp only
    rw [hS', hB2, hD2]
  have hM2m : (F₁ ^ 2).Monic := hF₁.pow 2
  have hM2d : 1 ≤ (F₁ ^ 2).natDegree := by rw [hF₁.natDegree_pow]; omega
  have e1 : Char2Chowla.Part11.resInf (Polynomial.X * V ^ 2 * Sfin * Gq) (F₁ ^ 2) =
      Char2Chowla.Part11.resInf (Polynomial.X * B2 * S * W) (F₁ ^ 2) +
        Char2Chowla.Part11.resInf C F₁ := by
    rw [Char2Chowla.Part17b.resInf_eq_of_dvd_sub hM2m hM2d hdvd1,
      Char2Chowla.Part11.resInf_add]
    congr 1
    exact resInf_mul_of_dvd hF₁ hd1 C
  have e2 : Char2Chowla.Part11.resInf
      (Polynomial.X ^ 2 * dF * S * W ^ 2 + Polynomial.X * dF * B2 * W) F₁ =
      Char2Chowla.Part11.resInf (dF * Polynomial.X * (dR + dF * q) * V) F₁ +
        Char2Chowla.Part11.resInf C F₁ := by
    rw [Char2Chowla.Part17b.resInf_eq_of_dvd_sub hF₁ hd1 hdvd2,
      Char2Chowla.Part11.resInf_add]
  rw [hfin, hphi, e1, e2]
  ring

/-! ## 2. The local phase `phiP` is the pure-cube local phase -/

/-- The derivative of the first Double-Frobenius numerator. -/
theorem derivative_numDF1 (F₁ F₀ W : (ZMod 2)[X]) :
    Polynomial.derivative (Char2Chowla.Part17c.numDF1 F₁ F₀ W) =
      (Char2Chowla.Part5.split1 F₀) ^ 6 * W +
        Polynomial.X * (Char2Chowla.Part5.split1 F₀) ^ 2 *
          ((Char2Chowla.Part5.split1 F₀) ^ 4 +
            Polynomial.X * (Char2Chowla.Part5.split1 F₁) ^ 4) *
          Polynomial.derivative W := by
  set B := Char2Chowla.Part5.split1 F₀
  set D1 := Char2Chowla.Part5.split1 F₁
  have hderA : Polynomial.derivative
      (Polynomial.X * B ^ 2 * (B ^ 4 + Polynomial.X * D1 ^ 4)) = B ^ 6 := by
    have e1 : Polynomial.derivative (Polynomial.X * B ^ 2) = B ^ 2 := by
      rw [derivative_mul, derivative_X, one_mul, Char2Chowla.Part2.char2_deriv_sq,
        mul_zero, add_zero]
    have e2 : Polynomial.derivative (B ^ 4 + Polynomial.X * D1 ^ 4) = D1 ^ 4 := by
      rw [derivative_add, derivative_mul, derivative_X, one_mul,
        show B ^ 4 = (B ^ 2) ^ 2 by ring, Char2Chowla.Part2.char2_deriv_sq,
        show D1 ^ 4 = (D1 ^ 2) ^ 2 by ring, Char2Chowla.Part2.char2_deriv_sq,
        mul_zero, zero_add, add_zero]
    calc Polynomial.derivative (Polynomial.X * B ^ 2 * (B ^ 4 + Polynomial.X * D1 ^ 4))
        = Polynomial.derivative (Polynomial.X * B ^ 2) * (B ^ 4 + Polynomial.X * D1 ^ 4) +
            (Polynomial.X * B ^ 2) * Polynomial.derivative (B ^ 4 + Polynomial.X * D1 ^ 4) :=
          derivative_mul
      _ = B ^ 2 * (B ^ 4 + Polynomial.X * D1 ^ 4) + (Polynomial.X * B ^ 2) * D1 ^ 4 := by
          rw [e1, e2]
      _ = B ^ 6 + (Polynomial.X * B ^ 2 * D1 ^ 4 + Polynomial.X * B ^ 2 * D1 ^ 4) := by ring
      _ = B ^ 6 := by rw [CharTwo.add_self_eq_zero, add_zero]
  unfold Char2Chowla.Part17c.numDF1
  rw [derivative_mul, hderA]

/-- **Target 1.**  At a simple prime `P ∥ F₁`, the local CRT piece of the global Double-Frobenius
phase is the pure-cube local phase. -/
theorem phiP_eq_localPhiSimple {F₁ F₀ W P : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree)
    (hPsq : P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁))
    (hP : P.Monic) (hIrr : Irreducible P)
    (hcop : IsCoprime F₀ F₁) (hW : F₁ ^ 2 ∣ F₀ * W - 1)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    Char2Chowla.Part17c.phiP F₁ F₀ W P =
      Char2Chowla.Part17c.localPhiSimple P F₁ (Char2Chowla.Part5.split0 F₀)
        (Char2Chowla.Part5.split1 F₀) hP := by
  have _ := hcop
  have _ := hd1
  have hPmem : P ∈ Char2Chowla.Part17a.irredSupp F₁ :=
    (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPsq).1
  have hm1 : Char2Chowla.Part17a.mult F₁ P = 1 :=
    (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPsq).2
  have hPrime : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
  have hdegP : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  have hP1 : P ∣ F₁ :=
    (Char2Chowla.Part17a.dvd_iff_mult_pos hPrime hF₁).mpr (by omega)
  have hP2 : ¬ (P ^ 2 ∣ F₁) := by
    intro h
    have := (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPrime hF₁ 2).mp h
    omega
  set c₁ := Char2Chowla.Part17c.crtCof1 F₁ P
  set c₂ := Char2Chowla.Part17c.crtCof2 F₁ P
  have hcf1 : Char2Chowla.Part17c.crtFactor1 F₁ P = P ^ 2 :=
    Char2Chowla.Part17c.crtFactor1_sqfree hPsq
  have hcf2 : Char2Chowla.Part17c.crtFactor2 F₁ P = P :=
    Char2Chowla.Part17c.crtFactor2_sqfree hPsq
  -- the cofactor `Q`
  set Q := F₁ /ₘ P
  have hF₁Q : F₁ = P * Q := by
    have hmod : F₁ %ₘ P = 0 := (modByMonic_eq_zero_iff_dvd hP).mpr hP1
    have hsplit : F₁ %ₘ P + P * (F₁ /ₘ P) = F₁ := modByMonic_add_div F₁ P
    rw [hmod, zero_add] at hsplit
    exact hsplit.symm
  have hnPQ : ¬ (P ∣ Q) := by
    rintro ⟨t, ht⟩
    exact hP2 ⟨t, by rw [hF₁Q, ht]; ring⟩
  have hprod2 : (∏ j ∈ (Char2Chowla.Part17a.irredSupp F₁).erase P,
      Char2Chowla.Part17c.crtFactor2 F₁ j) = Q := by
    have hmul := (Finset.mul_prod_erase (Char2Chowla.Part17a.irredSupp F₁)
      (Char2Chowla.Part17c.crtFactor2 F₁) hPmem).symm
    rw [Char2Chowla.Part17c.prod_crtFactor2 F₁ hF₁, hcf2] at hmul
    exact mul_left_cancel₀ hP.ne_zero (hmul.symm.trans hF₁Q)
  have hprod1 : (∏ j ∈ (Char2Chowla.Part17a.irredSupp F₁).erase P,
      Char2Chowla.Part17c.crtFactor1 F₁ j) = Q ^ 2 := by
    have hsq : ∀ j, Char2Chowla.Part17c.crtFactor1 F₁ j =
        (Char2Chowla.Part17c.crtFactor2 F₁ j) ^ 2 := by
      intro j
      unfold Char2Chowla.Part17c.crtFactor1 Char2Chowla.Part17c.crtFactor2
      rw [mul_comm 2, pow_mul]
    rw [Finset.prod_congr rfl (fun j _ => hsq j), Finset.prod_pow, hprod2]
  have hcof1 : P ^ 2 ∣ c₁ * Q ^ 2 - 1 := by
    have hmod := Char2Chowla.Part17c.crtCof1_modByMonic hPmem
    rw [hcf1, hprod1] at hmod
    refine ⟨(c₁ * Q ^ 2) /ₘ P ^ 2, ?_⟩
    have hsplit : (c₁ * Q ^ 2) %ₘ P ^ 2 + P ^ 2 * ((c₁ * Q ^ 2) /ₘ P ^ 2) = c₁ * Q ^ 2 :=
      modByMonic_add_div _ _
    rw [hmod] at hsplit
    linear_combination -hsplit
  have hcof2 : P ∣ c₂ * Q - 1 := by
    have hmod := Char2Chowla.Part17c.crtCof2_modByMonic hPmem
    rw [hcf2, hprod2] at hmod
    refine ⟨(c₂ * Q) /ₘ P, ?_⟩
    have hsplit : (c₂ * Q) %ₘ P + P * ((c₂ * Q) /ₘ P) = c₂ * Q := modByMonic_add_div _ _
    rw [hmod] at hsplit
    linear_combination -hsplit
  -- `P ∣ derivative c₁`
  have hdc₁ : P ∣ Polynomial.derivative c₁ := by
    obtain ⟨k, hk⟩ := hcof1
    have hk' : c₁ * Q ^ 2 = 1 + P ^ 2 * k := by linear_combination hk
    have hder : Polynomial.derivative c₁ * Q ^ 2 = P ^ 2 * Polynomial.derivative k := by
      have h := congrArg Polynomial.derivative hk'
      rw [derivative_mul, Char2Chowla.Part2.char2_deriv_sq, mul_zero, add_zero,
        derivative_add, derivative_one, zero_add, derivative_mul,
        Char2Chowla.Part2.char2_deriv_sq, zero_mul, zero_add] at h
      exact h
    have hdvd : P ∣ Polynomial.derivative c₁ * Q ^ 2 :=
      ⟨P * Polynomial.derivative k, by rw [hder]; ring⟩
    rcases hPrime.dvd_or_dvd hdvd with h1 | h2
    · exact h1
    · rcases hPrime.dvd_or_dvd (by rw [sq] at h2; exact h2) with h3 | h3
      · exact absurd h3 hnPQ
      · exact absurd h3 hnPQ
  -- the Bezout cofactor `U₀` of `derivative P`
  have hdP0 : Polynomial.derivative P ≠ 0 := by
    intro h0
    have hB : (Char2Chowla.Part5.split1 P) ^ 2 = 0 := by
      have h1' : Polynomial.derivative P = (Char2Chowla.Part5.split1 P) ^ 2 := by
        have he := congrArg Polynomial.derivative
          (Char2Chowla.Part5.frobenius_split_exists P)
        rw [he, Char2Chowla.Part2.double_frobenius_derivative]
      rw [← h1', h0]
    have hB0 : Char2Chowla.Part5.split1 P = 0 := sq_eq_zero_iff.mp hB
    have hP2' : P = (Char2Chowla.Part5.split0 P) ^ 2 := by
      have he := Char2Chowla.Part5.frobenius_split_exists P
      rw [hB0, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at he
      exact he
    have hfac : P = Char2Chowla.Part5.split0 P * Char2Chowla.Part5.split0 P :=
      hP2'.trans (sq (Char2Chowla.Part5.split0 P))
    have hunit : IsUnit (Char2Chowla.Part5.split0 P) :=
      (hIrr.isUnit_or_isUnit hfac).elim id id
    have hunitP : IsUnit P := Eq.mp (congrArg IsUnit hfac.symm) (hunit.mul hunit)
    exact hIrr.not_isUnit hunitP
  have hDdeg : (Polynomial.derivative P).natDegree < P.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  have hP1sq : P ∣ F₁ ^ 2 := by rw [sq]; exact dvd_mul_of_dvd_left hP1 F₁
  have hcof1' : P ∣ c₁ * Q ^ 2 - 1 :=
    dvd_trans (by rw [sq]; exact dvd_mul_right P P) hcof1
  -- residues in `AdjoinRoot P`
  set A := Char2Chowla.Part5.split0 F₀
  set B := Char2Chowla.Part5.split1 F₀
  set D1 := Char2Chowla.Part5.split1 F₁
  set a := AdjoinRoot.mk P A
  set b := AdjoinRoot.mk P B
  set d := Char2Chowla.Part17b.dLocal P F₁
  set σ := Char2Chowla.Part17b.sigmaRoot P
  set t := AdjoinRoot.mk P Polynomial.X
  set Dm := AdjoinRoot.mk P (Polynomial.derivative P)
  set w := AdjoinRoot.mk P W
  set wd := AdjoinRoot.mk P (Polynomial.derivative W)
  set u := a + σ ^ 2 * b
  have hD : Dm ≠ 0 := AdjoinRoot.mk_ne_zero_of_natDegree_lt hP hdP0 hDdeg
  have hd : d ≠ 0 := Char2Chowla.Part17b.dLocal_ne_zero P F₁ hP1 hP2
  have ht : t = σ ^ 4 := (Char2Chowla.Part17b.sigmaRoot_pow_four P).symm
  -- `d ^ 2 = Dm · mk P Q`
  have hd2 : d ^ 2 = Dm * AdjoinRoot.mk P Q := by
    have hsp : F₁ = (Char2Chowla.Part5.split0 F₁) ^ 2 + Polynomial.X * D1 ^ 2 :=
      Char2Chowla.Part5.frobenius_split_exists F₁
    have hderF : Polynomial.derivative F₁ = D1 ^ 2 := by
      rw [hsp]; exact Char2Chowla.Part2.double_frobenius_derivative _ _
    calc d ^ 2 = AdjoinRoot.mk P (D1 ^ 2) := by
          dsimp only [d, Char2Chowla.Part17b.dLocal]; rw [map_pow]
      _ = AdjoinRoot.mk P (Polynomial.derivative F₁) := by rw [← hderF]
      _ = AdjoinRoot.mk P (Polynomial.derivative (P * Q)) := by rw [← hF₁Q]
      _ = Dm * AdjoinRoot.mk P Q := by
          rw [derivative_mul, map_add, map_mul, map_mul]
          have hmkP : AdjoinRoot.mk P P = 0 := AdjoinRoot.mk_eq_zero.mpr ⟨1, by ring⟩
          rw [hmkP, zero_mul, add_zero]
  have hQ2c₁ : AdjoinRoot.mk P c₁ * (AdjoinRoot.mk P Q) ^ 2 = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr hcof1'
    rw [map_sub, map_mul, map_pow, map_one, sub_eq_zero] at h
    exact h
  have hQc₂ : AdjoinRoot.mk P Q * AdjoinRoot.mk P c₂ = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr hcof2
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h
    rw [mul_comm]
    exact h
  have hc₁rel : d ^ 4 * AdjoinRoot.mk P c₁ = Dm ^ 2 := by
    calc d ^ 4 * AdjoinRoot.mk P c₁
        = (Dm * AdjoinRoot.mk P Q) ^ 2 * AdjoinRoot.mk P c₁ := by rw [← hd2]; ring
      _ = Dm ^ 2 * (AdjoinRoot.mk P c₁ * (AdjoinRoot.mk P Q) ^ 2) := by ring
      _ = Dm ^ 2 := by rw [hQ2c₁, mul_one]
  have hc₂rel : d ^ 2 * AdjoinRoot.mk P c₂ = Dm := by
    calc d ^ 2 * AdjoinRoot.mk P c₂
        = Dm * (AdjoinRoot.mk P Q * AdjoinRoot.mk P c₂) := by rw [hd2]; ring
      _ = Dm := by rw [hQc₂, mul_one]
  have hc₁div : AdjoinRoot.mk P c₁ / Dm ^ 2 = (d ^ 4)⁻¹ := by
    have h1 : AdjoinRoot.mk P c₁ = (d ^ 4)⁻¹ * Dm ^ 2 := by
      calc AdjoinRoot.mk P c₁ = (d ^ 4)⁻¹ * (d ^ 4 * AdjoinRoot.mk P c₁) := by
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hd), one_mul]
        _ = (d ^ 4)⁻¹ * Dm ^ 2 := by rw [hc₁rel]
    rw [h1, mul_div_cancel_right₀ _ (pow_ne_zero 2 hD)]
  have hc₂div : AdjoinRoot.mk P c₂ / Dm = (d ^ 2)⁻¹ := by
    have h1 : AdjoinRoot.mk P c₂ = (d ^ 2)⁻¹ * Dm := by
      calc AdjoinRoot.mk P c₂ = (d ^ 2)⁻¹ * (d ^ 2 * AdjoinRoot.mk P c₂) := by
            rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hd), one_mul]
        _ = (d ^ 2)⁻¹ * Dm := by rw [hc₂rel]
    rw [h1, mul_div_cancel_right₀ _ hD]
  -- `u ^ 2 = mk P F₀`, `u ^ 2 * w = 1`, `wd = b ^ 2 * w ^ 2`
  have hF₀split : F₀ = A ^ 2 + Polynomial.X * B ^ 2 :=
    Char2Chowla.Part5.frobenius_split_exists F₀
  have hu2 : u ^ 2 = AdjoinRoot.mk P F₀ := by
    rw [hF₀split, map_add, map_pow, map_mul, map_pow]
    calc u ^ 2 = a ^ 2 + σ ^ 4 * b ^ 2 := by
          dsimp only [u]
          rw [CharTwo.add_sq, mul_pow, ← pow_mul, show 2 * 2 = 4 by ring]
      _ = a ^ 2 + t * b ^ 2 := by rw [← ht]
  have hPw : P ∣ F₀ * W - 1 := dvd_trans hP1sq hW
  have hu2w : u ^ 2 * w = 1 := by
    have h := AdjoinRoot.mk_eq_zero.mpr hPw
    rw [map_sub, map_mul, map_one, sub_eq_zero] at h
    rw [hu2]; exact h
  have hu : u ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0), zero_mul] at hu2w
    exact zero_ne_one hu2w
  have hw : w = (u ^ 2)⁻¹ := by
    calc w = (u ^ 2)⁻¹ * (u ^ 2 * w) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hu), one_mul]
      _ = (u ^ 2)⁻¹ := by rw [hu2w, mul_one]
  have hwd : wd = b ^ 2 * w ^ 2 := by
    obtain ⟨k, hk⟩ := hW
    have hk' : F₀ * W = 1 + F₁ ^ 2 * k := by linear_combination hk
    have hder := congrArg Polynomial.derivative hk'
    rw [derivative_mul, derivative_add, derivative_one, zero_add, derivative_mul,
      Char2Chowla.Part2.char2_deriv_sq, zero_mul, zero_add] at hder
    have hmk : AdjoinRoot.mk P (Polynomial.derivative F₀) * w +
        AdjoinRoot.mk P F₀ * wd = 0 := by
      have h := congrArg (AdjoinRoot.mk P) hder
      rw [map_add, map_mul, map_mul] at h
      have h0 : AdjoinRoot.mk P (F₁ ^ 2 * Polynomial.derivative k) = 0 := by
        rw [map_mul, map_pow]
        have hmkF : AdjoinRoot.mk P F₁ = 0 := AdjoinRoot.mk_eq_zero.mpr hP1
        rw [hmkF, zero_pow (by decide : 2 ≠ 0), zero_mul]
      rw [h0] at h
      exact h
    have hderF₀ : Polynomial.derivative F₀ = B ^ 2 := by
      rw [hF₀split]; exact Char2Chowla.Part2.double_frobenius_derivative _ _
    rw [hderF₀, map_pow, ← hu2] at hmk
    have hmk' : u ^ 2 * wd = b ^ 2 * w :=
      ((Char2Chowla.Part17b.add_eq_zero_iff_eq (b ^ 2 * w) (u ^ 2 * wd)).mp hmk).symm
    calc wd = (u ^ 2 * w) * wd := by rw [hu2w, one_mul]
      _ = w * (u ^ 2 * wd) := by ring
      _ = w * (b ^ 2 * w) := by rw [hmk']
      _ = b ^ 2 * w ^ 2 := by ring
  -- the numerators in `E`
  have hnum1 : AdjoinRoot.mk P (Polynomial.derivative (Char2Chowla.Part17c.numDF1 F₁ F₀ W)) =
      b ^ 6 * w + t * b ^ 2 * (b ^ 4 + t * d ^ 4) * wd := by
    rw [derivative_numDF1]
    simp only [map_add, map_mul, map_pow]
    rfl
  have hnum2 : AdjoinRoot.mk P (Char2Chowla.Part17c.numDF2 F₁ F₀ W) =
      t ^ 2 * d ^ 2 * (b ^ 4 + t * d ^ 4) * w ^ 2 + t * d ^ 2 * b ^ 2 * w := by
    unfold Char2Chowla.Part17c.numDF2
    simp only [map_add, map_mul, map_pow]
    rfl
  -- assemble the trace expression
  set L := (b ^ 6 * w + t * b ^ 2 * (b ^ 4 + t * d ^ 4) * wd) * (d ^ 4)⁻¹ +
    (t ^ 2 * d ^ 2 * (b ^ 4 + t * d ^ 4) * w ^ 2 + t * d ^ 2 * b ^ 2 * w) * (d ^ 2)⁻¹
  have hphiP : Char2Chowla.Part17c.phiP F₁ F₀ W P =
      Char2Chowla.Part17b.trE P hP L := by
    have hsplit : Char2Chowla.Part17c.phiP F₁ F₀ W P =
        Char2Chowla.Part11.resInf (Char2Chowla.Part17c.numDF1 F₁ F₀ W * c₁) (P ^ 2) +
          Char2Chowla.Part11.resInf (Char2Chowla.Part17c.numDF2 F₁ F₀ W * c₂) P := by
      unfold Char2Chowla.Part17c.phiP
      rw [hcf1, hcf2]
    have e1 : Char2Chowla.Part11.resInf (Char2Chowla.Part17c.numDF1 F₁ F₀ W * c₁) (P ^ 2) =
        Char2Chowla.Part17b.trE P hP
          (AdjoinRoot.mk P (Polynomial.derivative
            (Char2Chowla.Part17c.numDF1 F₁ F₀ W * c₁)) / Dm ^ 2) :=
      Char2Chowla.Part17c.resInf_sq_eq_trE hP hdegP hD _
    have e2 : Char2Chowla.Part11.resInf (Char2Chowla.Part17c.numDF2 F₁ F₀ W * c₂) P =
        Char2Chowla.Part17b.trE P hP
          (AdjoinRoot.mk P (Char2Chowla.Part17c.numDF2 F₁ F₀ W * c₂) / Dm) :=
      Char2Chowla.Part17c.resInf_eq_trE hP hdegP hD _
    have hmk1 : AdjoinRoot.mk P (Polynomial.derivative
        (Char2Chowla.Part17c.numDF1 F₁ F₀ W * c₁)) =
        AdjoinRoot.mk P (Polynomial.derivative (Char2Chowla.Part17c.numDF1 F₁ F₀ W)) *
          AdjoinRoot.mk P c₁ := by
      rw [derivative_mul, map_add, map_mul, map_mul]
      have h0 : AdjoinRoot.mk P (Polynomial.derivative c₁) = 0 :=
        AdjoinRoot.mk_eq_zero.mpr hdc₁
      rw [h0, mul_zero, add_zero]
    have hmk2 : AdjoinRoot.mk P (Char2Chowla.Part17c.numDF2 F₁ F₀ W * c₂) =
        AdjoinRoot.mk P (Char2Chowla.Part17c.numDF2 F₁ F₀ W) * AdjoinRoot.mk P c₂ := by
      rw [map_mul]
    rw [hsplit, e1, e2, hmk1, hmk2, hnum1, hnum2, ← map_add]
    rw [mul_div_assoc, mul_div_assoc, hc₁div, hc₂div]
  -- the square identity
  set S := b ^ 3 / (d ^ 2 * u) + σ ^ 2 * b / u +
    (σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) / (d ^ 2 * u ^ 2)
  have hK : u ^ 4 * d ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hu) (pow_ne_zero 4 hd)
  have hL2 : L * (u ^ 4 * d ^ 4) =
      b ^ 6 * u ^ 2 + t * b ^ 4 * (b ^ 4 + t * d ^ 4) +
        t ^ 2 * d ^ 4 * (b ^ 4 + t * d ^ 4) + t * b ^ 2 * u ^ 2 * d ^ 4 := by
    have hd4 : (d ^ 4)⁻¹ * d ^ 4 = 1 := inv_mul_cancel₀ (pow_ne_zero 4 hd)
    have hd2' : (d ^ 2)⁻¹ * d ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hd)
    have hu1 : (u ^ 2)⁻¹ * u ^ 4 = u ^ 2 := by
      calc (u ^ 2)⁻¹ * u ^ 4 = (u ^ 2)⁻¹ * (u ^ 2 * u ^ 2) := by ring
        _ = ((u ^ 2)⁻¹ * u ^ 2) * u ^ 2 := by ring
        _ = u ^ 2 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hu), one_mul]
    have hu2' : ((u ^ 2)⁻¹) ^ 2 * u ^ 4 = 1 := by
      calc ((u ^ 2)⁻¹) ^ 2 * u ^ 4
          = ((u ^ 2)⁻¹ * u ^ 2) * ((u ^ 2)⁻¹ * u ^ 2) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ (pow_ne_zero 2 hu), mul_one]
    calc L * (u ^ 4 * d ^ 4)
        = ((b ^ 6 * w + t * b ^ 2 * (b ^ 4 + t * d ^ 4) * wd) * (d ^ 4)⁻¹ +
            (t ^ 2 * d ^ 2 * (b ^ 4 + t * d ^ 4) * w ^ 2 + t * d ^ 2 * b ^ 2 * w) *
              (d ^ 2)⁻¹) * (u ^ 4 * d ^ 4) := rfl
      _ = (b ^ 6 * w + t * b ^ 2 * (b ^ 4 + t * d ^ 4) * wd) *
            (u ^ 4 * ((d ^ 4)⁻¹ * d ^ 4)) +
          (t ^ 2 * d ^ 2 * (b ^ 4 + t * d ^ 4) * w ^ 2 + t * d ^ 2 * b ^ 2 * w) *
            (u ^ 4 * d ^ 2 * ((d ^ 2)⁻¹ * d ^ 2)) := by ring
      _ = (b ^ 6 * w + t * b ^ 2 * (b ^ 4 + t * d ^ 4) * wd) * u ^ 4 +
          (t ^ 2 * d ^ 2 * (b ^ 4 + t * d ^ 4) * w ^ 2 + t * d ^ 2 * b ^ 2 * w) *
            u ^ 4 * d ^ 2 := by rw [hd4, hd2']; ring
      _ = (b ^ 6 * (u ^ 2)⁻¹ + t * b ^ 2 * (b ^ 4 + t * d ^ 4) * (b ^ 2 * ((u ^ 2)⁻¹) ^ 2)) *
            u ^ 4 +
          (t ^ 2 * d ^ 2 * (b ^ 4 + t * d ^ 4) * ((u ^ 2)⁻¹) ^ 2 +
            t * d ^ 2 * b ^ 2 * (u ^ 2)⁻¹) * u ^ 4 * d ^ 2 := by rw [hwd, hw]
      _ = b ^ 6 * ((u ^ 2)⁻¹ * u ^ 4) +
            t * b ^ 4 * (b ^ 4 + t * d ^ 4) * (((u ^ 2)⁻¹) ^ 2 * u ^ 4) +
          t ^ 2 * d ^ 2 * (b ^ 4 + t * d ^ 4) * (((u ^ 2)⁻¹) ^ 2 * u ^ 4) * d ^ 2 +
            t * d ^ 2 * b ^ 2 * ((u ^ 2)⁻¹ * u ^ 4) * d ^ 2 := by ring
      _ = b ^ 6 * u ^ 2 + t * b ^ 4 * (b ^ 4 + t * d ^ 4) +
            t ^ 2 * d ^ 4 * (b ^ 4 + t * d ^ 4) + t * b ^ 2 * u ^ 2 * d ^ 4 := by
          simp only [hu1, hu2', mul_one]
          ring
  have hSK : S ^ 2 * (u ^ 4 * d ^ 4) =
      b ^ 6 * u ^ 2 + σ ^ 4 * b ^ 2 * u ^ 2 * d ^ 4 + σ ^ 4 * b ^ 8 + σ ^ 12 * d ^ 8 := by
    have hS2 : S ^ 2 = (b ^ 3 / (d ^ 2 * u)) ^ 2 + (σ ^ 2 * b / u) ^ 2 +
        ((σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) / (d ^ 2 * u ^ 2)) ^ 2 := sq_add_three _ _ _
    have hd2u : d ^ 2 * u ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd) hu
    have hd2u2 : d ^ 2 * u ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hu)
    set z := (d ^ 2 * u)⁻¹
    set z1 := u⁻¹
    set z2 := (d ^ 2 * u ^ 2)⁻¹
    have hz : z * (d ^ 2 * u) = 1 := inv_mul_cancel₀ hd2u
    have hz1 : z1 * u = 1 := inv_mul_cancel₀ hu
    have hz2 : z2 * (d ^ 2 * u ^ 2) = 1 := inv_mul_cancel₀ hd2u2
    have hX : (b ^ 3 / (d ^ 2 * u)) ^ 2 * (u ^ 4 * d ^ 4) = b ^ 6 * u ^ 2 := by
      calc (b ^ 3 / (d ^ 2 * u)) ^ 2 * (u ^ 4 * d ^ 4)
          = (b ^ 3 * z) ^ 2 * (u ^ 4 * d ^ 4) := by rw [div_eq_mul_inv]
        _ = b ^ 6 * (z * (d ^ 2 * u)) * (z * (d ^ 2 * u)) * u ^ 2 := by ring
        _ = b ^ 6 * u ^ 2 := by rw [hz, mul_one, mul_one]
    have hY : (σ ^ 2 * b / u) ^ 2 * (u ^ 4 * d ^ 4) = σ ^ 4 * b ^ 2 * u ^ 2 * d ^ 4 := by
      calc (σ ^ 2 * b / u) ^ 2 * (u ^ 4 * d ^ 4)
          = (σ ^ 2 * b * z1) ^ 2 * (u ^ 4 * d ^ 4) := by rw [div_eq_mul_inv]
        _ = σ ^ 4 * b ^ 2 * (z1 * u) * (z1 * u) * u ^ 2 * d ^ 4 := by ring
        _ = σ ^ 4 * b ^ 2 * u ^ 2 * d ^ 4 := by rw [hz1, mul_one, mul_one]
    have hZ : ((σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) / (d ^ 2 * u ^ 2)) ^ 2 * (u ^ 4 * d ^ 4) =
        σ ^ 4 * b ^ 8 + σ ^ 12 * d ^ 8 := by
      calc ((σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) / (d ^ 2 * u ^ 2)) ^ 2 * (u ^ 4 * d ^ 4)
          = ((σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) * z2) ^ 2 * (u ^ 4 * d ^ 4) := by
              rw [div_eq_mul_inv]
        _ = (σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) ^ 2 *
              (z2 * (d ^ 2 * u ^ 2)) * (z2 * (d ^ 2 * u ^ 2)) := by ring
        _ = (σ ^ 2 * b ^ 4 + σ ^ 6 * d ^ 4) ^ 2 := by rw [hz2, mul_one, mul_one]
        _ = (σ ^ 2 * b ^ 4) ^ 2 + (σ ^ 6 * d ^ 4) ^ 2 := CharTwo.add_sq _ _
        _ = σ ^ 4 * b ^ 8 + σ ^ 12 * d ^ 8 := by ring
    rw [hS2, add_mul, add_mul, hX, hY, hZ]
    ring
  have hLK : L * (u ^ 4 * d ^ 4) = S ^ 2 * (u ^ 4 * d ^ 4) := by
    rw [hL2, hSK, ht]
    have h2 : (2 : AdjoinRoot P) = 0 := by exact_mod_cast CharP.cast_eq_zero (AdjoinRoot P) 2
    have h2c : 2 * (σ ^ 8 * b ^ 4 * d ^ 4) = 0 := by rw [h2, zero_mul]
    linear_combination h2c
  have hLS : L = S ^ 2 := mul_right_cancel₀ hK hLK
  -- finish
  have hcube := Char2Chowla.Part17b.double_frob_simple_prime_pure_cube hP hIrr hP1 hP2 A B hu
  rw [hphiP, hLS, Char2Chowla.Part17b.trE_sq hP hdegP]
  exact hcube


/-! ## 3. The coset Möbius product is the global Double-Frobenius sign -/

private lemma liftZMod2'_coeff' (p : (ZMod 2)[X]) (k : ℕ) :
    (Char2Chowla.Part15b.liftZMod2' p).coeff k = ((p.coeff k).val : ℤ) := by
  unfold Char2Chowla.Part15b.liftZMod2'
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ≤ p.natDegree
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [ite_eq_right (by omega : ¬(k = j)), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0]
    simp only [ZMod.val_zero, Nat.cast_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [ite_eq_right (by omega : ¬(k = j)), mul_zero]

private lemma liftZMod2'_map' (p : (ZMod 2)[X]) :
    (Char2Chowla.Part15b.liftZMod2' p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k
  rw [Polynomial.coeff_map, liftZMod2'_coeff']
  change (((p.coeff k).val : ℤ) : ZMod 2) = p.coeff k
  exact ZMod.natCast_zmod_val (p.coeff k)

private lemma liftZMod2'_natDegree_le' (p : (ZMod 2)[X]) :
    (Char2Chowla.Part15b.liftZMod2' p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZMod2'_coeff']
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h0]
  simp

private lemma liftZMod2'_natDegree' (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (Char2Chowla.Part15b.liftZMod2' p).natDegree = p.natDegree := by
  apply le_antisymm (liftZMod2'_natDegree_le' p)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [liftZMod2'_coeff', Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

private lemma liftZMod2'_monic' (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (Char2Chowla.Part15b.liftZMod2' p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftZMod2'_coeff',
    liftZMod2'_natDegree' p hpm, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

theorem exists_zmod2_sq_inv (F₁ R : (ZMod 2)[X]) (hcop : IsCoprime R F₁) :
    ∃ V : (ZMod 2)[X], F₁ ^ 2 ∣ R * V - 1 := by
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := 2)
  exact ⟨u, -v, by linear_combination huv⟩

/-- `phiDF` only depends on `W` modulo `F₁²`. -/
theorem phiDF_congr {F₁ F₀ W W' : (ZMod 2)[X]} (hF₁ : F₁.Monic) (hd1 : 1 ≤ F₁.natDegree)
    (hW : F₁ ^ 2 ∣ W - W') :
    Char2Chowla.Part17c.phiDF F₁ F₀ W = Char2Chowla.Part17c.phiDF F₁ F₀ W' := by
  have hW1 : F₁ ∣ W - W' := dvd_trans (by rw [sq]; exact dvd_mul_right F₁ F₁) hW
  have hN1 : F₁ ^ 2 ∣ Char2Chowla.Part17c.numDF1 F₁ F₀ W -
      Char2Chowla.Part17c.numDF1 F₁ F₀ W' :=
    Char2Chowla.Part17c.numDF1_dvd_sub F₁ (Char2Chowla.Part17c.dvd_sub_self (F₁ ^ 2) _) hW
  have hN2 : F₁ ∣ Char2Chowla.Part17c.numDF2 F₁ F₀ W -
      Char2Chowla.Part17c.numDF2 F₁ F₀ W' :=
    Char2Chowla.Part17c.numDF2_dvd_sub F₁ (Char2Chowla.Part17c.dvd_sub_self F₁ _) hW1
  have hM2 : (F₁ ^ 2).Monic := hF₁.pow 2
  have hM2d : 1 ≤ (F₁ ^ 2).natDegree := by rw [hF₁.natDegree_pow]; omega
  rw [Char2Chowla.Part17c.phiDF_eq_numDF, Char2Chowla.Part17c.phiDF_eq_numDF,
    Char2Chowla.Part17b.resInf_eq_of_dvd_sub hM2 hM2d hN1,
    Char2Chowla.Part17b.resInf_eq_of_dvd_sub hF₁ hd1 hN2]

/-- **Target 2b.**  The two-point Möbius product over the monic degree-`m` box is the sign of
the sum of the two global Double-Frobenius phases. -/
theorem muZMod2_prod_eq_phiDF {m : ℕ} {F₁ h₀ : (ZMod 2)[X]}
    (F₀ : Char2Chowla.Part16.MonicDeg m)
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree)
    (hcop : IsCoprime F₀.1 F₁) (hcoph : IsCoprime (F₀.1 + h₀) F₁)
    (W Wh : (ZMod 2)[X])
    (hW : F₁ ^ 2 ∣ F₀.1 * W - 1) (hWh : F₁ ^ 2 ∣ (F₀.1 + h₀) * Wh - 1) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.phiDF F₁ F₀.1 W +
          Char2Chowla.Part17c.phiDF F₁ (F₀.1 + h₀) Wh) := by
  have hF₁m : F₁.Monic := Char2Chowla.Part17a.monic_of_ne_zero hF₁
  have hF₀m : F₀.1.Monic := F₀.2.1
  have hF₀d : F₀.1.natDegree = m := F₀.2.2
  set R := F₀.1 %ₘ F₁
  set q := F₀.1 /ₘ F₁
  have hF₀eq : F₀.1 = R + F₁ * q := (modByMonic_add_div F₀.1 F₁).symm
  have hcopR : IsCoprime R F₁ := by
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨u, v + q * u, ?_⟩
    rw [hF₀eq] at huv
    linear_combination huv
  have hcopRh : IsCoprime (R + h₀) F₁ := by
    obtain ⟨u, v, huv⟩ := hcoph
    refine ⟨u, v + q * u, ?_⟩
    rw [hF₀eq] at huv
    linear_combination huv
  set V := Classical.choose (exists_zmod2_sq_inv F₁ R hcopR)
  have hV : F₁ ^ 2 ∣ R * V - 1 :=
    Classical.choose_spec (exists_zmod2_sq_inv F₁ R hcopR)
  set Vh := Classical.choose (exists_zmod2_sq_inv F₁ (R + h₀) hcopRh)
  have hVh : F₁ ^ 2 ∣ (R + h₀) * Vh - 1 :=
    Classical.choose_spec (exists_zmod2_sq_inv F₁ (R + h₀) hcopRh)
  have hF₀h : F₀.1 + h₀ = (R + h₀) + F₁ * q := by rw [hF₀eq]; ring
  set W' := V + F₁ * q * V ^ 2
  set Wh' := Vh + F₁ * q * Vh ^ 2
  have hW' : F₁ ^ 2 ∣ F₀.1 * W' - 1 := by
    rw [hF₀eq]; exact sq_dvd_mul_W_sub_one hV
  have hWh' : F₁ ^ 2 ∣ (F₀.1 + h₀) * Wh' - 1 := by
    rw [hF₀h]; exact sq_dvd_mul_W_sub_one hVh
  have hWdiff : F₁ ^ 2 ∣ W - W' := by
    refine dvd_of_isCoprime_dvd_mul (hcop.pow_right (n := 2)) ?_
    have h : F₀.1 * (W - W') = (F₀.1 * W - 1) - (F₀.1 * W' - 1) := by ring
    rw [h]
    exact dvd_sub hW hW'
  have hWhdiff : F₁ ^ 2 ∣ Wh - Wh' := by
    refine dvd_of_isCoprime_dvd_mul (hcoph.pow_right (n := 2)) ?_
    have h : (F₀.1 + h₀) * (Wh - Wh') =
        ((F₀.1 + h₀) * Wh - 1) - ((F₀.1 + h₀) * Wh' - 1) := by ring
    rw [h]
    exact dvd_sub hWh hWh'
  have hphiW : Char2Chowla.Part17c.phiDF F₁ F₀.1 W =
      Char2Chowla.Part15b.finTrace F₁ R V q := by
    rw [phiDF_congr hF₁m hd1 hWdiff, hF₀eq,
      ← finTrace_eq_phiDF hF₁m hd1 hV]
  have hphiWh : Char2Chowla.Part17c.phiDF F₁ (F₀.1 + h₀) Wh =
      Char2Chowla.Part15b.finTrace F₁ (R + h₀) Vh q := by
    rw [phiDF_congr hF₁m hd1 hWhdiff, hF₀h,
      ← finTrace_eq_phiDF hF₁m hd1 hVh]
  -- the integer lifts
  set Ft0 := Char2Chowla.Part15b.liftZMod2' F₀.1
  set Ft1 := Char2Chowla.Part15b.liftZMod2' F₁
  set ht0 := Char2Chowla.Part15b.liftZMod2' h₀
  have hFt0m : Ft0.Monic := liftZMod2'_monic' F₀.1 hF₀m
  have hFt1m : Ft1.Monic := liftZMod2'_monic' F₁ hF₁m
  have hFt0d : Ft0.natDegree = m := by rw [liftZMod2'_natDegree' F₀.1 hF₀m, hF₀d]
  have hFt1d : Ft1.natDegree = F₁.natDegree := liftZMod2'_natDegree' F₁ hF₁m
  have hFt0h_mon : (Ft0 + ht0).Monic := by
    apply hFt0m.add_of_left
    have hlt : ht0.natDegree < Ft0.natDegree := by
      rw [hFt0d]
      have h1 : ht0.natDegree ≤ h₀.natDegree := liftZMod2'_natDegree_le' h₀
      omega
    calc ht0.degree ≤ (ht0.natDegree : WithBot ℕ) := Polynomial.degree_le_natDegree
      _ < (Ft0.natDegree : WithBot ℕ) := by exact_mod_cast hlt
      _ = Ft0.degree := (Polynomial.degree_eq_natDegree hFt0m.ne_zero).symm
  have hdegbound : Ft0.natDegree + ht0.natDegree ≤ 2 * Ft1.natDegree := by
    rw [hFt0d, hFt1d]
    have h1 : ht0.natDegree ≤ h₀.natDegree := liftZMod2'_natDegree_le' h₀
    omega
  set Q := q + Polynomial.X ^ (m - F₁.natDegree)
  have hQ : Polynomial.X ^ (m - F₁.natDegree) + Q = q := by
    dsimp only [Q]
    calc Polynomial.X ^ (m - F₁.natDegree) + (q + Polynomial.X ^ (m - F₁.natDegree))
        = q + (Polynomial.X ^ (m - F₁.natDegree) + Polynomial.X ^ (m - F₁.natDegree)) := by
          ring
      _ = q := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hcpoly : Char2Chowla.Part7.cosetPolyMonic m F₁ R Q =
      F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 := by
    unfold Char2Chowla.Part7.cosetPolyMonic
    rw [hQ, ← hF₀eq]
  have hmap₁ : (Char2Chowla.Part15a.frobLift Ft0 Ft1).map (Int.castRingHom (ZMod 2)) =
      Char2Chowla.Part7.cosetPolyMonic m F₁ R Q := by
    unfold Char2Chowla.Part15a.frobLift
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X]
    rw [liftZMod2'_map', liftZMod2'_map', hcpoly]
  have hmap₂ : (Char2Chowla.Part15a.frobLift (Ft0 + ht0) Ft1).map
      (Int.castRingHom (ZMod 2)) =
      Char2Chowla.Part7.cosetPolyMonic m F₁ R Q + h₀ ^ 2 := by
    unfold Char2Chowla.Part15a.frobLift
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X]
    rw [liftZMod2'_map', liftZMod2'_map', liftZMod2'_map', hcpoly]
    linear_combination two_mul_eq_zero (F₀.1 * h₀)
  have hLHS : Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) =
      Char2Chowla.Part7.muZMod2 (Char2Chowla.Part7.cosetPolyMonic m F₁ R Q) *
        Char2Chowla.Part7.muZMod2 (Char2Chowla.Part7.cosetPolyMonic m F₁ R Q + h₀ ^ 2) := by
    rw [hcpoly]
  have hsd := Char2Chowla.Part15a.coset_signedDisc_prod_eq_finite_place_mod8
    (F₀ := Ft0) (F₁ := Ft1) (h := ht0) (m := m) (F₁q := F₁) (R := R) (Q := Q) (h₀ := h₀)
    hFt0m hFt1m (by rw [hFt1d]; exact hd1) (by rw [hFt1d, hFt0d]; exact hdm) hdegbound
    hmap₁ hmap₂ hcopR hcopRh
  have hmapF₁ : Ft1.map (Int.castRingHom (ZMod 2)) = F₁ := liftZMod2'_map' F₁
  have hmapF₀ : Ft0.map (Int.castRingHom (ZMod 2)) = R + F₁ * q := by
    rw [liftZMod2'_map', hF₀eq]
  have hmapF₀h : (Ft0 + ht0).map (Int.castRingHom (ZMod 2)) = (R + h₀) + F₁ * q := by
    rw [Polynomial.map_add, liftZMod2'_map', liftZMod2'_map', hF₀h]
  have hphi := Char2Chowla.Part15c.finite_place_euler_factor_bridge Ft0 Ft1 F₁ R q V
    hFt0m hFt1m hF₁m hd1 hmapF₁ hmapF₀ hcopR hV
  have hphih := Char2Chowla.Part15c.finite_place_euler_factor_bridge (Ft0 + ht0) Ft1 F₁
    (R + h₀) q Vh hFt0h_mon hFt1m hF₁m hd1 hmapF₁ hmapF₀h hcopRh hVh
  have hphi' : ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA Ft0 Ft1)
      (Char2Chowla.Part15a.frobLift Ft0 Ft1) : ℤ) : ZMod 8) =
      if Char2Chowla.Part15b.finTrace F₁ R V q = 0 then 1 else 5 := hphi
  have hphih' : ((Char2Chowla.Part10.polyRes (Char2Chowla.Part15a.henselA (Ft0 + ht0) Ft1)
      (Char2Chowla.Part15a.frobLift (Ft0 + ht0) Ft1) : ℤ) : ZMod 8) =
      if Char2Chowla.Part15b.finTrace F₁ (R + h₀) Vh q = 0 then 1 else 5 := hphih
  rw [hLHS, hsd, hphi', hphih',
    Char2Chowla.Part17b.phase_sign_of_euler_factors
      (Char2Chowla.Part15b.finTrace F₁ R V q)
      (Char2Chowla.Part15b.finTrace F₁ (R + h₀) Vh q)]
  rw [hphiW, hphiWh]
  rfl


/-! ## 4. The unconditional Double-Frobenius CRT factorization -/

theorem split_add (G h₀ : (ZMod 2)[X]) :
    Char2Chowla.Part5.split0 (G + h₀) =
      Char2Chowla.Part5.split0 G + Char2Chowla.Part5.split0 h₀ ∧
      Char2Chowla.Part5.split1 (G + h₀) =
      Char2Chowla.Part5.split1 G + Char2Chowla.Part5.split1 h₀ := by
  have h1 : G + h₀ = (Char2Chowla.Part5.split0 G + Char2Chowla.Part5.split0 h₀) ^ 2 +
      Polynomial.X * (Char2Chowla.Part5.split1 G + Char2Chowla.Part5.split1 h₀) ^ 2 :=
    (congrArg₂ (fun x y : (ZMod 2)[X] => x + y)
        (Char2Chowla.Part5.frobenius_split_exists G)
        (Char2Chowla.Part5.frobenius_split_exists h₀)).trans
      (by
        rw [CharTwo.add_sq, CharTwo.add_sq]
        ring)
  obtain ⟨e1, e2⟩ := Char2Chowla.Part5.frobenius_split_unique (F := G + h₀)
    (h1.symm.trans (Char2Chowla.Part5.frobenius_split_exists (G + h₀)))
  exact ⟨e1.symm, e2.symm⟩

theorem isCoprime_of_dvd_sub {G G' H : (ZMod 2)[X]} (h : H ∣ G - G') :
    IsCoprime G H ↔ IsCoprime G' H := by
  obtain ⟨k, hk⟩ := h
  have hG : G = G' + H * k := by linear_combination hk
  constructor
  · rintro ⟨u, v, huv⟩
    refine ⟨u, v + u * k, ?_⟩
    rw [hG] at huv
    linear_combination huv
  · rintro ⟨u, v, huv⟩
    refine ⟨u, v - u * k, ?_⟩
    rw [hG]
    linear_combination huv

theorem exists_sq_inv_of_isCoprime {H G : (ZMod 2)[X]} (h : IsCoprime G H) :
    ∃ W : (ZMod 2)[X], H ^ 2 ∣ G * W - 1 := by
  obtain ⟨u, v, huv⟩ := h.pow_right (n := 2)
  exact ⟨u, -v, by linear_combination huv⟩

open Classical in
/-- The canonical `H²`-inverse of `G` (zero off the coprime locus). -/
noncomputable def invHsq (H G : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if h : IsCoprime G H then Classical.choose (exists_sq_inv_of_isCoprime h) else 0

theorem invHsq_spec {H G : (ZMod 2)[X]} (h : IsCoprime G H) :
    H ^ 2 ∣ G * invHsq H G - 1 := by
  unfold invHsq
  rw [dite_eq_left h]
  exact Classical.choose_spec (exists_sq_inv_of_isCoprime h)

open Classical in
/-- The squarefull-part factor `χ_H` of the Double-Frobenius CRT factorization. -/
noncomputable def chiHcan (F₁ h₀ : (ZMod 2)[X]) (A B : (ZMod 2)[X]) : ℤ :=
  let H := Char2Chowla.Part17a.sqfullPart F₁
  let G := A ^ 2 + Polynomial.X * B ^ 2
  if IsCoprime G H ∧ IsCoprime (G + h₀) H then
    Char2Chowla.Part2.signZ2
      (Char2Chowla.Part17c.phiH F₁ G (invHsq H G) +
        Char2Chowla.Part17c.phiH F₁ (G + h₀) (invHsq H (G + h₀)))
  else 0

theorem prod_signZ2 {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ZMod 2) :
    (∏ i ∈ s, Char2Chowla.Part2.signZ2 (g i)) =
      Char2Chowla.Part2.signZ2 (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [Char2Chowla.Part2.signZ2_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Char2Chowla.Part2.signZ2_add]

theorem mk_split_sq {P G : (ZMod 2)[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (AdjoinRoot.mk P (Char2Chowla.Part5.split0 G) +
      (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
        AdjoinRoot.mk P (Char2Chowla.Part5.split1 G)) ^ 2 = AdjoinRoot.mk P G := by
  set A := Char2Chowla.Part5.split0 G
  set B := Char2Chowla.Part5.split1 G
  set σ := Char2Chowla.Part17b.sigmaRoot P
  have hsp : G = A ^ 2 + Polynomial.X * B ^ 2 :=
    Char2Chowla.Part5.frobenius_split_exists G
  calc (AdjoinRoot.mk P A + σ ^ 2 * AdjoinRoot.mk P B) ^ 2
      = (AdjoinRoot.mk P A) ^ 2 + (σ ^ 2) ^ 2 * (AdjoinRoot.mk P B) ^ 2 := by
          rw [CharTwo.add_sq, mul_pow]
    _ = (AdjoinRoot.mk P A) ^ 2 +
          AdjoinRoot.mk P Polynomial.X * (AdjoinRoot.mk P B) ^ 2 := by
          rw [← pow_mul, show 2 * 2 = 4 by ring,
            Char2Chowla.Part17b.sigmaRoot_pow_four P]
          rfl
    _ = AdjoinRoot.mk P (A ^ 2 + Polynomial.X * B ^ 2) := by
          rw [map_add, map_pow, map_mul, map_pow]
    _ = AdjoinRoot.mk P G := by rw [← hsp]

theorem mk_split_eq_zero {P G : (ZMod 2)[X]} (hdvd : P ∣ G) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot.mk P (Char2Chowla.Part5.split0 G) +
      (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
        AdjoinRoot.mk P (Char2Chowla.Part5.split1 G) = 0 := by
  have hsq := mk_split_sq (P := P) (G := G)
  have h0 : AdjoinRoot.mk P G = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
  rw [h0] at hsq
  exact sq_eq_zero_iff.mp hsq

theorem mk_split_ne_zero {P G : (ZMod 2)[X]} (hnd : ¬ (P ∣ G)) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot.mk P (Char2Chowla.Part5.split0 G) +
      (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
        AdjoinRoot.mk P (Char2Chowla.Part5.split1 G) ≠ 0 := by
  intro h0
  have hsq := mk_split_sq (P := P) (G := G)
  rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
  exact hnd (AdjoinRoot.mk_eq_zero.mp hsq.symm)

/-- The `x + η` element, rewritten as the `x`-element of `G + h₀`. -/
theorem mk_split_add_eta_eq {P G h₀ : (ZMod 2)[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot.mk P (Char2Chowla.Part5.split0 G) +
      (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
        AdjoinRoot.mk P (Char2Chowla.Part5.split1 G) +
      Char2Chowla.Part17b.etaLocal P h₀ =
      AdjoinRoot.mk P (Char2Chowla.Part5.split0 G + Char2Chowla.Part5.split0 h₀) +
        (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
          AdjoinRoot.mk P (Char2Chowla.Part5.split1 G + Char2Chowla.Part5.split1 h₀) := by
  unfold Char2Chowla.Part17b.etaLocal
  rw [map_add, map_add]
  ring

theorem mk_split_add_eta_eq_zero {P G h₀ : (ZMod 2)[X]} (hdvd : P ∣ G + h₀)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot.mk P (Char2Chowla.Part5.split0 G) +
      (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
        AdjoinRoot.mk P (Char2Chowla.Part5.split1 G) +
      Char2Chowla.Part17b.etaLocal P h₀ = 0 := by
  have hsplit := split_add G h₀
  have hsq := mk_split_sq (P := P) (G := G + h₀)
  rw [hsplit.1, hsplit.2] at hsq
  have h0 : AdjoinRoot.mk P (G + h₀) = 0 := AdjoinRoot.mk_eq_zero.mpr hdvd
  rw [h0] at hsq
  rw [mk_split_add_eta_eq]
  exact sq_eq_zero_iff.mp hsq

theorem mk_split_add_eta_ne_zero {P G h₀ : (ZMod 2)[X]} (hnd : ¬ (P ∣ G + h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    AdjoinRoot.mk P (Char2Chowla.Part5.split0 G) +
      (Char2Chowla.Part17b.sigmaRoot P) ^ 2 *
        AdjoinRoot.mk P (Char2Chowla.Part5.split1 G) +
      Char2Chowla.Part17b.etaLocal P h₀ ≠ 0 := by
  intro h0
  exact hnd (AdjoinRoot.mk_eq_zero.mp (by
    have hsplit := split_add G h₀
    have hsq := mk_split_sq (P := P) (G := G + h₀)
    rw [hsplit.1, hsplit.2] at hsq
    rw [← mk_split_add_eta_eq] at hsq
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact hsq.symm))

theorem chiP_eq_zero_of_dvd {F₁ h₀ P G : (ZMod 2)[X]} (hIrr : Irreducible P)
    (hdvd : P ∣ G) :
    Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 G)
      (Char2Chowla.Part5.split1 G) = 0 := by
  have hPmon : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero
  let : Fact (Irreducible P) := ⟨hIrr⟩
  let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPmon
  unfold Char2Chowla.Part17c.chiP
  rw [dite_eq_left hIrr]
  unfold Char2Chowla.Part17c.chiPaux
  dsimp only
  rw [ite_eq_left (Or.inl (mk_split_eq_zero hdvd))]

theorem chiP_eq_zero_of_dvd_add {F₁ h₀ P G : (ZMod 2)[X]} (hIrr : Irreducible P)
    (hdvd : P ∣ G + h₀) :
    Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 G)
      (Char2Chowla.Part5.split1 G) = 0 := by
  have hPmon : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrr.ne_zero
  let : Fact (Irreducible P) := ⟨hIrr⟩
  let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
  let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPmon
  unfold Char2Chowla.Part17c.chiP
  rw [dite_eq_left hIrr]
  unfold Char2Chowla.Part17c.chiPaux
  dsimp only
  rw [ite_eq_left (Or.inr (mk_split_add_eta_eq_zero hdvd))]

theorem chiP_eq_signZ2 {F₁ h₀ P A B : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hx : AdjoinRoot.mk P A + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P B ≠ 0)
    (hxη : AdjoinRoot.mk P A + (Char2Chowla.Part17b.sigmaRoot P) ^ 2 * AdjoinRoot.mk P B +
      Char2Chowla.Part17b.etaLocal P h₀ ≠ 0) :
    Char2Chowla.Part17c.chiP F₁ h₀ P A B =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.localPhiSimple P F₁ A B hP +
          Char2Chowla.Part17c.localPhiSimple P F₁
            (A + Char2Chowla.Part5.split0 h₀) (B + Char2Chowla.Part5.split1 h₀) hP) := by
  unfold Char2Chowla.Part17c.chiP
  rw [dite_eq_left hIrr]
  unfold Char2Chowla.Part17c.chiPaux
  dsimp only
  split_ifs with hc
  · exact absurd hc (not_or.mpr ⟨hx, hxη⟩)
  · rfl

theorem exists_mem_irredSupp_sqfreePart_dvd {F₁ G : (ZMod 2)[X]} (hF₁ : F₁ ≠ 0)
    (hH : IsCoprime G (Char2Chowla.Part17a.sqfullPart F₁))
    (hn : ¬ IsCoprime G F₁) :
    ∃ P : (ZMod 2)[X], Irreducible P ∧
      P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁) ∧ P ∣ G := by
  set S := Char2Chowla.Part17a.sqfreePart F₁
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hn' : ¬ IsCoprime G S := by
    intro h
    obtain ⟨u, v, huv⟩ := h
    obtain ⟨u', v', huv'⟩ := hH
    refine hn ⟨u * u' * G + u * v' * H + v * u' * S, v * v', ?_⟩
    rw [Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁]
    linear_combination (u' * G + v' * H) * huv + huv'
  have hex : ∃ P ∈ (Char2Chowla.Part17a.irredSupp F₁).filter
      (fun P => Char2Chowla.Part17a.mult F₁ P = 1), ¬ IsCoprime G P := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    exact hn' (by
      have e : S = ∏ P ∈ (Char2Chowla.Part17a.irredSupp F₁).filter
          (fun P => Char2Chowla.Part17a.mult F₁ P = 1), P :=
        Char2Chowla.Part17a.sqfreePart_eq_prod_filter F₁
      rw [e]
      exact Char2Chowla.Part17c.isCoprime_finset_prod _ _ _ (fun j hj => hall j hj))
  obtain ⟨P, hPmem, hnP⟩ := hex
  have hPm1 : P ∈ Char2Chowla.Part17a.irredSupp F₁ := (Finset.mem_filter.mp hPmem).1
  have hm1 : Char2Chowla.Part17a.mult F₁ P = 1 := (Finset.mem_filter.mp hPmem).2
  have hmem : P ∈ Char2Chowla.Part17a.irredSupp S :=
    Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mpr ⟨hPm1, hm1⟩
  have hPrime : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hPm1
  have hIrrP : Irreducible P := Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hPrime
  have hdvd : P ∣ G := by
    by_contra h
    exact hnP ((hIrrP.isRelPrime_iff_not_dvd.mpr h).isCoprime.symm)
  exact ⟨P, hIrrP, hmem, hdvd⟩

set_option maxHeartbeats 1600000 in
/-- **Target 3.**  The unconditional Double-Frobenius CRT factorization of the monic
degree-`m` box, with the local `L^∞` and `L¹` Walsh bounds. -/
theorem exists_double_frob_crt_factorization
    {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree) :
    Char2Chowla.Part17d.DoubleFrobCRTFactorizationProp m h₀ F₁ := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hF₁split : F₁ = Char2Chowla.Part17a.sqfreePart F₁ * H :=
    Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁
  have hHsq : H ^ 2 ∣ F₁ ^ 2 := by
    refine ⟨(Char2Chowla.Part17a.sqfreePart F₁) ^ 2, ?_⟩
    have e : F₁ ^ 2 = (Char2Chowla.Part17a.sqfreePart F₁) ^ 2 * H ^ 2 := by
      conv_lhs => rw [hF₁split]
      ring
    rw [e]
    ring
  refine ⟨chiHcan F₁ h₀, Char2Chowla.Part17c.chiP F₁ h₀, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(A mod H, B mod H)`-locality of `chiH`
    intro A B
    set G := A ^ 2 + Polynomial.X * B ^ 2
    set G' := (A %ₘ H) ^ 2 + Polynomial.X * (B %ₘ H) ^ 2
    have hA : H ^ 1 ∣ A - A %ₘ H := by
      rw [pow_one]; exact Char2Chowla.Part17c.dvd_sub_modByMonic_char2 A H
    have hB : H ^ 1 ∣ B - B %ₘ H := by
      rw [pow_one]; exact Char2Chowla.Part17c.dvd_sub_modByMonic_char2 B H
    have hGG' : H ^ 2 ∣ G - G' :=
      (Char2Chowla.Part2.double_frobenius_congruence_lift H A (A %ₘ H) B (B %ₘ H) 1
        hA hB).1
    have hGG'' : H ^ 2 ∣ (G + h₀) - (G' + h₀) := by
      have : (G + h₀) - (G' + h₀) = G - G' := by ring
      rw [this]; exact hGG'
    have hc1 : IsCoprime G H ↔ IsCoprime G' H :=
      isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG')
    have hc2 : IsCoprime (G + h₀) H ↔ IsCoprime (G' + h₀) H :=
      isCoprime_of_dvd_sub (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG'')
    unfold chiHcan
    dsimp only
    by_cases h : IsCoprime G H ∧ IsCoprime (G + h₀) H
    · have h' : IsCoprime G' H ∧ IsCoprime (G' + h₀) H := ⟨hc1.mp h.1, hc2.mp h.2⟩
      rw [ite_eq_left h, ite_eq_left h']
      refine congrArg (Char2Chowla.Part2.signZ2) ?_
      have hW1 : H ^ 2 ∣ invHsq H G - invHsq H G' := by
        refine dvd_of_isCoprime_dvd_mul (h.1.pow_right (n := 2)) ?_
        have e : G * (invHsq H G - invHsq H G') =
            (G * invHsq H G - 1) - (G' * invHsq H G' - 1) -
              (G - G') * invHsq H G' := by ring
        rw [e]
        exact dvd_sub (dvd_sub (invHsq_spec h.1) (invHsq_spec h'.1))
          (dvd_mul_of_dvd_left hGG' _)
      have hW2 : H ^ 2 ∣ invHsq H (G + h₀) - invHsq H (G' + h₀) := by
        refine dvd_of_isCoprime_dvd_mul (h.2.pow_right (n := 2)) ?_
        have e : (G + h₀) * (invHsq H (G + h₀) - invHsq H (G' + h₀)) =
            ((G + h₀) * invHsq H (G + h₀) - 1) -
              ((G' + h₀) * invHsq H (G' + h₀) - 1) -
              ((G + h₀) - (G' + h₀)) * invHsq H (G' + h₀) := by ring
        rw [e]
        exact dvd_sub (dvd_sub (invHsq_spec h.2) (invHsq_spec h'.2))
          (dvd_mul_of_dvd_left hGG'' _)
      rw [Char2Chowla.Part17c.phiH_congr hGG' hW1,
        Char2Chowla.Part17c.phiH_congr hGG'' hW2]
    · have h' : ¬ (IsCoprime G' H ∧ IsCoprime (G' + h₀) H) := by
        rintro ⟨h1, h2⟩
        exact h ⟨hc1.mpr h1, hc2.mpr h2⟩
      rw [ite_eq_right h, ite_eq_right h']
  · -- `|chiH| ≤ 1`
    intro A B
    unfold chiHcan
    dsimp only
    split_ifs
    · simp [Char2Chowla.Part2.abs_signZ2]
    · simp
  · -- locality and boundedness of `chiP`
    intro P _
    exact ⟨Char2Chowla.Part17c.chiP_modByMonic F₁ h₀ P,
      Char2Chowla.Part17c.abs_chiP_le_one F₁ h₀ P⟩
  · -- the factorization
    intro F₀
    have hG₀ : Char2Chowla.Part5.split0 F₀.1 ^ 2 +
        Polynomial.X * Char2Chowla.Part5.split1 F₀.1 ^ 2 = F₀.1 :=
      (Char2Chowla.Part5.frobenius_split_exists F₀.1).symm
    have hsplit := split_add F₀.1 h₀
    by_cases hcop : IsCoprime F₀.1 F₁ ∧ IsCoprime (F₀.1 + h₀) F₁
    · obtain ⟨W, hW⟩ := exists_zmod2_sq_inv F₁ F₀.1 hcop.1
      obtain ⟨Wh, hWh⟩ := exists_zmod2_sq_inv F₁ (F₀.1 + h₀) hcop.2
      have hmu := muZMod2_prod_eq_phiDF F₀ hF₁ hd1 hdm hmh hcop.1 hcop.2 W Wh hW hWh
      have hcopH : IsCoprime F₀.1 H ∧ IsCoprime (F₀.1 + h₀) H := by
        constructor
        · obtain ⟨u, v, huv⟩ := hcop.1
          refine ⟨u, v * Char2Chowla.Part17a.sqfreePart F₁, ?_⟩
          rw [hF₁split] at huv
          linear_combination huv
        · obtain ⟨u, v, huv⟩ := hcop.2
          refine ⟨u, v * Char2Chowla.Part17a.sqfreePart F₁, ?_⟩
          rw [hF₁split] at huv
          linear_combination huv
      have hchiH : chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
          (Char2Chowla.Part5.split1 F₀.1) =
          Char2Chowla.Part2.signZ2
            (Char2Chowla.Part17c.phiH F₁ F₀.1 W +
              Char2Chowla.Part17c.phiH F₁ (F₀.1 + h₀) Wh) := by
        unfold chiHcan
        dsimp only
        rw [hG₀, ite_eq_left hcopH]
        have hW1 : H ^ 2 ∣ invHsq H F₀.1 - W := by
          refine dvd_of_isCoprime_dvd_mul (hcopH.1.pow_right (n := 2)) ?_
          have e : F₀.1 * (invHsq H F₀.1 - W) =
              (F₀.1 * invHsq H F₀.1 - 1) - (F₀.1 * W - 1) := by ring
          rw [e]
          exact dvd_sub (invHsq_spec hcopH.1) (dvd_trans hHsq hW)
        have hW2 : H ^ 2 ∣ invHsq H (F₀.1 + h₀) - Wh := by
          refine dvd_of_isCoprime_dvd_mul (hcopH.2.pow_right (n := 2)) ?_
          have e : (F₀.1 + h₀) * (invHsq H (F₀.1 + h₀) - Wh) =
              ((F₀.1 + h₀) * invHsq H (F₀.1 + h₀) - 1) -
                ((F₀.1 + h₀) * Wh - 1) := by ring
          rw [e]
          exact dvd_sub (invHsq_spec hcopH.2) (dvd_trans hHsq hWh)
        rw [Char2Chowla.Part17c.phiH_congr
            (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) F₀.1) hW1,
          Char2Chowla.Part17c.phiH_congr
            (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) (F₀.1 + h₀)) hW2]
      have hchiP : ∀ P ∈ Char2Chowla.Part17a.irredSupp
          (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) =
          Char2Chowla.Part2.signZ2
            (Char2Chowla.Part17c.phiP F₁ F₀.1 W P +
              Char2Chowla.Part17c.phiP F₁ (F₀.1 + h₀) Wh P) := by
        intro P hPmem
        have hPrime : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
        have hIrrP : Irreducible P :=
          Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hPrime
        have hPmon : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrrP.ne_zero
        have hP1 : P ∣ F₁ :=
          (Char2Chowla.Part17a.dvd_iff_mult_pos hPrime hF₁).mpr
            (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
              (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).1)
        have hnd1 : ¬ (P ∣ F₀.1) := by
          rintro ⟨s, hs⟩
          obtain ⟨u, v, huv⟩ := hcop.1
          obtain ⟨t, ht⟩ := hP1
          have h1 : P ∣ 1 := ⟨u * s + v * t, by rw [hs, ht] at huv; linear_combination -huv⟩
          exact hPrime.not_dvd_one h1
        have hnd2 : ¬ (P ∣ F₀.1 + h₀) := by
          rintro ⟨s, hs⟩
          obtain ⟨u, v, huv⟩ := hcop.2
          obtain ⟨t, ht⟩ := hP1
          have h1 : P ∣ 1 := ⟨u * s + v * t, by rw [hs, ht] at huv; linear_combination -huv⟩
          exact hPrime.not_dvd_one h1
        let : Fact (Irreducible P) := ⟨hIrrP⟩
        let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrrP
        let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPmon
        rw [chiP_eq_signZ2 hPmon hIrrP (mk_split_ne_zero hnd1)
          (mk_split_add_eta_ne_zero hnd2)]
        congr 1
        rw [phiP_eq_localPhiSimple hF₁ hd1 hPmem hPmon hIrrP hcop.1 hW,
          phiP_eq_localPhiSimple hF₁ hd1 hPmem hPmon hIrrP hcop.2 hWh,
          hsplit.1, hsplit.2]
      rw [hmu, hchiH]
      have hprod : (∏ P ∈ Char2Chowla.Part17a.irredSupp
          (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1)) =
          ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
            Char2Chowla.Part2.signZ2
              (Char2Chowla.Part17c.phiP F₁ F₀.1 W P +
                Char2Chowla.Part17c.phiP F₁ (F₀.1 + h₀) Wh P) :=
        Finset.prod_congr rfl (fun P hP => hchiP P hP)
      rw [hprod, prod_signZ2, ← Char2Chowla.Part2.signZ2_add]
      refine congrArg (Char2Chowla.Part2.signZ2) ?_
      rw [Char2Chowla.Part17c.phiDF_crt_split F₁ F₀.1 W hF₁ hd1,
        Char2Chowla.Part17c.phiDF_crt_split F₁ (F₀.1 + h₀) Wh hF₁ hd1,
        Finset.sum_add_distrib]
      ring
    · have hLHS : Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
          Char2Chowla.Part5.muZMod2
            (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) = 0 := by
        by_cases h1 : IsCoprime F₀.1 F₁
        · have h2 : ¬ IsCoprime (F₀.1 + h₀) F₁ := fun h => hcop ⟨h1, h⟩
          have hzero : Char2Chowla.Part5.muZMod2
              ((F₀.1 + h₀) ^ 2 + Polynomial.X * F₁ ^ 2) = 0 :=
            Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime (F₀.1 + h₀) F₁ h2
          have heq : F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2 =
              (F₀.1 + h₀) ^ 2 + Polynomial.X * F₁ ^ 2 := by
            rw [CharTwo.add_sq]; ring
          rw [heq, hzero, mul_zero]
        · rw [Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime F₀.1 F₁ h1, zero_mul]
      rw [hLHS]
      have hzero_rhs : chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
          (Char2Chowla.Part5.split1 F₀.1) *
          (∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
            Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
              (Char2Chowla.Part5.split1 F₀.1)) = 0 := by
        by_cases hH1 : IsCoprime F₀.1 H
        · by_cases hH2 : IsCoprime (F₀.1 + h₀) H
          · by_cases h1 : IsCoprime F₀.1 F₁
            · have h2 : ¬ IsCoprime (F₀.1 + h₀) F₁ := fun h => hcop ⟨h1, h⟩
              obtain ⟨P, hIrrP, hPmem, hdvd⟩ :=
                exists_mem_irredSupp_sqfreePart_dvd hF₁ hH2 h2
              rw [Finset.prod_eq_zero hPmem (chiP_eq_zero_of_dvd_add hIrrP hdvd), mul_zero]
            · obtain ⟨P, hIrrP, hPmem, hdvd⟩ :=
                exists_mem_irredSupp_sqfreePart_dvd hF₁ hH1 h1
              rw [Finset.prod_eq_zero hPmem (chiP_eq_zero_of_dvd hIrrP hdvd), mul_zero]
          · have hch : chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
                (Char2Chowla.Part5.split1 F₀.1) = 0 := by
              unfold chiHcan
              dsimp only
              rw [hG₀, ite_eq_right (fun h => hH2 h.2)]
            rw [hch, zero_mul]
        · have hch : chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
              (Char2Chowla.Part5.split1 F₀.1) = 0 := by
            unfold chiHcan
            dsimp only
            rw [hG₀, ite_eq_right (fun h => hH1 h.1)]
          rw [hch, zero_mul]
      rw [hzero_rhs]
  · -- the Walsh bounds
    intro P hPmem hh0 hP hIrr
    have hPrime : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
    have hP1 : P ∣ F₁ :=
      (Char2Chowla.Part17a.dvd_iff_mult_pos hPrime hF₁).mpr
        (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
          (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).1)
    have hP2 : ¬ (P ^ 2 ∣ F₁) := by
      intro h
      have := (Char2Chowla.Part17a.pow_dvd_iff_mult_le hPrime hF₁ 2).mp h
      have hm1 : Char2Chowla.Part17a.mult F₁ P = 1 :=
        (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).2
      omega
    have hdeg : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
    let : Fact (Irreducible P) := ⟨hIrr⟩
    let : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrr
    let : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hP
    exact ⟨Char2Chowla.Part17c.walsh_chiP_abs_le_explicit F₁ h₀ P hP hdeg hIrr hh0 hP1 hP2,
      Char2Chowla.Part17c.walsh_chiP_l1_two_thirds F₁ h₀ P hP hdeg hIrr hh0 hP1 hP2⟩

end Char2Chowla.Part17f
