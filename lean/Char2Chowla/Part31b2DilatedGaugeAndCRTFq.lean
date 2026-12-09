import Char2Chowla.Part31b1TwistedVdCFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Part 31b: Quadratic ANF Twisted Multi-Fibre VdC Engine, Multiplicative-Dilation Gauge
-- Invariance Theorem over general finite char-2 fields K, and Generic Multi-Factor Dilated CRT.

namespace Char2Chowla.Part31b

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part29c1
open Char2Chowla.Part31a
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §2. Multiplicative-Dilation Gauge Invariance Theorem over General `K` -/

/-- Quadratic gauge remainder `(α Y^2 + α^2 z Y + α^3 z^2) / D^2` in characteristic 2. -/
noncomputable def dilQuadTermK {E : Type*} [Field E] (D α z Y : E) : E :=
  (α * Y ^ 2 + α ^ 2 * z * Y + α ^ 3 * z ^ 2) / D ^ 2

omit [Field K] [Fintype K] [CharP K 2] in
theorem char2_cube_expand_div_K {E : Type*} [Field E] [CharP E 2]
    (D α z Y : E) (hz : z ≠ 0) :
    (Y + α * z) ^ 3 / (D ^ 2 * z) = Y ^ 3 / (D ^ 2 * z) + dilQuadTermK D α z Y := by
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hcub : (Y + α * z) ^ 3 = Y ^ 3 + z * (α * Y ^ 2 + α ^ 2 * z * Y + α ^ 3 * z ^ 2) := by
    linear_combination (Y ^ 2 * (α * z) + Y * (α * z) ^ 2) * h2
  unfold dilQuadTermK
  rw [hcub, add_div]
  congr 1
  by_cases hD : D = 0
  · simp [hD]
  · field_simp [hz, hD]

omit [Field K] [Fintype K] [CharP K 2] in
theorem sum_bits3_bilinear_eq_zero_K {E : Type*} [CommRing E] [CharP E 2]
    (z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃ : E) :
    (∑ ε : Fin 3 → Bool,
      (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) *
      (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
  let e : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
    { toFun := fun ⟨b0, b1, b2⟩ i => match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2
      invFun := fun ε => (ε 0, ε 1, ε 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ε => funext fun i => by fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun p =>
      (z₀ + (if p.1 then z₁ else 0) + (if p.2.1 then z₂ else 0) + (if p.2.2 then z₃ else 0)) *
      (y₀ + (if p.1 then y₁ else 0) + (if p.2.1 then y₂ else 0) + (if p.2.2 then y₃ else 0)))
      _ (fun ⟨_, _, _⟩ => rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_zero]
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hexp :
      ((z₀ + z₁ + z₂ + z₃) * (y₀ + y₁ + y₂ + y₃) + (z₀ + z₁ + z₂) * (y₀ + y₁ + y₂) +
        ((z₀ + z₁ + z₃) * (y₀ + y₁ + y₃) + (z₀ + z₁) * (y₀ + y₁)) +
        ((z₀ + z₂ + z₃) * (y₀ + y₂ + y₃) + (z₀ + z₂) * (y₀ + y₂) +
          ((z₀ + z₃) * (y₀ + y₃) + z₀ * y₀))) =
      2 * (4 * z₀ * y₀ + 2 * z₀ * y₁ + 2 * z₀ * y₂ + 2 * z₀ * y₃ +
        2 * z₁ * y₀ + 2 * z₁ * y₁ + z₁ * y₂ + z₁ * y₃ +
        2 * z₂ * y₀ + z₂ * y₁ + 2 * z₂ * y₂ + z₂ * y₃ +
        2 * z₃ * y₀ + z₃ * y₁ + z₃ * y₂ + 2 * z₃ * y₃) := by ring
  rw [hexp, h2, zero_mul]

omit [Field K] [Fintype K] [CharP K 2] in
theorem sum_bits3_dilQuadTermK_eq_zero {E : Type*} [Field E] [CharP E 2]
    (D α z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃ : E) :
    (∑ ε : Fin 3 → Bool,
      dilQuadTermK D α
        (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0))
        (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
  unfold dilQuadTermK
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  have h1 : (∑ ε : Fin 3 → Bool, α * (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0)) ^ 2) = 0 := by
    rw [← Finset.mul_sum]; simp_rw [sq]
    rw [sum_bits3_bilinear_eq_zero_K y₀ y₁ y₂ y₃ y₀ y₁ y₂ y₃, mul_zero]
  have h2 : (∑ ε : Fin 3 → Bool, α ^ 2 *
      (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) *
      (y₀ + (if ε 0 then y₁ else 0) + (if ε 1 then y₂ else 0) + (if ε 2 then y₃ else 0))) = 0 := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_bits3_bilinear_eq_zero_K z₀ z₁ z₂ z₃ y₀ y₁ y₂ y₃, mul_zero]
  have h3 : (∑ ε : Fin 3 → Bool, α ^ 3 * (z₀ + (if ε 0 then z₁ else 0) + (if ε 1 then z₂ else 0) + (if ε 2 then z₃ else 0)) ^ 2) = 0 := by
    rw [← Finset.mul_sum]; simp_rw [sq]
    rw [sum_bits3_bilinear_eq_zero_K z₀ z₁ z₂ z₃ z₀ z₁ z₂ z₃, mul_zero]
  simp only [Finset.sum_add_distrib, h1, h2, h3, add_zero, zero_mul]

theorem split01K_mul (A B : K[X]) :
    split0K (A * B) = split0K A * split0K B + Polynomial.X * (split1K A * split1K B) ∧
    split1K (A * B) = split0K A * split1K B + split1K A * split0K B := by
  have hA := frobenius_split_exists_K A
  have hB := frobenius_split_exists_K B
  have heq : (split0K (A * B)) ^ 2 + Polynomial.X * (split1K (A * B)) ^ 2 =
      (split0K A * split0K B + Polynomial.X * (split1K A * split1K B)) ^ 2 +
      Polynomial.X * (split0K A * split1K B + split1K A * split0K B) ^ 2 := by
    rw [← frobenius_split_exists_K (A * B), CharTwo.add_sq, CharTwo.add_sq]
    conv_lhs => rw [hA, hB]
    ring
  exact frobenius_split_unique_K heq

theorem splitPairK_sq_mul (R Q : K[X]) :
    splitPairK (R ^ 2 * Q) = (R * split0K Q, R * split1K Q) := by
  have heq : (split0K (R ^ 2 * Q)) ^ 2 + Polynomial.X * (split1K (R ^ 2 * Q)) ^ 2 =
      (R * split0K Q) ^ 2 + Polynomial.X * (R * split1K Q) ^ 2 := by
    rw [← frobenius_split_exists_K (R ^ 2 * Q)]
    conv_lhs => rw [frobenius_split_exists_K Q]
    ring
  obtain ⟨h0, h1⟩ := frobenius_split_unique_K heq
  exact Prod.ext h0 h1

theorem dLocalK_mul_of_dvd {P s M : K[X]} [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (hPM : P ∣ M) :
    dLocalK P (s * M) = etaLocalK P s * dLocalK P M := by
  have hsq : (dLocalK P (s * M)) ^ 2 = (etaLocalK P s * dLocalK P M) ^ 2 := by
    rw [mul_pow, etaLocalK_sq]
    unfold dLocalK
    rw [← map_pow, ← map_pow, ← derivative_eq_split1K_sq, ← derivative_eq_split1K_sq,
      Polynomial.derivative_mul, map_add, map_mul, map_mul,
      AdjoinRoot.mk_eq_zero.mpr hPM, mul_zero, zero_add]
  have h0 : (dLocalK P (s * M) + etaLocalK P s * dLocalK P M) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
  exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp (eq_zero_of_pow_eq_zero h0)

theorem etaLocalK_mul (P A B : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    etaLocalK P (A * B) = etaLocalK P A * etaLocalK P B := by
  have hsq : (etaLocalK P (A * B)) ^ 2 = (etaLocalK P A * etaLocalK P B) ^ 2 := by
    rw [mul_pow, etaLocalK_sq, etaLocalK_sq, etaLocalK_sq, map_mul]
  have h0 : (etaLocalK P (A * B) + etaLocalK P A * etaLocalK P B) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
  exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp (eq_zero_of_pow_eq_zero h0)

theorem etaLocalK_one (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    etaLocalK P 1 = 1 := by
  have hsq : (etaLocalK P 1) ^ 2 = (1 : AdjoinRoot P) ^ 2 := by
    rw [etaLocalK_sq, map_one, one_pow]
  have h0 : (etaLocalK P 1 + 1) ^ 2 = 0 := by
    rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
  exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp (eq_zero_of_pow_eq_zero h0)

theorem etaLocalK_zero (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    etaLocalK P 0 = 0 := by
  have hsq : (etaLocalK P 0) ^ 2 = 0 := by rw [etaLocalK_sq, map_zero]
  exact eq_zero_of_pow_eq_zero hsq

/-- Multiplicative inverse of `s` modulo `P^2`. -/
noncomputable def invModSqK (s P : K[X]) : K[X] :=
  bezoutCofK s (P ^ 2)

omit [Fintype K] [CharP K 2] in
theorem invModSqK_spec {s P : K[X]} (hcop : IsCoprime s P) :
    P ^ 2 ∣ s * invModSqK s P - 1 :=
  bezoutCofK_spec (hcop.pow_right (n := 2))

/-- Quadratic gauge phase (ZMod 2 valued) for multiplicative dilation `s * frobNormMapK x + b`. -/
noncomputable def dilQuadPhaseK (P M_target s w : K[X]) (x : K[X] × K[X]) : ZMod 2 :=
  if hIrr : Irreducible P then
    let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    let D := dLocalK P M_target
    let δ := etaLocalK P s
    let α := AdjoinRoot.mk P (split1K s) / δ
    let z := poleCoordK P x + etaLocalK P w
    let Y := AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K w) + sigmaRootK P * D
    trEF2 P (dilQuadTermK D α z Y)
  else 0

/-- Every quadratic dilation gauge phase has ANF degree `≤ 2`. -/
theorem anf2_dilQuadPhaseK (P M_target s w : K[X]) :
    ANFDegLeK 2 (dilQuadPhaseK P M_target s w) := by
  intro ds x
  unfold dilQuadPhaseK
  split_ifs with hIrr
  · let _ : Fact (Irreducible P) := ⟨hIrr⟩
    let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
    let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
    rw [← map_sum (trEF2 P)]
    have hterm : ∀ ε : Fin 3 → Bool,
        dilQuadTermK (dLocalK P M_target) (AdjoinRoot.mk P (split1K s) / etaLocalK P s)
          (poleCoordK P (x + ∑ i : Fin 3, if ε i then ds i else 0) + etaLocalK P w)
          (AdjoinRoot.mk P (x + ∑ i : Fin 3, if ε i then ds i else 0).2 +
            AdjoinRoot.mk P (split1K w) + sigmaRootK P * dLocalK P M_target) =
        dilQuadTermK (dLocalK P M_target) (AdjoinRoot.mk P (split1K s) / etaLocalK P s)
          ((poleCoordK P x + etaLocalK P w) +
            (if ε 0 then poleCoordK P (ds 0) else 0) +
            (if ε 1 then poleCoordK P (ds 1) else 0) +
            (if ε 2 then poleCoordK P (ds 2) else 0))
          ((AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K w) + sigmaRootK P * dLocalK P M_target) +
            (if ε 0 then AdjoinRoot.mk P (ds 0).2 else 0) +
            (if ε 1 then AdjoinRoot.mk P (ds 1).2 else 0) +
            (if ε 2 then AdjoinRoot.mk P (ds 2).2 else 0)) := fun ε => by
      have hp_ite : ∀ (b : Bool) (d : K[X] × K[X]),
          poleCoordK P (if b then d else 0) = if b then poleCoordK P d else 0 := fun b d => by
        cases b <;> simp [poleCoordK]
      have hs_ite : ∀ (b : Bool) (d : K[X] × K[X]),
          AdjoinRoot.mk P (if b then d else (0 : K[X] × K[X])).2 =
            if b then AdjoinRoot.mk P d.2 else 0 := fun b d => by cases b <;> simp
      rw [Fin.sum_univ_three]
      congr 1
      · rw [poleCoordK_add, poleCoordK_add, poleCoordK_add, hp_ite, hp_ite, hp_ite]; ring
      · simp only [Prod.snd_add, map_add, hs_ite]; ring
    simp_rw [hterm]
    rw [sum_bits3_dilQuadTermK_eq_zero, map_zero]
  · simp

/-- Single-factor multiplicative-dilated local character at prime `P`. -/
noncomputable def chiDilMulPK (M_i s b P : K[X]) (x : K[X] × K[X]) : ℤ :=
  chiMultiPK M_i {0} P (splitPairK (s * frobNormMapK x + b))

/-- **Multiplicative-Dilation Gauge Invariance Theorem over General `K`**:
at every irreducible `P ∤ s` with `P ∣ M_i`, whenever `dLocalK P M_target * etaLocalK P s = dLocalK P M_i`
and `P^2 ∣ s * w + b`, we have
`chiDilMulPK M_i s b P x = chiMultiPK M_target {w} P x * signZ2 (dilQuadPhaseK P M_target s w x)`. -/
theorem chiDilMulPK_eq_undilated_mul_quad {P M_i M_target s b w : K[X]}
    (hIrr : Irreducible P) (hPns : ¬ (P ∣ s))
    (hDrel : let _ : Fact (Irreducible P) := ⟨hIrr⟩
      let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      dLocalK P M_target * etaLocalK P s = dLocalK P M_i)
    (hw : P ^ 2 ∣ s * w + b)
    (x : K[X] × K[X]) :
    chiDilMulPK M_i s b P x =
      chiMultiPK M_target {w} P x * signZ2 (dilQuadPhaseK P M_target s w x) := by
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  set A := s * frobNormMapK x + b
  set δ := etaLocalK P s
  have hδ0 : δ ≠ 0 := fun h0 => hPns (AdjoinRoot.mk_eq_zero.mp (by
    dsimp only [δ] at h0; rw [← etaLocalK_sq P s, h0, zero_pow (by decide)]))
  have hPswb : P ∣ s * w + b := dvd_trans ⟨P, sq P⟩ hw
  have hbw_mk : AdjoinRoot.mk P b = AdjoinRoot.mk P s * AdjoinRoot.mk P w := by
    have h0 := AdjoinRoot.mk_eq_zero.mpr hPswb
    rw [map_add, map_mul] at h0
    exact ((add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp h0).symm
  have hbw_eta : etaLocalK P b = δ * etaLocalK P w := by
    have hsq : (etaLocalK P b) ^ 2 = (δ * etaLocalK P w) ^ 2 := by
      rw [mul_pow, etaLocalK_sq, etaLocalK_sq, etaLocalK_sq, hbw_mk]
    have h0 : (etaLocalK P b + δ * etaLocalK P w) ^ 2 = 0 := by
      rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
    exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp (eq_zero_of_pow_eq_zero h0)
  have hpc_A : poleCoordK P (splitPairK A) = δ * (poleCoordK P x + etaLocalK P w) := by
    have hsq : (poleCoordK P (splitPairK A)) ^ 2 = (δ * (poleCoordK P x + etaLocalK P w)) ^ 2 := by
      rw [poleCoordK_sq, frobNormMapK_splitPairK, mul_pow, CharTwo.add_sq,
        etaLocalK_sq, poleCoordK_sq, etaLocalK_sq]
      dsimp only [A]; rw [map_add, map_mul, hbw_mk]; ring
    have h0 : (poleCoordK P (splitPairK A) + δ * (poleCoordK P x + etaLocalK P w)) ^ 2 = 0 := by
      rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
    exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp (eq_zero_of_pow_eq_zero h0)
  have hpole_iff : poleCoordK P (splitPairK A) ∈ poleSetK P {0} ↔ poleCoordK P x ∈ poleSetK P {w} := by
    simp only [poleSetK, Finset.image_singleton, Finset.mem_singleton, hpc_A, etaLocalK_zero,
      mul_eq_zero, or_iff_right hδ0, add_eq_zero_iff_eq_K]
  unfold chiDilMulPK chiMultiPK dilQuadPhaseK
  rw [dite_eq_left hIrr, dite_eq_left hIrr, dite_eq_left hIrr]
  unfold chiMultiPKaux
  by_cases hp : poleCoordK P x ∈ poleSetK P {w}
  · rw [ite_eq_left (hpole_iff.mpr hp), ite_eq_left hp, zero_mul]
  · rw [ite_eq_right (fun h => hp (hpole_iff.mp h)), ite_eq_right hp,
      Finset.sum_singleton, Finset.sum_singleton, ← signZ2_add]
    congr 1
    have hz0 : poleCoordK P x + etaLocalK P w ≠ 0 := fun h0 =>
      hp (by simp only [poleSetK, Finset.image_singleton, Finset.mem_singleton]; exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp h0)
    have hbw_sp1 : AdjoinRoot.mk P (split1K b) = AdjoinRoot.mk P (split1K (s * w)) := by
      obtain ⟨q, hq⟩ := hw
      have hder := congrArg Polynomial.derivative hq
      have hderP2 : Polynomial.derivative (P ^ 2) = 0 := by
        rw [sq, Polynomial.derivative_mul, mul_comm (Polynomial.derivative P) P, add_self_polyK]
      rw [Polynomial.derivative_add] at hder
      conv_rhs at hder => rw [Polynomial.derivative_mul, hderP2, zero_mul, zero_add]
      rw [derivative_eq_split1K_sq, derivative_eq_split1K_sq] at hder
      have hmk := congrArg (AdjoinRoot.mk P) hder
      rw [map_add, map_mul, map_pow, map_pow, map_pow, AdjoinRoot.mk_self, zero_pow (by decide), zero_mul] at hmk
      have h0 : (AdjoinRoot.mk P (split1K (s * w)) + AdjoinRoot.mk P (split1K b)) ^ 2 = 0 := by
        rw [CharTwo.add_sq]; exact hmk
      exact ((add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp (eq_zero_of_pow_eq_zero h0)).symm
    have hsp1_A : AdjoinRoot.mk P (split1K A) =
        δ * (AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K w)) +
        AdjoinRoot.mk P (split1K s) * (poleCoordK P x + etaLocalK P w) := by
      have h1 : split1K A = split0K s * x.2 + split1K s * x.1 + split1K b := by
        dsimp only [A]
        have hadd := congrArg Prod.snd (splitPairK_add (s * frobNormMapK x) b)
        change split1K (s * frobNormMapK x + b) = split1K (s * frobNormMapK x) + split1K b at hadd
        rw [hadd, (split01K_mul s (frobNormMapK x)).2]
        have hsx := splitPairK_frobNormMapK x
        have hs0 : split0K (frobNormMapK x) = x.1 := congrArg Prod.fst hsx
        have hs1 : split1K (frobNormMapK x) = x.2 := congrArg Prod.snd hsx
        rw [hs0, hs1]
      have h2 : AdjoinRoot.mk P (split1K (s * w)) =
          AdjoinRoot.mk P (split0K s) * AdjoinRoot.mk P (split1K w) +
          AdjoinRoot.mk P (split1K s) * AdjoinRoot.mk P (split0K w) := by
        rw [(split01K_mul s w).2, map_add, map_mul, map_mul]
      rw [h1, map_add, map_add, map_mul, map_mul, hbw_sp1, h2]
      have h2e : (2 : AdjoinRoot P) = 0 := by simpa using CharP.cast_eq_zero (AdjoinRoot P) 2
      have hx1 : AdjoinRoot.mk P x.1 = poleCoordK P x + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P x.2 := by
        have hpc : poleCoordK P x = AdjoinRoot.mk P x.1 + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P x.2 := rfl
        linear_combination -hpc - (sigmaRootK P) ^ 2 * AdjoinRoot.mk P x.2 * h2e
      have hw0 : AdjoinRoot.mk P (split0K w) = etaLocalK P w + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K w) := by
        have het : etaLocalK P w = AdjoinRoot.mk P (split0K w) + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K w) := rfl
        linear_combination -het - (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K w) * h2e
      have hδeq : δ = AdjoinRoot.mk P (split0K s) + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (split1K s) := rfl
      rw [hx1, hw0, hδeq]; ring
    unfold localPhiSimpleK
    rw [← map_add (trEF2 P)]
    congr 1
    set D := dLocalK P M_target
    set z := poleCoordK P x + etaLocalK P w
    set Y := AdjoinRoot.mk P x.2 + AdjoinRoot.mk P (split1K w) + sigmaRootK P * D
    set α := AdjoinRoot.mk P (split1K s) / δ
    have hsp00 : split0K (0 : K[X]) = 0 := by simp [split0K]
    have hsp10 : split1K (0 : K[X]) = 0 := by simp [split1K]
    have hnum : AdjoinRoot.mk P ((splitPairK A).2 + split1K 0) + sigmaRootK P * dLocalK P M_i =
        δ * (Y + α * z) := by
      change AdjoinRoot.mk P (split1K A + split1K 0) + sigmaRootK P * dLocalK P M_i = _
      rw [hsp10, add_zero, hsp1_A, ← hDrel]
      dsimp only [Y, α, z, D]; field_simp [hδ0]; ring
    have hden : (dLocalK P M_i) ^ 2 *
        (AdjoinRoot.mk P ((splitPairK A).1 + split0K 0) +
          (sigmaRootK P) ^ 2 * AdjoinRoot.mk P ((splitPairK A).2 + split1K 0)) =
        δ ^ 3 * (D ^ 2 * z) := by
      rw [hsp00, hsp10, add_zero, add_zero]
      have hpc' : AdjoinRoot.mk P (splitPairK A).1 + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (splitPairK A).2 = δ * z := hpc_A
      rw [hpc', ← hDrel]; dsimp only [D]; ring
    have hrhs : (AdjoinRoot.mk P (x.2 + split1K w) + sigmaRootK P * D) ^ 3 /
        (D ^ 2 * (AdjoinRoot.mk P (x.1 + split0K w) + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (x.2 + split1K w))) =
        Y ^ 3 / (D ^ 2 * z) := by
      have h1 : AdjoinRoot.mk P (x.2 + split1K w) + sigmaRootK P * D = Y := by
        dsimp only [Y]; rw [map_add]
      have h2 : AdjoinRoot.mk P (x.1 + split0K w) + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P (x.2 + split1K w) = z := by
        dsimp only [z]; unfold poleCoordK etaLocalK; simp only [map_add]; ring
      rw [h1, h2]
    rw [hnum, hden, hrhs, ← char2_cube_expand_div_K D α z Y hz0]
    field_simp [hδ0]

/-- Periodicity of `chiSingleHcanK M_i 0 (splitPairK (s * frobNormMapK x + b))` under `R`-shifts. -/
theorem chiSingleHcanK_dil_periodic {R M_i s b : K[X]} (hsqfR : sqfullPartK M_i ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    chiSingleHcanK M_i 0 (splitPairK (s * frobNormMapK (x.1 + R * t₁, x.2 + R * t₂) + b)) =
      chiSingleHcanK M_i 0 (splitPairK (s * frobNormMapK x + b)) := by
  have hfn : frobNormMapK (x.1 + R * t₁, x.2 + R * t₂) =
      frobNormMapK x + R ^ 2 * frobNormMapK (t₁, t₂) := by
    unfold frobNormMapK; dsimp only; rw [CharTwo.add_sq, CharTwo.add_sq]; ring
  rw [hfn, mul_add, show s * frobNormMapK x + s * (R ^ 2 * frobNormMapK (t₁, t₂)) + b =
    (s * frobNormMapK x + b) + R ^ 2 * (s * frobNormMapK (t₁, t₂)) by ring,
    splitPairK_add, splitPairK_sq_mul]
  exact chiSingleHcanK_periodic hsqfR (splitPairK (s * frobNormMapK x + b)) _
    (dvd_mul_right R _) (dvd_mul_right R _)

/-- Periodicity of `chiDilMulPK M_i s b P` under `R`-shifts whenever `P ∣ R`. -/
theorem chiDilMulPK_periodic {R M_i s b P : K[X]} (hPm : P.Monic) (hPR : P ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    chiDilMulPK M_i s b P (x.1 + R * t₁, x.2 + R * t₂) = chiDilMulPK M_i s b P x := by
  have hfn : frobNormMapK (x.1 + R * t₁, x.2 + R * t₂) =
      frobNormMapK x + R ^ 2 * frobNormMapK (t₁, t₂) := by
    unfold frobNormMapK; dsimp only; rw [CharTwo.add_sq, CharTwo.add_sq]; ring
  unfold chiDilMulPK
  rw [hfn, mul_add, show s * frobNormMapK x + s * (R ^ 2 * frobNormMapK (t₁, t₂)) + b =
    (s * frobNormMapK x + b) + R ^ 2 * (s * frobNormMapK (t₁, t₂)) by ring,
    splitPairK_add, splitPairK_sq_mul, chiMultiPK_modByMonic M_i {0} hPm,
    chiMultiPK_modByMonic M_i {0} hPm (splitPairK _)]
  simp only [Prod.fst_add, Prod.snd_add, Polynomial.add_modByMonic,
    (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mpr (dvd_mul_of_dvd_left hPR _), add_zero]

/-! ## §3. Generic Multi-Factor Dilated CRT + VdC Engine -/

/-- Generic multi-factor dilated sub-box system covering Step 1 (Even/Odd) and Step 2 (Even/Odd). -/
structure DilatedSubBoxSystemK (K : Type*) [Field K] [Fintype K] [CharP K 2] where
  J : ℕ
  hJ : 1 ≤ J
  α : ℕ
  β : ℕ
  hbal : α = β ∨ α = β + 1
  j₀ : ℕ
  M : Fin J → K[X]
  s : Fin J → K[X]
  b : Fin J → K[X]
  ε : Fin J → ℤ
  hMm : ∀ j, (M j).Monic
  hε : ∀ j, |ε j| = 1
  hsingle : ∀ x ∈ subBoxK α β 0, ∀ j : Fin J,
    muK ((s j * frobNormMapK x + b j) ^ 2 + Polynomial.X * (M j) ^ 2) =
      ε j * chiSingleHcanK (M j) 0 (splitPairK (s j * frobNormMapK x + b j)) *
        ∏ P ∈ irredSuppK (sqfreePartK (M j)), chiDilMulPK (M j) (s j) (b j) P x
  R : K[X]
  hRm : R.Monic
  hRdeg : 2 * R.natDegree + 2 ≤ α + β
  hsqfR : ∀ j, sqfullPartK (M j) ∣ R
  hPR_s : ∀ j, ∀ P : K[X], P.Monic → Irreducible P → ¬ (P ∣ R) → ¬ (P ∣ s j)
  hcompat : ∀ P : K[X], ∀ (hIrr : Irreducible P), P.Monic → ¬ (P ∣ R) →
    ∀ j₁ j₂ : Fin J, P ∈ irredSuppK (sqfreePartK (M j₁)) → P ∈ irredSuppK (sqfreePartK (M j₂)) →
      let _ : Fact (Irreducible P) := ⟨hIrr⟩
      let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      dLocalK P (M j₁) * etaLocalK P (s j₂) = dLocalK P (M j₂) * etaLocalK P (s j₁)
  hsep : ∀ P : K[X], P.Monic → Irreducible P → ¬ (P ∣ R) →
    ∀ j₁ j₂ : Fin J, j₁ ≠ j₂ → P ∈ irredSuppK (sqfreePartK (M j₁)) →
      P ∈ irredSuppK (sqfreePartK (M j₂)) → ¬ (P ∣ s j₂ * b j₁ + s j₁ * b j₂)
  T : Finset K[X]
  hTsub : T ⊆ (Finset.univ.biUnion (fun j : Fin J => irredSuppK (sqfreePartK (M j)))).filter
    (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ R))
  hTge : (α + β + 1) / 2 ≤ ∑ P ∈ T, P.natDegree
  hTlt : (∑ P ∈ T, P.natDegree) < α + β
  hT1 : 1 ≤ ∑ P ∈ T, P.natDegree
  hrest_cap : ∀ P ∈ ((Finset.univ.biUnion (fun j : Fin J => irredSuppK (sqfreePartK (M j)))).filter
    (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ R))) \ T, P.natDegree + j₀ ≤ α + β

namespace DilatedSubBoxSystemK

noncomputable def largePrimes (sys : DilatedSubBoxSystemK K) : Finset K[X] :=
  (Finset.univ.biUnion (fun j : Fin sys.J => irredSuppK (sqfreePartK (sys.M j)))).filter
    (fun P => sys.j₀ < P.natDegree ∧ ¬ (P ∣ sys.R))

noncomputable def Bs (sys : DilatedSubBoxSystemK K) : List K[X] :=
  greedyBinPackK (sys.α + sys.β - sys.j₀) (sys.largePrimes \ sys.T).toList

noncomputable def Qstar (sys : DilatedSubBoxSystemK K) : K[X] :=
  ∏ P ∈ sys.T, P

noncomputable def Rfull (sys : DilatedSubBoxSystemK K) : K[X] :=
  sys.R

noncomputable def activeIdx (sys : DilatedSubBoxSystemK K) (P : K[X]) : Finset (Fin sys.J) :=
  Finset.univ.filter (fun j => P ∈ irredSuppK (sqfreePartK (sys.M j)))

noncomputable def wOf (sys : DilatedSubBoxSystemK K) (P : K[X]) (j : Fin sys.J) : K[X] :=
  sys.b j * invModSqK (sys.s j) P

noncomputable def compM (sys : DilatedSubBoxSystemK K) (P : K[X]) : K[X] :=
  if hne : (sys.activeIdx P).Nonempty then
    let j₀ := Classical.choose hne
    sys.M j₀ * invModSqK (sys.s j₀) P
  else 1

noncomputable def compU (sys : DilatedSubBoxSystemK K) (P : K[X]) : Finset K[X] :=
  (sys.activeIdx P).image (sys.wOf P)

noncomputable def fR (sys : DilatedSubBoxSystemK K) (x : K[X] × K[X]) : ℤ :=
  ∏ j : Fin sys.J,
    chiSingleHcanK (sys.M j) 0 (splitPairK (sys.s j * frobNormMapK x + sys.b j)) *
    ∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => P ∣ sys.R),
      chiDilMulPK (sys.M j) (sys.s j) (sys.b j) P x

noncomputable def psi (sys : DilatedSubBoxSystemK K) (x : K[X] × K[X]) : ZMod 2 :=
  ∑ j : Fin sys.J,
    ∑ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
      dilQuadPhaseK P (sys.compM P) (sys.s j) (sys.wOf P j) x

end DilatedSubBoxSystemK

omit [Fintype K] [CharP K 2] in
theorem prod_monic_primes_irredSuppK_eq_31b (S : Finset K[X])
    (hS : ∀ P ∈ S, P.Monic ∧ Prime P) :
    irredSuppK (∏ P ∈ S, P) = S := by
  have hPm : (∏ P ∈ S, P).Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => (hS P hP).1)
  ext P; rw [mem_irredSuppK_iff hPm.ne_zero]
  constructor
  · rintro ⟨hPmon, hPirr, hdvd⟩
    have hPpr : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr
    have hex : ∃ Q ∈ S, P ∣ Q := by
      clear hPm
      induction S using Finset.induction_on with
      | empty => simp at hdvd; exact absurd (isUnit_of_dvd_one hdvd) hPpr.not_isUnit
      | insert a s ha ih =>
        rw [Finset.prod_insert ha] at hdvd
        rcases hPpr.dvd_or_dvd hdvd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨Q, hQ, hPQ⟩ := ih (fun x hx => hS x (Finset.mem_insert_of_mem hx)) h2
          exact ⟨Q, Finset.mem_insert_of_mem hQ, hPQ⟩
    obtain ⟨Q, hQ, hPQ⟩ := hex
    rw [monic_prime_dvd_prime_eq hPmon (hS Q hQ).1 hPpr (hS Q hQ).2 hPQ]; exact hQ
  · intro hP
    exact ⟨(hS P hP).1, (hS P hP).2.irreducible, Finset.dvd_prod_of_mem _ hP⟩

private theorem dilated_system_all_large_of_not_R (sys : DilatedSubBoxSystemK K)
    (hsmallR : ∀ j : Fin sys.J, ∀ P ∈ irredSuppK (sqfreePartK (sys.M j)), P.natDegree ≤ sys.j₀ → P ∣ sys.R)
    (j : Fin sys.J) :
    (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)) =
      sys.largePrimes.filter (fun P => P ∈ irredSuppK (sqfreePartK (sys.M j))) := by
  ext P; simp only [DilatedSubBoxSystemK.largePrimes, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hP, hPnR⟩
    have hgt : sys.j₀ < P.natDegree := by
      by_contra hle; push Not at hle; exact hPnR (hsmallR j P hP hle)
    exact ⟨⟨⟨j, hP⟩, hgt, hPnR⟩, hP⟩
  · rintro ⟨⟨_, _, hPnR⟩, hP⟩; exact ⟨hP, hPnR⟩

private theorem chiProdK_mul_cop_31b (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK compM compU (A * B) x = chiProdK compM compU A x * chiProdK compM compU B x := by
  unfold chiProdK
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    exact (prime_of_mem_irredSuppK hPA).not_isUnit (hcop.isUnit_of_dvd'
      ((mem_irredSuppK_iff hA.ne_zero).mp hPA).2.2 ((mem_irredSuppK_iff hB.ne_zero).mp hPB).2.2)
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (hA.mul hB).ne_zero,
      mem_irredSuppK_iff hA.ne_zero, mem_irredSuppK_iff hB.ne_zero]
    constructor
    · rintro ⟨hPm, hPi, hd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPi).dvd_or_dvd hd with h1 | h2
      · exact Or.inl ⟨hPm, hPi, h1⟩
      · exact Or.inr ⟨hPm, hPi, h2⟩
    · rintro (⟨hPm, hPi, h1⟩ | ⟨hPm, hPi, h2⟩)
      · exact ⟨hPm, hPi, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPi, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

private theorem chiProdK_list_prod_31b (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBm : ∀ B ∈ Bs, B.Monic) (hBpw : Bs.Pairwise IsCoprime) :
    chiProdK compM compU Bs.prod x = ∏ r : Fin Bs.length, chiProdK compM compU (Bs[r.1]) x := by
  have hlist : chiProdK compM compU Bs.prod x = (Bs.map (fun B => chiProdK compM compU B x)).prod := by
    induction Bs with
    | nil =>
      simp only [List.prod_nil, List.map_nil, chiProdK]
      have h1 : irredSuppK (1 : K[X]) = ∅ := by
        ext P; simp only [Finset.notMem_empty, iff_false]; intro hP
        exact (prime_of_mem_irredSuppK hP).not_dvd_one ((mem_irredSuppK_iff one_ne_zero).mp hP).2.2
      rw [h1, Finset.prod_empty]
    | cons B rest ih =>
      rcases List.pairwise_cons.mp hBpw with ⟨hBr, hpw⟩
      have hBmon := hBm B List.mem_cons_self
      have hrm : rest.prod.Monic := by
        have aux : ∀ l : List K[X], (∀ Q ∈ l, Q.Monic) → l.prod.Monic := fun l => by
          induction l with
          | nil => intro _; exact Polynomial.monic_one
          | cons a t iht => intro h; exact (h a List.mem_cons_self).mul (iht (fun Q hQ => h Q (List.mem_cons_of_mem a hQ)))
        exact aux rest (fun Q hQ => hBm Q (List.mem_cons_of_mem B hQ))
      have hcop : IsCoprime B rest.prod := by
        have aux : ∀ l : List K[X], (∀ Q ∈ l, IsCoprime B Q) → IsCoprime B l.prod := fun l => by
          induction l with
          | nil => intro _; exact isCoprime_one_right
          | cons a t iht => intro h; exact (h a List.mem_cons_self).mul_right (iht (fun Q hQ => h Q (List.mem_cons_of_mem a hQ)))
        exact aux rest hBr
      rw [List.prod_cons, chiProdK_mul_cop_31b compM compU hBmon hrm hcop, List.map_cons, List.prod_cons,
        ih (fun Q hQ => hBm Q (List.mem_cons_of_mem B hQ)) hpw]
  rw [hlist, ← List.prod_ofFn]
  congr 1
  apply List.ext_getElem (by simp) (fun i hi _ => by simp)

/-- Build `FibreSplitDataK` from a `DilatedSubBoxSystemK` and prove the twisted VdC power bound. -/
theorem dilated_subbox_avg_le_pow {t_max M_cnt A E_A m K_gap : ℕ}
    (sys : DilatedSubBoxSystemK K)
    (hsmallR : ∀ j : Fin sys.J, ∀ P ∈ irredSuppK (sqfreePartK (sys.M j)), P.natDegree ≤ sys.j₀ → P ∣ sys.R)
    (hM_cnt : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    (ht : sys.Bs.length ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hsumB : (∑ r : Fin sys.Bs.length, (irredSuppK (sys.Bs[r.1])).card) ≤ M_cnt * m)
    (hωm : (irredSuppK sys.Qstar).card ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(sys.j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((sys.α + sys.β - 2 * sys.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      ((irredSuppK sys.Qstar).card ≤ 2 ∧ K_gap ≤ (sys.α + sys.β) - sys.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ sys.α + sys.β ∧ (sys.α + sys.β) / 6 - 1 ≤ (sys.α + sys.β) - sys.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (sys.J : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ sys.j₀ ∧
        (qK K : ℝ) ^ (-(((sys.α + sys.β) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    |(∑ x ∈ subBoxK sys.α sys.β 0,
        ((∏ j : Fin sys.J, muK ((sys.s j * frobNormMapK x + sys.b j) ^ 2 + Polynomial.X * (sys.M j) ^ 2) : ℤ) : ℝ))| /
      (qK K : ℝ) ^ (sys.α + sys.β) ≤
      vdcPowConst t_max sys.J M_cnt / (m : ℝ) ^ A := by
  have hS_mon : ∀ P ∈ sys.largePrimes, P.Monic := fun P hP => by
    obtain ⟨j, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    exact monic_of_mem_irredSuppK hPm
  have hS_pr : ∀ P ∈ sys.largePrimes, Prime P := fun P hP => by
    obtain ⟨j, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
    exact prime_of_mem_irredSuppK hPm
  have hS_gt : ∀ P ∈ sys.largePrimes, sys.j₀ < P.natDegree := fun P hP => (Finset.mem_filter.mp hP).2.1
  have hS_nR : ∀ P ∈ sys.largePrimes, ¬ (P ∣ sys.R) := fun P hP => (Finset.mem_filter.mp hP).2.2
  have hPs_mem : ∀ P ∈ (sys.largePrimes \ sys.T).toList, P ∈ sys.largePrimes \ sys.T := fun P hP => Finset.mem_toList.mp hP
  have hPs_mon : ∀ P ∈ (sys.largePrimes \ sys.T).toList, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPs_mem P hP)).1
  have hPs_pr : ∀ P ∈ (sys.largePrimes \ sys.T).toList, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPs_mem P hP)).1
  have hQmon : sys.Qstar.Monic := Polynomial.monic_prod_of_monic sys.T _ (fun P hP => hS_mon P (sys.hTsub hP))
  have hQirred : irredSuppK sys.Qstar = sys.T :=
    prod_monic_primes_irredSuppK_eq_31b sys.T (fun P hP => ⟨hS_mon P (sys.hTsub hP), hS_pr P (sys.hTsub hP)⟩)
  have hQdeg : sys.Qstar.natDegree = ∑ P ∈ sys.T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic sys.T _ (fun P hP => hS_mon P (sys.hTsub hP))
  have hQsqf : Squarefree sys.Qstar := by
    unfold DilatedSubBoxSystemK.Qstar
    have hgen : ∀ S : Finset K[X], (∀ P ∈ S, P.Monic ∧ Prime P) → Squarefree (∏ P ∈ S, P) := fun S => by
      induction S using Finset.induction_on with
      | empty => intro _; rw [Finset.prod_empty]; exact squarefree_one
      | insert a s ha ih =>
        intro hS; rw [Finset.prod_insert ha]
        have haP := hS a (Finset.mem_insert_self a s)
        have hsP : ∀ P ∈ s, P.Monic ∧ Prime P := fun P hP => hS P (Finset.mem_insert_of_mem hP)
        have hcop : IsCoprime a (∏ P ∈ s, P) := IsCoprime.prod_right (fun P hP =>
          haP.2.irreducible.coprime_iff_not_dvd.mpr (fun hd =>
            ha ((monic_prime_dvd_prime_eq haP.1 (hsP P hP).1 haP.2 (hsP P hP).2 hd) ▸ hP)))
        intro x hx
        by_contra hnu
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, zero_mul, zero_dvd_iff] at hx
          exact mul_ne_zero haP.1.ne_zero (Finset.prod_ne_zero_iff.mpr (fun P hP => (hsP P hP).1.ne_zero)) hx
        obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hx0
        have hp_pr : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
        have hp2 : p * p ∣ a * ∏ P ∈ s, P := dvd_trans (mul_dvd_mul hp_dvd hp_dvd) hx
        rcases hp_pr.dvd_or_dvd (dvd_trans (dvd_mul_right p p) hp2) with hpa | hpb
        · have hnotb : ¬ p ∣ ∏ P ∈ s, P := fun hpb => hp_irr.not_isUnit (hcop.isUnit_of_dvd' hpa hpb)
          have hcop_pb : IsCoprime p (∏ P ∈ s, P) := hp_irr.coprime_iff_not_dvd.mpr hnotb
          exact hp_irr.not_isUnit (haP.2.irreducible.squarefree p ((hcop_pb.mul_left hcop_pb).dvd_of_dvd_mul_right hp2))
        · have hnota : ¬ p ∣ a := fun hpa => hp_irr.not_isUnit (hcop.isUnit_of_dvd' hpa hpb)
          have hcop_pa : IsCoprime p a := hp_irr.coprime_iff_not_dvd.mpr hnota
          exact hp_irr.not_isUnit (ih hsP p ((hcop_pa.mul_left hcop_pa).dvd_of_dvd_mul_left hp2))
    exact hgen sys.T (fun P hP => ⟨hS_mon P (sys.hTsub hP), hS_pr P (sys.hTsub hP)⟩)
  have hP_props : ∀ (P : K[X]) (hP : P ∈ sys.largePrimes),
      P ∣ sys.compM P ∧ ¬ (P ^ 2 ∣ sys.compM P) ∧ (sys.compU P).Nonempty ∧ (sys.compU P).card ≤ sys.J ∧
      (∀ u₁ ∈ sys.compU P, ∀ u₂ ∈ sys.compU P, u₁ ≠ u₂ → ¬ (P ∣ u₁ + u₂)) ∧
      Set.InjOn (sys.wOf P) (sys.activeIdx P : Set (Fin sys.J)) ∧
      ∀ j ∈ sys.activeIdx P,
        (let _ : Fact (Irreducible P) := ⟨(hS_pr P hP).irreducible⟩
         let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
         let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
         dLocalK P (sys.compM P) * etaLocalK P (sys.s j) = dLocalK P (sys.M j)) ∧
        P ^ 2 ∣ sys.s j * sys.wOf P j + sys.b j := by
    intro P hP
    have hPm := hS_mon P hP; have hPpr := hS_pr P hP; have hPirr := hPpr.irreducible; have hPnR := hS_nR P hP
    have hne : (sys.activeIdx P).Nonempty := by
      obtain ⟨j, _, hPj⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hP).1
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hPj⟩⟩
    set j₀ := Classical.choose hne
    have hj₀ : j₀ ∈ sys.activeIdx P := Classical.choose_spec hne
    have hPj₀ : P ∈ irredSuppK (sqfreePartK (sys.M j₀)) := (Finset.mem_filter.mp hj₀).2
    have hPns : ∀ j : Fin sys.J, ¬ (P ∣ sys.s j) := fun j => sys.hPR_s j P hPm hPirr hPnR
    have hcop_s : ∀ j : Fin sys.J, IsCoprime (sys.s j) P := fun j => (hPirr.coprime_iff_not_dvd.mpr (hPns j)).symm
    have hw_sq : ∀ j : Fin sys.J, P ^ 2 ∣ sys.s j * sys.wOf P j + sys.b j := fun j => by
      unfold DilatedSubBoxSystemK.wOf
      have hspec := invModSqK_spec (hcop_s j)
      have heq : sys.s j * (sys.b j * invModSqK (sys.s j) P) + sys.b j =
          sys.b j * (sys.s j * invModSqK (sys.s j) P - 1) := by
        rw [sub_eq_add_polyK]; ring
      rw [heq]; exact dvd_mul_of_dvd_right hspec _
    have hinv_nd : ¬ (P ∣ invModSqK (sys.s j₀) P) := fun hd => by
      have h1 : P ∣ sys.s j₀ * invModSqK (sys.s j₀) P - 1 := dvd_trans ⟨P, sq P⟩ (invModSqK_spec (hcop_s j₀))
      have h2 : P ∣ (1 : K[X]) := by
        have heq : (1 : K[X]) = sys.s j₀ * invModSqK (sys.s j₀) P - (sys.s j₀ * invModSqK (sys.s j₀) P - 1) := by ring
        rw [heq]; exact dvd_sub (dvd_mul_of_dvd_right hd _) h1
      exact hPpr.not_dvd_one h2
    have hcompM_eq : sys.compM P = sys.M j₀ * invModSqK (sys.s j₀) P := by
      unfold DilatedSubBoxSystemK.compM; exact dite_eq_left hne
    have hP1 : P ∣ sys.M j₀ := ((mem_irredSuppK_iff (sys.hMm j₀).ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hPj₀).1).2.2
    have hP2 : ¬ (P ^ 2 ∣ sys.M j₀) := fun h2 => by
      have hm1 := (mem_irredSuppK_sqfreePartK.mp hPj₀).2
      have hm2 := (pow_dvd_iff_multK_le hPm hPpr (sys.hMm j₀).ne_zero 2).mp h2; omega
    have hMc1 : P ∣ sys.compM P := by rw [hcompM_eq]; exact dvd_mul_of_dvd_left hP1 _
    have hMc2 : ¬ (P ^ 2 ∣ sys.compM P) := by
      rw [hcompM_eq]; intro h2
      have hcop_inv : IsCoprime (P ^ 2) (invModSqK (sys.s j₀) P) :=
        (hPirr.coprime_iff_not_dvd.mpr hinv_nd).pow_left
      exact hP2 (hcop_inv.dvd_of_dvd_mul_right h2)
    have hsep_w : ∀ j₁ ∈ sys.activeIdx P, ∀ j₂ ∈ sys.activeIdx P, j₁ ≠ j₂ →
        ¬ (P ∣ sys.wOf P j₁ + sys.wOf P j₂) := fun j₁ hj₁ j₂ hj₂ hne12 hd => by
      have h1 : P ∣ sys.s j₁ * sys.wOf P j₁ + sys.b j₁ := dvd_trans ⟨P, sq P⟩ (hw_sq j₁)
      have h2 : P ∣ sys.s j₂ * sys.wOf P j₂ + sys.b j₂ := dvd_trans ⟨P, sq P⟩ (hw_sq j₂)
      have hsum : sys.s j₂ * sys.b j₁ + sys.s j₁ * sys.b j₂ =
          sys.s j₂ * (sys.s j₁ * sys.wOf P j₁ + sys.b j₁) +
          sys.s j₁ * (sys.s j₂ * sys.wOf P j₂ + sys.b j₂) +
          sys.s j₁ * sys.s j₂ * (sys.wOf P j₁ + sys.wOf P j₂) := by
        have h2p : (2 : K[X]) = 0 := two_eq_zero_polyK
        linear_combination -(sys.s j₁ * sys.s j₂ * sys.wOf P j₁ + sys.s j₁ * sys.s j₂ * sys.wOf P j₂) * h2p
      have hPcross : P ∣ sys.s j₂ * sys.b j₁ + sys.s j₁ * sys.b j₂ := by
        rw [hsum]
        exact dvd_add (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)) (dvd_mul_of_dvd_right hd _)
      exact sys.hsep P hPm hPirr hPnR j₁ j₂ hne12 (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 hPcross
    have hinj : Set.InjOn (sys.wOf P) (sys.activeIdx P : Set (Fin sys.J)) := fun j₁ hj₁ j₂ hj₂ heq => by
      by_contra hne12
      exact hsep_w j₁ hj₁ j₂ hj₂ hne12 (by rw [heq, add_self_polyK]; exact dvd_zero P)
    refine ⟨hMc1, hMc2, Finset.Nonempty.image hne _,
      Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)),
      fun u₁ hu₁ u₂ hu₂ hne12 => ?_, hinj, fun j hj => ⟨?_, hw_sq j⟩⟩
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hu₂
      exact hsep_w j₁ hj₁ j₂ hj₂ (fun heq => hne12 (heq ▸ rfl))
    · let _ : Fact (Irreducible P) := ⟨hPirr⟩
      let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
      let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
      have hηinv : etaLocalK P (invModSqK (sys.s j₀) P) * etaLocalK P (sys.s j₀) = 1 := by
        rw [← etaLocalK_mul, mul_comm]
        have hmk : AdjoinRoot.mk P (sys.s j₀ * invModSqK (sys.s j₀) P) = 1 := by
          have h0 := AdjoinRoot.mk_eq_zero.mpr (dvd_trans ⟨P, sq P⟩ (invModSqK_spec (hcop_s j₀)))
          rwa [map_sub, map_one, sub_eq_zero] at h0
        have hsq : (etaLocalK P (sys.s j₀ * invModSqK (sys.s j₀) P)) ^ 2 = 1 ^ 2 := by
          rw [etaLocalK_sq, hmk, one_pow]
        have h0 : (etaLocalK P (sys.s j₀ * invModSqK (sys.s j₀) P) + 1) ^ 2 = 0 := by
          rw [CharTwo.add_sq, hsq, CharTwo.add_self_eq_zero]
        exact (add_eq_zero_iff_eq_K (K := AdjoinRoot P)).mp (eq_zero_of_pow_eq_zero h0)
      have hD0 : dLocalK P (sys.compM P) = etaLocalK P (invModSqK (sys.s j₀) P) * dLocalK P (sys.M j₀) := by
        rw [hcompM_eq, mul_comm, dLocalK_mul_of_dvd hP1]
      have hηs0 : etaLocalK P (sys.s j₀) ≠ 0 := fun h0 => hPns j₀ (AdjoinRoot.mk_eq_zero.mp (by
        rw [← etaLocalK_sq P (sys.s j₀), h0, zero_pow (by decide)]))
      have hrel := sys.hcompat P hPirr hPm hPnR j₀ j hPj₀ (Finset.mem_filter.mp hj).2
      apply mul_right_cancel₀ hηs0
      calc dLocalK P (sys.compM P) * etaLocalK P (sys.s j) * etaLocalK P (sys.s j₀)
          = (etaLocalK P (invModSqK (sys.s j₀) P) * etaLocalK P (sys.s j₀)) *
              (dLocalK P (sys.M j₀) * etaLocalK P (sys.s j)) := by rw [hD0]; ring
        _ = dLocalK P (sys.M j) * etaLocalK P (sys.s j₀) := by rw [hηinv, one_mul, hrel]
  have hfR_abs : ∀ x, |sys.fR x| ≤ 1 := fun x => by
    unfold DilatedSubBoxSystemK.fR
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => by
      rw [abs_mul, Finset.abs_prod]
      have h1 := abs_chiSingleHcanK_le_one (sys.M j) 0 (splitPairK (sys.s j * frobNormMapK x + sys.b j))
      have h2 : (∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => P ∣ sys.R),
          |chiDilMulPK (sys.M j) (sys.s j) (sys.b j) P x|) ≤ 1 :=
        (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun P _ => abs_chiMultiPK_le_one _ _ _ _)).trans_eq Finset.prod_const_one
      exact (mul_le_mul h1 h2 (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) zero_le_one).trans_eq (mul_one 1))).trans_eq
      Finset.prod_const_one
  have hfR_inv : ∀ x t₁ t₂, sys.fR (x.1 + sys.R * t₁, x.2 + sys.R * t₂) = sys.fR x := fun x t₁ t₂ => by
    unfold DilatedSubBoxSystemK.fR
    refine Finset.prod_congr rfl (fun j _ => congrArg₂ (· * ·)
      (chiSingleHcanK_dil_periodic (sys.hsqfR j) x t₁ t₂)
      (Finset.prod_congr rfl (fun P hP => by
        have hm := Finset.mem_filter.mp hP
        exact chiDilMulPK_periodic (monic_of_mem_irredSuppK hm.1) hm.2 x t₁ t₂)))
  have hBs_mon : ∀ B ∈ sys.Bs, B.Monic := greedyBinPackK_monic hPs_mon
  have hBs_cap : ∀ B ∈ sys.Bs, B.natDegree ≤ sys.α + sys.β - sys.j₀ :=
    greedyBinPackK_cap hPs_mon (fun P hP => by
      have := sys.hrest_cap P (hPs_mem P hP); omega)
  have hBs_sub : ∀ B ∈ sys.Bs, irredSuppK B ⊆ sys.largePrimes \ sys.T := fun B hB P hP =>
    hPs_mem P (greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP)
  have hBs_pw' : sys.Bs.Pairwise IsCoprime := by
    have hpw_ps : (sys.largePrimes \ sys.T).toList.Pairwise IsCoprime := by
      refine List.pairwise_iff_getElem.mpr (fun i j hi hj hij => ?_)
      have hP := hPs_mem _ (List.getElem_mem hi); have hQ := hPs_mem _ (List.getElem_mem hj)
      have hPm := hS_mon _ (Finset.mem_sdiff.mp hP).1; have hPpr := hS_pr _ (Finset.mem_sdiff.mp hP).1
      have hQm := hS_mon _ (Finset.mem_sdiff.mp hQ).1; have hQpr := hS_pr _ (Finset.mem_sdiff.mp hQ).1
      refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
      have heq := monic_prime_dvd_prime_eq hPm hQm hPpr hQpr hd
      have hnd := (sys.largePrimes \ sys.T).nodup_toList
      have hne := (List.nodup_iff_injective_getElem.mp hnd).ne (show (⟨i, hi⟩ : Fin _) ≠ ⟨j, hj⟩ by intro h; exact (ne_of_lt hij) (congrArg Fin.val h))
      exact hne heq
    exact greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (sys.largePrimes \ sys.T).nodup_toList
  have hcopRQ : IsCoprime sys.R sys.Qstar := by
    unfold DilatedSubBoxSystemK.Qstar
    refine IsCoprime.prod_right (fun P hP => ((hS_pr P (sys.hTsub hP)).irreducible.coprime_iff_not_dvd.mpr
      (hS_nR P (sys.hTsub hP))).symm)
  have hcopBQ : ∀ r : Fin sys.Bs.length, IsCoprime (sys.Bs[r.1]) sys.Qstar := fun r => by
    unfold DilatedSubBoxSystemK.Qstar
    refine IsCoprime.prod_right (fun Q hQ => ?_)
    refine (greedyBinPackK_isCoprime_of_all (fun P hP => ?_) _ (List.getElem_mem r.2))
    have hPm := hPs_mon P hP; have hPpr := hPs_pr P hP
    have hQm := hS_mon Q (sys.hTsub hQ); have hQpr := hS_pr Q (sys.hTsub hQ)
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    have heq := monic_prime_dvd_prime_eq hPm hQm hPpr hQpr hd
    exact (Finset.mem_sdiff.mp (hPs_mem P hP)).2 (heq ▸ hQ)
  let data : FibreSplitDataK K :=
    { α := sys.α
      β := sys.β
      hbal := sys.hbal
      x₀ := 0
      L := sys.J
      t := sys.Bs.length
      j₀ := sys.j₀
      R := sys.R
      B := fun r => sys.Bs[r.1]
      Qstar := sys.Qstar
      fR := sys.fR
      compM := sys.compM
      compU := sys.compU
      hRm := sys.hRm
      hRdegA := by have := sys.hRdeg; have := sys.hbal; omega
      hRdegB := by have := sys.hRdeg; have := sys.hbal; omega
      hfR_abs := hfR_abs
      hfR_inv := hfR_inv
      hBm := fun r => hBs_mon _ (List.getElem_mem r.2)
      hBdeg := fun r => by
        have hc := hBs_cap _ (List.getElem_mem r.2)
        have hTlt := sys.hTlt
        have hTge := sys.hTge
        have hjle : sys.j₀ ≤ sys.α + sys.β := by
          obtain ⟨P, hPT⟩ : sys.T.Nonempty := by
            rcases Finset.eq_empty_or_nonempty sys.T with hT0 | hTne
            · have := sys.hT1; simp [hT0] at this
            · exact hTne
          have := hS_gt P (sys.hTsub hPT)
          have hPsum : P.natDegree ≤ ∑ Q ∈ sys.T, Q.natDegree :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) hPT
          omega
        omega
      hQmon := hQmon
      hQsqf := hQsqf
      hQdegA := by rw [hQdeg]; have := sys.hTge; have := sys.hbal; omega
      hQdegB := by rw [hQdeg]; have := sys.hTge; have := sys.hbal; omega
      hQdeg_lt := by rw [hQdeg]; exact sys.hTlt
      hQdeg1 := by rw [hQdeg]; exact sys.hT1
      hcopRQ := hcopRQ
      hcopBQ := hcopBQ
      hQ_good := fun P hP => by
        rw [hQirred] at hP
        have hp := hP_props P (sys.hTsub hP)
        exact ⟨hp.1, hp.2.1, hS_gt P (sys.hTsub hP), hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
      hB_U := fun r P hP =>
        (hP_props P (Finset.mem_sdiff.mp (hBs_sub _ (List.getElem_mem r.2) hP)).1).2.2.2.1 }
  have hΨ_anf : ANFDegLeK 2 sys.psi :=
    anf_finset_sum31 Finset.univ _ (fun j _ =>
      anf_finset_sum31 _ _ (fun P _ => anf2_dilQuadPhaseK P (sys.compM P) (sys.s j) (sys.wOf P j)))
  have hpt_eq : ∀ x ∈ subBoxK sys.α sys.β 0,
      (∏ j : Fin sys.J, muK ((sys.s j * frobNormMapK x + sys.b j) ^ 2 + Polynomial.X * (sys.M j) ^ 2)) =
      (∏ j : Fin sys.J, sys.ε j) *
        (data.fR x * (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x) *
          chiProdK data.compM data.compU data.Qstar x * signZ2 (sys.psi x)) := by
    intro x hx
    have hper_j : ∀ j : Fin sys.J,
        muK ((sys.s j * frobNormMapK x + sys.b j) ^ 2 + Polynomial.X * (sys.M j) ^ 2) =
        sys.ε j *
          (chiSingleHcanK (sys.M j) 0 (splitPairK (sys.s j * frobNormMapK x + sys.b j)) *
            ∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => P ∣ sys.R),
              chiDilMulPK (sys.M j) (sys.s j) (sys.b j) P x) *
          (∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
              chiMultiPK (sys.compM P) {sys.wOf P j} P x) *
          (∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
              signZ2 (dilQuadPhaseK P (sys.compM P) (sys.s j) (sys.wOf P j) x)) := fun j => by
      rw [sys.hsingle x hx j]
      have hsp := (Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (sys.M j)))
        (fun P => P ∣ sys.R) (fun P => chiDilMulPK (sys.M j) (sys.s j) (sys.b j) P x)).symm
      rw [hsp]
      have hgauge : (∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
            chiDilMulPK (sys.M j) (sys.s j) (sys.b j) P x) =
          (∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
            chiMultiPK (sys.compM P) {sys.wOf P j} P x) *
          (∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
            signZ2 (dilQuadPhaseK P (sys.compM P) (sys.s j) (sys.wOf P j) x)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl (fun P hP => ?_)
        have hPlp : P ∈ sys.largePrimes := by
          rw [dilated_system_all_large_of_not_R sys hsmallR j] at hP
          exact (Finset.mem_filter.mp hP).1
        have hPj : j ∈ sys.activeIdx P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hP).1⟩
        have hpp := (hP_props P hPlp).2.2.2.2.2.2 j hPj
        exact chiDilMulPK_eq_undilated_mul_quad (hS_pr P hPlp).irreducible
          (sys.hPR_s j P (hS_mon P hPlp) (hS_pr P hPlp).irreducible (hS_nR P hPlp)) hpp.1 hpp.2 x
      rw [hgauge]; ring
    simp_rw [hper_j]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    have hpsi_eq : (∏ j : Fin sys.J,
          ∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
            signZ2 (dilQuadPhaseK P (sys.compM P) (sys.s j) (sys.wOf P j) x)) =
        signZ2 (sys.psi x) := by
      unfold DilatedSubBoxSystemK.psi
      rw [← prod_signZ2_K]
      exact Finset.prod_congr rfl (fun j _ => prod_signZ2_K _ _)
    have hchi_eq : (∏ j : Fin sys.J,
          ∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
            chiMultiPK (sys.compM P) {sys.wOf P j} P x) =
        (∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x) *
          chiProdK data.compM data.compU data.Qstar x := by
      have hrew : (∏ j : Fin sys.J,
            ∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
              chiMultiPK (sys.compM P) {sys.wOf P j} P x) =
          ∏ P ∈ sys.largePrimes, chiMultiPK (sys.compM P) (sys.compU P) P x := by
        have hstep1 : ∀ j : Fin sys.J,
            (∏ P ∈ (irredSuppK (sqfreePartK (sys.M j))).filter (fun P => ¬ (P ∣ sys.R)),
              chiMultiPK (sys.compM P) {sys.wOf P j} P x) =
            ∏ P ∈ sys.largePrimes, if P ∈ irredSuppK (sqfreePartK (sys.M j)) then
              chiMultiPK (sys.compM P) {sys.wOf P j} P x else 1 := fun j => by
          rw [dilated_system_all_large_of_not_R sys hsmallR j, Finset.prod_filter]
        simp_rw [hstep1]; rw [Finset.prod_comm]
        refine Finset.prod_congr rfl (fun P hP => ?_)
        rw [← Finset.prod_filter]
        change (∏ j ∈ sys.activeIdx P, chiMultiPK (sys.compM P) {sys.wOf P j} P x) = _
        have hpp := hP_props P hP
        rw [← prod_chiMultiPK_singleton (sys.compM P) hpp.2.2.1 P x]
        unfold DilatedSubBoxSystemK.compU
        exact (Finset.prod_image (f := fun u => chiMultiPK (sys.compM P) {u} P x)
          (fun j₁ hj₁ j₂ hj₂ heq => hpp.2.2.2.2.2.1 hj₁ hj₂ heq)).symm
      rw [hrew]
      have hBs_prod_eq : sys.Bs.prod = ∏ P ∈ sys.largePrimes \ sys.T, P := by
        unfold DilatedSubBoxSystemK.Bs
        rw [greedyBinPackK_prod, Finset.prod_toList]
      have hBs_irred : irredSuppK sys.Bs.prod = sys.largePrimes \ sys.T := by
        rw [hBs_prod_eq]
        exact prod_monic_primes_irredSuppK_eq_31b _ (fun P hP =>
          ⟨hS_mon P (Finset.mem_sdiff.mp hP).1, hS_pr P (Finset.mem_sdiff.mp hP).1⟩)
      have hpart : (∏ P ∈ sys.largePrimes, chiMultiPK (sys.compM P) (sys.compU P) P x) =
          (∏ P ∈ sys.largePrimes \ sys.T, chiMultiPK (sys.compM P) (sys.compU P) P x) *
          (∏ P ∈ sys.T, chiMultiPK (sys.compM P) (sys.compU P) P x) :=
        (Finset.prod_sdiff sys.hTsub).symm
      rw [hpart, ← hBs_irred, ← hQirred]
      change chiProdK sys.compM sys.compU sys.Bs.prod x * chiProdK sys.compM sys.compU sys.Qstar x = _
      rw [chiProdK_list_prod_31b sys.compM sys.compU x hBs_mon hBs_pw']
    rw [hpsi_eq, hchi_eq]
    change (∏ j : Fin sys.J, sys.ε j) * data.fR x *
        ((∏ r : Fin data.t, chiProdK data.compM data.compU (data.B r) x) *
          chiProdK data.compM data.compU data.Qstar x) * signZ2 (sys.psi x) = _
    ring
  have hsum_eq : |(∑ x ∈ subBoxK sys.α sys.β 0,
      ((∏ j : Fin sys.J, muK ((sys.s j * frobNormMapK x + sys.b j) ^ 2 + Polynomial.X * (sys.M j) ^ 2) : ℤ) : ℝ))| =
      |(subBoxTwistedSumK data sys.psi : ℝ)| := by
    have hε1 : |(∏ j : Fin sys.J, sys.ε j : ℤ)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun j _ => sys.hε j)
    have h1 : (∑ x ∈ subBoxK sys.α sys.β 0,
        ((∏ j : Fin sys.J, muK ((sys.s j * frobNormMapK x + sys.b j) ^ 2 + Polynomial.X * (sys.M j) ^ 2) : ℤ) : ℝ)) =
        ((∏ j : Fin sys.J, sys.ε j : ℤ) : ℝ) * (subBoxTwistedSumK data sys.psi : ℝ) := by
      unfold subBoxTwistedSumK; rw [Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hpt_eq x hx]; push_cast; ring
    rw [h1, abs_mul, show |((∏ j : Fin sys.J, sys.ε j : ℤ) : ℝ)| = 1 by exact_mod_cast hε1, one_mul]
  rw [hsum_eq]
  exact subBoxTwistedSumK_avg_le_pow (t_max := t_max) (M_cnt := M_cnt) (A := A) (E_A := E_A)
    (m := m) (K_gap := K_gap) data hΨ_anf sys.hJ hM_cnt hm1 ht hE
    (fun r P hP => hS_gt P (Finset.mem_sdiff.mp (hBs_sub _ (List.getElem_mem r.2) hP)).1)
    hsumB hωm hj0 hRterm hbranch

end GeneralChar2Field

end Char2Chowla.Part31b
