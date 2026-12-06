import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part9KernelMomentAndFullSpace
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part23a2PartialFractionAndKernelMoment
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset BigOperators

namespace Char2Chowla.Part23a3

/-!
# Part 23a3: Real-Exponent Divisor-Moment Bound (Lemma 3.2) over `(ZMod 2)[X]`

This module unconditionally proves Lemma 3.2 for ALL real exponents `A ≥ 1` (in particular
`A = √(6s)` for arbitrary even orders `2s`) via truncated negative-binomial ODE multiplicativity
modulo `X^{d'+1}`:

* `monicIrredLe` — the finite set of monic irreducibles of degree `≤ N` over `𝔽₂`.
* `prod_one_sub_irred_coeff_eq` — `∏_{deg P ≤ N} (1 - X^{deg P}) ≡ 1 - 2 X (mod X^{N+1})`.
* `binomPoly_mul_coeff_eq` — multiplicativity `B_{N, A}(1 - f) · B_{N, A}(1 - g) ≡ B_{N, A}(1 - fg)`.
* `sum_rpow_omega_monicDeg_le_risingBinom` — `∑_{F ∈ M_{d'}} A^{ω(F)} ≤ risingBinom A d' · 2^{d'}`.
* `risingBinom_le_exp_mul_rpow` — `risingBinom A d' ≤ exp(A - 1) · (d' + 1)^{A - 1}`.
* `sum_rpow_omega_monicDeg` — `∑_{F ∈ M_{d'}} A^{ω(F)} ≤ exp(A - 1) · (d' + 1)^{A - 1} · 2^{d'}`.
-/

private lemma mem_degreeLT_of_natDegree_lt {k : ℕ} {p : (ZMod 2)[X]} (h : p.natDegree < k) :
    p ∈ Polynomial.degreeLT (ZMod 2) k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma natDegree_lt_of_mem_degreeLT {k : ℕ} {p : (ZMod 2)[X]} (hk : 1 ≤ k)
    (h : p ∈ Polynomial.degreeLT (ZMod 2) k) : p.natDegree < k := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp; omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.mem_degreeLT.mp h)

/-- Rising binomial coefficient `C(A + e - 1, e) = (∏_{j<e} (A + j)) / e!`. -/
noncomputable def risingBinom (A : ℝ) (e : ℕ) : ℝ :=
  (∏ j ∈ Finset.range e, (A + (j : ℝ))) / (e.factorial : ℝ)

lemma risingBinom_zero (A : ℝ) : risingBinom A 0 = 1 := by simp [risingBinom]

lemma risingBinom_nonneg {A : ℝ} (hA : 0 ≤ A) (e : ℕ) : 0 ≤ risingBinom A e := by
  unfold risingBinom
  exact div_nonneg (Finset.prod_nonneg fun j _ => by positivity) (by positivity)

lemma risingBinom_succ_mul (A : ℝ) (e : ℕ) :
    risingBinom A (e + 1) * ((e + 1 : ℕ) : ℝ) = risingBinom A e * (A + (e : ℝ)) := by
  unfold risingBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  have hf : ((e.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have he1 : ((e + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Truncated negative-binomial polynomial `B_{N, A}(h) = ∑_{e=0}^N risingBinom A e · h^e`. -/
noncomputable def binomPoly (N : ℕ) (A : ℝ) (h : ℝ[X]) : ℝ[X] :=
  ∑ e ∈ Finset.range (N + 1), Polynomial.C (risingBinom A e) * h ^ e

private lemma coeff_pow_eq_zero_of_coeff_zero {h : ℝ[X]} (hh : h.coeff 0 = 0) :
    ∀ k n : ℕ, n < k → (h ^ k).coeff n = 0 := by
  intro k
  induction k with
  | zero => intro _ hn; omega
  | succ k _ =>
    intro n hn
    obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.mpr hh
    rw [mul_pow, mul_comm (Polynomial.X ^ (k + 1)), Polynomial.coeff_mul_X_pow']
    simp [show ¬ (k + 1 ≤ n) by omega]

private lemma binomPoly_coeff_zero (N : ℕ) (A : ℝ) {h : ℝ[X]} (hh : h.coeff 0 = 0) :
    (binomPoly N A h).coeff 0 = 1 := by
  unfold binomPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simp [risingBinom_zero]
  · intro e _ he0
    rw [Polynomial.coeff_C_mul, coeff_pow_eq_zero_of_coeff_zero hh e 0 (Nat.pos_of_ne_zero he0), mul_zero]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0

private lemma binomPoly_ode (N : ℕ) (A : ℝ) {f : ℝ[X]} (hf : f.coeff 0 = 1) :
    ∀ n < N, (f * derivative (binomPoly N A (1 - f)) +
      Polynomial.C A * derivative f * binomPoly N A (1 - f)).coeff n = 0 := by
  set h := 1 - f
  have hh : h.coeff 0 = 0 := by simp [h, hf]
  have hf_eq : f = 1 - h := by simp [h]
  have hdf : derivative f = -derivative h := by rw [hf_eq, derivative_sub, derivative_one, zero_sub]
  have hdF : derivative (binomPoly N A h) =
      derivative h * ∑ j ∈ Finset.range N, Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ j := by
    unfold binomPoly
    rw [derivative_sum, Finset.sum_range_succ', pow_zero, mul_one, derivative_C, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivative_C_mul, derivative_pow, Nat.add_sub_cancel]
    have hC : Polynomial.C (risingBinom A (j + 1)) * Polynomial.C ((j + 1 : ℕ) : ℝ) =
        Polynomial.C (risingBinom A j * (A + (j : ℝ))) := by rw [← map_mul, risingBinom_succ_mul A j]
    calc Polynomial.C (risingBinom A (j + 1)) * (Polynomial.C ((j + 1 : ℕ) : ℝ) * h ^ j * derivative h)
        = (Polynomial.C (risingBinom A (j + 1)) * Polynomial.C ((j + 1 : ℕ) : ℝ)) * (h ^ j * derivative h) := by ring
      _ = derivative h * (Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ j) := by rw [hC]; ring
  have htele : (1 - h) * (∑ j ∈ Finset.range N, Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ j) -
      Polynomial.C A * binomPoly N A h =
      -Polynomial.C (risingBinom A N * ((N : ℝ) + A)) * h ^ N := by
    have hsplit : (1 - h) * (∑ j ∈ Finset.range N, Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ j) =
        (∑ j ∈ Finset.range N, Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ j) -
        (∑ j ∈ Finset.range N, Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ (j + 1)) := by
      rw [sub_mul, one_mul, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    have hshift : (∑ j ∈ Finset.range N, Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ (j + 1)) =
        (∑ j ∈ Finset.range (N + 1), Polynomial.C (risingBinom A j * (j : ℝ)) * h ^ j) := by
      rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j _ => by rw [← risingBinom_succ_mul A j]
    have hB : Polynomial.C A * binomPoly N A h =
        ∑ j ∈ Finset.range (N + 1), Polynomial.C (risingBinom A j * A) * h ^ j := by
      unfold binomPoly; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← map_mul, mul_comm A]
    have h1 : (∑ j ∈ Finset.range (N + 1), Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ j) -
        (∑ j ∈ Finset.range (N + 1), Polynomial.C (risingBinom A j * (j : ℝ)) * h ^ j) -
        (∑ j ∈ Finset.range (N + 1), Polynomial.C (risingBinom A j * A) * h ^ j) = 0 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hc : risingBinom A j * (A + (j : ℝ)) - risingBinom A j * (j : ℝ) - risingBinom A j * A = 0 := by ring
      calc Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ j -
            Polynomial.C (risingBinom A j * (j : ℝ)) * h ^ j -
            Polynomial.C (risingBinom A j * A) * h ^ j
          = Polynomial.C (risingBinom A j * (A + (j : ℝ)) - risingBinom A j * (j : ℝ) -
              risingBinom A j * A) * h ^ j := by rw [map_sub, map_sub]; ring
        _ = 0 := by rw [hc, map_zero, zero_mul]
    rw [hsplit, hshift, hB]
    have hlast := Finset.sum_range_succ (fun j => Polynomial.C (risingBinom A j * (A + (j : ℝ))) * h ^ j) N
    rw [show risingBinom A N * ((N : ℝ) + A) = risingBinom A N * (A + (N : ℝ)) by ring]
    linear_combination h1 - hlast
  intro n hn
  have hfull : f * derivative (binomPoly N A h) + Polynomial.C A * derivative f * binomPoly N A h =
      -derivative h * Polynomial.C (risingBinom A N * ((N : ℝ) + A)) * h ^ N := by
    rw [hdF, hdf, hf_eq]; linear_combination derivative h * htele
  rw [hfull]
  obtain ⟨q, hq⟩ := pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.mpr hh) N
  rw [hq]
  have hr : -derivative h * Polynomial.C (risingBinom A N * ((N : ℝ) + A)) * (Polynomial.X ^ N * q) =
      (-derivative h * Polynomial.C (risingBinom A N * ((N : ℝ) + A)) * q) * Polynomial.X ^ N := by ring
  rw [hr, Polynomial.coeff_mul_X_pow']
  simp [show ¬ (N ≤ n) by omega]

private lemma ode_unique_mod {N : ℕ} {A : ℝ} {f U₁ U₂ : ℝ[X]} (hf : f.coeff 0 = 1)
    (h0 : U₁.coeff 0 = U₂.coeff 0)
    (hU₁ : ∀ n < N, (f * derivative U₁ + Polynomial.C A * derivative f * U₁).coeff n = 0)
    (hU₂ : ∀ n < N, (f * derivative U₂ + Polynomial.C A * derivative f * U₂).coeff n = 0) :
    ∀ n ≤ N, U₁.coeff n = U₂.coeff n := by
  set D := U₁ - U₂
  suffices hD : ∀ n ≤ N, D.coeff n = 0 by
    intro n hn; exact sub_eq_zero.mp (by rw [← Polynomial.coeff_sub]; exact hD n hn)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Polynomial.coeff_sub, h0, sub_self]
    · set m := n - 1
      have hm : m < N := by omega
      have hode : (f * derivative D + Polynomial.C A * derivative f * D).coeff m = 0 := by
        have hrew : f * derivative D + Polynomial.C A * derivative f * D =
            (f * derivative U₁ + Polynomial.C A * derivative f * U₁) -
            (f * derivative U₂ + Polynomial.C A * derivative f * U₂) := by
          dsimp only [D]; rw [derivative_sub]; ring
        rw [hrew, Polynomial.coeff_sub, hU₁ m hm, hU₂ m hm, sub_self]
      have hterm2 : (Polynomial.C A * derivative f * D).coeff m = 0 := by
        rw [Polynomial.coeff_mul]
        refine Finset.sum_eq_zero fun p hp => ?_
        have hp2 : p.2 ≤ m := by have := Finset.mem_antidiagonal.mp hp; omega
        rw [ih p.2 (by omega) (by omega), mul_zero]
      have hterm1 : (f * derivative D).coeff m = ((m + 1 : ℕ) : ℝ) * D.coeff (m + 1) := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, m)]
        · rw [hf, one_mul, Polynomial.coeff_derivative]; push_cast; ring
        · intro p hp hpne
          have hsum := Finset.mem_antidiagonal.mp hp
          have hp2 : p.2 < m := by
            by_contra hge
            exact hpne (Prod.ext (by omega) (by omega))
          rw [Polynomial.coeff_derivative, ih (p.2 + 1) (by omega) (by omega), zero_mul, mul_zero]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (zero_add m)) hnot
      rw [Polynomial.coeff_add, hterm1, hterm2, add_zero] at hode
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hres := (mul_eq_zero.mp hode).resolve_left hm1
      have hnm : m + 1 = n := by omega
      rwa [hnm] at hres

/-- Multiplicativity of `binomPoly N A (1 - f)` modulo `X^{N+1}`. -/
theorem binomPoly_mul_coeff_eq (N : ℕ) (A : ℝ) {f g : ℝ[X]}
    (hf : f.coeff 0 = 1) (hg : g.coeff 0 = 1) :
    ∀ n ≤ N, (binomPoly N A (1 - f) * binomPoly N A (1 - g)).coeff n =
      (binomPoly N A (1 - f * g)).coeff n := by
  have hfg : (f * g).coeff 0 = 1 := by rw [Polynomial.mul_coeff_zero, hf, hg, mul_one]
  refine ode_unique_mod (f := f * g) (A := A) hfg ?_ ?_ (binomPoly_ode N A hfg)
  · rw [Polynomial.mul_coeff_zero, binomPoly_coeff_zero N A (by simp [hf]),
      binomPoly_coeff_zero N A (by simp [hg]), binomPoly_coeff_zero N A (by simp [hfg]), mul_one]
  · intro n hn
    set F := binomPoly N A (1 - f); set G := binomPoly N A (1 - g)
    have hrew : f * g * derivative (F * G) + Polynomial.C A * derivative (f * g) * (F * G) =
        (g * G) * (f * derivative F + Polynomial.C A * derivative f * F) +
        (f * F) * (g * derivative G + Polynomial.C A * derivative g * G) := by
      rw [derivative_mul, derivative_mul]; ring
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    have hz1 : ∑ p ∈ Finset.antidiagonal n, (g * G).coeff p.1 *
        (f * derivative F + Polynomial.C A * derivative f * F).coeff p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [binomPoly_ode N A hf p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero]
    have hz2 : ∑ p ∈ Finset.antidiagonal n, (f * F).coeff p.1 *
        (g * derivative G + Polynomial.C A * derivative g * G).coeff p.2 = 0 :=
      Finset.sum_eq_zero fun p hp => by
        rw [binomPoly_ode N A hg p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero]
    rw [hz1, hz2, add_zero]

private lemma binomPoly_finset_prod_coeff_eq {ι : Type*} [DecidableEq ι] (N : ℕ) (A : ℝ)
    (S : Finset ι) (f : ι → ℝ[X]) (hf : ∀ i ∈ S, (f i).coeff 0 = 1) :
    ∀ n ≤ N, (∏ i ∈ S, binomPoly N A (1 - f i)).coeff n =
      (binomPoly N A (1 - ∏ i ∈ S, f i)).coeff n := by
  induction S using Finset.induction with
  | empty =>
    intro n _
    simp only [Finset.prod_empty, sub_self]
    unfold binomPoly
    rw [Polynomial.finsetSum_coeff]
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [Finset.sum_eq_single 0]
      · simp [risingBinom_zero]
      · intro e _ he0; rw [zero_pow he0, mul_zero, Polynomial.coeff_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0
    · rw [Polynomial.coeff_one, ite_eq_right (ne_of_gt hpos)]
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases Nat.eq_zero_or_pos e with rfl | he0
      · simp [Polynomial.coeff_C, ne_of_gt hpos]
      · rw [zero_pow (ne_of_gt he0), mul_zero, Polynomial.coeff_zero]
  | insert a s ha ih =>
    intro n hn
    have hfa : (f a).coeff 0 = 1 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, (f i).coeff 0 = 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_c0 : (∏ i ∈ s, f i).coeff 0 = 1 := by
      have hgen : ∀ (t : Finset ι), (∀ i ∈ t, (f i).coeff 0 = 1) → (∏ i ∈ t, f i).coeff 0 = 1 := by
        intro t
        induction t using Finset.induction with
        | empty => intro _; simp
        | insert b u hbu ihu =>
          intro hfu
          rw [Finset.prod_insert hbu, Polynomial.mul_coeff_zero,
            hfu b (Finset.mem_insert_self b u),
            ihu (fun i hi => hfu i (Finset.mem_insert_of_mem hi)), mul_one]
      exact hgen s hfs
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← binomPoly_mul_coeff_eq N A hfa hprod_c0 n hn]
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ih hfs p.2 (by have := Finset.mem_antidiagonal.mp hp; omega)]

open Classical in
/-- Finite set of all monic irreducible polynomials over `𝔽₂` of degree `≤ N`. -/
noncomputable def monicIrredLe (N : ℕ) : Finset (ZMod 2)[X] :=
  ((Finset.univ : Finset (Polynomial.degreeLT (ZMod 2) (N + 1))).image Subtype.val).filter
    (fun P => P.Monic ∧ Irreducible P)

open Classical in
lemma mem_monicIrredLe_iff {N : ℕ} {P : (ZMod 2)[X]} :
    P ∈ monicIrredLe N ↔ P.Monic ∧ Irreducible P ∧ P.natDegree ≤ N := by
  unfold monicIrredLe
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨Q, rfl⟩, hM, hIrr⟩
    exact ⟨hM, hIrr, by have := natDegree_lt_of_mem_degreeLT (by omega) Q.2; omega⟩
  · rintro ⟨hM, hIrr, hdeg⟩
    exact ⟨⟨⟨P, mem_degreeLT_of_natDegree_lt (by omega)⟩, rfl⟩, hM, hIrr⟩

open Classical in
private lemma card_monicDeg_div_eq {n : ℕ} {D : (ZMod 2)[X]} (hDm : D.Monic) (hle : D.natDegree ≤ n) :
    ((Finset.univ : Finset (Part7.MonicDeg n)).filter (fun F : Part7.MonicDeg n => D ∣ F.1)).card =
      2 ^ (n - D.natDegree) := by
  let emb : Part7.MonicDeg (n - D.natDegree) → Part7.MonicDeg n := fun Q =>
    ⟨D * Q.1, hDm.mul Q.2.1, by rw [Polynomial.natDegree_mul hDm.ne_zero Q.2.1.ne_zero, Q.2.2]; omega⟩
  have hEq : (Finset.univ : Finset (Part7.MonicDeg n)).filter (fun F : Part7.MonicDeg n => D ∣ F.1) =
      Finset.univ.image emb := by
    ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨Q, hQ⟩
      have hQne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact F.2.1.ne_zero hQ
      refine ⟨⟨Q, Part17a.monic_of_ne_zero hQne, ?_⟩, Subtype.ext hQ.symm⟩
      have := congrArg Polynomial.natDegree hQ
      rw [F.2.2, Polynomial.natDegree_mul hDm.ne_zero hQne] at this; omega
    · rintro ⟨Q, rfl⟩; exact ⟨Q.1, rfl⟩
  rw [hEq, Finset.card_image_of_injective _ (fun Q1 Q2 h =>
    Subtype.ext (mul_left_cancel₀ hDm.ne_zero (congrArg Subtype.val h))),
    Finset.card_univ, Part7.card_monic_deg_zmod2]

open Classical in
private lemma mobius_sum_powerset_eq {N n : ℕ} (hn : n ≤ N) (F : Part7.MonicDeg n) :
    (∑ T ∈ (monicIrredLe N).powerset,
      if (∏ P ∈ T, P) ∣ F.1 then (-1 : ℝ) ^ T.card else 0) = if F.1 = 1 then 1 else 0 := by
  set S := monicIrredLe N
  have hsub : Part17a.irredSupp F.1 ⊆ S := by
    intro P hP
    have ⟨hPp, hIrr, hPm, _⟩ := Part23a2.prime_mem_irredSupp_props hP
    have hPdvdF : P ∣ F.1 := (Part17a.dvd_iff_mult_pos hPp F.2.1.ne_zero).mpr
      (Part17a.mult_pos_of_mem_irredSupp hP)
    have hdeg := Polynomial.natDegree_le_of_dvd hPdvdF F.2.1.ne_zero
    rw [F.2.2] at hdeg
    exact mem_monicIrredLe_iff.mpr ⟨hPm, hIrr, by omega⟩
  have hfilt : S.powerset.filter (fun T => (∏ P ∈ T, P) ∣ F.1) = (Part17a.irredSupp F.1).powerset := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hTS, hdvd⟩ P hPT
      have hPp := Part17a.irreducible_iff_prime_zmod2.mp (mem_monicIrredLe_iff.mp (hTS hPT)).2.1
      have hPF : P ∣ F.1 := dvd_trans (Finset.dvd_prod_of_mem id hPT) hdvd
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp
        ((Part17a.dvd_iff_mult_pos hPp F.2.1.ne_zero).mp hPF))
    · intro hTF
      refine ⟨hTF.trans hsub, Finset.prod_dvd_of_coprime
        (fun P hP Q hQ hPQ => Part23a2.isCoprime_of_distinct_primes
          (Part23a2.prime_mem_irredSupp_props (hTF hP)).1
          (Part23a2.prime_mem_irredSupp_props (hTF hQ)).1 hPQ)
        (fun P hPT => (Part17a.dvd_iff_mult_pos (Part23a2.prime_mem_irredSupp_props (hTF hPT)).1
          F.2.1.ne_zero).mpr (Part17a.mult_pos_of_mem_irredSupp (hTF hPT)))⟩
  rw [← Finset.sum_filter, hfilt]
  have hbin : (∑ T ∈ (Part17a.irredSupp F.1).powerset, (-1 : ℝ) ^ T.card) =
      ∏ _P ∈ Part17a.irredSupp F.1, ((-1 : ℝ) + (1 : ℝ)) := by
    rw [Finset.prod_add]; refine Finset.sum_congr rfl fun T _ => by simp [Finset.prod_const]
  rw [hbin]
  by_cases hF1 : F.1 = 1
  · rw [ite_eq_left hF1, hF1]
    have hemp : Part17a.irredSupp (1 : (ZMod 2)[X]) = ∅ := by
      unfold Part17a.irredSupp; simp [UniqueFactorizationMonoid.normalizedFactors_one]
    rw [hemp, Finset.prod_empty]
  · rw [ite_eq_right hF1]
    have hne : (Part17a.irredSupp F.1).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h := Part17a.eq_prod_irredSupp F.2.1.ne_zero; rw [hemp, Finset.prod_empty] at h; exact hF1 h
    obtain ⟨P, hP⟩ := hne
    exact Finset.prod_eq_zero hP (by ring)

/-- **Euler-product congruence modulo `X^{N+1}`**:
`∏_{deg P ≤ N} (1 - X^{deg P}) ≡ 1 - 2 X (mod X^{N+1})`. -/
theorem prod_one_sub_irred_coeff_eq (N : ℕ) :
    ∀ n ≤ N, (∏ P ∈ monicIrredLe N, (1 - Polynomial.X ^ P.natDegree : ℝ[X])).coeff n =
      (1 - 2 * Polynomial.X : ℝ[X]).coeff n := by
  classical
  set S := monicIrredLe N
  set Pprod : ℝ[X] := ∏ P ∈ S, (1 - Polynomial.X ^ P.natDegree : ℝ[X])
  set H : ℝ[X] := ∑ k ∈ Finset.range (N + 1), Polynomial.C ((2 : ℝ) ^ k) * Polynomial.X ^ k
  have hPprod_exp : Pprod = ∑ T ∈ S.powerset,
      Polynomial.C ((-1 : ℝ) ^ T.card) * Polynomial.X ^ (∑ P ∈ T, P.natDegree) := by
    have h1 : Pprod = ∏ P ∈ S, (Polynomial.C (-1 : ℝ) * Polynomial.X ^ P.natDegree + 1) :=
      Finset.prod_congr rfl fun P _ => by rw [map_neg, map_one]; ring
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => by
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
        ← map_pow, Finset.prod_pow_eq_pow_sum]
  have hPH : ∀ n ≤ N, (Pprod * H).coeff n = if n = 0 then 1 else 0 := by
    intro n hn
    rw [hPprod_exp, Finset.sum_mul, Polynomial.finsetSum_coeff]
    have hterm : ∀ T ∈ S.powerset,
        (Polynomial.C ((-1 : ℝ) ^ T.card) * Polynomial.X ^ (∑ P ∈ T, P.natDegree) * H).coeff n =
        ∑ F : Part7.MonicDeg n, if (∏ P ∈ T, P) ∣ F.1 then (-1 : ℝ) ^ T.card else 0 := by
      intro T hT
      have hTS := Finset.mem_powerset.mp hT
      have hTmon : (∏ P ∈ T, P).Monic :=
        Polynomial.monic_prod_of_monic T id (fun P hP => (mem_monicIrredLe_iff.mp (hTS hP)).1)
      have hTdeg : (∏ P ∈ T, P).natDegree = ∑ P ∈ T, P.natDegree :=
        Polynomial.natDegree_prod_of_monic T id (fun P hP => (mem_monicIrredLe_iff.mp (hTS hP)).1)
      rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ _), Polynomial.coeff_mul_X_pow',
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      by_cases hle : (∑ P ∈ T, P.natDegree) ≤ n
      · rw [ite_eq_left hle]
        have hHc : H.coeff (n - ∑ P ∈ T, P.natDegree) = (2 : ℝ) ^ (n - ∑ P ∈ T, P.natDegree) := by
          dsimp only [H]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - ∑ P ∈ T, P.natDegree)]
          · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
          · intro k _ hk; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hk.symm, mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        rw [hHc, card_monicDeg_div_eq hTmon (by rw [hTdeg]; exact hle), hTdeg]; push_cast; rfl
      · rw [ite_eq_right hle, zero_mul]
        have hemp : (Finset.univ : Finset (Part7.MonicDeg n)).filter (fun F : Part7.MonicDeg n => (∏ P ∈ T, P) ∣ F.1) = ∅ := by
          ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hdvd; have h1 := Polynomial.natDegree_le_of_dvd hdvd F.2.1.ne_zero; rw [hTdeg, F.2.2] at h1; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm,
      Finset.sum_congr rfl (fun F _ => by convert mobius_sum_powerset_eq hn F)]
    by_cases hn0 : n = 0
    · subst hn0; rw [ite_eq_left rfl, Finset.sum_eq_single ⟨1, Polynomial.monic_one, Polynomial.natDegree_one⟩]
      · simp
      · intro F _ hFne; exact absurd (Subtype.ext (Polynomial.eq_one_of_monic_natDegree_zero F.2.1 F.2.2)) hFne
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hn0]
      refine Finset.sum_eq_zero fun F _ => ite_eq_right fun h1 => hn0 (by rw [← F.2.2, h1, Polynomial.natDegree_one])
  have h12H : ∀ n ≤ N, ((1 - 2 * Polynomial.X : ℝ[X]) * H).coeff n = if n = 0 then 1 else 0 := by
    intro n hn
    have hprod : (1 - 2 * Polynomial.X : ℝ[X]) * H =
        1 - Polynomial.C ((2 : ℝ) ^ (N + 1)) * Polynomial.X ^ (N + 1) := by
      have hgeom : (1 - 2 * Polynomial.X : ℝ[X]) * H =
          (∑ k ∈ Finset.range (N + 1), Polynomial.C ((2 : ℝ) ^ k) * Polynomial.X ^ k) -
          (∑ k ∈ Finset.range (N + 1), Polynomial.C ((2 : ℝ) ^ (k + 1)) * Polynomial.X ^ (k + 1)) := by
        dsimp only [H]; rw [sub_mul, one_mul, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ, pow_succ, map_mul, map_ofNat]; ring
      rw [hgeom, Finset.sum_range_succ', Finset.sum_range_succ]; simp only [pow_zero, map_one, mul_one]; ring
    rw [hprod, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, ite_eq_right (by omega : n ≠ N + 1), mul_zero, sub_zero]
  have hH0 : H.coeff 0 = 1 := by
    dsimp only [H]; rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hk0.symm, mul_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hdiff : ((Pprod - (1 - 2 * Polynomial.X)) * H).coeff n = 0 := by
      rw [sub_mul, Polynomial.coeff_sub, hPH n hn, h12H n hn, sub_self]
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (n, 0)] at hdiff
    · rw [hH0, mul_one, Polynomial.coeff_sub] at hdiff; exact sub_eq_zero.mp hdiff
    · intro p hp hpne
      have hsum := Finset.mem_antidiagonal.mp hp
      have hp1 : p.1 < n := by by_contra hge; exact hpne (Prod.ext (by omega) (by omega))
      rw [Polynomial.coeff_sub, ih p.1 hp1 (by omega), sub_self, zero_mul]
    · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (add_zero n)) hnot

private lemma binomPoly_irred_prod_coeff_eq (A : ℝ) (d' : ℕ) :
    (∏ P ∈ monicIrredLe d', binomPoly d' A (Polynomial.X ^ P.natDegree)).coeff d' =
      risingBinom A d' * (2 : ℝ) ^ d' := by
  set S := monicIrredLe d'
  have h1c : ∀ P ∈ S, (1 - Polynomial.X ^ P.natDegree : ℝ[X]).coeff 0 = 1 := by
    intro P hP
    have ⟨hPm, hIrr, _⟩ := mem_monicIrredLe_iff.mp hP
    have hPpos : 1 ≤ P.natDegree := by
      by_contra hlt; exact hIrr.not_isUnit (Polynomial.eq_one_of_monic_natDegree_zero hPm (by omega) ▸ isUnit_one)
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_left rfl, Polynomial.coeff_X_pow,
      ite_eq_right (by omega : 0 ≠ P.natDegree), sub_zero]
  have hprod_eq :
      (∏ P ∈ S, binomPoly d' A (Polynomial.X ^ P.natDegree)).coeff d' =
        (binomPoly d' A (2 * Polynomial.X)).coeff d' := by
    have h2 : ∏ P ∈ S, binomPoly d' A (Polynomial.X ^ P.natDegree) =
        ∏ P ∈ S, binomPoly d' A (1 - (1 - Polynomial.X ^ P.natDegree)) :=
      Finset.prod_congr rfl fun P _ => by ring_nf
    rw [h2, binomPoly_finset_prod_coeff_eq d' A S _ h1c d' (le_refl _)]
    set g1 : ℝ[X] := 1 - ∏ P ∈ S, (1 - Polynomial.X ^ P.natDegree : ℝ[X])
    set g2 : ℝ[X] := 2 * Polynomial.X
    have hg : ∀ n ≤ d', g1.coeff n = g2.coeff n := fun n hn => by
      dsimp only [g1, g2]; rw [Polynomial.coeff_sub, prod_one_sub_irred_coeff_eq d' n hn,
        Polynomial.coeff_sub]; ring
    have hpow_all : ∀ e : ℕ, ∀ n ≤ d', (g1 ^ e).coeff n = (g2 ^ e).coeff n := by
      intro e; induction e with
      | zero => intro n _; rfl
      | succ e ihe =>
        intro n hn; rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => by
          have := Finset.mem_antidiagonal.mp hp; rw [ihe p.1 (by omega), hg p.2 (by omega)]
    unfold binomPoly
    rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun e _ => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hpow_all e d' (le_refl _)]
  rw [hprod_eq]
  unfold binomPoly
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single d']
  · rw [mul_pow, show (2 : ℝ[X]) ^ d' = Polynomial.C ((2 : ℝ) ^ d') by rw [map_pow, map_ofNat],
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro e _ hed'
    rw [mul_pow, show (2 : ℝ[X]) ^ e = Polynomial.C ((2 : ℝ) ^ e) by rw [map_pow, map_ofNat],
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hed'.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d')) h

private lemma binomPoly_prod_coeff_eq_sum_vec (A : ℝ) (d' : ℕ) (S : Finset (ZMod 2)[X]) :
    (∏ P ∈ S, binomPoly d' A (Polynomial.X ^ P.natDegree)).coeff d' =
      ∑ v : (S → Fin (d' + 1)),
        if (∑ P : S, (v P : ℕ) * P.1.natDegree) = d' then ∏ P : S, risingBinom A (v P : ℕ) else 0 := by
  have hprod_S : (∏ P ∈ S, binomPoly d' A (Polynomial.X ^ P.natDegree)) =
      ∑ v : (S → Fin (d' + 1)),
        Polynomial.C (∏ P : S, risingBinom A (v P : ℕ)) *
          Polynomial.X ^ (∑ P : S, (v P : ℕ) * P.1.natDegree) := by
    have hattach : (∏ P ∈ S, binomPoly d' A (Polynomial.X ^ P.natDegree)) =
        ∏ P : S, ∑ e : Fin (d' + 1),
          Polynomial.C (risingBinom A e.1) * Polynomial.X ^ (e.1 * P.1.natDegree) := by
      rw [← Finset.prod_attach S (fun P => binomPoly d' A (Polynomial.X ^ P.natDegree))]
      refine Finset.prod_congr rfl fun P _ => ?_
      unfold binomPoly; rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun e _ => by rw [← pow_mul, mul_comm P.1.natDegree e.1]
    rw [hattach, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun v _ => by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_pow_eq_pow_sum]
  rw [hprod_S, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun v _ => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : (∑ P : S, (v P : ℕ) * P.1.natDegree) = d'
    · rw [ite_eq_left h.symm, ite_eq_left h, mul_one]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, mul_zero]

/-- **Exact binomial real-exponent divisor-moment bound (Lemma 3.2, Part 1)**:
for every real `A ≥ 1` and `d' : ℕ`,
`∑_{F ∈ MonicDeg d'} A^{ω(F)} ≤ risingBinom A d' · 2^{d'}`. -/
theorem sum_rpow_omega_monicDeg_le_risingBinom {A : ℝ} (hA : 1 ≤ A) (d' : ℕ) :
    (∑ F : Part7.MonicDeg d', A ^ (Part17a.irredSupp F.1).card) ≤
      risingBinom A d' * (2 : ℝ) ^ d' := by
  classical
  have hS_sub : ∀ F : Part7.MonicDeg d', Part17a.irredSupp F.1 ⊆ monicIrredLe d' := fun F P hP => by
    have ⟨hPp, hIrr, hPm, _⟩ := Part23a2.prime_mem_irredSupp_props hP
    have hPdvdF := (Part17a.dvd_iff_mult_pos hPp F.2.1.ne_zero).mpr (Part17a.mult_pos_of_mem_irredSupp hP)
    have hdeg := Polynomial.natDegree_le_of_dvd hPdvdF F.2.1.ne_zero
    rw [F.2.2] at hdeg; exact mem_monicIrredLe_iff.mpr ⟨hPm, hIrr, hdeg⟩
  have hS_mon : ∀ P ∈ monicIrredLe d', P.Monic := fun P hP => (mem_monicIrredLe_iff.mp hP).1
  rw [← binomPoly_irred_prod_coeff_eq A d', binomPoly_prod_coeff_eq_sum_vec A d' (monicIrredLe d')]
  generalize monicIrredLe d' = S at hS_sub hS_mon ⊢
  have hmult_le : ∀ (F : Part7.MonicDeg d') (P : (ZMod 2)[X]), Part17a.mult F.1 P ≤ d' := by
    intro F P
    by_cases hmem : P ∈ Part17a.irredSupp F.1
    · have ⟨_, _, hPm, hPdeg⟩ := Part23a2.prime_mem_irredSupp_props hmem
      have hdvd : P ^ Part17a.mult F.1 P ∣ F.1 := by
        have hfac := Part17a.eq_prod_irredSupp F.2.1.ne_zero
        have h1 : P ^ Part17a.mult F.1 P ∣ ∏ Q ∈ Part17a.irredSupp F.1, Q ^ Part17a.mult F.1 Q :=
          Finset.dvd_prod_of_mem (fun Q => Q ^ Part17a.mult F.1 Q) hmem
        exact h1.trans (dvd_of_eq hfac.symm)
      have hle := Polynomial.natDegree_le_of_dvd hdvd F.2.1.ne_zero
      rw [hPm.natDegree_pow, F.2.2] at hle
      exact (Nat.le_mul_of_pos_right _ hPdeg).trans hle
    · have h0 : Part17a.mult F.1 P = 0 :=
        Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hmem)
      omega
  let emb : Part7.MonicDeg d' → (S → Fin (d' + 1)) := fun F P =>
    ⟨Part17a.mult F.1 P.1, Nat.lt_succ_of_le (hmult_le F P.1)⟩
  have hprodF : ∀ F : Part7.MonicDeg d', F.1 = ∏ P : S, P.1 ^ (emb F P : ℕ) := fun F => by
    calc F.1 = ∏ P ∈ Part17a.irredSupp F.1, P ^ Part17a.mult F.1 P := Part17a.eq_prod_irredSupp F.2.1.ne_zero
      _ = ∏ P ∈ S, P ^ Part17a.mult F.1 P :=
          Finset.prod_subset (hS_sub F) fun P _ hnot => by
            have h0 : Part17a.mult F.1 P = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot)
            rw [h0, pow_zero]
      _ = ∏ P : S, P.1 ^ (emb F P : ℕ) := (Finset.prod_coe_sort S (fun P => P ^ Part17a.mult F.1 P)).symm
  have hemb_inj : Function.Injective emb := fun F1 F2 hEq =>
    Subtype.ext (by rw [hprodF F1, hprodF F2, hEq])
  have hemb_deg : ∀ F : Part7.MonicDeg d', (∑ P : S, (emb F P : ℕ) * P.1.natDegree) = d' := fun F => by
    have hdegF := congrArg Polynomial.natDegree (hprodF F)
    rw [F.2.2, Polynomial.natDegree_prod_of_monic _ _ (fun P _ => (hS_mon P.1 P.2).pow _)] at hdegF
    have hdeg_each : ∀ P : S, (P.1 ^ (emb F P : ℕ)).natDegree = (emb F P : ℕ) * P.1.natDegree :=
      fun P => (hS_mon P.1 P.2).natDegree_pow _
    simp_rw [hdeg_each] at hdegF
    exact hdegF.symm
  have hpt : ∀ F : Part7.MonicDeg d', A ^ (Part17a.irredSupp F.1).card ≤ ∏ P : S, risingBinom A (emb F P : ℕ) := by
    intro F
    have hprod_eq' : (∏ P : S, risingBinom A (emb F P : ℕ)) =
        ∏ P ∈ Part17a.irredSupp F.1, risingBinom A (Part17a.mult F.1 P) := by
      calc (∏ P : S, risingBinom A (emb F P : ℕ))
          = ∏ P ∈ S, risingBinom A (Part17a.mult F.1 P) :=
            Finset.prod_coe_sort S (fun P => risingBinom A (Part17a.mult F.1 P))
        _ = ∏ P ∈ Part17a.irredSupp F.1, risingBinom A (Part17a.mult F.1 P) :=
            (Finset.prod_subset (hS_sub F) fun P _ hnot => by
              have h0 : Part17a.mult F.1 P = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hnot)
              rw [h0, risingBinom_zero]).symm
    rw [hprod_eq', ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by linarith) fun P hP =>
      Part9.rising_binom_ge_base hA (Part17a.mult_pos_of_mem_irredSupp hP)
  calc (∑ F : Part7.MonicDeg d', A ^ (Part17a.irredSupp F.1).card)
      ≤ ∑ F : Part7.MonicDeg d',
          if (∑ P : S, (emb F P : ℕ) * P.1.natDegree) = d' then ∏ P : S, risingBinom A (emb F P : ℕ) else 0 :=
        Finset.sum_le_sum fun F _ => by rw [ite_eq_left (hemb_deg F)]; exact hpt F
    _ = ∑ v ∈ Finset.univ.image emb,
          if (∑ P : S, (v P : ℕ) * P.1.natDegree) = d' then ∏ P : S, risingBinom A (v P : ℕ) else 0 :=
        (Finset.sum_image
          (f := fun v : S → Fin (d' + 1) =>
            if (∑ P : S, (v P : ℕ) * P.1.natDegree) = d' then ∏ P : S, risingBinom A (v P : ℕ) else 0)
          (g := emb) (fun _ _ _ _ h => hemb_inj h)).symm
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun v => by
        split_ifs
        · exact Finset.prod_nonneg fun P _ => risingBinom_nonneg (by linarith) _
        · exact le_refl 0

/-- **Explicit upper bound on `risingBinom A d'`**:
for all real `A ≥ 1` and `d' : ℕ`, `risingBinom A d' ≤ exp (A - 1) · (d' + 1)^{A - 1}`. -/
theorem risingBinom_le_exp_mul_rpow {A : ℝ} (hA : 1 ≤ A) (d' : ℕ) :
    risingBinom A d' ≤ Real.exp (A - 1) * ((d' + 1 : ℕ) : ℝ) ^ (A - 1) := by
  rcases Nat.eq_zero_or_pos d' with rfl | hdpos
  · rw [risingBinom_zero]
    have h1 : ((0 + 1 : ℕ) : ℝ) ^ (A - 1) = 1 := by norm_num
    rw [h1, mul_one]
    exact Real.one_le_exp (by linarith)
  · have hpos : 0 < risingBinom A d' := by
      unfold risingBinom
      exact div_pos (Finset.prod_pos fun j _ => by positivity) (by positivity)
    have hprod : risingBinom A d' = ∏ j ∈ Finset.Icc 1 d', (1 + (A - 1) / (j : ℝ)) := by
      unfold risingBinom
      have hfac : (d'.factorial : ℝ) = ∏ j ∈ Finset.Icc 1 d', (j : ℝ) := by
        have h1 : (d'.factorial : ℝ) = ∏ j ∈ Finset.range d', ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_eq_prod_range_add_one d'
        rw [h1]
        refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
        · intro a _ b _ h; omega
        · intro b hb; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      have hnum : (∏ j ∈ Finset.range d', (A + (j : ℝ))) =
          ∏ j ∈ Finset.Icc 1 d', ((j : ℝ) + (A - 1)) := by
        refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
        · intro a _ b _ h; omega
        · intro b hb; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hb
          exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _; push_cast; ring
      rw [hnum, hfac, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      field_simp
    have hlog : Real.log (risingBinom A d') ≤ (A - 1) + (A - 1) * Real.log ((d' + 1 : ℕ) : ℝ) := by
      rw [hprod, Real.log_prod (fun j hj => by
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
        have h1 : 0 ≤ (A - 1) / (j : ℝ) := div_nonneg (by linarith) hjpos.le
        linarith)]
      calc ∑ j ∈ Finset.Icc 1 d', Real.log (1 + (A - 1) / (j : ℝ))
          ≤ ∑ j ∈ Finset.Icc 1 d', ((A - 1) / (j : ℝ)) := Finset.sum_le_sum fun j hj => by
            have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
            have h1 : 0 < 1 + (A - 1) / (j : ℝ) := by
              have := div_nonneg (by linarith : 0 ≤ A - 1) hjpos.le; linarith
            linarith [Real.log_le_sub_one_of_pos h1]
        _ = (A - 1) * ∑ j ∈ Finset.Icc 1 d', (1 : ℝ) / (j : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (A - 1) * (1 + Real.log d') :=
            mul_le_mul_of_nonneg_left (Part9.harmonic_le_one_add_log d' hdpos) (by linarith)
        _ ≤ (A - 1) * (1 + Real.log ((d' + 1 : ℕ) : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have := Real.log_le_log (by exact_mod_cast hdpos : (0 : ℝ) < (d' : ℝ))
              (by exact_mod_cast Nat.le_succ d' : (d' : ℝ) ≤ ((d' + 1 : ℕ) : ℝ))
            linarith
        _ = (A - 1) + (A - 1) * Real.log ((d' + 1 : ℕ) : ℝ) := by ring
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpos, Real.exp_add] at hexp
    refine hexp.trans_eq ?_
    congr 1
    rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((d' + 1 : ℕ) : ℝ)), mul_comm]

/-- **Real-exponent divisor-moment bound (Lemma 3.2)**:
for every real `A ≥ 1` (in particular `A = √(6s)`) and every `d' : ℕ`,
`∑_{F ∈ MonicDeg d'} A^{ω(F)} ≤ exp (A - 1) · (d' + 1)^{A - 1} · 2^{d'}`. -/
theorem sum_rpow_omega_monicDeg {A : ℝ} (hA : 1 ≤ A) (d' : ℕ) :
    (∑ F : Part7.MonicDeg d', A ^ (Part17a.irredSupp F.1).card) ≤
      Real.exp (A - 1) * ((d' + 1 : ℕ) : ℝ) ^ (A - 1) * (2 : ℝ) ^ d' :=
  (sum_rpow_omega_monicDeg_le_risingBinom hA d').trans
    (mul_le_mul_of_nonneg_right (risingBinom_le_exp_mul_rpow hA d') (by positivity))

end Char2Chowla.Part23a3
