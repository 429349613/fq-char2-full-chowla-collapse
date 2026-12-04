/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Kernel moments, divisor moments, Dickson assembly and the full-space analytic core

This module formalizes unconditionally the elementary and analytic
components of the "Dickson evaluation / kernel moment" section and of the "full-space"
section of the companion manuscript.

## Main results

* `quadratic_roots_card_le_two`, `char2_prod_quadratic_roots_card_le_two`:
  the per-prime `≤ 2` root count (over a finite field, and over a finite product of
  characteristic-`2` fields).
* `sum_pow_two_sub_card_eq_three_pow`: `∑_{T ⊆ S} 2^{|S| − |T|} = 3^{|S|}`.
* `kernel_moment_degree_exponent_le`: the exact exponent arithmetic
  `(k − e) + max e (d₀ − k) = max k (d₀ − e) ≤ d₀`.
* `all_c_kernel_moment_bound`: the extended all-`c` kernel-moment bound
  `∑_c |ker B_c| ≤ (1 + 3^ω) q^{d₀}`.
* `rising_binom_ge_base`, `omega_pow_le_rising_binom_prod`: the real-exponent
  divisor-moment bound.
* `nat_divisor_moment_coeff_bound`: stars-and-bars coefficient count and the induced
  domination bound for weighted factorizations.
* `squarefull_pair_degree_count_bound`, `coset_cauchy_schwarz_sqrt`,
  `dickson_cs_kernel_moment_assembly`, `admissible_euler_factor_pos`.
* `prime_count_upper_and_lower_from_mobius_sum`, `harmonic_le_one_add_log`,
  `rankin_exp_prime_sum_bound`, `char2_V2_moment_vanishing_and_const`,
  `hypercube_subspace_parseval_l1_bound`, `full_space_exponent_balancing`.
-/

namespace Char2Chowla.Part9

open scoped BigOperators

/-! ## S1. Extended all-`c` kernel-moment bound -/

/-- A nonzero quadratic over a field has at most two roots.

This is the per-prime step of the kernel-moment bound: over each prime factor `P` of the
squarefree modulus the local equation `(M₀')² U⁴ c² + (M₀')² U c + Z² ≡ 0 (mod P)` is a
non-degenerate quadratic in `c` because `P ∤ (M₀')² U⁴`, hence has at most `2` roots. -/
theorem quadratic_roots_card_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a b d : K) (ha : a ≠ 0) :
    (Finset.univ.filter (fun c : K => a * c ^ 2 + b * c + d = 0)).card ≤ 2 := by
  by_contra h
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (Nat.lt_of_not_ge h)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  have h1 : (x - y) * (a * (x + y) + b) = 0 := by linear_combination hx - hy
  have h2 : (x - z) * (a * (x + z) + b) = 0 := by linear_combination hx - hz
  have h3 : a * (x + y) + b = 0 :=
    (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hxy)
  have h4 : a * (x + z) + b = 0 :=
    (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hxz)
  have h5 : a * (y - z) = 0 := by linear_combination h3 - h4
  exact hyz (sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left ha))

/-- The per-prime `≤ 2` root count, transported across a finite product of characteristic-`2`
fields by the Chinese remainder theorem: the number of `c` in `∏ᵢ Eᵢ` whose every coordinate
solves the local quadratic is at most `2^{|ι|}`.

This is the `2^{ω(M₀/g)}` factor of the kernel-moment bound. -/
theorem char2_prod_quadratic_roots_card_le_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ i, Field (E i)] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    [∀ i, CharP (E i) 2]
    (a b d : ∀ i, E i) (ha : ∀ i, a i ≠ 0) :
    (Finset.univ.filter (fun c : ∀ i, E i => ∀ i, a i * (c i) ^ 2 + b i * (c i) + d i = 0)).card
      ≤ 2 ^ Fintype.card ι := by
  classical
  set P : ∀ i, E i → Prop := fun i x => a i * x ^ 2 + b i * x + d i = 0
  have hcard :
      (Finset.univ.filter (fun c : ∀ i, E i => ∀ i, P i (c i))).card
        = ∏ i, (Finset.univ.filter (fun x : E i => P i x)).card := by
    have hite : ∀ c : ∀ i, E i,
        (if ∀ i, P i (c i) then (1 : ℕ) else 0) = ∏ i, (if P i (c i) then 1 else 0) := by
      intro c
      by_cases hc : ∀ i, P i (c i)
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        obtain ⟨i, hi⟩ := not_forall.mp hc
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
    calc (Finset.univ.filter (fun c : ∀ i, E i => ∀ i, P i (c i))).card
        = ∑ c : ∀ i, E i, (if ∀ i, P i (c i) then (1 : ℕ) else 0) := by
            rw [Finset.card_filter]
      _ = ∑ c : ∀ i, E i, ∏ i, (if P i (c i) then 1 else 0) := by
            refine Finset.sum_congr rfl fun c _ => hite c
      _ = ∏ i, ∑ x : E i, (if P i x then 1 else 0) :=
            (Fintype.prod_sum (fun (i : ι) (x : E i) => (if P i x then (1 : ℕ) else 0))).symm
      _ = ∏ i, (Finset.univ.filter (fun x : E i => P i x)).card := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [Finset.card_filter]
  rw [hcard]
  calc ∏ i, (Finset.univ.filter (fun x : E i => P i x)).card
      ≤ ∏ _i : ι, 2 :=
        Finset.prod_le_prod fun i _ => quadratic_roots_card_le_two (a i) (b i) (d i) (ha i)
    _ = 2 ^ Fintype.card ι := by simp

/-- `∑_{T ⊆ S} 2^{|S| − |T|} = 3^{|S|}`.

Applied to the set of prime factors of the squarefree modulus this is the identity
`∑_{g ∣ M₀} 2^{ω(M₀/g)} = 3^{ω(M₀)}` used at the end of the kernel-moment proof. -/
theorem sum_pow_two_sub_card_eq_three_pow {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    (∑ T ∈ S.powerset, 2 ^ (S.card - T.card)) = 3 ^ S.card := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
    have hsub : ∀ T ∈ s.powerset, T ⊆ s := fun T hT => Finset.mem_powerset.mp hT
    have hnot : ∀ T ∈ s.powerset, a ∉ T := fun T hT hT' => ha (hsub T hT hT')
    have h1 : (∑ T ∈ s.powerset, 2 ^ (s.card + 1 - T.card))
        = 2 * ∑ T ∈ s.powerset, 2 ^ (s.card - T.card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hle : T.card ≤ s.card := Finset.card_le_card (hsub T hT)
      rw [show s.card + 1 - T.card = (s.card - T.card) + 1 by omega, pow_succ']
    have h2 : (∑ T ∈ s.powerset, 2 ^ (s.card + 1 - (insert a T).card))
        = ∑ T ∈ s.powerset, 2 ^ (s.card - T.card) := by
      refine Finset.sum_congr rfl fun T hT => ?_
      have hc : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem (hnot T hT)
      have hexp : s.card + 1 - (insert a T).card = s.card - T.card := by omega
      rw [hexp]
    rw [h1, h2, ih, pow_succ']
    ring

/-- The exponent arithmetic of the kernel-moment swap-sum:
`(k − e) + max e (d₀ − k) = max k (d₀ − e) ≤ d₀` for `1 ≤ k ≤ d₀` and `e < k`.

Here `e = deg gcd(U, M₀)`, `k` is the box dimension and `d₀ = deg M₀`. -/
theorem kernel_moment_degree_exponent_le {k d0 e : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d0) (he : e < k) :
    (k - e) + max e (d0 - k) = max k (d0 - e) ∧ max k (d0 - e) ≤ d0 := by
  omega

/-- **Extended all-`c` kernel-moment bound** (`lem:kernel-moment`), in abstract finite-set form.

Let `M₀` be squarefree of degree `d₀`, let `A₀ = 𝔽_q[T]/(M₀)` and let
`V_k = 𝔽_q[T]_{<k}` with `1 ≤ k ≤ d₀`.  Write `ω = ω(M₀)`, and for a nonzero `U ∈ V_k` put
`g(U) = gcd(U, M₀)` (a divisor of `M₀`, identified with the subset of the `ω` prime factors
dividing it) and `deg(g(U)) = deg gcd(U, M₀) < k`.

The hypotheses are exactly the counting facts produced by the swap-sum proof:

* `hfib`: for each nonzero `U`, the number of `c ∈ A₀` with `U ∈ ker B_c` is at most
  `2^{ω − ω(g(U))} · q^{max(deg g(U), d₀ − k)}`; the factor `2` is
  `quadratic_roots_card_le_two` (characteristic `2` quadratic in `c` modulo each prime
  `P ∣ M₀/g(U)`) and the exponent `max(deg g(U), d₀ − k)` counts the valid `Z ∈ V_{d₀−k}`.
* `hcard`: for each divisor `S` of `M₀`, at most `q^{k − deg S}` nonzero `U ∈ V_k` have
  `g(U) = S`.
* `hA0`: `|A₀| = q^{d₀}`.

`U0` is the zero element of `V_k`, which lies in every kernel; hence `insert U0 (ker c)` is the
full `ker(B_c|_{V_k})`.  The conclusion is the manuscript's
`q^{-d₀} ∑_{c ∈ A₀} |ker(B_c|_{V_k})| ≤ 1 + 3^{ω(M₀)}`. -/
theorem all_c_kernel_moment_bound
    {ι ν : Type*} [DecidableEq ι] [DecidableEq ν]
    (A0 : Finset ι) (Vk : Finset ν) (ker : ι → Finset ν) (U0 : ν)
    (q d0 k om : ℕ) (g : ν → Finset (Fin om)) (deg : Finset (Fin om) → ℕ)
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hkd : k ≤ d0)
    (hU0 : ∀ c ∈ A0, U0 ∉ ker c)
    (hker : ∀ c ∈ A0, ker c ⊆ Vk)
    (hfib : ∀ U ∈ Vk, (A0.filter (fun c => U ∈ ker c)).card ≤
      2 ^ (om - (g U).card) * q ^ max (deg (g U)) (d0 - k))
    (hdeg : ∀ U ∈ Vk, deg (g U) < k)
    (hcard : ∀ S : Finset (Fin om),
      (Vk.filter (fun U => g U = S)).card ≤ q ^ (k - deg S))
    (hA0 : A0.card ≤ q ^ d0) :
    (∑ c ∈ A0, (insert U0 (ker c)).card) ≤ (1 + 3 ^ om) * q ^ d0 := by
  have hins : (∑ c ∈ A0, (insert U0 (ker c)).card) = ∑ c ∈ A0, (1 + (ker c).card) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.card_insert_of_notMem (hU0 c hc), Nat.add_comm]
  have hswap : (∑ c ∈ A0, (ker c).card)
      = ∑ U ∈ Vk, (A0.filter (fun c => U ∈ ker c)).card := by
    calc (∑ c ∈ A0, (ker c).card)
        = ∑ c ∈ A0, ∑ U ∈ Vk, (if U ∈ ker c then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun c hc => ?_
            have hfilt : Vk.filter (fun U => U ∈ ker c) = ker c := by
              ext U
              simp [hker c hc]
            calc (ker c).card
                = ∑ _U ∈ ker c, (1 : ℕ) := Finset.card_eq_sum_ones _
              _ = ∑ _U ∈ Vk.filter (fun U => U ∈ ker c), (1 : ℕ) := by rw [hfilt]
              _ = ∑ U ∈ Vk, (if U ∈ ker c then (1 : ℕ) else 0) := Finset.sum_filter _ _
      _ = ∑ U ∈ Vk, ∑ c ∈ A0, (if U ∈ ker c then (1 : ℕ) else 0) := Finset.sum_comm
      _ = ∑ U ∈ Vk, (A0.filter (fun c => U ∈ ker c)).card := by
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.card_filter]
  have hfiber : (∑ U ∈ Vk, (A0.filter (fun c => U ∈ ker c)).card)
      = ∑ S : Finset (Fin om),
          ∑ U ∈ Vk.filter (fun U => g U = S), (A0.filter (fun c => U ∈ ker c)).card :=
    (Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ)
      (fun U _ => Finset.mem_univ (g U)) _).symm
  have hS : ∀ S : Finset (Fin om),
      (∑ U ∈ Vk.filter (fun U => g U = S), (A0.filter (fun c => U ∈ ker c)).card)
        ≤ 2 ^ (om - S.card) * q ^ d0 := by
    intro S
    by_cases hne : (Vk.filter (fun U => g U = S)).Nonempty
    · obtain ⟨U1, hU1⟩ := hne
      have hU1Vk : U1 ∈ Vk := (Finset.mem_filter.mp hU1).1
      have hgU1 : g U1 = S := (Finset.mem_filter.mp hU1).2
      have hdS : deg S < k := hgU1 ▸ hdeg U1 hU1Vk
      calc (∑ U ∈ Vk.filter (fun U => g U = S), (A0.filter (fun c => U ∈ ker c)).card)
          ≤ ∑ _U ∈ Vk.filter (fun U => g U = S),
              (2 ^ (om - S.card) * q ^ max (deg S) (d0 - k)) := by
            refine Finset.sum_le_sum fun U hU => ?_
            have hUV : U ∈ Vk := (Finset.mem_filter.mp hU).1
            have hgU : g U = S := (Finset.mem_filter.mp hU).2
            have h := hfib U hUV
            rwa [hgU] at h
        _ = (Vk.filter (fun U => g U = S)).card * (2 ^ (om - S.card) * q ^ max (deg S) (d0 - k)) := by
            simp [Finset.sum_const]
        _ ≤ q ^ (k - deg S) * (2 ^ (om - S.card) * q ^ max (deg S) (d0 - k)) :=
            Nat.mul_le_mul_right _ (hcard S)
        _ = 2 ^ (om - S.card) * (q ^ (k - deg S) * q ^ max (deg S) (d0 - k)) := by ring
        _ = 2 ^ (om - S.card) * q ^ ((k - deg S) + max (deg S) (d0 - k)) := by rw [← pow_add]
        _ = 2 ^ (om - S.card) * q ^ max k (d0 - deg S) := by
            rw [(kernel_moment_degree_exponent_le hk hkd hdS).1]
        _ ≤ 2 ^ (om - S.card) * q ^ d0 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq
              (kernel_moment_degree_exponent_le hk hkd hdS).2)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  have hpow : (∑ S : Finset (Fin om), 2 ^ (om - S.card)) = 3 ^ om := by
    have h := sum_pow_two_sub_card_eq_three_pow (Finset.univ : Finset (Fin om))
    have hpu : (Finset.univ : Finset (Finset (Fin om)))
        = (Finset.univ : Finset (Fin om)).powerset := by
      ext S
      simp
    have hcardu : (Finset.univ : Finset (Fin om)).card = om := by simp
    rw [← hpu] at h
    rwa [hcardu] at h
  rw [hins]
  calc (∑ c ∈ A0, (1 + (ker c).card))
      = A0.card + ∑ c ∈ A0, (ker c).card := by simp [Finset.sum_add_distrib]
    _ ≤ q ^ d0 + ∑ c ∈ A0, (ker c).card := Nat.add_le_add_right hA0 _
    _ = q ^ d0 + ∑ U ∈ Vk, (A0.filter (fun c => U ∈ ker c)).card := by rw [hswap]
    _ = q ^ d0 + ∑ S : Finset (Fin om),
          ∑ U ∈ Vk.filter (fun U => g U = S), (A0.filter (fun c => U ∈ ker c)).card := by
          rw [hfiber]
    _ ≤ q ^ d0 + ∑ S : Finset (Fin om), (2 ^ (om - S.card) * q ^ d0) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun S _ => hS S) _
    _ = q ^ d0 + (∑ S : Finset (Fin om), 2 ^ (om - S.card)) * q ^ d0 := by
          rw [← Finset.sum_mul]
    _ = (1 + 3 ^ om) * q ^ d0 := by rw [hpow]; ring

/-! ## S2. Real-exponent divisor-moment bound -/

/-- `A ≤ C(A + e − 1, e) = (∏_{j<e} (A + j)) / e!` for `A ≥ 1` and `e ≥ 1`.

This is the coefficient inequality `C(A + e − 1, e) = A ∏_{j=2}^{e} (A + j − 1)/j ≥ A` that drives
the coefficient domination `∏_P (1 + Σ_e A u^{e deg P}) ⪯ ∏_P (1 − u^{deg P})^{−A}`. -/
theorem rising_binom_ge_base {A : ℝ} (hA : 1 ≤ A) {e : ℕ} (he : 1 ≤ e) :
    A ≤ (∏ j ∈ Finset.range e, (A + (j : ℝ))) / (e.factorial : ℝ) := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp he)
  have hfac : (0 : ℝ) < ((e' + 1).factorial : ℝ) := by positivity
  have hfact : ((e' + 1).factorial : ℝ) = ∏ j ∈ Finset.range e', ((1 : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
    have h1 : ((e' + 1).factorial : ℝ) = ∏ j ∈ Finset.range (e' + 1), ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_eq_prod_range_add_one (e' + 1)
    rw [h1, Finset.prod_range_succ']
    simp
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  have hprod : (∏ j ∈ Finset.range (e' + 1), (A + (j : ℝ)))
      = (∏ j ∈ Finset.range e', (A + ((j + 1 : ℕ) : ℝ))) * A := by
    rw [Finset.prod_range_succ']
    simp
  rw [hprod, le_div_iff₀ hfac]
  calc A * ((e' + 1).factorial : ℝ)
      = (∏ j ∈ Finset.range e', ((1 : ℝ) + ((j + 1 : ℕ) : ℝ))) * A := by rw [hfact]; ring
    _ ≤ (∏ j ∈ Finset.range e', (A + ((j + 1 : ℕ) : ℝ))) * A :=
        mul_le_mul_of_nonneg_right
          (Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => by linarith)) (by linarith)
    _ = (∏ j ∈ Finset.range e', (A + ((j + 1 : ℕ) : ℝ))) * A := rfl

/-- For any finitely supported exponent vector `v` and any `A ≥ 1`,
`A^{|supp v|} ≤ ∏_{p ∈ supp v} (∏_{j < v p} (A + j)) / (v p)!`.

Instantiated with `v p` equal to the multiplicity of the prime `p` in `F₁` this is the
`A^{ω(F₁)} ≤ ∏_{P ∣ F₁} C(A + e_P − 1, e_P)` step of `lem:divisor-moment`. -/
theorem omega_pow_le_rising_binom_prod {ι : Type*} [DecidableEq ι]
    (v : ι →₀ ℕ) {A : ℝ} (hA : 1 ≤ A) :
    A ^ v.support.card ≤
      ∏ p ∈ v.support, ((∏ j ∈ Finset.range (v p), (A + (j : ℝ))) / ((v p).factorial : ℝ)) := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun p _ => by linarith) fun p hp => ?_
  exact rising_binom_ge_base hA (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp))

/-- `A ≤ C(e + A − 1, e)` for `A ≥ 1` and `e ≥ 1` (the `ℕ`-valued form of
`rising_binom_ge_base`). -/
theorem le_choose_add_sub_one {A e : ℕ} (hA : 1 ≤ A) (he : 1 ≤ e) :
    A ≤ Nat.choose (e + A - 1) e := by
  have hreal : ((Nat.choose (e + A - 1) e : ℕ) : ℝ) * (e.factorial : ℝ)
      = ∏ j ∈ Finset.range e, ((A : ℝ) + (j : ℝ)) := by
    have h1' : (e + A - 1).choose e * e.factorial = ∏ i ∈ Finset.range e, (e + A - 1 - i) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have h2 : (∏ i ∈ Finset.range e, (e + A - 1 - i)) = ∏ j ∈ Finset.range e, (A + j) := by
      rw [← Finset.prod_range_reflect (fun j => A + j) e]
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i < e := Finset.mem_range.mp hi
      omega
    have h3 : ((e + A - 1).choose e : ℝ) * (e.factorial : ℝ)
        = ((∏ i ∈ Finset.range e, (e + A - 1 - i) : ℕ) : ℝ) := by
      exact_mod_cast h1'
    rw [h3, h2, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    push_cast
    ring
  have hb : (A : ℝ) ≤ (∏ j ∈ Finset.range e, ((A : ℝ) + (j : ℝ))) / (e.factorial : ℝ) :=
    rising_binom_ge_base (by exact_mod_cast hA) he
  have hpos : (0 : ℝ) < (e.factorial : ℝ) := by positivity
  have hA' : (A : ℝ) ≤ ((Nat.choose (e + A - 1) e : ℕ) : ℝ) := by
    calc (A : ℝ) ≤ (∏ j ∈ Finset.range e, ((A : ℝ) + (j : ℝ))) / (e.factorial : ℝ) := hb
      _ = ((Nat.choose (e + A - 1) e : ℕ) : ℝ) := by
          rw [← hreal, mul_div_cancel_right₀ _ hpos.ne']
  exact_mod_cast hA'

/-- Weight domination for a single factorization: with `ω(v) = |supp v|`,
`A^{ω(v)} ≤ ∏_{p ∈ supp v} C(A + v p − 1, v p)`.

Together with `nat_divisor_moment_coeff_bound` (stars-and-bars) this is the coefficient-domination
argument of `lem:divisor-moment`: each factorization `F₁ = ∏ P^{e_P}` of degree `d'` is weighted by
`A^{ω(F₁)}`, dominated coefficientwise by `∏_P (1 − u^{deg P})^{−A}`. -/
theorem divisor_moment_weight_domination {ι : Type*} [DecidableEq ι]
    (v : ι →₀ ℕ) {A : ℕ} (hA : 1 ≤ A) :
    A ^ v.support.card ≤ ∏ p ∈ v.support, Nat.choose (v p + A - 1) (v p) := by
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod fun p hp => ?_
  exact le_choose_add_sub_one hA (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp))

/-- The exponent-vector `f` of a factorization of degree `d'`, as a multiset of `d'` prime
indices. -/
private def vecToSym {A d' : ℕ} (f : Fin A → ℕ) (hf : ∑ i, f i = d') : Sym (Fin A) d' :=
  ⟨∑ i : Fin A, Multiset.replicate (f i) i, by
    rw [Multiset.card_sum]
    simpa using hf⟩

/-- The multiplicity vector of a multiset of `d'` prime indices. -/
private def symToVec {A d' : ℕ} (s : Sym (Fin A) d') : {f : Fin A → ℕ // ∑ i, f i = d'} :=
  ⟨fun i => Multiset.count i s.1, by
    have h : ∑ i : Fin A, Multiset.count i s.1 = Multiset.card s.1 :=
      Multiset.sum_count_eq_card (s := Finset.univ) (fun _ _ => Finset.mem_univ _)
    rw [h, s.2]⟩

private lemma vecToSym_symToVec {A d' : ℕ} (s : Sym (Fin A) d') :
    vecToSym (symToVec s).1 (symToVec s).2 = s := by
  ext i
  have h : Multiset.count i
        ((vecToSym (symToVec s).1 (symToVec s).2 : Sym (Fin A) d') : Multiset (Fin A))
      = Multiset.count i (∑ j : Fin A, Multiset.replicate (Multiset.count j s.1) j) := rfl
  rw [h, Multiset.count_sum']
  simp [Multiset.count_replicate]

private lemma symToVec_vecToSym_val {A d' : ℕ} (f : Fin A → ℕ) (hf : ∑ i, f i = d') (i : Fin A) :
    (symToVec (vecToSym f hf)).1 i = f i := by
  have h : (symToVec (vecToSym f hf)).1 i
      = Multiset.count i (∑ j : Fin A, Multiset.replicate (f j) j) := rfl
  rw [h, Multiset.count_sum']
  simp [Multiset.count_replicate]

private lemma symToVec_vecToSym {A d' : ℕ} (f : Fin A → ℕ) (hf : ∑ i, f i = d') :
    symToVec (vecToSym f hf) = ⟨f, hf⟩ :=
  Subtype.ext (funext (symToVec_vecToSym_val f hf))

/-- **Stars and bars** (`nat_divisor_moment_coeff_bound`): the number of exponent vectors
`f : Fin A → ℕ` of total weight `d'` equals `Nat.choose (d' + A − 1) d'`.

This is the coefficient `[u^{d'}](1 − u)^{−A}` appearing in `lem:divisor-moment`
(`A = √(6s)` there).  `Nat.card` is used because `Fin A → ℕ` is not a `Fintype`; the bounded
`Fintype.card` form is `nat_divisor_moment_coeff_bound_fintype`. -/
theorem nat_divisor_moment_coeff_bound (A d' : ℕ) :
    Nat.card {f : Fin A → ℕ // ∑ i, f i = d'} = Nat.choose (d' + A - 1) d' := by
  have equiv : {f : Fin A → ℕ // ∑ i, f i = d'} ≃ Sym (Fin A) d' :=
    { toFun := fun f => vecToSym f.1 f.2
      invFun := symToVec
      left_inv := fun f => symToVec_vecToSym f.1 f.2
      right_inv := vecToSym_symToVec }
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-- The `Fintype.card` form of `nat_divisor_moment_coeff_bound`, with exponents bounded by
`d' + 1` (which is automatic for a vector of total weight `d'`). -/
theorem nat_divisor_moment_coeff_bound_fintype (A d' : ℕ) :
    Fintype.card {f : Fin A → Fin (d' + 1) // ∑ i, (f i : ℕ) = d'}
      = Nat.choose (d' + A - 1) d' := by
  have equiv : {f : Fin A → Fin (d' + 1) // ∑ i, (f i : ℕ) = d'} ≃ Sym (Fin A) d' :=
    { toFun := fun f => vecToSym (fun i => (f.1 i : ℕ)) f.2
      invFun := fun s => ⟨fun i => ⟨(symToVec s).1 i,
          Nat.lt_succ_of_le (by
            have hc : Multiset.count i s.1 ≤ Multiset.card s.1 := Multiset.count_le_card i s.1
            rwa [s.2] at hc)⟩, (symToVec s).2⟩
      left_inv := fun f => Subtype.ext (funext fun i =>
        Fin.ext (symToVec_vecToSym_val (fun j => (f.1 j : ℕ)) f.2 i))
      right_inv := vecToSym_symToVec }
  rw [Fintype.card_congr equiv, Sym.card_sym_eq_choose, Fintype.card_fin]
  congr 1
  omega

/-! ## S3. Bulk+tail Dickson assembly and admissible Euler-product positivity -/

/-- Counting bound for monic squarefull polynomials `H = U²V³` of degree `h`:
`∑_{2a+3b=h} q^{a+b} ≤ (h + 1) q^{⌊h/2⌋}`.

Indeed `2(a+b) = 2a + 2b ≤ 2a + 3b = h`, so `q^{a+b} ≤ q^{⌊h/2⌋}`, and for each `a` there is at
most one `b`.  This is the estimate `#M_h^{sqfull} ≤ (h+1) q^{⌊h/2⌋}` used in the squarefull-heavy
tail (2) of `thm:2s-chowla` and in Region II of `thm:full-binary`. -/
theorem squarefull_pair_degree_count_bound (q h : ℕ) (hq : 1 ≤ q) :
    (∑ p ∈ (Finset.range (h + 1) ×ˢ Finset.range (h + 1)).filter (fun p => 2 * p.1 + 3 * p.2 = h),
        q ^ p.1 * q ^ p.2) ≤ (h + 1) * q ^ (h / 2) := by
  set S := (Finset.range (h + 1) ×ˢ Finset.range (h + 1)).filter (fun p => 2 * p.1 + 3 * p.2 = h)
  have hterm : ∀ p ∈ S, q ^ p.1 * q ^ p.2 ≤ q ^ (h / 2) := by
    intro p hp
    have hrel : 2 * p.1 + 3 * p.2 = h := (Finset.mem_filter.mp hp).2
    rw [← pow_add]
    exact Nat.pow_le_pow_right hq (by omega)
  have hcard : S.card ≤ h + 1 := by
    have hinj : Set.InjOn Prod.fst (S : Set (ℕ × ℕ)) := by
      intro a ha b hb hab
      have ha' : 2 * a.1 + 3 * a.2 = h := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' : 2 * b.1 + 3 * b.2 = h := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      ext
      · exact hab
      · omega
    calc S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (h + 1)).card := by
            refine Finset.card_le_card fun x hx => ?_
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
            have hp' := (Finset.mem_filter.mp hp).1
            exact Finset.mem_range.mpr (Finset.mem_range.mp (Finset.mem_product.mp hp').1)
      _ = h + 1 := by simp
  calc (∑ p ∈ S, q ^ p.1 * q ^ p.2)
      ≤ ∑ _p ∈ S, q ^ (h / 2) := Finset.sum_le_sum hterm
    _ = S.card * q ^ (h / 2) := by simp [Finset.sum_const]
    _ ≤ (h + 1) * q ^ (h / 2) := Nat.mul_le_mul_right _ hcard

/-- Cauchy–Schwarz over the cosets `R`: if `(∑_R |S(R)|)² ≤ K`, then `∑_R |S(R)| ≤ √K`.

In `thm:2s-chowla`(iii) the sum over admissible cosets `R mod F₁` is bounded by Cauchy–Schwarz
together with the fact that at most `(2s)^{ω(M₀)}` residues `R₀ mod M₀` map to any fixed
`c ∈ A₀`. -/
theorem coset_cauchy_schwarz_sqrt {ι : Type*} (Rset : Finset ι) (S : ι → ℝ)
    {K : ℝ} (h : (∑ R ∈ Rset, S R) ^ 2 ≤ K) :
    (∑ R ∈ Rset, S R) ≤ Real.sqrt K :=
  Real.le_sqrt_of_sq_le h

/-- **Bulk+tail Dickson kernel-moment assembly** (`thm:2s-chowla`, part (iii), the displayed
inequality).

Given the Cauchy–Schwarz bound over admissible cosets,
`(∑_R |S(R)|)² ≤ (2s)^ω ∑_{c ∈ A₀} |ker B_c^{(0)}|`, together with the kernel-moment bound
`∑_c |ker B_c^{(0)}| ≤ (1 + 3^ω) q^{d₀} ≤ 2 · 3^ω q^{d₀}`, the manuscript obtains

`q^{Δ/2 + (d' − d₀) + k/2} · q^{d₀/2} · ∑_R |S(R)|
   ≤ √2 · q^{Δ/2} · (√(6s))^ω · q^{d' + k/2}`,

because `√((2s)^ω · 2 · 3^ω · q^{d₀}) = √2 · (√(6s))^ω · q^{d₀/2}`. -/
theorem dickson_cs_kernel_moment_assembly
    {ι : Type*} (Rset : Finset ι) (S : ι → ℝ) (A0 : Finset ℕ) (ker : ℕ → ℝ)
    (q d0 d' k Δ s ω : ℕ) (hq : 1 ≤ q)
    (hcs : (∑ R ∈ Rset, S R) ^ 2 ≤ ((2 * s : ℕ) ^ ω : ℝ) * ∑ c ∈ A0, ker c)
    (hker : (∑ c ∈ A0, ker c) ≤ (1 + 3 ^ ω : ℝ) * (q : ℝ) ^ d0) :
    (q : ℝ) ^ ((Δ : ℝ) / 2 + ((d' : ℝ) - (d0 : ℝ)) + (k : ℝ) / 2) * (q : ℝ) ^ ((d0 : ℝ) / 2) *
        (∑ R ∈ Rset, S R)
      ≤ Real.sqrt 2 * (q : ℝ) ^ ((Δ : ℝ) / 2) * (Real.sqrt (6 * (s : ℝ))) ^ ω *
          (q : ℝ) ^ ((d' : ℝ) + (k : ℝ) / 2) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hq)
  have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ ω := by
    exact_mod_cast Nat.one_le_pow ω 3 (by decide)
  have hker' : (∑ c ∈ A0, ker c) ≤ 2 * (3 : ℝ) ^ ω * (q : ℝ) ^ d0 := by
    refine hker.trans ?_
    have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ d0 := by positivity
    nlinarith
  have hcs' : (∑ R ∈ Rset, S R) ≤
      Real.sqrt (((2 * s : ℕ) ^ ω : ℝ) * (2 * (3 : ℝ) ^ ω * (q : ℝ) ^ d0)) := by
    refine (coset_cauchy_schwarz_sqrt Rset S hcs).trans (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul_of_nonneg_left hker' (by positivity)
  have hcast : ((2 * s : ℕ) ^ ω : ℝ) * (2 * (3 : ℝ) ^ ω * (q : ℝ) ^ d0)
      = 2 * (6 * (s : ℝ)) ^ ω * (q : ℝ) ^ d0 := by
    have h2s : ((2 * s : ℕ) ^ ω : ℝ) = (2 * (s : ℝ)) ^ ω := by push_cast; ring
    have h6 : (6 : ℝ) = 2 * 3 := by norm_num
    rw [h2s, h6]
    simp only [mul_pow]
    ring
  have hC : 0 ≤ (6 * (s : ℝ)) := by positivity
  have hsqrt : Real.sqrt (2 * (6 * (s : ℝ)) ^ ω * (q : ℝ) ^ d0)
      = Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ ω * (q : ℝ) ^ ((d0 : ℝ) / 2) := by
    have h1 : Real.sqrt (2 * (6 * (s : ℝ)) ^ ω * (q : ℝ) ^ d0)
        = Real.sqrt 2 * Real.sqrt ((6 * (s : ℝ)) ^ ω) * Real.sqrt ((q : ℝ) ^ d0) := by
      rw [Real.sqrt_mul (by positivity) ((q : ℝ) ^ d0),
          Real.sqrt_mul (by positivity) ((6 * (s : ℝ)) ^ ω)]
    have h2 : Real.sqrt ((6 * (s : ℝ)) ^ ω) = (Real.sqrt (6 * (s : ℝ))) ^ ω := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (6 * (s : ℝ)) ω,
          ← Real.rpow_natCast ((6 * (s : ℝ)) ^ (1 / 2 : ℝ)) ω,
          ← Real.rpow_mul hC, ← Real.rpow_mul hC]
      congr 1
      ring
    have h3 : Real.sqrt ((q : ℝ) ^ d0) = (q : ℝ) ^ ((d0 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (q : ℝ) d0, ← Real.rpow_mul hqpos.le]
      congr 1
      ring
    rw [h1, h2, h3]
  have hbound : (∑ R ∈ Rset, S R) ≤
      Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ ω * (q : ℝ) ^ ((d0 : ℝ) / 2) := by
    rw [hcast] at hcs'
    rwa [hsqrt] at hcs'
  have hpre : 0 ≤ (q : ℝ) ^ ((Δ : ℝ) / 2 + ((d' : ℝ) - (d0 : ℝ)) + (k : ℝ) / 2) *
      (q : ℝ) ^ ((d0 : ℝ) / 2) := by positivity
  calc (q : ℝ) ^ ((Δ : ℝ) / 2 + ((d' : ℝ) - (d0 : ℝ)) + (k : ℝ) / 2) *
          (q : ℝ) ^ ((d0 : ℝ) / 2) * (∑ R ∈ Rset, S R)
      ≤ (q : ℝ) ^ ((Δ : ℝ) / 2 + ((d' : ℝ) - (d0 : ℝ)) + (k : ℝ) / 2) *
          (q : ℝ) ^ ((d0 : ℝ) / 2) *
          (Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ ω * (q : ℝ) ^ ((d0 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hbound hpre
    _ = Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ ω *
          ((q : ℝ) ^ ((Δ : ℝ) / 2 + ((d' : ℝ) - (d0 : ℝ)) + (k : ℝ) / 2) *
            (q : ℝ) ^ ((d0 : ℝ) / 2) * (q : ℝ) ^ ((d0 : ℝ) / 2)) := by ring
    _ = Real.sqrt 2 * (Real.sqrt (6 * (s : ℝ))) ^ ω *
          (q : ℝ) ^ ((Δ : ℝ) / 2 + ((d' : ℝ) - (d0 : ℝ)) + (k : ℝ) / 2 + (d0 : ℝ) / 2 +
            (d0 : ℝ) / 2) := by
        rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
    _ = Real.sqrt 2 * (q : ℝ) ^ ((Δ : ℝ) / 2) * (Real.sqrt (6 * (s : ℝ))) ^ ω *
          (q : ℝ) ^ ((d' : ℝ) + (k : ℝ) / 2) := by
        have hexp : (Δ : ℝ) / 2 + ((d' : ℝ) - (d0 : ℝ)) + (k : ℝ) / 2 + (d0 : ℝ) / 2 +
            (d0 : ℝ) / 2 = (Δ : ℝ) / 2 + ((d' : ℝ) + (k : ℝ) / 2) := by ring
        rw [hexp, Real.rpow_add hqpos]
        ring

/-- **Admissible Euler-factor positivity** (`cor:rademacher`): if `ν ≤ q^d` then the local factor
satisfies `1 − q^{−d} ≤ 1 − ν q^{−2d}` and `0 < 1 − ν q^{−2d}`.

In particular `ν_h(P) ≤ q^{deg P}` gives `1 − ν_h(P) q^{−2 deg P} ≥ 1 − q^{−deg P} > 0`, so the
singular series `c_q(h)` is positive unconditionally. -/
theorem admissible_euler_factor_pos {q d ν : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d) (hν : ν ≤ q ^ d) :
    1 - (q : ℝ) ^ (-(d : ℤ)) ≤ 1 - (ν : ℝ) / (q : ℝ) ^ (2 * d) ∧
    0 < 1 - (ν : ℝ) / (q : ℝ) ^ (2 * d) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqd : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hqpos d
  have hq2d : (0 : ℝ) < (q : ℝ) ^ (2 * d) := pow_pos hqpos (2 * d)
  have hν' : (ν : ℝ) ≤ (q : ℝ) ^ d := by exact_mod_cast hν
  have hdiv : (ν : ℝ) / (q : ℝ) ^ (2 * d) ≤ (q : ℝ) ^ (-(d : ℤ)) := by
    have h1 : (ν : ℝ) / (q : ℝ) ^ (2 * d) ≤ (q : ℝ) ^ d / (q : ℝ) ^ (2 * d) :=
      div_le_div_of_nonneg_right hν' hq2d.le
    have h2 : (q : ℝ) ^ d / (q : ℝ) ^ (2 * d) = (q : ℝ) ^ (-(d : ℤ)) := by
      rw [zpow_neg, zpow_natCast]
      have hq2 : (q : ℝ) ^ (2 * d) = (q : ℝ) ^ d * (q : ℝ) ^ d := by
        rw [two_mul, pow_add]
      rw [hq2, div_mul_eq_div_div, div_self hqd.ne', one_div]
    linarith
  have hlt : (q : ℝ) ^ (-(d : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    have h2 : (1 : ℝ) < (q : ℝ) ^ d := by
      have h2' : 2 ≤ q ^ d := by
        calc 2 ≤ q := hq
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ d := Nat.pow_le_pow_right (by omega) hd
      exact_mod_cast (by omega : 1 < q ^ d)
    exact inv_lt_one_of_one_lt₀ h2
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

/-- Finite Euler-product positivity: if every local factor `1 − νᵢ q^{−2 degᵢ}` is positive then
so is the product over any finite set of primes. -/
theorem admissible_euler_product_pos {ι : Type*} (S : Finset ι) (q : ℕ) (hq : 2 ≤ q)
    (ν deg : ι → ℕ) (hdeg : ∀ i ∈ S, 1 ≤ deg i) (hν : ∀ i ∈ S, ν i ≤ q ^ (deg i)) :
    0 < ∏ i ∈ S, (1 - (ν i : ℝ) / (q : ℝ) ^ (2 * deg i)) := by
  refine Finset.prod_pos fun i hi => ?_
  exact (admissible_euler_factor_pos hq (hdeg i hi) (hν i hi)).2

/-! ## S4. Analytic core: prime counts, Rankin tail, char-2 hypercube moments, exponent balancing -/

/-- Monotone finite sums along a subset inclusion, for nonnegative summands. -/
private lemma sum_le_sum_of_subset_nonneg {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    {f : ι → ℝ} (h : s ⊆ t) (hf : ∀ x ∈ t, 0 ≤ f x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ t, f x := by
  have h1 : 0 ≤ ∑ x ∈ t \ s, f x :=
    Finset.sum_nonneg fun x hx => hf x (Finset.sdiff_subset hx)
  have h2 : (∑ x ∈ t \ s, f x) + (∑ x ∈ s, f x) = ∑ x ∈ t, f x := Finset.sum_sdiff h
  linarith

/-- **Prime-polynomial count bounds** (`lem:gen-fn`).

From the Möbius-type identity `∑_{d ∣ j} d · I(d) = q^j` one gets both the upper bound
`j · I(j) ≤ q^j` and the lower bound `j · I(j) ≥ q^j − 2 q^{j/2}` used to prove
`∑_{j=1}^{y} I_q(j) q^{−j} ≥ ln y + 2 ln(1 − q^{−1/2})`. -/
theorem prime_count_upper_and_lower_from_mobius_sum
    (I : ℕ → ℕ) (q j : ℕ) (hq : 2 ≤ q) (hj : 1 ≤ j)
    (hmob : ∀ d, 1 ≤ d → d ≤ j → ∑ e ∈ d.divisors, e * I e = q ^ d) :
    j * I j ≤ q ^ j ∧
    (q : ℝ) ^ j - 2 * (q : ℝ) ^ ((j : ℝ) / 2) ≤ (j : ℝ) * (I j : ℝ) := by
  have hjm : j ∈ j.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hup : j * I j ≤ q ^ j := by
    calc j * I j ≤ ∑ e ∈ j.divisors, e * I e :=
          Finset.single_le_sum (f := fun e => e * I e) (fun _ _ => Nat.zero_le _) hjm
      _ = q ^ j := hmob j hj (le_refl j)
  have hpoint : ∀ d ∈ j.divisors.erase j, d * I d ≤ q ^ d := by
    intro d hd
    have hdvd : d ∣ j := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hdj : d ≤ j := Nat.le_of_dvd (by omega) hdvd
    have hdm : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    calc d * I d ≤ ∑ e ∈ d.divisors, e * I e :=
          Finset.single_le_sum (f := fun e => e * I e) (fun _ _ => Nat.zero_le _) hdm
      _ = q ^ d := hmob d hd1 hdj
  have hsub : j.divisors.erase j ⊆ Finset.range (j / 2 + 1) := by
    intro d hd
    obtain ⟨hne, hdm⟩ := Finset.mem_erase.mp hd
    obtain ⟨m, hm⟩ := (Nat.mem_divisors.mp hdm).1
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm1 : m = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : m ≤ 1) with h0 | h1
        · rw [h0, mul_zero] at hm
          omega
        · exact h1
      rw [hm1, mul_one] at hm
      exact hne hm.symm
    have h2d : 2 * d ≤ j := by
      calc 2 * d = d * 2 := mul_comm 2 d
        _ ≤ d * m := Nat.mul_le_mul_left d hm2
        _ = j := hm.symm
    have hdiv : d ≤ j / 2 := by omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv)
  have hgeom : (∑ d ∈ Finset.range (j / 2 + 1), (q : ℝ) ^ d) ≤ 2 * (q : ℝ) ^ ((j : ℝ) / 2) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hden : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    rw [geom_sum_eq (by linarith : (q : ℝ) ≠ 1) (j / 2 + 1)]
    have hnum : ((q : ℝ) ^ (j / 2 + 1) - 1) / ((q : ℝ) - 1)
        ≤ ((q : ℝ) ^ (j / 2 + 1)) / ((q : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    have hqp : ((q : ℝ) ^ (j / 2 + 1)) / ((q : ℝ) - 1)
        = ((q : ℝ) ^ (j / 2)) * ((q : ℝ) / ((q : ℝ) - 1)) := by
      rw [pow_succ, mul_div_assoc]
    have hratio : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hden]
      linarith
    have hnn : (0 : ℝ) ≤ (q : ℝ) ^ (j / 2) := by positivity
    have hle : ((q : ℝ) ^ (j / 2)) * ((q : ℝ) / ((q : ℝ) - 1)) ≤ ((q : ℝ) ^ (j / 2)) * 2 :=
      mul_le_mul_of_nonneg_left hratio hnn
    have hcast : ((j / 2 : ℕ) : ℝ) ≤ (j : ℝ) / 2 := by
      have h2 : ((j / 2 : ℕ) : ℝ) * 2 ≤ (j : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self j 2
      linarith
    have hmono : (q : ℝ) ^ ((j / 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ ((j : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hcast
    rw [Real.rpow_natCast] at hmono
    linarith
  have hsplit : (q : ℝ) ^ j = (j : ℝ) * (I j : ℝ)
      + ∑ d ∈ j.divisors.erase j, (d : ℝ) * (I d : ℝ) := by
    have h := hmob j hj (le_refl j)
    have h' : ((q ^ j : ℕ) : ℝ) = ∑ d ∈ j.divisors, ((d * I d : ℕ) : ℝ) := by
      exact_mod_cast h.symm
    have h'' : (q : ℝ) ^ j = ∑ d ∈ j.divisors, ((d * I d : ℕ) : ℝ) := by simpa using h'
    rw [h'', ← Finset.add_sum_erase j.divisors (fun d => ((d * I d : ℕ) : ℝ)) hjm]
    push_cast
    ring
  have htail : (∑ d ∈ j.divisors.erase j, (d : ℝ) * (I d : ℝ))
      ≤ ∑ d ∈ Finset.range (j / 2 + 1), (q : ℝ) ^ d := by
    calc (∑ d ∈ j.divisors.erase j, (d : ℝ) * (I d : ℝ))
        ≤ ∑ d ∈ j.divisors.erase j, (q : ℝ) ^ d := by
            refine Finset.sum_le_sum fun d hd => ?_
            exact_mod_cast hpoint d hd
      _ ≤ ∑ d ∈ Finset.range (j / 2 + 1), (q : ℝ) ^ d :=
            sum_le_sum_of_subset_nonneg hsub (fun _ _ => by positivity)
  refine ⟨hup, ?_⟩
  linarith

/-- `∑_{j=1}^{y} 1/j ≤ 1 + ln y` for `1 ≤ y`. -/
theorem harmonic_le_one_add_log (y : ℕ) (_ : 1 ≤ y) :
    (∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ)) ≤ 1 + Real.log y := by
  have h : ((harmonic y : ℚ) : ℝ) ≤ 1 + Real.log y := _root_.harmonic_le_one_add_log y
  have h2 : ((harmonic y : ℚ) : ℝ) = ∑ j ∈ Finset.Icc 1 y, (1 : ℝ) / (j : ℝ) := by
    rw [_root_.harmonic_eq_sum_Icc]
    simp [Rat.cast_sum, one_div]
  linarith

/-- Secant bound for the exponential on `[0, 1]`: `e^t ≤ 1 + (e − 1) t`. -/
private lemma exp_le_secant {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t ≤ 1 + (Real.exp 1 - 1) * t := by
  have h : Real.exp ((1 - t) • (0 : ℝ) + t • (1 : ℝ))
      ≤ (1 - t) • Real.exp 0 + t • Real.exp 1 :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (by linarith) ht0 (by ring)
  simp only [smul_eq_mul, Real.exp_zero, mul_one, mul_zero, zero_add] at h
  linarith

/-- **Rankin exponential prime-sum bound** (`lem:gen-fn`, `lem:rankin-tail`).

For `0 < α ≤ 1` and `y ≥ 2`,
`∑_{j=1}^{y} e^{αj}/j ≤ ln y + e + e · e^{αy}`.

The proof splits at `⌊1/α⌋`: below it `e^{αj} ≤ 1 + (e − 1) α j` gives a harmonic sum plus
`(e − 1)`, above it `1/j < α` and the geometric series `α ∑ e^{αj} ≤ e^{α(y+1)} ≤ e · e^{αy}`. -/
theorem rankin_exp_prime_sum_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {y : ℕ} (hy : 2 ≤ y) :
    (∑ j ∈ Finset.Icc 1 y, Real.exp (α * (j : ℝ)) / (j : ℝ))
      ≤ Real.log y + Real.exp 1 + Real.exp 1 * Real.exp (α * (y : ℝ)) := by
  set N : ℕ := ⌊1 / α⌋₊
  set m : ℕ := min N y
  have hN1 : 1 ≤ N := Nat.le_floor ((one_le_div hα0).mpr hα1)
  have hm1 : 1 ≤ m := by omega
  have hmy : m ≤ y := by omega
  have hmN : m ≤ N := by omega
  have hfloor : (N : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
  have hhead : (∑ j ∈ (Finset.Icc 1 y).filter (fun j => j ≤ m),
        Real.exp (α * (j : ℝ)) / (j : ℝ))
      ≤ 1 + Real.log y + (Real.exp 1 - 1) := by
    have hsub : (Finset.Icc 1 y).filter (fun j => j ≤ m) = Finset.Icc 1 m := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hsub]
    have hpt : ∀ j ∈ Finset.Icc 1 m,
        Real.exp (α * (j : ℝ)) / (j : ℝ) ≤ 1 / (j : ℝ) + (Real.exp 1 - 1) * α := by
      intro j hj
      obtain ⟨hj1, hjm⟩ := Finset.mem_Icc.mp hj
      have hjy : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : j ≤ N)
      have hαj : α * (j : ℝ) ≤ 1 := by
        calc α * (j : ℝ) ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left hjy hα0.le
          _ ≤ α * (1 / α) := mul_le_mul_of_nonneg_left hfloor hα0.le
          _ = 1 := mul_one_div_cancel hα0.ne'
      have hexp : Real.exp (α * (j : ℝ)) ≤ 1 + (Real.exp 1 - 1) * (α * (j : ℝ)) :=
        exp_le_secant (by positivity) hαj
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hdiv : Real.exp (α * (j : ℝ)) / (j : ℝ)
          ≤ (1 + (Real.exp 1 - 1) * (α * (j : ℝ))) / (j : ℝ) :=
        div_le_div_of_nonneg_right hexp hjpos.le
      have hsimp : (1 + (Real.exp 1 - 1) * (α * (j : ℝ))) / (j : ℝ)
          = 1 / (j : ℝ) + (Real.exp 1 - 1) * α := by
        field_simp
      linarith
    calc (∑ j ∈ Finset.Icc 1 m, Real.exp (α * (j : ℝ)) / (j : ℝ))
        ≤ ∑ j ∈ Finset.Icc 1 m, (1 / (j : ℝ) + (Real.exp 1 - 1) * α) := Finset.sum_le_sum hpt
      _ = (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / (j : ℝ)) + (m : ℝ) * ((Real.exp 1 - 1) * α) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          simp
      _ ≤ (1 + Real.log m) + (m : ℝ) * ((Real.exp 1 - 1) * α) :=
          add_le_add (harmonic_le_one_add_log m hm1) (le_refl _)
      _ ≤ (1 + Real.log y) + (Real.exp 1 - 1) := by
          have hlogm : Real.log m ≤ Real.log y :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hmy)
          have hαm : α * (m : ℝ) ≤ 1 := by
            calc α * (m : ℝ) ≤ α * (N : ℝ) := mul_le_mul_of_nonneg_left
                  (by exact_mod_cast hmN) hα0.le
              _ ≤ α * (1 / α) := mul_le_mul_of_nonneg_left hfloor hα0.le
              _ = 1 := mul_one_div_cancel hα0.ne'
          have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hprod : (m : ℝ) * ((Real.exp 1 - 1) * α) ≤ Real.exp 1 - 1 := by
            have : (m : ℝ) * ((Real.exp 1 - 1) * α) = (Real.exp 1 - 1) * (α * (m : ℝ)) := by ring
            rw [this]
            calc (Real.exp 1 - 1) * (α * (m : ℝ)) ≤ (Real.exp 1 - 1) * 1 :=
                  mul_le_mul_of_nonneg_left hαm he1
              _ = Real.exp 1 - 1 := mul_one _
          linarith
  have htail : (∑ j ∈ (Finset.Icc 1 y).filter (fun j => ¬ j ≤ m),
        Real.exp (α * (j : ℝ)) / (j : ℝ))
      ≤ Real.exp 1 * Real.exp (α * (y : ℝ)) := by
    have hpt : ∀ j ∈ (Finset.Icc 1 y).filter (fun j => ¬ j ≤ m),
        Real.exp (α * (j : ℝ)) / (j : ℝ) ≤ α * Real.exp (α * (j : ℝ)) := by
      intro j hj
      obtain ⟨hjI, hjnm⟩ := Finset.mem_filter.mp hj
      obtain ⟨hj1, hjy⟩ := Finset.mem_Icc.mp hjI
      have hNj : N + 1 ≤ j := by omega
      have hlt : (1 : ℝ) / α < (j : ℝ) := by
        have h1 : (1 : ℝ) / α < (N : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
        have h2 : (N : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hNj
        linarith
      have hαj : 1 < α * (j : ℝ) := by
        have := (div_lt_iff₀ hα0).mp hlt
        linarith
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hinv : 1 / (j : ℝ) ≤ α := by
        rw [div_le_iff₀ hjpos]
        linarith
      calc Real.exp (α * (j : ℝ)) / (j : ℝ)
          = Real.exp (α * (j : ℝ)) * (1 / (j : ℝ)) := by ring
        _ ≤ Real.exp (α * (j : ℝ)) * α :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = α * Real.exp (α * (j : ℝ)) := by ring
    have hexpα1 : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα0
    have hden : 0 < Real.exp α - 1 := by linarith
    have hnn : (0 : ℝ) ≤ α / (Real.exp α - 1) := by positivity
    calc (∑ j ∈ (Finset.Icc 1 y).filter (fun j => ¬ j ≤ m), Real.exp (α * (j : ℝ)) / (j : ℝ))
        ≤ ∑ j ∈ (Finset.Icc 1 y).filter (fun j => ¬ j ≤ m), α * Real.exp (α * (j : ℝ)) :=
          Finset.sum_le_sum hpt
      _ ≤ ∑ j ∈ Finset.range (y + 1), α * Real.exp (α * (j : ℝ)) := by
          refine sum_le_sum_of_subset_nonneg (fun j hj => ?_) (fun j _ => by positivity)
          have hjy : j ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
          exact Finset.mem_range.mpr (by omega)
      _ = α * ∑ j ∈ Finset.range (y + 1), (Real.exp α) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have : Real.exp (α * (j : ℝ)) = (Real.exp α) ^ j := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
          rw [this]
      _ = α * ((Real.exp α) ^ (y + 1) - 1) / (Real.exp α - 1) := by
          rw [geom_sum_eq hexpα1.ne' (y + 1)]
          ring
      _ ≤ α * (Real.exp α) ^ (y + 1) / (Real.exp α - 1) := by
          have heq1 : α * ((Real.exp α) ^ (y + 1) - 1) / (Real.exp α - 1)
              = (α / (Real.exp α - 1)) * ((Real.exp α) ^ (y + 1) - 1) := by ring
          have heq2 : α * (Real.exp α) ^ (y + 1) / (Real.exp α - 1)
              = (α / (Real.exp α - 1)) * (Real.exp α) ^ (y + 1) := by ring
          rw [heq1, heq2]
          exact mul_le_mul_of_nonneg_left (by linarith) hnn
      _ ≤ (Real.exp α) ^ (y + 1) := by
          have hle : α ≤ Real.exp α - 1 := by linarith [Real.add_one_le_exp α]
          have hpos : (0 : ℝ) ≤ (Real.exp α) ^ (y + 1) := by positivity
          have heq : α * (Real.exp α) ^ (y + 1) / (Real.exp α - 1)
              = (Real.exp α) ^ (y + 1) * (α / (Real.exp α - 1)) := by ring
          have hratio : α / (Real.exp α - 1) ≤ 1 := by
            rw [div_le_one hden]
            exact hle
          rw [heq]
          calc (Real.exp α) ^ (y + 1) * (α / (Real.exp α - 1))
              ≤ (Real.exp α) ^ (y + 1) * 1 := mul_le_mul_of_nonneg_left hratio hpos
            _ = (Real.exp α) ^ (y + 1) := mul_one _
      _ = Real.exp (α * ((y : ℝ) + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
      _ = Real.exp α * Real.exp (α * (y : ℝ)) := by
          rw [mul_add, mul_one, Real.exp_add, mul_comm]
      _ ≤ Real.exp 1 * Real.exp (α * (y : ℝ)) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hα1) (by positivity)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 y) (fun j => j ≤ m)
    (fun j => Real.exp (α * (j : ℝ)) / (j : ℝ))).symm
  linarith

/-- The four-point parallelogram set `V₂ = {0, η₁, η₂, η₁ + η₂}`. -/
def V2 {R : Type*} [Zero R] [Add R] (η1 η2 : R) : List R := [0, η1, η2, η1 + η2]

private lemma sq_add_sq_char2 {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [sq, sq, sq, add_mul, mul_add, mul_add, mul_comm b a]
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  calc a * a + a * b + (a * b + b * b)
      = a * a + b * b + 2 * (a * b) := by ring
    _ = a * a + b * b := by rw [h2]; ring

private lemma pow4_add_pow4_char2 {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  have h : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
  rw [h, sq_add_sq_char2, sq_add_sq_char2]
  ring

private lemma pow3_char2 {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 3 = (a ^ 2 + b ^ 2) * (a + b) := by
  have h : (a + b) ^ 3 = (a + b) ^ 2 * (a + b) := by ring
  rw [h, sq_add_sq_char2]

private lemma pow5_char2 {R : Type*} [CommRing R] [CharP R 2] (a b : R) :
    (a + b) ^ 5 = (a ^ 4 + b ^ 4) * (a + b) := by
  have h : (a + b) ^ 5 = (a + b) ^ 4 * (a + b) := by ring
  rw [h, pow4_add_pow4_char2]

/-- **Characteristic-2 hypercube `V₂` moments** (`thm:full-parallelogram`, the shear step).

For `V₂ = {0, η₁, η₂, η₁ + η₂}` over a commutative ring of characteristic `2`:
`∑_{η ∈ V₂} (x + η)^r = 0` for `r ∈ {0, 1, 2, 4}`, while for `r = 3` the sum is
`η₁ η₂ (η₁ + η₂)` and for `r = 5` it is `η₁⁵ + η₂⁵ + (η₁ + η₂)⁵`.

These are exactly the vanishing/constancy facts that let the linearized shear
`y ↦ ỹ + λ(x)` cancel all nonlinear terms of the four-point phase. -/
theorem char2_V2_moment_vanishing_and_const {R : Type*} [CommRing R] [CharP R 2]
    (x η1 η2 : R) :
    ((V2 η1 η2).map (fun η => (x + η) ^ 0)).sum = 0 ∧
    ((V2 η1 η2).map (fun η => (x + η) ^ 1)).sum = 0 ∧
    ((V2 η1 η2).map (fun η => (x + η) ^ 2)).sum = 0 ∧
    ((V2 η1 η2).map (fun η => (x + η) ^ 4)).sum = 0 ∧
    ((V2 η1 η2).map (fun η => (x + η) ^ 3)).sum = η1 * η2 * (η1 + η2) ∧
    ((V2 η1 η2).map (fun η => (x + η) ^ 5)).sum = η1 ^ 5 + η2 ^ 5 + (η1 + η2) ^ 5 := by
  have h2 : (2 : R) = 0 := CharTwo.two_eq_zero
  have h4 : (4 : R) = 0 := by
    have : (4 : R) = 2 * 2 := by norm_num
    rw [this, h2, zero_mul]
  have h6 : (6 : R) = 0 := by
    have : (6 : R) = 2 * 3 := by norm_num
    rw [this, h2, zero_mul]
  have h3 : (3 : R) = 1 := by
    have : (3 : R) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [V2, List.map, List.sum_cons, List.sum_nil, pow_zero]
    calc _ = (4 : R) := by ring
      _ = 0 := h4
  · simp only [V2, List.map, List.sum_cons, List.sum_nil, pow_one]
    calc _ = 4 * x + 2 * η1 + 2 * η2 := by ring
      _ = 0 := by rw [h4, h2]; ring
  · simp only [V2, List.map, List.sum_cons, List.sum_nil, sq_add_sq_char2]
    calc _ = 4 * x ^ 2 + 2 * η1 ^ 2 + 2 * η2 ^ 2 := by ring
      _ = 0 := by rw [h4, h2]; ring
  · simp only [V2, List.map, List.sum_cons, List.sum_nil, pow4_add_pow4_char2]
    calc _ = 4 * x ^ 4 + 2 * η1 ^ 4 + 2 * η2 ^ 4 := by ring
      _ = 0 := by rw [h4, h2]; ring
  · have hl : ((V2 η1 η2).map (fun η => (x + η) ^ 3)).sum
        = 4 * x ^ 3 + x ^ 2 * (2 * η1 + 2 * η2) + x * (η1 ^ 2 + η2 ^ 2 + (η1 + η2) ^ 2) +
          (η1 ^ 3 + η2 ^ 3 + (η1 + η2) ^ 3) := by
      simp only [V2, List.map, List.sum_cons, List.sum_nil]
      rw [pow3_char2 x 0, pow3_char2 x η1, pow3_char2 x η2, pow3_char2 x (η1 + η2)]
      ring
    rw [hl]
    have hz1 : η1 ^ 2 + η2 ^ 2 + (η1 + η2) ^ 2 = 0 := by
      rw [sq_add_sq_char2 η1 η2]
      calc η1 ^ 2 + η2 ^ 2 + (η1 ^ 2 + η2 ^ 2)
          = 2 * η1 ^ 2 + 2 * η2 ^ 2 := by ring
        _ = 0 := by rw [h2]; ring
    have hz2 : 4 * x ^ 3 + x ^ 2 * (2 * η1 + 2 * η2) = 0 := by rw [h4, h2]; ring
    have hz3 : η1 ^ 3 + η2 ^ 3 + (η1 + η2) ^ 3 = η1 * η2 * (η1 + η2) := by
      have e1 : (η1 + η2) ^ 3 = η1 ^ 3 + η2 ^ 3 + η1 * η2 * (η1 + η2) := by
        rw [pow3_char2 η1 η2]
        ring
      rw [e1]
      calc η1 ^ 3 + η2 ^ 3 + (η1 ^ 3 + η2 ^ 3 + η1 * η2 * (η1 + η2))
          = 2 * η1 ^ 3 + 2 * η2 ^ 3 + η1 * η2 * (η1 + η2) := by ring
        _ = η1 * η2 * (η1 + η2) := by rw [h2]; ring
    calc _ = (4 * x ^ 3 + x ^ 2 * (2 * η1 + 2 * η2)) +
              x * (η1 ^ 2 + η2 ^ 2 + (η1 + η2) ^ 2) +
              (η1 ^ 3 + η2 ^ 3 + (η1 + η2) ^ 3) := by ring
      _ = 0 + x * 0 + (η1 ^ 3 + η2 ^ 3 + (η1 + η2) ^ 3) := by rw [hz2, hz1]
      _ = η1 * η2 * (η1 + η2) := by rw [hz3]; ring
  · have hl : ((V2 η1 η2).map (fun η => (x + η) ^ 5)).sum
        = 4 * x ^ 5 + x ^ 4 * (2 * η1 + 2 * η2) + x * (η1 ^ 4 + η2 ^ 4 + (η1 + η2) ^ 4) +
          (η1 ^ 5 + η2 ^ 5 + (η1 + η2) ^ 5) := by
      simp only [V2, List.map, List.sum_cons, List.sum_nil]
      rw [pow5_char2 x 0, pow5_char2 x η1, pow5_char2 x η2, pow5_char2 x (η1 + η2)]
      ring
    rw [hl]
    have hz1 : 4 * x ^ 5 + x ^ 4 * (2 * η1 + 2 * η2) +
        x * (η1 ^ 4 + η2 ^ 4 + (η1 + η2) ^ 4) = 0 := by
      rw [pow4_add_pow4_char2 η1 η2]
      calc 4 * x ^ 5 + x ^ 4 * (2 * η1 + 2 * η2) + x * (η1 ^ 4 + η2 ^ 4 + (η1 ^ 4 + η2 ^ 4))
          = 4 * x ^ 5 + 2 * x ^ 4 * η1 + 2 * x ^ 4 * η2 + 2 * x * η1 ^ 4 + 2 * x * η2 ^ 4 := by
            ring
        _ = 0 := by rw [h4, h2]; ring
    calc _ = (4 * x ^ 5 + x ^ 4 * (2 * η1 + 2 * η2) +
              x * (η1 ^ 4 + η2 ^ 4 + (η1 + η2) ^ 4)) +
              (η1 ^ 5 + η2 ^ 5 + (η1 + η2) ^ 5) := by ring
      _ = 0 + (η1 ^ 5 + η2 ^ 5 + (η1 + η2) ^ 5) := by rw [hz1]
      _ = η1 ^ 5 + η2 ^ 5 + (η1 + η2) ^ 5 := zero_add _

/-- **Hypercube Parseval / Cauchy–Schwarz `L¹` bound** (`thm:full-parallelogram`, general `2^d`-point
case).

From `|supp| · 2^d ≤ N²` and the Parseval identity `∑_x g(x)² = N² − 2^d N` (`0 ≤ g`), one gets
`N⁻² ∑_x g(x) ≤ √((1 − 2^d/N)/2^d) ≤ 2^{−d/2}`, which is the `N^{−1/2}`-type local `L¹` bound. -/
theorem hypercube_subspace_parseval_l1_bound
    {α : Type*} [DecidableEq α] (support : Finset α) (g : α → ℝ) (d N : ℕ)
    (hg : ∀ x ∈ support, 0 ≤ g x)
    (hN : 1 ≤ N) (hdN : 2 ^ d ≤ N)
    (hcard : support.card * 2 ^ d ≤ N ^ 2)
    (hparseval : ∑ x ∈ support, (g x) ^ 2 = (N : ℝ) ^ 2 - (2 : ℝ) ^ d * (N : ℝ)) :
    (∑ x ∈ support, g x) / (N : ℝ) ^ 2 ≤
        Real.sqrt ((1 - (2 : ℝ) ^ d / (N : ℝ)) / (2 : ℝ) ^ d) ∧
    (∑ x ∈ support, g x) / (N : ℝ) ^ 2 ≤ (2 : ℝ) ^ (-(d : ℝ) / 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2dN : (2 : ℝ) ^ d / (N : ℝ) ≤ 1 := by
    rw [div_le_one hNpos]
    exact_mod_cast hdN
  have hcs : (∑ x ∈ support, g x) ^ 2 ≤ (support.card : ℝ) * ∑ x ∈ support, (g x) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq support (fun x => g x) (fun _ => (1 : ℝ))
    have h1 : (∑ x ∈ support, g x * 1) = ∑ x ∈ support, g x := by simp
    have h2 : (∑ _x ∈ support, (1 : ℝ) ^ 2) = (support.card : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, mul_comm] at h
    exact h
  have hcardR : (support.card : ℝ) ≤ (N : ℝ) ^ 2 / (2 : ℝ) ^ d := by
    have : (support.card : ℝ) * (2 : ℝ) ^ d ≤ (N : ℝ) ^ 2 := by exact_mod_cast hcard
    rwa [le_div_iff₀ h2d]
  have hNN : (2 : ℝ) ^ d * (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have : (2 : ℝ) ^ d ≤ (N : ℝ) := by exact_mod_cast hdN
    nlinarith
  have hrad0 : 0 ≤ 1 - (2 : ℝ) ^ d / (N : ℝ) := by linarith
  have hsq : ((∑ x ∈ support, g x) / (N : ℝ) ^ 2) ^ 2 ≤
      (1 - (2 : ℝ) ^ d / (N : ℝ)) / (2 : ℝ) ^ d := by
    rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < ((N : ℝ) ^ 2) ^ 2)]
    calc (∑ x ∈ support, g x) ^ 2
        ≤ (support.card : ℝ) * ∑ x ∈ support, (g x) ^ 2 := hcs
      _ = (support.card : ℝ) * ((N : ℝ) ^ 2 - (2 : ℝ) ^ d * (N : ℝ)) := by rw [hparseval]
      _ ≤ ((N : ℝ) ^ 2 / (2 : ℝ) ^ d) * ((N : ℝ) ^ 2 - (2 : ℝ) ^ d * (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hcardR (by linarith)
      _ = ((1 - (2 : ℝ) ^ d / (N : ℝ)) / (2 : ℝ) ^ d) * ((N : ℝ) ^ 2) ^ 2 := by
          field_simp
  have h1 : (∑ x ∈ support, g x) / (N : ℝ) ^ 2 ≤
      Real.sqrt ((1 - (2 : ℝ) ^ d / (N : ℝ)) / (2 : ℝ) ^ d) := by
    have hnn : 0 ≤ (∑ x ∈ support, g x) / (N : ℝ) ^ 2 :=
      div_nonneg (Finset.sum_nonneg hg) (by positivity)
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq
  refine ⟨h1, ?_⟩
  have hrad_le : (1 - (2 : ℝ) ^ d / (N : ℝ)) / (2 : ℝ) ^ d ≤ (2 : ℝ) ^ (-(d : ℝ)) := by
    have h2dN0 : 0 ≤ (2 : ℝ) ^ d / (N : ℝ) := by positivity
    have h3 : (1 - (2 : ℝ) ^ d / (N : ℝ)) / (2 : ℝ) ^ d ≤ 1 / (2 : ℝ) ^ d :=
      div_le_div_of_nonneg_right (by linarith : 1 - (2 : ℝ) ^ d / (N : ℝ) ≤ 1) h2d.le
    have h4 : (1 : ℝ) / (2 : ℝ) ^ d = (2 : ℝ) ^ (-(d : ℝ)) := by
      rw [one_div, Real.rpow_neg (by norm_num), Real.rpow_natCast]
    linarith
  have hsq2 : Real.sqrt ((2 : ℝ) ^ (-(d : ℝ))) = (2 : ℝ) ^ (-(d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc (∑ x ∈ support, g x) / (N : ℝ) ^ 2
      ≤ Real.sqrt ((1 - (2 : ℝ) ^ d / (N : ℝ)) / (2 : ℝ) ^ d) := h1
    _ ≤ Real.sqrt ((2 : ℝ) ^ (-(d : ℝ))) := Real.sqrt_le_sqrt hrad_le
    _ = (2 : ℝ) ^ (-(d : ℝ) / 2) := hsq2

/-- **Full-space exponent balancing** (`thm:full-binary` / `thm:full-parallelogram`).

The two recorded exponents are `(1 − 2/3)/2 = 1/6` and `(1 − 1/2)/2 = 1/4`.  More generally, for
`0 < c < 1`, balancing the two Region II / Region IV contributions `q^{−h*/2}` and
`q^{h*/2} M^R y^{−(1−c)}` (with `h* ≈ (1 − c) log_q y − R log_q M`) yields the single bound
`M^{R/2} y^{−(1−c)/2}`, i.e. the exponent `(1 − c)/2` in `y`. -/
theorem full_space_exponent_balancing (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    (1 - (2 / 3 : ℝ)) / 2 = 1 / 6 ∧
    (1 - (1 / 2 : ℝ)) / 2 = 1 / 4 ∧
    ∀ {q M R h y : ℝ}, 1 < q → 0 < M → 0 ≤ R → 0 < y →
      (q ^ h * M ^ R ≤ y ^ (1 - c) →
        q ^ (h / 2) * M ^ R * y ^ (-(1 - c)) ≤ M ^ (R / 2) * y ^ (-(1 - c) / 2)) ∧
      (y ^ (1 - c) ≤ q ^ h * M ^ R →
        q ^ (-h / 2) ≤ M ^ (R / 2) * y ^ (-(1 - c) / 2)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro q M R h y hq hM hR hy
  have hq0 : 0 ≤ q := by linarith
  have hqR : 0 ≤ q ^ h := Real.rpow_nonneg hq0 h
  have hMR : 0 ≤ M ^ R := Real.rpow_nonneg hM.le R
  have hyR : 0 ≤ y ^ (1 - c) := Real.rpow_nonneg hy.le _
  have hsplit : (q ^ h * M ^ R) ^ (1 / 2 : ℝ) = q ^ (h / 2) * M ^ (R / 2) := by
    rw [Real.mul_rpow hqR hMR, ← Real.rpow_mul hq0, ← Real.rpow_mul hM.le]
    congr 1
    · congr 1; ring
    · congr 1; ring
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · have hkey : (q ^ h * M ^ R) ^ (1 / 2 : ℝ) ≤ y ^ ((1 - c) / 2) := by
      have h' := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : (y ^ (1 - c)) ^ (1 / 2 : ℝ) = y ^ ((1 - c) / 2) := by
        rw [← Real.rpow_mul hy.le]
        congr 1
        ring
      rwa [heq] at h'
    have hMRhalf : M ^ (R / 2) * M ^ (R / 2) = M ^ R := by
      rw [← Real.rpow_add hM]
      congr 1
      ring
    calc q ^ (h / 2) * M ^ R * y ^ (-(1 - c))
        = q ^ (h / 2) * (M ^ (R / 2) * M ^ (R / 2)) * y ^ (-(1 - c)) := by rw [hMRhalf]
      _ = (q ^ (h / 2) * M ^ (R / 2)) * M ^ (R / 2) * y ^ (-(1 - c)) := by ring
      _ = (q ^ h * M ^ R) ^ (1 / 2 : ℝ) * M ^ (R / 2) * y ^ (-(1 - c)) := by rw [hsplit]
      _ ≤ y ^ ((1 - c) / 2) * M ^ (R / 2) * y ^ (-(1 - c)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey (by positivity))
            (Real.rpow_nonneg hy.le _)
      _ = M ^ (R / 2) * (y ^ ((1 - c) / 2) * y ^ (-(1 - c))) := by ring
      _ = M ^ (R / 2) * y ^ (-(1 - c) / 2) := by
          rw [← Real.rpow_add hy]
          congr 2
          ring
  · have hkey : y ^ ((1 - c) / 2) ≤ (q ^ h * M ^ R) ^ (1 / 2 : ℝ) := by
      have h' := Real.rpow_le_rpow hyR h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have heq : (y ^ (1 - c)) ^ (1 / 2 : ℝ) = y ^ ((1 - c) / 2) := by
        rw [← Real.rpow_mul hy.le]
        congr 1
        ring
      rwa [heq] at h'
    rw [hsplit] at hkey
    have hy2 : 0 < y ^ ((1 - c) / 2) := Real.rpow_pos_of_pos hy _
    have hstep : q ^ (-h / 2) * y ^ ((1 - c) / 2) ≤ M ^ (R / 2) := by
      have hmul : q ^ (-h / 2) * (q ^ (h / 2) * M ^ (R / 2)) = M ^ (R / 2) := by
        calc q ^ (-h / 2) * (q ^ (h / 2) * M ^ (R / 2))
            = (q ^ (-h / 2) * q ^ (h / 2)) * M ^ (R / 2) := by ring
          _ = q ^ (-h / 2 + h / 2) * M ^ (R / 2) := by rw [← Real.rpow_add (by linarith : (0 : ℝ) < q)]
          _ = M ^ (R / 2) := by
              rw [show -h / 2 + h / 2 = (0 : ℝ) by ring, Real.rpow_zero, one_mul]
      have hle : q ^ (-h / 2) * y ^ ((1 - c) / 2)
          ≤ q ^ (-h / 2) * (q ^ (h / 2) * M ^ (R / 2)) :=
        mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hq0 _)
      rwa [hmul] at hle
    have hyinv : y ^ (-(1 - c) / 2) = (y ^ ((1 - c) / 2))⁻¹ := by
      rw [show -(1 - c) / 2 = -((1 - c) / 2) by ring, Real.rpow_neg hy.le]
    calc q ^ (-h / 2)
        = (q ^ (-h / 2) * y ^ ((1 - c) / 2)) * y ^ (-(1 - c) / 2) := by
            rw [hyinv, mul_assoc, mul_inv_cancel₀ hy2.ne', mul_one]
      _ ≤ M ^ (R / 2) * y ^ (-(1 - c) / 2) :=
          mul_le_mul_of_nonneg_right hstep (Real.rpow_nonneg hy.le _)

end Char2Chowla.Part9
