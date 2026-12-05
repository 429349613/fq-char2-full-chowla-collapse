/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part18b1OddDegFiveNinths
import Char2Chowla.Part17cDoubleFrobeniusGlobalBridge
import Char2Chowla.Part17eRegionIVAndTheorem11Assembly
import Char2Chowla.Part17gRegionIVAndTheorem11Final

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 18b2: Complete Odd-Degree Simple-Prime Local `L¹ ≤ 5/9` Bound

This module completes obligations **(O1)** and **(O3)** on top of `Part18b1OddDegFiveNinths`
(which discharged **(O2)** and the `{0,1,3}` moment reduction) and delivers the complete
unconditional odd-degree simple-prime local bound `c = 5/9` in both `Part17b` (`walshChiLocal`)
and `Part17e` (`localWalsh`) form:

* **§1 (O1) Parity-free local Walsh to `(b, c)` root-count defect bridge** (valid for ALL `f ≥ 1`):
  - `artin_schreier_surj_ker_tr`: `tr y = 0 ↔ ∃ γ, γ² + γ = y`;
  - `walsh_abs_eq_q_mul_root_defect`: `|walsh2D u v| = q · |N_b(c) + N_b(c + ξ) − 2|` on the
    half-space `tr (η u) = 0` (and `0` off it);
  - `sum_abs_walsh_eq_q_mul_sum_phi`: `∑_{u,v} |walsh2D u v| = q · ∑_{b,c} φ(N_b(c), N_b(c + ξ))`.
* **§2 (O3) Elementary odd-degree fourth-moment bound `S₂₂ ≥ q² − 6q`**:
  - `trE_one_eq_one_of_odd_deg`: `trE P hP 1 = 1` for `Odd P.natDegree`;
  - `no_quad_root_of_tr_one` and `pow_three_injective_of_no_quad_root`: `Y² + Y + 1 ≠ 0` and
    bijectivity of `x ↦ x³`;
  - `sum_fall2Z_mul_fall2Z_ge`: Route B parametrization `(Y₁, Y₂) ↦ (b, t₁, t₂, t₃, t₄)` via
    `x = 1 + Y + Y²`, `s = b / x`, `H(x) = (1 + x)² / x³`, showing
    `#{(Y₁, Y₂) : H(x_{Y₁}) = H(x_{Y₂})} ≤ 6q` and hence `S₂₂ ≥ q² − 6q`;
  - `lineDefect_le` and `sum_phi_le_five_ninths_of_no_quad_root`: `9 ∑ φ ≤ 5 q²`.
* **§3 Complete odd-degree `5/9` local theorems**:
  - `local_l1_five_ninths_of_no_quad_root`: abstract field-level `L¹ ≤ 5/9` bound;
  - `double_frob_simple_prime_local_l1_five_ninths_odd_deg`: `Part17b` normalized form;
  - `double_frob_simple_prime_local_l1_five_ninths_odd_deg_unnorm`: unnormalized `walshChiLocal`;
  - `walsh_chiP_l1_five_ninths_odd_deg`: `Part17c` `walshChiP` form;
  - `sum_abs_localWalsh_five_ninths_odd_deg`: `Part17e` unnormalized
    `∑_{u,t} |localWalsh P (chiP F₁ h₀) u t| ≤ (5/9) · 2 ^ (3 * P.natDegree)`.

Every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace Char2Chowla.Part18b2

open Finset Polynomial

/-! ## §1. (O1) Parity-free local Walsh to `(b, c)` root-count defect bridge -/

section WalshToDefectBridge

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical

omit [Fintype E] in
private lemma eq_of_add_zero {a b : E} (h : a + b = 0) : a = b :=
  (Char2Chowla.Part17b.add_eq_zero_iff_eq a b).mp h

private lemma rt2_ne_zero {z : E} (hz : z ≠ 0) : (Part2.frobEquiv E).symm z ≠ 0 := by
  intro h0
  apply hz
  rw [← Part2.frobEquiv_symm_sq z, h0]
  ring

omit [Fintype E] in
private lemma artin_schreier_eq_iff (z γ : E) :
    z ^ 2 + z = γ ^ 2 + γ ↔ z = γ ∨ z = γ + 1 := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hfac : (z + γ) * (z + γ + 1) = (z ^ 2 + z) + (γ ^ 2 + γ) := by
    calc (z + γ) * (z + γ + 1)
        = (z ^ 2 + z) + (γ ^ 2 + γ) + 2 * (z * γ) := by ring
      _ = (z ^ 2 + z) + (γ ^ 2 + γ) := by rw [h2E, zero_mul, add_zero]
  constructor
  · intro hz
    have h0 : (z + γ) * (z + γ + 1) = 0 := by
      rw [hfac, hz, CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; exact eq_of_add_zero h1
    · right
      have h2' : z + (γ + 1) = 0 := by linear_combination h2
      exact eq_of_add_zero h2'
  · rintro (rfl | rfl)
    · rfl
    · calc (γ + 1) ^ 2 + (γ + 1) = γ ^ 2 + γ + 2 * (γ + 1) := by ring
        _ = γ ^ 2 + γ := by rw [h2E, zero_mul, add_zero]

-- The half-space `{y : tr y = 0}` has cardinality `|E| / 2`.
omit [CharP E 2] in
lemma two_mul_card_ker_tr (tr : E →+ ZMod 2) (htr_ne : ∃ z : E, tr z ≠ 0) :
    2 * (Finset.univ.filter (fun y : E => tr y = 0)).card = Fintype.card E := by
  set A := Finset.univ.filter (fun y : E => tr y = 0)
  set B := Finset.univ.filter (fun y : E => ¬ (tr y = 0))
  have htot : A.card + B.card = Fintype.card E := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun y : E => tr y = 0)
    rwa [Finset.card_univ] at h
  have hsign : (A.card : ℤ) = (B.card : ℤ) := by
    have hsum0 : (∑ y : E, Part2.signZ2 (tr (1 * y))) = 0 := by
      rw [Part2.sum_signZ2_mul tr htr_ne 1]
      simp
    simp only [one_mul] at hsum0
    have hsp : (∑ y : E, Part2.signZ2 (tr y)) =
        (∑ y : E, (if tr y = 0 then (1 : ℤ) else 0)) +
          (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      unfold Part2.signZ2
      by_cases h : tr y = 0 <;> simp [h]
    have hA' : (∑ y : E, (if tr y = 0 then (1 : ℤ) else 0)) = (A.card : ℤ) := by
      rw [Finset.sum_boole]
    have hB' : (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) = -(B.card : ℤ) := by
      have h1 : (∑ y : E, (if ¬ (tr y = 0) then (-1 : ℤ) else 0)) =
          -∑ y : E, (if ¬ (tr y = 0) then (1 : ℤ) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> ring
      rw [h1, Finset.sum_boole]
    rw [hsp, hA', hB'] at hsum0
    linarith
  have hAB : A.card = B.card := Int.ofNat.inj hsign
  omega

/-- **Additive Hilbert 90 (Artin–Schreier exactness) in characteristic 2.**
Every trace-zero element is of the form `γ² + γ`. -/
theorem artin_schreier_surj_ker_tr (tr : E →+ ZMod 2)
    (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr_ne : ∃ z : E, tr z ≠ 0) (y : E) :
    tr y = 0 ↔ ∃ γ : E, γ ^ 2 + γ = y := by
  constructor
  · intro hy
    set K := Finset.univ.filter (fun z : E => tr z = 0)
    set Im := Finset.univ.image (fun γ : E => γ ^ 2 + γ)
    have hsub : Im ⊆ K := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Part2.tr_artin_schreier_zero tr htr_sq γ⟩
    have hfib : ∀ z ∈ Im, (Finset.univ.filter (fun γ : E => γ ^ 2 + γ = z)).card = 2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨γ₀, _, rfl⟩
      have hset : Finset.univ.filter (fun γ : E => γ ^ 2 + γ = γ₀ ^ 2 + γ₀) = {γ₀, γ₀ + 1} := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        exact artin_schreier_eq_iff γ γ₀
      have hne : γ₀ ≠ γ₀ + 1 := by
        intro h
        have h1 : (1 : E) = 0 := Part18b1.add_eq_zero_of_eq h
        exact one_ne_zero h1
      rw [hset, Finset.card_pair hne]
    have hcard_im : 2 * Im.card = Fintype.card E := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := fun γ : E => γ ^ 2 + γ) (s := (Finset.univ : Finset E)) (t := Im)
        (fun γ _ => Finset.mem_image_of_mem _ (Finset.mem_univ γ))
      rw [Finset.card_univ] at h
      have h2 : (∑ z ∈ Im, (Finset.univ.filter (fun γ : E => γ ^ 2 + γ = z)).card) =
          Im.card * 2 := by
        rw [Finset.sum_congr rfl (fun z hz => hfib z hz), Finset.sum_const, smul_eq_mul]
      omega
    have hcard_eq : Im.card = K.card := by
      have hK : 2 * K.card = Fintype.card E := two_mul_card_ker_tr tr htr_ne
      omega
    have hEq : Im = K := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hyK : y ∈ Im := hEq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rcases Finset.mem_image.mp hyK with ⟨γ, _, hγ⟩
    exact ⟨γ, hγ⟩
  · rintro ⟨γ, rfl⟩
    exact Part2.tr_artin_schreier_zero tr htr_sq γ

/-- The leading cubic coefficient `c₃ = η · η^{1/4} / D^{1/2}` of `Part2.walshCubic`. -/
noncomputable def walshC3 (D η : E) : E :=
  η * (Part2.frobEquiv E).symm ((Part2.frobEquiv E).symm η) / (Part2.frobEquiv E).symm D

/-- The shift parameter `ξ = c₃⁻¹` in the `(b, c)` root-count coordinates. -/
noncomputable def walshXi (D η : E) : E := (walshC3 D η)⁻¹

lemma walshC3_ne_zero {D η : E} (hD : D ≠ 0) (hη : η ≠ 0) : walshC3 D η ≠ 0 :=
  div_ne_zero (mul_ne_zero hη (rt2_ne_zero (rt2_ne_zero hη))) (rt2_ne_zero hD)

lemma walshXi_ne_zero {D η : E} (hD : D ≠ 0) (hη : η ≠ 0) : walshXi D η ≠ 0 :=
  inv_ne_zero (walshC3_ne_zero hD hη)

/-- The rescaled quadratic coefficient `b(u, v) = ξ · η · (u σ² + v)^{1/2}`. -/
noncomputable def walshB (σ D η u v : E) : E :=
  walshXi D η * (η * (Part2.frobEquiv E).symm (u * σ ^ 2 + v))

/-- Scaling `walshCubic` by `ξ = c₃⁻¹` yields the monic cubic `t³ + b t²`. -/
lemma walshXi_mul_walshCubic {σ D η u v t : E} (hD : D ≠ 0) (hη : η ≠ 0) :
    walshXi D η * Part2.walshCubic σ D η u v t = t ^ 3 + walshB σ D η u v * t ^ 2 := by
  have hc3 : walshC3 D η ≠ 0 := walshC3_ne_zero hD hη
  unfold Part2.walshCubic walshB walshXi
  dsimp only
  change (walshC3 D η)⁻¹ * (walshC3 D η * t ^ 3 +
      η * (Part2.frobEquiv E).symm (u * σ ^ 2 + v) * t ^ 2) =
    t ^ 3 + (walshC3 D η)⁻¹ * (η * (Part2.frobEquiv E).symm (u * σ ^ 2 + v)) * t ^ 2
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hc3, one_mul]
  ring

/-- The root count `#{t : Z(t)² + Z(t) = γ² + γ}` splits into `N_b(c) + N_b(c + ξ)`. -/
lemma card_artin_schreier_walshCubic {σ D η u v γ : E} (hD : D ≠ 0) (hη : η ≠ 0)
    (hγ : γ ^ 2 + γ = η * u) :
    ((Finset.univ.filter (fun t : E =>
      Part2.walshCubic σ D η u v t ^ 2 + Part2.walshCubic σ D η u v t = η * u)).card : ℤ) =
      Part18b1.Nbc (walshB σ D η u v) (walshXi D η * γ) +
        Part18b1.Nbc (walshB σ D η u v) (walshXi D η * γ + walshXi D η) := by
  set b := walshB σ D η u v
  set ξ := walshXi D η
  set c := ξ * γ
  have hξ : ξ ≠ 0 := walshXi_ne_zero hD hη
  have hZ : ∀ t : E, Part2.walshCubic σ D η u v t = γ ↔ t ^ 3 + b * t ^ 2 = c := by
    intro t
    constructor
    · intro h
      rw [← walshXi_mul_walshCubic (σ := σ) (u := u) (v := v) hD hη, h]
    · intro h
      have h' : ξ * Part2.walshCubic σ D η u v t = ξ * γ := by
        rw [walshXi_mul_walshCubic (σ := σ) (u := u) (v := v) hD hη]; exact h
      exact mul_left_cancel₀ hξ h'
  have hZ1 : ∀ t : E, Part2.walshCubic σ D η u v t = γ + 1 ↔ t ^ 3 + b * t ^ 2 = c + ξ := by
    intro t
    constructor
    · intro h
      rw [← walshXi_mul_walshCubic (σ := σ) (u := u) (v := v) hD hη, h]
      dsimp only [c]; ring
    · intro h
      have h' : ξ * Part2.walshCubic σ D η u v t = ξ * (γ + 1) := by
        rw [walshXi_mul_walshCubic (σ := σ) (u := u) (v := v) hD hη]
        calc t ^ 3 + b * t ^ 2 = c + ξ := h
          _ = ξ * (γ + 1) := by dsimp only [c]; ring
      exact mul_left_cancel₀ hξ h'
  have hset : Finset.univ.filter (fun t : E =>
      Part2.walshCubic σ D η u v t ^ 2 + Part2.walshCubic σ D η u v t = η * u) =
      Part18b1.Nset b c ∪ Part18b1.Nset b (c + ξ) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Part18b1.mem_Nset]
    rw [← hγ, artin_schreier_eq_iff, hZ t, hZ1 t]
  have hdisj : Disjoint (Part18b1.Nset b c) (Part18b1.Nset b (c + ξ)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Part18b1.mem_Nset] at ht1 ht2
    have hcc : c = c + ξ := ht1.symm.trans ht2
    exact hξ (Part18b1.add_eq_zero_of_eq hcc)
  rw [hset, Finset.card_union_of_disjoint hdisj, Nat.cast_add, Part18b1.Nbc_def, Part18b1.Nbc_def]

/-- **Obligation (O1), Part 1 — Pointwise defect formula.**
On the half-space `tr (η u) = 0`, for any `γ` with `γ² + γ = η u`,
`|walsh2D u v| = q · |N_b(c) + N_b(c + ξ) − 2|` with `b = walshB σ D η u v` and `c = ξ γ`. -/
theorem walsh_abs_eq_q_mul_root_defect
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D η u v γ : E) (hD : D ≠ 0) (hη : η ≠ 0)
    (hγ : γ ^ 2 + γ = η * u) :
    |Part2.walsh2D tr σ D η u v| =
      (Fintype.card E : ℤ) *
        |Part18b1.Nbc (walshB σ D η u v) (walshXi D η * γ) +
          Part18b1.Nbc (walshB σ D η u v) (walshXi D η * γ + walshXi D η) - 2| := by
  have htr0 : tr (η * u) = 0 := by
    rw [← hγ]; exact Part2.tr_artin_schreier_zero tr htr_sq γ
  have hW := Part2.exact_2d_walsh_master_identity tr htr_sq htr_ne σ D η u v hD hη
  dsimp only at hW
  rw [hW, htr0, Part2.signZ2_zero, abs_mul, Part2.abs_signZ2, one_mul,
    card_artin_schreier_walshCubic hD hη hγ]
  have hring :
      (Fintype.card E : ℤ) *
          (Part18b1.Nbc (walshB σ D η u v) (walshXi D η * γ) +
            Part18b1.Nbc (walshB σ D η u v) (walshXi D η * γ + walshXi D η)) -
        (Fintype.card E : ℤ) * (1 + 1) =
      (Fintype.card E : ℤ) *
        (Part18b1.Nbc (walshB σ D η u v) (walshXi D η * γ) +
          Part18b1.Nbc (walshB σ D η u v) (walshXi D η * γ + walshXi D η) - 2) := by ring
  rw [hring, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Off the half-space (`tr (η u) ≠ 0`), `|walsh2D u v| = 0`. -/
theorem walsh_abs_eq_zero_off_half_space
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D η u v : E) (hD : D ≠ 0) (hη : η ≠ 0) (hu : tr (η * u) ≠ 0) :
    |Part2.walsh2D tr σ D η u v| = 0 := by
  have hu1 : tr (η * u) = 1 := (Part17b.zmod2_dichotomy (tr (η * u))).resolve_left hu
  rw [Part2.exact_2d_walsh_trace_one_vanish tr htr_sq htr_ne σ D η u v hD hη hu1, abs_zero]

/-- Elementary pointwise identity `|n₁ + n₂ − 2| = (n₁ + n₂ − 2) + 2 φ(n₁, n₂)` for `n₁, n₂ ≥ 0`. -/
lemma abs_add_sub_two_eq_add_two_phi {n1 n2 : ℤ} (h1 : 0 ≤ n1) (h2 : 0 ≤ n2) :
    |n1 + n2 - 2| = (n1 + n2 - 2) + 2 * Part18b1.phi n1 n2 := by
  unfold Part18b1.phi
  by_cases h0 : n1 = 0 ∧ n2 = 0
  · rcases h0 with ⟨rfl, rfl⟩
    decide
  · by_cases h12 : n1 + n2 = 1
    · simp only [h0, h12, ↓reduceIte]
      norm_num
    · have hge : 2 ≤ n1 + n2 := by omega
      simp only [h0, h12, ↓reduceIte]
      rw [abs_of_nonneg (by omega)]
      ring

/-- The `2`-to-`1` parametrization `Φ(b, c) = (u, v)` from `(b, c)`-space onto the half-space
`{(u, v) : tr (η u) = 0}`. -/
noncomputable def bcToUV (σ D η : E) (p : E × E) : E × E :=
  let c3 := walshC3 D η
  let γ := c3 * p.2
  let u := η⁻¹ * (γ ^ 2 + γ)
  let w := (η⁻¹ * (c3 * p.1)) ^ 2
  (u, w + u * σ ^ 2)

lemma bcToUV_spec {σ D η : E} (hD : D ≠ 0) (hη : η ≠ 0) (b c : E) :
    η * (bcToUV σ D η (b, c)).1 = (walshC3 D η * c) ^ 2 + walshC3 D η * c ∧
      walshB σ D η (bcToUV σ D η (b, c)).1 (bcToUV σ D η (b, c)).2 = b ∧
      walshXi D η * (walshC3 D η * c) = c := by
  have hc3 : walshC3 D η ≠ 0 := walshC3_ne_zero hD hη
  dsimp only [bcToUV]
  refine ⟨?_, ?_, ?_⟩
  · rw [← mul_assoc, mul_inv_cancel₀ hη, one_mul]
  · unfold walshB walshXi
    have hw : η⁻¹ * ((walshC3 D η * c) ^ 2 + walshC3 D η * c) * σ ^ 2 +
        ((η⁻¹ * (walshC3 D η * b)) ^ 2 +
          η⁻¹ * ((walshC3 D η * c) ^ 2 + walshC3 D η * c) * σ ^ 2) =
        (η⁻¹ * (walshC3 D η * b)) ^ 2 := by
      set z := η⁻¹ * ((walshC3 D η * c) ^ 2 + walshC3 D η * c) * σ ^ 2
      calc z + ((η⁻¹ * (walshC3 D η * b)) ^ 2 + z)
          = (η⁻¹ * (walshC3 D η * b)) ^ 2 + (z + z) := by ring
        _ = (η⁻¹ * (walshC3 D η * b)) ^ 2 := by rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hw]
    have hrt : (Part2.frobEquiv E).symm ((η⁻¹ * (walshC3 D η * b)) ^ 2) =
        η⁻¹ * (walshC3 D η * b) := by
      exact (Part2.frobEquiv E).symm_apply_apply _
    rw [hrt]
    field_simp [hη, hc3]
  · unfold walshXi
    rw [← mul_assoc, inv_mul_cancel₀ hc3, one_mul]

lemma bcToUV_fiber_card {σ D η : E} (tr : E →+ ZMod 2)
    (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr_ne : ∃ z : E, tr z ≠ 0)
    (hD : D ≠ 0) (hη : η ≠ 0) (q : E × E) :
    (Finset.univ.filter (fun p : E × E => bcToUV σ D η p = q)).card =
      if tr (η * q.1) = 0 then 2 else 0 := by
  have hc3 : walshC3 D η ≠ 0 := walshC3_ne_zero hD hη
  have hξ : walshXi D η ≠ 0 := walshXi_ne_zero hD hη
  by_cases hq : tr (η * q.1) = 0
  · simp only [hq, ↓reduceIte]
    obtain ⟨γ, hγ⟩ := (artin_schreier_surj_ker_tr tr htr_sq htr_ne (η * q.1)).mp hq
    set b₀ := walshB σ D η q.1 q.2
    set c₀ := walshXi D η * γ
    have hset : Finset.univ.filter (fun p : E × E => bcToUV σ D η p = q) =
        {(b₀, c₀), (b₀, c₀ + walshXi D η)} := by
      ext ⟨b, c⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hp
        obtain ⟨h1, h2, h3⟩ := bcToUV_spec (σ := σ) hD hη b c
        rw [hp] at h1 h2
        have hb : b = b₀ := h2.symm
        have hcc : (walshC3 D η * c) ^ 2 + walshC3 D η * c = γ ^ 2 + γ := h1.symm.trans hγ.symm
        rcases (artin_schreier_eq_iff _ γ).mp hcc with hγ1 | hγ2
        · left
          refine Prod.ext hb ?_
          rw [← h3, hγ1]
        · right
          refine Prod.ext hb ?_
          rw [← h3, hγ2]; dsimp only [c₀]; ring
      · rintro (h | h)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          have hc3c : walshC3 D η * c₀ = γ := by
            dsimp only [c₀]; unfold walshXi; rw [← mul_assoc, mul_inv_cancel₀ hc3, one_mul]
          refine Prod.ext ?_ ?_
          · dsimp only [bcToUV]
            rw [hc3c, hγ, ← mul_assoc, inv_mul_cancel₀ hη, one_mul]
          · dsimp only [bcToUV]
            rw [hc3c, hγ, show η⁻¹ * (η * q.1) = q.1 by field_simp [hη]]
            have hcb : η⁻¹ * (walshC3 D η * b₀) = (Part2.frobEquiv E).symm (q.1 * σ ^ 2 + q.2) := by
              dsimp only [b₀]; unfold walshB walshXi
              field_simp [hη, hc3]
            rw [hcb, Part2.frobEquiv_symm_sq]
            calc q.1 * σ ^ 2 + q.2 + q.1 * σ ^ 2
                = q.2 + (q.1 * σ ^ 2 + q.1 * σ ^ 2) := by ring
              _ = q.2 := by rw [CharTwo.add_self_eq_zero, add_zero]
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          have hc3c : walshC3 D η * (c₀ + walshXi D η) = γ + 1 := by
            dsimp only [c₀]; unfold walshXi
            rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hc3, one_mul]
          have hγ1 : (γ + 1) ^ 2 + (γ + 1) = η * q.1 := by
            rw [(artin_schreier_eq_iff (γ + 1) γ).mpr (Or.inr rfl), hγ]
          refine Prod.ext ?_ ?_
          · dsimp only [bcToUV]
            rw [hc3c, hγ1, ← mul_assoc, inv_mul_cancel₀ hη, one_mul]
          · dsimp only [bcToUV]
            rw [hc3c, hγ1, show η⁻¹ * (η * q.1) = q.1 by field_simp [hη]]
            have hcb : η⁻¹ * (walshC3 D η * b₀) = (Part2.frobEquiv E).symm (q.1 * σ ^ 2 + q.2) := by
              dsimp only [b₀]; unfold walshB walshXi
              field_simp [hη, hc3]
            rw [hcb, Part2.frobEquiv_symm_sq]
            calc q.1 * σ ^ 2 + q.2 + q.1 * σ ^ 2
                = q.2 + (q.1 * σ ^ 2 + q.1 * σ ^ 2) := by ring
              _ = q.2 := by rw [CharTwo.add_self_eq_zero, add_zero]
    have hne : (b₀, c₀) ≠ (b₀, c₀ + walshXi D η) := fun h =>
      hξ (Part18b1.add_eq_zero_of_eq (Prod.mk.inj h).2)
    rw [hset, Finset.card_pair hne]
  · simp only [hq, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨b, c⟩ _ hp
    obtain ⟨h1, _, _⟩ := bcToUV_spec (σ := σ) hD hη b c
    rw [hp] at h1
    apply hq
    rw [h1]
    exact Part2.tr_artin_schreier_zero tr htr_sq _

/-- **Obligation (O1), Part 2 — Exact `L¹` bridge to `Part18b1.phi` (parity-free, all `f ≥ 1`).**
`∑_{u, v} |walsh2D u v| = q · ∑_{b, c} φ(N_b(c), N_b(c + ξ))`. -/
theorem sum_abs_walsh_eq_q_mul_sum_phi
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0)
    (σ D η : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    (∑ p : E × E, |Part2.walsh2D tr σ D η p.1 p.2|) =
      (Fintype.card E : ℤ) *
        (∑ b : E, ∑ c : E,
          Part18b1.phi (Part18b1.Nbc b c) (Part18b1.Nbc b (c + walshXi D η))) := by
  set ξ := walshXi D η
  -- Step 1: 2 * ∑_{u,v} |W(u,v)| = ∑_{b,c} |W(Φ(b,c))| via fiberwise sum of Φ = bcToUV.
  have h2sum :
      2 * (∑ q : E × E, |Part2.walsh2D tr σ D η q.1 q.2|) =
        ∑ p : E × E, |Part2.walsh2D tr σ D η (bcToUV σ D η p).1 (bcToUV σ D η p).2| := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (E × E))) (t := (Finset.univ : Finset (E × E)))
      (g := bcToUV σ D η) (fun _ _ => Finset.mem_univ _)
      (f := fun p : E × E => |Part2.walsh2D tr σ D η (bcToUV σ D η p).1 (bcToUV σ D η p).2|)
    rw [← hfib]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    have hconst : (∑ p ∈ Finset.univ.filter (fun p : E × E => bcToUV σ D η p = q),
        |Part2.walsh2D tr σ D η (bcToUV σ D η p).1 (bcToUV σ D η p).2|) =
        ((Finset.univ.filter (fun p : E × E => bcToUV σ D η p = q)).card : ℤ) *
          |Part2.walsh2D tr σ D η q.1 q.2| := by
      have hcongr : (∑ p ∈ Finset.univ.filter (fun p : E × E => bcToUV σ D η p = q),
          |Part2.walsh2D tr σ D η (bcToUV σ D η p).1 (bcToUV σ D η p).2|) =
          ∑ _p ∈ Finset.univ.filter (fun p : E × E => bcToUV σ D η p = q),
            |Part2.walsh2D tr σ D η q.1 q.2| :=
        Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hconst, bcToUV_fiber_card tr htr_sq htr_ne hD hη q]
    by_cases hq : tr (η * q.1) = 0
    · simp [hq]
    · simp only [hq, ↓reduceIte, Nat.cast_zero, zero_mul]
      rw [walsh_abs_eq_zero_off_half_space tr htr_sq htr_ne σ D η q.1 q.2 hD hη hq, mul_zero]
  -- Step 2: Evaluate |W(Φ(b,c))| = q · |N_b(c) + N_b(c + ξ) − 2|.
  have hRHS1 :
      (∑ p : E × E, |Part2.walsh2D tr σ D η (bcToUV σ D η p).1 (bcToUV σ D η p).2|) =
        (Fintype.card E : ℤ) *
          ∑ b : E, ∑ c : E, |Part18b1.Nbc b c + Part18b1.Nbc b (c + ξ) - 2| := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    obtain ⟨h1, h2, h3⟩ := bcToUV_spec (σ := σ) hD hη b c
    have hW := walsh_abs_eq_q_mul_root_defect tr htr_sq htr_ne σ D η
      (bcToUV σ D η (b, c)).1 (bcToUV σ D η (b, c)).2 (walshC3 D η * c) hD hη h1.symm
    rw [h2, h3] at hW
    exact hW
  -- Step 3: ∑_{b,c} |N_b(c) + N_b(c+ξ) − 2| = 2 ∑_{b,c} φ(N_b(c), N_b(c+ξ)).
  have hzero_mean :
      (∑ b : E, ∑ c : E, (Part18b1.Nbc b c + Part18b1.Nbc b (c + ξ) - 2)) = 0 := by
    have hσ : Function.Involutive (fun c : E => c + ξ) := fun c => by
      dsimp only; rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    have hS1 : (∑ b : E, ∑ c : E, Part18b1.Nbc b c) = (Fintype.card E : ℤ) ^ 2 := by
      simp_rw [Part18b1.sum_Nbc]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    have hS2 : (∑ b : E, ∑ c : E, Part18b1.Nbc b (c + ξ)) = (Fintype.card E : ℤ) ^ 2 := by
      have hrew : (∑ b : E, ∑ c : E, Part18b1.Nbc b (c + ξ)) =
          ∑ b : E, ∑ c : E, Part18b1.Nbc b c :=
        Finset.sum_congr rfl (fun b _ =>
          Fintype.sum_equiv hσ.toPerm (fun c => Part18b1.Nbc b (c + ξ))
            (fun c => Part18b1.Nbc b c) (fun _ => rfl))
      rw [hrew, hS1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hS1, hS2, Part18b1.sum_const_int]
    ring
  have hphi_sum :
      (∑ b : E, ∑ c : E, |Part18b1.Nbc b c + Part18b1.Nbc b (c + ξ) - 2|) =
        2 * ∑ b : E, ∑ c : E, Part18b1.phi (Part18b1.Nbc b c) (Part18b1.Nbc b (c + ξ)) := by
    have hpt : ∀ b c : E,
        |Part18b1.Nbc b c + Part18b1.Nbc b (c + ξ) - 2| =
          (Part18b1.Nbc b c + Part18b1.Nbc b (c + ξ) - 2) +
            2 * Part18b1.phi (Part18b1.Nbc b c) (Part18b1.Nbc b (c + ξ)) :=
      fun b c => abs_add_sub_two_eq_add_two_phi (Part18b1.Nbc_nonneg b c)
        (Part18b1.Nbc_nonneg b (c + ξ))
    simp_rw [hpt, Finset.sum_add_distrib, hzero_mean, zero_add, ← Finset.mul_sum]
  rw [hRHS1, hphi_sum] at h2sum
  linarith

end WalshToDefectBridge

/-! ## §2. (O3) Elementary odd-degree fourth-moment bound `S₂₂ ≥ q² − 6q` -/

section OddDegFourthMoment

/-- For a monic polynomial `P ∈ (ZMod 2)[X]` of odd degree, `trE P hP 1 = 1`. -/
theorem trE_one_eq_one_of_odd_deg {P : (ZMod 2)[X]} (hP : P.Monic) (hodd : Odd P.natDegree) :
    Part17b.trE P hP 1 = 1 := by
  have h1 : 1 ≤ P.natDegree := by
    rcases hodd with ⟨k, hk⟩; omega
  have hmk1 : (1 : AdjoinRoot P) = AdjoinRoot.mk P 1 := (map_one (AdjoinRoot.mk P)).symm
  rw [hmk1, Part17b.trE_mk hP h1, mul_one]
  have hdeg : (Polynomial.derivative P).natDegree < P.natDegree :=
    Polynomial.natDegree_derivative_lt (by omega)
  rw [Part11.resInf_eq_coeff h1,
    Part11.modByMonic_eq_self_of_natDegree_lt hP hdeg,
    Polynomial.coeff_derivative]
  have hsub : P.natDegree - 1 + 1 = P.natDegree := by omega
  rw [hsub, hP.coeff_natDegree, one_mul]
  rcases hodd with ⟨k, hk⟩
  rw [hk]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul, zero_add]

/-- Whenever `tr (1) = 1` (e.g. `Odd P.natDegree`), `Y² + Y + 1 ≠ 0` for all `Y ∈ E`. -/
theorem no_quad_root_of_tr_one {E : Type*} [Field E] [CharP E 2]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x) (htr1 : tr 1 = 1) (Y : E) :
    Y ^ 2 + Y + 1 ≠ 0 := by
  intro h0
  have ht := congrArg tr h0
  rw [map_add, map_zero, Part2.tr_artin_schreier_zero tr htr_sq Y, zero_add, htr1] at ht
  exact absurd ht (by decide)

variable {E : Type*} [Field E] [CharP E 2] [Fintype E]

open scoped Classical

-- Under `∀ Y, Y² + Y + 1 ≠ 0`, cubing `x ↦ x³` is injective on `E`.
omit [Fintype E] in
theorem pow_three_injective_of_no_quad_root (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) :
    Function.Injective (fun x : E => x ^ 3) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have hb0 : b ≠ 0 := by
    intro hb
    rw [hb, zero_pow (by decide : 3 ≠ 0)] at hab
    exact hne (by rw [eq_zero_of_pow_eq_zero hab, hb])
  have hfac : (a + b) * (a ^ 2 + a * b + b ^ 2) = 0 := by
    calc (a + b) * (a ^ 2 + a * b + b ^ 2)
        = a ^ 3 + b ^ 3 + 2 * (a ^ 2 * b + a * b ^ 2) := by ring
      _ = a ^ 3 + b ^ 3 := by rw [h2E, zero_mul, add_zero]
      _ = 0 := by rw [hab, CharTwo.add_self_eq_zero]
  have hab_ne : a + b ≠ 0 := fun h0 => hne ((Part17b.add_eq_zero_iff_eq a b).mp h0)
  have hq : a ^ 2 + a * b + b ^ 2 = 0 := (mul_eq_zero.mp hfac).resolve_left hab_ne
  apply hno (a / b)
  have hdiv : (a / b) ^ 2 + a / b + 1 = (a ^ 2 + a * b + b ^ 2) / b ^ 2 := by
    field_simp [hb0]
  rw [hdiv, hq, zero_div]

/-- The cube-root equivalence `x ↦ x³` on a finite char-2 field with `Y² + Y + 1 ≠ 0`. -/
noncomputable def cubeEquiv (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) : E ≃ E :=
  Equiv.ofBijective (fun x : E => x ^ 3)
    ((Finite.injective_iff_bijective).mp (pow_three_injective_of_no_quad_root hno))

lemma cubeEquiv_symm_cube (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) (z : E) :
    ((cubeEquiv hno).symm z) ^ 3 = z :=
  (cubeEquiv hno).apply_symm_apply z

/-- Route B rational invariant `x_Y = 1 + Y + Y²` and `H(x) = (1 + x)² / x³`. -/
def xOf (Y : E) : E := 1 + Y + Y ^ 2

noncomputable def Hval (x : E) : E := (1 + x) ^ 2 / x ^ 3

omit [CharP E 2] [Fintype E] in
lemma xOf_ne_zero (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) (Y : E) : xOf Y ≠ 0 := by
  unfold xOf
  intro h
  apply hno Y
  linear_combination h

-- The cubic value identity `F_b((b / x_Y) Y) = b³ H(x_Y)`.
omit [Fintype E] in
lemma cubic_val_eq_cube_mul_Hval {b Y : E} (hx : xOf Y ≠ 0) :
    (b / xOf Y * Y) ^ 3 + b * (b / xOf Y * Y) ^ 2 = b ^ 3 * Hval (xOf Y) := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  have h1x : (1 + xOf Y) ^ 2 = Y ^ 2 + Y ^ 4 := by
    unfold xOf
    calc (1 + (1 + Y + Y ^ 2)) ^ 2
        = Y ^ 2 + Y ^ 4 + 2 * (2 + 2 * Y + 2 * Y ^ 2 + Y ^ 3) := by ring
      _ = Y ^ 2 + Y ^ 4 := by rw [h2E, zero_mul, add_zero]
  have hnum : Y ^ 3 + xOf Y * Y ^ 2 = Y ^ 2 + Y ^ 4 := by
    unfold xOf
    calc Y ^ 3 + (1 + Y + Y ^ 2) * Y ^ 2
        = Y ^ 2 + Y ^ 4 + 2 * Y ^ 3 := by ring
      _ = Y ^ 2 + Y ^ 4 := by rw [h2E, zero_mul, add_zero]
  unfold Hval
  rw [h1x]
  field_simp [hx]
  linear_combination b ^ 3 * hnum

/-- Each fibre `{Y : x_Y = x}` has cardinality at most `2`. -/
lemma card_xOf_fiber_le_two (x : E) :
    (Finset.univ.filter (fun Y : E => xOf Y = x)).card ≤ 2 := by
  set F := Finset.univ.filter (fun Y : E => xOf Y = x)
  by_cases hne : F.Nonempty
  · obtain ⟨Y₀, hY₀⟩ := hne
    have hx0 : 1 + Y₀ + Y₀ ^ 2 = x := (Finset.mem_filter.mp hY₀).2
    have hsub : F ⊆ {Y₀, Y₀ + 1} := by
      intro Y hY
      have hxY : 1 + Y + Y ^ 2 = x := (Finset.mem_filter.mp hY).2
      have heq : Y ^ 2 + Y = Y₀ ^ 2 + Y₀ := by
        have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
        have hsum : (Y ^ 2 + Y) + (Y₀ ^ 2 + Y₀) = 0 := by
          calc (Y ^ 2 + Y) + (Y₀ ^ 2 + Y₀)
              = (1 + Y + Y ^ 2) + (1 + Y₀ + Y₀ ^ 2) - 2 := by ring
            _ = (x + x) - 0 := by rw [hxY, hx0, h2E]
            _ = 0 := by rw [CharTwo.add_self_eq_zero, sub_self]
        exact (Part17b.add_eq_zero_iff_eq _ _).mp hsum
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact (artin_schreier_eq_iff Y Y₀).mp heq
    calc F.card ≤ ({Y₀, Y₀ + 1} : Finset E).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-- For each fixed `x' ≠ 0`, at most `3` elements `x ≠ 0` satisfy `H(x) = H(x')`. -/
lemma card_Hval_eq_le_three {x' : E} (hx' : x' ≠ 0) :
    (Finset.univ.filter (fun x : E => x ≠ 0 ∧ Hval x = Hval x')).card ≤ 3 := by
  have h2E : (2 : E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 2
  let P : E[X] := C (1 + x' ^ 2) * X ^ 3 + C (x' ^ 3) * X ^ 2 + C (x' ^ 3)
  have hP0 : P ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero,
      zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] at hev
    exact pow_ne_zero 3 hx' hev
  have hPdeg : P.natDegree ≤ 3 := by
    calc P.natDegree
        ≤ max (C (1 + x' ^ 2) * X ^ 3 + C (x' ^ 3) * X ^ 2).natDegree (C (x' ^ 3)).natDegree :=
          natDegree_add_le _ _
      _ ≤ max (max (C (1 + x' ^ 2) * X ^ 3).natDegree (C (x' ^ 3) * X ^ 2).natDegree) 0 := by
          refine max_le_max (natDegree_add_le _ _) (by simp)
      _ ≤ max (max 3 2) 0 := by
          refine max_le_max (max_le_max ?_ ?_) le_rfl
          · exact (natDegree_C_mul_le _ _).trans (by simp)
          · exact (natDegree_C_mul_le _ _).trans (by simp)
      _ = 3 := by decide
  have hsub : Finset.univ.filter (fun x : E => x ≠ 0 ∧ Hval x = Hval x') ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨_, hx0, hH⟩ := Finset.mem_filter.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot]
    simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    unfold Hval at hH
    have hmul : (1 + x) ^ 2 * x' ^ 3 = (1 + x') ^ 2 * x ^ 3 :=
      (div_eq_div_iff (pow_ne_zero 3 hx0) (pow_ne_zero 3 hx')).mp hH
    have hsq1 : (1 + x) ^ 2 = 1 + x ^ 2 := by rw [CharTwo.add_sq, one_pow]
    have hsq2 : (1 + x') ^ 2 = 1 + x' ^ 2 := by rw [CharTwo.add_sq, one_pow]
    rw [hsq1, hsq2] at hmul
    have hsum : (1 + x ^ 2) * x' ^ 3 + (1 + x' ^ 2) * x ^ 3 = 0 := by
      rw [hmul, CharTwo.add_self_eq_zero]
    linear_combination hsum
  calc (Finset.univ.filter (fun x : E => x ≠ 0 ∧ Hval x = Hval x')).card
      ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 3 := hPdeg

/-- For each fixed `Y'`, at most `6` elements `Y` satisfy `H(x_Y) = H(x_{Y'})`. -/
lemma card_Hval_xOf_eq_le_six (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) (Y' : E) :
    (Finset.univ.filter (fun Y : E => Hval (xOf Y) = Hval (xOf Y'))).card ≤ 6 := by
  set S := Finset.univ.filter (fun Y : E => Hval (xOf Y) = Hval (xOf Y'))
  set Xset := Finset.univ.filter (fun x : E => x ≠ 0 ∧ Hval x = Hval (xOf Y'))
  have hmaps : ∀ Y ∈ S, xOf Y ∈ Xset := by
    intro Y hY
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, xOf_ne_zero hno Y, (Finset.mem_filter.mp hY).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hle : (∑ x ∈ Xset, (S.filter (fun Y : E => xOf Y = x)).card) ≤ ∑ _x ∈ Xset, 2 := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    calc (S.filter (fun Y : E => xOf Y = x)).card
        ≤ (Finset.univ.filter (fun Y : E => xOf Y = x)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      _ ≤ 2 := card_xOf_fiber_le_two x
  calc (∑ x ∈ Xset, (S.filter (fun Y : E => xOf Y = x)).card)
      ≤ ∑ _x ∈ Xset, 2 := hle
    _ = Xset.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 3 * 2 := Nat.mul_le_mul_right 2 (card_Hval_eq_le_three (xOf_ne_zero hno Y'))
    _ = 6 := rfl

/-- Total number of colliding pairs `(Y₁, Y₂)` with `H(x_{Y₁}) = H(x_{Y₂})` is at most `6 q`. -/
lemma card_bad_Hval_pairs_le (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) :
    (Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))).card ≤
      6 * Fintype.card E := by
  set Bad := Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := Prod.snd) (s := Bad) (t := (Finset.univ : Finset E)) (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  have hle : (∑ Y' : E, (Bad.filter (fun p : E × E => p.2 = Y')).card) ≤
      ∑ _Y' : E, 6 := by
    refine Finset.sum_le_sum (fun Y' _ => ?_)
    have hbij : (Bad.filter (fun p : E × E => p.2 = Y')).card =
        (Finset.univ.filter (fun Y : E => Hval (xOf Y) = Hval (xOf Y'))).card := by
      refine Finset.card_bij (fun (p : E × E) _ => p.1) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpB, hp2⟩ := Finset.mem_filter.mp hp
        have hH := (Finset.mem_filter.mp hpB).2
        rw [hp2] at hH
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
      · intro p1 hp1 p2 hp2 h1
        exact Prod.ext h1 ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
      · intro Y hY
        refine ⟨(Y, Y'), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hY).2⟩, rfl⟩
    rw [hbij]
    exact card_Hval_xOf_eq_le_six hno Y'
  calc (∑ Y' : E, (Bad.filter (fun p : E × E => p.2 = Y')).card)
      ≤ ∑ _Y' : E, 6 := hle
    _ = Fintype.card E * 6 := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = 6 * Fintype.card E := by ring

/-- The quadruple set `QuadSet b ξ` counting `∑_c (N_b(c))₂ (N_b(c + ξ))₂`. -/
noncomputable def QuadSet (b ξ : E) : Finset ((E × E) × (E × E)) :=
  Finset.univ.filter (fun q : (E × E) × (E × E) =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
      q.1.1 ^ 3 + b * q.1.1 ^ 2 = q.1.2 ^ 3 + b * q.1.2 ^ 2 ∧
      q.2.1 ^ 3 + b * q.2.1 ^ 2 = q.2.2 ^ 3 + b * q.2.2 ^ 2 ∧
      q.2.1 ^ 3 + b * q.2.1 ^ 2 = q.1.1 ^ 3 + b * q.1.1 ^ 2 + ξ)

omit [CharP E 2] in
lemma mem_QuadSet {b ξ t1 t2 t3 t4 : E} :
    ((t1, t2), (t3, t4)) ∈ QuadSet b ξ ↔
      t1 ≠ t2 ∧ t3 ≠ t4 ∧
        t1 ^ 3 + b * t1 ^ 2 = t2 ^ 3 + b * t2 ^ 2 ∧
        t3 ^ 3 + b * t3 ^ 2 = t4 ^ 3 + b * t4 ^ 2 ∧
        t3 ^ 3 + b * t3 ^ 2 = t1 ^ 3 + b * t1 ^ 2 + ξ := by
  simp [QuadSet]

omit [CharP E 2] in
lemma sum_fall2Z_mul_fall2Z_eq_card_QuadSet (b ξ : E) :
    (∑ c : E, Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      ((QuadSet b ξ).card : ℤ) := by
  have hsum : (∑ c : E,
      Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ))) =
      ((∑ c : E, ((Part18b1.Nset b c).offDiag).card *
        ((Part18b1.Nset b (c + ξ)).offDiag).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Part18b1.fall2Z_Nbc, Part18b1.fall2Z_Nbc, Nat.cast_mul]
  rw [hsum]
  congr 1
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun q : (E × E) × (E × E) => q.1.1 ^ 3 + b * q.1.1 ^ 2)
    (s := QuadSet b ξ) (t := (Finset.univ : Finset E)) (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← Finset.card_product]
  refine Finset.card_bij (fun (q : (E × E) × (E × E)) _ => q) ?_ ?_ ?_
  · intro ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ hq
    rw [Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag] at hq
    obtain ⟨⟨hm1, hm2, hne1⟩, ⟨hm3, hm4, hne2⟩⟩ := hq
    rw [Part18b1.mem_Nset] at hm1 hm2 hm3 hm4
    refine Finset.mem_filter.mpr ⟨mem_QuadSet.mpr ⟨hne1, hne2, hm1.trans hm2.symm,
      hm3.trans hm4.symm, hm3.trans (by rw [hm1])⟩, hm1⟩
  · intro _ _ _ _ h; exact h
  · intro ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩ hq
    obtain ⟨hqQ, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨hne1, hne2, h1, h2, h3⟩ := mem_QuadSet.mp hqQ
    refine ⟨((t1, t2), (t3, t4)), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_offDiag, Finset.mem_offDiag]
    simp only [Part18b1.mem_Nset]
    exact ⟨⟨hqc, h1.symm.trans hqc, hne1⟩, ⟨h3.trans (by rw [hqc]), h2.symm.trans (h3.trans (by rw [hqc])), hne2⟩⟩

/-- Route B exact bijection: `∑_b |QuadSet b ξ| = #{(Y₁, Y₂) : H(x_{Y₁}) ≠ H(x_{Y₂})}`. -/
lemma sum_card_QuadSet_eq_good_pairs (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) {ξ : E} (hξ : ξ ≠ 0) :
    (Finset.univ.filter (fun p : E × E => Hval (xOf p.1) ≠ Hval (xOf p.2))).card =
      ∑ b : E, (QuadSet b ξ).card := by
  let : DecidableEq (E × E) := Classical.decEq (E × E)
  let : DecidableEq ((E × E) × (E × E)) := Classical.decEq ((E × E) × (E × E))
  rw [Part18b1.sum_card_fst (fun b : E => QuadSet b ξ)]
  let bOf : E × E → E := fun p =>
    (cubeEquiv hno).symm (ξ / (Hval (xOf p.1) + Hval (xOf p.2)))
  let s1Of : E × E → E := fun p => bOf p / xOf p.1
  let s2Of : E × E → E := fun p => bOf p / xOf p.2
  refine Finset.card_bij
    (fun (p : E × E) _ =>
      (bOf p, ((s1Of p * p.1, s1Of p * p.1 + s1Of p),
               (s2Of p * p.2, s2Of p * p.2 + s2Of p)))) ?_ ?_ ?_
  · intro p hp
    have hHne : Hval (xOf p.1) ≠ Hval (xOf p.2) := (Finset.mem_filter.mp hp).2
    have hΔ : Hval (xOf p.1) + Hval (xOf p.2) ≠ 0 :=
      fun h0 => hHne ((Part17b.add_eq_zero_iff_eq _ _).mp h0)
    have hb3 : (bOf p) ^ 3 = ξ / (Hval (xOf p.1) + Hval (xOf p.2)) :=
      cubeEquiv_symm_cube hno _
    have hb0 : bOf p ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 3 ≠ 0)] at hb3
      exact div_ne_zero hξ hΔ hb3.symm
    have hx1 : xOf p.1 ≠ 0 := xOf_ne_zero hno p.1
    have hx2 : xOf p.2 ≠ 0 := xOf_ne_zero hno p.2
    have hs1 : s1Of p ≠ 0 := div_ne_zero hb0 hx1
    have hs2 : s2Of p ≠ 0 := div_ne_zero hb0 hx2
    have hb1 : bOf p = s1Of p + s1Of p * p.1 + (s1Of p * p.1) ^ 2 / s1Of p := by
      dsimp only [s1Of]
      have hmul : bOf p / xOf p.1 * xOf p.1 = bOf p := div_mul_cancel₀ _ hx1
      calc bOf p = bOf p / xOf p.1 * (1 + p.1 + p.1 ^ 2) := hmul.symm
        _ = bOf p / xOf p.1 + bOf p / xOf p.1 * p.1 +
              (bOf p / xOf p.1 * p.1) ^ 2 / (bOf p / xOf p.1) := by
            field_simp [hs1, hx1]
    have hb2 : bOf p = s2Of p + s2Of p * p.2 + (s2Of p * p.2) ^ 2 / s2Of p := by
      dsimp only [s2Of]
      have hmul : bOf p / xOf p.2 * xOf p.2 = bOf p := div_mul_cancel₀ _ hx2
      calc bOf p = bOf p / xOf p.2 * (1 + p.2 + p.2 ^ 2) := hmul.symm
        _ = bOf p / xOf p.2 + bOf p / xOf p.2 * p.2 +
              (bOf p / xOf p.2 * p.2) ^ 2 / (bOf p / xOf p.2) := by
            field_simp [hs2, hx2]
    have hval1 : (s1Of p * p.1) ^ 3 + bOf p * (s1Of p * p.1) ^ 2 =
        (bOf p) ^ 3 * Hval (xOf p.1) := cubic_val_eq_cube_mul_Hval hx1
    have hval2 : (s2Of p * p.2) ^ 3 + bOf p * (s2Of p * p.2) ^ 2 =
        (bOf p) ^ 3 * Hval (xOf p.2) := cubic_val_eq_cube_mul_Hval hx2
    have hdiff : (bOf p) ^ 3 * Hval (xOf p.2) = (bOf p) ^ 3 * Hval (xOf p.1) + ξ := by
      have hsum : (bOf p) ^ 3 * Hval (xOf p.1) + (bOf p) ^ 3 * Hval (xOf p.2) = ξ := by
        calc (bOf p) ^ 3 * Hval (xOf p.1) + (bOf p) ^ 3 * Hval (xOf p.2)
            = (bOf p) ^ 3 * (Hval (xOf p.1) + Hval (xOf p.2)) := by ring
          _ = ξ / (Hval (xOf p.1) + Hval (xOf p.2)) * (Hval (xOf p.1) + Hval (xOf p.2)) := by
              rw [hb3]
          _ = ξ := div_mul_cancel₀ ξ hΔ
      calc (bOf p) ^ 3 * Hval (xOf p.2)
          = (bOf p) ^ 3 * Hval (xOf p.1) +
              ((bOf p) ^ 3 * Hval (xOf p.1) + (bOf p) ^ 3 * Hval (xOf p.2)) := by
              rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
        _ = (bOf p) ^ 3 * Hval (xOf p.1) + ξ := by rw [hsum]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_QuadSet.mpr ?_⟩
    exact ⟨fun h => hs1 (Part18b1.add_eq_zero_of_eq h),
      fun h => hs2 (Part18b1.add_eq_zero_of_eq h),
      (Part18b1.pair_root_eq hs1 hb1).symm,
      (Part18b1.pair_root_eq hs2 hb2).symm,
      by rw [hval1, hval2]; exact hdiff⟩
  · intro p1 hp1 p2 hp2 h
    have hH1 : Hval (xOf p1.1) ≠ Hval (xOf p1.2) := (Finset.mem_filter.mp hp1).2
    have hΔ1 : Hval (xOf p1.1) + Hval (xOf p1.2) ≠ 0 :=
      fun h0 => hH1 ((Part17b.add_eq_zero_iff_eq _ _).mp h0)
    have hb10 : bOf p1 ≠ 0 := by
      intro h0
      have hb3 := cubeEquiv_symm_cube hno (ξ / (Hval (xOf p1.1) + Hval (xOf p1.2)))
      change (bOf p1) ^ 3 = _ at hb3
      rw [h0, zero_pow (by decide : 3 ≠ 0)] at hb3
      exact div_ne_zero hξ hΔ1 hb3.symm
    have hs1 : s1Of p1 ≠ 0 := div_ne_zero hb10 (xOf_ne_zero hno p1.1)
    have hs2 : s2Of p1 ≠ 0 := div_ne_zero hb10 (xOf_ne_zero hno p1.2)
    have hpair := Prod.mk.inj (Prod.mk.inj h).2
    have h1 := Prod.mk.inj hpair.1
    have h2 := Prod.mk.inj hpair.2
    have hs1eq : s1Of p1 = s1Of p2 := by
      have ha : s1Of p1 * p1.1 + (s1Of p1 * p1.1 + s1Of p1) =
          s1Of p2 * p2.1 + (s1Of p2 * p2.1 + s1Of p2) := congrArg₂ (· + ·) h1.1 h1.2
      simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using ha
    have hs2eq : s2Of p1 = s2Of p2 := by
      have ha : s2Of p1 * p1.2 + (s2Of p1 * p1.2 + s2Of p1) =
          s2Of p2 * p2.2 + (s2Of p2 * p2.2 + s2Of p2) := congrArg₂ (· + ·) h2.1 h2.2
      simpa only [← add_assoc, CharTwo.add_self_eq_zero, zero_add] using ha
    have hY1 : p1.1 = p2.1 := mul_left_cancel₀ hs1 (h1.1.trans (by rw [hs1eq]))
    have hY2 : p1.2 = p2.2 := mul_left_cancel₀ hs2 (h2.1.trans (by rw [hs2eq]))
    exact Prod.ext hY1 hY2
  · intro ⟨b, ⟨⟨t1, t2⟩, ⟨t3, t4⟩⟩⟩ hq
    obtain ⟨hne1, hne2, h1, h2, h3⟩ := mem_QuadSet.mp (Finset.mem_filter.mp hq).2
    set s1 := t1 + t2
    set s2 := t3 + t4
    have hs1 : s1 ≠ 0 := fun h0 => hne1 ((Part17b.add_eq_zero_iff_eq _ _).mp h0)
    have hs2 : s2 ≠ 0 := fun h0 => hne2 ((Part17b.add_eq_zero_iff_eq _ _).mp h0)
    set Y1 := t1 / s1
    set Y2 := t3 / s2
    have hx1 : xOf Y1 ≠ 0 := xOf_ne_zero hno Y1
    have hx2 : xOf Y2 ≠ 0 := xOf_ne_zero hno Y2
    have hb1 : b = s1 * xOf Y1 := by
      have hp : b = s1 + t1 + t1 ^ 2 / s1 := Part18b1.pair_b_eq hne1 h1
      dsimp only [Y1, xOf]
      rw [hp]
      field_simp [hs1]
    have hb2 : b = s2 * xOf Y2 := by
      have hp : b = s2 + t3 + t3 ^ 2 / s2 := Part18b1.pair_b_eq hne2 h2
      dsimp only [Y2, xOf]
      rw [hp]
      field_simp [hs2]
    have hs1b : s1 = b / xOf Y1 := (eq_div_iff hx1).mpr hb1.symm
    have hs2b : s2 = b / xOf Y2 := (eq_div_iff hx2).mpr hb2.symm
    have ht1 : t1 = b / xOf Y1 * Y1 := by
      rw [← hs1b]; dsimp only [Y1]; exact (mul_div_cancel₀ t1 hs1).symm
    have ht3 : t3 = b / xOf Y2 * Y2 := by
      rw [← hs2b]; dsimp only [Y2]; exact (mul_div_cancel₀ t3 hs2).symm
    have hv1 : t1 ^ 3 + b * t1 ^ 2 = b ^ 3 * Hval (xOf Y1) := by
      rw [ht1]; exact cubic_val_eq_cube_mul_Hval hx1
    have hv2 : t3 ^ 3 + b * t3 ^ 2 = b ^ 3 * Hval (xOf Y2) := by
      rw [ht3]; exact cubic_val_eq_cube_mul_Hval hx2
    have hsum : b ^ 3 * (Hval (xOf Y1) + Hval (xOf Y2)) = ξ := by
      calc b ^ 3 * (Hval (xOf Y1) + Hval (xOf Y2))
          = (t1 ^ 3 + b * t1 ^ 2) + (t3 ^ 3 + b * t3 ^ 2) := by rw [hv1, hv2]; ring
        _ = (t1 ^ 3 + b * t1 ^ 2) + (t1 ^ 3 + b * t1 ^ 2 + ξ) := by rw [h3]
        _ = ξ := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    have hΔ : Hval (xOf Y1) + Hval (xOf Y2) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hsum; exact hξ hsum.symm
    have hHne : Hval (xOf Y1) ≠ Hval (xOf Y2) :=
      fun h => hΔ (by rw [h, CharTwo.add_self_eq_zero])
    refine ⟨(Y1, Y2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHne⟩, ?_⟩
    have hbeq : bOf (Y1, Y2) = b := by
      apply pow_three_injective_of_no_quad_root hno
      change (bOf (Y1, Y2)) ^ 3 = b ^ 3
      rw [cubeEquiv_symm_cube hno]
      dsimp only
      rw [div_eq_iff hΔ]
      exact hsum.symm
    have hs1eq : s1Of (Y1, Y2) = s1 := by dsimp only [s1Of]; rw [hbeq, hs1b]
    have hs2eq : s2Of (Y1, Y2) = s2 := by dsimp only [s2Of]; rw [hbeq, hs2b]
    refine Prod.ext hbeq (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))
    · rw [hs1eq]; exact mul_div_cancel₀ t1 hs1
    · rw [hs1eq, mul_div_cancel₀ t1 hs1]; dsimp only [s1]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rw [hs2eq]; exact mul_div_cancel₀ t3 hs2
    · rw [hs2eq, mul_div_cancel₀ t3 hs2]; dsimp only [s2]
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- **Obligation (O3) — Elementary odd-degree fourth-moment bound `S₂₂ ≥ q² − 6q`.** -/
theorem sum_fall2Z_mul_fall2Z_ge (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) {ξ : E} (hξ : ξ ≠ 0) :
    (Fintype.card E : ℤ) ^ 2 - 6 * (Fintype.card E : ℤ) ≤
      ∑ b : E, ∑ c : E,
        Part18b1.fall2Z (Part18b1.Nbc b c) * Part18b1.fall2Z (Part18b1.Nbc b (c + ξ)) := by
  simp_rw [sum_fall2Z_mul_fall2Z_eq_card_QuadSet]
  rw [← Nat.cast_sum, ← sum_card_QuadSet_eq_good_pairs hno hξ]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (E × E)))
    (p := fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))
  rw [Finset.card_univ, Fintype.card_prod] at hsplit
  have hbad := card_bad_Hval_pairs_le hno
  have hsplitZ :
      ((Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))).card : ℤ) +
        ((Finset.univ.filter (fun p : E × E => Hval (xOf p.1) ≠ Hval (xOf p.2))).card : ℤ) =
        (Fintype.card E : ℤ) ^ 2 := by
    have h' : ((Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))).card : ℤ) +
        ((Finset.univ.filter (fun p : E × E => ¬ Hval (xOf p.1) = Hval (xOf p.2))).card : ℤ) =
        ((Fintype.card E * Fintype.card E : ℕ) : ℤ) := by exact_mod_cast hsplit
    push_cast at h'
    linarith
  have hbadZ :
      ((Finset.univ.filter (fun p : E × E => Hval (xOf p.1) = Hval (xOf p.2))).card : ℤ) ≤
        6 * (Fintype.card E : ℤ) := by exact_mod_cast hbad
  linarith

-- Trivial upper bound `lineDefect N ξ ≤ q − 1` (each nonzero `b` contributes at most `1`).
omit [CharP E 2] in
theorem lineDefect_le (N : E → E → ℤ) (ξ : E) :
    Part18b1.lineDefect N ξ ≤ (Fintype.card E : ℤ) - 1 := by
  unfold Part18b1.lineDefect
  have hle : (∑ b : E, (if b = 0 then (0 : ℤ)
      else (if N b ξ = 1 then 1 else 0) - (if N b ξ = 0 then 1 else 0))) ≤
      ∑ b : E, (if b = 0 then (0 : ℤ) else 1) := by
    refine Finset.sum_le_sum (fun b _ => ?_)
    split_ifs <;> omega
  have hrhs : (∑ b : E, (if b = 0 then (0 : ℤ) else 1)) = (Fintype.card E : ℤ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : E))]
    simp only [↓reduceIte, zero_add]
    have hcongr : (∑ b ∈ Finset.univ.erase (0 : E), (if b = 0 then (0 : ℤ) else 1)) =
        ∑ _b ∈ Finset.univ.erase (0 : E), (1 : ℤ) :=
      Finset.sum_congr rfl (fun b hb => by simp [(Finset.mem_erase.mp hb).1])
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card E), Nat.cast_one]
  linarith

/-- **Complete defect bound `9 ∑ φ ≤ 5 q²`** for any char-2 finite field with `Y² + Y + 1 ≠ 0`. -/
theorem sum_phi_le_five_ninths_of_no_quad_root
    (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0) {ξ : E} (hξ : ξ ≠ 0) :
    9 * (∑ b : E, ∑ c : E, Part18b1.phi (Part18b1.Nbc b c) (Part18b1.Nbc b (c + ξ))) ≤
      5 * (Fintype.card E : ℤ) ^ 2 := by
  refine Part18b1.sum_phi_le_five_ninths_lines Part18b1.Nbc ξ hξ
    (fun _ _ hc => Part18b1.Nbc_values hc) Part18b1.Nbc_zero_zero
    (fun _ hb => Part18b1.Nbc_zero_of_ne_zero hb) Part18b1.sum_Nbc
    Part18b1.sum_fall2Z_Nbc (Part18b1.sum_fall2Z_mul_Nbc hξ) ?_
  have hS22 := sum_fall2Z_mul_fall2Z_ge hno hξ
  have hld := lineDefect_le Part18b1.Nbc ξ
  linarith

end OddDegFourthMoment

/-! ## §3. Complete odd-degree `5/9` local theorems (`Part17b`, `Part17c`, `Part17e`) -/

section OddDegFiveNinths

open scoped Classical

/-- **Abstract local `L¹ ≤ 5/9` bound** over any finite char-2 field with `Y² + Y + 1 ≠ 0`
(integer form: `9 ∑ |W| ≤ 5 q³`). -/
theorem sum_abs_walsh_nine_le_five_cube {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0)
    (σ D η : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    9 * (∑ p : E × E, |Part2.walsh2D tr σ D η p.1 p.2|) ≤ 5 * (Fintype.card E : ℤ) ^ 3 := by
  rw [sum_abs_walsh_eq_q_mul_sum_phi tr htr_sq htr_ne σ D η hD hη]
  have hphi := sum_phi_le_five_ninths_of_no_quad_root hno (walshXi_ne_zero hD hη)
  have hq : (0 : ℤ) ≤ (Fintype.card E : ℤ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hphi hq
  linarith

/-- **Abstract local `L¹ ≤ 5/9` bound** in the normalized real form of `Part17b`. -/
theorem local_l1_five_ninths_of_no_quad_root {E : Type*} [Field E] [CharP E 2] [Fintype E]
    (tr : E →+ ZMod 2) (htr_sq : ∀ x : E, tr (x ^ 2) = tr x)
    (htr_ne : ∃ z : E, tr z ≠ 0) (hno : ∀ Y : E, Y ^ 2 + Y + 1 ≠ 0)
    (σ D η : E) (hD : D ≠ 0) (hη : η ≠ 0) :
    (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ) / (Fintype.card E : ℝ)) /
      (Fintype.card E : ℝ) ^ 2 ≤ (5 / 9 : ℝ) := by
  have h9 := sum_abs_walsh_nine_le_five_cube tr htr_sq htr_ne hno σ D η hD hη
  have hgoal : (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ) / (Fintype.card E : ℝ)) /
      (Fintype.card E : ℝ) ^ 2 =
      (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ)) / (Fintype.card E : ℝ) ^ 3 := by
    rw [← Finset.sum_div, div_div]
    congr 1; ring
  rw [hgoal]
  have hcast : (∑ p : E × E, (|(Part2.walsh2D tr σ D η p.1 p.2)| : ℝ)) =
      ((∑ p : E × E, |(Part2.walsh2D tr σ D η p.1 p.2)| : ℤ) : ℝ) := by
    simp [Int.cast_sum]
  rw [hcast]
  have hpos : (0 : ℝ) < (Fintype.card E : ℝ) ^ 3 := by
    have : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  rw [div_le_iff₀ hpos]
  have h9r : (9 : ℝ) * ((∑ p : E × E, |(Part2.walsh2D tr σ D η p.1 p.2)| : ℤ) : ℝ) ≤
      5 * (Fintype.card E : ℝ) ^ 3 := by
    have h' : ((9 * (∑ p : E × E, |(Part2.walsh2D tr σ D η p.1 p.2)| : ℤ) : ℤ) : ℝ) ≤
        ((5 * (Fintype.card E : ℤ) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h9
    push_cast at h'
    linarith
  linarith

/-- **Headline Theorem (normalized `Part17b` form): unconditional odd-degree simple-prime
local `L¹ ≤ 5/9` bound.**
Matches `Part17b.double_frob_simple_prime_local_l1_two_thirds` with `2/3` upgraded to `5/9`
for every irreducible `P ∥ F₁` of odd degree not dividing `h₀`. -/
theorem double_frob_simple_prime_local_l1_five_ninths_odd_deg
    {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hodd : Odd P.natDegree)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|(Part17b.walshChiLocal P hP F₁ h₀ p)| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (5 / 9 : ℝ) :=
  local_l1_five_ninths_of_no_quad_root
    (Part17b.trE P hP) (Part17b.trE_sq hP (Irreducible.natDegree_pos hIrr))
    (Part17b.trE_ne_zero hP (Irreducible.natDegree_pos hIrr) hIrr)
    (no_quad_root_of_tr_one (Part17b.trE P hP) (Part17b.trE_sq hP (Irreducible.natDegree_pos hIrr))
      (trE_one_eq_one_of_odd_deg hP hodd))
    (Part17b.sigmaRoot P) (Part17b.dLocal P F₁) (Part17b.etaLocal P h₀)
    (Part17b.dLocal_ne_zero P F₁ hP1 hP2) (Part17b.etaLocal_ne_zero P h₀ hh0)

/-- **Unnormalized `Part17b` form:**
`∑_{p} |walshChiLocal P hP F₁ h₀ p| ≤ (5 / 9) * 2 ^ (3 * P.natDegree)`. -/
theorem double_frob_simple_prime_local_l1_five_ninths_odd_deg_unnorm
    {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hodd : Odd P.natDegree)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀))
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] :
    (∑ p : AdjoinRoot P × AdjoinRoot P, (|(Part17b.walshChiLocal P hP F₁ h₀ p)| : ℝ)) ≤
      (5 / 9 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
  have h9 := sum_abs_walsh_nine_le_five_cube
    (Part17b.trE P hP) (Part17b.trE_sq hP (Irreducible.natDegree_pos hIrr))
    (Part17b.trE_ne_zero hP (Irreducible.natDegree_pos hIrr) hIrr)
    (no_quad_root_of_tr_one (Part17b.trE P hP) (Part17b.trE_sq hP (Irreducible.natDegree_pos hIrr))
      (trE_one_eq_one_of_odd_deg hP hodd))
    (Part17b.sigmaRoot P) (Part17b.dLocal P F₁) (Part17b.etaLocal P h₀)
    (Part17b.dLocal_ne_zero P F₁ hP1 hP2) (Part17b.etaLocal_ne_zero P h₀ hh0)
  have h9r : (9 : ℝ) * (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|(Part17b.walshChiLocal P hP F₁ h₀ p)| : ℝ)) ≤
      5 * (Fintype.card (AdjoinRoot P) : ℝ) ^ 3 := by
    have h' : ((9 * (∑ p : AdjoinRoot P × AdjoinRoot P,
        |(Part17b.walshChiLocal P hP F₁ h₀ p)| : ℤ) : ℤ) : ℝ) ≤
        ((5 * (Fintype.card (AdjoinRoot P) : ℤ) ^ 3 : ℤ) : ℝ) := by exact_mod_cast h9
    push_cast at h'
    linarith
  have hcard : (Fintype.card (AdjoinRoot P) : ℝ) ^ 3 = (2 : ℝ) ^ (3 * P.natDegree) := by
    rw [Part17b.card_adjoinRoot_zmod2 P hP]
    push_cast
    rw [← pow_mul, mul_comm]
  rw [hcard] at h9r
  linarith

/-- **`Part17c` general-shift `walshChiP` form:** upgrades `Part17c.walsh_chiP_l1_two_thirds`
from `2/3` to `5/9` for `Odd P.natDegree`. -/
theorem walsh_chiP_l1_five_ninths_odd_deg
    (F₁ h₀ P : (ZMod 2)[X]) (hP : P.Monic) (hIrr : Irreducible P)
    (hodd : Odd P.natDegree)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hh0 : ¬ (P ∣ h₀)) (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) :
    (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|Part17c.walshChiP F₁ h₀ P hP p| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 ≤ (5 / 9 : ℝ) := by
  have hdeg : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  have hsum : (∑ p : AdjoinRoot P × AdjoinRoot P, |Part17c.walshChiP F₁ h₀ P hP p|) =
      ∑ p : AdjoinRoot P × AdjoinRoot P, |Part17b.walshChiLocal P hP F₁ h₀ p| := by
    have h1 : (∑ p : AdjoinRoot P × AdjoinRoot P, |Part17c.walshChiP F₁ h₀ P hP p|) =
        ∑ p : AdjoinRoot P × AdjoinRoot P, |Part17c.walshChiPfield P F₁ h₀ hP p.1 p.2| :=
      Finset.sum_congr rfl (fun p _ => by rw [Part17c.walshChiP_eq_walshChiPfield F₁ h₀ P hP hdeg hIrr p])
    rw [h1]
    refine Fintype.sum_equiv (Part17c.shearTShiftEquiv P F₁ h₀) _ _ (fun p => ?_)
    have heq : Part17c.shearTShiftEquiv P F₁ h₀ p =
        Part17c.shearT P h₀ (p.1 + Part17c.shearAlpha P F₁ h₀, p.2 + Part17c.shearBeta P F₁ h₀) := rfl
    rw [heq, Part17c.walshChiPfield_eq P F₁ h₀ hP hh0 hP1 hP2 p.1 p.2, abs_mul,
      Part2.abs_signZ2, one_mul]
  have hcast : (∑ p : AdjoinRoot P × AdjoinRoot P,
      (|Part17c.walshChiP F₁ h₀ P hP p| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 =
      (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|Part17b.walshChiLocal P hP F₁ h₀ p| : ℝ) / (Fintype.card (AdjoinRoot P) : ℝ)) /
      (Fintype.card (AdjoinRoot P) : ℝ) ^ 2 := by
    rw [← Finset.sum_div, ← Finset.sum_div]
    congr 2
    have hcast1 : (∑ p : AdjoinRoot P × AdjoinRoot P, (|Part17c.walshChiP F₁ h₀ P hP p| : ℝ)) =
        ((∑ p : AdjoinRoot P × AdjoinRoot P, |Part17c.walshChiP F₁ h₀ P hP p| : ℤ) : ℝ) := by
      simp [Int.cast_sum]
    have hcast2 : (∑ p : AdjoinRoot P × AdjoinRoot P,
        (|Part17b.walshChiLocal P hP F₁ h₀ p| : ℝ)) =
        ((∑ p : AdjoinRoot P × AdjoinRoot P, |Part17b.walshChiLocal P hP F₁ h₀ p| : ℤ) : ℝ) := by
      simp [Int.cast_sum]
    rw [hcast1, hcast2, hsum]
  rw [hcast]
  exact double_frob_simple_prime_local_l1_five_ninths_odd_deg hP hIrr hodd hP1 hP2 hh0

/-- **Headline Theorem (unnormalized `Part17e.localWalsh` form): unconditional odd-degree
simple-prime `L¹ ≤ (5/9) · 2 ^ (3 * P.natDegree)` bound.** -/
theorem sum_abs_localWalsh_five_ninths_odd_deg
    {P F₁ h₀ : (ZMod 2)[X]} (hP : P.Monic) (hIrr : Irreducible P)
    (hodd : Odd P.natDegree)
    (hP1 : P ∣ F₁) (hP2 : ¬ (P ^ 2 ∣ F₁)) (hh0 : ¬ (P ∣ h₀)) :
    (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|Part17e.localWalsh P (Part17c.chiP F₁ h₀) u.1 t.1| : ℝ)) ≤
      (5 / 9 : ℝ) * (2 : ℝ) ^ (3 * P.natDegree) := by
  have h1 : 1 ≤ P.natDegree := Irreducible.natDegree_pos hIrr
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := Part17b.charP_adjoinRoot_zmod2 P hIrr
  let _ : Fintype (AdjoinRoot P) := Part17b.fintypeAdjoinRoot P hP
  let _ : DecidableEq (AdjoinRoot P) := Classical.decEq _
  obtain ⟨ι, hι⟩ := Part17g.exists_inv_derivative hP h1 hIrr
  let e := Part17g.degLTEquivAdjoinRootMul hP h1 hι
  have he : ∀ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      e u = AdjoinRoot.mk P (ι * u.1) := fun _ => rfl
  have hstep1 : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
      ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
        (|Part17e.localWalsh P (Part17c.chiP F₁ h₀) u.1 t.1| : ℝ)) =
      ∑ p : AdjoinRoot P × AdjoinRoot P,
        (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) p.1 p.2| : ℝ) := by
    have h0 : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
          (|Part17e.localWalsh P (Part17c.chiP F₁ h₀) u.1 t.1| : ℝ)) =
        ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
            (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) (e u) (e t)| : ℝ) :=
      Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun t _ => by
        rw [Part17g.localWalsh_eq_walshAdjoin hP h1 (Part17c.chiP F₁ h₀) hι u.1 t.1, he u, he t]))
    rw [h0]
    have h1' : (∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
        ∑ t : Polynomial.degreeLT (ZMod 2) P.natDegree,
          (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) (e u) (e t)| : ℝ)) =
        ∑ u : Polynomial.degreeLT (ZMod 2) P.natDegree,
          ∑ t : AdjoinRoot P,
            (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) (e u) t| : ℝ) :=
      Finset.sum_congr rfl (fun u _ => Fintype.sum_equiv e _ _ (fun _ => rfl))
    rw [h1']
    refine (Fintype.sum_equiv e
      (fun u : Polynomial.degreeLT (ZMod 2) P.natDegree =>
        ∑ t : AdjoinRoot P,
          (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) (e u) t| : ℝ))
      (fun u : AdjoinRoot P =>
        ∑ t : AdjoinRoot P,
          (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) u t| : ℝ))
      (fun _ => rfl)).trans ?_
    exact (Fintype.sum_prod_type
      (fun p : AdjoinRoot P × AdjoinRoot P =>
        (|Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) p.1 p.2| : ℝ))).symm
  rw [hstep1]
  have hdef : ∀ p : AdjoinRoot P × AdjoinRoot P,
      Part17g.walshAdjoin P hP (Part17c.chiP F₁ h₀) p.1 p.2 =
        Part17c.walshChiP F₁ h₀ P hP p := fun _ => rfl
  simp_rw [hdef]
  have hl1 := walsh_chiP_l1_five_ninths_odd_deg F₁ h₀ P hP hIrr hodd hh0 hP1 hP2
  set q : ℝ := (Fintype.card (AdjoinRoot P) : ℝ)
  have hq : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  rw [← Finset.sum_div, div_div] at hl1
  have hq3 : q * q ^ 2 = q ^ 3 := by ring
  rw [hq3, div_le_iff₀ (pow_pos hq 3)] at hl1
  have hcard : q ^ 3 = (2 : ℝ) ^ (3 * P.natDegree) := by
    dsimp only [q]
    rw [Part17b.card_adjoinRoot_zmod2 P hP]
    push_cast
    rw [← pow_mul, mul_comm]
  rwa [hcard] at hl1

end OddDegFiveNinths

end Char2Chowla.Part18b2

#print axioms Char2Chowla.Part18b2.artin_schreier_surj_ker_tr
#print axioms Char2Chowla.Part18b2.walsh_abs_eq_q_mul_root_defect
#print axioms Char2Chowla.Part18b2.walsh_abs_eq_zero_off_half_space
#print axioms Char2Chowla.Part18b2.sum_abs_walsh_eq_q_mul_sum_phi
#print axioms Char2Chowla.Part18b2.trE_one_eq_one_of_odd_deg
#print axioms Char2Chowla.Part18b2.no_quad_root_of_tr_one
#print axioms Char2Chowla.Part18b2.pow_three_injective_of_no_quad_root
#print axioms Char2Chowla.Part18b2.sum_fall2Z_mul_fall2Z_ge
#print axioms Char2Chowla.Part18b2.lineDefect_le
#print axioms Char2Chowla.Part18b2.sum_phi_le_five_ninths_of_no_quad_root
#print axioms Char2Chowla.Part18b2.sum_abs_walsh_nine_le_five_cube
#print axioms Char2Chowla.Part18b2.local_l1_five_ninths_of_no_quad_root
#print axioms Char2Chowla.Part18b2.double_frob_simple_prime_local_l1_five_ninths_odd_deg
#print axioms Char2Chowla.Part18b2.double_frob_simple_prime_local_l1_five_ninths_odd_deg_unnorm
#print axioms Char2Chowla.Part18b2.walsh_chiP_l1_five_ninths_odd_deg
#print axioms Char2Chowla.Part18b2.sum_abs_localWalsh_five_ninths_odd_deg
