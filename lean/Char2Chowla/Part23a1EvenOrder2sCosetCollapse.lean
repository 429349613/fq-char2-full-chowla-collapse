import Char2Chowla.Part1QuadraticCollapse
import Char2Chowla.Part3EvenOrders2s
import Char2Chowla.Part7EndToEndCosetChowla
import Char2Chowla.Part11EulerTraceAndResidueCollapse
import Char2Chowla.Part13StickelbergerMod8Unconditional
import Char2Chowla.Part15aMod8HenselAndInfCancel
import Char2Chowla.Part15bFinitePlaceEulerCollapse
import Char2Chowla.Part15cEulerFactorBridge
import Char2Chowla.Part15dUnconditionalCosetChowla
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part17bDoubleFrobeniusLocalPhase
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

open Polynomial Finset BigOperators

namespace Char2Chowla.Part23a1

/-!
# Part 23a1: Unconditional `2s`-Point Coset Quadratic Collapse & Linear-Twist Dickson Bound

This module lifts `Part15d`'s `s = 1` (`2`-point) closure to **all `s ≥ 1`** and any tuple of
`2s` pairwise distinct shifts `h : Fin (2 * s) → (ZMod 2)[X]`, proving unconditionally (zero
external coset hypothesis, standard axioms only):

* `Hmax`, `shiftDelta`, `M0`, `G0` — shift-difference discriminant and splitting
  `sqfreePart F₁ = M0 h F₁ * G0 h F₁`.
* `coset2s_signedDisc_prod_eq_finite_place_mod8` — universal infinity-place cancellation across
  all `2s` shifts modulo `8` (and in `ZMod 2` via `Part3.even_sum_universal_cancel`).
* `coset_2s_quadratic_collapse` — exact `2s`-point coset quadratic form and polar alternating
  form `Part15b.polarBilin k F₁ (polarWeight2s s h F₁ R)`.
* `polarBilin_2s_eq_sqfreePart`, `polarBilin_2s_vanishes_of_sqfreePart_one`,
  `polarBilin_2s_split_M0_G0`, `polarBilin_2s_ker_card_le` — exact reduction of the polar form
  to `M₁ = sqfreePart F₁`, vanishing on squarefull `F₁` (Theorem 2.1(iv)), CRT split into
  `M₀(h)` and `G₀(h)`, and radical perturbation bound `|ker B| ≤ 2^{deg G₀} |ker B^{(0)}|`.
* `dickson_linear_twist_bound`, `dickson_coeff_zero_slice_bound`, `coset_2s_dickson_bound`,
  `coset_2s_dickson_slice_bound` — linear-twist-invariant Dickson upper bound (eq. 1.8) and
  `Q(0) = c` coordinate-stratified Dickson bound for all `2s` shifts.
-/

/-! ## 0. Characteristic-`2` and lift helpers -/

private lemma zmod2_two_eq_zero : (2 : (ZMod 2)[X]) = 0 := by
  simpa using (CharP.cast_eq_zero (ZMod 2)[X] 2)

private lemma zmod2_add_self_poly (p : (ZMod 2)[X]) : p + p = 0 := by
  rw [← two_mul, zmod2_two_eq_zero, zero_mul]

private lemma zmod2_add_sq_poly (p q : (ZMod 2)[X]) : (p + q) ^ 2 = p ^ 2 + q ^ 2 := by
  have h : (p + q) ^ 2 = p ^ 2 + q ^ 2 + (2 : (ZMod 2)[X]) * (p * q) := by ring
  rw [h, zmod2_two_eq_zero, zero_mul, add_zero]

private lemma zmod2_eq_of_add_eq_zero {p q : (ZMod 2)[X]} (h : p + q = 0) : p = q := by
  calc p = p + (q + q) := by rw [zmod2_add_self_poly, add_zero]
    _ = (p + q) + q := by ring
    _ = q := by rw [h, zero_add]

private lemma zmod2_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic :=
  Part17a.monic_of_ne_zero hp

private lemma mem_degreeLT_of_natDegree_lt {k : ℕ} {p : (ZMod 2)[X]} (h : p.natDegree < k) :
    p ∈ Polynomial.degreeLT (ZMod 2) k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero]
  intro n hn
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma liftZMod2'_coeff (p : (ZMod 2)[X]) (k : ℕ) :
    (Part15b.liftZMod2' p).coeff k = ((p.coeff k).val : ℤ) := by
  unfold Part15b.liftZMod2'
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

private lemma liftZMod2'_map (p : (ZMod 2)[X]) :
    (Part15b.liftZMod2' p).map (Int.castRingHom (ZMod 2)) = p := by
  ext k
  rw [Polynomial.coeff_map, liftZMod2'_coeff]
  change (((p.coeff k).val : ℤ) : ZMod 2) = p.coeff k
  exact ZMod.natCast_zmod_val (p.coeff k)

private lemma liftZMod2'_natDegree_le (p : (ZMod 2)[X]) :
    (Part15b.liftZMod2' p).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [liftZMod2'_coeff]
  have h0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [h0]
  simp

private lemma liftZMod2'_natDegree (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (Part15b.liftZMod2' p).natDegree = p.natDegree := by
  apply le_antisymm (liftZMod2'_natDegree_le p)
  apply Polynomial.le_natDegree_of_ne_zero
  rw [liftZMod2'_coeff, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

private lemma liftZMod2'_monic (p : (ZMod 2)[X]) (hpm : p.Monic) :
    (Part15b.liftZMod2' p).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, liftZMod2'_coeff,
    liftZMod2'_natDegree p hpm, Polynomial.coeff_natDegree, hpm.leadingCoeff]
  decide

private lemma odd_sq_eq_one_zmod8 {x : ℤ} (hx : Odd x) : ((x : ℤ) : ZMod 8) ^ 2 = 1 := by
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨u, hu⟩ : ∃ u : ℤ, t * (t + 1) = 2 * u := by
    obtain ⟨u, hu⟩ := Int.even_mul_succ_self t
    exact ⟨u, by linarith⟩
  have h : (2 * t + 1) ^ 2 = 8 * u + 1 := by linear_combination 4 * hu
  have h' : ((2 * t + 1 : ℤ) : ZMod 8) ^ 2 = ((8 * u + 1 : ℤ) : ZMod 8) := by
    rw [← Int.cast_pow, h]
  rw [h']
  push_cast
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8, zero_mul, zero_add]

/-! ## 1. Shift-tuple parameters `Hmax`, `shiftDelta`, and `M0`/`G0` splitting -/

/-- Maximum degree among a tuple of shifts `h : Fin L → (ZMod 2)[X]`. -/
def Hmax {L : ℕ} (h : Fin L → (ZMod 2)[X]) : ℕ :=
  Finset.univ.sup (fun j : Fin L => (h j).natDegree)

lemma natDegree_le_Hmax {L : ℕ} (h : Fin L → (ZMod 2)[X]) (j : Fin L) :
    (h j).natDegree ≤ Hmax h :=
  Finset.le_sup (f := fun i : Fin L => (h i).natDegree) (Finset.mem_univ j)

/-- Pairwise shift-difference product `Δ(h) = ∏_{i < j} (h_i + h_j)`. -/
noncomputable def shiftDelta {L : ℕ} (h : Fin L → (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2),
    (h p.1 + h p.2)

/-- For pairwise distinct shifts `h`, `Δ(h) ≠ 0`. -/
theorem shiftDelta_ne_zero {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h) :
    shiftDelta h ≠ 0 := by
  unfold shiftDelta
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  intro h0
  exact (ne_of_lt hlt) (hinj (zmod2_eq_of_add_eq_zero h0))

/-- For pairwise distinct shifts `h`, `Δ(h)` is monic. -/
theorem shiftDelta_monic {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h) :
    (shiftDelta h).Monic :=
  zmod2_monic_of_ne_zero (shiftDelta_ne_zero hinj)

open Classical in
/-- Good simple-prime part `M₀(h) = ∏_{P ∣ M₁, P ∤ Δ(h)} P`. -/
noncomputable def M0 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ (Part17a.irredSupp (Part17a.sqfreePart F₁)).filter (fun P => ¬ P ∣ shiftDelta h), P

open Classical in
/-- Bad simple-prime part `G₀(h) = ∏_{P ∣ M₁, P ∣ Δ(h)} P`. -/
noncomputable def G0 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ (Part17a.irredSupp (Part17a.sqfreePart F₁)).filter (fun P => P ∣ shiftDelta h), P

private lemma sqfreePart_eq_prod_irredSupp (F₁ : (ZMod 2)[X]) :
    Part17a.sqfreePart F₁ = ∏ P ∈ Part17a.irredSupp (Part17a.sqfreePart F₁), P := by
  have hne := Part17a.sqfreePart_ne_zero F₁
  have hsq := Part17a.sqfreePart_squarefree F₁
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors (Part17a.sqfreePart F₁)).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hne).mp hsq
  calc Part17a.sqfreePart F₁
      = ∏ P ∈ Part17a.irredSupp (Part17a.sqfreePart F₁), P ^ Part17a.mult (Part17a.sqfreePart F₁) P :=
        Part17a.eq_prod_irredSupp hne
    _ = ∏ P ∈ Part17a.irredSupp (Part17a.sqfreePart F₁), P := by
        refine Finset.prod_congr rfl fun P hP => ?_
        have h1 : 1 ≤ Part17a.mult (Part17a.sqfreePart F₁) P := Part17a.mult_pos_of_mem_irredSupp hP
        have h2 : Part17a.mult (Part17a.sqfreePart F₁) P ≤ 1 :=
          Multiset.nodup_iff_count_le_one.mp hnodup P
        have heq : Part17a.mult (Part17a.sqfreePart F₁) P = 1 := le_antisymm h2 h1
        rw [heq, pow_one]

/-- Exact splitting `sqfreePart F₁ = M0 h F₁ * G0 h F₁`. -/
theorem sqfreePart_eq_M0_mul_G0 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) :
    Part17a.sqfreePart F₁ = M0 h F₁ * G0 h F₁ := by
  classical
  unfold M0 G0
  conv_lhs => rw [sqfreePart_eq_prod_irredSupp F₁]
  rw [mul_comm]
  exact (Finset.prod_filter_mul_prod_filter_not (Part17a.irredSupp (Part17a.sqfreePart F₁))
    (fun P => P ∣ shiftDelta h) (fun P => P)).symm

theorem M0_ne_zero {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) : M0 h F₁ ≠ 0 := by
  classical
  unfold M0
  exact Finset.prod_ne_zero_iff.mpr fun P hP =>
    (Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero

theorem G0_ne_zero {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) : G0 h F₁ ≠ 0 := by
  classical
  unfold G0
  exact Finset.prod_ne_zero_iff.mpr fun P hP =>
    (Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1).ne_zero

theorem M0_monic {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) : (M0 h F₁).Monic :=
  zmod2_monic_of_ne_zero (M0_ne_zero h F₁)

theorem G0_monic {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) : (G0 h F₁).Monic :=
  zmod2_monic_of_ne_zero (G0_ne_zero h F₁)

theorem M0_squarefree {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) :
    Squarefree (M0 h F₁) :=
  (Part17a.sqfreePart_squarefree F₁).squarefree_of_dvd
    ⟨G0 h F₁, sqfreePart_eq_M0_mul_G0 h F₁⟩

theorem G0_squarefree {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) :
    Squarefree (G0 h F₁) :=
  (Part17a.sqfreePart_squarefree F₁).squarefree_of_dvd
    ⟨M0 h F₁, by rw [mul_comm]; exact sqfreePart_eq_M0_mul_G0 h F₁⟩

/-- `M0 h F₁` and `G0 h F₁` are coprime. -/
theorem isCoprime_M0_G0 {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) :
    IsCoprime (M0 h F₁) (G0 h F₁) := by
  classical
  have hrel : IsRelPrime (M0 h F₁) (G0 h F₁) := by
    rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors (M0_ne_zero h F₁)]
    intro P hP1 hP2 hP
    unfold M0 at hP1; unfold G0 at hP2
    obtain ⟨Q1, hQ1, hPQ1⟩ := Part17a.prime_dvd_finset_prod hP hP1
    obtain ⟨Q2, hQ2, hPQ2⟩ := Part17a.prime_dvd_finset_prod hP hP2
    have h1 := Part17a.prime_dvd_prime_eq hP
      (Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hQ1).1) hPQ1
    have h2 := Part17a.prime_dvd_prime_eq hP
      (Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hQ2).1) hPQ2
    rw [h1] at h2
    exact (Finset.mem_filter.mp hQ1).2 (h2 ▸ (Finset.mem_filter.mp hQ2).2)
  exact hrel.isCoprime

/-- `G0 h F₁ ∣ shiftDelta h`, hence `deg(G0 h F₁) ≤ deg(shiftDelta h)` for injective `h`. -/
theorem G0_dvd_shiftDelta {L : ℕ} {h : Fin L → (ZMod 2)[X]} (F₁ : (ZMod 2)[X]) :
    G0 h F₁ ∣ shiftDelta h := by
  classical
  unfold G0
  refine Finset.prod_dvd_of_coprime ?_ (fun P hP => (Finset.mem_filter.mp hP).2)
  intro P hP Q hQ hPQ
  have hPp := Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
  have hQp := Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hQ).1
  have hrel : IsRelPrime P Q := by
    rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hPp.ne_zero]
    intro R hRP hRQ hR
    have e1 := Part17a.prime_dvd_prime_eq hR hPp hRP
    have e2 := Part17a.prime_dvd_prime_eq hR hQp hRQ
    exact hPQ (e1.symm.trans e2)
  exact hrel.isCoprime

theorem G0_natDegree_le_shiftDelta {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (F₁ : (ZMod 2)[X]) :
    (G0 h F₁).natDegree ≤ (shiftDelta h).natDegree :=
  Polynomial.natDegree_le_of_dvd (G0_dvd_shiftDelta F₁) (shiftDelta_ne_zero hinj)

lemma shift_add_dvd_shiftDelta {L : ℕ} (h : Fin L → (ZMod 2)[X]) {i j : Fin L} (hij : i ≠ j) :
    h i + h j ∣ shiftDelta h := by
  unfold shiftDelta
  set S : Finset (Fin L × Fin L) := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin L × Fin L => p.1 < p.2)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hmem : (i, j) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hlt⟩
    exact ⟨∏ p ∈ S.erase (i, j), (h p.1 + h p.2),
      (Finset.mul_prod_erase S (fun p : Fin L × Fin L => h p.1 + h p.2) hmem).symm⟩
  · rw [add_comm]
    have hmem : (j, i) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_univ i⟩, hgt⟩
    exact ⟨∏ p ∈ S.erase (j, i), (h p.1 + h p.2),
      (Finset.mul_prod_erase S (fun p : Fin L × Fin L => h p.1 + h p.2) hmem).symm⟩

open Classical in
/-- For every prime `P ∈ irredSupp (M0 h F₁)`, `P ∤ h i + h j` whenever `i ≠ j`. -/
theorem not_dvd_shift_add_of_mem_irredSupp_M0 {L : ℕ} {h : Fin L → (ZMod 2)[X]}
    {F₁ P : (ZMod 2)[X]} (hP : P ∈ Part17a.irredSupp (M0 h F₁)) {i j : Fin L} (hij : i ≠ j) :
    ¬ P ∣ (h i + h j) := by
  have hPp := Part17a.prime_of_mem_irredSupp hP
  have hPdvdM0 : P ∣ M0 h F₁ := (Part17a.dvd_iff_mult_pos hPp (M0_ne_zero h F₁)).mpr
    (Part17a.mult_pos_of_mem_irredSupp hP)
  unfold M0 at hPdvdM0
  obtain ⟨Q, hQ, hPQ⟩ := Part17a.prime_dvd_finset_prod hPp hPdvdM0
  have hQmem : Q ∈ Part17a.irredSupp (Part17a.sqfreePart F₁) ∧ ¬ Q ∣ shiftDelta h :=
    Finset.mem_filter.mp hQ
  have heq : P = Q := Part17a.prime_dvd_prime_eq hPp
    (Part17a.prime_of_mem_irredSupp hQmem.1) hPQ
  subst heq
  intro hdvd
  exact hQmem.2 (dvd_trans hdvd (shift_add_dvd_shiftDelta h hij))

/-- `M0 h F₁` is coprime to `G0 h F₁ * sqfullPart F₁`. -/
theorem isCoprime_M0_G0_mul_sqfullPart {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ : (ZMod 2)[X]) :
    IsCoprime (M0 h F₁) (G0 h F₁ * Part17a.sqfullPart F₁) := by
  have h1 := isCoprime_M0_G0 h F₁
  have h2 : IsCoprime (M0 h F₁) (Part17a.sqfullPart F₁) := by
    have hcop := Part17a.isCoprime_sqfreePart_sqfullPart F₁
    rw [sqfreePart_eq_M0_mul_G0 h F₁] at hcop
    exact hcop.of_mul_left_left
  exact h1.mul_right h2

/-- `sqfullPart F₁` always divides `(derivative F₁)^2` for `F₁ ≠ 0`. -/
theorem sqfullPart_dvd_derivative_sq {F₁ : (ZMod 2)[X]} (hF₁ : F₁ ≠ 0) :
    Part17a.sqfullPart F₁ ∣ (derivative F₁) ^ 2 := by
  rw [Part17a.sqfullPart_eq_prod_filter]
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro P hP Q hQ hPQ
    have hPp := Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hP).1
    have hQp := Part17a.prime_of_mem_irredSupp (Finset.mem_filter.mp hQ).1
    have hrel : IsRelPrime P Q := by
      rw [UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hPp.ne_zero]
      intro R hRP hRQ hR
      exact hPQ ((Part17a.prime_dvd_prime_eq hR hPp hRP).symm.trans
        (Part17a.prime_dvd_prime_eq hR hQp hRQ))
    exact (hrel.isCoprime.pow_left).pow_right
  · intro P hP
    have hPmem := (Finset.mem_filter.mp hP).1
    have hne1 := (Finset.mem_filter.mp hP).2
    have hpos := Part17a.mult_pos_of_mem_irredSupp hPmem
    set e := Part17a.mult F₁ P
    have he2 : 2 ≤ e := by omega
    have hPdvdF : P ^ e ∣ F₁ := by
      rw [Part17a.eq_prod_irredSupp hF₁]
      exact Finset.dvd_prod_of_mem (fun Q => Q ^ Part17a.mult F₁ Q) hPmem
    obtain ⟨U, hU⟩ := hPdvdF
    have hder : derivative F₁ =
        C (e : ZMod 2) * P ^ (e - 1) * derivative P * U + P ^ e * derivative U := by
      rw [hU, derivative_mul, derivative_pow]
    have hdiv1 : P ^ (e - 1) ∣ derivative F₁ := by
      rw [hder]
      refine dvd_add ?_ ?_
      · exact ⟨C (e : ZMod 2) * derivative P * U, by ring⟩
      · exact dvd_trans (pow_dvd_pow P (by omega : e - 1 ≤ e)) ⟨derivative U, rfl⟩
    have hdiv2 : (P ^ (e - 1)) ^ 2 ∣ (derivative F₁) ^ 2 := pow_dvd_pow_of_dvd hdiv1 2
    rw [← pow_mul] at hdiv2
    exact dvd_trans (pow_dvd_pow P (by omega : e ≤ (e - 1) * 2)) hdiv2

/-! ## 2. General `2s`-point coset Möbius product and universal infinity-place cancellation -/

/-- On a coprime `2s`-tuple coset, every shift is squarefree and the `2s`-point Möbius product
is `±1`. -/
theorem coset2s_mobius_prod_pm_one {L : ℕ} (h : Fin L → (ZMod 2)[X]) (F₁ R Q : (ZMod 2)[X])
    (hcop : ∀ j : Fin L, IsCoprime (R + h j) F₁) :
    (∀ j : Fin L, Squarefree (Part7.cosetPoly F₁ R Q + (h j) ^ 2)) ∧
      ((∏ j : Fin L, Part7.muZMod2 (Part7.cosetPoly F₁ R Q + (h j) ^ 2)) = 1 ∨
        (∏ j : Fin L, Part7.muZMod2 (Part7.cosetPoly F₁ R Q + (h j) ^ 2)) = -1) := by
  have hsq : ∀ j : Fin L, Squarefree (Part7.cosetPoly F₁ R Q + (h j) ^ 2) := by
    intro j
    have h1 := (Part7.coset_mobius_product_pm_one F₁ (R + h j) 0 Q (hcop j)
      (by simpa using hcop j)).1
    have heq : Part7.cosetPoly F₁ R Q + (h j) ^ 2 = Part7.cosetPoly F₁ (R + h j) Q := by
      unfold Part7.cosetPoly
      rw [zmod2_add_sq_poly R (F₁ * Q), zmod2_add_sq_poly (R + h j) (F₁ * Q),
        zmod2_add_sq_poly R (h j)]
      ring
    rwa [heq]
  refine ⟨hsq, ?_⟩
  have hpm : ∀ j : Fin L, Part7.muZMod2 (Part7.cosetPoly F₁ R Q + (h j) ^ 2) = 1 ∨
      Part7.muZMod2 (Part7.cosetPoly F₁ R Q + (h j) ^ 2) = -1 := by
    intro j
    rw [Part7.mu_eq_pow_factors _ (hsq j)]
    rcases Nat.even_or_odd (UniqueFactorizationMonoid.factors
      (Part7.cosetPoly F₁ R Q + (h j) ^ 2)).card with he | ho
    · left; exact he.neg_one_pow
    · right; exact ho.neg_one_pow
  have hprod : ∀ S : Finset (Fin L),
      (∏ j ∈ S, Part7.muZMod2 (Part7.cosetPoly F₁ R Q + (h j) ^ 2)) = 1 ∨
      (∏ j ∈ S, Part7.muZMod2 (Part7.cosetPoly F₁ R Q + (h j) ^ 2)) = -1 := by
    intro S
    induction S using Finset.induction with
    | empty => left; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hpm a with ha1 | ha1 <;> rcases ih with hs1 | hs1 <;>
        rw [ha1, hs1] <;> simp
  exact hprod Finset.univ

/-- Off the coprime `2s`-tuple locus, the `2s`-point Möbius product vanishes identically. -/
theorem coset2s_mobius_prod_eq_zero_of_not_coprime {L : ℕ} (h : Fin L → (ZMod 2)[X])
    (F₁ R Q : (ZMod 2)[X]) (hbad : ∃ j : Fin L, ¬ IsCoprime (R + h j) F₁) :
    (∏ j : Fin L, Part7.muZMod2 (Part7.cosetPoly F₁ R Q + (h j) ^ 2)) = 0 := by
  obtain ⟨j, hj⟩ := hbad
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  have h0 := Part7.coset_mobius_product_eq_zero_of_not_coprime F₁ R (h j) Q (Or.inr hj)
  have hnsq : ¬ Squarefree (Part7.cosetPoly F₁ R Q + (h j) ^ 2) := by
    intro hsq
    have hpm := Part7.mu_eq_pow_factors _ hsq
    have hmul : Part7.muZMod2 (Part7.cosetPoly F₁ R Q + (h j) ^ 2) ≠ 0 := by
      rw [hpm]; exact pow_ne_zero _ (by decide)
    -- Use the fact that `cosetPoly F₁ R Q + (h j)^2 = cosetPoly F₁ (R + h j) Q`
    have hzero := Part7.coset_mobius_product_eq_zero_of_not_coprime F₁ (R + h j) 0 Q (Or.inl hj)
    have heq : Part7.cosetPoly F₁ R Q + (h j) ^ 2 = Part7.cosetPoly F₁ (R + h j) Q := by
      unfold Part7.cosetPoly
      rw [zmod2_add_sq_poly R (F₁ * Q), zmod2_add_sq_poly (R + h j) (F₁ * Q),
        zmod2_add_sq_poly R (h j)]
      ring
    rw [heq] at hmul
    have hsq2 : Part7.cosetPoly F₁ (R + h j) Q + (0 : (ZMod 2)[X]) ^ 2 =
        Part7.cosetPoly F₁ (R + h j) Q := by simp
    rw [hsq2] at hzero
    exact hmul (mul_self_eq_zero.mp hzero)
  exact Part7.mu_of_not_squarefree _ hnsq

private lemma prod_one_five_zmod8 {L : ℕ} (a : Fin L → ZMod 2) :
    (∏ j : Fin L, if a j = 0 then (1 : ZMod 8) else 5) =
      if (∑ j : Fin L, a j) = 0 then 1 else 5 := by
  have hmul : ∀ x y : ZMod 2,
      (if x = 0 then (1 : ZMod 8) else 5) * (if y = 0 then 1 else 5) =
        if x + y = 0 then 1 else 5 := by decide
  have hS : ∀ S : Finset (Fin L),
      (∏ j ∈ S, if a j = 0 then (1 : ZMod 8) else 5) =
        if (∑ j ∈ S, a j) = 0 then 1 else 5 := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, hmul]
  exact hS Finset.univ

private lemma prod_ite_one_neg_one_eq_zmod8 {L : ℕ} (u : Fin L → ZMod 8)
    (hu : ∀ j : Fin L, u j = 1 ∨ u j = 5) :
    (∏ j : Fin L, if u j = 1 then (1 : ℤ) else -1) =
      if (∏ j : Fin L, u j) = 1 then 1 else -1 := by
  have hS : ∀ S : Finset (Fin L),
      ((∏ j ∈ S, u j) = 1 ∨ (∏ j ∈ S, u j) = 5) ∧
      (∏ j ∈ S, if u j = 1 then (1 : ℤ) else -1) =
        if (∏ j ∈ S, u j) = 1 then 1 else -1 := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ih.2]
      rcases hu i with h1 | h1 <;> rcases ih.1 with h2 | h2 <;> rw [h1, h2] <;> decide
  exact (hS Finset.univ).2

/-- **Universal infinity-place cancellation across all `2s` shifts modulo `8`.**
In the regime `1 ≤ deg F₁ < m` and `m + Hmax h ≤ 2 deg F₁`, every shift `h j` has the exact
same infinity-place resultant modulo `8`, so the product of all `2s` signed discriminants equals
the product of the `2s` finite-place Hensel resultants modulo `8`. -/
theorem coset2s_signedDisc_prod_eq_finite_place_mod8
    (s m : ℕ) (h : Fin (2 * s) → (ZMod 2)[X]) (F₁ R : (ZMod 2)[X])
    (hF₁m : F₁.Monic) (hd₁ : 1 ≤ F₁.natDegree) (hm : F₁.natDegree < m)
    (hdeg : m + Hmax h ≤ 2 * F₁.natDegree)
    (hR : R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (hcop : ∀ j : Fin (2 * s), IsCoprime (R + h j) F₁)
    (Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree)) :
    (∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2)) =
      if (∏ j : Fin (2 * s),
            ((Part10.polyRes
                (Part15a.henselA (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' (h j))
                  (Part15b.liftZMod2' F₁))
                (Part15a.frobLift (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' (h j))
                  (Part15b.liftZMod2' F₁)) : ℤ) : ZMod 8)) = 1
      then 1 else -1 := by
  set F₀ := Part15b.cosetF0 F₁ R m Q
  set F₁L := Part15b.liftZMod2' F₁
  obtain ⟨hF₀m, hF₀deg⟩ := Part15b.cosetF0_monic hF₁m hd₁ hR m hm Q
  have hF₁Lm : F₁L.Monic := liftZMod2'_monic F₁ hF₁m
  have hF₁Ldeg : F₁L.natDegree = F₁.natDegree := liftZMod2'_natDegree F₁ hF₁m
  have hsq : ∀ j : Fin (2 * s), Squarefree (Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2) :=
    (coset2s_mobius_prod_pm_one h F₁ R (Polynomial.X ^ (m - F₁.natDegree) + Q.1) hcop).1
  have hFj_props : ∀ j : Fin (2 * s),
      let hjL := Part15b.liftZMod2' (h j)
      let Fj := Part15a.frobLift (F₀ + hjL) F₁L
      (F₀ + hjL).Monic ∧ (F₀ + hjL).natDegree = m ∧
      Fj.Monic ∧ Fj.natDegree = 2 * m ∧
      Fj.map (Int.castRingHom (ZMod 2)) = Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2 ∧
      F₀.natDegree + hjL.natDegree ≤ 2 * F₁L.natDegree := by
    intro j
    have hhj_le : (Part15b.liftZMod2' (h j)).natDegree ≤ Hmax h :=
      le_trans (liftZMod2'_natDegree_le (h j)) (natDegree_le_Hmax h j)
    have hdb : F₀.natDegree + (Part15b.liftZMod2' (h j)).natDegree ≤ 2 * F₁L.natDegree := by
      rw [hF₀deg, hF₁Ldeg]; omega
    have hlt : (Part15b.liftZMod2' (h j)).natDegree < F₀.natDegree := by
      rw [hF₀deg] at hdb ⊢; rw [hF₁Ldeg] at hdb; omega
    have hdeg0 : (F₀ + Part15b.liftZMod2' (h j)).natDegree = m := by
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, hF₀deg]
    have hmon0 : (F₀ + Part15b.liftZMod2' (h j)).Monic :=
      hF₀m.add_of_left (by
        rw [Polynomial.degree_eq_natDegree hF₀m.ne_zero]
        exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hlt))
    have hFjm : (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L).Monic :=
      Part15a.frobLift_monic hmon0 hF₁Lm (by omega)
    have hFjdeg : (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L).natDegree = 2 * m := by
      rw [Part15a.frobLift_natDegree hF₁Lm (by omega), hdeg0]
    have hmap : (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L).map
        (Int.castRingHom (ZMod 2)) = Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2 := by
      unfold Part15a.frobLift Part7.cosetPolyMonic
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X]
      rw [Part15b.cosetF0_map_zmod2, liftZMod2'_map, liftZMod2'_map, zmod2_add_sq_poly]
      ring
    exact ⟨hmon0, hdeg0, hFjm, hFjdeg, hmap, hdb⟩
  have hmu_j : ∀ j : Fin (2 * s),
      Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2) =
        if (Part13.signedDisc (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L) : ZMod 8) = 1
        then 1 else -1 := by
    intro j
    obtain ⟨_, _, hFjm, hFjdeg, hmap, _⟩ := hFj_props j
    have hsqj : Squarefree
        ((Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L).map
          (Int.castRingHom (ZMod 2))) := by
      rw [hmap]; exact hsq j
    have e := Part13.stickelberger_moebius_from_signedDisc_mod8 _ hFjm hsqj
    rw [hFjdeg, show (-1 : ℤ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, mul_one, hmap] at e
    exact e.symm
  have h15_j : ∀ j : Fin (2 * s),
      (Part13.signedDisc (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L) : ZMod 8) = 1 ∨
      (Part13.signedDisc (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L) : ZMod 8) = 5 := by
    intro j
    obtain ⟨_, _, hFjm, _, hmap, _⟩ := hFj_props j
    have hsqj : Squarefree
        ((Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L).map
          (Int.castRingHom (ZMod 2))) := by
      rw [hmap]; exact hsq j
    rw [Part13.stickelberger_swan_mod8_unconditional _ hFjm hsqj]
    split_ifs <;> simp
  have hsplit_j : ∀ j : Fin (2 * s),
      (Part13.signedDisc (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L) : ZMod 8) =
        ((-1 : ZMod 8) ^ m *
          ((Part10.polyRes (Part15a.frobLift F₀ F₁L) (Part15a.henselB F₀ F₁L) : ℤ) : ZMod 8)) *
        ((Part10.polyRes
            (Part15a.henselA (F₀ + Part15b.liftZMod2' (h j)) F₁L)
            (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L) : ℤ) : ZMod 8) := by
    intro j
    obtain ⟨hmon0, hdeg0, hFjm, _, _, hdb⟩ := hFj_props j
    have hs := Part15a.signedDisc13_mod8_hensel_split hmon0 hF₁Lm (by omega)
    have hcan := Part15a.infinity_place_resultant_mod8_cancel hF₀m hF₁Lm
      (by omega) (by omega) hdb
    have hswap : Part10.polyRes (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L)
          (Part15a.henselA (F₀ + Part15b.liftZMod2' (h j)) F₁L) =
        Part10.polyRes (Part15a.henselA (F₀ + Part15b.liftZMod2' (h j)) F₁L)
          (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L) :=
      (Part10.polyRes_swap_even_deg (Part15a.henselA_monic hF₁Lm (by omega)) hFjm
        (by rw [Part15a.henselA_natDegree hF₁Lm (by omega)]; exact ⟨F₁L.natDegree, by ring⟩)).symm
    rw [hs, hdeg0, hcan, hswap]
    ring
  have hinf_sq :
      ((-1 : ZMod 8) ^ m *
        ((Part10.polyRes (Part15a.frobLift F₀ F₁L) (Part15a.henselB F₀ F₁L) : ℤ) : ZMod 8)) ^ 2 = 1 := by
    rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
    have h1 : ((-1 : ZMod 8) ^ 2) ^ m = 1 := by norm_num
    rw [h1, one_mul]
    exact odd_sq_eq_one_zmod8 (Part15a.polyRes_henselB_odd F₀ F₁L)
  have hprod_eq :
      (∏ j : Fin (2 * s),
        (Part13.signedDisc (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L) : ZMod 8)) =
      ∏ j : Fin (2 * s),
        ((Part10.polyRes
            (Part15a.henselA (F₀ + Part15b.liftZMod2' (h j)) F₁L)
            (Part15a.frobLift (F₀ + Part15b.liftZMod2' (h j)) F₁L) : ℤ) : ZMod 8) := by
    simp_rw [hsplit_j]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      pow_mul, hinf_sq, one_pow, one_mul]
  simp_rw [hmu_j]
  rw [prod_ite_one_neg_one_eq_zmod8 _ h15_j, hprod_eq]

/-! ## 3. Canonical `2s`-point quadratic collapse and exact polar form -/

open Classical in
/-- Canonical `2s`-point polar weight `(F₁')² · ∑_j V_{R + h_j}` over `F₁`. -/
noncomputable def polarWeight2s (s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (F₁ R : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if hc : ∀ j : Fin (2 * s), IsCoprime (R + h j) F₁ then
    (derivative F₁) ^ 2 *
      ∑ j : Fin (2 * s), Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hc j))
  else 0

open Classical in
/-- Canonical reduced partial-fraction weight `M₁' · H · ∑_j V_{R + h_j}` modulo `M₁ = sqfreePart F₁`. -/
noncomputable def polarWeight2sRed (s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (F₁ R : (ZMod 2)[X]) : (ZMod 2)[X] :=
  if hc : ∀ j : Fin (2 * s), IsCoprime (R + h j) F₁ then
    derivative (Part17a.sqfreePart F₁) * Part17a.sqfullPart F₁ *
      ∑ j : Fin (2 * s), Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hc j))
  else 0

/-- The modular alternating polar bilinear form `B_{M, c}(U, V) = resInf (M' · c · (U V² + U² V)) M`. -/
noncomputable def polarBilinMod (k : ℕ) (M c : (ZMod 2)[X]) :
    LinearMap.BilinForm (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) :=
  Part15b.polarBilin k M (derivative M * c)

/-- **Unconditional `2s`-point coset quadratic collapse** (Theorem 2.1(i)–(ii) over `(ZMod 2)[X]`).
For every `s ≥ 1`, any `2s` shifts `h`, and every coprime bulk coset `(F₁, R)` with
`1 ≤ deg F₁ < m` and `m + Hmax h ≤ 2 deg F₁`, the `2s`-point Möbius product on `V_k`
(`k = m - deg F₁`) is `(-1)^{q_fin(Q)}` with exact alternating polar form
`Part15b.polarBilin k F₁ (polarWeight2s s h F₁ R)`. -/
theorem coset_2s_quadratic_collapse
    (s m : ℕ) (h : Fin (2 * s) → (ZMod 2)[X]) (F₁ R : (ZMod 2)[X])
    (hF₁ne : F₁ ≠ 0) (hd₁ : 1 ≤ F₁.natDegree) (hm : F₁.natDegree < m)
    (hdeg : m + Hmax h ≤ 2 * F₁.natDegree)
    (hR : R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (hcop : ∀ j : Fin (2 * s), IsCoprime (R + h j) F₁) :
    ∃ q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) → ZMod 2,
      (∀ U V, q (U + V) + q U + q V + q 0 =
        Part15b.polarBilin (m - F₁.natDegree) F₁ (polarWeight2s s h F₁ R) U V) ∧
      (∀ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        (∏ j : Fin (2 * s), Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2)) =
          if q Q = 0 then 1 else -1) := by
  classical
  have hF₁m : F₁.Monic := zmod2_monic_of_ne_zero hF₁ne
  set V : Fin (2 * s) → (ZMod 2)[X] :=
    fun j => Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j))
  have hV : ∀ j : Fin (2 * s), F₁ ^ 2 ∣ (R + h j) * V j - 1 :=
    fun j => Classical.choose_spec (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hcop j))
  let q_fin : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) → ZMod 2 := fun Q =>
    ∑ j : Fin (2 * s), Part15b.finTrace F₁ (R + h j) (V j)
      (Polynomial.X ^ (m - F₁.natDegree) + Q.1)
  refine ⟨q_fin, ?_, ?_⟩
  · intro U W'
    have hW : polarWeight2s s h F₁ R = (derivative F₁) ^ 2 * ∑ j : Fin (2 * s), V j := by
      unfold polarWeight2s; rw [dite_eq_left hcop]
    rw [hW]
    change q_fin (U + W') + q_fin U + q_fin W' + q_fin 0 =
      Part11.resInf ((derivative F₁) ^ 2 * (∑ j : Fin (2 * s), V j) *
        (U.1 * W'.1 ^ 2 + U.1 ^ 2 * W'.1)) F₁
    have hexp : q_fin (U + W') + q_fin U + q_fin W' + q_fin 0 =
        ∑ j : Fin (2 * s),
          (Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1) +
           Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree) + U.1) +
           Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree) + W'.1) +
           Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree))) := by
      dsimp only [q_fin]
      simp only [Submodule.coe_add, Submodule.coe_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have harg1 : Polynomial.X ^ (m - F₁.natDegree) + (U.1 + W'.1) =
          Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1 := by ring
      have harg2 : Polynomial.X ^ (m - F₁.natDegree) + (0 : (ZMod 2)[X]) =
          Polynomial.X ^ (m - F₁.natDegree) := by ring
      rw [harg1, harg2]
    rw [hexp]
    have hterm : ∀ j : Fin (2 * s),
        Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree) + U.1 + W'.1) +
        Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree) + U.1) +
        Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree) + W'.1) +
        Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree)) =
        Part11.resInf ((derivative F₁) ^ 2 * V j * (U.1 * W'.1 ^ 2 + U.1 ^ 2 * W'.1)) F₁ :=
      fun j => Part15b.finite_place_trace_cubic_polar hF₁m hd₁ (hV j) (m - F₁.natDegree) U.1 W'.1
    simp_rw [hterm]
    have hsum_res : ∀ S : Finset (Fin (2 * s)),
        (∑ j ∈ S, Part11.resInf ((derivative F₁) ^ 2 * V j * (U.1 * W'.1 ^ 2 + U.1 ^ 2 * W'.1)) F₁) =
        Part11.resInf (∑ j ∈ S, (derivative F₁) ^ 2 * V j * (U.1 * W'.1 ^ 2 + U.1 ^ 2 * W'.1)) F₁ := by
      intro S
      induction S using Finset.induction with
      | empty => simp [Part11.resInf_zero]
      | insert a s' ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Part11.resInf_add]
    rw [hsum_res Finset.univ]
    congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
  · intro Q
    rw [coset2s_signedDisc_prod_eq_finite_place_mod8 s m h F₁ R hF₁m hd₁ hm hdeg hR hcop Q]
    have hmapF₁ : (Part15b.liftZMod2' F₁).map (Int.castRingHom (ZMod 2)) = F₁ := liftZMod2'_map F₁
    have hF₁mon : (Part15b.liftZMod2' F₁).Monic := liftZMod2'_monic F₁ hF₁m
    have hbridge_j : ∀ j : Fin (2 * s),
        ((Part10.polyRes
            (Part15a.henselA (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' (h j))
              (Part15b.liftZMod2' F₁))
            (Part15a.frobLift (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' (h j))
              (Part15b.liftZMod2' F₁)) : ℤ) : ZMod 8) =
          if Part15b.finTrace F₁ (R + h j) (V j) (Polynomial.X ^ (m - F₁.natDegree) + Q.1) = 0
          then 1 else 5 := by
      intro j
      have hhj : h j ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree := by
        have := natDegree_le_Hmax h j
        exact mem_degreeLT_of_natDegree_lt (by omega)
      exact Part15c.finite_place_euler_factor_bridge
        (Part15b.cosetF0 F₁ R m Q + Part15b.liftZMod2' (h j)) (Part15b.liftZMod2' F₁) F₁
        (R + h j) (Polynomial.X ^ (m - F₁.natDegree) + Q.1) (V j)
        (Part15b.cosetF0h_monic hF₁m hd₁ hR hhj m hm Q).1 hF₁mon hF₁m hd₁ hmapF₁
        (Part15b.cosetF0h_map_zmod2 F₁ R (h j) m Q) (hcop j) (hV j)
    simp_rw [hbridge_j]
    rw [prod_one_five_zmod8]
    change (if (if q_fin Q = 0 then (1 : ZMod 8) else 5) = 1 then (1 : ℤ) else -1) =
      if q_fin Q = 0 then 1 else -1
    have hite : ∀ c : ZMod 2,
        (if (if c = 0 then (1 : ZMod 8) else 5) = 1 then (1 : ℤ) else -1) =
          if c = 0 then 1 else -1 := by decide
    exact hite (q_fin Q)

/-! ## 4. Reduction of the polar form to `M₁`, squarefull vanishing, and `M₀`/`G₀` splitting -/

private lemma resInf_one_denom (N : (ZMod 2)[X]) : Part11.resInf N 1 = 0 := by
  unfold Part11.resInf
  simp

private lemma resInf_mul_right_general {U W : (ZMod 2)[X]} (hU : U.Monic) (hW : W.Monic)
    (P : (ZMod 2)[X]) :
    Part11.resInf (P * W) (U * W) = Part11.resInf P U := by
  by_cases hU0 : U.natDegree = 0
  · have hU1 : U = 1 := Polynomial.eq_one_of_monic_natDegree_zero hU hU0
    rw [hU1, one_mul, resInf_one_denom]
    by_cases hW0 : W.natDegree = 0
    · have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW hW0
      rw [hW1, resInf_one_denom]
    · exact Part17b.resInf_eq_zero_of_dvd hW (by omega) ⟨P, mul_comm P W⟩
  · by_cases hW0 : W.natDegree = 0
    · have hW1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW hW0
      rw [hW1, mul_one, mul_one]
    · exact Part17b.resInf_mul_right hU hW (by omega) (by omega) P

/-- **Exact reduction of the `2s`-point polar form to `M₁ = sqfreePart F₁`.**
Since `H = sqfullPart F₁` divides `(F₁')²`, `B_{F₁, R, h}` depends solely on `M₁ = sqfreePart F₁`
with reduced weight `M₁' · H · ∑_j V_j`. -/
theorem polarBilin_2s_eq_sqfreePart (k s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (F₁ R : (ZMod 2)[X]) (hF₁ : F₁ ≠ 0) :
    Part15b.polarBilin k F₁ (polarWeight2s s h F₁ R) =
      polarBilinMod k (Part17a.sqfreePart F₁) (polarWeight2sRed s h F₁ R) := by
  classical
  ext U V
  change Part11.resInf (polarWeight2s s h F₁ R * (U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1)) F₁ =
    Part11.resInf (derivative (Part17a.sqfreePart F₁) * polarWeight2sRed s h F₁ R *
      (U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1)) (Part17a.sqfreePart F₁)
  by_cases hc : ∀ j : Fin (2 * s), IsCoprime (R + h j) F₁
  · set M₁ := Part17a.sqfreePart F₁
    set H := Part17a.sqfullPart F₁
    set VS := ∑ j : Fin (2 * s), Classical.choose (Part15d.exists_zmod2_sq_inv F₁ (R + h j) (hc j))
    set Z := U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1
    have hM₁m : M₁.Monic := zmod2_monic_of_ne_zero (Part17a.sqfreePart_ne_zero F₁)
    have hHm : H.Monic := zmod2_monic_of_ne_zero (Part17a.sqfullPart_ne_zero F₁)
    have hfac : F₁ = M₁ * H := Part17a.eq_sqfreePart_mul_sqfullPart hF₁
    have hder : derivative F₁ = derivative M₁ * H + M₁ * derivative H := by
      rw [hfac, derivative_mul]
    have hsq : (derivative F₁) ^ 2 = (derivative M₁) ^ 2 * H ^ 2 + M₁ ^ 2 * (derivative H) ^ 2 := by
      rw [hder, zmod2_add_sq_poly, mul_pow, mul_pow]
    have hHdvd : H ∣ (derivative F₁) ^ 2 := sqfullPart_dvd_derivative_sq hF₁
    obtain ⟨K, hK⟩ := hHdvd
    have hpw : polarWeight2s s h F₁ R = (derivative F₁) ^ 2 * VS := by
      unfold polarWeight2s; rw [dite_eq_left hc]
    have hred : polarWeight2sRed s h F₁ R = derivative M₁ * H * VS := by
      unfold polarWeight2sRed; rw [dite_eq_left hc]
    rw [hpw, hred]
    have h1 : Part11.resInf ((derivative F₁) ^ 2 * VS * Z) F₁ =
        Part11.resInf (K * VS * Z) M₁ := by
      conv_lhs => rw [hK, hfac]
      have hr : H * K * VS * Z = (K * VS * Z) * H := by ring
      rw [hr]
      exact resInf_mul_right_general hM₁m hHm (K * VS * Z)
    rw [h1]
    by_cases hM₁0 : M₁.natDegree = 0
    · have hM₁1 : M₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hM₁m hM₁0
      rw [hM₁1, resInf_one_denom, resInf_one_denom]
    · refine Part17b.resInf_eq_of_dvd_sub hM₁m (by omega) ?_
      have hHcop : IsCoprime M₁ H := Part17a.isCoprime_sqfreePart_sqfullPart F₁
      have hMdvd : M₁ ∣ H * (K - (derivative M₁) ^ 2 * H) := by
        have hsub : H * (K - (derivative M₁) ^ 2 * H) =
            (derivative F₁) ^ 2 - (derivative M₁) ^ 2 * H ^ 2 := by
          linear_combination -hK
        rw [hsub, hsq]
        have hcancel : (derivative M₁) ^ 2 * H ^ 2 + M₁ ^ 2 * (derivative H) ^ 2 -
            (derivative M₁) ^ 2 * H ^ 2 = M₁ ^ 2 * (derivative H) ^ 2 := by ring
        rw [hcancel]
        exact ⟨M₁ * (derivative H) ^ 2, by ring⟩
      have hMdvdK : M₁ ∣ K - (derivative M₁) ^ 2 * H :=
        hHcop.isRelPrime.dvd_of_dvd_mul_left hMdvd
      have hfact : K * VS * Z - derivative M₁ * (derivative M₁ * H * VS) * Z =
          (K - (derivative M₁) ^ 2 * H) * (VS * Z) := by ring
      rw [hfact]
      exact dvd_mul_of_dvd_left hMdvdK _
  · unfold polarWeight2s polarWeight2sRed
    rw [dite_eq_right hc, dite_eq_right hc]
    simp [Part11.resInf_zero]

/-- **Squarefull rank-`0` stratum (Theorem 2.1(iv)).**  Whenever `sqfreePart F₁ = 1` (i.e. `F₁` is
squarefull), the polar alternating form `B_{F₁, R, h}` vanishes identically on `V_k`. -/
theorem polarBilin_2s_vanishes_of_sqfreePart_one (k s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (F₁ R : (ZMod 2)[X]) (hF₁ : F₁ ≠ 0) (hM₁ : Part17a.sqfreePart F₁ = 1) :
    Part15b.polarBilin k F₁ (polarWeight2s s h F₁ R) = 0 := by
  rw [polarBilin_2s_eq_sqfreePart k s h F₁ R hF₁, hM₁]
  ext U V
  change Part11.resInf _ 1 = 0
  exact resInf_one_denom _

/-- **Exact `M₀(h) + G₀(h)` CRT splitting of the `2s`-point polar form.**
By the logarithmic-derivative identity `M₁'/M₁ = M₀'/M₀ + G₀'/G₀`, the polar form splits cleanly
with zero Bézout inversion needed. -/
theorem polarBilin_2s_split_M0_G0 (k s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (F₁ R : (ZMod 2)[X]) (hF₁ : F₁ ≠ 0) :
    Part15b.polarBilin k F₁ (polarWeight2s s h F₁ R) =
      polarBilinMod k (M0 h F₁) (polarWeight2sRed s h F₁ R) +
      polarBilinMod k (G0 h F₁) (polarWeight2sRed s h F₁ R) := by
  rw [polarBilin_2s_eq_sqfreePart k s h F₁ R hF₁]
  ext U V
  set W := polarWeight2sRed s h F₁ R
  set Z := U.1 * V.1 ^ 2 + U.1 ^ 2 * V.1
  change Part11.resInf (derivative (Part17a.sqfreePart F₁) * W * Z) (Part17a.sqfreePart F₁) =
    Part11.resInf (derivative (M0 h F₁) * W * Z) (M0 h F₁) +
    Part11.resInf (derivative (G0 h F₁) * W * Z) (G0 h F₁)
  rw [sqfreePart_eq_M0_mul_G0 h F₁, derivative_mul]
  have hadd : (derivative (M0 h F₁) * G0 h F₁ + M0 h F₁ * derivative (G0 h F₁)) * W * Z =
      (derivative (M0 h F₁) * W * Z) * G0 h F₁ + (derivative (G0 h F₁) * W * Z) * M0 h F₁ := by
    ring
  rw [hadd, Part11.resInf_add,
    resInf_mul_right_general (M0_monic h F₁) (G0_monic h F₁),
    mul_comm (M0 h F₁) (G0 h F₁),
    resInf_mul_right_general (G0_monic h F₁) (M0_monic h F₁)]

/-- The radical of `B_{F₁, R, h}` has cardinality at most `2^{deg G₀(h)} · |ker B^{(0)}|`,
and hence at most `2^{deg Δ(h)} · |ker B^{(0)}|`. -/
theorem polarBilin_2s_ker_card_le (k s : ℕ) (h : Fin (2 * s) → (ZMod 2)[X])
    (hinj : Function.Injective h) (F₁ R : (ZMod 2)[X]) (hF₁ : F₁ ≠ 0) :
    Fintype.card (LinearMap.ker (Part7.radicalMap
        (Part15b.polarBilin k F₁ (polarWeight2s s h F₁ R)))) ≤
      2 ^ (shiftDelta h).natDegree *
        Fintype.card (LinearMap.ker (Part7.radicalMap
          (polarBilinMod k (M0 h F₁) (polarWeight2sRed s h F₁ R)))) := by
  classical
  let V := Polynomial.degreeLT (ZMod 2) k
  set B := Part15b.polarBilin k F₁ (polarWeight2s s h F₁ R)
  set B0 := polarBilinMod k (M0 h F₁) (polarWeight2sRed s h F₁ R)
  set BG := polarBilinMod k (G0 h F₁) (polarWeight2sRed s h F₁ R)
  have hsplit : B = B0 + BG := polarBilin_2s_split_M0_G0 k s h F₁ R hF₁
  let K : Submodule (ZMod 2) V := LinearMap.ker (Part7.radicalMap B)
  let K0 : Submodule (ZMod 2) V := LinearMap.ker (Part7.radicalMap B0)
  let KG : Submodule (ZMod 2) V := LinearMap.ker (Part7.radicalMap BG)
  -- Define remainder map `rem : V →ₗ degreeLT (G0 h F₁).natDegree`
  have hG0m := G0_monic h F₁
  let rem : V →ₗ[ZMod 2] Polynomial.degreeLT (ZMod 2) (G0 h F₁).natDegree :=
    { toFun := fun x =>
        ⟨x.1 %ₘ G0 h F₁, by
          by_cases h0 : (G0 h F₁).natDegree = 0
          · have h1 : G0 h F₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG0m h0
            rw [h1, Polynomial.modByMonic_one]
            exact Submodule.zero_mem _
          · exact mem_degreeLT_of_natDegree_lt
              (Polynomial.natDegree_modByMonic_lt x.1 hG0m
                (Part11.ne_one_of_one_le_natDegree (by omega)))⟩
      map_add' := fun x y => Subtype.ext (Polynomial.add_modByMonic x.1 y.1)
      map_smul' := fun c x => by
        apply Subtype.ext
        change (c • x.1) %ₘ G0 h F₁ = c • (x.1 %ₘ G0 h F₁)
        have hc : c = 0 ∨ c = 1 := by
          have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
          exact this c
        rcases hc with rfl | rfl
        · simp
        · simp }
  have hrem_le_KG : LinearMap.ker rem ≤ KG := by
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hdvd : G0 h F₁ ∣ y.1 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hG0m).mp (Subtype.ext_iff.mp hy)
    change y ∈ LinearMap.ker (Part7.radicalMap BG)
    rw [LinearMap.mem_ker]
    ext x
    simp only [LinearMap.zero_apply]
    change Part11.resInf (derivative (G0 h F₁) * polarWeight2sRed s h F₁ R *
      (x.1 * y.1 ^ 2 + x.1 ^ 2 * y.1)) (G0 h F₁) = 0
    by_cases h0 : (G0 h F₁).natDegree = 0
    · have h1 : G0 h F₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hG0m h0
      rw [h1, resInf_one_denom]
    · refine Part17b.resInf_eq_zero_of_dvd hG0m (by omega) ?_
      have hfac : derivative (G0 h F₁) * polarWeight2sRed s h F₁ R *
          (x.1 * y.1 ^ 2 + x.1 ^ 2 * y.1) =
          y.1 * (derivative (G0 h F₁) * polarWeight2sRed s h F₁ R * (x.1 * y.1 + x.1 ^ 2)) := by
        ring
      rw [hfac]
      exact dvd_mul_of_dvd_left hdvd _
  have hinf_le : K ⊓ KG ≤ K0 := by
    intro y ⟨hyK, hyKG⟩
    change y ∈ LinearMap.ker (Part7.radicalMap B) at hyK
    change y ∈ LinearMap.ker (Part7.radicalMap BG) at hyKG
    change y ∈ LinearMap.ker (Part7.radicalMap B0)
    rw [LinearMap.mem_ker] at hyK hyKG ⊢
    ext x
    simp only [LinearMap.zero_apply]
    have h1 : B x y = 0 := LinearMap.congr_fun hyK x
    have h2 : BG x y = 0 := LinearMap.congr_fun hyKG x
    have h3 : B x y = B0 x y + BG x y := by rw [hsplit]; rfl
    rw [h3, h2, add_zero] at h1
    exact h1
  have hfin_rem : Module.finrank (ZMod 2) (LinearMap.range rem) ≤ (G0 h F₁).natDegree := by
    have hdimG : Module.finrank (ZMod 2) (Polynomial.degreeLT (ZMod 2) (G0 h F₁).natDegree) =
        (G0 h F₁).natDegree := by
      rw [(Polynomial.degreeLTEquiv (ZMod 2) (G0 h F₁).natDegree).finrank_eq,
        Module.finrank_pi_fintype]
      simp [Module.finrank_self]
    exact (Submodule.finrank_le _).trans_eq hdimG
  have hrn : Module.finrank (ZMod 2) (LinearMap.range rem) +
      Module.finrank (ZMod 2) (LinearMap.ker rem) = Module.finrank (ZMod 2) V :=
    LinearMap.finrank_range_add_finrank_ker rem
  have hsup : Module.finrank (ZMod 2) (K ⊔ KG : Submodule (ZMod 2) V) +
      Module.finrank (ZMod 2) (K ⊓ KG : Submodule (ZMod 2) V) =
      Module.finrank (ZMod 2) K + Module.finrank (ZMod 2) KG :=
    Submodule.finrank_sup_add_finrank_inf_eq K KG
  have hle_top : Module.finrank (ZMod 2) (K ⊔ KG : Submodule (ZMod 2) V) ≤ Module.finrank (ZMod 2) V :=
    Submodule.finrank_le _
  have hle_KG : Module.finrank (ZMod 2) (LinearMap.ker rem) ≤ Module.finrank (ZMod 2) KG :=
    Submodule.finrank_mono hrem_le_KG
  have hle_K0 : Module.finrank (ZMod 2) (K ⊓ KG : Submodule (ZMod 2) V) ≤ Module.finrank (ZMod 2) K0 :=
    Submodule.finrank_mono hinf_le
  have hdim_ineq : Module.finrank (ZMod 2) K ≤
      (shiftDelta h).natDegree + Module.finrank (ZMod 2) K0 := by
    have hGΔ := G0_natDegree_le_shiftDelta hinj F₁
    omega
  have hcardK : Fintype.card K = 2 ^ Module.finrank (ZMod 2) K := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
  have hcardK0 : Fintype.card K0 = 2 ^ Module.finrank (ZMod 2) K0 := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K0)
  change Fintype.card K ≤ 2 ^ (shiftDelta h).natDegree * Fintype.card K0
  rw [hcardK, hcardK0, ← pow_add]
  exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hdim_ineq

/-! ## 5. Linear-twist Dickson bound and `Q(0) = c` coordinate-stratified Dickson bound -/

/-- **Dickson upper bound under arbitrary `𝔽₂`-linear twist (eq. 1.8).**
Adding an `𝔽₂`-linear functional `ℓ` to a quadratic form `q` preserves its polar alternating
form `B`, hence preserves the Dickson upper bound `√(2^k · |ker B|)`. -/
theorem dickson_linear_twist_bound
    (k : ℕ) (q : Polynomial.degreeLT (ZMod 2) k → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) (Polynomial.degreeLT (ZMod 2) k))
    (hB : ∀ x y, B x y = q (x + y) + q x + q y + q 0)
    (halt : ∀ x, B x x = 0)
    (ℓ : Polynomial.degreeLT (ZMod 2) k →ₗ[ZMod 2] ZMod 2) :
    |∑ Q : Polynomial.degreeLT (ZMod 2) k,
        ((if q Q + ℓ Q = 0 then (1 : ℤ) else -1) : ℝ)| ≤
      Real.sqrt ((2 : ℝ) ^ k *
        (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ)) := by
  classical
  have hdim : Module.finrank (ZMod 2) (Polynomial.degreeLT (ZMod 2) k) = k := by
    rw [(Polynomial.degreeLTEquiv (ZMod 2) k).finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_self]
  have hev : Even (k - Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B))) := by
    have h := Part1.alternating_rank_even_aux k (Polynomial.degreeLT (ZMod 2) k) hdim
      (Part7.radicalMap B) (fun x => halt x)
    rwa [hdim] at h
  obtain ⟨ρ, hρ⟩ := hev
  have hrank : k - Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B)) = 2 * ρ := by omega
  have hB' : ∀ x y, B x y = (q (x + y) + ℓ (x + y)) + (q x + ℓ x) + (q y + ℓ y) +
      (q 0 + ℓ 0) := by
    intro x y
    rw [map_add, map_zero, hB x y]
    have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
    calc q (x + y) + q x + q y + q 0
        = (q (x + y) + q x + q y + q 0) + (ℓ x + ℓ x) + (ℓ y + ℓ y) := by
            rw [h2 (ℓ x), h2 (ℓ y), add_zero, add_zero]
      _ = (q (x + y) + (ℓ x + ℓ y)) + (q x + ℓ x) + (q y + ℓ y) + (q 0 + 0) := by ring
  have hdb := Part7.coset_mobius_sum_dickson_bound k ρ (fun x => q x + ℓ x) B hB' halt hrank
    (fun Q => if q Q + ℓ Q = 0 then (1 : ℤ) else -1) (fun _ => rfl)
  refine (le_trans (le_of_eq (by
    congr 1; refine Finset.sum_congr rfl fun Q _ => by split_ifs <;> simp)) hdb).trans_eq ?_
  have hcard : Fintype.card (LinearMap.ker (Part7.radicalMap B)) =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B)) := by
    simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2)
      (V := LinearMap.ker (Part7.radicalMap B))
  have hle : Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B)) ≤ k := by
    have := Submodule.finrank_le (LinearMap.ker (Part7.radicalMap B))
    rwa [hdim] at this
  have hkr : k + Module.finrank (ZMod 2) (LinearMap.ker (Part7.radicalMap B)) = 2 * (k - ρ) := by
    omega
  rw [hcard]
  push_cast
  rw [← pow_add, hkr, mul_comm 2 (k - ρ), pow_mul]
  exact (Real.sqrt_sq (by positivity)).symm

/-- **`Q(0) = c` coordinate-stratified Dickson bound.**
By Fourier expansion `1_{Q(0)=c} = (1/2) ∑_{ξ ∈ 𝔽₂} (-1)^{ξ(Q(0) + c)}` and
`dickson_linear_twist_bound`, restricting to a single constant-term slice `Q(0) = c` preserves
the exact Dickson upper bound `√(2^k · |ker B|)`. -/
theorem dickson_coeff_zero_slice_bound
    (k : ℕ) (q : Polynomial.degreeLT (ZMod 2) k → ZMod 2)
    (B : LinearMap.BilinForm (ZMod 2) (Polynomial.degreeLT (ZMod 2) k))
    (hB : ∀ x y, B x y = q (x + y) + q x + q y + q 0)
    (halt : ∀ x, B x x = 0) (c : ZMod 2) :
    |∑ Q ∈ Finset.univ.filter (fun Q : Polynomial.degreeLT (ZMod 2) k => Q.1.coeff 0 = c),
        ((if q Q = 0 then (1 : ℤ) else -1) : ℝ)| ≤
      Real.sqrt ((2 : ℝ) ^ k *
        (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ)) := by
  classical
  let ℓ0 : Polynomial.degreeLT (ZMod 2) k →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun Q => Q.1.coeff 0
      map_add' := fun x y => Polynomial.coeff_add x.1 y.1 0
      map_smul' := fun a x => by
        change (a • x.1).coeff 0 = a * x.1.coeff 0
        rw [← Polynomial.C_mul', Polynomial.coeff_C_mul] }
  let S0 : ℝ := ∑ Q : Polynomial.degreeLT (ZMod 2) k,
    ((if q Q + (0 : Polynomial.degreeLT (ZMod 2) k →ₗ[ZMod 2] ZMod 2) Q = 0
      then (1 : ℤ) else -1) : ℝ)
  let S1 : ℝ := ∑ Q : Polynomial.degreeLT (ZMod 2) k,
    ((if q Q + ℓ0 Q = 0 then (1 : ℤ) else -1) : ℝ)
  have hS0 : |S0| ≤ Real.sqrt ((2 : ℝ) ^ k *
      (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ)) :=
    dickson_linear_twist_bound k q B hB halt 0
  have hS1 : |S1| ≤ Real.sqrt ((2 : ℝ) ^ k *
      (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ)) :=
    dickson_linear_twist_bound k q B hB halt ℓ0
  let sgnC : ℝ := if c = 0 then 1 else -1
  have hsgnC : |sgnC| = 1 := by
    dsimp only [sgnC]; split_ifs <;> norm_num
  have hident : (∑ Q ∈ Finset.univ.filter
        (fun Q : Polynomial.degreeLT (ZMod 2) k => Q.1.coeff 0 = c),
        ((if q Q = 0 then (1 : ℤ) else -1) : ℝ)) = (S0 + sgnC * S1) / 2 := by
    rw [Finset.sum_filter]
    dsimp only [S0, S1, sgnC]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change (if Q.1.coeff 0 = c then ((if q Q = 0 then (1 : ℤ) else -1) : ℝ) else 0) =
      (((if q Q + 0 = 0 then (1 : ℤ) else -1) : ℝ) +
        (if c = 0 then (1 : ℝ) else -1) *
          ((if q Q + Q.1.coeff 0 = 0 then (1 : ℤ) else -1) : ℝ)) / 2
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have hpt : ∀ (a b c' : ZMod 2),
        (if b = c' then (if a = 0 then (1 : ℝ) else -1) else 0) =
          ((if a + 0 = 0 then (1 : ℝ) else -1) +
            (if c' = 0 then (1 : ℝ) else -1) *
              (if a + b = 0 then (1 : ℝ) else -1)) / 2 := by
      intro a b c'
      rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> rcases hz2 c' with rfl | rfl <;>
        simp [h11, h10, h01]
    have hcast1 : ((if q Q = 0 then (1 : ℤ) else -1) : ℝ) =
        if q Q = 0 then (1 : ℝ) else -1 := by split_ifs <;> norm_num
    have hcast2 : ((if q Q + 0 = 0 then (1 : ℤ) else -1) : ℝ) =
        if q Q + 0 = 0 then (1 : ℝ) else -1 := by split_ifs <;> norm_num
    have hcast3 : ((if q Q + Q.1.coeff 0 = 0 then (1 : ℤ) else -1) : ℝ) =
        if q Q + Q.1.coeff 0 = 0 then (1 : ℝ) else -1 := by split_ifs <;> norm_num
    rw [hcast1, hcast2, hcast3]
    exact hpt (q Q) (Q.1.coeff 0) c
  rw [hident, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc |S0 + sgnC * S1| / 2
      ≤ (|S0| + |sgnC * S1|) / 2 :=
        div_le_div_of_nonneg_right (abs_add_le S0 (sgnC * S1)) (by norm_num)
    _ = (|S0| + |S1|) / 2 := by rw [abs_mul, hsgnC, one_mul]
    _ ≤ (Real.sqrt ((2 : ℝ) ^ k *
          (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ)) +
        Real.sqrt ((2 : ℝ) ^ k *
          (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ))) / 2 := by linarith
    _ = Real.sqrt ((2 : ℝ) ^ k *
          (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ)) := by ring

/-- **Unconditional `2s`-point bulk coset Dickson bound** (full coset, reduced to `M₀(h)`). -/
theorem coset_2s_dickson_bound
    (s m : ℕ) (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h)
    (F₁ R : (ZMod 2)[X]) (hF₁ne : F₁ ≠ 0) (hd₁ : 1 ≤ F₁.natDegree) (hm : F₁.natDegree < m)
    (hdeg : m + Hmax h ≤ 2 * F₁.natDegree)
    (hR : R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (hcop : ∀ j : Fin (2 * s), IsCoprime (R + h j) F₁) :
    |∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        ((∏ j : Fin (2 * s),
            Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
      Real.sqrt ((2 : ℝ) ^ (shiftDelta h).natDegree * (2 : ℝ) ^ (m - F₁.natDegree) *
        (Fintype.card (LinearMap.ker (Part7.radicalMap
          (polarBilinMod (m - F₁.natDegree) (M0 h F₁) (polarWeight2sRed s h F₁ R)))) : ℝ)) := by
  classical
  obtain ⟨q, hqB, hqmu⟩ := coset_2s_quadratic_collapse s m h F₁ R hF₁ne hd₁ hm hdeg hR hcop
  set B := Part15b.polarBilin (m - F₁.natDegree) F₁ (polarWeight2s s h F₁ R)
  have hB : ∀ x y, B x y = q (x + y) + q x + q y + q 0 := fun x y => (hqB x y).symm
  have halt : ∀ x, B x x = 0 := Part15d.polarBilin_alt _ _ _
  have hsum_eq :
      (∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        ((∏ j : Fin (2 * s),
            Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2) : ℤ) : ℝ)) =
      ∑ Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree),
        ((if q Q + (0 : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) →ₗ[ZMod 2] ZMod 2) Q = 0
          then (1 : ℤ) else -1) : ℝ) := by
    refine Finset.sum_congr rfl fun Q _ => ?_
    simp [hqmu Q]
  rw [hsum_eq]
  refine (dickson_linear_twist_bound (m - F₁.natDegree) q B hB halt 0).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have hker := polarBilin_2s_ker_card_le (m - F₁.natDegree) s h hinj F₁ R hF₁ne
  have hkerR : (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ) ≤
      (2 : ℝ) ^ (shiftDelta h).natDegree *
        (Fintype.card (LinearMap.ker (Part7.radicalMap
          (polarBilinMod (m - F₁.natDegree) (M0 h F₁) (polarWeight2sRed s h F₁ R)))) : ℝ) := by
    exact_mod_cast hker
  calc (2 : ℝ) ^ (m - F₁.natDegree) * (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ)
      ≤ (2 : ℝ) ^ (m - F₁.natDegree) *
          ((2 : ℝ) ^ (shiftDelta h).natDegree *
            (Fintype.card (LinearMap.ker (Part7.radicalMap
              (polarBilinMod (m - F₁.natDegree) (M0 h F₁) (polarWeight2sRed s h F₁ R)))) : ℝ)) :=
        mul_le_mul_of_nonneg_left hkerR (by positivity)
    _ = (2 : ℝ) ^ (shiftDelta h).natDegree * (2 : ℝ) ^ (m - F₁.natDegree) *
          (Fintype.card (LinearMap.ker (Part7.radicalMap
            (polarBilinMod (m - F₁.natDegree) (M0 h F₁) (polarWeight2sRed s h F₁ R)))) : ℝ) := by
        ring

/-- **Unconditional `2s`-point bulk coset Dickson bound on a `Q(0) = c` slice** (used by both
even branch and Theorem 1.3(iii) odd-shift dual). -/
theorem coset_2s_dickson_slice_bound
    (s m : ℕ) (h : Fin (2 * s) → (ZMod 2)[X]) (hinj : Function.Injective h)
    (F₁ R : (ZMod 2)[X]) (hF₁ne : F₁ ≠ 0) (hd₁ : 1 ≤ F₁.natDegree) (hm : F₁.natDegree < m)
    (hdeg : m + Hmax h ≤ 2 * F₁.natDegree)
    (hR : R ∈ Polynomial.degreeLT (ZMod 2) F₁.natDegree)
    (hcop : ∀ j : Fin (2 * s), IsCoprime (R + h j) F₁) (c : ZMod 2) :
    |∑ Q ∈ Finset.univ.filter
        (fun Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) => Q.1.coeff 0 = c),
        ((∏ j : Fin (2 * s),
            Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2) : ℤ) : ℝ)| ≤
      Real.sqrt ((2 : ℝ) ^ (shiftDelta h).natDegree * (2 : ℝ) ^ (m - F₁.natDegree) *
        (Fintype.card (LinearMap.ker (Part7.radicalMap
          (polarBilinMod (m - F₁.natDegree) (M0 h F₁) (polarWeight2sRed s h F₁ R)))) : ℝ)) := by
  classical
  obtain ⟨q, hqB, hqmu⟩ := coset_2s_quadratic_collapse s m h F₁ R hF₁ne hd₁ hm hdeg hR hcop
  set B := Part15b.polarBilin (m - F₁.natDegree) F₁ (polarWeight2s s h F₁ R)
  have hB : ∀ x y, B x y = q (x + y) + q x + q y + q 0 := fun x y => (hqB x y).symm
  have halt : ∀ x, B x x = 0 := Part15d.polarBilin_alt _ _ _
  have hsum_eq :
      (∑ Q ∈ Finset.univ.filter
        (fun Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) => Q.1.coeff 0 = c),
        ((∏ j : Fin (2 * s),
            Part7.muZMod2 (Part7.cosetPolyMonic m F₁ R Q.1 + (h j) ^ 2) : ℤ) : ℝ)) =
      ∑ Q ∈ Finset.univ.filter
        (fun Q : Polynomial.degreeLT (ZMod 2) (m - F₁.natDegree) => Q.1.coeff 0 = c),
        ((if q Q = 0 then (1 : ℤ) else -1) : ℝ) := by
    refine Finset.sum_congr rfl fun Q _ => by rw [hqmu Q]; split_ifs <;> simp
  rw [hsum_eq]
  refine (dickson_coeff_zero_slice_bound (m - F₁.natDegree) q B hB halt c).trans ?_
  refine Real.sqrt_le_sqrt ?_
  have hker := polarBilin_2s_ker_card_le (m - F₁.natDegree) s h hinj F₁ R hF₁ne
  have hkerR : (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ) ≤
      (2 : ℝ) ^ (shiftDelta h).natDegree *
        (Fintype.card (LinearMap.ker (Part7.radicalMap
          (polarBilinMod (m - F₁.natDegree) (M0 h F₁) (polarWeight2sRed s h F₁ R)))) : ℝ) := by
    exact_mod_cast hker
  calc (2 : ℝ) ^ (m - F₁.natDegree) * (Fintype.card (LinearMap.ker (Part7.radicalMap B)) : ℝ)
      ≤ (2 : ℝ) ^ (m - F₁.natDegree) *
          ((2 : ℝ) ^ (shiftDelta h).natDegree *
            (Fintype.card (LinearMap.ker (Part7.radicalMap
              (polarBilinMod (m - F₁.natDegree) (M0 h F₁) (polarWeight2sRed s h F₁ R)))) : ℝ)) :=
        mul_le_mul_of_nonneg_left hkerR (by positivity)
    _ = (2 : ℝ) ^ (shiftDelta h).natDegree * (2 : ℝ) ^ (m - F₁.natDegree) *
          (Fintype.card (LinearMap.ker (Part7.radicalMap
            (polarBilinMod (m - F₁.natDegree) (M0 h F₁) (polarWeight2sRed s h F₁ R)))) : ℝ) := by
        ring

end Char2Chowla.Part23a1
