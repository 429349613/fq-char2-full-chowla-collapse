/-
Copyright (c) 2026 nap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part17aPolyStratificationAndCounting
import Char2Chowla.Part25c1ModulusDecompAndInjectivity

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 28a1: Global Liouville Square-Divisor Decomposition & CRT Tuple Multiplicity

Author: nap

Establishes the exact global square-divisor decomposition of `∏_{i : Fin L} λ(F + h i)` over
`(ZMod 2)[X]`, the monic tuple least common multiple `D = tupleLcm d`, the CRT congruence
equivalence `(∀ i, (d i)^2 ∣ F + h i) ↔ D^2 ∣ F - r`, and the sharp compatible-tuple
multiplicity bound `≤ (k + B + 1)^L * 2^{k + B}` where `k = deg D` and
`B = ∑_{i < j} ⌊deg(h i + h j) / 2⌋`.

Every declaration is `≤ 120` lines and depends only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Char2Chowla.Part28a1

open Polynomial Finset
open Char2Chowla.Part16
open Char2Chowla.Part17a
open Char2Chowla.Part25c1
open scoped Classical

/-! ## §1. Polynomial Liouville Function `lambdaZMod2` & Square-Divisor Identity -/

/-- The Liouville function `λ(f) = (-1)^{Ω(f)}` on `(ZMod 2)[X]`, with `λ(0) = 0`. -/
noncomputable def lambdaZMod2 (f : (ZMod 2)[X]) : ℤ :=
  if f = 0 then 0 else (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card

theorem lambdaZMod2_zero : lambdaZMod2 0 = 0 := by
  simp [lambdaZMod2]

theorem lambdaZMod2_one : lambdaZMod2 1 = 1 := by
  simp [lambdaZMod2]

theorem lambdaZMod2_mul (f g : (ZMod 2)[X]) :
    lambdaZMod2 (f * g) = lambdaZMod2 f * lambdaZMod2 g := by
  by_cases hf : f = 0
  · simp [hf, lambdaZMod2]
  · by_cases hg : g = 0
    · simp [hg, lambdaZMod2]
    · have hfg : f * g ≠ 0 := mul_ne_zero hf hg
      unfold lambdaZMod2
      simp only [hfg, hf, hg, ↓reduceIte,
        UniqueFactorizationMonoid.normalizedFactors_mul hf hg,
        Multiset.card_add, pow_add]

theorem abs_lambdaZMod2_of_ne_zero {f : (ZMod 2)[X]} (hf : f ≠ 0) :
    |lambdaZMod2 f| = 1 := by
  unfold lambdaZMod2
  simp only [hf, ↓reduceIte, abs_pow, abs_neg, abs_one, one_pow]

theorem abs_lambdaZMod2_le_one (f : (ZMod 2)[X]) : |lambdaZMod2 f| ≤ 1 := by
  by_cases hf : f = 0
  · simp [hf, lambdaZMod2]
  · rw [abs_lambdaZMod2_of_ne_zero hf]

theorem lambdaZMod2_mul_sq {d g : (ZMod 2)[X]} (hd : d ≠ 0) :
    lambdaZMod2 (d ^ 2 * g) = lambdaZMod2 g := by
  rw [lambdaZMod2_mul, sq, lambdaZMod2_mul]
  have h1 : lambdaZMod2 d * lambdaZMod2 d = 1 := by
    have hsq : (lambdaZMod2 d) ^ 2 = 1 := by
      rw [← sq_abs, abs_lambdaZMod2_of_ne_zero hd, one_pow]
    simpa [sq] using hsq
  rw [h1, one_mul]

theorem lambdaZMod2_eq_muZMod2_of_squarefree {f : (ZMod 2)[X]} (hsq : Squarefree f) :
    lambdaZMod2 f = Char2Chowla.Part5.muZMod2 f := by
  have hf : f ≠ 0 := hsq.ne_zero
  unfold Char2Chowla.Part5.muZMod2 lambdaZMod2
  rw [hsq.moebius_eq]
  simp only [hf, ↓reduceIte]
  congr 1
  exact Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_unique
    (fun p hp => UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp)
    (fun p hp => UniqueFactorizationMonoid.irreducible_of_factor p hp)
    ((UniqueFactorizationMonoid.prod_normalizedFactors hf).trans
      (UniqueFactorizationMonoid.factors_prod hf).symm))

theorem lambdaZMod2_eq_muZMod2_sqfPart {f : (ZMod 2)[X]} (hf : f.Monic) :
    lambdaZMod2 f = Char2Chowla.Part5.muZMod2 (sqfPart f hf) := by
  obtain ⟨hSm, _, hsqf, hfac⟩ := sqPart_props f hf
  conv_lhs => rw [hfac]
  rw [lambdaZMod2_mul_sq hSm.ne_zero, lambdaZMod2_eq_muZMod2_of_squarefree hsqf]

/-- Monic polynomials of degree `≤ N` as a finset. -/
noncomputable def monicDegLeFinset (N : ℕ) : Finset (ZMod 2)[X] :=
  (Finset.range (N + 1)).biUnion (fun j => (Finset.univ : Finset (MonicDeg j)).image Subtype.val)

theorem mem_monicDegLeFinset {N : ℕ} {d : (ZMod 2)[X]} :
    d ∈ monicDegLeFinset N ↔ d.Monic ∧ d.natDegree ≤ N := by
  unfold monicDegLeFinset
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, ⟨p, hpm, hpd⟩, hp⟩
    change p = d at hp
    subst hp
    exact ⟨hpm, by omega⟩
  · rintro ⟨hdm, hdd⟩
    exact ⟨d.natDegree, by omega, ⟨d, hdm, rfl⟩, rfl⟩

theorem card_monicDegLeFinset (N : ℕ) : (monicDegLeFinset N).card ≤ (N + 1) * 2 ^ N := by
  unfold monicDegLeFinset
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ j ∈ Finset.range (N + 1), ((Finset.univ : Finset (MonicDeg j)).image Subtype.val).card
      ≤ ∑ j ∈ Finset.range (N + 1), 2 ^ j := Finset.sum_le_sum (fun j _ =>
          Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_monic_deg_zmod2]))
    _ ≤ ∑ _j ∈ Finset.range (N + 1), 2 ^ N := Finset.sum_le_sum (fun j hj =>
          Nat.pow_le_pow_right (by decide) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    _ = (N + 1) * 2 ^ N := by simp

/-- Exact single-point square-divisor identity for monic `f`:
`λ(f) = ∑_{d monic, deg d ≤ N, d^2 ∣ f} μ(f /ₘ d^2)` whenever `deg f / 2 ≤ N`. -/
theorem lambdaZMod2_eq_sum_sqDiv {f : (ZMod 2)[X]} (hf : f.Monic) {N : ℕ}
    (hN : f.natDegree / 2 ≤ N) :
    lambdaZMod2 f =
      ∑ d ∈ monicDegLeFinset N,
        if d ^ 2 ∣ f then Char2Chowla.Part5.muZMod2 (f /ₘ d ^ 2) else 0 := by
  obtain ⟨hSm, hQsfm, hQsf, hfac⟩ := sqPart_props f hf
  set S := sqPart f hf
  have hSdeg : S.natDegree ≤ N := by
    have h1 := congrArg Polynomial.natDegree hfac
    rw [Polynomial.natDegree_mul (pow_ne_zero 2 hSm.ne_zero) hQsfm.ne_zero,
      Polynomial.natDegree_pow] at h1
    omega
  have hSmem : S ∈ monicDegLeFinset N := mem_monicDegLeFinset.mpr ⟨hSm, hSdeg⟩
  rw [Finset.sum_eq_single S]
  · have hS2 : S ^ 2 ∣ f := ⟨sqfPart f hf, hfac⟩
    simp only [hS2, ↓reduceIte]
    have hq : f /ₘ S ^ 2 = sqfPart f hf := by
      conv_lhs => rw [hfac]
      exact Polynomial.mul_divByMonic_cancel_left (sqfPart f hf) (hSm.pow 2)
    rw [hq, lambdaZMod2_eq_muZMod2_sqfPart hf]
  · intro d hd hne
    have hdm : d.Monic := (mem_monicDegLeFinset.mp hd).1
    by_cases hd2 : d ^ 2 ∣ f
    · simp only [hd2, ↓reduceIte]
      by_cases hsq : Squarefree (f /ₘ d ^ 2)
      · exfalso
        have hdiv := Polynomial.modByMonic_add_div f (d ^ 2)
        rw [(Polynomial.modByMonic_eq_zero_iff_dvd (hdm.pow 2)).mpr hd2, zero_add] at hdiv
        have hqm : (f /ₘ d ^ 2).Monic := monic_of_ne_zero hsq.ne_zero
        have huniq := (existsUnique_sq_mul_sqf f hf).unique
          (y₁ := (d, f /ₘ d ^ 2)) (y₂ := (S, sqfPart f hf))
          ⟨hdm, hqm, hsq, hdiv.symm⟩ ⟨hSm, hQsfm, hQsf, hfac⟩
        exact hne (congrArg Prod.fst huniq)
      · exact Char2Chowla.Part5.mu_of_not_squarefree (f /ₘ d ^ 2) hsq
    · simp only [hd2, ↓reduceIte]
  · intro hnot; exact absurd hSmem hnot

/-! ## §2. Monic Tuple LCM `tupleLcm` & CRT Congruence Equivalence -/

/-- Prime-power monic least common multiple `D = lcm_{i : Fin L} d_i`. -/
noncomputable def tupleLcm {L : ℕ} (d : Fin L → (ZMod 2)[X]) : (ZMod 2)[X] :=
  ∏ P ∈ (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSupp (d i)),
    P ^ ((Finset.univ : Finset (Fin L)).sup (fun i => mult (d i) P))

theorem tupleLcm_monic {L : ℕ} (d : Fin L → (ZMod 2)[X]) : (tupleLcm d).Monic := by
  unfold tupleLcm
  refine Polynomial.monic_prod_of_monic _ _ (fun P hP => ?_)
  obtain ⟨_, _, hPi⟩ := Finset.mem_biUnion.mp hP
  exact (monic_of_ne_zero (prime_of_mem_irredSupp hPi).ne_zero).pow _

private theorem mult_finset_prod_prime_pows (s : Finset (ZMod 2)[X]) (e : (ZMod 2)[X] → ℕ)
    (hpr : ∀ Q ∈ s, Prime Q) {P : (ZMod 2)[X]} (hP : Prime P) :
    mult (∏ Q ∈ s, Q ^ e Q) P = if P ∈ s then e P else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [mult]
  | insert a s ha ih =>
    have hapr := hpr a (Finset.mem_insert_self _ _)
    have hspr : ∀ Q ∈ s, Prime Q := fun Q hQ => hpr Q (Finset.mem_insert_of_mem hQ)
    have hs0 : (∏ Q ∈ s, Q ^ e Q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun Q hQ => pow_ne_zero _ (hspr Q hQ).ne_zero)
    rw [Finset.prod_insert ha, mult_mul (pow_ne_zero _ hapr.ne_zero) hs0, ih hspr]
    have ha_pow : mult (a ^ e a) P = if P = a then e a else 0 := by
      have haux : ∀ k : ℕ, mult (a ^ k) P = k * mult a P := fun k => by
        induction k with
        | zero => simp [mult]
        | succ k ihk => rw [pow_succ, mult_mul (pow_ne_zero _ hapr.ne_zero) hapr.ne_zero, ihk]; ring
      rw [haux]
      by_cases hPa : P = a
      · subst hPa
        have h1 : mult P P = 1 := by
          have hle1 : 1 ≤ mult P P := (dvd_iff_mult_pos hP hP.ne_zero).mp dvd_rfl
          have hle2 : mult P P ≤ 1 := by
            by_contra hgt; push Not at hgt
            have h2 : P ^ 2 ∣ P := (pow_dvd_iff_mult_le hP hP.ne_zero 2).mpr hgt
            obtain ⟨c, hc⟩ := h2
            have h1' : P * 1 = P * (P * c) := by rw [mul_one, ← mul_assoc, ← sq]; exact hc
            have hPc : P * c = 1 := mul_left_cancel₀ hP.ne_zero h1'.symm
            exact hP.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, hPc⟩)
          omega
        simp [h1]
      · simp only [hPa, ↓reduceIte]
        have h0 : mult a P = 0 := by
          by_contra hne0
          have hd : P ∣ a := (dvd_iff_mult_pos hP hapr.ne_zero).mpr (Nat.pos_of_ne_zero hne0)
          exact hPa (prime_dvd_prime_eq hP hapr hd)
        simp [h0]
    rw [ha_pow]
    by_cases hPa : P = a
    · subst hPa; simp [ha]
    · simp [hPa]

theorem mult_tupleLcm {L : ℕ} {d : Fin L → (ZMod 2)[X]} {P : (ZMod 2)[X]} (hP : Prime P) :
    mult (tupleLcm d) P = (Finset.univ : Finset (Fin L)).sup (fun i => mult (d i) P) := by
  unfold tupleLcm
  have hpr : ∀ Q ∈ (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSupp (d i)), Prime Q := by
    intro Q hQ; obtain ⟨_, _, hQi⟩ := Finset.mem_biUnion.mp hQ; exact prime_of_mem_irredSupp hQi
  rw [mult_finset_prod_prime_pows _ _ hpr hP]
  split_ifs with hmem
  · rfl
  · symm
    refine Nat.eq_zero_of_le_zero (Finset.sup_le (fun i _ => ?_))
    have h0 : mult (d i) P = 0 := by
      by_contra hpos
      exact hmem (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hpos))⟩)
    omega

private theorem dvd_of_forall_mult_le {A B : (ZMod 2)[X]} (hA : A.Monic) (hB : B ≠ 0)
    (h : ∀ P : (ZMod 2)[X], Prime P → mult A P ≤ mult B P) : A ∣ B := by
  rw [eq_prod_irredSupp hA.ne_zero]
  have hprod : ∀ s : Finset (ZMod 2)[X], (∀ P ∈ s, Prime P) →
      (∀ P ∈ s, P ^ mult A P ∣ B) → (∏ P ∈ s, P ^ mult A P) ∣ B := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert P t hPt ih =>
      intro hprs hall; rw [Finset.prod_insert hPt]
      have hPpr := hprs P (Finset.mem_insert_self _ _)
      have hcop : IsCoprime (P ^ mult A P) (∏ Q ∈ t, Q ^ mult A Q) :=
        IsCoprime.prod_right (fun Q hQt => (hPpr.irreducible.coprime_iff_not_dvd.mpr
          (fun hd => hPt (prime_dvd_prime_eq hPpr (hprs Q (Finset.mem_insert_of_mem hQt)) hd ▸ hQt))).pow)
      exact hcop.mul_dvd (hall P (Finset.mem_insert_self _ _))
        (ih (fun Q hQ => hprs Q (Finset.mem_insert_of_mem hQ))
          (fun Q hQ => hall Q (Finset.mem_insert_of_mem hQ)))
  refine hprod _ (fun P hP => prime_of_mem_irredSupp hP) (fun P hP => ?_)
  have hPpr := prime_of_mem_irredSupp hP
  exact (pow_dvd_iff_mult_le hPpr hB _).mpr (h P hPpr)

theorem dvd_tupleLcm {L : ℕ} {d : Fin L → (ZMod 2)[X]} (hd : ∀ i, (d i).Monic) (i : Fin L) :
    d i ∣ tupleLcm d := by
  refine dvd_of_forall_mult_le (hd i) (tupleLcm_monic d).ne_zero (fun P hP => ?_)
  rw [mult_tupleLcm hP]
  exact Finset.le_sup (f := fun j => mult (d j) P) (Finset.mem_univ i)

theorem tupleLcm_dvd_iff {L : ℕ} {d : Fin L → (ZMod 2)[X]} (hd : ∀ i, (d i).Monic)
    {M : (ZMod 2)[X]} : tupleLcm d ∣ M ↔ ∀ i, d i ∣ M := by
  constructor
  · intro h i; exact dvd_trans (dvd_tupleLcm hd i) h
  · intro hall
    by_cases hM : M = 0
    · rw [hM]; exact dvd_zero _
    · refine dvd_of_forall_mult_le (tupleLcm_monic d) hM (fun P hP => ?_)
      rw [mult_tupleLcm hP]
      refine Finset.sup_le (fun i _ => ?_)
      exact (pow_dvd_iff_mult_le hP hM (mult (d i) P)).mp
        (dvd_trans ((pow_dvd_iff_mult_le hP (hd i).ne_zero _).mpr le_rfl) (hall i))

theorem tupleLcm_sq_dvd_iff {L : ℕ} {d : Fin L → (ZMod 2)[X]} (hd : ∀ i, (d i).Monic)
    {M : (ZMod 2)[X]} : (tupleLcm d) ^ 2 ∣ M ↔ ∀ i, (d i) ^ 2 ∣ M := by
  constructor
  · intro h i; exact dvd_trans (pow_dvd_pow_of_dvd (dvd_tupleLcm hd i) 2) h
  · intro hall
    by_cases hM : M = 0
    · rw [hM]; exact dvd_zero _
    · refine dvd_of_forall_mult_le ((tupleLcm_monic d).pow 2) hM (fun P hP => ?_)
      rw [sq, mult_mul (tupleLcm_monic d).ne_zero (tupleLcm_monic d).ne_zero, mult_tupleLcm hP]
      have hsup : 2 * (Finset.univ : Finset (Fin L)).sup (fun i => mult (d i) P) ≤ mult M P := by
        have hle : ∀ i : Fin L, 2 * mult (d i) P ≤ mult M P := fun i => by
          have hd2 := hall i
          have h1 : mult ((d i) ^ 2) P = 2 * mult (d i) P := by
            rw [sq, mult_mul (hd i).ne_zero (hd i).ne_zero]; ring
          have h2 : P ^ (2 * mult (d i) P) ∣ (d i) ^ 2 :=
            (pow_dvd_iff_mult_le hP (pow_ne_zero 2 (hd i).ne_zero) _).mpr (le_of_eq h1.symm)
          exact (pow_dvd_iff_mult_le hP hM _).mp (dvd_trans h2 hd2)
        by_cases hL : L = 0
        · subst hL; simp
        · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L))
            (fun i => mult (d i) P) ⟨⟨0, Nat.pos_of_ne_zero hL⟩, Finset.mem_univ _⟩
          have hseq : (Finset.univ : Finset (Fin L)).sup (fun i => mult (d i) P) = mult (d i₀) P :=
            le_antisymm (Finset.sup_le (fun i _ => hi₀ i (Finset.mem_univ i)))
              (Finset.le_sup (f := fun i => mult (d i) P) (Finset.mem_univ i₀))
          rw [hseq]; exact hle i₀
      omega

/-! ## §3. Compatible Tuples & Sharp Multiplicity Bound `(k + B + 1)^L * 2^{k + B}` -/

/-- A monic tuple `d : Fin L → (ZMod 2)[X]` is compatible with shifts `h` iff the system
`(d i)^2 ∣ r + h i` admits a common solution `r ∈ (ZMod 2)[X]`. -/
def isCompatibleTuple {L : ℕ} (h : Fin L → (ZMod 2)[X]) (d : Fin L → (ZMod 2)[X]) : Prop :=
  (∀ i, (d i).Monic) ∧ ∃ r : (ZMod 2)[X], ∀ i, (d i) ^ 2 ∣ r + h i

/-- CRT solution-class equivalence: on a compatible tuple with witness `r`,
`(∀ i, (d i)^2 ∣ F + h i) ↔ (tupleLcm d)^2 ∣ F - r`. -/
theorem compatible_class_iff {L : ℕ} {h d : Fin L → (ZMod 2)[X]} (hd : ∀ i, (d i).Monic)
    {r : (ZMod 2)[X]} (hr : ∀ i, (d i) ^ 2 ∣ r + h i) (F : (ZMod 2)[X]) :
    (∀ i, (d i) ^ 2 ∣ F + h i) ↔ (tupleLcm d) ^ 2 ∣ F - r := by
  rw [tupleLcm_sq_dvd_iff hd]
  refine forall_congr' (fun i => ?_)
  rw [Char2Chowla.Part17c.char2_sub_eq_add]
  constructor
  · intro hF
    have hsum : F + r = (F + h i) + (r + h i) := by
      calc F + r = F + r + (h i + h i) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [hsum]; exact dvd_add hF (hr i)
  · intro hFr
    have hsum : F + h i = (F + r) + (r + h i) := by
      calc F + h i = F + h i + (r + r) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, add_zero]
        _ = _ := by ring
    rw [hsum]; exact dvd_add hFr (hr i)

/-- Pairwise overlap degree budget `B(h) = ∑_{i < j} ⌊deg(h i + h j) / 2⌋`. -/
noncomputable def pairOverlapBudget {L : ℕ} (h : Fin L → (ZMod 2)[X]) : ℕ :=
  ∑ p ∈ ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2),
    (h p.1 + h p.2).natDegree / 2

private theorem natDegree_eq_sum_irredSupp_mult {A : (ZMod 2)[X]} (hA : A.Monic) :
    A.natDegree = ∑ P ∈ irredSupp A, mult A P * P.natDegree := by
  conv_lhs => rw [eq_prod_irredSupp hA.ne_zero]
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun P hP =>
    (monic_of_ne_zero (prime_of_mem_irredSupp hP).ne_zero).pow _)]
  refine Finset.sum_congr rfl (fun P _ => Polynomial.natDegree_pow P (mult A P))

private theorem sum_sub_sup_le_sum_min {L : ℕ} (a : Fin L → ℕ) :
    (∑ i : Fin L, a i) ≤
      (Finset.univ : Finset (Fin L)).sup a +
      ∑ p ∈ ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2),
        min (a p.1) (a p.2) := by
  by_cases hL : L = 0
  · subst hL; simp
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L)) a
      ⟨⟨0, Nat.pos_of_ne_zero hL⟩, Finset.mem_univ _⟩
    have hsup : (Finset.univ : Finset (Fin L)).sup a = a i₀ :=
      le_antisymm (Finset.sup_le (fun i _ => hi₀ i (Finset.mem_univ i)))
        (Finset.le_sup (f := a) (Finset.mem_univ i₀))
    rw [hsup, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    refine Nat.add_le_add_left ?_ (a i₀)
    set Pairs := ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
    let emb : Fin L → Fin L × Fin L := fun i => if i < i₀ then (i, i₀) else (i₀, i)
    have himg : (Finset.univ.erase i₀).image emb ⊆ Pairs := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      dsimp only [emb]
      split_ifs with hlt
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          lt_of_le_of_ne (not_lt.mp hlt) hne.symm⟩
    have hinj : Set.InjOn emb (Finset.univ.erase i₀ : Set (Fin L)) := by
      intro i hi j hj heq
      have hni : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hnj : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      dsimp only [emb] at heq
      split_ifs at heq with h1 h2 h2
      · exact congrArg Prod.fst heq
      · exact absurd (congrArg Prod.snd heq) hnj.symm
      · exact absurd (congrArg Prod.fst heq) hnj.symm
      · exact congrArg Prod.snd heq
    have hval : ∀ i ∈ Finset.univ.erase i₀, a i = min (a (emb i).1) (a (emb i).2) := fun i _ => by
      have hle := hi₀ i (Finset.mem_univ i)
      dsimp only [emb]
      split_ifs
      · exact (min_eq_left hle).symm
      · exact (min_eq_right hle).symm
    calc ∑ i ∈ Finset.univ.erase i₀, a i
        = ∑ i ∈ Finset.univ.erase i₀, min (a (emb i).1) (a (emb i).2) := Finset.sum_congr rfl hval
      _ = ∑ p ∈ (Finset.univ.erase i₀).image emb, min (a p.1) (a p.2) :=
          (Finset.sum_image (f := fun p : Fin L × Fin L => min (a p.1) (a p.2)) hinj).symm
      _ ≤ ∑ p ∈ Pairs, min (a p.1) (a p.2) := Finset.sum_le_sum_of_subset himg

theorem natDegree_tupleLcm_le_sum {L : ℕ} {d : Fin L → (ZMod 2)[X]} (hd : ∀ i, (d i).Monic) :
    (tupleLcm d).natDegree ≤ ∑ i : Fin L, (d i).natDegree := by
  set S := (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSupp (d i))
  have hpr : ∀ P ∈ S, Prime P := fun P hP => by
    obtain ⟨_, _, hPi⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSupp hPi
  have hDdeg : (tupleLcm d).natDegree = ∑ P ∈ S, ((Finset.univ : Finset (Fin L)).sup (fun i => mult (d i) P)) * P.natDegree := by
    unfold tupleLcm
    rw [Polynomial.natDegree_prod_of_monic S _ (fun P hP => (monic_of_ne_zero (hpr P hP).ne_zero).pow _)]
    exact Finset.sum_congr rfl (fun P _ => Polynomial.natDegree_pow P _)
  have hdi_deg : ∀ i : Fin L, (d i).natDegree = ∑ P ∈ S, mult (d i) P * P.natDegree := fun i => by
    rw [natDegree_eq_sum_irredSupp_mult (hd i)]
    refine Finset.sum_subset (fun P hP => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hP⟩) (fun P _ hnot => ?_)
    have h0 : mult (d i) P = 0 := Multiset.count_eq_zero.mpr (fun hm => hnot (Multiset.mem_toFinset.mpr hm))
    simp [h0]
  rw [hDdeg]; simp_rw [hdi_deg]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun P _ => ?_)
  rw [← Finset.sum_mul]
  refine Nat.mul_le_mul_right _ ?_
  exact Finset.sup_le (fun i _ => Finset.single_le_sum (f := fun j => mult (d j) P) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

/-- **Compatibility degree budget inequality**: for injective `h` and compatible `d`,
`∑_i deg(d i) ≤ deg(tupleLcm d) + B(h)`. -/
theorem sum_deg_le_lcm_deg_add_budget {L : ℕ} {h d : Fin L → (ZMod 2)[X]}
    (hinj : Function.Injective h) (hcomp : isCompatibleTuple h d) :
    (∑ i : Fin L, (d i).natDegree) ≤ (tupleLcm d).natDegree + pairOverlapBudget h := by
  obtain ⟨hd, r, hr⟩ := hcomp
  set S := (Finset.univ : Finset (Fin L)).biUnion (fun i => irredSupp (d i))
  have hpr : ∀ P ∈ S, Prime P := fun P hP => by
    obtain ⟨_, _, hPi⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSupp hPi
  have hDdeg : (tupleLcm d).natDegree = ∑ P ∈ S, ((Finset.univ : Finset (Fin L)).sup (fun i => mult (d i) P)) * P.natDegree := by
    unfold tupleLcm
    rw [Polynomial.natDegree_prod_of_monic S _ (fun P hP => (monic_of_ne_zero (hpr P hP).ne_zero).pow _)]
    exact Finset.sum_congr rfl (fun P _ => Polynomial.natDegree_pow P _)
  have hdi_deg : ∀ i : Fin L, (d i).natDegree = ∑ P ∈ S, mult (d i) P * P.natDegree := fun i => by
    rw [natDegree_eq_sum_irredSupp_mult (hd i)]
    refine Finset.sum_subset (fun P hP => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hP⟩) (fun P _ hnot => ?_)
    have h0 : mult (d i) P = 0 := Multiset.count_eq_zero.mpr (fun hm => hnot (Multiset.mem_toFinset.mpr hm))
    simp [h0]
  set Pairs := ((Finset.univ : Finset (Fin L)) ×ˢ Finset.univ).filter (fun p => p.1 < p.2)
  have hpair_le : ∀ p ∈ Pairs,
      (∑ P ∈ S, min (mult (d p.1) P) (mult (d p.2) P) * P.natDegree) ≤ (h p.1 + h p.2).natDegree / 2 := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : h p.1 + h p.2 ≠ 0 := fun h0 =>
      (ne_of_lt hlt) (hinj (Char2Chowla.Part17d.add_eq_zero_iff_eq_poly.mp h0))
    set G := ∏ P ∈ S, P ^ min (mult (d p.1) P) (mult (d p.2) P)
    have hGm : G.Monic := Polynomial.monic_prod_of_monic S _ (fun P hP => (monic_of_ne_zero (hpr P hP).ne_zero).pow _)
    have hGdeg : G.natDegree = ∑ P ∈ S, min (mult (d p.1) P) (mult (d p.2) P) * P.natDegree := by
      dsimp only [G]
      rw [Polynomial.natDegree_prod_of_monic S _ (fun P hP => (monic_of_ne_zero (hpr P hP).ne_zero).pow _)]
      exact Finset.sum_congr rfl (fun P _ => Polynomial.natDegree_pow P _)
    have hGd1 : G ∣ d p.1 := dvd_of_forall_mult_le hGm (hd p.1).ne_zero (fun P hP => by
      dsimp only [G]; rw [mult_finset_prod_prime_pows S _ hpr hP]; split_ifs
      · exact min_le_left _ _
      · exact Nat.zero_le _)
    have hGd2 : G ∣ d p.2 := dvd_of_forall_mult_le hGm (hd p.2).ne_zero (fun P hP => by
      dsimp only [G]; rw [mult_finset_prod_prime_pows S _ hpr hP]; split_ifs
      · exact min_le_right _ _
      · exact Nat.zero_le _)
    have hG2h : G ^ 2 ∣ h p.1 + h p.2 := by
      have hsum : h p.1 + h p.2 = (r + h p.1) + (r + h p.2) := by
        calc h p.1 + h p.2 = (r + r) + (h p.1 + h p.2) := by rw [Char2Chowla.Part17d.add_self_eq_zero_poly, zero_add]
          _ = _ := by ring
      rw [hsum]
      exact dvd_add (dvd_trans (pow_dvd_pow_of_dvd hGd1 2) (hr p.1))
        (dvd_trans (pow_dvd_pow_of_dvd hGd2 2) (hr p.2))
    have hdeg_le := Polynomial.natDegree_le_of_dvd hG2h hne
    rw [Polynomial.natDegree_pow, hGdeg] at hdeg_le
    omega
  simp_rw [hdi_deg]; rw [Finset.sum_comm, hDdeg]
  calc ∑ P ∈ S, ∑ i : Fin L, mult (d i) P * P.natDegree
      ≤ ∑ P ∈ S, (((Finset.univ : Finset (Fin L)).sup (fun i => mult (d i) P)) * P.natDegree +
          ∑ p ∈ Pairs, min (mult (d p.1) P) (mult (d p.2) P) * P.natDegree) := by
        refine Finset.sum_le_sum (fun P _ => ?_)
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
        exact Nat.mul_le_mul_right _ (sum_sub_sup_le_sum_min (fun i => mult (d i) P))
    _ = (∑ P ∈ S, ((Finset.univ : Finset (Fin L)).sup (fun i => mult (d i) P)) * P.natDegree) +
          ∑ p ∈ Pairs, ∑ P ∈ S, min (mult (d p.1) P) (mult (d p.2) P) * P.natDegree := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := Nat.add_le_add_left (Finset.sum_le_sum hpair_le) _

/-- Box of all monic `L`-tuples `d : Fin L → (ZMod 2)[X]` with `deg(d i) ≤ N` for all `i`. -/
noncomputable def tupleBoxFinset (L N : ℕ) : Finset (Fin L → (ZMod 2)[X]) :=
  Fintype.piFinset (fun _ : Fin L => monicDegLeFinset N)

theorem mem_tupleBoxFinset {L N : ℕ} {d : Fin L → (ZMod 2)[X]} :
    d ∈ tupleBoxFinset L N ↔ ∀ i, (d i).Monic ∧ (d i).natDegree ≤ N := by
  unfold tupleBoxFinset
  simp only [Fintype.mem_piFinset, mem_monicDegLeFinset]

/-- Finset of all compatible `L`-tuples `d` with `deg(tupleLcm d) = k`. -/
noncomputable def compatTupleFinset {L : ℕ} (h : Fin L → (ZMod 2)[X]) (k : ℕ) :
    Finset (Fin L → (ZMod 2)[X]) :=
  (tupleBoxFinset L (k + pairOverlapBudget h)).filter
    (fun d => isCompatibleTuple h d ∧ (tupleLcm d).natDegree = k)

theorem mem_compatTupleFinset {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    {k : ℕ} {d : Fin L → (ZMod 2)[X]} :
    d ∈ compatTupleFinset h k ↔ isCompatibleTuple h d ∧ (tupleLcm d).natDegree = k := by
  unfold compatTupleFinset
  rw [Finset.mem_filter, mem_tupleBoxFinset]
  constructor
  · exact fun ⟨_, h2⟩ => h2
  · rintro ⟨hcomp, hdeg⟩
    refine ⟨fun i => ⟨hcomp.1 i, ?_⟩, hcomp, hdeg⟩
    have hsum := sum_deg_le_lcm_deg_add_budget hinj hcomp
    have hle : (d i).natDegree ≤ ∑ j : Fin L, (d j).natDegree :=
      Finset.single_le_sum (f := fun j => (d j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- **Sharp compatible-tuple multiplicity bound**:
`#(compatTupleFinset h k) ≤ (k + B + 1)^L * 2^{k + B}` where `B = pairOverlapBudget h`. -/
theorem card_compatTupleFinset_le {L : ℕ} {h : Fin L → (ZMod 2)[X]} (hinj : Function.Injective h)
    (k : ℕ) :
    (compatTupleFinset h k).card ≤
      (k + pairOverlapBudget h + 1) ^ L * 2 ^ (k + pairOverlapBudget h) := by
  set M := k + pairOverlapBudget h
  set DegVecs := (Fintype.piFinset (fun _ : Fin L => Finset.range (M + 1))).filter
    (fun e : Fin L → ℕ => ∑ i : Fin L, e i ≤ M)
  have hcov : compatTupleFinset h k ⊆
      DegVecs.biUnion (fun e => Fintype.piFinset (fun i : Fin L =>
        (Finset.univ : Finset (MonicDeg (e i))).image Subtype.val)) := by
    intro d hd
    obtain ⟨hcomp, hdeg⟩ := (mem_compatTupleFinset hinj).mp hd
    have hsum := sum_deg_le_lcm_deg_add_budget hinj hcomp
    rw [hdeg] at hsum
    refine Finset.mem_biUnion.mpr ⟨fun i => (d i).natDegree, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr ?_), hsum⟩
      have hle : (d i).natDegree ≤ ∑ j : Fin L, (d j).natDegree :=
        Finset.single_le_sum (f := fun j => (d j).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    · refine Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨⟨d i, hcomp.1 i, rfl⟩, Finset.mem_univ _, rfl⟩)
  calc (compatTupleFinset h k).card
      ≤ ∑ e ∈ DegVecs, (Fintype.piFinset (fun i : Fin L =>
          (Finset.univ : Finset (MonicDeg (e i))).image Subtype.val)).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ DegVecs, 2 ^ M := Finset.sum_le_sum (fun e he => by
        rw [Fintype.card_piFinset]
        calc ∏ i : Fin L, ((Finset.univ : Finset (MonicDeg (e i))).image Subtype.val).card
            ≤ ∏ i : Fin L, 2 ^ (e i) := Finset.prod_le_prod (fun i _ =>
              Finset.card_image_le.trans_eq (by rw [Finset.card_univ, card_monic_deg_zmod2]))
          _ = 2 ^ (∑ i : Fin L, e i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Finset.mem_filter.mp he).2)
    _ = DegVecs.card * 2 ^ M := by simp
    _ ≤ (M + 1) ^ L * 2 ^ M := Nat.mul_le_mul_right _ (by
        calc DegVecs.card ≤ (Fintype.piFinset (fun _ : Fin L => Finset.range (M + 1))).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = (M + 1) ^ L := by rw [Fintype.card_piFinset]; simp)

/-- Exact `L`-fold global square-divisor expansion of `∏_{i : Fin L} λ(F + h i)` for any `F`
with all `F + h i` monic of degree `≤ 2 * N + 1`. -/
theorem prod_lambda_eq_sum_tupleBox {L N : ℕ} (h : Fin L → (ZMod 2)[X]) {F : (ZMod 2)[X]}
    (hmon : ∀ i : Fin L, (F + h i).Monic) (hdeg : ∀ i : Fin L, (F + h i).natDegree / 2 ≤ N) :
    (∏ i : Fin L, lambdaZMod2 (F + h i)) =
      ∑ d ∈ tupleBoxFinset L N,
        if ∀ i : Fin L, (d i) ^ 2 ∣ F + h i
        then ∏ i : Fin L, Char2Chowla.Part5.muZMod2 ((F + h i) /ₘ (d i) ^ 2)
        else 0 := by
  have h1 : ∀ i : Fin L, lambdaZMod2 (F + h i) =
      ∑ p ∈ monicDegLeFinset N,
        if p ^ 2 ∣ F + h i then Char2Chowla.Part5.muZMod2 ((F + h i) /ₘ p ^ 2) else 0 :=
    fun i => lambdaZMod2_eq_sum_sqDiv (hmon i) (hdeg i)
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  unfold tupleBoxFinset
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hall : ∀ i : Fin L, (d i) ^ 2 ∣ F + h i
  · simp [hall]
  · simp only [hall, ↓reduceIte]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])

end Char2Chowla.Part28a1
